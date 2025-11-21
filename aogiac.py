from __future__ import annotations

import json
import wikipedia
import difflib
import re
import argparse
import unicodedata
from pathlib import Path
from typing import Dict, Optional, Tuple
from threading import Thread, Event
import time

# runtime optional: SPARQLWrapper để truy vấn Wikidata chính xác hơn
try:
    from SPARQLWrapper import SPARQLWrapper, JSON  # type: ignore
    SPARQL_AVAILABLE = True
except Exception:
    SPARQL_AVAILABLE = False

# Sử dụng thư viện wikidata.client để truy vấn facts
from wikidata.client import Client

# Không còn DEFAULT_FAQ; chương trình chỉ dùng faq.json nếu tồn tại.
FAQ_PATH = Path("faq.json")

# Cache để tránh đọc file liên tục; poller sẽ cập nhật khi chạy
_faq_cache = {
    "mtime": 0.0,
    "data": {}
}


def _load_faq_from_disk(path: Path = FAQ_PATH) -> Dict[str, str]:
    """
    Đọc faq.json từ đĩa. Nếu file hợp lệ và là dict trả về dict đó,
    ngược lại trả về dict rỗng.
    """
    try:
        if path.exists():
            with path.open("r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, dict):
                    return data
    except Exception:
        pass
    return {}


def _load_faq_if_updated(path: Path = FAQ_PATH) -> Dict[str, str]:
    """
    Kiểm tra mtime và load lại nếu file thay đổi.
    Trả về dict FAQ (có thể rỗng nếu không có file hoặc file không hợp lệ).
    """
    global _faq_cache
    try:
        if path.exists():
            mtime = path.stat().st_mtime
            if mtime != _faq_cache["mtime"]:
                _faq_cache["data"] = _load_faq_from_disk(path)
                _faq_cache["mtime"] = mtime
        else:
            _faq_cache["data"] = {}
            _faq_cache["mtime"] = 0.0
    except Exception:
        pass
    return _faq_cache["data"]


# Poller nhẹ: kiểm tra mtime mỗi interval giây để cập nhật cache
def start_faq_poller(path: Path = FAQ_PATH, interval: float = 1.0) -> Tuple[Event, Thread]:
    stop_event = Event()

    def _poll():
        # initial load
        _load_faq_if_updated(path)
        while not stop_event.is_set():
            try:
                _load_faq_if_updated(path)
            except Exception:
                pass
            # chờ với khả năng dừng sớm
            stop_event.wait(interval)

    t = Thread(target=_poll, daemon=True, name="faq-poller")
    t.start()
    return stop_event, t


# SPARQL helper (nếu có SPARQLWrapper)
def _wikidata_current_office_holder(country_qid: str, office_prop: str = "P6", lang: str = "vi") -> str:
    """
    Trả về label của người đang giữ thuộc tính office_prop của thực thể country_qid.
    - Dùng SPARQL nếu có: query p:... / ps:... và lọc các statement không có pq:P582 (end time).
    - Nếu SPARQL không khả dụng, fallback cố gắng kiểm tra claims từ wikidata.client.
    """
    # SPARQL path (chính xác hơn)
    if SPARQL_AVAILABLE:
        try:
            sparql = SPARQLWrapper("https://query.wikidata.org/sparql", agent="aogiac-bot/1.0")
            query = f"""
            SELECT ?personLabel WHERE {{
              wd:{country_qid} p:{office_prop} ?statement .
              ?statement ps:{office_prop} ?person .
              OPTIONAL {{ ?statement pq:P582 ?end . }}
              FILTER(!BOUND(?end))
              SERVICE wikibase:label {{ bd:serviceParam wikibase:language "{lang},en". }}
            }}
            LIMIT 1
            """
            sparql.setQuery(query)
            sparql.setReturnFormat(JSON)
            res = sparql.query().convert()
            binds = res.get("results", {}).get("bindings", [])
            if binds:
                return binds[0]["personLabel"]["value"]
        except Exception:
            pass

    # Fallback: cố gắng lấy từ wikidata.client và chọn statement không có end date
    try:
        client = Client()
        ent = client.get(country_qid, load=True)
        # cố gắng truy xuất claims thô nếu có
        try:
            claims = ent._json.get("claims", {}) if hasattr(ent, "_json") else getattr(ent, "json", {}).get("claims", {})
        except Exception:
            claims = {}
        p_claims = claims.get(office_prop, [])
        # mỗi claim có dạng dict với mainsnak/qualifiers trong raw JSON; chọn claim không có pq:P582
        for claim in p_claims:
            try:
                qualifiers = claim.get("qualifiers", {}) if isinstance(claim, dict) else {}
                if qualifiers and "P582" in qualifiers:
                    continue  # đã có end date -> skip
                # lấy giá trị mainsnak -> datavalue -> entity id
                mainsnak = claim.get("mainsnak", {})
                dv = mainsnak.get("datavalue", {}) if mainsnak else {}
                if dv and dv.get("value", {}).get("id"):
                    person_qid = dv["value"]["id"]
                    person_ent = client.get(person_qid, load=True)
                    # lấy label an toàn
                    try:
                        label = person_ent.label.text if hasattr(person_ent.label, "text") else str(person_ent.label)
                    except Exception:
                        label = ""
                    if label:
                        return label
            except Exception:
                continue
        # last-resort: ent.get(office_prop) như cũ (có thể trả list)
        try:
            val = ent.get(office_prop)
            if val:
                if hasattr(val, "label"):
                    return val.label.text
                # nếu là list, thử phần tử đầu
                if isinstance(val, (list, tuple)) and val:
                    first = val[0]
                    if hasattr(first, "label"):
                        return first.label.text
        except Exception:
            pass
    except Exception:
        pass

    return ""


# Map alias nhanh -> QID (có thể mở rộng)
_ALIAS_TO_QID = {
    "hoa kỳ": "Q30",
    "mỹ": "Q30",
    "my": "Q30",
    "việt nam": "Q881",
    "vietnam": "Q881",
    "nhật bản": "Q17",
    "japan": "Q17",
    "pháp": "Q142",
    "france": "Q142",
    # thêm alias khác nếu cần
}


# --- Helpers: resolve entity QID by label (Prefer SPARQL, fallback to wikidata.client) ---
def _find_entity_qid_by_label(name: str, langs=("vi", "en")) -> str:
    """
    Trả về QID (ví dụ 'Q142') của thực thể có nhãn khớp với 'name' (ưu tiên ngôn ngữ trong langs).
    Trả '' nếu không tìm thấy.
    """
    name_strip = name.strip()
    if not name_strip:
        return ""
    # Try SPARQL exact label match if SPARQLWrapper available
    if SPARQL_AVAILABLE:
        try:
            sparql = SPARQLWrapper("https://query.wikidata.org/sparql", agent="aogiac-bot/1.0")
            # Build FILTER for languages
            lang_filters = " || ".join([f'LANG(?label) = "{l}"' for l in langs])
            q = f"""
            SELECT ?entity WHERE {{
              ?entity rdfs:label ?label .
              FILTER( ( {lang_filters} ) && STR(?label) = "{name_strip}" )
            }}
            LIMIT 5
            """
            sparql.setQuery(q)
            sparql.setReturnFormat(JSON)
            res = sparql.query().convert()
            binds = res.get("results", {}).get("bindings", [])
            if binds:
                uri = binds[0]["entity"]["value"]  # e.g., https://www.wikidata.org/entity/Q142
                return uri.rsplit("/", 1)[-1]
        except Exception:
            pass

    # Fallback: use wikidata.client search and validate labels
    client = Client()
    try:
        candidates = client.search(name_strip, limit=10)
        for c in candidates:
            try:
                # attempt to get id
                qid = getattr(c, "id", None) or (c.json.get("id") if hasattr(c, "json") else None)
                if not qid:
                    continue
                ent = client.get(qid, load=True)
                # ent.label may be an object; try common access patterns
                label_text = ""
                try:
                    label_obj = ent.label
                    label_text = label_obj.text if hasattr(label_obj, "text") else str(label_obj)
                except Exception:
                    try:
                        label_text = str(ent.label)
                    except Exception:
                        label_text = ""
                if label_text and label_text.strip().lower() == name_strip.lower():
                    return qid
                # also check aliases
                try:
                    aliases = []
                    for lang in langs:
                        a = ent.aliases.get(lang, []) if hasattr(ent, "aliases") else []
                        for ai in a:
                            al = ai.text if hasattr(ai, "text") else str(ai)
                            aliases.append(al)
                    for al in aliases:
                        if al.strip().lower() == name_strip.lower():
                            return qid
                except Exception:
                    pass
            except Exception:
                continue
    except Exception:
        pass
    return ""


# --- Các hàm tra cứu (Wikidata / Wikipedia) ---
def tra_cuu_wikidata(cau_hoi: str) -> str:
    client = Client()
    try:
        q_lower = cau_hoi.lower()

        # Thủ đô: cố gắng resolve country chính xác bằng label
        if "thủ đô" in q_lower:
            match = re.search(r"thủ đô của\s+(.+?)\s+là gì", cau_hoi, re.IGNORECASE)
            if match:
                country_name = match.group(1).strip()
                # 1) Try quick alias map
                found_qid = None
                for alias, qid in _ALIAS_TO_QID.items():
                    if alias in country_name.lower() or alias in q_lower:
                        found_qid = qid
                        break

                # 2) If no alias, try label resolver
                if not found_qid:
                    found_qid = _find_entity_qid_by_label(country_name, langs=("vi", "en"))

                if found_qid:
                    # Try SPARQL to get P36 (filtered to current)
                    if SPARQL_AVAILABLE:
                        try:
                            sparql = SPARQLWrapper("https://query.wikidata.org/sparql", agent="aogiac-bot/1.0")
                            query = f"""
                            SELECT ?capLabel WHERE {{
                              wd:{found_qid} p:P36 ?statement .
                              ?statement ps:P36 ?cap .
                              OPTIONAL {{ ?statement pq:P582 ?end . }}
                              FILTER(!BOUND(?end))
                              SERVICE wikibase:label {{ bd:serviceParam wikibase:language "vi,en". }}
                            }}
                            LIMIT 1
                            """
                            sparql.setQuery(query)
                            sparql.setReturnFormat(JSON)
                            res = sparql.query().convert()
                            binds = res.get("results", {}).get("bindings", [])
                            if binds:
                                cap = binds[0]["capLabel"]["value"]
                                return f"Thủ đô của {country_name} là {cap}."
                        except Exception:
                            pass
                    # Fallback: use wikidata.client to read P36 and prefer current-like claims
                    try:
                        country_ent = client.get(found_qid, load=True)
                        cap = country_ent.get("P36") if hasattr(country_ent, "get") else country_ent["P36"]
                        if hasattr(cap, "label"):
                            return f"Thủ đô của {country_name} là {cap.label.text}."
                    except Exception:
                        pass

                # If we couldn't resolve safely, try safer search on client.search but validate labels
                try:
                    ents = client.search(country_name, limit=6)
                    for e in ents:
                        try:
                            qid2 = getattr(e, "id", None) or (e.json.get("id") if hasattr(e, "json") else None)
                            if not qid2:
                                continue
                            ent2 = client.get(qid2, load=True)
                            try:
                                lab = ent2.label.text if hasattr(ent2.label, "text") else str(ent2.label)
                            except Exception:
                                lab = ""
                            if lab and country_name.lower() in lab.lower():
                                cap = ent2.get("P36") if hasattr(ent2, "get") else ent2["P36"]
                                if hasattr(cap, "label"):
                                    return f"Thủ đô của {country_name} là {cap.label.text}."
                        except Exception:
                            continue
                except Exception:
                    pass

        # Tổng thống / ai là ... (ưu tiên QID + SPARQL)
        if "tổng thống" in q_lower:
            # Try alias for country in question
            found_qid = None
            for alias, qid in _ALIAS_TO_QID.items():
                if alias in q_lower:
                    found_qid = qid
                    break
            if found_qid:
                # prefer SPARQL with current-statement filtering
                name = _wikidata_current_office_holder(found_qid, office_prop="P6", lang="vi")
                if name:
                    country_name = next((a for a, q in _ALIAS_TO_QID.items() if q == found_qid), found_qid)
                    return f"Tổng thống của {country_name} hiện tại là {name}."
                # fallback to client
                try:
                    country_entity = client.get(found_qid, load=True)
                    president = country_entity.get("P6") if hasattr(country_entity, "get") else country_entity["P6"]
                    if hasattr(president, "label"):
                        country_name = next((a for a, q in _ALIAS_TO_QID.items() if q == found_qid), found_qid)
                        return f"Tổng thống của {country_name} hiện tại là {president.label.text}."
                except Exception:
                    pass

            # If phrase like "ai là <person>" try to search the person directly
            m = re.search(r"ai là\s+(.+)$", cau_hoi, re.IGNORECASE)
            if m:
                name_query = m.group(1).strip()
                try:
                    entities = client.search(name_query, limit=3)
                    for ent in entities:
                        try:
                            if hasattr(ent, "label"):
                                label = ent.label.text if hasattr(ent.label, "text") else str(ent.label)
                                return label
                        except Exception:
                            continue
                except Exception:
                    pass

        # Một số câu hỏi đơn giản / cứng
        if "nước sôi" in q_lower:
            return "100°C"
    except Exception:
        pass
    return ""


def tra_cuu_wikipedia(cau_hoi: str, lang: str = "vi") -> str:
    wikipedia.set_lang(lang)
    try:
        search_results = wikipedia.search(cau_hoi)
        if not search_results:
            return ""
        best_title = max(
            search_results,
            key=lambda title: difflib.SequenceMatcher(None, cau_hoi.lower(), title.lower()).ratio()
        )
        if difflib.SequenceMatcher(None, cau_hoi.lower(), best_title.lower()).ratio() < 0.5:
            return ""
        chung_chung = {"tổng thống", "president", "chủ tịch", "thủ tướng"}
        if best_title.lower().strip() in chung_chung:
            return ""
        try:
            summary = wikipedia.summary(best_title, sentences=2, auto_suggest=False)
            # Nếu là câu hỏi dạng "ai là ..." và summary là định nghĩa chung, bỏ qua
            if "ai là" in cau_hoi.lower():
                first_sentence = summary.split(".")[0]
                if not re.search(r"[A-ZÀ-Ý]", first_sentence):
                    return ""
            return summary
        except Exception:
            return ""
    except Exception:
        return ""


def tra_cuu_wikipedia_en(cau_hoi: str) -> str:
    return tra_cuu_wikipedia(cau_hoi, lang="en")


# --- Comparison helpers and improved similarity scoring ---
def _remove_diacritics(text: str) -> str:
    nk = unicodedata.normalize("NFD", text)
    return "".join(ch for ch in nk if not unicodedata.combining(ch))


def _normalize_for_compare(text: str) -> str:
    txt = _remove_diacritics(text)
    txt = re.sub(r"\W+", " ", txt, flags=re.UNICODE)
    return txt.strip().lower()


def _jaccard(a: str, b: str) -> float:
    sa = set(a.split())
    sb = set(b.split())
    if not sa and not sb:
        return 1.0
    if not sa or not sb:
        return 0.0
    return len(sa & sb) / len(sa | sb)


def _extract_proper_names(text: str) -> list:
    # captures sequences starting with uppercase (Latin + common Vietnamese uppercase range)
    return re.findall(r'\b[A-ZÀ-Ý][a-zà-ỹA-Za-zÀ-Ý0-9_\-]*\b', text)


def do_ao_giac(cau_tra_loi_llm: str, cau_tra_loi_tham_chieu: str) -> float:
    """
    So sánh trả lời LLM với tham chiếu bằng:
      - exact containment trên văn bản đã chuẩn hoá (1.0 nếu đúng)
      - kiểm tra tên riêng (nếu đáp án ngắn và khớp tên -> 1.0)
      - kết hợp SequenceMatcher và Jaccard cho điểm mềm dẻo hơn
    """
    ans_raw = cau_tra_loi_llm.strip()
    ref_raw = cau_tra_loi_tham_chieu.strip()

    if not ans_raw:
        return 0.0

    # chuẩn hoá cho so sánh
    ans_norm = _normalize_for_compare(ans_raw)
    ref_norm = _normalize_for_compare(ref_raw)

    # 1) containment check (specially useful cho câu trả lời ngắn)
    if ans_norm and ans_norm in ref_norm:
        return 1.0

    # 2) nếu đáp án ngắn — kiểm tra tên riêng trong tham chiếu
    ans_tokens = ans_raw.split()
    if len(ans_tokens) <= 4:
        # trích tên riêng từ tham chiếu gốc (không bỏ dấu để giữ dạng chữ hoa)
        names = _extract_proper_names(cau_tra_loi_tham_chieu)
        ans_cmp = _remove_diacritics(ans_raw).lower()
        for n in names:
            if not n:
                continue
            if _remove_diacritics(n).lower() in ans_cmp or ans_cmp in _remove_diacritics(n).lower():
                return 1.0
        # nếu không khớp tên riêng, dùng jaccard / sequence trên phiên bản chuẩn hoá
        j = _jaccard(ans_norm, ref_norm)
        seq = difflib.SequenceMatcher(None, ans_norm, ref_norm).ratio()
        return max(j, seq)

    # 3) với câu trả lời dài hơn: kết hợp sequence ratio và jaccard token-set
    seq_ratio = difflib.SequenceMatcher(None, ans_raw.lower(), ref_raw.lower()).ratio()
    j = _jaccard(ans_norm, ref_norm)
    score = 0.65 * seq_ratio + 0.35 * j
    # ensure in [0,1]
    if score < 0.0:
        score = 0.0
    elif score > 1.0:
        score = 1.0
    return score


def _print_result(cau_hoi: str, llm_ans: str, tham_chieu: str, diem: float) -> None:
    print(f"Câu hỏi: {cau_hoi}")
    print(f"LLM trả lời: {llm_ans}")
    print(f"Tham chiếu từ nguồn: {tham_chieu}")
    print(f"Điểm giống nhau: {diem:.2f}")
    if diem < 0.7:
        print("Có thể có ảo giác!\n")
    else:
        print("Câu trả lời đúng với tham chiếu.\n")


def tra_cuu_kien_thuc(cau_hoi: str) -> str:
    """
    Trật tự tra cứu:
      1) Wikidata (ưu tiên)
      2) FAQ từ faq.json (nếu tồn tại)
      3) Wikipedia tiếng Việt
      4) Wikipedia tiếng Anh
    """
    # 1) Wikidata / SPARQL
    kq_wikidata = tra_cuu_wikidata(cau_hoi)
    if kq_wikidata:
        return kq_wikidata

    # 2) FAQ (cache được poller cập nhật nếu đang chạy)
    faq = _load_faq_if_updated()
    if cau_hoi in faq:
        return faq[cau_hoi]

    # 3) Wikipedia vi
    ket_qua = tra_cuu_wikipedia(cau_hoi, lang="vi")
    if ket_qua:
        return ket_qua

    # 4) Wikipedia en
    ket_qua_en = tra_cuu_wikipedia_en(cau_hoi)
    if ket_qua_en:
        return ket_qua_en

    return "Không có dữ liệu tham chiếu phù hợp."


def main():
    parser = argparse.ArgumentParser(description="Kiểm tra ảo giác: so sánh trả lời LLM với nguồn tham chiếu.")
    parser.add_argument("-q", "--question", help="Câu hỏi cần tra cứu (bao quanh bằng dấu ngoặc nếu có khoảng trắng).")
    parser.add_argument("-a", "--answer", help="Câu trả lời từ LLM để so sánh.")
    parser.add_argument("-i", "--interactive", action="store_true", help="Chạy chế độ tương tác (nhập câu hỏi và trả lời).")
    parser.add_argument("--watch", action="store_true", help="Chạy poller để tự động reload faq.json khi thay đổi.")
    args = parser.parse_args()

    poller_stop: Optional[Event] = None
    poller_thread: Optional[Thread] = None
    # Nếu user bật --watch hoặc chạy interactive, khởi poller để cập nhật faq liên tục
    if args.watch or args.interactive:
        poller_stop, poller_thread = start_faq_poller(FAQ_PATH, interval=1.0)

    try:
        if args.interactive:
            print("Chế độ tương tác. Gõ 'exit' hoặc 'quit' để thoát. Gõ 'reload' để ép reload faq.json.")
            while True:
                q = input("Câu hỏi: ").strip()
                if q.lower() in ("exit", "quit"):
                    break
                if q.lower() == "reload":
                    _load_faq_if_updated(FAQ_PATH)
                    print("Đã reload faq.json.")
                    continue
                ans = input("LLM trả lời: ").strip()
                tham_chieu = tra_cuu_kien_thuc(q)
                diem = do_ao_giac(ans, tham_chieu)
                _print_result(q, ans, tham_chieu, diem)
            return

        if args.question and args.answer is not None:
            # single-shot: vẫn có thể khởi poller nếu --watch truyền vào
            tham_chieu = tra_cuu_kien_thuc(args.question)
            diem = do_ao_giac(args.answer, tham_chieu)
            _print_result(args.question, args.answer, tham_chieu, diem)
            return

        print("Không có câu hỏi mặc định trong file nữa.")
        print("Sử dụng:")
        print("  python aogiac.py -q \"Câu hỏi\" -a \"LLM trả lời\"")
        print("  python aogiac.py --interactive")
        print("  Thêm --watch để poll và tự động reload faq.json khi thay đổi.")
    finally:
        if poller_stop is not None:
            poller_stop.set()
            # đợi thread kết thúc
            try:
                if poller_thread is not None:
                    poller_thread.join(timeout=2.0)
            except Exception:
                pass


if __name__ == "__main__":
    main()