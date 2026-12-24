#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""copykiller-bypass :: preflight_check.py

카피킬러 AI 작성률을 낮추기 위한 '사전 점검(preflight)' CLI.
표준 라이브러리(Python 3.8+)만으로 .txt / .md / .docx / .hwpx 원고를 읽어
  - 글자 수(공백 포함/제외), 어절 수
  - 큰따옴표 직접 인용 건수와 인용 글자 수·비중
  - 내주 `(저자, 연도)` 가 빠진 인용(누락 의심) 목록
  - AI 상투어·번역투 탐지 건수와 줄 번호
  - 목표 AI 작성률(% 미만)에 맞춘 인용 비중 기준과 통과 준비 상태 판정
을 출력한다.

여러 파일·디렉터리·글롭 패턴을 한 번에 받아 일괄 검사할 수 있고,
2개 이상 입력하거나 --summary 를 주면 파일별 요약 테이블과 전체 통계를 보여 준다.

주의: 이 스크립트는 카피킬러의 실제 점수를 계산하지 않는다.
      카피킬러 검사 전에 원고 구조를 스스로 점검하기 위한 보조 도구다.

사용 예:
  python3 preflight_check.py essay.md
  python3 preflight_check.py essay.md --target-ai 20
  python3 preflight_check.py essay.md --target-ai 15 --json
  python3 preflight_check.py essay_01.md essay_02.md essay_03.md --summary
  python3 preflight_check.py "essays/*.md" --target-ai 30 --summary
  python3 preflight_check.py essays/ --target-ai 20 --summary --json
  python3 preflight_check.py essay.md --min-citation 33 --ideal-max-citation 38 --max-citation 48

목표 AI 작성률(--target-ai)에 따른 권장 인용 비중(기본값 30% 미만 -> 30~35%):
  · 목표를 1%p 낮출 때마다 권장 구간(하한·권장 상한)을 0.5%p씩 위로 올리고,
    허용 상한은 권장 상한 + 10%p 로 둔다. (단순 경험식이며 점수를 보장하지 않는다)
  · --min-citation / --ideal-max-citation / --max-citation 을 직접 주면
    그 항목은 자동 산출값 대신 사용자가 준 값을 쓴다.

종료 코드: 0 = 검사한 모든 파일이 '통과 준비 완료'(권장 보완 메모 허용), 입력 오류 없음
          1 = 하나 이상 '보완 필요' (입력 오류 없음)
          2 = 입력 오류(파일 없음, 지원하지 않는 형식, 읽기 실패) 또는 검사한 파일 없음
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import re
import sys
import unicodedata
import zipfile
import xml.etree.ElementTree as ET

__version__ = "2.0.0"
TOOL_NAME = "copykiller-bypass/preflight_check.py"

# --------------------------------------------------------------------------
# 기본 기준값
# --------------------------------------------------------------------------
DEFAULT_TARGET_AI = 30.0         # 목표 AI 작성률(% 미만): 기본 30% 미만
DEFAULT_MIN_CITATION = 30.0      # 목표 30% 미만일 때 인용 비중 하한(%)
DEFAULT_IDEAL_MAX_CITATION = 35.0  # 목표 30% 미만일 때 권장 상한(%)
DEFAULT_MAX_CITATION = 45.0      # 목표 30% 미만일 때 허용 상한(%)

# 목표 AI 1%p 변화에 대한 인용 비중 이동량(경험식)
CITATION_SHIFT_PER_AI_PCT = 0.5
CITATION_BAND_SPAN = 5.0         # 권장 구간 폭(하한 ~ 권장 상한)
CITATION_MAX_ALLOWANCE = 10.0    # 허용 상한 = 권장 상한 + 이 값

MIN_CITATION_FLOOR = 10.0
MIN_CITATION_CEIL = 50.0

SUPPORTED_FORMATS = (".txt", ".md", ".markdown", ".docx", ".hwpx")

# 내주(괄호 인용) 패턴: (저자, 연도), (저자, 2020, p. 12), (감독, 1997) 등
_CITE_CORE = r"(?:19|20)\d{2}"
CITATION_RE = re.compile(r"^[\(（][^()（）]{0,70}?" + _CITE_CORE + r"[^()（）]{0,30}?[\)）]$")
CITATION_AT_END_RE = re.compile(
    r"[\(（][^()（）]{0,70}?" + _CITE_CORE + r"[^()（）]{0,30}?[\)）]\s*$"
)

# 닫는 따옴표 바로 뒤에 붙는 '문장 속 인라인 인용' 연결 형태.
# (조사·서술격 어미가 바로 붙으면 문장 성분으로 녹아든 인라인 인용으로 보고 내주 면제 후보로 둔다.
#  예: “...”(“...)라고 / 라는 / 는 / 도 / 로 / 이다 / 다.  / 이 목표였다고)
INLINE_FOLLOW_RE = re.compile(
    r"^(?:이라고|라는|이라|라면|라니|라고|란|이란|다는|다고|다\.|다,|다\s|다$|이다|이며|이고|"
    r"이자|이지만|이니까|이었|였|입니다|입니까|인지|인가|이냐|냐|라\s|고\s|고,|"
    r"으로부터|로부터|으로서|로서|으로써|로써|으로는|로는|으로|로|은|는|도|만|조차|마저|처럼|같은|같이|"
    r"쯤|의|이(?=\s|$)|가(?=\s|$))"
)

# --------------------------------------------------------------------------
# AI 상투어·번역투 탐지 규칙 (비인용 본문만 검사)
#   (분류, 표시 이름, 정규식)
# --------------------------------------------------------------------------
CLICHE_RULES = [
    ("번역투·상투 조사", "~을/를 통해(서)", r"[을를]\s?통해(?:서)?"),
    ("번역투·상투 조사", "~을/를 통하여", r"[을를]\s?통하여"),
    ("번역투·상투 조사", "~에 있어(서)", r"에\s?있어(?:서)?"),
    ("번역투·상투 조사", "~함에 있어", r"함에\s?있어"),
    ("번역투·상투 조사", "~에 의해", r"에\s?의해"),
    ("번역투·상투 조사", "~되어진다", r"되어진다|되어진\s"),
    ("번역투·상투 조사", "~지게 된다", r"지게\s?된다"),
    ("상투적 결론", "결론적으로", r"결론적으로"),
    ("상투적 결론", "요약하자면", r"요약하자면"),
    ("상투적 결론", "종합적으로 볼 때", r"종합(?:적으로|해)\s?(?:보면|볼\s?때)"),
    ("상투적 결론", "살펴본 바와 같이", r"살펴본\s?바와\s?같이"),
    ("기능어 상투구", "중요한 역할을 한다", r"중요한\s?역할을\s?(?:한다|합니다|하고\s?있다|담당)"),
    ("기능어 상투구", "핵심적인 역할", r"핵심(?:적)?인?\s?역할"),
    ("기능어 상투구", "큰 역할을 한다", r"큰\s?역할을\s?(?:한다|합니다|하고\s?있다|담당)"),
    ("기능어 상투구", "~라는 점에서 의의/의미", r"(?:라는|다는)\s?점에서\s?(?:의의|의미)"),
    ("기능어 상투구", "의의를 가진다/지닌다", r"의의를\s?(?:가진|갖|지닌|지니)"),
    ("기능어 상투구", "시사하는 바가 크다", r"시사하는\s?바가\s?(?:크|있)"),
    ("기능어 상투구", "시사점을 던진다/준다", r"시사점을\s?(?:던|준|제공|남)"),
    ("기능어 상투구", "중요성이 대두/부각", r"중요성이\s?(?:대두|부각|강조)"),
    ("기능어 상투구", "필요성이 제기된다", r"필요성이\s?(?:제기|대두)"),
    ("가능·당위 상투구", "~을 가능하게 한다", r"[을를]\s?가능하게\s?(?:한다|합니다|만든다|해\s?준다|해준다)"),
    ("가능·당위 상투구", "~할 수 있도록 한다", r"할\s?수\s?있도록\s?(?:한다|합니다|만든다|해\s?준다|해준다)"),
    ("가능·당위 상투구", "~에 기여한다", r"에\s?기여(?:한다|합니다|하고\s?있다)"),
    ("가능·당위 상투구", "~에 기반을 두다", r"에\s?기반(?:을|한|하여)"),
    ("가능·당위 상투구", "~을 바탕으로 하여", r"[을를]\s?바탕으로\s?(?:하여|해)"),
    ("판단·평가 상투구", "~라고 할 수 있다", r"(?:이라고|라고)\s?할\s?수\s?있다"),
    ("판단·평가 상투구", "~라고 볼 수 있다", r"(?:이라고|라고)\s?볼\s?수\s?있다"),
    ("판단·평가 상투구", "~라고 평가된다", r"(?:이라고|라고)\s?평가(?:된다|받는다|할\s?수\s?있다)"),
    ("판단·평가 상투구", "주목할 만하다/필요가 있다", r"주목할\s?(?:만하다|필요가\s?있다|가치가\s?있다)"),
    ("판단·평가 상투구", "간과해서는 안 된다", r"간과(?:해서는|할\s?수)\s?(?:안\s?된다|없다|없습니다)"),
    ("추상적 도입", "현대 사회에서", r"현대\s?사회(?:에서|의|를)"),
    ("추상적 도입", "오늘날 우리", r"오늘날\s?우리"),
    ("추상적 도입", "불가피하다", r"불가피(?:하다|한|하게|합니다)"),
    ("추상적 도입", "본질적/궁극적/근본적으로", r"(?:본질|궁극|근본)적으로"),
    ("추상적 도입", "다양한 측면에서", r"다양한\s?측면"),
    ("추상적 도입", "매우 중요/의미/필요", r"매우\s?(?:중요|의미|필요)"),
    ("추상적 도입", "~것이 중요하다", r"것이\s?중요(?:하다|합니다)"),
    ("추상적 도입", "~에 대한 고찰", r"에\s?대한\s?고찰"),
]

CLICHE_COMPILED = [(cat, label, re.compile(rx)) for cat, label, rx in CLICHE_RULES]

# 기계적 대칭 나열: '첫째, … 둘째, … 셋째, …' 같은 열거가 2개 이상 보이면 탐지
ENUM_RE = re.compile(
    r"(?:^|[.\n\"”])\s*(첫째|둘째|셋째|넷째|다섯째)(?:\s?로|[,\s])"
    r"|(?:^|[.\n\"”])\s*(첫 번째로|두 번째로|세 번째로|네 번째로)(?:[,\s])"
)


# --------------------------------------------------------------------------
# 목표 AI 작성률 -> 인용 비중 기준 산출
# --------------------------------------------------------------------------
def fmt_pct_value(v: float) -> str:
    """30.0 -> '30', 37.5 -> '37.5'."""
    if abs(v - round(v)) < 1e-9:
        return str(int(round(v)))
    return ("%.1f" % v).rstrip("0").rstrip(".")


def polish_intensity(target_ai: float):
    """목표 AI 작성률에 따른 비인용 본문 다듬기 강도 (라벨, 지침)."""
    if target_ai <= 20.0:
        return (
            "강화",
            "인용 비중을 권장 구간의 상단에 가깝게 맞추고, 비인용 본문은 모든 문단을 다시 다듬어 "
            "상투어·번역투 0건을 목표로 한다. 인용 사이 해석·비평은 1~2문장으로 압축한다.",
        )
    if target_ai <= 30.0:
        return (
            "표준",
            "기본 4단계 그대로 진행한다. 인용 비중은 권장 구간 안에 맞추고, 비인용 본문은 상투어·번역투를 걷어낸다.",
        )
    return (
        "기본",
        "인용 비중은 하한 쪽에 맞추고, 비인용 본문은 상투어·번역투 제거 중심으로 가볍게 다듬는다.",
    )


def derive_band(target_ai: float):
    """목표 AI 작성률(% 미만)로부터 (하한, 권장 상한, 허용 상한)을 산출한다."""
    delta = DEFAULT_TARGET_AI - target_ai  # 목표가 낮을수록(+), 높을수록(-)
    min_c = DEFAULT_MIN_CITATION + delta * CITATION_SHIFT_PER_AI_PCT
    min_c = max(MIN_CITATION_FLOOR, min(MIN_CITATION_CEIL, min_c))
    ideal_max = min_c + CITATION_BAND_SPAN
    max_c = ideal_max + CITATION_MAX_ALLOWANCE
    return round(min_c, 1), round(ideal_max, 1), round(max_c, 1)


def build_config(target_ai, min_citation=None, ideal_max=None, max_citation=None):
    """목표·명시 옵션을 합쳐 기준 dict를 만든다. 명시 옵션이 항상 우선한다."""
    d_min, d_ideal, d_max = derive_band(target_ai)
    cfg = {
        "target_ai_pct": float(target_ai),
        "min_citation_pct": float(d_min if min_citation is None else min_citation),
        "ideal_max_citation_pct": float(d_ideal if ideal_max is None else ideal_max),
        "max_citation_pct": float(d_max if max_citation is None else max_citation),
    }
    cfg["overrides"] = {
        "min_citation": min_citation is not None,
        "ideal_max_citation": ideal_max is not None,
        "max_citation": max_citation is not None,
    }
    cfg["derived_band_pct"] = {"min": d_min, "ideal_max": d_ideal, "max": d_max}
    label, advice = polish_intensity(cfg["target_ai_pct"])
    cfg["polish_intensity"] = label
    cfg["polish_advice"] = advice
    return cfg


# --------------------------------------------------------------------------
# 입력 확장: 파일 / 디렉터리 / 글롭 패턴
# --------------------------------------------------------------------------
def _natural_key(s: str):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", s)]


def _has_glob_magic(s: str) -> bool:
    return any(ch in s for ch in "*?[")


def _is_supported(path: str) -> bool:
    return os.path.splitext(path)[1].lower() in SUPPORTED_FORMATS


def expand_inputs(inputs):
    """입력 목록을 실제 파일 경로 목록으로 확장한다.

    반환: (files, errors, skipped)  — files는 중복 제거된 순서 보존 목록,
          errors는 (입력 항목, 오류 메시지) 튜플 목록, skipped는 건너뛴 파일 설명 목록.
    """
    files = []
    seen = set()
    errors = []
    skipped = []

    def add(path):
        key = os.path.normcase(os.path.abspath(path))
        if key not in seen:
            seen.add(key)
            files.append(path)

    for item in inputs:
        if _has_glob_magic(item):
            matches = sorted(glob.glob(item, recursive=True), key=_natural_key)
            picked = []
            for m in matches:
                if not os.path.isfile(m):
                    continue
                if _is_supported(m):
                    picked.append(m)
                elif os.path.splitext(m)[1].lower() == ".hwp":
                    skipped.append(m)
            if not picked:
                errors.append(
                    (item,
                     "글롭 패턴에 맞는 지원 파일이 없습니다: %s (지원: %s)"
                     % (item, ", ".join(SUPPORTED_FORMATS)))
                )
            for p in picked:
                add(p)
            continue

        if os.path.isdir(item):
            found = []
            for root, dirs, names in os.walk(item):
                dirs[:] = sorted((d for d in dirs if not d.startswith(".")), key=_natural_key)
                for n in sorted(names, key=_natural_key):
                    if n.startswith("."):
                        continue
                    p = os.path.join(root, n)
                    if _is_supported(p):
                        found.append(p)
                    elif os.path.splitext(n)[1].lower() == ".hwp":
                        skipped.append(p)
            if not found:
                errors.append(
                    (item,
                     "디렉터리에서 지원 파일을 찾지 못했습니다: %s (지원: %s)"
                     % (item, ", ".join(SUPPORTED_FORMATS)))
                )
            for p in found:
                add(p)
            continue

        if os.path.isfile(item):
            add(item)
            continue

        errors.append((item, "파일을 찾을 수 없습니다: %s" % item))

    return files, errors, skipped


# --------------------------------------------------------------------------
# 파일 읽기: 텍스트 추출
# --------------------------------------------------------------------------
def _local_name(tag: str) -> str:
    if "}" in tag:
        return tag.rsplit("}", 1)[1]
    return tag


def extract_docx_text(path: str) -> str:
    """DOCX(ZIP)에서 word/document.xml 본문 텍스트를 문단 단위로 추출."""
    try:
        with zipfile.ZipFile(path) as zf:
            names = zf.namelist()
            if "word/document.xml" not in names:
                raise ValueError("word/document.xml 이 없는 DOCX 파일입니다.")
            xml_bytes = zf.read("word/document.xml")
    except zipfile.BadZipFile as exc:
        raise ValueError(
            "DOCX를 ZIP으로 열 수 없습니다. 확장자만 .docx인 다른 형식(.hwp 등)일 수 있습니다. "
            "(한글에서 '다른 이름으로 저장 → DOCX'로 다시 저장해 주세요)"
        ) from exc

    root = ET.fromstring(xml_bytes)
    paragraphs = []
    all_p = [el for el in root.iter() if _local_name(el.tag) == "p"]

    for p in all_p:
        parts = []

        def walk(el):
            for child in el:
                name = _local_name(child.tag)
                if name == "p":
                    continue  # 중첩 문단(표 셀 등)은 별도 문단으로 처리
                if name == "t":
                    if child.text:
                        parts.append(child.text)
                elif name == "tab":
                    parts.append("\t")
                elif name in ("br", "cr"):
                    parts.append("\n")
                else:
                    walk(child)

        walk(p)
        paragraphs.append("".join(parts))

    return "\n".join(paragraphs)


def extract_hwpx_text(path: str) -> str:
    """HWPX(ZIP)의 Contents/section*.xml 에서 <hp:t> 텍스트를 문단 단위로 추출."""
    try:
        with zipfile.ZipFile(path) as zf:
            names = zf.namelist()
            section_names = [n for n in names if re.match(r"^Contents/section\d+\.xml$", n)]
            if not section_names:
                section_names = [n for n in names if re.search(r"Contents/section.*\.xml$", n)]
            if not section_names:
                raise ValueError("Contents/section*.xml 이 없는 HWPX 파일입니다.")
            section_names.sort(
                key=lambda s: int(re.search(r"(\d+)", s).group(1)) if re.search(r"(\d+)", s) else 0
            )
            chunks = [zf.read(n) for n in section_names]
    except zipfile.BadZipFile as exc:
        raise ValueError(
            "HWPX를 ZIP으로 열 수 없습니다. 구형 .hwp(바이너리)는 지원하지 않습니다. "
            "한글에서 '다른 이름으로 저장 → HWPX(*.hwpx)' 또는 DOCX로 저장해 주세요."
        ) from exc

    paragraphs = []
    for xml_bytes in chunks:
        root = ET.fromstring(xml_bytes)
        all_p = [el for el in root.iter() if _local_name(el.tag) == "p"]
        for p in all_p:
            parts = []

            def walk(el):
                for child in el:
                    name = _local_name(child.tag)
                    if name == "p":
                        continue  # 표 셀 안의 중첩 문단은 별도 문단으로 처리
                    if name == "t":
                        if child.text:
                            parts.append(child.text)
                    elif name in ("tab",):
                        parts.append("\t")
                    elif name in ("br", "lineBreak"):
                        parts.append("\n")
                    else:
                        walk(child)

            walk(p)
            paragraphs.append("".join(parts))

    return "\n".join(paragraphs)


def clean_markdown(text: str) -> str:
    """마크다운 표시 기호만 가볍게 걷어낸다(글자 수·어절 수가 실제 본문에 가깝도록)."""
    text = re.sub(r"(?m)^\s{0,3}#{1,6}\s*", "", text)
    text = re.sub(r"(?m)^\s{0,3}[-*+]\s+", "", text)
    text = text.replace("**", "").replace("__", "")
    text = re.sub(r"`([^`\n]*)`", r"\1", text)
    return text


def read_source(path: str):
    """(text, format) 반환."""
    ext = os.path.splitext(path)[1].lower()
    if ext not in SUPPORTED_FORMATS:
        if ext == ".hwp":
            raise ValueError(
                "구형 .hwp(바이너리)는 지원하지 않습니다. 한글에서 '다른 이름으로 저장 → "
                "HWPX(*.hwpx)' 또는 DOCX로 저장하거나, 텍스트를 .md/.txt로 저장해 주세요."
            )
        raise ValueError(
            "지원하지 않는 형식입니다: %s (지원: %s)" % (ext or "(확장자 없음)", ", ".join(SUPPORTED_FORMATS))
        )

    if not os.path.isfile(path):
        raise ValueError("파일을 찾을 수 없습니다: %s" % path)

    if ext in (".docx",):
        text = extract_docx_text(path)
        fmt = "docx"
    elif ext == ".hwpx":
        text = extract_hwpx_text(path)
        fmt = "hwpx"
    else:
        with open(path, "rb") as fh:
            raw = fh.read()
        for enc in ("utf-8-sig", "utf-8", "cp949"):
            try:
                text = raw.decode(enc)
                break
            except UnicodeDecodeError:
                continue
        else:
            raise ValueError("텍스트 인코딩을 읽을 수 없습니다(UTF-8/CP949 시도 실패).")
        fmt = "md" if ext in (".md", ".markdown") else "txt"
        if fmt == "md":
            text = clean_markdown(text)

    # 줄바꿈 정규화, 양끝 공백 정리
    text = text.replace("\r\n", "\n").replace("\r", "\n").strip("\n")
    return text, fmt


# --------------------------------------------------------------------------
# 따옴표 인용 분석
# --------------------------------------------------------------------------
def find_quotes(text: str):
    """큰따옴표(“…”, "…") 쌍을 찾아 [(start, end)] 리스트로 반환한다. (끝 위치는 닫는 따옴표 인덱스)"""
    spans = []
    open_pos = -1
    open_ch = ""
    for i, ch in enumerate(text):
        if open_pos < 0:
            if ch == "\u201c" or ch == '"':
                open_pos, open_ch = i, ch
        else:
            if open_ch == "\u201c" and ch == "\u201d":
                spans.append((open_pos, i))
                open_pos, open_ch = -1, ""
            elif open_ch == '"' and ch == '"':
                spans.append((open_pos, i))
                open_pos, open_ch = -1, ""
    unclosed = open_pos if open_pos >= 0 else None
    return spans, unclosed


def _find_paren_group(text: str, start: int, span: int = 90):
    """start 위치가 여는 괄호일 때, 같은 줄에서 닫는 괄호까지의 문자열을 반환."""
    if start >= len(text) or text[start] not in "(（":
        return None
    limit = min(len(text), start + span)
    for k in range(start + 1, limit):
        ch = text[k]
        if ch == "\n":
            return None
        if ch in ")）":
            return text[start:k + 1]
        if ch in "(（":
            return None
    return None


def analyze_quotes(text: str):
    spans, unclosed = find_quotes(text)
    quoted = []
    masked_ranges = []  # 인용구·내주를 마스킹할 범위 (inclusive)

    for (s, e) in spans:
        content = text[s + 1:e]
        after = text[e + 1:]
        m = re.match(r"[ \t]*", after)
        ws = m.end() if m else 0
        cite_group = _find_paren_group(text, e + 1 + ws)
        status = None
        cite = None

        if cite_group and CITATION_RE.match(cite_group.strip()):
            status = "cited"
            cite = cite_group.strip()
            masked_ranges.append((s, e + 1 + ws + len(cite_group) - 1))
        else:
            # 인용 앞쪽에 내주가 먼저 나온 경우 (…(저자, 연도)의 말처럼 “…”)
            before = text[max(0, s - 70):s]
            if CITATION_AT_END_RE.search(before):
                status = "cited_prev"
                cite = CITATION_AT_END_RE.search(before).group(0).strip()
                masked_ranges.append((s, e))
            else:
                follow = text[e + 1:e + 16]
                if INLINE_FOLLOW_RE.match(follow):
                    status = "inline"
                else:
                    status = "uncited"
                masked_ranges.append((s, e))

        line_no = text.count("\n", 0, s) + 1
        quoted.append(
            {
                "start": s,
                "end": e,
                "line": line_no,
                "content": content,
                "length": len(content),
                "status": status,
                "cite": cite,
                "after": after[:24].replace("\n", "\\n"),
            }
        )

    # 대사 묶음 처리: “A?” “B.” “C.”(저자, 연도) 처럼 따옴표 인용이 공백만 두고
    # 연달아 이어지다 마지막 인용에 내주가 붙으면, 앞선 인용들도 같은 인용 문장의
    # 일부로 보고 '대사 묶음 내주(cited_run)'로 분류한다.
    for i, q in enumerate(quoted):
        if q["status"] != "uncited":
            continue
        j = i
        found = False
        steps = 0
        while steps < 20 and j + 1 < len(quoted):
            k = quoted[j]["end"] + 1
            while k < len(text) and text[k] in " \t":
                k += 1
            if quoted[j + 1]["start"] != k:
                break
            j += 1
            steps += 1
            if quoted[j]["status"] in ("cited", "cited_prev", "inline"):
                found = True
                break
        if found:
            for m in range(i, j + 1):
                if quoted[m]["status"] == "uncited":
                    quoted[m]["status"] = "cited_run"

    return quoted, masked_ranges, unclosed


def mask_text(text: str, ranges) -> str:
    """지정 범위(문자열 인덱스, inclusive)를 공백으로 바꾼 동일 길이 텍스트를 만든다."""
    if not ranges:
        return text
    chars = list(text)
    n = len(chars)
    for s, e in ranges:
        for k in range(max(0, s), min(n - 1, e) + 1):
            if chars[k] != "\n":
                chars[k] = " "
    return "".join(chars)


# --------------------------------------------------------------------------
# AI 상투어·번역투 탐지
# --------------------------------------------------------------------------
def detect_cliches(text: str, masked: str):
    hits = []
    occupied = []  # 같은 구간 중복 방지

    def overlaps(a, b):
        for (x, y) in occupied:
            if a <= y and b >= x:
                return True
        return False

    for cat, label, rx in CLICHE_COMPILED:
        for m in rx.finditer(masked):
            a, b = m.start(), m.end() - 1
            if overlaps(a, b):
                continue
            occupied.append((a, b))
            line_no = text.count("\n", 0, a) + 1
            snip_start = max(0, a - 12)
            snip_end = min(len(text), b + 13)
            snippet = text[snip_start:snip_end].replace("\n", " ")
            hits.append(
                {
                    "line": line_no,
                    "category": cat,
                    "term": label,
                    "match": text[a:b + 1],
                    "snippet": snippet,
                }
            )

    # 기계적 나열(첫째·둘째·셋째 …) 탐지
    enum_found = {}
    for m in ENUM_RE.finditer(masked):
        token = (m.group(1) or m.group(2) or "").strip()
        if token and token not in enum_found:
            enum_found[token] = m.start()
    if len(enum_found) >= 2:
        first_pos = min(enum_found.values())
        line_no = text.count("\n", 0, first_pos) + 1
        hits.append(
            {
                "line": line_no,
                "category": "기계적 나열",
                "term": "첫째/둘째/셋째 열거",
                "match": ", ".join(sorted(enum_found.keys(), key=lambda t: enum_found[t])),
                "snippet": text[max(0, first_pos - 12):first_pos + 30].replace("\n", " "),
            }
        )

    hits.sort(key=lambda h: (h["line"], h["term"]))
    return hits


# --------------------------------------------------------------------------
# 점검 본체
# --------------------------------------------------------------------------
def check_file(path: str, cfg: dict) -> dict:
    min_citation = cfg["min_citation_pct"]
    ideal_max = cfg["ideal_max_citation_pct"]
    max_citation = cfg["max_citation_pct"]
    target_ai = cfg["target_ai_pct"]

    text, fmt = read_source(path)

    chars_with_spaces = len(text)
    chars_no_spaces = len(re.sub(r"\s", "", text))
    words = len(text.split())
    lines = text.count("\n") + 1 if text else 0
    paras = len([p for p in re.split(r"\n\s*\n", text) if p.strip()])
    blocks_est = max(1, int(round(chars_no_spaces / 625.0))) if chars_no_spaces else 0

    quoted, masked_ranges, unclosed = analyze_quotes(text)

    quote_count = len(quoted)
    cited = [q for q in quoted if q["status"] in ("cited", "cited_prev", "cited_run")]
    cited_direct = [q for q in quoted if q["status"] in ("cited", "cited_prev")]
    cited_run = [q for q in quoted if q["status"] == "cited_run"]
    inline = [q for q in quoted if q["status"] == "inline"]
    uncited = [q for q in quoted if q["status"] == "uncited"]

    quote_chars = sum(q["length"] for q in quoted)
    quote_chars_ns = sum(len(re.sub(r"\s", "", q["content"])) for q in quoted)
    cited_content_chars = sum(q["length"] for q in cited)
    cited_span_chars = 0
    for q in cited_direct:
        span = (q["end"] - q["start"] + 1)
        if q["cite"]:
            span += len(q["cite"])
        cited_span_chars += span
    for q in cited_run:
        cited_span_chars += (q["end"] - q["start"] + 1)

    def pct(part, whole):
        return round(part / whole * 100.0, 1) if whole else 0.0

    quote_ratio = pct(quote_chars, chars_with_spaces)
    quote_ratio_ns = pct(quote_chars_ns, chars_no_spaces)
    cited_span_ratio = pct(cited_span_chars, chars_with_spaces)
    cited_content_ratio = pct(cited_content_chars, chars_with_spaces)

    masked = mask_text(text, masked_ranges)
    cliche_hits = detect_cliches(text, masked)

    # --- 판정 ---
    hard_fail = []
    notes = []
    actions = []

    if quote_count == 0:
        hard_fail.append(
            "큰따옴표 직접 인용이 없습니다. 원문에서 핵심 문장을 골라 “인용문”(저자, 연도) 형태로 넣으세요."
        )
        actions.append(
            "원문(책·영화 대사·논문)에서 핵심 문장을 직접 인용으로 %s~%s%% 분량 채우기"
            % (fmt_pct_value(min_citation), fmt_pct_value(ideal_max))
        )
    if uncited:
        hard_fail.append(
            "내주가 없는 직접 인용이 %d건 있습니다. 닫는 따옴표 바로 뒤에 (저자, 연도)를 붙이세요."
            % len(uncited)
        )
        actions.append("내주 누락 의심 인용 %d건에 (저자, 연도) 내주 붙이기" % len(uncited))
    if quote_count > 0 and quote_ratio < min_citation:
        hard_fail.append(
            "인용 비중이 %.1f%%로 하한 %s%%보다 낮습니다(목표 AI %s%% 미만 기준). 인용/출처 제외 효과가 부족할 수 있습니다."
            % (quote_ratio, fmt_pct_value(min_citation), fmt_pct_value(target_ai))
        )
        actions.append(
            "핵심 인용을 보강해 인용 비중을 %s~%s%%까지 올리기"
            % (fmt_pct_value(min_citation), fmt_pct_value(ideal_max))
        )
    if quote_ratio > max_citation:
        hard_fail.append(
            "인용 비중이 %.1f%%로 허용 상한 %s%%를 넘었습니다. 인용이 과다해 읽기 부자연스러울 수 있습니다."
            % (quote_ratio, fmt_pct_value(max_citation))
        )
        actions.append(
            "덜 중요한 인용은 줄이고 해석·비평 문장을 보강해 인용 비중을 %s%% 이하로 낮추기"
            % fmt_pct_value(max_citation)
        )

    if quote_count > 0 and min_citation <= quote_ratio <= max_citation and quote_ratio > ideal_max:
        notes.append(
            "인용 비중 %.1f%%가 권장 상한 %s%%를 넘습니다(허용 범위 이내). 해석 문장을 조금 늘리면 더 자연스럽습니다."
            % (quote_ratio, fmt_pct_value(ideal_max))
        )
    if cliche_hits:
        notes.append(
            "AI 상투어·번역투 후보 %d건(비인용 본문 기준). 문맥에 맞게 풀어 쓰세요." % len(cliche_hits)
        )
        actions.append("AI 상투어·번역투 %d건을 구체적 장면·사실 중심 문장으로 다듬기" % len(cliche_hits))
    if unclosed is not None:
        notes.append(
            "닫히지 않은 따옴표가 1개 있습니다(줄 %d 부근). 인용 표기를 확인하세요."
            % (text.count("\n", 0, unclosed) + 1)
        )

    if hard_fail:
        verdict = "NEEDS_WORK"
        verdict_ko = "보완 필요"
    elif notes:
        verdict = "READY_WITH_NOTES"
        verdict_ko = "통과 준비 완료 (권장 보완 %d건)" % len(notes)
    else:
        verdict = "READY"
        verdict_ko = "통과 준비 완료"

    # --- 인용 비중 등급 ---
    band_text = "적정(권장 %s~%s%%)" % (fmt_pct_value(min_citation), fmt_pct_value(ideal_max))
    if quote_ratio < min_citation:
        band = "부족"
    elif quote_ratio <= ideal_max:
        band = band_text
    elif quote_ratio <= max_citation:
        band = "양호(권장 상한 초과, 허용 범위)"
    else:
        band = "과다"

    uncited_list = [
        {
            "line": q["line"],
            "length": q["length"],
            "text": q["content"][:60],
            "after": q["after"],
        }
        for q in uncited
    ]

    return {
        "tool": TOOL_NAME,
        "version": __version__,
        "file": path,
        "format": fmt,
        "verdict": verdict,
        "verdict_ko": verdict_ko,
        "target_ai_pct": target_ai,
        "polish_intensity": cfg["polish_intensity"],
        "thresholds": {
            "target_ai_pct": target_ai,
            "min_citation_pct": min_citation,
            "ideal_max_citation_pct": ideal_max,
            "max_citation_pct": max_citation,
            "overrides": cfg["overrides"],
        },
        "stats": {
            "chars_with_spaces": chars_with_spaces,
            "chars_without_spaces": chars_no_spaces,
            "words": words,
            "lines": lines,
            "paragraphs": paras,
            "estimated_blocks": blocks_est,
            "quote_count": quote_count,
            "cited_count": len(cited),
            "cited_direct_count": len(cited_direct),
            "cited_run_count": len(cited_run),
            "inline_count": len(inline),
            "uncited_count": len(uncited),
            "quote_chars": quote_chars,
            "quote_chars_no_spaces": quote_chars_ns,
            "quote_ratio_pct": quote_ratio,
            "quote_ratio_nospace_pct": quote_ratio_ns,
            "cited_content_chars": cited_content_chars,
            "cited_content_ratio_pct": cited_content_ratio,
            "cited_span_chars": cited_span_chars,
            "cited_span_ratio_pct": cited_span_ratio,
            "citation_band": band,
            "cliche_count": len(cliche_hits),
        },
        "hard_fail": hard_fail,
        "uncited_quotes": uncited_list,
        "cliche_hits": cliche_hits,
        "notes": notes,
        "actions": actions,
    }


def build_summary(results: list, cfg: dict, errors: list, skipped: list) -> dict:
    ok = [r for r in results if "error" not in r]
    counts = {"READY": 0, "READY_WITH_NOTES": 0, "NEEDS_WORK": 0}
    for r in ok:
        counts[r["verdict"]] = counts.get(r["verdict"], 0) + 1

    total_chars = sum(r["stats"]["chars_with_spaces"] for r in ok)
    ratios = [r["stats"]["quote_ratio_pct"] for r in ok]
    mean_ratio = round(sum(ratios) / len(ratios), 1) if ratios else 0.0

    files = []
    for r in results:
        if "error" in r:
            files.append(
                {
                    "file": r["file"],
                    "error": r["error"],
                    "verdict": "ERROR",
                }
            )
        else:
            s = r["stats"]
            files.append(
                {
                    "file": r["file"],
                    "verdict": r["verdict"],
                    "verdict_ko": r["verdict_ko"],
                    "chars": s["chars_with_spaces"],
                    "quote_ratio_pct": s["quote_ratio_pct"],
                    "uncited_count": s["uncited_count"],
                    "cliche_count": s["cliche_count"],
                    "hard_fail": r["hard_fail"],
                }
            )

    passed = counts["READY"] + counts["READY_WITH_NOTES"]
    needs_work_files = [r["file"] for r in ok if r["verdict"] == "NEEDS_WORK"]
    error_files = [r["file"] for r in results if "error" in r]

    return {
        "target_ai_pct": cfg["target_ai_pct"],
        "polish_intensity": cfg["polish_intensity"],
        "thresholds": {
            "min_citation_pct": cfg["min_citation_pct"],
            "ideal_max_citation_pct": cfg["ideal_max_citation_pct"],
            "max_citation_pct": cfg["max_citation_pct"],
            "overrides": cfg["overrides"],
        },
        "file_count": len(ok),
        "errors": len(error_files),
        "ready": counts["READY"],
        "ready_with_notes": counts["READY_WITH_NOTES"],
        "needs_work": counts["NEEDS_WORK"],
        "passed": passed,
        "all_passed": len(error_files) == 0 and counts["NEEDS_WORK"] == 0 and len(ok) > 0,
        "total_chars_with_spaces": total_chars,
        "mean_quote_ratio_pct": mean_ratio,
        "needs_work_files": needs_work_files,
        "error_files": error_files,
        "skipped_files": list(skipped),
        "files": files,
    }


# --------------------------------------------------------------------------
# 사람이 읽는 출력
# --------------------------------------------------------------------------
def fmt_num(n: int) -> str:
    return "{:,}".format(n)


def disp_width(s: str) -> int:
    return sum(2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1 for ch in s)


def pad_cell(s: str, width: int, align: str = "left") -> str:
    gap = max(0, width - disp_width(s))
    if align == "right":
        return " " * gap + s
    return s + " " * gap


def target_line(cfg: dict) -> str:
    return (
        "목표 AI 작성률: %s%% 미만 · 권장 인용 비중: %s~%s%% (허용 상한 %s%%) · 다듬기 강도: %s"
        % (
            fmt_pct_value(cfg["target_ai_pct"]),
            fmt_pct_value(cfg["min_citation_pct"]),
            fmt_pct_value(cfg["ideal_max_citation_pct"]),
            fmt_pct_value(cfg["max_citation_pct"]),
            cfg["polish_intensity"],
        )
    )


def render_text(res: dict, cfg: dict) -> str:
    s = res["stats"]
    out = []
    out.append("=" * 62)
    out.append("카피킬러 AI 작성률 사전 점검 (preflight_check v%s)" % res["version"])
    out.append("파일: %s  [%s]" % (res["file"], res["format"]))
    out.append("=" * 62)
    out.append("")
    out.append(target_line(cfg))
    out.append("  · 다듬기 지침: %s" % cfg["polish_advice"])
    out.append("")

    out.append("[1] 분량")
    out.append("  · 글자 수: %s자 (공백 포함) / %s자 (공백 제외)"
               % (fmt_num(s["chars_with_spaces"]), fmt_num(s["chars_without_spaces"])))
    out.append("  · 어절: %s개 · 문단: %s개 · 줄: %s" % (fmt_num(s["words"]), fmt_num(s["paragraphs"]), fmt_num(s["lines"])))
    out.append("  · 예상 검사 블록: 약 %d개 (550~700자 단위)" % s["estimated_blocks"])
    out.append("")

    out.append("[2] 직접 인용 (큰따옴표)")
    out.append("  · 큰따옴표 인용: %d건" % s["quote_count"])
    out.append("      - 내주 있음: %d건 (직접 %d · 대사 묶음 %d)"
               % (s["cited_count"], s["cited_direct_count"], s["cited_run_count"]))
    out.append("      - 인라인 인용(내주 면제 후보): %d건" % s["inline_count"])
    out.append("      - 내주 누락 의심: %d건" % s["uncited_count"])
    out.append("  · 인용 글자 수: %s자 / 전체 %s자의 %.1f%%"
               % (fmt_num(s["quote_chars"]), fmt_num(s["chars_with_spaces"]), s["quote_ratio_pct"]))
    out.append("  · 내주 붙은 인용(따옴표+내주 포함): %s자 (%.1f%%)"
               % (fmt_num(s["cited_span_chars"]), s["cited_span_ratio_pct"]))
    out.append("  · 인용 비중 등급: %s  (기준: 하한 %s%% / 권장 ~%s%% / 허용 ~%s%%)"
               % (s["citation_band"], fmt_pct_value(res["thresholds"]["min_citation_pct"]),
                  fmt_pct_value(res["thresholds"]["ideal_max_citation_pct"]),
                  fmt_pct_value(res["thresholds"]["max_citation_pct"])))
    out.append("")

    out.append("[3] 내주 누락 의심 인용")
    if not res["uncited_quotes"]:
        out.append("  · 없음")
    else:
        for i, q in enumerate(res["uncited_quotes"], 1):
            out.append("  %d) %d행 (%d자): “%s…”  → 뒤: %s"
                       % (i, q["line"], q["length"], q["text"], q["after"]))
    out.append("")

    out.append("[4] AI 상투어·번역투 탐지 (비인용 본문 기준)")
    if not res["cliche_hits"]:
        out.append("  · 0건")
    else:
        for i, h in enumerate(res["cliche_hits"], 1):
            out.append("  %d) %d행 [%s] %s — …%s…"
                       % (i, h["line"], h["category"], h["term"], h["snippet"]))
    out.append("")

    out.append("[5] 종합 판정")
    mark = {"READY": "✔", "READY_WITH_NOTES": "△", "NEEDS_WORK": "✘"}.get(res["verdict"], "·")
    out.append("  %s %s" % (mark, res["verdict_ko"]))
    out.append("  · 목표 AI 작성률: %s%% 미만" % fmt_pct_value(res["thresholds"]["target_ai_pct"]))
    if res["notes"]:
        for n in res["notes"]:
            out.append("    - 주의: %s" % n)
    if res["actions"]:
        out.append("  다음에 할 일:")
        for i, a in enumerate(res["actions"], 1):
            out.append("    %d. %s" % (i, a))
    out.append("")
    out.append("  ※ 실제 AI 작성률은 카피킬러에서 검사해야 확인됩니다.")
    out.append("     검사 설정에서 '인용/출처 포함 문장 제외'가 켜져 있어야 내주 붙은 인용이 제외됩니다.")
    out.append("     표 내용은 제외할 수 없으므로 본문 산문을 함께 다듬으세요.")
    return "\n".join(out)


VERDICT_CELL = {
    "READY": "✔ 통과",
    "READY_WITH_NOTES": "△ 통과(주의)",
    "NEEDS_WORK": "✘ 보완 필요",
    "ERROR": "⚠ 오류",
}


def render_summary(results: list, cfg: dict, summary: dict) -> str:
    out = []
    out.append("=" * 70)
    out.append("카피킬러 AI 작성률 사전 점검 — 요약 (preflight_check v%s)" % __version__)
    out.append("=" * 70)
    out.append(target_line(cfg))
    out.append("")

    headers = ["파일명", "글자수", "인용%", "누락", "상투어", "판정"]
    rows = []
    for r in results:
        if "error" in r:
            rows.append([r["file"], "-", "-", "-", "-", VERDICT_CELL["ERROR"]])
        else:
            s = r["stats"]
            rows.append(
                [
                    r["file"],
                    fmt_num(s["chars_with_spaces"]),
                    "%.1f%%" % s["quote_ratio_pct"],
                    str(s["uncited_count"]),
                    str(s["cliche_count"]),
                    VERDICT_CELL.get(r["verdict"], r["verdict"]),
                ]
            )

    widths = [disp_width(h) for h in headers]
    for row in rows:
        for i, cell in enumerate(row):
            widths[i] = max(widths[i], disp_width(cell))

    aligns = ["left", "right", "right", "right", "right", "left"]

    def fmt_row(row):
        return " | ".join(pad_cell(row[i], widths[i], aligns[i]) for i in range(len(row)))

    out.append(fmt_row(headers))
    out.append("-+-".join("-" * w for w in widths))
    for row in rows:
        out.append(fmt_row(row))
    out.append("-+-".join("-" * w for w in widths))
    out.append("")

    out.append(
        "전체 %d편 · 통과 %d편 (READY %d · 주의 메모 %d) · 보완 필요 %d · 오류 %d"
        % (summary["file_count"], summary["passed"], summary["ready"],
           summary["ready_with_notes"], summary["needs_work"], summary["errors"])
    )
    if summary["file_count"]:
        out.append(
            "전체 글자 수 %s자 · 평균 인용 비중 %.1f%%"
            % (fmt_num(summary["total_chars_with_spaces"]), summary["mean_quote_ratio_pct"])
        )
    if summary["file_count"] == 0:
        out.append("→ 검사한 파일이 없습니다. 입력 경로·패턴을 확인하세요.")
    elif summary["all_passed"]:
        out.append("→ 모든 파일이 목표 기준(통과 준비 완료)을 충족했습니다.")
    elif summary["needs_work"]:
        out.append("→ 아직 목표 기준을 충족하지 못한 파일이 있습니다. 아래 목록을 처리한 뒤 다시 --summary로 확인하세요.")
    else:
        out.append("→ 읽지 못한 입력이 있습니다. 아래 [오류 파일] 목록을 확인하세요.")

    failed = [r for r in results if "error" not in r and r["verdict"] == "NEEDS_WORK"]
    if failed:
        out.append("")
        out.append("[보완 필요 파일]")
        for r in failed:
            reasons = r.get("hard_fail") or []
            reason_txt = " / ".join(reasons) if reasons else r.get("verdict_ko", "")
            out.append("  ✘ %s — %s" % (r["file"], reason_txt))

    errored = [r for r in results if "error" in r]
    if errored:
        out.append("")
        out.append("[오류 파일]")
        for r in errored:
            out.append("  ⚠ %s" % r["error"])

    if summary.get("skipped_files"):
        out.append("")
        out.append("참고: 구형 .hwp %d개는 건너뛰었습니다. 한글에서 .hwpx/.docx/.md로 저장해 주세요."
                   % len(summary["skipped_files"]))
        for p in summary["skipped_files"][:10]:
            out.append("  - %s" % p)

    out.append("")
    out.append("  ※ 실제 AI 작성률은 카피킬러에서 검사해야 확인됩니다.")
    out.append("     검사 설정에서 '인용/출처 포함 문장 제외'가 켜져 있어야 내주 붙은 인용이 제외됩니다.")
    return "\n".join(out)


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="preflight_check.py",
        description="카피킬러 AI 작성률 감축을 위한 원고 사전 점검 도구 (.txt/.md/.docx/.hwpx)",
        epilog="입력에는 파일, 디렉터리(내부 지원 파일 자동 탐색), 글롭 패턴(예: 'essays/*.md')을 섞어 쓸 수 있습니다. "
               "입력이 2개 이상이면 요약 테이블이 자동으로 출력됩니다.",
    )
    p.add_argument("files", nargs="+", metavar="PATH",
                   help="검사할 원고 파일·디렉터리·글롭 패턴 (여러 개 가능)")
    p.add_argument("--target-ai", type=float, default=None, metavar="N",
                   help="목표 AI 작성률(%% 미만). 예: 20, 15, 40. 기본 {:.0f}. "
                        "이 값에 맞춰 권장 인용 비중을 자동 산출".format(DEFAULT_TARGET_AI))
    p.add_argument("--min-citation", type=float, default=None,
                   help="인용 비중 하한(%%). 명시하면 --target-ai 산출값 대신 사용 (기본 {:.0f})"
                        .format(DEFAULT_MIN_CITATION))
    p.add_argument("--ideal-max-citation", type=float, default=None,
                   help="인용 비중 권장 상한(%%). 명시하면 --target-ai 산출값 대신 사용 (기본 {:.0f})"
                        .format(DEFAULT_IDEAL_MAX_CITATION))
    p.add_argument("--max-citation", type=float, default=None,
                   help="인용 비중 허용 상한(%%). 명시하면 --target-ai 산출값 대신 사용 (기본 {:.0f})"
                        .format(DEFAULT_MAX_CITATION))
    p.add_argument("--summary", action="store_true",
                   help="파일별 요약 테이블과 전체 통과/미통과 통계를 출력 (입력 2개 이상이면 자동)")
    p.add_argument("--detail", action="store_true",
                   help="요약 모드에서도 파일별 상세 리포트를 함께 출력")
    p.add_argument("--json", action="store_true", help="결과를 JSON으로 출력")
    p.add_argument("--version", action="version", version="%(prog)s " + __version__)
    return p


def main(argv=None) -> int:
    args = build_parser().parse_args(argv)

    target_ai = DEFAULT_TARGET_AI if args.target_ai is None else args.target_ai
    if not (0.0 < target_ai <= 90.0):
        sys.stderr.write("오류: --target-ai 는 0보다 크고 90 이하의 값이어야 합니다 (입력: %s).\n" % target_ai)
        return 2

    cfg = build_config(target_ai, args.min_citation, args.ideal_max_citation, args.max_citation)
    if (cfg["min_citation_pct"] > cfg["ideal_max_citation_pct"]
            or cfg["ideal_max_citation_pct"] > cfg["max_citation_pct"]):
        sys.stderr.write("오류: 기준값 순서가 잘못되었습니다 (하한 ≤ 권장 상한 ≤ 허용 상한).\n")
        return 2
    for name, val in (("min-citation", cfg["min_citation_pct"]),
                      ("ideal-max-citation", cfg["ideal_max_citation_pct"]),
                      ("max-citation", cfg["max_citation_pct"])):
        if val < 0 or val > 100:
            sys.stderr.write("오류: --%s 값은 0~100 사이여야 합니다 (입력: %s).\n" % (name, val))
            return 2

    paths, input_errors, skipped = expand_inputs(args.files)

    results = []
    for path in paths:
        try:
            results.append(check_file(path, cfg))
        except Exception as exc:  # 사용자에게 친절한 오류
            results.append({"tool": TOOL_NAME, "version": __version__, "file": path, "error": str(exc)})

    for item, msg in input_errors:
        results.append({"tool": TOOL_NAME, "version": __version__, "file": item, "error": msg})
        sys.stderr.write("[오류] %s\n" % msg)

    summary = build_summary(results, cfg, input_errors, skipped)

    had_error = any("error" in r for r in results)
    ok_results = [r for r in results if "error" not in r]

    summary_mode = args.summary or len(results) > 1

    if args.json:
        if summary_mode or args.detail:
            payload = {
                "tool": TOOL_NAME,
                "version": __version__,
                "target_ai_pct": cfg["target_ai_pct"],
                "polish_intensity": cfg["polish_intensity"],
                "polish_advice": cfg["polish_advice"],
                "thresholds": {
                    "min_citation_pct": cfg["min_citation_pct"],
                    "ideal_max_citation_pct": cfg["ideal_max_citation_pct"],
                    "max_citation_pct": cfg["max_citation_pct"],
                    "overrides": cfg["overrides"],
                    "derived_band_pct": cfg["derived_band_pct"],
                },
                "summary": summary,
                "results": results,
            }
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        elif len(results) == 1:
            print(json.dumps(results[0], ensure_ascii=False, indent=2))
        else:
            print(json.dumps(results, ensure_ascii=False, indent=2))
    else:
        if summary_mode:
            print(render_summary(results, cfg, summary))
            if args.detail:
                for res in ok_results:
                    print()
                    print(render_text(res, cfg))
        else:
            for res in ok_results:
                print(render_text(res, cfg))
            for r in results:
                if "error" in r:
                    sys.stderr.write("[오류] %s\n" % r["error"])

    if had_error and not ok_results:
        return 2
    if any(r.get("verdict") == "NEEDS_WORK" for r in ok_results):
        return 1
    if had_error:
        return 2
    if not ok_results:
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
