#!/usr/bin/env python3
"""Fail-closed release & integrity gate for unified-projective-design-bounds.

Exit codes:
  0: All checks passed.
  1: One or more checks failed (Fail-Closed).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent

REQUIRED_FILES = [
    "README.md",
    "LICENSE",
    "CITATION.cff",
    ".zenodo.json",
    "requirements.txt",
    "SHA256SUMS.txt",
    "paper/main.tex",
    "paper/main.pdf",
    "verify/verify_unified_theorem.py",
    "verify/verify_lp_benchmarks.py",
    "verify/lp_certificates_1d.json",
    "verify/run_release_checks.py",
]

TEXT_FILES_FOR_HYGIENE = [
    "README.md",
    "CITATION.cff",
    ".zenodo.json",
    "requirements.txt",
    "paper/main.tex",
    "verify/verify_unified_theorem.py",
    "verify/verify_lp_benchmarks.py",
]

FORBIDDEN_PATTERNS = [
    (r"\bA18\b", "internal project codename"),
    (r"\bGETAS\b", "internal project codename"),
    (r"\bCycle\s+\d+\b", "internal cycle reference"),
    (r"\bTier\s+[ABC]\b", "internal verification tier label"),
    (r"\[Author Name\(s\)\]", "unfilled author placeholder"),
    (r"TBD|FIXME|TODO", "unfilled placeholder token"),
    (r"10\.5281/zenodo\.XXXX", "placeholder Zenodo DOI"),
    (r"0000-0000-0000-0000", "placeholder ORCID"),
]

FINAL_RELEASE_FORBIDDEN_PATTERNS = [
    (r"-rc\d+\b", "release-candidate version suffix"),
    (r"Release\s+Candidate", "release-candidate label"),
    (r"to\s+be\s+assigned", "unassigned DOI placeholder text"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def fail(msg: str) -> None:
    print(f"[FAIL] {msg}", file=sys.stderr)


def check_debug_mode() -> bool:
    if not __debug__:
        fail("Python optimization (-O / PYTHONOPTIMIZE) is enabled; fail-closed gate requires __debug__=True.")
        return False
    return True


def check_required_files() -> bool:
    ok = True
    for rel in REQUIRED_FILES:
        p = REPO_ROOT / rel
        if not p.is_file() or p.stat().st_size == 0:
            fail(f"Missing or empty required file: {rel}")
            ok = False
    if ok:
        print(f"[PASS] All {len(REQUIRED_FILES)} required release files are present and non-empty.")
    return ok


def valid_orcid_checksum(orcid: str) -> bool:
    if not re.fullmatch(r"\d{4}-\d{4}-\d{4}-\d{3}[\dX]", orcid):
        return False
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:-1]:
        total = (total + int(ch)) * 2
    rem = total % 11
    res = (12 - rem) % 11
    expected = "X" if res == 10 else str(res)
    return digits[-1] == expected


def check_metadata_consistency() -> bool:
    ok = True
    zen_path = REPO_ROOT / ".zenodo.json"
    cff_path = REPO_ROOT / "CITATION.cff"
    tex_path = REPO_ROOT / "paper/main.tex"
    readme_path = REPO_ROOT / "README.md"
    try:
        zen = json.loads(zen_path.read_text(encoding="utf-8"))
    except Exception as exc:
        fail(f"Invalid JSON in .zenodo.json: {exc}")
        return False

    required_keys = ["title", "upload_type", "publication_type", "publication_date", "version", "creators", "description", "license"]
    missing = [k for k in required_keys if not zen.get(k)]
    if missing:
        fail(f".zenodo.json missing required keys: {missing}")
        return False

    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", str(zen["publication_date"])):
        fail(f"Invalid publication_date format in .zenodo.json: {zen['publication_date']}")
        ok = False
    if zen.get("license") not in {"cc-by-4.0", "MIT"}:
        fail(f"Unexpected license in .zenodo.json: {zen.get('license')}")
        ok = False
    creators = zen.get("creators", [])
    if not isinstance(creators, list) or not creators:
        fail("Missing creators list in .zenodo.json")
        return False
    orcid = str(creators[0].get("orcid", ""))
    if not valid_orcid_checksum(orcid):
        fail(f"Invalid creator ORCID or ISO 7064 check digit in .zenodo.json: {orcid}")
        ok = False

    cff_txt = cff_path.read_text(encoding="utf-8")
    tex_txt = tex_path.read_text(encoding="utf-8")
    readme_txt = readme_path.read_text(encoding="utf-8")

    m_cff_ver = re.search(r'^cff-version:\s*([\d.]+)', cff_txt, flags=re.MULTILINE)
    m_title = re.search(r'^title:\s*"([^"]+)"', cff_txt, flags=re.MULTILINE)
    m_fam = re.search(r'family-names:\s*"([^"]+)"', cff_txt)
    m_giv = re.search(r'given-names:\s*"([^"]+)"', cff_txt)
    m_lic = re.search(r'^license:\s*(?:"?(MIT|CC-BY-4\.0)"?|\n\s+-\s*"(MIT|CC-BY-4\.0)")', cff_txt, flags=re.MULTILINE)
    m_ver = re.search(r'^version:\s*"([^"]+)"', cff_txt, flags=re.MULTILINE)
    m_date = re.search(r'^date-released:\s*"([^"]+)"', cff_txt, flags=re.MULTILINE)
    m_orcid = re.search(r'orcid:\s*"https://orcid\.org/([^"]+)"', cff_txt)

    if not m_cff_ver or m_cff_ver.group(1) != "1.2.0":
        fail("CITATION.cff must declare cff-version: 1.2.0")
        ok = False
    if not m_title or m_title.group(1) != zen["title"]:
        fail("Title mismatch between CITATION.cff and .zenodo.json")
        ok = False
    if not m_fam or not m_giv or f"{m_fam.group(1)}, {m_giv.group(1)}" != creators[0].get("name"):
        fail("Author name mismatch between CITATION.cff and .zenodo.json")
        ok = False
    if not m_lic:
        fail("Missing or invalid license in CITATION.cff (expected MIT / CC-BY-4.0)")
        ok = False
    if not m_ver or m_ver.group(1) != zen["version"]:
        fail(f"Version mismatch between CITATION.cff ({m_ver.group(1) if m_ver else None}) and .zenodo.json ({zen['version']})")
        ok = False
    if not m_date or m_date.group(1) != zen["publication_date"]:
        fail(f"Date mismatch between CITATION.cff ({m_date.group(1) if m_date else None}) and .zenodo.json ({zen['publication_date']})")
        ok = False
    if not m_orcid or m_orcid.group(1) != orcid:
        fail("ORCID mismatch between CITATION.cff and .zenodo.json")
        ok = False
    if orcid not in tex_txt:
        fail("Creator ORCID not found in paper/main.tex")
        ok = False
    if zen["version"] not in tex_txt:
        fail(f"Version '{zen['version']}' not found in paper/main.tex")
        ok = False
    if zen["version"] not in readme_txt:
        fail(f"Version '{zen['version']}' not found in README.md")
        ok = False

    if ok:
        print(f"[PASS] Selected metadata fields, ORCID check digit & cross-file consistency validated (version={zen['version']}, date={zen['publication_date']}).")
    return ok


def check_hygiene(final_release: bool = False) -> bool:
    ok = True
    patterns = list(FORBIDDEN_PATTERNS)
    if final_release:
        patterns.extend(FINAL_RELEASE_FORBIDDEN_PATTERNS)
    for rel in TEXT_FILES_FOR_HYGIENE:
        content = (REPO_ROOT / rel).read_text(encoding="utf-8")
        for pat, desc in patterns:
            m = re.search(pat, content, flags=re.IGNORECASE)
            if m:
                fail(f"Hygiene violation in {rel}: matched '{m.group(0)}' ({desc})")
                ok = False
    if ok:
        mode = "final-release" if final_release else "standard"
        print(f"[PASS] Hygiene scan ({mode}) clean across {len(TEXT_FILES_FOR_HYGIENE)} text files (0 leaks, 0 placeholders).")
    return ok


def check_sha256sums() -> bool:
    manifest = REPO_ROOT / "SHA256SUMS.txt"
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if not lines:
        fail("SHA256SUMS.txt is empty.")
        return False
    ok = True
    seen = set()
    for ln in lines:
        parts = ln.split(None, 1)
        if len(parts) != 2:
            fail(f"Malformed SHA256SUMS.txt line: {ln}")
            ok = False
            continue
        expected_hash, rel = parts[0].strip(), parts[1].strip()
        if Path(rel).is_absolute() or ".." in Path(rel).parts:
            fail(f"Non-relative or unsafe path in SHA256SUMS.txt: {rel}")
            ok = False
            continue
        if rel in seen:
            fail(f"Duplicate entry in SHA256SUMS.txt: {rel}")
            ok = False
            continue
        target = REPO_ROOT / rel
        if not target.is_file():
            fail(f"Manifest target missing: {rel}")
            ok = False
            continue
        actual_hash = sha256_file(target)
        if actual_hash != expected_hash:
            fail(f"SHA-256 mismatch for {rel}: expected {expected_hash}, got {actual_hash}")
            ok = False
        seen.add(rel)
    expected_tracked = {f for f in REQUIRED_FILES if f != "SHA256SUMS.txt"}
    if seen != expected_tracked:
        fail(f"SHA256SUMS.txt file set mismatch: missing={sorted(expected_tracked - seen)}, extra={sorted(seen - expected_tracked)}")
        ok = False
    if ok:
        print(f"[PASS] SHA256SUMS.txt verified bit-for-bit ({len(seen)} files, strict relative paths, 0 duplicates).")
    return ok


def run_verifier(rel_script: str, expected_banner: str, label: str) -> bool:
    script = REPO_ROOT / rel_script
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    try:
        proc = subprocess.run(
            [sys.executable, "-W", "error", str(script)],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
    except subprocess.TimeoutExpired:
        fail(f"{label} timed out after 300s.")
        return False
    if proc.returncode != 0:
        fail(f"{label} exited with code {proc.returncode}")
        if proc.stdout:
            print(proc.stdout, file=sys.stderr)
        if proc.stderr:
            print(proc.stderr, file=sys.stderr)
        return False
    if expected_banner not in proc.stdout:
        fail(f"{label} did not emit expected PASS banner.")
        return False
    print(f"[PASS] {label} passed under `python3 -W error`.")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="Fail-closed release gate.")
    parser.add_argument(
        "--release-gate",
        action="store_true",
        help="Run all integrity, metadata, hygiene, symbolic, and 1D LP verification checks.",
    )
    parser.add_argument(
        "--final-release",
        action="store_true",
        help="Additionally reject release-candidate suffixes (-rcN) and unassigned DOI placeholders.",
    )
    args = parser.parse_args()
    if not args.release_gate:
        print("Note: running full release gate checks (pass --release-gate explicitly in CI).")

    results = [
        check_debug_mode(),
        check_required_files(),
        check_metadata_consistency(),
        check_hygiene(final_release=args.final_release),
        check_sha256sums(),
        run_verifier(
            "verify/verify_unified_theorem.py",
            "ALL 7/7 EXACT SYMBOLIC VERIFICATION BLOCKS PASSED",
            "Symbolic verifier (7/7 blocks)",
        ),
        run_verifier(
            "verify/verify_lp_benchmarks.py",
            "ALL 9/9 EXACT RATIONAL ALL-DEGREE 1D LP BENCHMARK CERTIFICATES PASSED",
            "1D LP benchmark verifier (9/9 all-degree certificates)",
        ),
    ]
    if all(results):
        print("\nRELEASE GATE PASSED: All checks succeeded (exit 0).")
        return 0
    print("\nRELEASE GATE FAILED: One or more checks did not pass (exit 1).", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
