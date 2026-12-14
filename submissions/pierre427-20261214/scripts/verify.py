#!/usr/bin/env python3
"""Verify integrity, sorry-freedom, and Lean builds for submissions/pierre427-20261214.

SPDX-License-Identifier: Apache-2.0
Python standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "provenance" / "manifest.json"
SORRY_RE = re.compile(r"\b(?:sorry|admit)\b")

PACKAGES = {
    "october_bridge": ("submission/october_bridge", "OctoberBridge"),
    "math_ir": ("submission/math_ir", "MathIR"),
    "november_bridge": ("submission/november_bridge", "NovemberBridge"),
}


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    raise FileNotFoundError("Could not find `lake` on PATH or in ~/.elan/bin/lake")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def cmd_integrity() -> int:
    data = json.loads(MANIFEST.read_text())
    files = data["files"]
    missing = []
    mismatched = []
    sorry_hits = []
    for entry in files:
        rel = entry["path"]
        p = ROOT / rel
        if not p.is_file():
            missing.append(rel)
            continue
        if sha256(p) != entry["sha256"]:
            mismatched.append(rel)
        if rel.endswith(".lean"):
            cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
            if SORRY_RE.search(cleaned):
                sorry_hits.append(rel)
    if missing or mismatched or sorry_hits:
        print(json.dumps({
            "passed": False,
            "missing": missing,
            "mismatched": mismatched,
            "sorry_hits": sorry_hits,
        }, indent=2))
        return 1
    print(json.dumps({
        "passed": True,
        "source_commit": data["source_commit"],
        "files_checked": len(files),
        "sorry_hits": 0,
    }, indent=2))
    return 0


def cmd_build(targets: list[str]) -> int:
    selected = targets if targets else [
        name for name, (rel, _) in PACKAGES.items() if (ROOT / rel).is_dir()
    ]
    results = {}
    for name in selected:
        if name not in PACKAGES:
            print(f"Unknown package: {name}", file=sys.stderr)
            return 2
        rel, lake_target = PACKAGES[name]
        pkg_dir = ROOT / rel
        if not pkg_dir.is_dir():
            print(f"Package not present in this revision: {rel}", file=sys.stderr)
            return 2
        t0 = datetime.now(timezone.utc)
        env = os.environ.copy()
        elan_bin = str(Path.home() / ".elan" / "bin")
        if elan_bin not in env.get("PATH", ""):
            env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
        proc = subprocess.run([find_lake(), "build", lake_target], cwd=pkg_dir, env=env)
        dt_s = (datetime.now(timezone.utc) - t0).total_seconds()
        results[name] = {
            "target": lake_target,
            "exit_code": proc.returncode,
            "seconds": round(dt_s, 2),
        }
        if proc.returncode != 0:
            print(json.dumps({"passed": False, "builds": results}, indent=2))
            return proc.returncode
    print(json.dumps({"passed": True, "builds": results}, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("integrity", help="Verify SHA-256 manifest and sorry-freedom.")
    b = sub.add_parser("build", help="Run `lake build` on present package(s).")
    b.add_argument("targets", nargs="*", help="Subset of: october_bridge, math_ir, november_bridge")
    sub.add_parser("all", help="Run integrity check followed by build of all present packages.")
    args = ap.parse_args()
    if args.cmd == "integrity":
        return cmd_integrity()
    if args.cmd == "build":
        return cmd_build(args.targets)
    if args.cmd == "all":
        rc = cmd_integrity()
        return rc if rc != 0 else cmd_build([])
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
