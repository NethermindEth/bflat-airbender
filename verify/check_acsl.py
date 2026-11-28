#!/usr/bin/env python3
"""ACSL contract gate for the sources in verify/files.txt.

Two checks over every file, on every platform it is built for:
  1. Parse: the file, including its ACSL annotations and those of the headers it includes, must go through Frama-C
     without errors. Annotations inside macro bodies need comment-preserving preprocessing, hence -CC.
  2. Coverage: every function the translation unit DEFINES (the static inline ones of its headers included) must
     carry an ACSL contract. The defined-function list comes from `frama-c -metrics`; a function counts as annotated
     when its name appears in the normalized `-print` output directly after a spec block (`*/` ... name `(` with no
     statement boundary in between).

verify/run_wp.sh then proves the contracts.

Local run (needs docker):
  docker run --rm -v "$PWD":/w -w /w framac/frama-c:30.0 python3 verify/check_acsl.py
"""

import re
import subprocess
import sys
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
DEFINES = {"airbender": "-DAIRBENDER", "linux": "-DLINUX"}


def files():
    for line in (TOP / "verify" / "files.txt").read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        name, platforms = line.split()
        yield name, platforms.split(",")


def run_frama_c(extra, source, platform):
    return subprocess.run(
        ["frama-c", "-machdep", "verify/machdep_rv32.yaml",
         f"-cpp-extra-args=-CC {DEFINES[platform]} -Isrc", *extra, str(source)],
        capture_output=True, text=True, cwd=TOP,
    )


def defined_functions(source, platform):
    """Names of the functions the translation unit defines, from frama-c -metrics."""
    proc = run_frama_c(["-metrics"], source, platform)
    if proc.returncode != 0:
        raise RuntimeError(f"frama-c -metrics failed:\n{proc.stdout}{proc.stderr}")
    m = re.search(r"Defined functions \((\d+)\)\s*\n\s*=+\s*\n(.*?)\n\s*Specified-only functions",
                  proc.stdout, re.S)
    if not m:
        raise RuntimeError(f"cannot find 'Defined functions' in metrics:\n{proc.stdout}")
    count = int(m.group(1))
    names = [nm.group(1) for chunk in m.group(2).split(";")
             if (nm := re.match(r"\s*([A-Za-z_]\w*)", chunk))] if count else []
    if len(names) != count:
        raise RuntimeError(f"metrics parse mismatch: header says {count} functions, parsed {len(names)}: {names}")
    return names


def annotated_functions(source, platform, names):
    """The names whose definition or declaration in the normalized AST directly follows a spec block."""
    proc = run_frama_c(["-print"], source, platform)
    if proc.returncode != 0:
        raise RuntimeError(f"frama-c -print failed:\n{proc.stdout}{proc.stderr}")
    # `*/` then the function header with no ';', '{', '}' between: the return type, storage class and attributes may
    # come between. The printer may parenthesize an attributed declarator, hence the optional `)`.
    return {n for n in names if re.search(r"\*/[^;{}]*?\b" + re.escape(n) + r"\s*\)?\s*\(", proc.stdout)}


def main():
    failures = []
    print(f"{'file':<12} {'platform':<10} {'defined':>8} {'annotated':>10}  status")
    print("-" * 56)
    for name, platforms in files():
        source = Path("src") / f"{name}.c"
        for platform in platforms:
            proc = run_frama_c([], source, platform)
            errors = [ln for ln in (proc.stdout + proc.stderr).splitlines()
                      if re.search(r"\berror\b|fatal|abort", ln, re.I)]
            if proc.returncode != 0 or errors:
                failures.append(f"{name} ({platform}): Frama-C parse failed")
                detail = "\n    ".join(errors[:10]) or proc.stderr.strip()[:500]
                print(f"{name:<12} {platform:<10} {'-':>8} {'-':>10}  PARSE FAIL\n    {detail}")
                continue
            defined = defined_functions(source, platform)
            missing = sorted(set(defined) - annotated_functions(source, platform, defined))
            print(f"{name:<12} {platform:<10} {len(defined):>8} {len(defined) - len(missing):>10}  "
                  f"{'ok' if not missing else 'MISSING CONTRACTS'}")
            if missing:
                failures.append(f"{name} ({platform}): functions without ACSL contracts: {', '.join(missing)}")
                for fn in missing:
                    print(f"    missing: {fn}")
    print("-" * 56)
    if failures:
        print("FAILED:")
        for f in failures:
            print(f"  - {f}")
        return 1
    print("Every function of every file carries a contract.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
