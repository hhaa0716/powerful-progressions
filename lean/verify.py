"""Rebuild the proof and check the kernel's axiom reports with Python 3.10+."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
REVISION = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def must(ok, message):
    if not ok:
        raise SystemExit("FAILED: " + message)


def sources():
    package = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    math = next(p for p in package["packages"] if p["name"] == "mathlib")
    must(math["rev"] == MATHLIB, "mathlib revision")
    expected = json.loads(Path("upstream-blobs.json").read_text(encoding="utf-8"))
    must(len(expected) == 506, "upstream file count")
    have = {p.as_posix() for p in Path("OAI").rglob("*.lean")}
    must(have == set(expected), "extra or missing upstream Lean files")
    for name, digest in expected.items():
        data = Path(name).read_bytes()
        actual = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        must(digest == actual, "Git blob mismatch in " + name)
    print("Verified 506 Git blobs against the bundled list for openai/math", REVISION)
    sharp = sorted(Path("Sharp").rglob("*.lean")) + [Path("Sharp.lean")]
    text = "\n".join(p.read_text(encoding="utf-8") for p in sharp)
    must(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*(?:private\s+)?(?:unsafe\s+)?axiom\s+\w", text, re.M),
         "local source contains a prohibited proof shortcut")
    print("Local Lean files:", len(sharp), "  Source scan passed (supplementary only).")
    return expected, sharp


def run(*cmd, collect=False):
    print("+", " ".join(cmd)[:180], flush=True)
    p = subprocess.run(cmd, stdout=subprocess.PIPE if collect else None,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if collect:
        print(p.stdout, end="")
    must(p.returncode == 0, f"exit {p.returncode} from {cmd[0]}")
    return p.stdout


def audit(text, filename):
    must("sorry" not in text and "error:" not in text and "panic" not in text.lower(),
         "failed Lean diagnostic check")
    names = re.findall(r"^#print axioms (\S+)", Path(filename).read_text(encoding="utf-8"), re.M)
    must(len(names) >= 10, "too few axiom checks")
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", text)
        must(match, "missing #print axioms result for " + name)
        actual = {n.strip() for n in match.group(1).split(",")}
        must(actual <= ALLOWED, f"extra axioms in {name}: {sorted(actual - ALLOWED)}")
    print(f"PASS: all {len(names)} checked declarations use only the expected Lean axioms.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources-only", action="store_true", help="check file integrity only")
    p.add_argument("--conditional", action="store_true", help="stop at the implication ABC -> result")
    p.add_argument("--cache", action="store_true", help="download the needed mathlib build cache first")
    p.add_argument("--replay", action="store_true", help="also run leanchecker on this project's declarations")
    opts = p.parse_args()
    upstream, local = sources()
    if opts.sources_only:
        return
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    version = run("lake", "env", "lean", "--version", collect=True)
    must("version 4.34.1," in version, "expected Lean v4.34.1")
    if opts.cache:
        files = list(local)
        if not opts.conditional:
            files.extend(Path(name) for name in upstream)
        imports = set()
        for name in files:
            imports.update(re.findall(r"^(?:(?:public|private|meta|all) +)*import +(?:all +)?(Mathlib\.[A-Za-z0-9_'.]+)",
                                      name.read_text(encoding="utf-8"), re.M))
        run("lake", "exe", "cache", "get", *sorted(imports))
    target = "Sharp.Patterns" if opts.conditional else "Sharp"
    run("lake", "build", target)
    checks = ["AuditConditional.lean"]
    if not opts.conditional:
        checks.append("Audit.lean")
    for f in checks:
        audit(run("lake", "env", "lean", f, collect=True), f)
    if opts.replay:
        # In conditional mode replay exactly the new root and its local imports.
        targets = ["Sharp"] if not opts.conditional else [
            ".".join(f.with_suffix("").parts) for f in local
            if f.name not in ("Sharp.lean", "Bridge.lean", "Spacing.lean")]
        output = run("lake", "env", "leanchecker", "-v", *targets, collect=True)
        expected = set(targets) if opts.conditional else {
            ".".join(f.with_suffix("").parts) for f in local}
        played = {s.split()[1] for s in output.splitlines() if s.startswith("replaying ")}
        must(played == expected, f"replay module mismatch: {sorted(expected ^ played)}")
        print(f"PASS: replayed {len(played)} local modules with Lean's kernel.")
    print("PASS:", "conditional reduction only" if opts.conditional else "complete theorem, with upstream ABC")


if __name__ == "__main__":
    main()
