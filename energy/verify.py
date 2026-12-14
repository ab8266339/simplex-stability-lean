"""Audit the energy supplement. Run from this directory with lake env python verify.py."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = ("Individual", "Redistribution", "Boundary", "Crossing")
BAD = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx)\b")


def require(test, message):
    if not test:
        raise RuntimeError(message)


def command(args, env=None):
    run = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8", capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    return (run.stdout + run.stderr).strip()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--record", action="store_true", help="write verification.json after all checks")
    p.add_argument("--mathlib", type=Path, default=ROOT/".lake/packages/mathlib",
                   help="checkout in the current Lean search path")
    a = p.parse_args()
    mathlib = a.mathlib.resolve()
    version = command(["lean", "--version"])
    require("version 4.31.0," in version, "Lean 4.31.0 required")
    require(command(["git", "-C", str(mathlib), "rev-parse", "HEAD"]) == PIN, "Mathlib revision mismatch")
    require(PIN in (ROOT/"lakefile.toml").read_text(encoding="utf-8"), "wrong Lake pin")
    files = [ROOT/"SimplexEnergy"/(n+".lean") for n in NAMES] + [ROOT/"SimplexEnergy.lean"]
    require(set((ROOT/"SimplexEnergy").rglob("*.lean")) == set(files[:-1]), "unexpected source module")
    hashes = {f.relative_to(ROOT).as_posix():hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
    declarations = {}
    for f in files:
        src = f.read_text(encoding="utf-8")
        require(not BAD.search(src), "forbidden construct in "+f.name)
        if f == files[-1]:
            require(src.splitlines() == ["import SimplexEnergy."+n for n in NAMES], "unexpected aggregate imports")
            continue
        ns = "SimplexEnergy."+f.stem
        require(("namespace "+ns) in src, "missing namespace")
        entries = re.findall(r"^(?:noncomputable )?(theorem|def|lemma) (\w+)", src, re.M)
        require(len(entries)>0, "no declarations found")
        for kind, name in entries:
            declarations[ns+"."+name] = kind
    with tempfile.TemporaryDirectory(prefix="simplex-energy-") as temp:
        path = Path(temp)
        (path/"SimplexEnergy").mkdir()
        env = os.environ.copy()
        deps = [p for p in env.get("LEAN_PATH","").split(os.pathsep)
                if p and Path(p).resolve() != (ROOT/".lake/build/lib/lean").resolve()]
        require((mathlib/".lake/build/lib/lean").resolve() in [Path(p).resolve() for p in deps],
                "run with lake env, using the specified Mathlib checkout")
        env["LEAN_PATH"] = os.pathsep.join([str(path)] + deps)
        lean = ["lean", "-j", "4", "-t", "0", "-DwarningAsError=true"]
        for f in files:
            target = path/f.relative_to(ROOT).with_suffix(".olean")
            print("Checking", f.relative_to(ROOT).as_posix(), flush=True)
            command(lean+["-R", str(ROOT), "-o", str(target), str(f)], env)
            require(target.is_file(), "missing compiler output")
        audit = path/"Audit.lean"
        audit.write_bytes(("import SimplexEnergy\n" + "".join(
            "#print axioms "+n+"\n" for n in declarations)).encode())
        log = command(lean+["-R", str(path), str(audit)], env)
    reports = {}
    for name in declarations:
        r = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]",log)
        if r:
            axioms = sorted(set(x.strip() for x in r.group(1).split(",") if x.strip()))
        elif "'"+name+"' does not depend on any axioms" in log:
            axioms = []
        else:
            raise RuntimeError("missing axiom report for "+name+"\n"+log[:1300])
        require(set(axioms) <= ALLOWED, name+": "+str(axioms))
        reports[name] = axioms
    for filename, sha in hashes.items():
        require(hashlib.sha256((ROOT/filename).read_bytes()).hexdigest()==sha,"source changed during check")
    counts = {k:sum(v==k for v in declarations.values()) for k in ("def","theorem")}
    record = dict(lean="4.31.0", mathlib=PIN, trust_level=0, warnings_as_errors=True,
                  counts=counts, source_sha256=hashes, dependencies=reports)
    if a.record:
        (ROOT/"verification.json").write_bytes((json.dumps(record,indent=2,sort_keys=True)+"\n").encode())
    else:
        require(json.loads((ROOT/"verification.json").read_text(encoding="utf-8"))==record,
                "result differs from checked-in certificate")
    print("PASS",counts,"all audited dependencies allowed")


if __name__ == "__main__":
    main()
