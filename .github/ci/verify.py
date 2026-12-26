"""Replay a published entry on a clean Linux runner. Run from the repository root."""
import json
import re
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CYCLIC = "cyclic-pd-tiling"
ICE = "identifying-code-equality"
WEAK = "weak-tiling-4-2"
HMPS = "synchronous-game-ideals"
REAL = "real-projection-unigroup"
# A missing main declaration must fail even if a Verify file stops printing it.
TARGETS = {
    "circulant-cp-radius": ["QI1.solves_rho"],
    "complete-hypergraph-symmetry": ["Faross.answer"],
    CYCLIC: ["Papers.arxiv_2411_03854.CyclicPdCounterexample." + name for name in
             ("not_PdTilingImpliesProperTilingProblem", "not_PdTilingCovenMeyerowitzProblem")],
    ICE: ["IdentifyingCodeEquality.idNumber_eq_two_thirds_iff"],
    "johnson-quantum-symmetry": ["JohnsonQuantum.classification"],
    REAL: ["HJS.not_question", "HJS.SixRays.theoremC_a", "HJS.SixRays.min_rays", "HJS.SixRays.min_lines_planes"],
    "sampling-clique-divisibility": ["SA1.disproof", "SA1.family"],
    HMPS: ["Hmps.Small.problem_3_14", "Hmps.Published.problem_3_14"],
    WEAK: ["OMA.disproof"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(log, expected):
    found = set()
    for name, deps in re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        extra = {a.strip() for a in deps.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses unexpected axioms: {sorted(extra)}")
        found.add(name)
    missing = set(expected) - found
    if missing:
        raise ValueError(f"Missing axiom reports: {sorted(missing)}")
    return found


def run(cwd, *cmd, capture=False):
    print("+", *cmd, flush=True)
    p = sp.run(cmd, cwd=cwd, stdout=sp.PIPE if capture else None,
               stderr=sp.STDOUT, text=True)
    if capture:
        print(p.stdout, flush=True)
    p.check_returncode()
    return p.stdout


def checkout(dest, url, sha):
    if not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", url) or not re.fullmatch(r"[a-f0-9]{40}", sha):
        raise ValueError(f"Expected a pinned GitHub dependency: {url} {sha}")
    dest.mkdir(parents=True, exist_ok=True)
    if not (dest / ".git").exists():
        run(dest, "git", "init", "-q")
        run(dest, "git", "remote", "add", "origin", url)
        run(dest, "git", "fetch", "--quiet", "--depth=1", "origin", sha)
        run(dest, "git", "checkout", "--quiet", "--detach", sha)
    if run(dest, "git", "rev-parse", "HEAD", capture=True).strip() != sha:
        raise ValueError(f"Wrong revision in {dest}")


def prepare(project, full_cache=False):
    manifest = json.loads((project / "lake-manifest.json").read_text())
    packages = project / ".lake/packages"
    for dep in manifest["packages"]:
        name = dep["name"].strip("«»")
        if not re.fullmatch(r"[\w-]+", name):
            raise ValueError(name)
        checkout(packages / name, dep["url"], dep["rev"])
    run(project, "lean", "--version")
    # Download the Mathlib imports of this proof, including their transitive imports.
    modules = set()
    if not full_cache:
        for path in project.rglob("*.lean"):
            if ".lake" not in path.relative_to(project).parts:
                modules.update(re.findall(r"(?m)^(?:public )?import (Mathlib[\w.]*)", path.read_text()))
    run(project, "lake", "exe", "cache", "get", *sorted(modules))


def weak_tiling(project):
    run(ROOT, sys.executable, "results/weak-tiling-4-2/verify_witness.py")
    with tempfile.TemporaryDirectory() as work:
        oma = Path(work)
        fc = oma / ".oma/formal-conjectures"
        checkout(fc, "https://github.com/google-deepmind/formal-conjectures",
                 "9097e2f90e66d2f6244209cb1c07f7120d17ec53")
        prepare(fc, full_cache=True)
        # Only the reference checker, problem catalogue and accepted proof are needed.
        rev = "74735a28f1cfaa080297ae2e835ac86f23bb3d9d"
        proof = "proofs/WeakTiling.problem_4_2.lean"
        for path in [proof, "tools/check.sh", "tools/lint.py", "tools/prooflen.py",
                     "tools/oma_audit.lean", "tools/oma_stage.lean", "data/catalog.json"]:
            url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{rev}/{path}"
            run(oma, "curl", "-fsSL", "--retry", "3", "--create-dirs", "-o", path, url)
        if (oma / proof).read_bytes() != (project / Path(proof).name).read_bytes():
            raise ValueError("Proof differs from the accepted file")
        run(oma, "bash", "tools/check.sh", proof, "verdict.json")
        verdict = json.loads((oma / "verdict.json").read_text())
        print(verdict["verdict"], verdict["theorem"], verdict["reason"])
        if verdict["verdict"] != "accepted" or verdict["theorem"] != TARGETS[WEAK][0]:
            raise ValueError("Official checker did not accept the disproof")


def verify(slug):
    targets = TARGETS[slug]
    project = ROOT / "lean" / slug
    if slug == WEAK:
        return weak_tiling(project)
    prepare(project, full_cache=slug == CYCLIC)
    if slug == CYCLIC:
        run(project, "lake", "build", "+Papers.arxiv_2411_03854.Defs",
            "+Papers.arxiv_2411_03854.CyclicPdCertificate",
            "+PaperLib.NumberTheory.Cyclotomic.RamanujanSum")
        for part in ["FourierTable", "Fourier", "Convolution", "T1", "Witness", "Counterexample"]:
            path = "Papers/arxiv_2411_03854/CyclicPd" + part
            run(project, "lake", "env", "lean", "-o", f".lake/build/lib/lean/{path}.olean", path + ".lean")
        imports = ["Papers.arxiv_2411_03854.CyclicPdCounterexample"]
    elif slug == ICE:
        run(project, "lake", "build", "+ICE.Iff:olean")
        imports = ["ICE.Iff"]
    else:
        run(project, "lake", "build")
        files = ["Verify.lean"]
        if slug == REAL:
            files.append("VerifySix.lean")
        if slug == HMPS:
            files += ["VerifySmall.lean", "checks/Independence.lean"]
        imports = []
        for f in files:
            report = run(project, "lake", "env", "lean", f, capture=True)
            audit(report, [])
            imports += re.findall(r"(?m)^import ([\w.]+)", (project / f).read_text())
        if slug == HMPS:
            run(project, "lake", "env", "leanchecker", "-v", "Hmps")
    # Ask Lean again for the exact public names, independent of build log caching.
    with tempfile.TemporaryDirectory(dir=project, prefix="audit") as tmp:
        f = Path(tmp) / "Axioms.lean"
        f.write_text("".join(f"import {m}\n" for m in sorted(set(imports))) +
                     "".join(f"#print axioms {n}\n" for n in targets))
        report = run(project, "lake", "env", "lean", str(f.relative_to(project)), capture=True)
        audit(report, targets)


if __name__ == "__main__":
    verify(sys.argv[1])
