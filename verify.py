"""Verify the Minimax Universality source release. Python 3.9+ and Lean via Lake."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PROJECTS = {
    "matrix-games": ("4.19.0", "Extensions/FullTheoryAxiomAudit.lean"),
    "bernoulli-tie-rates": ("4.33.0", "DiscreteRateAxiomAudit.lean"),
}
SUPPLEMENTARY_AUDITS = {
    "matrix-games": ["CoreTheoryAxiomAudit.lean"],
    "bernoulli-tie-rates": ["UpstreamBernoulliAxiomAudit.lean", "RademacherAxiomAudit.lean"],
}
CHECK_FILES = {
    "matrix-games": {"CoreTheoryAxiomAudit.lean", "Extensions/FullTheoryAxiomAudit.lean", "KernelReplay.lean"},
    "bernoulli-tie-rates": {"DiscreteRateAxiomAudit.lean", "RademacherAxiomAudit.lean", "UpstreamBernoulliAxiomAudit.lean", "KernelReplay.lean"},
}


def require(condition, error):
    if not condition:
        raise RuntimeError(error)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_lists(project):
    name = project.name
    modules, imports = set(), set()
    sources = []
    for current, dirs, files in os.walk(project):
        dirs[:] = [d for d in dirs if d not in {".lake", ".git", "__pycache__"}]
        sources.extend(Path(current) / f for f in files if f.endswith(".lean"))
    for source in sources:
        relative = source.relative_to(project)
        if relative.as_posix() in CHECK_FILES[name]:
            continue
        parts = relative.with_suffix("").parts
        if parts[0] in {"Extensions", "upstream"}:
            parts = parts[1:]
        module = ".".join(parts)
        require(module not in modules, f"Duplicate module: {module}")
        modules.add(module)
        for line in source.read_text("utf-8-sig").splitlines():
            match = re.match(r"^(?:public\s+|private\s+)?import\s+([\w.]+)\s*(?:--.*)?$", line)
            if match:
                imports.add(match[1])
    return sorted(modules), sorted(imports - modules)


def read_index(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        rows = list(csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    require(rows and rows[0] == ["module", "declaration", "proposition"], f"Bad index header: {path}")
    require(all(len(row) == 3 and all(row) for row in rows[1:]), f"Malformed index: {path}")
    keys = [r[1] for r in rows[1:]]
    require(len(keys) == len(set(keys)) > 0, f"Empty or duplicate theorem records: {path}")
    return rows[1:]


def integrity():
    manifest = json.loads((ROOT / "verification/source-checksums.json").read_text("utf-8"))
    with (ROOT / "docs/file-name-concordance.tsv").open(encoding="utf-8", newline="") as stream:
        records = list(csv.DictReader(stream, delimiter="\t"))
    names = [r["repository_path"] for r in records]
    require(len(names) == len({n.casefold() for n in names}), "Duplicate path in filename concordance")
    require(set(names) == set(manifest) | {"verification/source-checksums.json"},
            "The filename concordance and the source manifest disagree")
    for relative, expected in manifest.items():
        path = ROOT / relative
        require(path.is_file() and digest(path) == expected, f"Changed or missing file: {relative}")
    for name in PROJECTS:
        folder = ROOT / "proofs" / name
        modules, imports = source_lists(folder)
        for filename, names in [("theorem-modules.txt", modules), ("external-imports.txt", imports)]:
            require((folder / filename).read_text().splitlines() == names, f"Source inventory mismatch: {name}/{filename}")
    fair = ROOT / "proofs" / "bernoulli-tie-rates"
    blobs = json.loads((fair / "provenance/upstream-git-blobs.json").read_text("utf-8"))
    require(set(blobs) == {p.relative_to(fair / "upstream").as_posix()
                           for p in (fair / "upstream/Submission").rglob("*.lean")} | {"Submission.lean"},
            "The upstream proof tree and its blob manifest disagree")
    for file, expected in blobs.items():
        data = (fair / "upstream" / file).read_bytes()
        actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        require(actual == expected, f"Upstream Git blob mismatch: {file}")
    for relative in manifest:
        if relative.endswith(".pdf"):
            continue
        text = (ROOT / relative).read_text(encoding="utf-8-sig")
        require(not re.search(r"[\u3400-\u9fff\uf900-\ufaff]", text), f"Language check: {relative}")
        if relative.endswith(".md"):
            for target in re.findall(r"\]\(([^)\s]+)\)", text):
                target = target.split("#")[0]
                if target and "://" not in target:
                    require(((ROOT / relative).parent / target).is_file(), f"Broken link in {relative}: {target}")
    print(f"Release integrity verified for {len(manifest)} files and {len(blobs)} pinned upstream proof blobs.", flush=True)


def run_logged(args, folder, env, path):
    print(f"{folder.name}: {' '.join(map(str, args))}", flush=True)
    with path.open("wb") as out:
        result = subprocess.run(args, cwd=folder, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        lines = path.read_bytes().decode("utf-8", errors="replace").splitlines()[-12:]
        raise RuntimeError(f"Command failed with status {result.returncode}. See {path}\n" + "\n".join(lines))
    return path.read_text(encoding="utf-8-sig", errors="replace")


def verify_project(name, lake, output, fetch):
    project = ROOT / "proofs" / name
    version, audit = PROJECTS[name]
    env = os.environ.copy()
    if lake != "lake":
        lake = str(Path(lake).resolve())
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    env["GAME_REPLAY_INPUT"] = str(project)
    index = output / f"{name}-theorems.tsv"
    expected_rows = read_index(ROOT / "verification" / name / "theorem-statements.tsv")
    env["GAME_THEOREM_INDEX"] = str(index)
    if fetch:
        run_logged([lake, "exe", "cache", "get"], project, env, output / f"{name}-cache.log")
    observed = run_logged([lake, "env", "lean", "--version"], project, env, output / f"{name}-version.log")
    require(re.search(r"version\s+" + re.escape(version) + r"(?![.\d])", observed), f"Expected Lean {version}: {observed}")
    run_logged([lake, "build"], project, env, output / f"{name}-build.log")
    for source in SUPPLEMENTARY_AUDITS[name]:
        run_logged([lake, "env", "lean", source], project, env,
                   output / f"{name}-{Path(source).stem}.log")
    first = run_logged([lake, "env", "lean", audit], project, env, output / f"{name}-axioms.log")
    audited = re.search(r"Verified (\d+) theorem declarations", first)
    require(audited, "The axiom audit did not report a declaration count")
    replay = run_logged([lake, "env", "lean", "KernelReplay.lean"], project, env, output / f"{name}-kernel.log")
    require("PANIC at " not in replay, "Lean reported a panic during kernel replay")
    replayed = re.search(r"Kernel replay passed for (\d+) theorems in (\d+) source modules", replay)
    require(replayed and replayed[1] == audited[1], "Kernel replay and axiom audit do not agree")
    rows = read_index(index)
    require(len(rows) == int(replayed[1]), "Kernel replay and printed propositions do not agree")
    require(rows == expected_rows, "Released proposition index differs")
    print(f"{name}: {len(rows)} theorem propositions match the release.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fetch", action="store_true", help="fetch the official mathlib caches before building")
    cli.add_argument("--source-only", action="store_true", help="check files, upstream proof blobs and finite examples")
    cli.add_argument("--project", choices=["all", *PROJECTS], default="all")
    cli.add_argument("--lake419", default="lake", help="optional explicit Lake 4.19 executable")
    cli.add_argument("--lake433", default="lake", help="optional explicit Lake 4.33 executable")
    cli.add_argument("--output", type=Path, default=ROOT / "check-results", help="directory for this run's logs")
    options = cli.parse_args()
    integrity()
    output = options.output.resolve()
    if output == ROOT or ROOT in output.parents:
        safe = ROOT / "check-results"
        require(output == safe or safe in output.parents,
                "Choose an output directory outside the release or under its check-results directory.")
    protected = {(ROOT / p).resolve() for p in json.loads((ROOT / "verification/source-checksums.json").read_text("utf-8"))}
    protected.add((ROOT / "verification/source-checksums.json").resolve())
    products = ["finite-checks.txt"]
    for name in PROJECTS:
        products.extend(f"{name}-{suffix}" for suffix in
                        ["cache.log", "version.log", "build.log", "axioms.log", "kernel.log", "theorems.tsv"])
        products.extend(f"{name}-{Path(source).stem}.log" for source in SUPPLEMENTARY_AUDITS[name])
    for filename in products:
        candidate = output / filename
        require(candidate.resolve() not in protected and
                (not candidate.exists() or candidate.stat().st_nlink == 1),
                f"Output aliases an existing evidence file or hard link: {candidate}")
    output.mkdir(parents=True, exist_ok=True)
    finite = run_logged([sys.executable, "-E", str(ROOT / "review/finite_game_checks.py")], ROOT, os.environ.copy(),
                        output / "finite-checks.txt")
    expected = (ROOT / "review/finite-game-checks.txt").read_text(encoding="utf-8-sig")
    require(finite.splitlines() == expected.splitlines(), "Exact finite checks differ from the released record")
    if not options.source_only:
        for name in PROJECTS if options.project == "all" else [options.project]:
            verify_project(name, options.lake419 if name == "matrix-games" else options.lake433, output, options.fetch)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
