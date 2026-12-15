import collections
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPO = "wxy460/xu-graph-theory-lean"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
STATES = {"indexed", "defined", "stated", "corrected", "partial", "proved"}
KINDS = {"术语", "引理", "正文", "定理", "推论", "命题", "猜想", "例", "习题", "公式", "算法", "补充"}


def require(value, msg):
    if not value:
        raise ValueError(msg)


def read_table(name):
    with (ROOT / "catalog" / (name + ".tsv")).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check_catalog(sections, targets):
    starts = {s["section"]: int(s["page"]) for s in sections}
    require(len(starts) == len(sections), "duplicate section")
    major = [p for sec, p in starts.items() if sec.count(".") < 2]
    ids = set()
    for r in targets:
        i = r["id"]
        require(re.fullmatch("[a-z][a-z0-9.-]+", i) and i not in ids, f"invalid or duplicate id {i}")
        ids.add(i)
        sec = r["section"]
        require(sec in starts and sec.count(".") == 1, f"{i} unknown section {sec}")
        p = int(r["page"])
        end = min([q for q in major if q > starts[sec]] + [330])
        require(starts[sec] <= p <= end, f"{i} page {p} outside {sec}")
        require(r["kind"] in KINDS and r["state"] in STATES, f"{i} unknown kind or state")
        require(r["title"] or r["number"], f"{i} missing number or title")
        ds = r["declarations"].split()
        require(len(ds) == len(set(ds)), f"{i} duplicate declaration")
        require(all(re.fullmatch(r"Xu(\.[A-Za-z_][A-Za-z_0-9']*)+", d) for d in ds), f"{i} bad name")
        require((r["state"] == "indexed") == (not ds), f"{i} inconsistent state")
        require(not ds or (r["note"] and r["title"]), f"{i} missing explanation")
        require(r["kind"] != "猜想" or r["state"] not in {"proved", "corrected"}, f"{i} conjecture")
        require(r["kind"] not in {"定理", "引理", "推论", "命题", "公式", "习题"} or
                r["state"] != "defined", f"{i} not a definition")
    require({s for s in starts if s.count(".") == 1} == {t["section"] for t in targets},
            "section without targets")


def check_sources():
    paths = {p.relative_to(ROOT).as_posix(): p for p in (ROOT / "XuGraph").rglob("*.lean")}
    paths["XuGraph.lean"] = ROOT / "XuGraph.lean"
    reachable = set()
    def visit(path):
        if path in reachable:
            return
        reachable.add(path)
        content = paths[path].read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", content), f"{path} forbidden token")
        for mod in re.findall(r"^import (XuGraph\.[\w.]+)", content, re.MULTILINE):
            visit(mod.replace(".", "/") + ".lean")
    visit("XuGraph.lean")
    require(set(paths) == reachable, f"unimported modules {set(paths) - reachable}")


def export(names):
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "names").write_text("\n".join(sorted(names)) + "\n")
        subprocess.run(["lake", "env", "lean", "scripts/Export.lean"], cwd=ROOT,
                       check=True, env={**os.environ, "XUGRAPH_EXPORT": d})
        entries = json.loads((Path(d) / "verified.json").read_text())
        drawings = json.loads((Path(d) / "drawings.json").read_text())
        branches = json.loads((Path(d) / "branches.json").read_text())
        subdivision = json.loads((Path(d) / "subdivision.json").read_text())
        views = json.loads((Path(d) / "petersen.json").read_text())
        ramsey = json.loads((Path(d) / "ramsey.json").read_text())
        powers = json.loads((Path(d) / "powers.json").read_text())
        matrices = json.loads((Path(d) / "matrices.json").read_text())
        tours = json.loads((Path(d) / "tours.json").read_text())
        networks = json.loads((Path(d) / "networks.json").read_text())
        paths = json.loads((Path(d) / "paths.json").read_text())
        flows = json.loads((Path(d) / "flows.json").read_text())
        colors = json.loads((Path(d) / "colors.json").read_text())
        listPens = json.loads((Path(d) / "listPens.json").read_text())
        atlas = json.loads((Path(d) / "atlas.json").read_text())
        race = json.loads((Path(d) / "race.json").read_text())
        tait = json.loads((Path(d) / "tait.json").read_text())
        audit = json.loads((Path(d) / "audit.json").read_text())
        rimInk = json.loads((Path(d) / "rimInk.json").read_text())
        inkFlow = json.loads((Path(d) / "inkFlow.json").read_text())
        petAct = json.loads((Path(d) / "petAct.json").read_text())
        cirSteps = json.loads((Path(d) / "cirSteps.json").read_text())
        semi = json.loads((Path(d) / "semi.json").read_text())
        atom = json.loads((Path(d) / "atom.json").read_text())
        pairCut = json.loads((Path(d) / "pairCut.json").read_text())
        cay = json.loads((Path(d) / "cay.json").read_text())
        fr = json.loads((Path(d) / "fr.json").read_text())
        invol = json.loads((Path(d) / "invol.json").read_text())
        vt6 = json.loads((Path(d) / "vt6.json").read_text())
        boxDemo = json.loads((Path(d) / "boxDemo.json").read_text())
        boxCut = json.loads((Path(d) / "boxCut.json").read_text())
        boxRing = json.loads((Path(d) / "boxRing.json").read_text())
        swapShow = json.loads((Path(d) / "swapShow.json").read_text())
        altNet = json.loads((Path(d) / "altNet.json").read_text())
        swapFamily = json.loads((Path(d) / "swapFamily.json").read_text())
        portNet = json.loads((Path(d) / "portNet.json").read_text())
        portCut = json.loads((Path(d) / "portCut.json").read_text())
        rotateBits = json.loads((Path(d) / "rotateBits.json").read_text())
        portSwap = json.loads((Path(d) / "portSwap.json").read_text())
        cubeNet = json.loads((Path(d) / "cubeNet.json").read_text())
        cliqueNet = json.loads((Path(d) / "cliqueNet.json").read_text())
        lexNet = json.loads((Path(d) / "lexNet.json").read_text())
        distNet = json.loads((Path(d) / "distNet.json").read_text())
        polya = json.loads((Path(d) / "polya.json").read_text())
        hsNet = json.loads((Path(d) / "hsNet.json").read_text())
        dsNet = json.loads((Path(d) / "dsNet.json").read_text())
        triFlow = json.loads((Path(d) / "triFlow.json").read_text())
        kwFlow = json.loads((Path(d) / "kwFlow.json").read_text())
        nineGrid = json.loads((Path(d) / "nineGrid.json").read_text())
        quatNet = json.loads((Path(d) / "quatNet.json").read_text())
        orbitBox = json.loads((Path(d) / "orbitBox.json").read_text())
        edgeWalk = json.loads((Path(d) / "edgeWalk.json").read_text())
        orbitAudit = json.loads((Path(d) / "orbitAudit.json").read_text())
        grayLift = json.loads((Path(d) / "grayLift.json").read_text())
        satNet = json.loads((Path(d) / "satNet.json").read_text())
        tourLines = json.loads((Path(d) / "tourLines.json").read_text())
        twoMatch = json.loads((Path(d) / "twoMatch.json").read_text())
        delayed = json.loads((Path(d) / "delayed.json").read_text())
        splitSeven = json.loads((Path(d) / "splitSeven.json").read_text())
        sixMap = json.loads((Path(d) / "sixMap.json").read_text())
        shortPlane = json.loads((Path(d) / "shortPlane.json").read_text())
        ten_cases = json.loads((Path(d) / "tenCases.json").read_text())
        bands = json.loads((Path(d) / "bands.json").read_text())
        frame_cases = json.loads((Path(d) / "frameCases.json").read_text())
        square_cases = json.loads((Path(d) / "squareCases.json").read_text())
        axisCases = json.loads((Path(d) / "axisCases.json").read_text())
        total_tables = json.loads((Path(d) / "totalTables.json").read_text())
        fan = json.loads((Path(d) / "fan.json").read_text())
        edge_colors = json.loads((Path(d) / "edgeColors.json").read_text())
        diagonals = json.loads((Path(d) / "diagonals.json").read_text())
        path_colors = json.loads((Path(d) / "pathColors.json").read_text())
        kempe = json.loads((Path(d) / "kempe.json").read_text())
        hajos = json.loads((Path(d) / "hajos.json").read_text())
        matching = json.loads((Path(d) / "matching.json").read_text())
        puzzles = json.loads((Path(d) / "puzzles.json").read_text())
        mst = json.loads((Path(d) / "mst.json").read_text())
        counts = json.loads((Path(d) / "counts.json").read_text())
        vectors = json.loads((Path(d) / "vectors.json").read_text())
        duals = json.loads((Path(d) / "duals.json").read_text())
        dmp = json.loads((Path(d) / "dmp.json").read_text())
        grids = json.loads((Path(d) / "grids.json").read_text())
        faces = json.loads((Path(d) / "faces.json").read_text())
        circuit = json.loads((Path(d) / "circuit.json").read_text())
        alkanes = json.loads((Path(d) / "alkanes.json").read_text())
        figure25 = json.loads((Path(d) / "figure25.json").read_text())
        figure126 = json.loads((Path(d) / "figure126.json").read_text())
    result = {}
    for entry in entries:
        name = entry["name"]
        require(entry["module"].startswith("XuGraph."), f"{name} not in project")
        require(set(entry["axioms"]) <= AXIOMS, f"{name} unapproved axioms {entry['axioms']}")
        path = entry["module"].replace(".", "/") + ".lean"
        lines = (ROOT / path).read_text().splitlines()
        a, b = entry["start"], entry["end"]
        require(1 <= a <= b <= len(lines), f"{name} bad source range")
        source = "\n".join(lines[a - 1:b])
        require(name.rsplit(".", 1)[-1] in source, f"{name} stale source")
        result[name] = dict(entry, path=path, source=source)
    require(set(result) == set(names), "declaration list mismatch")
    return result, dict(drawings=drawings, views=views, branches=branches, subdivision=subdivision, ramsey=ramsey, figure126=figure126,
                        networks=networks, tours=tours, matrices=matrices, powers=powers,
                        figure25=figure25, alkanes=alkanes, vectors=vectors, counts=counts, mst=mst,
                        paths=paths, flows=flows, colors=colors, edgeColors=edge_colors, listPens=listPens, atlas=atlas, race=race, tait=tait, audit=audit, rimInk=rimInk, inkFlow=inkFlow, petAct=petAct, cirSteps=cirSteps, semi=semi, atom=atom, pairCut=pairCut, cay=cay, fr=fr, invol=invol, vt6=vt6, boxDemo=boxDemo, boxCut=boxCut, boxRing=boxRing, swapShow=swapShow, altNet=altNet, swapFamily=swapFamily, portNet=portNet, portCut=portCut, rotateBits=rotateBits, portSwap=portSwap, cubeNet=cubeNet, cliqueNet=cliqueNet, lexNet=lexNet, distNet=distNet, polya=polya, hsNet=hsNet, dsNet=dsNet, triFlow=triFlow, kwFlow=kwFlow, nineGrid=nineGrid, quatNet=quatNet, orbitBox=orbitBox, edgeWalk=edgeWalk, orbitAudit=orbitAudit, grayLift=grayLift, satNet=satNet, tourLines=tourLines, twoMatch=twoMatch, delayed=delayed, splitSeven=splitSeven, sixMap=sixMap, shortPlane=shortPlane, frameCases=frame_cases, squareCases=square_cases, bands=bands, tenCases=ten_cases, axisCases=axisCases, totalTables=total_tables, fan=fan, diagonals=diagonals, pathColors=path_colors, kempe=kempe, hajos=hajos, matching=matching, puzzles=puzzles, circuit=circuit, faces=faces, grids=grids, duals=duals, dmp=dmp)


def validate_evidence(targets, decls):
    for row in targets:
        names = row["declarations"].split()
        kinds = {decls[n]["kind"] for n in names}
        state = row["state"]
        if state in {"proved", "corrected"}:
            require("theorem" in kinds, f"{row['id']} no theorem")
        if state in {"defined", "stated"}:
            require(kinds & {"def", "structure", "inductive"}, f"{row['id']} missing definition")
        if state == "stated":
            require(any(decls[n]["signature"].endswith("Prop") for n in names),
                    f"{row['id']} no proposition")


def build():
    sections, targets = read_table("sections"), read_table("targets")
    check_catalog(sections, targets)
    check_sources()
    subprocess.run(["lake", "build"], check=True, cwd=ROOT)
    decls, figures = export({d for t in targets for d in t["declarations"].split()})
    validate_evidence(targets, decls)
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "XuGraph", "XuGraph.lean"], cwd=ROOT).returncode:
        rev = "local"
    data = dict(repo=REPO, rev=rev, toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                pdfOffset=17, **figures, sections=sections, targets=targets, declarations=decls)
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    src = ROOT / "web"
    out = ROOT / "_site"
    out.mkdir(exist_ok=True)
    template = (src / "index.html").read_text()
    html = template.replace("/*CSS*/", (src / "site.css").read_text())
    html = html.replace("/*APP*/", (src / "site.js").read_text())
    html = html.replace("/*DATA*/", raw.replace("<", "\\u003c").replace("&", "\\u0026"))
    for name in ["index.html", "targets.html"]:
        (out / name).write_text(html, encoding="utf-8")
    (out / "catalog.json").write_text(raw + "\n", encoding="utf-8")
    print(rev, len(targets), "items", len(decls), "declarations",
          dict(collections.Counter(t["state"] for t in targets)))


if __name__ == "__main__":
    build()
