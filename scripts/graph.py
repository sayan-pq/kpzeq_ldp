"""Check the Das–Tsai statement inventory against the built library and render the DAG."""
from collections import Counter
import csv
import hashlib
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "graph"
COLORS = {
    "proved": ("#def6ed", "#107256"),
    "reduction": ("#dceaff", "#2555a0"),
    "open": ("#f8fafc", "#475569"),
    "cited": ("#efe6ff", "#674498"),
    "repair": ("#fff3ce", "#90590d"),
    "refuted": ("#ffe3e4", "#ad2438"),
    "review": ("#ffede0", "#9e4813"),
    "heuristic": ("#f2f0ed", "#695f58"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify_frozen():
    # Original sources at 9e8ef1b, including the independent reference and comparator.
    lines = (ROOT / "Verification/frozen.sha256").read_text().splitlines()
    for line in lines:
        digest, filename = line.split("  ", 1)
        if hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Changed frozen source: {filename}")
    print(f"Matched {len(lines)} frozen sources at 9e8ef1b")


def read_rows():
    with (GRAPH / "statements.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    nodes = {row["declaration"]: row for row in rows}
    if len(nodes) != len(rows):
        raise ValueError("Duplicate declaration")
    edges = {key: row["prerequisites"].split() for key, row in nodes.items()}
    for key, deps in edges.items():
        if len(set(deps)) != len(deps) or set(deps) - nodes.keys():
            raise ValueError(f"Bad prerequisites for {key}: {deps}")
        if any(nodes[dep]["status"] in {"refuted", "review"} for dep in deps):
            raise ValueError(f"{key} relies on a disputed display")
    for key in TopologicalSorter(edges).static_order():
        if nodes[key]["status"] in {"proved", "refuted"}:
            missing = [dep for dep in edges[key] if nodes[dep]["status"] != "proved"]
            if missing:
                raise ValueError(f"Unproved prerequisites of {key}: {missing}")
    expected = {f"{s}.{i}" for s, last in enumerate((16, 25, 16, 33, 4), 1)
                for i in range(1, last + 1)} | {"1.6-int"}
    seen = set()
    for row in rows:
        for ref in row["equations"].split():
            if "-" not in ref or ref.endswith("-int"):
                seen.add(ref)
                continue
            start, end = ref.split("-")
            section, first = start.split(".")
            last_section, last = end.split(".")
            if last_section != section or int(last) < int(first):
                raise ValueError(f"Invalid equation range {ref}")
            seen.update(f"{section}.{i}" for i in range(int(first), int(last) + 1))
    if expected != seen:
        raise ValueError(f"Equation inventory mismatch: {seen ^ expected}")
    return nodes, edges


def locate_declarations(nodes):
    locations = {}
    statements = set()
    for path in sorted((ROOT / "KPZLDP").glob("*.lean")):
        for line, text in enumerate(path.read_text().splitlines(), 1):
            match = re.match(r"^(?:def|theorem) (\S+)", text)
            if match:
                name = match.group(1)
                locations[name] = f"../KPZLDP/{path.name}#L{line}"
                if text.startswith(f"def {name} : Prop :="):
                    statements.add(name)
    if statements != nodes.keys():
        raise ValueError(f"Statement inventory mismatch: {statements ^ nodes.keys()}")
    return locations


def check_lean(nodes, edges):
    commands = ["import KPZLDP", "open KPZLDP",
                "example : theorem1_2aStar → theorem1_2 := main_of_star",
                "example : theorem1_2a → theorem1_2b := ldp_of_moments"]
    commands.append("example : fredholmInput → wedgeExpansion → lemma4_4 → proposition4_5 → "
                    "proposition4_6 → leadingIntegral → lemma2_2 → leadingTail → theorem1_2 "
                    ":= main_of_estimates")
    commands.append("example : fredholmInput → airyBounds → saddleEstimates → traceFormulas → "
                    "wedgeExpansion → lemma4_4 → spectralExpansion → theorem1_2 "
                    ":= main_of_analytic_inputs")
    commands.append("example : fredholmInput → airyBounds → traceFormulas → wedgeExpansion → "
                    "lemma4_4 → spectralExpansion → theorem1_2 := main_of_operator_inputs")
    commands.append("example : fredholmInput → traceFormulas → wedgeExpansion → "
                    "lemma4_4 → spectralExpansion → theorem1_2 := main_of_fredholm_and_traces")
    commands.append("example : fredholmInput → lemma2_1 → wedgeExpansion → "
                    "lemma4_4 → spectralExpansion → theorem1_2 := main_of_gram_and_exterior")
    commands.extend(["example : lemma2_1 → ¬ eq3_5Printed := printed_factor_incompatible_with_gram",
                     "example : lemma2_1 → lemma3_1 := lemma3_1_of_gram"])
    commands.append("example : fredholmInput → lemma2_1 → wedgeExpansion → "
                    "spectralExpansion → theorem1_2 := main_of_gram_and_spectral")
    commands.append("example : fredholmInput → lemma2_1 → wedgeExpansion → "
                    "theorem1_2 := main_of_gram_and_wedges")
    commands.append("example : fredholmInput → lemma2_1 → wedgeExpansion → "
                    "theorem1_2aStar := refined_of_gram_and_wedges")
    commands.extend(["example : fredholmInput → wedgeExpansion → theorem1_2 := main_of_fredholm_and_wedges",
                     "example : fredholmInput → wedgeExpansion → theorem1_2aStar := refined_of_fredholm_and_wedges"])
    commands.extend(["example : fredholmInput → theorem1_2 := main_of_fredholm",
                     "example : fredholmInput → theorem1_2aStar := refined_of_fredholm"])
    audited = {"refined_of_fredholm", "main_of_fredholm", "fredholm_series",
               "refined_of_fredholm_and_wedges", "main_of_fredholm_and_wedges",
               "refined_of_gram_and_wedges", "main_of_gram_and_wedges", "main_of_gram_and_spectral", "printed_factor_incompatible_with_gram", "lemma3_1_of_gram", "K_deriv",
               "main_of_gram_and_exterior", "main_of_fredholm_and_traces", "main_of_star", "ldp_of_moments", "main_of_estimates", "main_of_analytic_inputs",
               "main_of_operator_inputs"}
    # The counterexamples specialize the quantified spaces to Type 0.
    levels = {"lemma1_4": ".{0}", "fractionalPositive": ".{0}", "remark1_1": ".{0}",
              "lemma4_3": ".{0,0}", "cycleBound": ".{0,0}", "fixedPointBound": ".{0,0}"}
    for name, row in nodes.items():
        status, witness = row["status"], row["witness"]
        if status not in COLORS or bool(witness) != (status in {"proved", "refuted", "reduction"}):
            raise ValueError(f"Invalid evidence for {name}")
        statement = name + levels.get(name, "")
        commands.append(f"example : Prop := {statement}")
        audited.add(name)
        if witness:
            goal = statement
            if status == "refuted":
                goal = "¬ " + statement
            if status == "reduction":
                required = [dep for dep in edges[name] if nodes[dep]["status"] != "proved"]
                goal = " → ".join(required + [name])
            commands.append(f"example : {goal} := {witness}")
            audited.add(witness)
    commands.extend(f"#print axioms KPZLDP.{name}" for name in sorted(audited))
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                            input="\n".join(commands) + "\n", capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr + result.stdout[:3000])
    checked = set()
    for line in result.stdout.splitlines():
        match = re.match(r"'KPZLDP\.(\w+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match:
            raise RuntimeError(f"Unexpected Lean output: {line}")
        checked.add(match.group(1))
        axioms = set((match.group(2) or "").split(", ")) - {""}
        if axioms - ALLOWED:
            raise ValueError(f"Unexpected axiom dependency: {line}")
    if checked != audited:
        raise ValueError(f"Incomplete axiom audit: {audited ^ checked}")


def render(nodes, edges, locations):
    dot = [
        "digraph DasTsai {",
        '  graph [rankdir=TB, bgcolor="white", pad=0.3, nodesep=0.25, ranksep=0.55, '
        'fontname="DejaVu Sans", fontsize=16, labelloc=t, label="Das–Tsai  ·  1910.09271v2'
        '  |  Prerequisites point to results"];',
        '  node [shape=box, style="rounded,filled", fontname="DejaVu Sans", '
        'fontsize=11, margin="0.12,0.08", penwidth=1.2];',
        '  edge [color="#8795a8", arrowsize=0.6];',
    ]
    table = [
        "# Statement index", "",
        "The page and equation numbers refer to [arXiv v2](https://arxiv.org/pdf/1910.09271v2). "
        "Arrows in the [graph](dependencies.svg) run from prerequisites to results. "
        "See the [status key](../README.md#reading-the-graph).", "",
        "| Paper | Page | Equations | Lean proposition | Status and evidence |",
        "| --- | --- | --- | --- | --- |",
    ]
    for name, row in nodes.items():
        status, witness = row["status"], row["witness"]
        fill, border = COLORS[status]
        eq = row["equations"].replace(" ", ", ").replace("-", "–").replace("–int", "-int")
        paper = row["paper"]
        caption = paper + "\n" + (eq + "  ·  " if eq else "") + status
        label = json.dumps(caption, ensure_ascii=False)
        dot.append(f'  "{name}" [label={label}, tooltip="KPZLDP.{name}", '
                   f'fillcolor="{fill}", color="{border}", fontcolor="{border}"];')
        proof = f" [{witness}]({locations[witness]})" if witness else ""
        table.append(f'| {paper} | {row["page"]} | {eq} | [{name}]({locations[name]}) | {status}{proof} |')
    # Align the background and discussion with related steps of the long proof.
    # These are layout constraints only. They introduce no extra dependencies.
    aligned = [
        "airyPrimitive phasePeak eq1_15Printed",
        "airyBounds variationalFamily",
        "phaseGap saddleEstimates remark1_1 nonuniqueness variationalRate",
        "lemma2_2 truncatedSaddle gaussianCutoff",
        "lemma2_3 eq2_23Printed kernelCalculus lemma2_1",
        "kernelOperators continuousVersion remark2_4",
        "integralRemainder positiveSHE mildEquation deltaInitial",
        "lemma3_1 eq3_5Printed lowerTailSpeed mildUniqueness",
        "traceFormulas fixedPointBound lemma4_3",
        "traceSplit eq4_5Printed cycleBound betaIntegral",
        "lemma4_1 minorDifferentiation wedgeExpansion proposition4_2 leadingIntegral",
        "lemma4_4 fredholmInput leadingTail",
        "spectralExpansion smoothedIdentities gueLimit lemma1_4 finiteMoments multinomialSum summationBound",
        "proposition4_5 exponentialReduction exponentCases exponentGaps fractionalPositive",
        "proposition4_6 eq4_19Printed proposition3_2",
        "integratedBound differentiatedExpansion truncation leadingSplit",
        "weightedSummability higherSeriesBound firstError",
        "integratedSeries proposition4_7",
        "decomposition",
        "theorem1_2aStar",
        "theorem1_2a tiltedTails",
        "eq5_3 eq5_4 negativeExponents integerMoments",
        "tiltedConcentration eq5_2 markovBound",
        "lowerWithSlack eq5_1 legendre",
        "ldpLower ldpUpper",
        "theorem1_2b spatialLaw proxyAsymptotic",
        "theorem1_2 strictUpperTail",
    ]
    for group in aligned:
        for key in group.split():
            if key not in nodes:
                raise ValueError(f"Unknown layout entry {key}")
        dot.append("  { rank=same; " + "; ".join(group.split()) + "; }")
    for name, deps in edges.items():
        for dep in deps:
            dot.append(f'  "{dep}" -> "{name}";')
    dot.append("}")
    source = "\n".join(dot) + "\n"
    svg = subprocess.run(["dot", "-Tsvg"], input=source, text=True, capture_output=True, check=True).stdout
    root = ET.fromstring(svg)
    elements = Counter(group.get("class") for group in root.iter("{http://www.w3.org/2000/svg}g"))
    if elements["node"] != len(nodes) or elements["edge"] != sum(map(len, edges.values())):
        raise ValueError("Rendered graph differs from source")
    (GRAPH / "dependencies.dot").write_text(source)
    (GRAPH / "dependencies.svg").write_text(svg)
    (GRAPH / "index.md").write_text("\n".join(table) + "\n")
    print(f'Checked {elements["node"]} statements and {elements["edge"]} edges')
    print(dict(Counter(row["status"] for row in nodes.values())))


if __name__ == "__main__":
    verify_frozen()
    nodes, edges = read_rows()
    locations = locate_declarations(nodes)
    check_lean(nodes, edges)
    render(nodes, edges, locations)
