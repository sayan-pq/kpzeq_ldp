"""Verify the correction note and the original counterexamples. Render the corrected DAG."""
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
    "cited": ("#efe6ff", "#674498"),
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
        status = nodes[key]["status"]
        if status not in COLORS or bool(nodes[key]["witness"]) != (status == "proved"):
            raise ValueError(f"Invalid evidence for {key}")
    for key in TopologicalSorter(edges).static_order():
        if nodes[key]["status"] == "proved":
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


def read_corrections(nodes):
    with (GRAPH / "corrections.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if [row["item"] for row in rows] != [str(i) for i in range(1, 8)]:
        raise ValueError("Expected the seven corrections in note order")
    for field in ("printed", "refutation", "corrected"):
        if len({row[field] for row in rows}) != len(rows):
            raise ValueError(f"Duplicate {field} in the correction note")
    for row in rows:
        if row["printed"] in nodes or nodes.get(row["corrected"], {}).get("status") != "proved":
            raise ValueError(f"Expected a proved replacement for {row['printed']}")
    return rows


def locate_declarations(nodes, corrections):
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
    expected = nodes.keys() | {row["printed"] for row in corrections}
    if statements != expected:
        raise ValueError(f"Statement inventory mismatch: {statements ^ expected}")
    return locations


def check_lean(nodes, corrections):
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

    def prop(name):
        return name + levels.get(name, "")

    for name, row in nodes.items():
        commands.append(f"example : Prop := {prop(name)}")
        audited.add(name)
        if witness := row["witness"]:
            commands.append(f"example : {prop(name)} := {witness}")
            audited.add(witness)

    # The order and types in the map must match the single Lean theorem for the note.
    conjunction = " ∧ ".join(prop(row["corrected"]) for row in corrections)
    commands.append(f"example : {conjunction} := correctionNote_checked")
    audited.update({"correctionNote_checked", "zeroMoment_integral"})
    for row in corrections:
        name, witness = row["printed"], row["refutation"]
        commands.append(f"example : ¬ {prop(name)} := {witness}")
        audited.update({name, witness})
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


def render(nodes, edges, locations, corrections):
    by_name = {row["corrected"]: row for row in corrections}
    pdf = "../docs/kpz-corrections.pdf"

    def link(name):
        return f"[{name}]({locations[name]})"

    def note_link(row):
        return f"[Note {row['item']}]({pdf}#page={row['note_page']})"

    dot = [
        "digraph DasTsai {",
        '  graph [rankdir=TB, bgcolor="white", pad=0.3, nodesep=0.25, ranksep=0.55, '
        'fontname="DejaVu Sans", fontsize=16, labelloc=t, label="Das–Tsai  ·  1910.09271v2'
        '  |  Corrected proof dependencies  ·  Numbers 1–7 follow the correction note"];',
        '  node [shape=box, style="rounded,filled", fontname="DejaVu Sans", '
        'fontsize=11, margin="0.12,0.08", penwidth=1.2];',
        '  edge [color="#8795a8", arrowsize=0.6];',
    ]
    table = [
        "# Corrected statement index", "",
        "Page and equation numbers follow [arXiv v2](https://arxiv.org/pdf/1910.09271v2). "
        "The [dependency graph](dependencies.svg) incorporates all seven items in the "
        f"[correction note]({pdf}). Lean checks them together in {link('correctionNote_checked')}.", "",
        "## Corrections", "",
        "| Note | Corrected statement | Lean proof |",
        "| --- | --- | --- |",
    ]
    archive = [
        "# Original formulations", "",
        "Each row pairs a printed formulation from [arXiv v2](https://arxiv.org/pdf/1910.09271v2) "
        f"with its checked counterexample and the replacement in the [correction note]({pdf}). "
        "The [proof graph](dependencies.svg) uses the corrected statements. The audit checks both versions.", "",
        "| Note | Original formulation | Proof of negation | Corrected statement |",
        "| --- | --- | --- | --- |",
    ]
    for row in corrections:
        name = row["corrected"]
        table.append(f"| {note_link(row)} | {link(name)} | {link(nodes[name]['witness'])} |")
        archive.append(f"| {note_link(row)} | {link(row['printed'])} | {link(row['refutation'])} "
                       f"| {link(name)} |")
    table.extend([
        "", f"For the omitted endpoint of Lemma 1.4, {link('zeroMoment_integral')} identifies "
        "the integral with the probability of a positive value. "
        "The [original formulations](printed.md) have a separate record of the counterexamples.",
        "", "## All statements", "",
        "Arrows run from prerequisites to results. See the [status key](../README.md#reading-the-graph).", "",
        "| Paper | Page | Equations | Lean proposition | Status and evidence |",
        "| --- | --- | --- | --- |",
    ])
    for name, row in nodes.items():
        status, witness = row["status"], row["witness"]
        fill, border = COLORS[status]
        eq = row["equations"].replace(" ", ", ").replace("-", "–").replace("–int", "-int")
        paper = row["paper"]
        note = by_name.get(name)
        prefix = f"Note {note['item']}  ·  " if note else ""
        caption = paper + "\n" + prefix + (eq + "  ·  " if eq else "") + status
        # A dark green fill makes the seven proved replacements easy to find at low zoom.
        ink = border
        if note:
            fill, ink = border, "white"
        label = json.dumps(caption, ensure_ascii=False)
        dot.append(f'  "{name}" [label={label}, tooltip="KPZLDP.{name}", '
                   f'fillcolor="{fill}", color="{border}", fontcolor="{ink}"];')
        proof = " " + link(witness) if witness else ""
        if note:
            paper = note_link(note) + " · " + paper
        table.append(f'| {paper} | {row["page"]} | {eq} | {link(name)} | {status}{proof} |')
    # Align the background and discussion with related steps of the long proof.
    # These are layout constraints only. They introduce no extra dependencies.
    aligned = [
        "airyPrimitive phasePeak",
        "airyBounds variationalFamily",
        "phaseGap saddleEstimates remark1_1 nonuniqueness variationalRate",
        "lemma2_2 truncatedSaddle eq2_23Corrected gaussianCutoff",
        "lemma2_3 kernelCalculus lemma2_1",
        "kernelOperators continuousVersion remark2_4",
        "eq3_5Corrected positiveSHE mildEquation deltaInitial",
        "integralRemainder lowerTailSpeed mildUniqueness",
        "traceFormulas fixedPointBound lemma3_1",
        "traceSplit cycleBound betaIntegral",
        "lemma4_1 minorDifferentiation wedgeExpansion proposition4_2 leadingIntegral",
        "lemma4_4 fredholmInput leadingTail",
        "spectralExpansion smoothedIdentities gueLimit finiteMoments multinomialSum summationBound",
        "proposition4_5 exponentialReduction exponentCases exponentGaps fractionalPositive",
        "proposition4_6 proposition3_2",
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
    # Check the actual SVG graph, including the direction of each prerequisite.
    groups = list(root.iter("{http://www.w3.org/2000/svg}g"))

    def titles(kind):
        return Counter(g.findtext("{http://www.w3.org/2000/svg}title")
                       for g in groups if g.get("class") == kind)

    arrows = [f"{dep}->{name}" for name, deps in edges.items() for dep in deps]
    if titles("node") != Counter(nodes.keys()) or titles("edge") != Counter(arrows):
        raise ValueError("Rendered graph differs from source")
    (GRAPH / "dependencies.dot").write_text(source)
    (GRAPH / "dependencies.svg").write_text(svg)
    (GRAPH / "index.md").write_text("\n".join(table) + "\n")
    (GRAPH / "printed.md").write_text("\n".join(archive) + "\n")
    print(f"Checked {len(corrections)} corrections and their original counterexamples")
    print(f"Checked {len(nodes)} statements and {len(arrows)} edges")
    print(dict(Counter(row["status"] for row in nodes.values())))


if __name__ == "__main__":
    verify_frozen()
    nodes, edges = read_rows()
    corrections = read_corrections(nodes)
    locations = locate_declarations(nodes, corrections)
    check_lean(nodes, corrections)
    render(nodes, edges, locations, corrections)
