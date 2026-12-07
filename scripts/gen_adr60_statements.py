"""Generate Test/Adr60Statements.lean (ADR 0060, milestone 3: the signed texts, machine-checked).

The signed texts are the ADR's Lean blocks (notes/decisions/0060-m3-k1.md): Appendix A parts 1-2 (the draft
v2, `Draft.lean`), part 3 (v4), part 4 (v5), and the amendment blocks of §11ah, §11at and §11bb, in that order; a
later block's declaration of a name supersedes an earlier one's. Each block is re-emitted in its own namespace
(the draft namespace `Risch.AlgC.M3D` read as `Risch.AlgC.M3`), with its `variable`, `open`, `section` and option
lines, and every declaration renamed `<name>_A60`, so that a block's references still resolve to the
repository's names:

* a theorem copy is the signed text, proved by the repository theorem of the same name and pinned by `#same_type`
  and `#same_binders`;
* a definition copy is the signed text, pinned to the repository's by `pin_def` (`rfl`, or the equation lemma);
* a structure copy is pinned by `#same_inductive`.

Docstrings and the drafts' proofs are not copied (not compared). Names the repository does not declare are listed
in SKIP with the reason. Negative control: scripts/test_adr60_statements.py. The machinery is
Test/Adr59Statements.lean's.
"""
import re
import sys
from pathlib import Path

W = Path(__file__).resolve().parent.parent
ADR = (W / "notes/decisions/0060-m3-k1.md").read_text().split("\n")

# (tag, heading that the block follows, index of the block after it): located by heading, not line numbers
BLOCKS = [
    ("A12", "## Appendix A: the Lean draft", 0),
    ("A3", "## Appendix A part 3", 0),
    ("A4", "## Appendix A part 4", 0),
    ("11ah", "### 11ah.", 0),
    ("11ah2", "### 11ah.", 1),
    ("11at", "### 11at.", 0),
    ("11bb", "### 11bb.", None),  # every Lean block of §11bb
]
NSMAP = {"Risch.AlgC.M3D": "Risch.AlgC.M3"}
# signed names the library declares under another name (draft names in §11at)
RENAME = {"rebuildInfK3c": "Risch.AlgC.M3.rebuildInfK3", "supportNK3c": "Risch.AlgC.M3.supportNK3",
          "lenInf3_resDivNFU3_draft": "Risch.AlgC.M3.lenInf3_resDivNFU3"}
# differences from the signed text with no recorded amendment (the lead's rule, 2026-12-07): held out of the check,
# pin unchanged, for the lead's decision (ADR 0060 §11bc)
FINDINGS = {
    "fibreInfOf3": "M3-D12's body (S2, 3bec2d6d) replaced Appendix A's stand-in `fibreInfOf C`; no sign-off of the "
                   "body is recorded (§9.6: body owed with S2; §11ac signs M3-D12b against it)",
    "lenInf3_resDivNFU3_draft": "§11at's call-site lemma: the library has `(F : FactorDeliverable)` and `{f : PQ}`; "
                                "the signed BodyV2 block itself calls it as `lenInf3_resDivNFU3 F2 inp i h hf`",
}
# signed names not in the library, with the reason (each checked elsewhere)
SKIP = {
    "integrateK1": "§11at's BodyV2 reference form, superseded by BodyV3's integrateK1V2 (§11az, §11bb)",
    **{n: "Appendix A part 3's signed test, in Test/Adr60S4Tests.lean" for n in [
        "infDatumK1_x4", "infDatumK1_x3", "spec_x4", "spec_x3", "forged_missing", "forged_e_succ",
        "forged_e_pred", "forged_not_sep", "forged_not_sep_count", "forged_z_y", "infDatumK1_x3n2",
        "orderTop_powN2_ne_one", "forged_not_unif", "forged_swap", "forged_off_curve"]},
}


def lean_blocks_after(heading, which):
    i = next(k for k, l in enumerate(ADR) if l.startswith(heading))
    end = next((k for k in range(i + 1, len(ADR)) if ADR[k].startswith("## ") or
                (ADR[k].startswith("### ") and heading.startswith("###"))), len(ADR))
    out, k = [], i + 1
    while k < end:
        if ADR[k].startswith("```lean"):
            j = next(m for m in range(k + 1, len(ADR)) if ADR[m].startswith("```"))
            out.append("\n".join(ADR[k + 1:j]))
            k = j
        k += 1
    if which is None:
        return out
    return [out[which]]


DECL = re.compile(r"^(@\[[^\]]*\]\s*)?(private |protected )?(noncomputable )?"
                  r"(theorem|lemma|def|abbrev|structure|inductive|instance) ([^\s:(\[{]+)")
KEEP = re.compile(r"^(namespace |end\b|section\b|variable |open |set_option |local notation|notation |universe |"
                  r"noncomputable section|attribute )")


def repo_index():
    idx = {}
    for f in sorted((W / "Risch").rglob("*.lean")):
        ns = []
        for line in f.read_text().split("\n"):
            m = re.match(r"^namespace (\S+)", line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r"^end (\S+)", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
                continue
            m = DECL.match(line)
            if m:
                nm = m.group(5)
                full = nm[7:] if nm.startswith("_root_.") else ".".join(ns + [nm])
                idx.setdefault(nm.split(".")[-1] if not nm.startswith("_root_.") else nm[7:].split(".")[-1],
                               set()).add((full, m.group(4)))
    return idx


def split_decls(text):
    """the block as items: ('cmd', line) for kept structural lines, ('decl', kind, name, text) for declarations"""
    lines = text.split("\n")
    items, i, prefix = [], 0, ""
    while i < len(lines):
        l = lines[i]
        if re.match(r"^(open|set_option|omit) .* in$", l):  # a prefix of the next declaration
            prefix += l + "\n"
            i += 1
            continue
        m = DECL.match(l)
        if m:
            j = i + 1
            while j < len(lines) and lines[j].strip() != "" and not DECL.match(lines[j]) and \
                    not KEEP.match(lines[j]) and not lines[j].startswith("/--") and not lines[j].startswith("/-!"):
                j += 1
            items.append(("decl", m.group(4), m.group(5), "\n".join(lines[i:j]), prefix))
            prefix = ""
            i = j
            continue
        if KEEP.match(l):
            j = i + 1
            while j < len(lines) and lines[j].startswith((" ", "\t")) and lines[j].strip() != "":
                j += 1
            items.append(("cmd", prefix + "\n".join(lines[i:j])))
            prefix = ""
            i = j
            continue
        i += 1
    return items


def statement(decl):
    """a theorem's text up to its top-level `:=`"""
    depth = 0
    for i in range(len(decl) - 1):
        ch = decl[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and decl[i + 1] == "=" and depth == 0:
            line = decl[decl.rfind("\n", 0, i) + 1:i].lstrip()
            if re.match(r"(letI|let|haveI|have) ", line):  # a local definition inside the statement
                continue
            return decl[:i].rstrip()
    return decl.rstrip()  # a statement given without a proof


def binder_names(st):
    """the names of a statement's explicit, implicit and strict-implicit binders (instance binders excepted)"""
    body = re.sub(r"^\S+\s+\S+", "", st, count=1)  # drop `theorem name`
    names, depth, i, opn = [], 0, 0, None
    pairs = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}
    while i < len(body):
        ch = body[i]
        if depth == 0 and ch == ":":
            break
        if depth == 0 and ch in pairs:
            opn, start = ch, i
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth -= 1
            if depth == 0 and opn and opn != "[":
                grp = body[start + 1:i]
                if ":" in grp:
                    names += [n for n in grp.split(":")[0].split() if n != "_"]
                opn = None
        i += 1
    return names


def main():
    idx = repo_index()
    # the latest signed text of each name
    latest, order = {}, []
    for tag, head, which in BLOCKS:
        for bi, text in enumerate(lean_blocks_after(head, which)):
            key = f"{tag}.{bi}"
            order.append((key, text))
            for it in split_decls(text):
                if it[0] == "decl":
                    latest[it[2]] = key
    out, counts, unresolved = [], {"theorem": 0, "def": 0, "structure": 0}, []
    a59 = (W / "Test/Adr59Statements.lean").read_text()
    machinery = a59[a59.index('open Lean Elab Command in\n/-- Fail unless two constants have the same leading binders'):
                    a59.index('set_option autoImplicit false')]
    for key, text in order:
        out.append(f"\n/-! ### Block {key} -/\n")
        if not re.search(r"^namespace ", text, re.M):  # a snippet: the library file's context
            text = ("namespace Risch.AlgC.M3\nopen CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 "
                    "Risch.AlgC.M2 Risch.NumField Risch.GC.K\n" + text + "\nend Risch.AlgC.M3")
        nsstack = []
        for it in split_decls(text):
            if it[0] == "cmd":
                l = it[1]
                m = re.match(r"^namespace (\S+)", l)
                if m:
                    ns = NSMAP.get(m.group(1), m.group(1))
                    nsstack.append(ns)
                    out.append(f"namespace {ns}")
                    continue
                m = re.match(r"^end (\S+)", l)
                if m and nsstack and NSMAP.get(m.group(1), m.group(1)) == nsstack[-1]:
                    out.append(f"end {nsstack.pop()}")
                    continue
                out.append(l)
                continue
            _, kind, name, decl, pre = it
            if latest.get(name) != key or name in SKIP or name in FINDINGS or kind == "instance":
                continue
            if name in RENAME:
                full = RENAME[name]
            else:
                cands = sorted(idx.get(name.split(".")[-1], set()))
                cur = ".".join(nsstack)
                pick = [c for c in cands if c[0] == (cur + "." + name if cur else name)] or cands
                if len(pick) != 1:
                    unresolved.append((name, [c[0] for c in cands]))
                    continue
                full = pick[0][0]
            for a, b in RENAME.items():
                decl = re.sub(r"\b" + re.escape(a) + r"\b", b.split(".")[-1], decl) if a != name else decl
            copy = re.sub(r"^((?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?(?:theorem|lemma|def|abbrev|"
                          r"structure|inductive) )" + re.escape(name) + r"\b", r"\g<1>" + name + "_A60", decl, count=1)
            here = (".".join(nsstack) + "." if nsstack else "") + name + "_A60"
            if kind in ("theorem", "lemma"):
                # a theorem copy keeps its name, under `Adr60Statements.` (check_lemma_map: a copy cites the
                # repository lemma of the same final name); declared by its absolute name, so the block's
                # namespace still resolves the statement's names
                here = "Adr60Statements." + (".".join(nsstack) + "." if nsstack else "") + name
                copy = re.sub(r"^((?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?)(?:theorem|lemma) " +
                              re.escape(name) + r"_A60\b", r"\g<1>theorem _root_." + here, copy, count=1)
                st = statement(copy)
                named = " ".join(f"({n} := {n})" for n in binder_names(st))
                out.append(f"{pre}{st} := by\n  first | (apply @_root_.{full} <;> assumption) | exact @_root_.{full} | "
                           f"exact _root_.{full} {named}")
                out.append(f"#same_type {here} _root_.{full}")
                out.append(f"#same_binders {here} _root_.{full}")
                counts["theorem"] += 1
            elif kind in ("structure", "inductive"):
                out.append(pre + copy)
                out.append(f"#same_inductive {here} _root_.{full}")
                counts["structure"] += 1
            else:
                out.append(pre + copy)
                out.append(f"example : @{here} = @_root_.{full} := by pin_def {here} _root_.{full}")
                counts["def"] += 1
    if unresolved:
        sys.exit("unresolved names: " + "; ".join(f"{n} {c}" for n, c in unresolved))
    head = f'''import Risch

/-!
# ADR 0060 (milestone 3, K1 curves): the signed texts, machine-checked

The signed texts are ADR 0060's Lean blocks: Appendix A parts 1-2 (draft v2), part 3 (v4), part 4 (v5), and the
amendments' blocks (§11ah, §11at, §11bb), a later block superseding an earlier one name by name. **Theorems**
({counts["theorem"]}): each copy is the signed text, proved by the repository theorem of the same name, with `#same_type`
and `#same_binders`. **Definitions** ({counts["def"]}): each copy is the signed text under `<name>_A60`, referring to
the repository's names, pinned to the repository's by `pin_def`; **structures** ({counts["structure"]}) by
`#same_inductive`. Docstrings and the drafts' proofs are not compared. Not here: Appendix A parts 3 and 4's signed
tests (in `Test/Adr60S4Tests.lean`), instances, BodyV2's `integrateK1` (superseded by BodyV3's `integrateK1V2`), and
the differences held for the lead (ADR 0060 §11bc): {", ".join(f"`{k}`" for k in FINDINGS)}. If a repository statement or definition drifts from its signed text,
this file stops compiling. Negative control: `scripts/test_adr60_statements.py`. Generated by
`scripts/gen_adr60_statements.py`.
-/

'''
    body = head + machinery + "set_option autoImplicit false\nset_option linter.unusedVariables false\n" \
        "set_option linter.unusedSectionVars false\nset_option linter.style.longLine false\n" \
        "set_option linter.style.setOption false\n" + "\n".join(out) + "\n"
    (W / "Test/Adr60Statements.lean").write_text(body)
    print(f"wrote Test/Adr60Statements.lean: {counts}")


main()
