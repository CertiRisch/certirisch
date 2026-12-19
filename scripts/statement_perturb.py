"""Apply a statement check's perturbation so that only the pins judge it (T5, first piece; the lead,
2026-12-18).

    from statement_perturb import perturb, sorry_proof_at
    text = perturb(src, old, new)            # instead of src.replace(old, new)
    text = sorry_proof_at(text, pos)         # after a script's own replacement(s) starting at pos

`perturb` replaces `old` (which must occur exactly once in `src`) by `new`, exactly as the statement
scripts always did. Then, if the change lies in the *statement* of a `theorem` or `lemma` (before the
declaration's top-level `:=`: the change starts before it), it replaces that declaration's proof with `sorry` in the copy.

Why: a perturbation that drops a hypothesis from a restated theorem leaves its proof naming the removed
hypothesis; the copy then fails with "unknown identifier" before the pins (`example : type_of% @thm =
type_of% @Risch.thm := rfl`, `#same_binders`) ever judge the weaker statement. The wrong-reason scan of
2026-12-17/18 found 147 such perturbations in the ADR statement scripts (~/scratch/wrongreason/REPORT.md).
With the proof replaced by `sorry`, the copy elaborates and the pins reject it for the right reason. A
perturbation no pin catches then *compiles*, and the script reports it ("perturbed copy compiled"): `sorry`
never hides an uncaught change. Several scripts already did this row by row with `(by sorry)`.

Unchanged: a change inside a proof, in a `def`/`abbrev`/`structure`/`instance`/... (their bodies are what
is pinned), or outside any declaration; honest copies (never passed through here).

The proof is the text from the top-level `:=` (found with bracket depth over () [] {} ⟨⟩, skipping
comments and strings, so `(p := p)` is not it, and skipping the `:=` of a `let`/`letI`/`have`/`haveI` in the statement) to the end of the declaration: the next line that starts in
column 0 (the next command, comment or attribute), so pins and doc comments after it are kept.
Self-test: scripts/test_statement_perturb.py.
"""

import re

DECL = re.compile(r"^(?:@\[[^\n]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|example|opaque)\b", re.M)
OPEN, CLOSE = "([{⟨", ")]}⟩"


def _top_level_assign(text, start, end):
    """Index of the first `:=` at bracket depth 0 in text[start:end], skipping comments and strings;
    -1 if none."""
    depth, i, pending = 0, start, 0
    while i < end:
        c = text[i]
        # a `let`/`letI`/`have`/`haveI` at depth 0 in the statement (e.g. `letI : Differential K := ...`) owns
        # the next `:=`: it is not the proof's (2026-12-18: ADR 0017's g0k_bridge)
        if depth == 0 and c.isalpha() and (i == start or not (text[i - 1].isalnum() or text[i - 1] in "_.'")):
            mw = re.match(r"(letI|haveI|let|have)(?![\w'])", text[i:end])
            if mw:
                pending += 1
                i += len(mw.group(1))
                continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = end if j < 0 else j
            continue
        if text.startswith("/-", i):
            j = text.find("-/", i + 2)
            i = end if j < 0 else j + 2
            continue
        if c == '"':
            j = i + 1
            while j < end and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth = max(depth - 1, 0)
        elif depth == 0 and text.startswith(":=", i):
            if pending:
                pending -= 1
                i += 2
                continue
            return i
        i += 1
    return -1


def _decl_end(text, start):
    """End of the declaration starting at `start`: the next line after its first that starts in
    column 0 with a non-space character (or the end of the text)."""
    m = re.compile(r"\n(?=\S)").search(text, text.find("\n", start) if text.find("\n", start) >= 0 else len(text))
    return m.start() + 1 if m else len(text)


def sorry_proof_at(text, pos):
    """`text` with the proof of the theorem or lemma whose statement contains position `pos` replaced by
    `sorry`; `text` unchanged if `pos` is not in a theorem's or lemma's statement (it is in a proof, in
    another kind of declaration, or outside any)."""
    starts = [m for m in DECL.finditer(text) if m.start() <= pos]
    if not starts:
        return text
    d = starts[-1]
    if d.group(1) not in ("theorem", "lemma"):
        return text
    end = _decl_end(text, d.start())
    if pos >= end:
        return text                       # after the declaration (between commands)
    a = _top_level_assign(text, d.start(), end)
    if a < 0 or pos >= a:
        return text                       # no proof, or the change starts in the proof
    tail = text[a:end]
    trailing = tail[len(tail.rstrip()):]  # keep the blank lines before the next command
    return text[:a] + ":= sorry" + (trailing if trailing else "\n") + text[end:]


def perturb(src, old, new):
    """`src` with `old` (exactly once) replaced by `new`; if the change starts in a theorem's or lemma's
    statement, that declaration's proof replaced by `sorry`. Raises ValueError unless `old` occurs
    exactly once."""
    if src.count(old) != 1:
        raise ValueError(f"pattern occurs {src.count(old)} times: {old[:60]!r}")
    pos = src.index(old)
    return sorry_proof_at(src[:pos] + new + src[pos + len(old):], pos)


def sorry_for(text, src, olds):
    """For scripts that make their own replacements (several pairs, a declaration's block, or only some
    sections of the file): `text` (the perturbed copy) with `sorry_proof_at` applied at the earliest change.
    The change is found in `src` (the first occurrence of the earliest of `olds`). If `text` keeps `src`
    unchanged up to there (whole-file and block copies), that position is used. Otherwise (a copy of some
    sections) it is located in `text` by the text just before it: the longest of 300, 150, 80, 40, 20 characters that occurs exactly once in `text`
    (a section of the file may start less than 300 characters before the change); `text` unchanged if none
    does (or the change is at the very start)."""
    p0 = min(src.index(o) for o in olds)
    if text[:p0] == src[:p0]:
        return sorry_proof_at(text, p0)   # the copy keeps the file up to the change: its exact position
    for k in (300, 150, 80, 40, 20):
        anchor = src[max(0, p0 - k):p0]
        if len(anchor) >= min(k, 20) and anchor and text.count(anchor) == 1:
            return sorry_proof_at(text, text.index(anchor) + len(anchor))
    return text
