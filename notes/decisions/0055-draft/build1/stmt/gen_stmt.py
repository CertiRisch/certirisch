"""Generate Test/Adr55Statements.lean (ADR 0055's statement check: stage 1 and stage 2a). Usage: gen_stmt.py ROOT > file.

Parts: the header (the comparison commands, `header.lean`), the theorems and stage-2 propositions
from the signed-off draft (`gen_thms.py`), and the definition pins from the repository's
`Risch/TB/{Check,Builder,Interface}.lean` (`gen_defs.py`)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_defs, gen_thms

root = sys.argv[1]
header = open(os.path.join(HERE, 'header.lean')).read()
imports, _, rest = header.partition('\nopen Lean Elab Command in\n')
DOC = '''
/-!
# ADR 0055's signed-off statements and definitions (stages 1, 2a and 2b), machine-checked against the repository

ADR 0055 (the tower builder; signed off by the lead 2026-11-25 as draft v5, `0055-draft/signed/Draft.lean`,
with the stage-1 amendments the lead signed off 2026-11-25/26: the ledger over `K₀` (`DescentC.ledger₀`),
`expVecs`' coprimality, the shift witness check (`DescentC.shifts₀`, `shiftsOK`), the per-entry flag on
log entries (`absOK`, `absEven`, `oddLone`, `exactOK`, the builder's `setFlags`; TB-D7 per flag) and
TB-S11 restated over `Lg (b²)`).

**Theorems (stage 1, built and checked here).** Each copy is the signed-off draft's text (TB-S11
`ledgerFree_values`: the restated text, confirmed by the lead 2026-11-26), proved by the
repository's theorem of the same name, with `#same_type` (the types equal, universe parameters identified) and
`#same_binders` (binder count, kinds and names): TB-S0a `liftFn_hom` (with `liftPair_resp`), TB-S0b
`LvlK.mapF_hom`, `npowBGo_eq`, `npowB_eq`, `zpowB_eq`, TB-S1 `repOfC_sound`, TB-S2a `walk_specialize`,
TB-S2 `repOfC_specialize`, TB-S3 `integrateC_sound`, TB-S4 `integrateC_viaP`, TB-S5 `buildC_checked`,
TB-S10a `logIndepFQ_sound`, TB-S10 `ledgerFreeB_sound`, TB-S11 `ledgerFree_values`, and the guard
`cS_div`, `cS_real`, `exists_algIndep_reals`, `exists_realK`, `x_in_class`, `builder_builds_x`.

**Theorems (stage 2a, built and checked here, the same way).** TB-S7 `absorbed_nonvacuous` (moved to
stage 2 by the lead, 2026-11-27), TB-S12b `charged_le` and TB-S12c `reached_charged_kinds` in the
draft's text; TB-S12a `loopStep_fresh` and TB-S12 `fuelOf_sufficient` in their restated text (the
lead, 2026-11-27, option 2: TB-S12a without `sfIn`, TB-S12 for every `sfIn` input under the
`"repeat"` refusal), taken from the repository; and the new pin `buildFQ_ne_internal`, TB-S6's
`internal` clause (the builder never answers `internal`, on every input), taken from the repository.

**Theorems (stage 2b-ii-a, built and checked here, the same way).** The new pin `buildFQ_undefined`,
TB-S6's `undefined` clause (an `undefined` refusal means the input is defined at no real point), taken
from the repository.

**Theorems (stage 2b-ii-a′, built and checked here, the same way).** TB-S6 `buildFQ_refused_meaning`
in the draft's text (refusals mean what they say: with its `rootOverLog` clause, stage 2b-ii-a′'s; the
lead, 2026-11-29), and TB-S8a `sfIn_towerSF` in the draft's text (on `sfIn` inputs the tower is
symbol-free; moved to stage 2b by the lead, 2026-11-28, pinned as a theorem by the lead, 2026-11-29).

**Theorems (stage 2b-ii-b, built and checked here, the same way).** TB-S8 `buildFQ_complete` in the
draft's text (in class the builder returns a certificate; the after-witness specialization, the
lead, 2026-11-29). No stage-2 statement remains a stated proposition.

**The interface instance (TB-S9, completing ADR 0055).** `towerBuilderFQ` in the draft's text,
pinned to the repository's by `rfl` (built from TB-S5, TB-S6, TB-S8 and TB-S10; the lead,
2026-11-29). Its structure `TowerBuilderFQ` is pinned below.

**Definitions (TB-D1–D8, the checker, the builder, the interface).** Every definition, structure and
inductive of `Risch/TB/Check.lean`, `Builder.lean` and `Interface.lean` is copied (`<name>_C`, the
body referring to the repository's names, so each copy pins one body) and pinned: a definition by
`@copy = @orig` (`rfl`, or pointwise through the original's equation lemma when it is recursive;
`bpass` by induction for its `go`), a structure or inductive by `#same_inductive` (parameters,
indices, constructors' names, binder kinds and types), a structure's field defaults by `rfl`. The
copies are the repository's bodies, which the stage-1 amendments and stage 2a's (the positivity
witness: `DescentC.posW`, `flatP`, `posAtom`, `posWitOK`, `posOK` and `repOfC`'s check; the
`"repeat"` refusal in `loopStep`; the fallback `pickC` in `buildCT`; the lead, 2026-11-27) and stage
2b's (TB-D5: the re-basing fallback in `bstep`; the witness rule in `logConstAnn`, alternative (4),
extended; option (A′) in `buildCT`, an `undefined` after a witness generator answers `outOfScope`;
the lead, 2026-11-28) changed
from the draft's (ADR 0055, "Stage 1 build" and stage 2): this file is what the trust-base sign-off approves. If a repository statement or
definition drifts from its pinned text, this file stops compiling. Docstrings are not compared.
Negative controls: `scripts/test_adr55_statements.py`. Generated by
`notes/decisions/0055-draft/build1/stmt/gen_stmt.py`.
-/
'''
thms, tn, pn = gen_thms.gen(root)
out = [imports.rstrip('\n'), DOC, 'open Lean Elab Command in\n' + rest.rstrip('\n'), '',
       '/-! ## Theorems (stage 1) and stage 2\'s stated propositions, from the signed-off draft -/', '',
       thms, '']
for f in ['Check', 'Builder', 'Interface']:
    out.append(f'/-! ## Definitions of `Risch/TB/{f}.lean`, pinned -/\n')
    out.append(gen_defs.gen(f'{root}/Risch/TB/{f}.lean', f))
    out.append('')
sys.stdout.write('\n'.join(out))
