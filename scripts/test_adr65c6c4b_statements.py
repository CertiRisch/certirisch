"""Negative control for Test/Adr65C6c4bStatements.lean (run: python3 scripts/test_adr65c6c4b_statements.py).

`Test/Adr65C6c4bStatements.lean` restates ADR 0065 C6c-4b's L0–L4, S5–S7 and the bodies they name (2026-12-19):
namespace `C6c4b` and section `C6c4bBody`.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c6c4b_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65C6c4bStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # C6c-4b (L0–L4 and S5–S7, draft v1 `2e7882e2…` as amended by §28.27 (A); the bodies they name) and
    # C6c-3b (S10, S11, S11c as amended by §28.27 (A)); pinned 2026-12-19
    ('C6c-4b intP_iff as one implication',
     'theorem intP_iff (a : Poly K) : intP R a = true ↔ a ∈ PI (RedData.ofPrime R hR) := by',
     'theorem intP_iff (a : Poly K) : intP R a = true → a ∈ PI (RedData.ofPrime R hR) := by',
     "a weaker statement than signed off (the gate's test is exactly membership in PI)"),
    ('C6c-4b redP0_eq without ha',
     'theorem redP0_eq {a : Poly K} (ha : a ∈ PI (RedData.ofPrime R hR)) :\n    redP0 R a = rc (RedData.ofPrime R hR) a := by\n  exact _root_.Risch.GC.C6c.Gate.redP0_eq R hR ha',
     'theorem redP0_eq {a : Poly K} :\n    redP0 R a = rc (RedData.ofPrime R hR) a := by\n  exact _root_.Risch.GC.C6c.Gate.redP0_eq R hR sorry',
     'a stronger, false statement (redP0 R a is the reduction only on integral a: a = 1/p)'),
    ('C6c-4b liftPZ_spec without the reduction conjunct',
     '    liftPZ R g ∈ PI (RedData.ofPrime R hR) ∧ rc (RedData.ofPrime R hR) (liftPZ R g) = g ∧\n      (liftPZ R g).natDegree = g.natDegree := by',
     '    liftPZ R g ∈ PI (RedData.ofPrime R hR) ∧\n      (liftPZ R g).natDegree = g.natDegree := by',
     'a weaker statement than signed off (the lift reduces back to g)'),
    ('C6c-4b rq_nred without hk',
     'theorem rq_nred {μk : Poly Fk} (hk : (tp μk).Monic) (a : Poly Fk) : rq μk (nred μk a) = rq μk a := by\n  exact _root_.Risch.GC.C6c.Gate.rq_nred hk a',
     'theorem rq_nred {μk : Poly Fk} (a : Poly Fk) : rq μk (nred μk a) = rq μk a := by\n  exact _root_.Risch.GC.C6c.Gate.rq_nred sorry a',
     'a stronger statement than signed off (nred of a non-monic modulus need not be a remainder)'),
    ('C6c-4b nred_red without the congruence conjunct',
     '    nred μ a ∈ PI q ∧ rq μk (rc q (nred μ a)) = rq μk (rc q a) := by',
     '    nred μ a ∈ PI q := by',
     'a weaker statement than signed off (nred μ is invisible mod μk)'),
    ('C6c-4b SRp_rcL without hu',
     'theorem SRp_rcL (μk : Poly Fk) {u : List (Poly K)} (hu : IL q u) : SRp q μk u (rcL q u) := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_rcL μk hu',
     'theorem SRp_rcL (μk : Poly Fk) {u : List (Poly K)} : SRp q μk u (rcL q u) := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_rcL μk sorry',
     'a stronger, false statement (a non-integral entry is not in PI q)'),
    ('C6c-4b SRp_nil with μk implicit',
     'theorem SRp_nil (μk : Poly Fk) : SRp q μk [] [] := by',
     'theorem SRp_nil {μk : Poly Fk} : SRp q μk [] [] := by',
     'a binder kind (only #same_binders catches it)'),
    ("C6c-4b SRp_sadd without h'",
     "    (h' : SRp q μk u' v') : SRp q μk (sadd T u u') (sadd T v v') := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_sadd μk T h h'",
     "    : SRp q μk (sadd T u u') (sadd T v v') := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_sadd μk T h sorry",
     "a stronger, false statement (v' unrelated to u')"),
    ("C6c-4b SRp_smul' without hm",
     "theorem SRp_smul' {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u u' : List (Poly K)}\n    {v v' : List (Poly Fk)} (h : SRp q μk u v) (h' : SRp q μk u' v') :\n    SRp q μk (smul' μ T u u') (smul' μk T v v') := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_smul' hm T h h'",
     "theorem SRp_smul' {μ : Poly K} {μk : Poly Fk} (T : ℕ) {u u' : List (Poly K)}\n    {v v' : List (Poly Fk)} (h : SRp q μk u v) (h' : SRp q μk u' v') :\n    SRp q μk (smul' μ T u u') (smul' μk T v v') := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_smul' sorry T h h'",
     'a stronger, false statement (μk not a factor of μ̄)'),
    ('C6c-4b SRp_sevalQ without ha',
     "theorem SRp_sevalQ {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {a : Poly K} (ha : a ∈ PI q)\n    {xs : List (Poly K)} {xs' : List (Poly Fk)} (hx : SRp q μk xs xs') :\n    SRp q μk (sevalQ μ T a xs) (sevalQ μk T (rc q a) xs') := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_sevalQ hm T ha hx",
     "theorem SRp_sevalQ {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {a : Poly K}\n    {xs : List (Poly K)} {xs' : List (Poly Fk)} (hx : SRp q μk xs xs') :\n    SRp q μk (sevalQ μ T a xs) (sevalQ μk T (rc q a) xs') := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_sevalQ hm T sorry hx",
     'a stronger, false statement (a non-integral a)'),
    ('C6c-4b ZRp_zadd without h',
     "theorem ZRp_zadd (μk : Poly Fk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk} (h : ZRp q μk U V) (h' : ZRp q μk U' V') :\n    ZRp q μk (zadd T U U') (zadd T V V') := by\n  exact _root_.Risch.GC.C6c.Gate.ZRp_zadd μk T h h'",
     "theorem ZRp_zadd (μk : Poly Fk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk} (h' : ZRp q μk U' V') :\n    ZRp q μk (zadd T U U') (zadd T V V') := by\n  exact _root_.Risch.GC.C6c.Gate.ZRp_zadd μk T sorry h'",
     'a stronger, false statement (V unrelated to U)'),
    ('C6c-4b ZRp_zmul without hm',
     "theorem ZRp_zmul {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk}\n    (h : ZRp q μk U V) (h' : ZRp q μk U' V') : ZRp q μk (zmul μ T U U') (zmul μk T V V') := by\n  exact _root_.Risch.GC.C6c.Gate.ZRp_zmul hm T h h'",
     "theorem ZRp_zmul {μ : Poly K} {μk : Poly Fk} (T : ℕ) {U U' : SZ K} {V V' : SZ Fk}\n    (h : ZRp q μk U V) (h' : ZRp q μk U' V') : ZRp q μk (zmul μ T U U') (zmul μk T V V') := by\n  exact _root_.Risch.GC.C6c.Gate.ZRp_zmul sorry T h h'",
     'a stronger, false statement (μk not a factor of μ̄)'),
    ('C6c-4b sord_le_red without h',
     '    {v : List (Poly Fk)} (h : SRp q μk u v) : sord μ T u ≤ sord μk T v := by\n  exact _root_.Risch.GC.C6c.Gate.sord_le_red hm T h',
     '    {v : List (Poly Fk)} : sord μ T u ≤ sord μk T v := by\n  exact _root_.Risch.GC.C6c.Gate.sord_le_red hm T sorry',
     'a stronger, false statement (v unrelated to u)'),
    ('C6c-4b sord_red_eq without hb',
     '    {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) (hb : BezAt q μ T u) :\n    sord μk T v = sord μ T u := by\n  exact _root_.Risch.GC.C6c.Gate.sord_red_eq hm hk T h hb',
     '    {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) :\n    sord μk T v = sord μ T u := by\n  exact _root_.Risch.GC.C6c.Gate.sord_red_eq hm hk T h sorry',
     "a stronger, false statement (u = [3, 1] over μ = z at p = 3: the draft's probe 8)"),
    ('C6c-4b nred_zero_red without hab',
     '    (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h0 : nred μ a = 0) : nred μk b = 0 := by\n  exact _root_.Risch.GC.C6c.Gate.nred_zero_red hm ha hab h0',
     '    (ha : a ∈ PI q) (h0 : nred μ a = 0) : nred μk b = 0 := by\n  exact _root_.Risch.GC.C6c.Gate.nred_zero_red hm ha sorry h0',
     'a stronger, false statement (b unrelated to a)'),
    ('C6c-4b nred_one_red without hk',
     'theorem nred_one_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : Irreducible (tp μk)) {a : Poly K}\n    {b : Poly Fk} (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h1 : nred μ a = 1) : nred μk b = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.nred_one_red hm hk ha hab h1',
     'theorem nred_one_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {a : Poly K}\n    {b : Poly Fk} (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h1 : nred μ a = 1) : nred μk b = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.nred_one_red hm sorry ha hab h1',
     'a stronger statement than signed off (1 need not be reduced mod a constant μk)'),
    ('C6c-4b exists_bez without hμ',
     'theorem exists_bez {μ : Poly K} (hμ : Irreducible (tp μ)) (hm : (tp μ).Monic) {a : Poly K} (ha : nred μ a ≠ 0) :\n    ∃ b : Poly K, nred μ (b * a) = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.exists_bez hμ hm ha',
     'theorem exists_bez {μ : Poly K} (hm : (tp μ).Monic) {a : Poly K} (ha : nred μ a ≠ 0) :\n    ∃ b : Poly K, nred μ (b * a) = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.exists_bez sorry hm ha',
     'a stronger, false statement (μ = z², a = z: z is no unit mod z²)'),
    ('C6c-4b polyAtCoords_red without hdeg',
     '    (hdeg : (rc q g).natDegree = g.natDegree) {rg : List (Poly K)} (hrg : IL q rg) :\n    IL q (Risch.AlgC.M2.polyAtCoords n mc g rg) ∧\n      ∀ j, lget (Risch.AlgC.M2.polyAtCoords n (rcMC q mc) (rc q g) (rcL q rg)) j =\n        rc q (lget (Risch.AlgC.M2.polyAtCoords n mc g rg) j) := by\n  exact _root_.Risch.GC.C6c.Gate.polyAtCoords_red n hmc hg hdeg hrg',
     '    {rg : List (Poly K)} (hrg : IL q rg) :\n    IL q (Risch.AlgC.M2.polyAtCoords n mc g rg) ∧\n      ∀ j, lget (Risch.AlgC.M2.polyAtCoords n (rcMC q mc) (rc q g) (rcL q rg)) j =\n        rc q (lget (Risch.AlgC.M2.polyAtCoords n mc g rg) j) := by\n  exact _root_.Risch.GC.C6c.Gate.polyAtCoords_red n hmc hg sorry hrg',
     'a stronger statement than signed off (a degree drop of g)'),
    ('C6c-4b bezR_iff as one implication',
     'theorem bezR_iff (μ : Poly K) (T : ℕ) (u : List (Poly K)) : BezR R μ T u ↔ BezAt (RedData.ofPrime R hR) μ T u := by',
     'theorem bezR_iff (μ : Poly K) (T : ℕ) (u : List (Poly K)) : BezR R μ T u → BezAt (RedData.ofPrime R hR) μ T u := by',
     'a weaker statement than signed off'),
    ('C6c-4b ZRp_G without hw',
     '    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ) :\n    ZRp (RedData.ofPrime R hR) μk (w.G C T) ((redPlaceAt R w μk πj).G C0 T) := by\n  exact _root_.Risch.GC.C6c.Gate.ZRp_G R hR C hC0 w hw μk πj hm T',
     '    (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ) :\n    ZRp (RedData.ofPrime R hR) μk (w.G C T) ((redPlaceAt R w μk πj).G C0 T) := by\n  exact _root_.Risch.GC.C6c.Gate.ZRp_G R hR C hC0 w sorry μk πj hm T',
     "a stronger, false statement (a non-integral place: the draft's probe 2, p = 5)"),
    ('C6c-4b SRp_elemSeries without hv',
     '    (hv : ∀ j, lget v j = rc (RedData.ofPrime R hR) (lget u j)) :\n    SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).1 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).1 ∧\n      SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).2 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).2 := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_elemSeries R hR C B hC0 hB0 w hw μk πj hm T u v hu hv',
     '    :\n    SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).1 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).1 ∧\n      SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).2 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).2 := by\n  exact _root_.Risch.GC.C6c.Gate.SRp_elemSeries R hR C B hC0 hB0 w hw μk πj hm T u v hu sorry',
     'a stronger, false statement (v unrelated to u)'),
    ('C6c-4b checkPlaceK_red without include hR in (the unamended statement)',
     'include hR in\ntheorem checkPlaceK_red (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)\n    (h : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}\n    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (hw : intPlace R w = true)\n    (μk πj : Poly (ZMod R.p)) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (tp μk))\n    (hdvd : tp μk ∣ tp (redP0 R w.μ)) (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (tp πj))\n    (hroot : nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! = 0) (hbez : PlaceBez R C B w) :\n    checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true := by\n  exact _root_.Risch.GC.C6c.Gate.checkPlaceK_red R hR S C B π w h hC0 hB0 hw μk πj hμk hμkirr hdvd hπj hπjirr hroot hbez',
     'theorem checkPlaceK_red (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)\n    (h : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}\n    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (hw : intPlace R w = true)\n    (μk πj : Poly (ZMod R.p)) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (tp μk))\n    (hdvd : tp μk ∣ tp (redP0 R w.μ)) (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (tp πj))\n    (hroot : nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! = 0) (hbez : PlaceBez R C B w) :\n    checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true := by\n  exact _root_.Risch.GC.C6c.Gate.checkPlaceK_red R (σ := sorry) sorry S C B π w h hC0 hB0 hw μk πj hμk hμkirr hdvd hπj hπjirr hroot hbez',
     "the unamended, false statement (R = ⟨3, fun _ => true, fun _ => 0⟩: Test/Adr65C6c4b.lean's checkPlaceK_red_unamended_false)"),
    ('C6c-4b sepRow_red_diff without hbn',
     '    (hbn : BezR R wj.μ (max (wj.M + 1) (wj.ys.length + 1))\n      (wj.elemSeries C B (max (wj.M + 1) (wj.ys.length + 1)) u).1) :\n    sepRowK C0 B0 (redPlaceAt R wi μa πj) (redPlaceAt R wj μb πj) (u.map (redP0 R)) = true := by\n  exact _root_.Risch.GC.C6c.Gate.sepRow_red_diff R hR C B hC0 hB0 wi wj hwi hwj u hu μa μb πj ha hb hairr hbirr hrow hbi hbj hbn',
     '    :\n    sepRowK C0 B0 (redPlaceAt R wi μa πj) (redPlaceAt R wj μb πj) (u.map (redP0 R)) = true := by\n  exact _root_.Risch.GC.C6c.Gate.sepRow_red_diff R hR C B hC0 hB0 wi wj hwi hwj u hu μa μb πj ha hb hairr hbirr hrow hbi hbj sorry',
     "a stronger statement than signed off (the numerator's order at wj can grow mod p)"),
    ('C6c-4b sepRow_red_same without hab',
     "    (hab : μa ≠ μb) (hbez : PlaceBez R C B w) :\n    sepRowK C0 B0 (redPlaceAt R w μa πj) (redPlaceAt R w μb πj)\n      (Risch.AlgC.M2.polyAtCoords C.n mc0 μa (w.resgen.map (redP0 R))) = true := by\n  exact _root_.Risch.GC.C6c.Gate.sepRow_red_same R hR S C hmax π w hw' hC0 hB0 hmc0 hw μa μb πj ha hb hairr hbirr hab hbez",
     "    (hbez : PlaceBez R C B w) :\n    sepRowK C0 B0 (redPlaceAt R w μa πj) (redPlaceAt R w μb πj)\n      (Risch.AlgC.M2.polyAtCoords C.n mc0 μa (w.resgen.map (redP0 R))) = true := by\n  exact _root_.Risch.GC.C6c.Gate.sepRow_red_same R hR S C hmax π w hw' hC0 hB0 hmc0 hw μa μb πj ha hb hairr hbirr sorry hbez",
     'a stronger, false statement (μa = μb: the row needs order 0 and order ≥ 1 at the same place)'),
    ('C6c-4b resgen_value_conv without h1',
     '    (u : List (Poly K)) (g : Poly K) (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)\n    (hval : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u)) = Risch.GC.K.ev w.μ g) :\n    sord w.μ T (w.elemSeries C B T u).2 ≤ sord w.μ T (w.elemSeries C B T u).1 ∧\n      nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -\n        g * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0 := by\n  exact _root_.Risch.GC.C6c.Gate.resgen_value_conv hε hmax hμm hT u g h1 hval',
     '    (u : List (Poly K)) (g : Poly K)\n    (hval : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u)) = Risch.GC.K.ev w.μ g) :\n    sord w.μ T (w.elemSeries C B T u).2 ≤ sord w.μ T (w.elemSeries C B T u).1 ∧\n      nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -\n        g * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0 := by\n  exact _root_.Risch.GC.C6c.Gate.resgen_value_conv hε hmax hμm hT u g sorry hval',
     'a stronger statement than signed off (o beyond the witnessed precision)'),
    ('C6c-4b polyAt_value_series without the value conjunct',
     ').1 ∧\n    nred x.μ\n      (lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1\n          (sord x.μ (max (x.M + 1) (x.ys.length + 1))\n            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2) -\n        g * lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))\n            (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2\n          (sord x.μ (max (x.M + 1) (x.ys.length + 1))\n            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))\n              (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2)) = 0 := by',
     ').1 := by',
     'a weaker statement than signed off (the coefficient at o is g·d_o mod μ)'),
    ('C6c-4b facZp_spec without hsq',
     '    (hsq : Squarefree (tp g)) : IsFac g (facZp p g) := by\n  exact _root_.Risch.GC.C6c.Gate.facZp_spec p g hg hd hsq',
     '    : IsFac g (facZp p g) := by\n  exact _root_.Risch.GC.C6c.Gate.facZp_spec p g hg hd sorry',
     'a stronger, false statement (g = z²: facZp returns a list with repeats or of the wrong product)'),
    ('C6c-4b sevalQ_one_head as one implication',
     '    nred μk (sevalQ μk 1 g [a]).head! = 0 ↔ tp μk ∣ (tp g).comp (tp a) := by',
     '    nred μk (sevalQ μk 1 g [a]).head! = 0 → tp μk ∣ (tp g).comp (tp a) := by',
     'a weaker statement than signed off'),
    ('C6c-4b over_unique with ∃ instead of ∃!',
     '    (hroot : tp μk ∣ (tp P).comp (tp α)) : ∃! πj, πj ∈ Lp ∧ tp μk ∣ (tp πj).comp (tp α) := by',
     '    (hroot : tp μk ∣ (tp P).comp (tp α)) : ∃ πj, πj ∈ Lp ∧ tp μk ∣ (tp πj).comp (tp α) := by',
     'a weaker statement than signed off (uniqueness)'),
    ('C6c-4b deg_dvd_of_over without hk',
     'theorem deg_dvd_of_over (μk πj α : Poly F) (hk : Irreducible (tp μk)) (hj : Irreducible (tp πj))\n    (hj1 : πj.leadingCoeff = 1) (h : tp μk ∣ (tp πj).comp (tp α)) : πj.natDegree ∣ μk.natDegree := by\n  exact _root_.Risch.GC.C6c.Gate.deg_dvd_of_over μk πj α hk hj hj1 h',
     'theorem deg_dvd_of_over (μk πj α : Poly F) (hj : Irreducible (tp πj))\n    (hj1 : πj.leadingCoeff = 1) (h : tp μk ∣ (tp πj).comp (tp α)) : πj.natDegree ∣ μk.natDegree := by\n  exact _root_.Risch.GC.C6c.Gate.deg_dvd_of_over μk πj α sorry hj hj1 h',
     'a stronger, false statement (μk = z(z − 1), πj = z, α = z: degree 1 ∤ … fails for deg πj = 2 cases)'),
    ('C6c-4b fibreSum without hspan',
     '    (hspan : ∀ l < m.natDegree, ∃ a : Fin f → F[X], tp m ∣ X ^ l - ∑ i, (a i).comp (tp α) * X ^ (i : ℕ))\n    (πj : Poly F) (hπj : πj ∈ Lp) :\n    ((L.filter fun μk => nred μk (sevalQ μk 1 πj [α]).head! == 0).map (·.natDegree)).sum = f * πj.natDegree := by\n  exact _root_.Risch.GC.C6c.Gate.fibreSum m P α L Lp f hL hLp hroot hdeg hspan πj hπj',
     '    (πj : Poly F) (hπj : πj ∈ Lp) :\n    ((L.filter fun μk => nred μk (sevalQ μk 1 πj [α]).head! == 0).map (·.natDegree)).sum = f * πj.natDegree := by\n  exact _root_.Risch.GC.C6c.Gate.fibreSum m P α L Lp f hL hLp hroot hdeg sorry πj hπj',
     'a stronger statement than signed off (without the spanning relation f is unconstrained per πj)'),
    ('C6c-4b exists_span without the divisibility conjunct',
     '    π.natDegree ∣ μ.natDegree ∧ ∀ l, ∃ a : Fin (μ.natDegree / π.natDegree) → Poly K,',
     '    ∀ l, ∃ a : Fin (μ.natDegree / π.natDegree) → Poly K,',
     'a weaker statement than signed off (deg π ∣ deg μ)'),
    ('C6c-4b span_red without ha',
     '    (a : Fin f → Poly K) (ha : ∀ i, a i ∈ PI q) (h : tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ)) :\n    tp (rc q μ) ∣ X ^ l - ∑ i, (tp (rc q (a i))).comp (tp (rc q α)) * X ^ (i : ℕ) := by\n  exact _root_.Risch.GC.C6c.Gate.span_red q μ α hμ hμm hα l a ha h',
     '    (a : Fin f → Poly K) (h : tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ)) :\n    tp (rc q μ) ∣ X ^ l - ∑ i, (tp (rc q (a i))).comp (tp (rc q α)) * X ^ (i : ℕ) := by\n  exact _root_.Risch.GC.C6c.Gate.span_red q μ α hμ hμm hα l a sorry h',
     'a stronger, false statement (non-integral coefficients)'),
    ('C6c-4b squarefree_red without hbez',
     '    (hbez : a * μ + b * CPolynomial.derivative μ = 1) : Squarefree (tp (rc q μ)) := by\n  exact _root_.Risch.GC.C6c.Gate.squarefree_red q μ a b hμ ha hb hbez',
     '    : Squarefree (tp (rc q μ)) := by\n  exact _root_.Risch.GC.C6c.Gate.squarefree_red q μ a b hμ ha hb sorry',
     'a stronger, false statement (μ = (z − p)(z + p)... reduces to z²)'),
    ('C6c-4b coprime_red without hb',
     'theorem coprime_red (μ ν a b : Poly K) (hμ : μ ∈ PI q) (hν : ν ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)\n    (hbez : a * μ + b * ν = 1) : IsCoprime (tp (rc q μ)) (tp (rc q ν)) := by\n  exact _root_.Risch.GC.C6c.Gate.coprime_red q μ ν a b hμ hν ha hb hbez',
     'theorem coprime_red (μ ν a b : Poly K) (hμ : μ ∈ PI q) (hν : ν ∈ PI q) (ha : a ∈ PI q)\n    (hbez : a * μ + b * ν = 1) : IsCoprime (tp (rc q μ)) (tp (rc q ν)) := by\n  exact _root_.Risch.GC.C6c.Gate.coprime_red q μ ν a b hμ hν ha sorry hbez',
     'a stronger, false statement (μ = z, ν = z − p, b = −1/p: both reduce to z)'),
    ('C6c-4b exists_bez_sep without hμ',
     'theorem exists_bez_sep [CharZero K] (μ : Poly K) (hμ : Irreducible (tp μ)) :\n    ∃ a b : Poly K, a * μ + b * CPolynomial.derivative μ = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.exists_bez_sep μ hμ',
     'theorem exists_bez_sep [CharZero K] (μ : Poly K) :\n    ∃ a b : Poly K, a * μ + b * CPolynomial.derivative μ = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.exists_bez_sep μ sorry',
     'a stronger, false statement (μ = z²)'),
    ('C6c-4b exists_bez_coprime without hne',
     '    (hμm : μ.leadingCoeff = 1) (hνm : ν.leadingCoeff = 1) (hne : μ ≠ ν) :\n    ∃ a b : Poly K, a * μ + b * ν = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.exists_bez_coprime μ ν hμ hν hμm hνm hne',
     '    (hμm : μ.leadingCoeff = 1) (hνm : ν.leadingCoeff = 1) :\n    ∃ a b : Poly K, a * μ + b * ν = 1 := by\n  exact _root_.Risch.GC.C6c.Gate.exists_bez_coprime μ ν hμ hν hμm hνm sorry',
     'a stronger, false statement (μ = ν)'),
    ('C6c-4b goodInf_eq without hIC',
     '    {Bs : OrderBasis K} {mcs : MaxCert K} (hIC : IC (RedData.ofPrime R hR) C)\n    (hg : goodInfCK R C Bs mcs = true) :\n    Risch.GC.C6.redBK R Bs = some (rcB (RedData.ofPrime R hR) Bs) ∧\n      Risch.GC.C6.redMCK R mcs = some (rcMC (RedData.ofPrime R hR) mcs) ∧\n      Risch.GC.checkMaxAt (rcC (RedData.ofPrime R hR) C).atInf (rcB (RedData.ofPrime R hR) Bs)\n        (rcMC (RedData.ofPrime R hR) mcs) = true := by\n  exact _root_.Risch.GC.C6c.Gate.goodInf_eq R hR hIC hg',
     '    {Bs : OrderBasis K} {mcs : MaxCert K}\n    (hg : goodInfCK R C Bs mcs = true) :\n    Risch.GC.C6.redBK R Bs = some (rcB (RedData.ofPrime R hR) Bs) ∧\n      Risch.GC.C6.redMCK R mcs = some (rcMC (RedData.ofPrime R hR) mcs) ∧\n      Risch.GC.checkMaxAt (rcC (RedData.ofPrime R hR) C).atInf (rcB (RedData.ofPrime R hR) Bs)\n        (rcMC (RedData.ofPrime R hR) mcs) = true := by\n  exact _root_.Risch.GC.C6c.Gate.goodInf_eq R hR sorry hg',
     'a stronger statement than signed off (a non-integral curve)'),
    ('C6c-4b redGate_of_at without hat',
     '    (hat : GateAt R C B mc Bi mci Bs mcs δ s) :\n    redGateC R C B mc Bi mci Bs mcs δ s m = true := by\n  exact _root_.Risch.GC.C6c.Gate.redGate_of_at R hR S C hA s hs m hm hdeg hone hat',
     '    :\n    redGateC R C B mc Bi mci Bs mcs δ s m = true := by\n  exact _root_.Risch.GC.C6c.Gate.redGate_of_at R hR S C hA s hs m hm hdeg hone sorry',
     'a stronger, false statement (the gate refuses at p = 2, or at a bad prime)'),
    ('C6c-4b cofinite_intP at one prime',
     '    ∃ b₀, ∀ b, b₀ ≤ b → ∀ a ∈ L,\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       intP (Dsys.find b k) a) = true := by',
     '    ∃ b, ∀ a ∈ L,\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       intP (Dsys.find b k) a) = true := by',
     'a weaker statement than signed off (one prime, not cofinitely many)'),
    ('C6c-4b goodInfAt_cofinite without hBs',
     '    {mcs : MaxCert K} (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :\n    ∃ b₀, ∀ b, b₀ ≤ b →\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       goodInfCK (Dsys.find b k) C Bs mcs) = true := by\n  exact _root_.Risch.GC.C6c.Gate.goodInfAt_cofinite Dsys k hBs',
     '    {mcs : MaxCert K} :\n    ∃ b₀, ∀ b, b₀ ≤ b →\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       goodInfCK (Dsys.find b k) C Bs mcs) = true := by\n  exact _root_.Risch.GC.C6c.Gate.goodInfAt_cofinite Dsys k sorry',
     'a stronger, false statement (a pair that fails checkMaxAt over K)'),
    ('C6c-4b gateAt_cofinite without hBs',
     '    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :\n    ∃ b₀, ∀ b, b₀ ≤ b →\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       GateAt (Dsys.find b k) C B mc Bi mci Bs mcs δ s) := by\n  exact _root_.Risch.GC.C6c.Gate.gateAt_cofinite Dsys k S C hA s hs hBs',
     '    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) :\n    ∃ b₀, ∀ b, b₀ ≤ b →\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       GateAt (Dsys.find b k) C B mc Bi mci Bs mcs δ s) := by\n  exact _root_.Risch.GC.C6c.Gate.gateAt_cofinite Dsys k S C hA s hs sorry',
     "a stronger statement than signed off (§28.27 (A)'s hBs)"),
    ('C6c-4b redGate_cofinite without hdeg',
     '    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :\n    ∃ b₀, ∀ b, b₀ ≤ b →\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       redGateC (Dsys.find b k) C B mc Bi mci Bs mcs δ s m) = true := by\n  exact _root_.Risch.GC.C6c.Srch.redGate_cofinite Dsys k S C hA s hs hBs m hm hdeg hone',
     '    (hm : Risch.GC.K.checkMults s m = true) (hone : mc.one.length ≤ C.n) :\n    ∃ b₀, ∀ b, b₀ ≤ b →\n      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩\n       redGateC (Dsys.find b k) C B mc Bi mci Bs mcs δ s m) = true := by\n  exact _root_.Risch.GC.C6c.Srch.redGate_cofinite Dsys k S C hA s hs hBs m hm sorry hone',
     'a stronger, false statement (the gate checks deg D̄ = 0)'),
    ('C6c-4b primeTestC_cofinite without hbase',
     "    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :\n    ∃ b₀, ∀ b, b₀ ≤ b → primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by\n  exact _root_.Risch.GC.C6c.Srch.primeTestC_cofinite D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase",
     "    (a : List K') :\n    ∃ b₀, ∀ b, b₀ ≤ b → primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by\n  exact _root_.Risch.GC.C6c.Srch.primeTestC_cofinite D' k ι S C hA s hs hBs m hm hdeg hone xA yA a sorry",
     'a stronger, false statement (primeTestC checks the base point)'),
    ('C6c-4b exists_primeTestC without hBs',
     "    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)\n    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')\n    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :\n    ∃ b, primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by\n  exact _root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase",
     "    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)\n    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')\n    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :\n    ∃ b, primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by\n  exact _root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs sorry m hm hdeg hone xA yA a hbase",
     "a stronger statement than signed off (§28.27 (A)'s hBs)"),
    ('C6c-4b primeSearchC_spec without leastness',
     "        (primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) = true ∧\n      ∀ b < primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase,\n        primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = false := by",
     "        (primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) = true := by",
     'a weaker statement than signed off (the least passing index)'),
    ('liftPZ body dropping the top coefficient',
     '  ((((List.range (g.natDegree + 1)).map fun i =>',
     '  ((((List.range g.natDegree).map fun i =>',
     "a different definition (the lift loses g's leading term)"),
    ('rq body after x ↦ x²',
     '  (((Ideal.Quotient.mk _).comp (CPolynomial.ringEquiv (R := Fk)).toRingHom) :',
     '  (((Ideal.Quotient.mk _).comp ((Polynomial.expand Fk 2).toRingHom.comp (CPolynomial.ringEquiv (R := Fk)).toRingHom)) :',
     'a different definition (reduction mod μk of a(z²), not a(z))'),
    ('SRp body without integrality',
     '  ((∀ i, lget u i ∈ PI q ∧ rq μk (lget v i) = rq μk (rc q (lget u i))) : Prop) := rfl',
     '  ((∀ i, rq μk (lget v i) = rq μk (rc q (lget u i))) : Prop) := rfl',
     'a different definition (rc q is multiplicative only on PI q)'),
    ('ZRp body without the length condition',
     '  ((U.length = V.length ∧ ∀ i, SRp q μk (zget U i) (zget V i)) : Prop) := rfl',
     '  ((∀ i, SRp q μk (zget U i) (zget V i)) : Prop) := rfl',
     'a different definition (Z-polynomials of different lengths)'),
    ('ModRed without the dvd field',
     '    (_int : μ ∈ PI q) (_monic : (tp μ).Monic) (_kmonic : (tp μk).Monic) (_dvd : tp μk ∣ tp (rc q μ)),',
     '    (_int : μ ∈ PI q) (_monic : (tp μ).Monic) (_kmonic : (tp μk).Monic),',
     'a different structure (μk need not divide μ̄)'),
    ("BezAt body without the witness's integrality",
     '  ((sord μ T u < T → ∃ b ∈ PI q, nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl',
     '  ((sord μ T u < T → ∃ b, nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl',
     'a different definition (the inverse always exists over K: exists_bez; only its integrality is the hypothesis)'),
    ('BezR body without intP',
     '  ((sord μ T u < T → ∃ b, intP R b = true ∧ nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl',
     '  ((sord μ T u < T → ∃ b, nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl',
     "a different definition (no prime dependence: the draft's probe 8's 1/3 would pass)"),
    ("PlaceBez body without the uniformizer's witness",
     '  ((BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 ∧\n    BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1) :\n    Prop) := rfl',
     '  ((BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2) :\n    Prop) := rfl',
     'a different definition (two exactness witnesses per place)'),
    ('sepRowK body with ≥ at wi',
     '  oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi && oj < wj.ys.length && sord wj.μ Tj nj == oj) : Bool) := rfl',
     '  oi + 1 < wi.ys.length && sord wi.μ Ti ni ≥ oi && oj < wj.ys.length && sord wj.μ Tj nj == oj) : Bool) := rfl',
     'a different definition (order ≥ 0 at wi: every separator passes there)'),
    ('IsFac body without Nodup',
     '  ((L.prod = m ∧ L.Nodup ∧ ∀ g ∈ L, g.leadingCoeff = 1 ∧ Irreducible (tp g)) : Prop) := rfl',
     '  ((L.prod = m ∧ ∀ g ∈ L, g.leadingCoeff = 1 ∧ Irreducible (tp g)) : Prop) := rfl',
     'a different definition (repeated factors)'),
    ('FibreAt body without squarefree μ̄',
     '  (((∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ)) ∧ PlaceBez R C B w ∧',
     '  (((∀ w ∈ fw.places, PlaceBez R C B w ∧',
     'a different definition (two reduced places over one K-place could coincide)'),
    ('GateAt without the goodS field (the one-pair structure)',
     '    (_goodS : goodInfCK R C Bs mcs = true)\n',
     '',
     "a different structure (§28.27 (A)'s field: the support pair's good reduction)"),
    ('primeSearchC body + 1',
     "  ((Nat.find (_root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase)) :\n    ℕ) := rfl",
     "  ((Nat.find (_root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) + 1) :\n    ℕ) := rfl",
     'a different definition (off by one: not the least passing index)'),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem intP_iff ', 'theorem  intP_iff ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C6c4bStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c6c4b_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr65C6c4bStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C6c4bStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
