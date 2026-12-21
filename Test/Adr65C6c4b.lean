import Risch.GC.C6c4.GateAt

/-!
# ADR 0065 C6c-4b: probes (checklist items 2, 3, 5, 8; rules 9, 9b)

The probe sections of the signed draft v1's `Probes.lean` (`~/scratch/adr65/c6c/d4b/frozen-v1/`, sha256
`f8af42b3df333ec3…`) and the checklist's `ProbesExtra.lean` (`~/scratch/adr65/c6c/d4b/ck78/`), unchanged, on the
built definitions, and a new probe for mutant M5 (`sepRowK` reading `Tj` from `wi`; §28.25 item 8).

Negative control (scratch, `~/scratch/adr65/c6c/b4b/negctl/`): two guards flipped give exactly two errors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Probes (checklist items 2, 3, 5; rules 9, 9b): the series layer, the value lemma, the fibre sum -/

namespace C6c4bProbes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord Risch.GC.C6c.Gate
open Risch.GC.K (DegOnePrime PlaceWK FibreWK checkPlaceK)

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

local notation "Rp" => Risch.K0.G5C.Rp
abbrev W := Risch.K0.G5C.WQ

def X : PQ := CPolynomial.X
/-- `y² = x³ + 1` (genus 1); `y/x·dx` (C6c-3/C6c-4's probe 1). Its support has a degree-2 place over
`x² − x + 1` (`μ = z² − z + 1`, `f = 1`). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `y² = x³ − 2`; `y/(x − 3)·dx` (probe 2; `p = 5` is bad: the places over `x = 3` have `dinv = ∓1/10`). -/
def Cm : Curve := ⟨2, [-(X ^ 3) + 2, 0]⟩
/-- `y² = x + 1` (genus 0), `y/x·dx`. -/
def Cg : Curve := ⟨2, [-X - 1, 0]⟩
def Ie : AlgInput := ⟨Ce, [0, 1], X⟩
def Im : AlgInput := ⟨Cm, [0, 1], X - 3⟩
/-- `y² = x³ + 1`, `y/(x − 1)·dx`: one place over `x = 1` with `μ = z² − 2` (`f = 2`): it splits at `p = 7` and is
inert at `p = 5, 11`. -/
def I3 : AlgInput := ⟨Ce, [0, 1], X - 1⟩
def Ig : AlgInput := ⟨Cg, [0, 1], X⟩
/-- `y² = x³ + 1` with poles over `x = 0` and `x = 5` (resp. `x = 2`, `x = 7`): two `K`-fibres that collide mod 5. -/
def I5 : AlgInput := ⟨Ce, [0, 1], X * (X - 5)⟩
def I6 : AlgInput := ⟨Ce, [0, 1], (X - 2) * (X - 7)⟩

section
variable (R : DegOnePrime ℚ) [Fact R.p.Prime]

/-- `SRp`, decided on the first `T` entries: integral, and congruent mod `μk` to the reduction. -/
def srelB (μk : Poly (ZMod R.p)) (T : ℕ) (u : List PQ) (v : List (Poly (ZMod R.p))) : Bool :=
  (List.range T).all fun i => intP R (lget u i) && nred μk (lget v i - redP0 R (lget u i)) == 0
/-- `ZRp`, decided. -/
def zrelB (μk : Poly (ZMod R.p)) (T : ℕ) (U : SZ ℚ) (V : SZ (ZMod R.p)) : Bool :=
  U.length == V.length && (List.range U.length).all fun i => srelB R μk T (zget U i) (zget V i)

/-- For one `K`-place: per reduced place `(μk, πj)`: `[ZRp G, SRp unif num/den, SRp resgen num/den, sord exact
(unif den, unif num, resgen den), checkPlaceK irrZp on the reduced place]` (L1-16, L1-17, L1-10, L1-18). -/
def rows (C : Curve) (B : OrderBasis) (C0 : Curve (ZMod R.p)) (B0 : OrderBasis (ZMod R.p))
    (πjs : List (Poly (ZMod R.p))) (w : PlaceWK ℚ W) : List (List Bool) :=
  let T := max (w.M + 1) (w.ys.length + 1)
  (facZp R.p (redP0 R w.μ)).flatMap fun μk =>
    (πjs.filter fun πj => nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! == 0).map fun πj =>
      let w0 := redPlaceAt R w μk πj
      let eu := w.elemSeries C B T w.unif
      let eu0 := w0.elemSeries C0 B0 T (w.unif.map (redP0 R))
      let er := w.elemSeries C B T w.resgen
      let er0 := w0.elemSeries C0 B0 T (w.resgen.map (redP0 R))
      [zrelB R μk T (w.G C T) (w0.G C0 T), srelB R μk T eu.1 eu0.1, srelB R μk T eu.2 eu0.2,
       srelB R μk T er.1 er0.1, srelB R μk T er.2 er0.2,
       sord w.μ T eu.2 == sord μk T eu0.2, sord w.μ T eu.1 == sord μk T eu0.1, sord w.μ T er.2 == sord μk T er0.2,
       checkPlaceK (irrZp R.p) C0 B0 πj w0]

/-- The run's data for `inp`: `(C, B, mc, Bi, mci, δ, s, m, reduced data)`. -/
def dataOf (inp : AlgInput) : Option (OrderBasis × MaxCert × OrderBasis × MaxCert × List ℤ ×
    Risch.GC.K.WSuppK ℚ W × Mults) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) => some (B, mc, Bi, mci, δ, s, divMults (scaleOf Δ) Δ)
    | none => none
  | _ => none

/-- All rows over the support (finite fibres against `C`, `B`; the fibre at infinity against `C.atInf` and the
support's `Bs`, `πj = X`, as `GateAt`'s `FibreAt R C.atInf Bs s.inf` (§28.27 (A); moved from the accepted `Bi`,
2026-12-20). -/
def allRows (inp : AlgInput) : Option (List (List Bool)) := do
  let (B, mc, Bi, mci, _, s, _) ← dataOf inp
  let (Bs, mcs) ← R2.finite inp.C.atInf
  let (C0, B0, _, _, _, Bs0, _) ← redAll R inp.C B mc Bi mci Bs mcs
  pure ((s.fins.flatMap fun fw => fw.places.flatMap fun w => rows R inp.C B C0 B0 (facZp R.p (redP0 R fw.π)) w) ++
    (s.inf.places.flatMap fun w => rows R inp.C.atInf Bs C0.atInf Bs0 [pXK] w))

def layerOK (inp : AlgInput) : Option Bool := (allRows R inp).map fun r => !r.isEmpty && r.all (·.all id)

-- (10) The fibre at infinity against the support's `Bs` (§28.27 (A); moved from `Bi`, 2026-12-20, ADR 0065 §28.33):
-- on the two-pair regression curves (`Bi ≠ Bs`; `Test/Adr65TwoPair.lean`) the rows at infinity pass on `Bs`, and the
-- control `allRowsBi` (the previous text, rows at infinity on the accepted `Bi`) fails there. On every probe above the
-- two texts give the same rows (rule-14 record: no expected value changed).
/-- The control: `allRows`'s previous text, the fibre at infinity against the accepted `Bi`. -/
def allRowsBi (inp : AlgInput) : Option (List (List Bool)) := do
  let (B, mc, Bi, mci, _, s, _) ← dataOf inp
  let (Bs, mcs) ← R2.finite inp.C.atInf
  let (C0, B0, _, Bi0, _, _, _) ← redAll R inp.C B mc Bi mci Bs mcs
  pure ((s.fins.flatMap fun fw => fw.places.flatMap fun w => rows R inp.C B C0 B0 (facZp R.p (redP0 R fw.π)) w) ++
    (s.inf.places.flatMap fun w => rows R inp.C.atInf Bi C0.atInf Bi0 [pXK] w))
def layerOKBi (inp : AlgInput) : Option Bool := (allRowsBi R inp).map fun r => !r.isEmpty && r.all (·.all id)

/-- `[intSuppC, goodRedCK, redGateC]`. -/
def gate (inp : AlgInput) : Option (List Bool) := do
  let (B, mc, Bi, mci, δ, s, m) ← dataOf inp
  let (Bs, mcs) ← R2.finite inp.C.atInf
  pure [intSuppC R s, Risch.GC.C6.goodRedCK R inp.C B mc Bi mci δ, redGateC R inp.C B mc Bi mci Bs mcs δ s m]

/-- Item 9 (`fibreSum`), items 6, 8, per `K`-place `w` of a fibre `π` (`πj` over `facZp π̄`, or `X` at infinity):
`Σ_{μk over πj} deg μk = (deg μ / deg π)·deg πj`, `deg πj ∣ deg μk`, every `μk` over exactly one `πj`, and
`deg μ̄ = deg μ`. -/
def fsumW (π : PQ) (πjs : List (Poly (ZMod R.p))) (w : PlaceWK ℚ W) : Bool :=
  let L := facZp R.p (redP0 R w.μ)
  let ov := fun (πj μk : Poly (ZMod R.p)) => nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! == 0
  (redP0 R w.μ).natDegree == w.μ.natDegree &&
  πjs.all (fun πj => ((L.filter (ov πj)).map (·.natDegree)).sum == (w.μ.natDegree / π.natDegree) * πj.natDegree &&
    (L.filter (ov πj)).all fun μk => μk.natDegree % πj.natDegree == 0) &&
  L.all fun μk => (πjs.filter fun πj => ov πj μk).length == 1

def fsumOK (inp : AlgInput) : Option Bool := do
  let (_, _, _, _, _, s, _) ← dataOf inp
  pure ((s.fins.all fun fw => fw.places.all (fsumW R fw.π (facZp R.p (redP0 R fw.π)))) &&
    s.inf.places.all (fsumW R pXK [pXK]))

/-- The number of reduced places over the `K`-place with `μ = μ0`. -/
def nRed (inp : AlgInput) (μ0 : PQ) : Option ℕ := do
  let (_, _, _, _, _, s, _) ← dataOf inp
  pure (((s.fins.flatMap (·.places)).filter (·.μ == μ0)).map fun w => (facZp R.p (redP0 R w.μ)).length).sum
end

/-- **L2 (the value lemma's converse), over `K`**: at every place of the support, for every `g ∈ gs`, the element
`g(resgen)` has numerator order `≥ o` and coefficient `≡ g·d_o mod μ` at `o` (`polyAt_value_series`); with
`shift = 1` the congruence is tested against `g + 1` instead (a negative control: it must fail). -/
def valW (C : Curve) (B : OrderBasis) (mc : MaxCert) (gs : List PQ) (shift : ℚ) (w : PlaceWK ℚ W) : List Bool :=
  let T := max (w.M + 1) (w.ys.length + 1)
  gs.map fun g =>
    let nd := w.elemSeries C B T (polyAtCoords C.n mc g w.resgen)
    let o := sord w.μ T nd.2
    decide (o ≤ sord w.μ T nd.1) && nred w.μ (lget nd.1 o - (g + pC shift) * lget nd.2 o) == 0

def valAll (inp : AlgInput) (gs : List PQ) (shift : ℚ) : Option (List Bool) := do
  let (B, mc, Bi, mci, _, s, _) ← dataOf inp
  pure ((s.fins.flatMap fun fw => fw.places.flatMap (valW inp.C B mc gs shift)) ++
    s.inf.places.flatMap (valW inp.C.atInf Bi mci gs shift))

def gs0 : List PQ := [X, X ^ 2, X + 1, X ^ 2 - 2, X ^ 3 - X + 5, X ^ 2 - X + 1, 0, 1]

/-- **Item 11 at `I3`, `p = 7`**: the two reduced places over the `K`-place `μ = z² − 2` (`μa = z − 3`, `μb = z + 3`):
`[row (a, b) with μa(resgen), row (b, a) with μb(resgen), row (a, b) with the wrong factor μb(resgen) (forged),
polyAtCoords_red: the reduced K-level μ̃a(resgen) is the reduced computation, value lemma at g = μ̃a]`. -/
def sameRows (R : DegOnePrime ℚ) [Fact R.p.Prime] (inp : AlgInput) (μ0 : PQ) : Option (List Bool) := do
  let (B, mc, Bi, mci, _, s, _) ← dataOf inp
  let (Bs, mcs) ← R2.finite inp.C.atInf
  let (C0, B0, mc0, _, _, _, _) ← redAll R inp.C B mc Bi mci Bs mcs
  let fw ← s.fins.find? fun fw => fw.places.any (·.μ == μ0)
  let w ← fw.places.find? (·.μ == μ0)
  let πj ← (facZp R.p (redP0 R fw.π)).head?
  match facZp R.p (redP0 R w.μ) with
  | [μa, μb] =>
    let rg0 := w.resgen.map (redP0 R)
    let wa := redPlaceAt R w μa πj
    let wb := redPlaceAt R w μb πj
    let ga : PQ := liftPZ R μa
    let kpa := polyAtCoords inp.C.n mc ga w.resgen
    let rpa := polyAtCoords inp.C.n mc0 μa rg0
    pure [sepRowK C0 B0 wa wb rpa, sepRowK C0 B0 wb wa (polyAtCoords inp.C.n mc0 μb rg0),
      sepRowK C0 B0 wa wb (polyAtCoords inp.C.n mc0 μb rg0),
      (List.range inp.C.n).all (fun j => lget rpa j == redP0 R (lget kpa j)),
      (valW inp.C B mc [ga] 0 w).all id]
  | _ => none

/-- **Rule 9b: forged reductions** at a place `w` (first place over `μ0`, first reduced factor): `[honest relation
and check, α + 1 (wrong residue of α): relation, check; c + 1: relation, check; μk = z − 1 (not a factor of μ̄):
check]`. -/
def forged (R : DegOnePrime ℚ) [Fact R.p.Prime] (inp : AlgInput) (μ0 : PQ) : Option (List Bool) := do
  let (B, mc, Bi, mci, _, s, _) ← dataOf inp
  let (Bs, mcs) ← R2.finite inp.C.atInf
  let (C0, B0, _, _, _, _, _) ← redAll R inp.C B mc Bi mci Bs mcs
  let fw ← s.fins.find? fun fw => fw.places.any (·.μ == μ0)
  let w ← fw.places.find? (·.μ == μ0)
  let πj ← (facZp R.p (redP0 R fw.π)).head?
  let μk ← (facZp R.p (redP0 R w.μ)).head?
  let T := max (w.M + 1) (w.ys.length + 1)
  let w0 := redPlaceAt R w μk πj
  let wα : PlaceWK (ZMod R.p) RabW := { w0 with α := w0.α + 1 }
  let wc : PlaceWK (ZMod R.p) RabW := { w0 with c := w0.c + 1 }
  let wμ := redPlaceAt R w (CPolynomial.X - 1) πj
  pure [zrelB R μk T (w.G inp.C T) (w0.G C0 T), checkPlaceK (irrZp R.p) C0 B0 πj w0,
    zrelB R μk T (w.G inp.C T) (wα.G C0 T), checkPlaceK (irrZp R.p) C0 B0 πj wα,
    zrelB R μk T (w.G inp.C T) (wc.G C0 T), checkPlaceK (irrZp R.p) C0 B0 πj wc,
    checkPlaceK (irrZp R.p) C0 B0 πj wμ]

/-- A forged prime: `p = 7` with every residue shifted by `1` (not a ring map). -/
def Rshift : DegOnePrime ℚ := ⟨7, (Rp 7).isInt, fun a => (show ZMod 7 from (Rp 7).res a) + 1⟩
instance : Fact Rshift.p.Prime := ⟨by norm_num [Rshift]⟩

/-- **L1-10 (`sord` exactness) on a synthetic series**: `u = [3, 1]` over `μ = z` has `K`-order `0`; its exactness
witness is `b = 1/3`. `[K-order, reduced order, BezR's witness integral]`. -/
def sordEx (R : DegOnePrime ℚ) [Fact R.p.Prime] : ℕ × ℕ × Bool :=
  let u : List PQ := [pC 3, 1]
  let μ : PQ := X
  (sord μ 2 u, sord (CPolynomial.X) 2 (u.map (redP0 R)), intP R (pC (1 / 3)) &&
    nred μ (pC (1 / 3) * lget u (sord μ 2 u)) == 1)

/-- **L1-6 with a degree drop** (`p ∣ lc a`): Horner over `K` and
over `𝔽_p` are related (`[deg ā, SRp]`), here at `p = 7` with `a = 7x² + x + 1`, `x(t) = z + t`, `μ = z² − 2`,
`μk = z − 3` (`3² ≡ 2 mod 7`). -/
def dropEx : ℕ × Bool :=
  let a : PQ := pC 7 * X ^ 2 + X + 1
  let μ : PQ := X ^ 2 - 2
  let μk : Poly (ZMod (Rp 7).p) := CPolynomial.X - 3
  let xs : List PQ := [X, 1, 0, 0]
  ((redP0 (Rp 7) a).natDegree,
    srelB (Rp 7) μk 4 (sevalQ μ 4 a xs) (sevalQ μk 4 (redP0 (Rp 7) a) (xs.map (redP0 (Rp 7)))))


/-! Results. -/
-- (1) the series layer at good primes (L1-16, L1-17, L1-10, L1-18): every reduced place of every fibre (fibre at
-- infinity included) is related to its K-place, its orders are exact, and it passes checkPlaceK irrZp
#guard [layerOK (Rp 5) Ie, layerOK (Rp 7) Ie, layerOK (Rp 7) Im, layerOK (Rp 5) I3, layerOK (Rp 7) I3,
  layerOK (Rp 11) I3, layerOK (Rp 5) Ig, layerOK (Rp 7) Ig] == List.replicate 8 (some true)
-- (2) the bad prime p = 5 on y² = x³ − 2: the places over x = 3 are flagged non-integral (G's relation fails:
-- ys, dinv = ∓1/10 are not 5-integral) and the reduced place fails its check; intSuppC is false, the gate refuses
#guard (allRows (Rp 5) Im).bind (·.head?) == some [false, true, true, true, true, true, true, true, false]
#guard gate (Rp 5) Im == some [false, true, false]
#guard [gate (Rp 7) Im, gate (Rp 5) I3, gate (Rp 7) I3, gate (Rp 11) I3, gate (Rp 5) Ig] ==
  List.replicate 5 (some [true, true, true])
-- (3) the degree-2 places: μ = z² − 2 (I3) splits at 7 (two reduced places) and is inert at 5 and 11;
-- μ = z² − z + 1 (Ie) splits at 7 and is inert at 5
#guard [nRed (Rp 5) I3 (X ^ 2 - 2), nRed (Rp 7) I3 (X ^ 2 - 2), nRed (Rp 11) I3 (X ^ 2 - 2),
  nRed (Rp 5) Ie (X ^ 2 - X + 1), nRed (Rp 7) Ie (X ^ 2 - X + 1)] == [some 1, some 2, some 1, some 1, some 2]
-- (4) the fibre sum (L3-5) with items 6, 8: over every πj the μk add up to f·deg πj, deg πj ∣ deg μk, each μk over
-- exactly one πj, deg μ̄ = deg μ
#guard [fsumOK (Rp 5) Ie, fsumOK (Rp 7) Ie, fsumOK (Rp 7) Im, fsumOK (Rp 5) I3, fsumOK (Rp 7) I3,
  fsumOK (Rp 11) I3, fsumOK (Rp 7) Ig] == List.replicate 7 (some true)
-- (5) the value lemma's converse over K (L2-2) at every place of the three curves, eight g each; the negative
-- control (g + 1 in the congruence) fails at every place and every g
#guard [(valAll Ie gs0 0).map (·.all id), (valAll Im gs0 0).map (·.all id), (valAll I3 gs0 0).map (·.all id),
  (valAll Ig gs0 0).map (·.all id)] == List.replicate 4 (some true)
#guard [(valAll Ie gs0 1).map (·.any id), (valAll Im gs0 1).map (·.any id), (valAll I3 gs0 1).map (·.any id)] ==
  List.replicate 3 (some false)
-- (6) item 11 at I3, p = 7: both same-place separator rows pass; the wrong factor's separator fails (forged);
-- polyAtCoords commutes with reduction (L1-14); the value lemma at g = lift of μa
#guard sameRows (Rp 7) I3 (X ^ 2 - 2) == some [true, true, false, true, true]
-- (7) forged reductions (rule 9b) at I3's μ = z² − 2, p = 7: honest [relation, check] pass; α + 1 and c + 1 break
-- both; a non-factor μk = z − 1 fails the check
#guard forged (Rp 7) I3 (X ^ 2 - 2) == some [true, true, false, false, false, false, false]
-- a forged prime (residues shifted by 1, not a ring map): the layer's relation fails and the gate refuses;
-- C6c-4's forged record ⟨5, true, 0⟩ likewise
#guard layerOK Rshift I3 == some false
#guard (gate Rshift I3).map (·.getLast?) == some (some false)
-- (8) sord exactness (L1-10): u = [3, 1] over μ = z, K-order 0; at p = 3 the reduced order is 1 and the witness
-- 1/3 is not integral; at p = 5 the orders agree and the witness is integral
#guard sordEx (Rp 3) == (0, 1, false)
#guard sordEx (Rp 5) == (0, 0, true)
-- (10) two K-fibres colliding mod p (item 14, GateAt.copπ): at p = 5 the support is integral, the curve has good
-- reduction, every reduced place passes and every fibre sum holds, yet the gate refuses (π̄ = x twice, resp. x − 2);
-- at p = 11 (resp. 7) it passes
#guard [gate (Rp 5) I5, gate (Rp 11) I5, gate (Rp 5) I6, gate (Rp 7) I6] ==
  [some [true, true, false], some [true, true, true], some [true, true, false], some [true, true, true]]
#guard [layerOK (Rp 5) I5, layerOK (Rp 5) I6, fsumOK (Rp 5) I5, fsumOK (Rp 5) I6] == List.replicate 4 (some true)
-- (9) L1-6 with a degree drop (p ∣ lc a): 7x² + x + 1 reduces to x + 1 at 7, and Horner is still related
#guard dropEx == (1, true)
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
/-- `y⁴ = x² + 1` and `y⁴ = 2x² + 1` (`Test/Adr65TwoPair.lean`'s `Cq2`, `Cq2b`), `dx/x`. -/
def Iq2 : AlgInput := ⟨⟨4, [-(X ^ 2) - 1, 0, 0, 0]⟩, [1, 0, 0, 0], X⟩
def Iq2b : AlgInput := ⟨⟨4, [-(2 * X ^ 2) - 1, 0, 0, 0]⟩, [1, 0, 0, 0], X⟩
#guard [layerOK (Rp 13) Iq2, layerOK (Rp 7) Iq2b, layerOK (Rp 17) Iq2b] == List.replicate 3 (some true)
#guard [layerOKBi (Rp 13) Iq2, layerOKBi (Rp 7) Iq2b, layerOKBi (Rp 17) Iq2b] == List.replicate 3 (some false)
#guard [allRows (Rp 5) Ie == allRowsBi (Rp 5) Ie, allRows (Rp 7) Im == allRowsBi (Rp 7) Im,
  allRows (Rp 7) I3 == allRowsBi (Rp 7) I3] == [true, true, true]

end C6c4bProbes

/-! # Extra probes (checklist item 8, 2026-12-18): the draft's Prop-valued definitions (proofs-on mode)

Each theorem is a property a draft lemma consumes (elimination: `SRp_int`, …) or an instance the definition must
accept or refuse (`srp_shift`, `srp_tail`, `bezAt_vacuous`, `bezAt_at_order`, `isFac_nodup`, `isFac_monic`,
`bezAt_int`, `gateAt_mk`). The mutation the theorem is aimed at is named in its docstring. -/

namespace C6c4bExtra
open CompPoly Risch Risch.GC Risch.AlgC Risch.GC.C6c.Gate Polynomial
open Risch.GC.C6 (RedData PI rc rcL IL rc_zero coeff_mem_of_PI)
open Risch.GC.K (DegOnePrime PlaceWK FibreWK WSuppK)
open Risch.GC.C6c.Ord

local notation "tp" => CPolynomial.toPoly

section Generic
variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma rq_self (μk : Poly Fk) : rq μk μk = 0 := by
  show Ideal.Quotient.mk _ (CPolynomial.ringEquiv μk) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, CPolynomial.ringEquiv_apply]
  exact Ideal.mem_span_singleton_self _

/-- (P1) A related series is integral (`nred_red` and `SRp_sevalQ` consume it). -/
theorem srp_int {μk : Poly Fk} {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) (i : ℕ) :
    lget u i ∈ PI q := (h i).1

/-- (P2) A related series is congruent to the reduction, entrywise. -/
theorem srp_cong {μk : Poly Fk} {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) (i : ℕ) :
    rq μk (lget v i) = rq μk (rc q (lget u i)) := (h i).2

/-- (P3) Congruence, not equality: `[a]` is related to `[ā + μk]` (the reduced computation's `nred μk` and the
`K`-side's `nred μ` give different representatives). -/
theorem srp_shift {a : Poly K} (ha : a ∈ PI q) (μk : Poly Fk) : SRp q μk [a] [rc q a + μk] := by
  intro i
  rcases i with _ | i
  · refine ⟨ha, ?_⟩
    simp only [lget, List.getD_cons_zero]
    rw [map_add, rq_self, add_zero]
  · simp only [lget, List.getD_cons_succ, List.getD_nil, rc_zero]
    exact ⟨(PI q).zero_mem, trivial⟩

/-- (P4) Entries past `u`'s length count: `[]` is not related to `[1]` (mod a nonconstant `μk`). -/
theorem srp_tail (μk : Poly Fk) (hk : 0 < (tp μk).natDegree) : ¬ SRp q μk [] [1] := by
  intro h
  have h0 := (h 0).2
  simp only [lget, List.getD_cons_zero, List.getD_nil, rc_zero, map_zero] at h0
  have h1 : Ideal.Quotient.mk (Ideal.span {tp μk}) 1 = 0 := by
    have : rq μk 1 = Ideal.Quotient.mk (Ideal.span {tp μk}) 1 := by
      show Ideal.Quotient.mk _ (CPolynomial.ringEquiv 1) = _
      simp
    rw [← this]; exact h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  have := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
  simp at this; omega

/-- (P5) Related `Z`-polynomials have the same length. -/
theorem zrp_len {μk : Poly Fk} {U : SZ K} {V : SZ Fk} (h : ZRp q μk U V) : U.length = V.length := h.1

/-- (P6–P8) The modulus facts `nred_red` consumes. -/
theorem modRed_facts {μ : Poly K} {μk : Poly Fk} (h : ModRed q μ μk) :
    μ ∈ PI q ∧ (tp μ).Monic ∧ (tp μk).Monic := ⟨h.int, h.monic, h.kmonic⟩

/-- (P9) `μk ∣ μ̄`: `μ̄ ≡ 0 mod μk` (what makes `nred μ` invisible mod `μk`). -/
theorem modRed_rq {μ : Poly K} {μk : Poly Fk} (h : ModRed q μ μk) : rq μk (rc q μ) = 0 := by
  show Ideal.Quotient.mk _ (CPolynomial.ringEquiv _) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, CPolynomial.ringEquiv_apply]
  exact Ideal.mem_span_singleton.2 h.dvd

end Generic

section Nred
variable {K : Type} [Field K] [DecidableEq K]

lemma nred_self {μ : Poly K} (hm : (tp μ).Monic) : nred μ μ = 0 := by
  apply CPolynomial.toPoly_injective
  rw [nred, Risch.GC.toPoly_mod_monic hm, EuclideanDomain.mod_self, CPolynomial.toPoly_zero]

lemma nred_small {μ a : Poly K} (hm : (tp μ).Monic) (ha : (tp a).degree < (tp μ).degree) : nred μ a = a := by
  apply CPolynomial.toPoly_injective
  rw [nred, Risch.GC.toPoly_mod_monic hm]
  exact (Polynomial.mod_eq_self_iff hm.ne_zero).2 ha

lemma nred_ne {μ a : Poly K} (hm : (tp μ).Monic) (ha : (tp a).degree < (tp μ).degree) (h0 : a ≠ 0) :
    nred μ a ≠ 0 := by
  rw [nred_small hm ha]; exact h0

/-- `[μ, 1]` over a monic nonconstant `μ` has order `1`. -/
lemma sord_mu_one {μ : Poly K} (hm : (tp μ).Monic) (hd : 0 < (tp μ).natDegree) : sord μ 2 [μ, 1] = 1 := by
  have h1 : nred μ 1 ≠ 0 :=
    nred_ne hm (by rw [CPolynomial.toPoly_one, Polynomial.degree_one]; exact Polynomial.natDegree_pos_iff_degree_pos.1 hd)
      one_ne_zero
  simp [sord, List.range_succ, lget, nred_self hm, h1]

end Nred

section Bez
variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- (P10) No witness is needed when the order is not inside the truncation (`T = 0`). -/
theorem bezAt_vacuous (μ : Poly K) (u : List (Poly K)) : BezAt q μ 0 u := by
  intro h
  simp [sord] at h

/-- (P12) The witness inverts the coefficient at the order `o`, not at `0`: `[μ, 1]` has `o = 1` (and `u₀ = μ ≡ 0`),
witness `1`. -/
theorem bezAt_at_order {μ : Poly K} (hm : (tp μ).Monic) (hd : 0 < (tp μ).natDegree) : BezAt q μ 2 [μ, 1] := by
  intro _
  refine ⟨1, (PI q).one_mem, ?_⟩
  rw [sord_mu_one hm hd]
  simp only [lget, List.getD_cons_succ, List.getD_cons_zero, mul_one]
  exact nred_small hm (by rw [CPolynomial.toPoly_one, Polynomial.degree_one]; exact Polynomial.natDegree_pos_iff_degree_pos.1 hd)

end Bez

def Xq : Poly ℚ := CPolynomial.X

lemma tp_Xq : tp Xq = X := CPolynomial.X_toPoly
lemma Xq_monic : (tp Xq).Monic := by rw [tp_Xq]; exact Polynomial.monic_X

lemma eval0_mod_X (p : ℚ[X]) : (p % X).eval 0 = p.eval 0 := by
  have := EuclideanDomain.div_add_mod p X
  conv_rhs => rw [← this]
  simp

/-- `[3, 1]` over `z` has order `0`, and every inverse of `3` mod `z` has constant coefficient `1/3`. -/
lemma sord_three : sord Xq 2 [CPolynomial.C (3 : ℚ), 1] = 0 := by
  have hd : (tp (CPolynomial.C (3 : ℚ))).degree < (tp Xq).degree := by
    rw [CPolynomial.C_toPoly, tp_Xq, Polynomial.degree_X, Polynomial.degree_C (by norm_num)]
    exact zero_lt_one
  have hz : CPolynomial.C (3 : ℚ) ≠ 0 := by
    intro h
    have := congrArg CPolynomial.toPoly h
    rw [CPolynomial.C_toPoly, CPolynomial.toPoly_zero] at this
    norm_num at this
  have h3 : nred Xq (CPolynomial.C (3 : ℚ)) ≠ 0 := nred_ne Xq_monic hd hz
  simp [sord, List.range_succ, lget, h3]

lemma third_den : ((1 / 3 : ℚ).den % 3 != 0) = false := by
  rw [show (1 / 3 : ℚ) = ((3 : ℕ) : ℚ)⁻¹ by norm_num, Rat.inv_natCast_den]
  rfl

lemma inv_three {b : Poly ℚ} (hb : nred Xq (b * CPolynomial.C 3) = 1) : (tp b).coeff 0 = 1 / 3 := by
  have h2 := congrArg (fun a => (tp a).eval 0) hb
  simp only [nred] at h2
  rw [Risch.GC.toPoly_mod_monic Xq_monic, tp_Xq, eval0_mod_X, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
    CPolynomial.toPoly_one] at h2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at h2
  rw [Polynomial.coeff_zero_eq_eval_zero]
  linarith

/-- (P11) The witness must be integral: at `p = 3`, `[3, 1]` over `z` has `K`-order `0`, and its only inverses mod
`z` have constant coefficient `1/3`, not `3`-integral (`sordEx (Rp 3)`'s case, as a proof). -/
theorem bezAt_int :
    ¬ BezAt (Risch.GC.C6.RedData.ofPrime (Risch.K0.G5C.Rp 3) Risch.K0.G5C.realizes_alg) Xq 2
      [CPolynomial.C 3, 1] := by
  intro h
  obtain ⟨b, hb, hb1⟩ := h (by rw [sord_three]; omega)
  rw [sord_three] at hb1
  have hc := coeff_mem_of_PI _ hb 0
  rw [inv_three hb1] at hc
  have := ((Risch.GC.C6.RedData.ofPrime (Risch.K0.G5C.Rp 3) Risch.K0.G5C.realizes_alg).isIn_iff _).2 hc
  change ((1 / 3 : ℚ).den % 3 != 0) = true at this
  rw [third_den] at this
  exact Bool.false_ne_true this

/-- (P13) The same for `BezR`, with the gate's own integrality test `intP`. -/
theorem bezR_int : ¬ BezR (Risch.K0.G5C.Rp 3) Xq 2 [CPolynomial.C 3, 1] := by
  intro h
  obtain ⟨b, hb, hb1⟩ := h (by rw [sord_three]; omega)
  rw [sord_three] at hb1
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hb
  have hn := Risch.GC.C5b.OverK.redPK_norm _ Risch.K0.G5C.realizes_alg hb' 0
  rw [inv_three hb1] at hn
  have := (Risch.K0.G5C.realizes_alg.isInt_iff _).2 hn
  change ((1 / 3 : ℚ).den % 3 != 0) = true at this
  rw [third_den] at this
  exact Bool.false_ne_true this

/-- (P16) Distinct factors: `[z, z]` is not a factorization of `z²`. -/
theorem isFac_nodup : ¬ IsFac (Xq * Xq) [Xq, Xq] := by
  intro h
  exact (List.nodup_cons.1 h.2.1).1 (List.mem_singleton_self _)

/-- (P17) Monic factors: `[2z]` is not a factorization of `2z` (its factor is not monic). -/
theorem isFac_monic : ¬ IsFac (CPolynomial.C 2 * Xq) [CPolynomial.C 2 * Xq] := by
  intro h
  have h1 := (h.2.2 _ (List.mem_singleton_self _)).1
  rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, tp_Xq,
    Polynomial.leadingCoeff_C_mul_X] at h1
  norm_num at h1

section GateProps
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (R : DegOnePrime K)
  [Fact R.p.Prime]

/-- (P14, P15) `checkPlaceK_red` consumes both exactness witnesses: the denominator's and the uniformizer
numerator's. -/
theorem placeBez_parts (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) (h : PlaceBez R C B w) :
    BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 ∧
      BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1 :=
  ⟨h.1, h.2⟩

/-- (P18, P19) What `redGate_of_at` consumes per place of a fibre: `μ̄` squarefree (L3-1's factorization), the
place's witnesses, and **integral** spanning coefficients (L3-7 reduces them). -/
theorem fibreAt_place (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) (h : FibreAt R C B fw)
    (w : PlaceWK K W) (hw : w ∈ fw.places) :
    Squarefree (tp (redP0 R w.μ)) ∧ PlaceBez R C B w ∧
      ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / fw.π.natDegree) → Poly K, (∀ i, intP R (a i) = true) ∧
        tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ) :=
  h.1 w hw

/-- (P20) The separator row's numerator witness is at the row's second place `wj` (`sepRow_red_diff`'s `hbn`). -/
theorem fibreAt_row (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) (h : FibreAt R C B fw)
    (ab : (ℕ × ℕ) × List (Poly K)) (hab : ab ∈ (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep) :
    BezR R (fw.places.getD ab.1.2 default).μ
      (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1))
      ((fw.places.getD ab.1.2 default).elemSeries C B
        (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1)) ab.2).1 :=
  h.2 ab hab

/-- (P21–P25) `GateAt` from its intended conjuncts (the shape `gateAt_cofinite`'s proof builds: coprimality only
for `i < j`, the fibre at infinity against `C.atInf` and the support's `Bs`, §28.27 (A)). -/
theorem gateAt_mk (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : WSuppK K W) (h2 : R.p ≠ 2) (hn : C.n % R.p ≠ 0)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (hgs : goodInfCK R C Bs mcs = true)
    (hl : ∀ a ∈ C.low, a ≠ 0 → R.res (tp a).leadingCoeff ≠ 0) (hi : intSuppC R s = true)
    (hs : ∀ fw ∈ s.fins, Squarefree (tp (redP0 R fw.π)))
    (hc : ∀ i j, i < j → j < s.fins.length →
      IsCoprime (tp (redP0 R (s.fins.getD i default).π)) (tp (redP0 R (s.fins.getD j default).π)))
    (hf : ∀ fw ∈ s.fins, FibreAt R C B fw) (hinf : FibreAt R C.atInf Bs s.inf) :
    GateAt R C B mc Bi mci Bs mcs δ s :=
  ⟨h2, hn, hg, hgs, hl, hi, hs, hc, hf, hinf⟩

/-- (P21, P24) What `redGate_of_at` consumes for the fibre at infinity: unit leading coefficients (`atInf_rc`) and
`FibreAt` against `C.atInf` and the support's `Bs` (§28.27 (A)). -/
theorem gateAt_inf (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : WSuppK K W) (h : GateAt R C B mc Bi mci Bs mcs δ s) :
    (∀ a ∈ C.low, a ≠ 0 → R.res (tp a).leadingCoeff ≠ 0) ∧ FibreAt R C.atInf Bs s.inf :=
  ⟨h.lcu, h.inf⟩

end GateProps

end C6c4bExtra

/-! ## Executable: `sepRowK`'s conjuncts, one at a time (`#guard`) -/

namespace C6c4bProbes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord Risch.GC.C6c.Gate

/-- The two-place fibre over `x = 0` (`y² = x³ + 1`, resp. `y² = x³ − 2`), its separator row `(w₀, w₁)`:
`[honest row; the coordinates of 1 (order 0 at w₀: fails the strict w₀ test); the coordinates of x (order ≥ 1 at
w₁: fails the w₁ test, whose numerator order must equal the denominator's); w₀.ys cut to o₀ + 1 terms (fails
o₀ + 1 < |ys|); w₁.ys cut to [] (fails o₁ < |ys|)]`. -/
def sepForged (inp : AlgInput) : Option (List Bool) := do
  let (B, mc, _, _, _, s, _) ← dataOf inp
  let fw ← s.fins.find? fun fw => fw.places.length == 2
  let w0 ← fw.places[0]?
  let w1 ← fw.places[1]?
  let u ← fw.sep.head?
  let c1 := polyAtCoords inp.C.n mc 1 w0.resgen
  let cx := c1.map fun a => X * a
  let T0 := max (w0.M + 1) (w0.ys.length + 1)
  let o0 := sord w0.μ T0 (w0.elemSeries inp.C B T0 u).2
  let w0c : Risch.GC.K.PlaceWK ℚ W := { w0 with ys := w0.ys.take (o0 + 1) }
  let w1c : Risch.GC.K.PlaceWK ℚ W := { w1 with ys := [] }
  pure [sepRowK inp.C B w0 w1 u, sepRowK inp.C B w0 w1 c1, sepRowK inp.C B w0 w1 cx, sepRowK inp.C B w0c w1 u,
    sepRowK inp.C B w0 w1c u]

#guard sepForged Ie == some [true, false, false, false, false]
#guard sepForged Im == some [true, false, false, false, false]

end C6c4bProbes

/-! ## M5: `sepRowK` reads `Tj` from `wj` (ADR 0065 §28.25 item 8; mutant M5 of the checklist's `mutants.json`)

`y³ − x⁴y² − x¹³` (`y = x⁴Y` on `Y³ − Y² − x`, so the basis is `1, y/x⁴, y²/x⁸`): its fibre over `x = 0` has an
unramified place `wi` and a ramified one `wj` (`e = 2`), and the basis denominator `x¹²` has order `oᵢ = 12` at `wi`
and `oⱼ = 24` at `wj`. The run's witnesses share one precision per fibre, so `wi` is shortened to `N = 15` (`ys`
truncated, `M`, `z0`, `dinv` recomputed): it still passes `checkPlaceK`, with `Tᵢ = 24`, so `oⱼ ≥ Tᵢ ≥ oᵢ + 3`. The
element `x` vanishes at `wj`, so the row `(wi, wj)` with `u = x` must fail; with `Tⱼ` read from `wi` both of `wj`'s
series are truncated below `oⱼ`, their orders are both `Tᵢ`, and the row passes. -/

namespace C6c4bProbes
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord Risch.GC.C6c.Gate
open Risch.GC.K (PlaceWK checkPlaceK)

/-- `y³ − x⁴y² − x¹³`. -/
def Cm5 : Curve := ⟨3, [-(X ^ 13), 0, -(X ^ 4)]⟩
def Im5 : AlgInput := ⟨Cm5, [1, 0, 0], X⟩

/-- A place witness shortened to `N = k` (`ys` truncated; `M` keeps its offset from `N`; `z0` is the next `ys`
coefficient; `dinv` inverts the new Hensel derivative, `μ` being linear). -/
def shorten (C : Curve) (w : PlaceWK ℚ W) (k : ℕ) : PlaceWK ℚ W :=
  let w1 : PlaceWK ℚ W := { w with ys := w.ys.take k, M := k + (w.M - w.ys.length), z0 := lget w.ys k }
  let T := max (w1.M + 1) (w1.ys.length + 1)
  let hZ : List PQ := (w1.G C T).map fun s => lget s w1.M
  let hd := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + pCK (i : ℚ) * lget hZ i * w1.z0 ^ (i - 1)) 0
  { w1 with dinv := pC ((nred w.μ hd).coeff 0)⁻¹ }

/-- `[e, M, N, T, o (the denominator's order), deg μ]` of a place witness. -/
def info (C : Curve) (B : OrderBasis) (w : PlaceWK ℚ W) : List ℕ :=
  let T := max (w.M + 1) (w.ys.length + 1)
  [w.e, w.M, w.ys.length, T, sord w.μ T (w.elemSeries C B T []).2, w.μ.natDegree]

/-- `(info wi, info wj, [checkPlaceK wi, checkPlaceK wj, sepRowK wi wj x])` over `x = 0`. -/
def m5Row (inp : AlgInput) (k : ℕ) : Option (List ℕ × List ℕ × List Bool) := do
  let (B, _, _, _, _, s, _) ← dataOf inp
  let fw ← s.fins.find? fun fw => fw.π == X
  let wi ← fw.places.find? (·.e == 1)
  let wj ← fw.places.find? (·.e == 2)
  let wi' := shorten inp.C wi k
  pure (info inp.C B wi', info inp.C B wj,
    [checkPlaceK Risch.GC.K.irrQZ inp.C B fw.π wi', checkPlaceK Risch.GC.K.irrQZ inp.C B fw.π wj,
      sepRowK inp.C B wi' wj [X, 0, 0]])

-- both places pass; oᵢ = 12, Tᵢ = 24, oⱼ = 24 (so oⱼ ≥ Tᵢ ≥ oᵢ + 3); the row with u = x fails (M5 passes it)
#guard (m5Row Im5 15).map (fun r => (r.1.take 5, (r.2.1.getD 0 0, r.2.1.getD 4 0), r.2.2)) ==
  some ([1, 23, 15, 24, 12], (2, 24), [true, true, false])

end C6c4bProbes

/-! ## L1-18 without `include hR in` is false (lead, 2026-12-19; ADR 0065 §28.25)

The signed text of `checkPlaceK_red` mentions neither `σ` nor `hR`, so without `include hR in` Lean elaborates it over
every `DegOnePrime` (realized or not). The amended library theorem takes `hR`; this permanent test proves the
unamended statement's negation, at the fake prime `R0 = ⟨3, fun _ => true, fun _ => 0⟩`, `μk = πj = X`, at a
concrete checked place (`y = 0`, the place over `x = 0`, checked by `decide +kernel`). -/

namespace C6c4bCex
open CompPoly Risch Risch.GC Risch.AlgC Risch.GC.C6c.Gate Risch.GC.C6c.Ord
open Risch.GC.K (DegOnePrime PlaceWK checkPlaceK)

local notation "tp" => CPolynomial.toPoly
abbrev W := Risch.K0.G5C.WQ

/-- The curve `y = 0` (`n = 1`), its basis `1`, and the place over `x = 0` (`x = t`, `ys = [0, 0]`). -/
def C1 : Curve := ⟨1, [0]⟩
def B1 : OrderBasis := ⟨[[1]], [1]⟩
def w1 : PlaceWK ℚ W where
  πIrr := Risch.GC.K.irrQZ.produce CPolynomial.X
  μ := CPolynomial.X
  μIrr := Risch.GC.K.irrQZ.produce CPolynomial.X
  α := 0
  e := 1
  c := 1
  cinv := 1
  ys := [0, 0]
  M := 2
  z0 := 0
  dinv := 1
  unif := [CPolynomial.X]
  resgen := [0]

theorem w1_checked : checkPlaceK Risch.GC.K.irrQZ C1 B1 CPolynomial.X w1 = true := by
  decide +kernel


/-- A ring-map-free "prime": `p = 3`, everything integral, every residue `0` (realized by no `σ`). -/
def R0 : DegOnePrime ℚ := ⟨3, fun _ => true, fun _ => 0⟩
instance : Fact (Nat.Prime R0.p) := ⟨Nat.prime_three⟩

theorem mapM_R0 (l : List ℚ) : l.mapM (Risch.GC.C6.redRatK R0) = some (l.map fun _ => 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, ih]
    simp [Risch.GC.C6.redRatK, R0]
    rfl

theorem redPK_R0 (a : Poly ℚ) : (Risch.GC.C6.redPK R0 a).isSome := by
  simp only [Risch.GC.C6.redPK, mapM_R0, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

theorem redP0_R0 (a : Poly ℚ) : redP0 R0 a = 0 := by
  simp only [redP0, Risch.GC.C6.redPK, mapM_R0, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.getD_some]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  have h0 : ∀ (L : List ℕ) (i : ℕ), (L.map fun _ => (0 : ZMod R0.p)).getD i 0 = 0 := by
    intro L i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[i]? <;> rfl
  simp only [List.map_map]
  rw [show ((List.range (a.natDegree + 1)).map ((fun _ => (0 : ZMod R0.p)) ∘ a.coeff)) =
    (List.range (a.natDegree + 1)).map fun _ => (0 : ZMod R0.p) from rfl, h0]
  simp

theorem redLK_R0 (l : List (Poly ℚ)) : (Risch.GC.C6.redLK R0 l).isSome := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (redPK_R0 x)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ih
    simp only [Risch.GC.C6.redLK] at hb ⊢
    rw [List.mapM_cons, ha, hb]
    rfl

theorem redMK_R0 (m : List (List (Poly ℚ))) : (Risch.GC.C6.redMK R0 m).isSome := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (redLK_R0 x)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ih
    simp only [Risch.GC.C6.redMK] at hb ⊢
    rw [List.mapM_cons, ha, hb]
    rfl

theorem tpX_monic {F : Type} [Field F] [DecidableEq F] : (tp (CPolynomial.X : Poly F)).Monic := by
  rw [CPolynomial.X_toPoly]; exact Polynomial.monic_X

/-- `PlaceBez` holds at `R0` for any place with `μ` monic irreducible: `intP R0` is always true, and the
inverse exists over `ℚ` (`exists_bez`). -/
theorem bezR_R0 (μ : Poly ℚ) (hμ : Irreducible (tp μ)) (hm : (tp μ).Monic) (T : ℕ) (u : List (Poly ℚ)) :
    BezR R0 μ T u := by
  intro hT
  obtain ⟨b, hb⟩ := exists_bez hμ hm ((Risch.GC.K.sord_spec μ T u).2 hT)
  exact ⟨b, redPK_R0 b, hb⟩

/-- **L1-18 as signed, without `include hR in`, is false.** Elaborated without `hR`, `checkPlaceK_red`'s
statement quantifies over every `DegOnePrime` (not only realized ones); at `R0`, with `μk = πj = X`, at the
checked place `w1`, every hypothesis holds but the reduced place has `c̄ = c̄inv = 0`, so `nred X (c̄·c̄inv) ≠ 1`. -/
theorem checkPlaceK_red_unamended_false :
    ¬ ∀ (R : DegOnePrime ℚ) [Fact R.p.Prime] (S : IrrCertSystem ℚ W) (C : Curve ℚ) (B : OrderBasis ℚ)
      (π : Poly ℚ) (w : PlaceWK ℚ W), checkPlaceK S C B π w = true →
      ∀ {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}, Risch.GC.C6.redCK R C = some C0 →
      Risch.GC.C6.redBK R B = some B0 → intPlace R w = true →
      ∀ (μk πj : Poly (ZMod R.p)), μk.leadingCoeff = 1 → Irreducible (tp μk) → tp μk ∣ tp (redP0 R w.μ) →
      πj.leadingCoeff = 1 → Irreducible (tp πj) → nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! = 0 →
      PlaceBez R C B w → checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true := by
  intro H
  obtain ⟨C0, hC0⟩ : ∃ C0, Risch.GC.C6.redCK R0 C1 = some C0 := by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (redLK_R0 C1.low)
    exact ⟨⟨C1.n, l⟩, by simp [Risch.GC.C6.redCK, hl]⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, Risch.GC.C6.redBK R0 B1 = some B0 := by
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (redMK_R0 B1.num)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (redLK_R0 B1.den)
    exact ⟨⟨m, l⟩, by simp [Risch.GC.C6.redBK, hm, hl]⟩
  have hX : Irreducible (tp (CPolynomial.X : Poly ℚ)) := by
    rw [CPolynomial.X_toPoly]; exact Polynomial.irreducible_X
  have hXk : Irreducible (tp (CPolynomial.X : Poly (ZMod R0.p))) := by
    rw [CPolynomial.X_toPoly]; exact Polynomial.irreducible_X
  have hlc : (CPolynomial.X : Poly (ZMod R0.p)).leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.X_toPoly, Polynomial.leadingCoeff_X]
  have hw : intPlace R0 w1 = true := by
    simp only [intPlace, intP, List.all_eq_true]; exact fun a _ => redPK_R0 a
  have hdvd : tp (CPolynomial.X : Poly (ZMod R0.p)) ∣ tp (redP0 R0 w1.μ) := by
    rw [redP0_R0, CPolynomial.toPoly_zero]; exact dvd_zero _
  have hroot : nred CPolynomial.X (sevalQ CPolynomial.X 1 CPolynomial.X [redP0 R0 w1.α]).head! = 0 := by
    rw [sevalQ_one_head _ _ _ tpX_monic, redP0_R0, CPolynomial.toPoly_zero, Polynomial.comp_zero,
      CPolynomial.X_toPoly]
    simp
  have hbez : PlaceBez R0 C1 B1 w1 := ⟨bezR_R0 _ hX tpX_monic _ _, bezR_R0 _ hX tpX_monic _ _⟩
  have h := H R0 Risch.GC.K.irrQZ C1 B1 CPolynomial.X w1 w1_checked hC0 hB0 hw CPolynomial.X CPolynomial.X hlc hXk
    hdvd hlc hXk hroot hbez
  have h0 : nred (CPolynomial.X : Poly (ZMod R0.p)) (redP0 R0 w1.c * redP0 R0 w1.cinv) = 0 := by
    rw [redP0_R0, redP0_R0, mul_zero]
    exact LayerA.nred_eq_zero_of_dvd tpX_monic (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)
  simp [checkPlaceK, redPlaceAt, h0] at h

end C6c4bCex
