import Risch.GC.C6c.CompPrin
import Risch.GC.C6c.PrinPrec
import Risch.GC.C6.C5c.Torsion
import Risch.GC.C6.C5c5.Transfer
import Risch.GC.C5c.RiemannIneq
import Risch.Fac.Rabin
import Risch.Fac.BerlekampSplit
import Risch.NumField.Subset
import Risch.GC.R2Accept
import Risch.GC.C6.Search
import Risch.K0.G5Compat
import Risch.GC.C6c.SemLiouDeg
import Risch.GC.C6c.PrinFast  -- integrateMCc speed-up D2: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 C6c-3: the order over `𝔽_p`, definitions (D1–D3, D5) and L9's easy direction (S8)

Moved verbatim from the signed statement draft v1 (2026-12-18, sha256 `b1673d6c5bbad9b2…`; ADR 0065 §28.23).
D4 `ordC` (with S6) waits for S5 `exists_ordTestC`, which needs S4.

* D1 `irrZp` (Rabin's witnesses as an `IrrCertSystem (ZMod p)`; sound and complete);
* D2 `facZp`, `redP0`, `redPlaceAt`, `redFibre`, `intSuppC`, `redSuppC` (the reduced support, a witness);
* D3 `redAll`, `ordTestC`, `redGateC` (amended, §28.27 (A): the support's pair `Bs, mcs` beside the accepted
  pair), and `goodInfCK` (new, §28.27 (A));
* D5 `RelMap0`; S8 `principal_baseChange`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

local notation "tp" => CPolynomial.toPoly

/-! ## D1 `irrZp`: Rabin's test as an irreducibility certificate system over `𝔽_p` -/

/-- Rabin witnesses (ADR 0025's `IrrCert.rabin` format). -/
abbrev RabW := List (List ℤ × List ℤ)

/-- **C6c-3-D1 `irrZp`.** `g` monic of degree `≥ 1` passing Rabin's test at its own degree (ADR 0025's
`rabinCheck`, F1a's `rabinWit` as the producer). -/
def irrZp (p : ℕ) [Fact p.Prime] : IrrCertSystem (ZMod p) RabW where
  check g w := g.leadingCoeff == 1 && decide (1 ≤ g.natDegree) && rabinCheck p g g.natDegree w
  produce g := Risch.AlgC.rabinWit p g
  sound g w h := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hlc, hd⟩, hr⟩ := h
    have hm : (tp g).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
    exact Risch.NumField.irreducible_of_rabinCheck p g hm hd w hr
  complete g hlc hirr := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨hlc, ?_⟩, Risch.AlgC.rabinWit_complete p g hlc hirr⟩
    rw [CPolynomial.natDegree_toPoly]
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)

/-! ## D2 the reduced support (a witness: produced here, accepted by `checkSuppK irrZp`) -/

/-- The monic irreducible factors over `𝔽_p` (Berlekamp on the monic normalization; untrusted: correct for a
squarefree input, and the gate re-checks every factor through `irrZp`). -/
def facZp (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) : List (Poly (ZMod p)) :=
  if g.natDegree = 0 then [] else Risch.AlgC.berlekamp p (CPolynomial.C g.leadingCoeff⁻¹ * g)

section Red

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- Coefficientwise reduction at `R`, total (`0` off `R`-integral data; `intSuppC` gates integrality). -/
def redP0 (a : Poly K) : Poly (ZMod R.p) := (Risch.GC.C6.redPK R a).getD 0

/-- `a` is `R`-integral. -/
def intP (a : Poly K) : Bool := (Risch.GC.C6.redPK R a).isSome

/-- **C6c-3-D2a.** A place witness over `K` reduced at the factor `μk` of `μ̄`, in the fibre of `πj`
(class C's `PlaceWK.bcAt` along `R.res` in place of `ℚ → K`; certificates from `irrZp`). -/
def redPlaceAt (w : Risch.GC.K.PlaceWK K W) (μk πj : Poly (ZMod R.p)) : Risch.GC.K.PlaceWK (ZMod R.p) RabW where
  πIrr := Risch.AlgC.rabinWit R.p πj
  μ := μk
  μIrr := Risch.AlgC.rabinWit R.p μk
  α := redP0 R w.α
  e := w.e
  c := redP0 R w.c
  cinv := redP0 R w.cinv
  ys := w.ys.map (redP0 R)
  M := w.M
  z0 := redP0 R w.z0
  dinv := redP0 R w.dinv
  unif := w.unif.map (redP0 R)
  resgen := w.resgen.map (redP0 R)

/-- **C6c-3-D2b.** The reduced fibre over the factor `πj` of `π̄`, with multiplicities copied from the `K`-places
(`ms`): each `K`-place contributes one place per factor `μk` of `μ̄` with `πj(ᾱ) ≡ 0 mod μk`. Separators as in
`sepFK`: the reduced `K`-separator between places over different `K`-places, `μk(resgen)` (on the basis, through
`mc0`) between two places over the same `K`-place. -/
def redFibre (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : Risch.GC.K.FibreWK K W) (ms : List ℤ)
    (πj : Poly (ZMod R.p)) : Risch.GC.K.FibreWK (ZMod R.p) RabW × List ℤ :=
  let pl : List (ℕ × Poly (ZMod R.p) × ℤ) := ((fw.places.zip ms).zipIdx).flatMap fun pr =>
    ((facZp R.p (redP0 R pr.1.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R pr.1.1.α]).head! == 0).map fun μk => (pr.2, μk, pr.1.2)
  let places := pl.map fun a => redPlaceAt R (fw.places.getD a.1 default) a.2.1 πj
  let sep := (Risch.GC.K.fibrePairs pl.length).map fun ab =>
    let A := pl.getD ab.1 (0, 0, 0)
    let Bq := pl.getD ab.2 (0, 0, 0)
    if A.1 = Bq.1 then polyAtCoords n mc0 A.2.1 ((fw.places.getD A.1 default).resgen.map (redP0 R))
    else (fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1)) []).map (redP0 R)
  (⟨πj, places, sep⟩, pl.map (·.2.2))

/-- Every polynomial of a place witness is `R`-integral. -/
def intPlace (w : Risch.GC.K.PlaceWK K W) : Bool :=
  ([w.μ, w.α, w.c, w.cinv, w.z0, w.dinv] ++ w.ys ++ w.unif ++ w.resgen).all (intP R)

/-- **C6c-3-D2c.** Every polynomial of the support is `R`-integral (fibres, places, separators). -/
def intSuppC (s : Risch.GC.K.WSuppK K W) : Bool :=
  (s.fins ++ [s.inf]).all fun fw => intP R fw.π && fw.places.all (intPlace R) && fw.sep.all (·.all (intP R))

/-- **C6c-3-D2d `redSuppC`. The reduced support `s̄` with `m̄`**: one fibre per factor `πj` of each `π̄`
(`redFibre`), the fibre at infinity over `t` (separators through `mci0`). `m̄` is computed from `m` (rule 9c: `D̄`
is the reduction of the run's `D`, not chosen). -/
def redSuppC (n : ℕ) (mc0 mci0 : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    Risch.GC.K.WSuppK (ZMod R.p) RabW × Mults :=
  let fs := (s.fins.zip m.fin).flatMap fun fm =>
    (facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R n mc0 fm.1 fm.2 πj
  let fi := redFibre R n mci0 s.inf m.inf pXK
  (⟨fs.map Prod.fst, fi.1⟩, ⟨fs.map Prod.snd, fi.2⟩)

/-! ## D3 the order test and the gate -/

/-- **C6c-3-D3 `redAll` (amended, §28.27 (A)).** The reduced curve, the accepted bases and certificates, and the
support's pair at infinity `(Bs, mcs)` (C6-7a's `redCK`, `redBK`, `redMCK`). -/
def redAll (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) :
    Option (Curve (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) ×
      MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p)) := do
  pure (← Risch.GC.C6.redCK R C, ← Risch.GC.C6.redBK R B, ← Risch.GC.C6.redMCK R mc, ← Risch.GC.C6.redBK R Bi,
    ← Risch.GC.C6.redMCK R mci, ← Risch.GC.C6.redBK R Bs, ← Risch.GC.C6.redMCK R mcs)

/-- **C6c-3-D3a `ordTestC` (amended, §28.27 (A)). `N·D̄` is principal on `C₀`**: `prinOfC` over `ZMod R.p` on `s̄`
(built with the support's reduced `mcs0` at infinity) lifted to the precision `precNC` asks for at `N·m̄`; the
conditions at infinity and the precision on the accepted `Bi0` (C6c-2's D5, D6, unchanged). -/
def ordTestC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (N : ℕ) : Bool :=
  match redAll R C B mc Bi mci Bs mcs with
  | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
    let sm := redSuppC R C0.n mc0 mcs0 s m
    let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2
    (prinOfC C0 B0 mc0 Bi0 δ (liftSuppC C0 sm.1 (precNC C0 B0 Bi0 δ sm.1 mN)) mN).isSome
  | none => false

/-- **C6c-3-D3b `redGateC` (amended, §28.27 (A)). The gate** (all Bool, all computed from `f` and the prime):
`p ≠ 2`, `p ∤ n`, good reduction of the curve and the accepted pair (`goodRedCK`, unchanged), `R`-integral support
witnesses, `mc0.one` of length `≤ n`, the reduced support (separators at infinity through `mcs0`) checked by
`checkSuppK irrZp` against the support's reduced pair `Bs0, mcs0` (its `checkMaxAt C₀.atInf Bs0 mcs0` is the
support pair's good reduction), its multiplicities shaped, and `deg D̄ = 0`. -/
def redGateC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Bool :=
  R.p != 2 && C.n % R.p != 0 && Risch.GC.C6.goodRedCK R C B mc Bi mci δ && intSuppC R s &&
  match redAll R C B mc Bi mci Bs mcs with
  | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
    let sm := redSuppC R C0.n mc0 mcs0 s m
    decide (mc0.one.length ≤ C0.n) && Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bs0 mcs0 sm.1 &&
      Risch.GC.K.checkMults sm.1 sm.2 && degWK sm.1 sm.2 == 0
  | none => false

/-- **New (§28.27 (A)): `goodInfCK`, the support pair's good reduction** (read by C6c-4b's `GateAt` only; the gate
checks the same through `redAll` and `checkSuppK`'s `checkMaxAt C₀.atInf Bs0 mcs0`): `C`, `Bs`, `mcs` reduce, and
the reduced pair is a local integral basis at infinity of the reduced curve. -/
def goodInfCK (C : Curve K) (Bs : OrderBasis K) (mcs : MaxCert K) : Bool :=
  match Risch.GC.C6.redCK R C, Risch.GC.C6.redBK R Bs, Risch.GC.C6.redMCK R mcs with
  | some C0, some Bs0, some mcs0 => Risch.GC.checkMaxAt C0.atInf Bs0 mcs0
  | _, _, _ => false

end Red

/-! ## S8–S9 L9: from `𝔽_p` to `𝔽̄_p` (§19.15) -/

section L9

variable {F F' : Type} [Field F] [DecidableEq F] [PerfectField F] [Field F'] [DecidableEq F'] [PerfectField F']

/-- **C6c-3-D5 `RelMap0`.** `ιF : FF C → FF C'` extends `ι` and fixes `x`, `y` (`RelMapK`'s body; `RelMapK` carries
`CharZero` through its section and cannot be used for `ZMod p → Kbar p`). -/
def RelMap0 (ι : F →+* F') (C : Curve F) (C' : Curve F') (ιF : FF C →+* FF C') : Prop :=
  ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧ ∀ c : F, ιF (algebraMap F (FF C) c) = algebraMap F' (FF C') (ι c)

/-- **C6c-3-S8 `principal_baseChange` (L9, §19.15, the easy direction only; proved).** If every place of `C'` lies
over a place of `C` with index 1 (valuations agree along `ιF`) and `E` is `D` pulled back, then `N·D` principal on
`C` gives `N·E` principal on `C'`, by the image of the same function. -/
theorem principal_baseChange (C : Curve F) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]
    (C' : Curve F') [Fact (Irreducible C'.toPolyK)] [Algebra.IsSeparable (RatFunc F') (FF C')]
    (ιF : FF C →+* FF C') (D : Risch.GC.K.Divisor C) (E : Risch.GC.K.Divisor C')
    (hpull : ∀ Q' : Risch.GC.K.Place C', ∃ Q : Risch.GC.K.Place C,
      (∀ z, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z) ∧ E Q' = D Q)
    (N : ℕ) (φ : FF C) (h : Risch.GC.K.PrincipalRel C (N • D) 0 φ) :
    Risch.GC.K.PrincipalRel C' (N • E) 0 (ιF φ) := by
  refine ⟨(map_ne_zero_iff _ ιF.injective).2 h.1, fun Q' => ?_⟩
  obtain ⟨Q, hv, hE⟩ := hpull Q'
  rw [hv, h.2 Q]
  simp [hE]

end L9

end Risch.GC.C6c.Ord
