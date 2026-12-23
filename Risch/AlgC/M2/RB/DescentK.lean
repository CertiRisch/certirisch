import Risch.AlgC.M2.RB.PlaceOverK
import Risch.AlgC.M2.Descent
import Risch.GK.BC.Descent

/-!
# ADR 0058 part B, B5: M2-S7K `principal_of_baseChangeK` (descent of principality, `K ← K'`)

Part A's `Descent.lean` one level up: the base `ℚ` becomes `K`, the number field `K` becomes `K'`
(an extension of `K` through `ι`, finite: amendment §11k, the lead, 2026-12-01), `bcMap`/`divBC`
become `bcMapK`/`divBCK`. The steps are part A's:

* `dk_rat_span`, `dk_rat_indep`: a `K`-basis `e` of `K'` spans `K'(x)` over `K(x)`, freely;
* `dk_ff_span`, `dk_ff_indep`: the same for `FF D'` over `FF C` through `ψ`;
* `dk_trace_const`, `dk_trace_coord`: `Tr_{FF D'/FF C}` restricts to `Tr_{K'/K}` on `K'`;
  coordinates are traces against the trace-dual basis;
* `dk_trace_int`, `dk_trace_le`, `dk_comp_bound`: the component bound at a place;
* `dk_exists_over`: every place of `C` has a place of `D'` over it;
* part A's `ds_val_eq_one` (generic over `K`): a nonzero function without poles has no zeros;
* `dk_principal`, and **M2-S7K** from it.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section RatK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Algebra K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')

/-- `K'[X]` is integral over `K[X]` (`K'` integral over `K`). -/
lemma dk_polyIntegral (hK : Algebra.IsIntegral K K') :
    letI : Algebra K[X] K'[X] := (mapRingHom (algebraMap K K')).toAlgebra
    Algebra.IsIntegral K[X] K'[X] :=
  Risch.GK.BC.dk_polyIntegral hK

/-- A nonzero `q ∈ K'[X]` divides some nonzero `c ∈ K[X]`. -/
lemma dk_dvd_base (hK : Algebra.IsIntegral K K') (q : K'[X]) (hq : q ≠ 0) :
    ∃ c : K[X], c ≠ 0 ∧ q ∣ c.map (algebraMap K K') :=
  Risch.GK.BC.dk_dvd_base hK q hq

/-- Coordinates of a polynomial over `K'` in a `K`-basis. -/
noncomputable def dk_polyCoord (p : K'[X]) (j : J) : K[X] :=
  ∑ m ∈ p.support, Polynomial.C (e.repr (p.coeff m) j) * X ^ m

lemma dk_polyCoord_coeff (p : K'[X]) (j : J) (m : ℕ) :
    (dk_polyCoord e p j).coeff m = e.repr (p.coeff m) j :=
  Risch.GK.BC.dk_polyCoord_coeff e p j m

lemma dk_polyCoord_sum (p : K'[X]) :
    p = ∑ j, Polynomial.C (e j) * (dk_polyCoord e p j).map (algebraMap K K') :=
  Risch.GK.BC.dk_polyCoord_sum e p

/-- **`K'(x)` is spanned by `K'` over `K(x)`.** -/
lemma dk_rat_span (hK : Algebra.IsIntegral K K') (r : RatFunc K') :
    ∃ s : J → RatFunc K, r = ∑ j, algebraMap K' (RatFunc K') (e j) * ratBCK (algebraMap K K') (s j) :=
  Risch.GK.BC.dk_rat_span e hK r

/-- **`K'` is linearly independent over `K(x)`** in `K'(x)`. -/
lemma dk_rat_indep (s : J → RatFunc K)
    (h : ∑ j, algebraMap K' (RatFunc K') (e j) * ratBCK (algebraMap K K') (s j) = 0) :
    ∀ j, s j = 0 :=
  fun j => Risch.GK.BC.dk_rat_indep e s h j

end RatK

section TraceGenK

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')
variable {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra F E] (κ : K' →+* E)
  (hκ : ∀ q : K, κ (algebraMap K K' q) = algebraMap F E (algebraMap K F q))
  (hli : LinearIndependent F (fun j => κ (e j)))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => κ (e j)))

include hκ in
lemma dk_kappa_smul (q : K) (x : K') : κ (q • x) = algebraMap F E (algebraMap K F q) * κ x :=
  Risch.GK.BC.dk_kappa_smul κ hκ q x

include hκ hli hsp in
/-- The trace of a constant: `Tr_{E/F}(κ x) = Tr_{K'/K}(x)`. -/
lemma dk_trace_const (x : K') :
    Algebra.trace F E (κ x) = algebraMap K F (Algebra.trace K K' x) :=
  Risch.GK.BC.dk_trace_const e κ hκ hli hsp x

include hκ hli hsp in
/-- **Coordinates by traces**: against the trace-dual basis. -/
lemma dk_trace_coord [FiniteDimensional K K'] [Algebra.IsSeparable K K'] (c : J → F) (i : J) :
    Algebra.trace F E (κ ((Algebra.traceForm K K').dualBasis (traceForm_nondegenerate K K') e i) *
      ∑ j, κ (e j) * algebraMap F E (c j)) = c i :=
  Risch.GK.BC.dk_trace_coord e κ hκ hli hsp c i

end TraceGenK

section FFK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Algebra K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {D' : Curve K'} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C →+* FF D')

lemma dk_psi_mk
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (g : (RatFunc K)[X]) :
    ψ (AdjoinRoot.mk C.toPolyK g) = AdjoinRoot.mk D'.toPolyK (g.map (ratBCK (algebraMap K K'))) :=
  Risch.GK.BC.dk_psi_mk ψ hψ hy g

/-- Every element of `FF D'` is `Σⱼ eⱼ · ψ(cⱼ)`. -/
lemma dk_ff_span (hK : Algebra.IsIntegral K K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (z : FF D') :
    ∃ c : J → FF C, z = ∑ j, algebraMap K' (FF D') (e j) * ψ (c j) :=
  Risch.GK.BC.dk_ff_span e ψ hK hψ hy z

/-- The `eⱼ` are linearly independent over `FF C` (through `ψ`). -/
lemma dk_ff_indep
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBCK (algebraMap K K')))
    (c : J → FF C) (h : ∑ j, algebraMap K' (FF D') (e j) * ψ (c j) = 0) : ∀ j, c j = 0 :=
  fun j => Risch.GK.BC.dk_ff_indep e ψ hψ hy hpoly c h j

end FFK

section LocalK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Algebra K K'] [FiniteDimensional K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {D' : Curve K'} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C →+* FF D')

lemma dk_hli
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBCK (algebraMap K K'))) :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    LinearIndependent (FF C) (fun j => algebraMap K' (FF D') (e j)) :=
  Risch.GK.BC.dk_hli e ψ hψ hy hpoly

lemma dk_hsp
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    ⊤ ≤ Submodule.span (FF C) (Set.range fun j => algebraMap K' (FF D') (e j)) :=
  Risch.GK.BC.dk_hsp e ψ hψ hy

/-- The trace of an element integral over `K'[x]` has no pole at a finite place. -/
lemma dk_trace_int
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBCK (algebraMap K K')))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (u : FF D') (huK : IsIntegral K'[X] u) :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    v.valuation (FF C) (Algebra.trace (FF C) (FF D') u) ≤ 1 :=
  Risch.GK.BC.dk_trace_int ψ hψ hy hpoly v u huK

set_option maxHeartbeats 1000000 in
/-- **The trace bound at a place** (the local step; part A's proof, heavier instance search over
`K'`). -/
lemma dk_trace_le (hK' : Algebra.IsAlgebraic ℚ K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBCK (algebraMap K K')))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (z : FF D')
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n) →
      Q.valuation (FF D') z ≤ 1) :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    v.valuation (FF C) (Algebra.trace (FF C) (FF D') z) ≤ 1 :=
  Risch.GK.BC.dk_trace_le ψ hK' hψ hy hpoly v z hz

/-- **The component bound** (by traces): if `Σⱼ eⱼ ψ(cⱼ)` has order `≥ n·m` at every place over `v`
(index `n`), every `cⱼ` has order `≥ m` at `v`. -/
lemma dk_comp_bound (hK' : Algebra.IsAlgebraic ℚ K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBCK (algebraMap K K')))
    (hc : ∀ q : K, ψ (algebraMap K (FF C) q) = algebraMap K' (FF D') (algebraMap K K' q))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (m : ℤ) (c : J → FF C)
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n) →
      Q.valuation (FF D') (∑ j, algebraMap K' (FF D') (e j) * ψ (c j)) ≤
        WithZero.exp (-((n : ℤ) * m)))
    (i : J) : v.valuation (FF C) (c i) ≤ WithZero.exp (-m) :=
  Risch.GK.BC.dk_comp_bound e ψ hK' hψ hy hpoly hc v m c hz i

/-- **Every place of `C` has a place of `D'` over it** (`OC D'` integral over `OC C`). -/
lemma dk_exists_over (hK' : Algebra.IsAlgebraic ℚ K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBCK (algebraMap K K') r))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n ∧
      ∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n :=
  Risch.GK.BC.dk_exists_over ψ hK' hψ v

end LocalK

/-! ### The descent -/

/-- **M2-S7 one level up**, for a finite extension `K'` of `K` (both algebraic over ℚ). -/
theorem dk_principal {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] [Algebra K K'] [FiniteDimensional K K']
    (hK' : Algebra.IsAlgebraic ℚ K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (curveMap (algebraMap K K') C).toPolyK)] (D : Risch.GC.K.Divisor C)
    (h : ∃ a, Risch.GC.K.PrincipalRel (curveMap (algebraMap K K') C)
      (divBCK (algebraMap K K') C (curveMap (algebraMap K K') C) D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a :=
  haveI : Fact (Irreducible (CM.mapC (algebraMap K K') C).toPolyK) :=
    ‹Fact (Irreducible (curveMap (algebraMap K K') C).toPolyK)›
  Risch.GK.BC.dk_principal hK' C D h

/-- **M2-S7K (new; D1, descent `K' → K`; M2-S7 over `K`; amended §11k: `K'` finite over ℚ).** For
number fields `K ⊆ K'` (`ι`) and `C'` the curve with coefficients mapped by `ι`, a `K`-divisor whose
base change is principal over `K'` is principal over `K`. -/
theorem principal_of_baseChangeK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K')
    [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel C' (divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a :=
  Risch.GK.BC.principal_of_baseChange hK ι C C' hC D h

end Risch.AlgC.M2
