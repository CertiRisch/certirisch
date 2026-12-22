import Risch.AlgC.M2.PlaceOver
import Risch.GK.BC.Descent

/-!
# ADR 0058 part A: M2-S7 `principal_of_baseChange` (descent of principality, ℚ ← `K`)

Route (i), components and constants, for any number field `K` (`FiniteDimensional ℚ K`):

* `ds_rat_span`, `ds_rat_indep`: a `ℚ`-basis `e` of `K` spans `K(x)` over `ℚ(x)`, freely.
* `ds_ff_span`, `ds_ff_indep`: the same for `FF D'` over `FF C'` through `ψ` (`ψ = bcMap`, and
  `ψ = bcMapInf` on the charts at infinity), so `e` is an `FF C'`-basis of `FF D'`.
* `ds_trace_const`, `ds_trace_coord`: `Tr_{FF D'/FF C'}` restricts to `Tr_{K/ℚ}` on `K`; the
  coordinates of `Σⱼ eⱼ ψ(cⱼ)` are traces against the trace-dual basis.
* `ds_trace_int`, `ds_trace_le`, `ds_comp_bound` (M1's `cl_fin`/`cl_inf`): a component of an element
  with order `≥ n·m` at every place over `v` (index `n`) has order `≥ m` at `v`. Multiply by
  `ψ(t)^N` (`t ∉ v`, vanishing under the other poles) to land in `OC D'`; integral elements have
  integral traces.
* `ds_exists_over`: every place of `C` has a place of the base change over it (lying over).
* `ds_isAlgebraic`, `ds_val_eq_one`: a nonzero function over `K` without poles is algebraic over
  `K` (minimal polynomial over `K(x)` with coefficients in `K[x] ∩ K[1/x]`), so has no zeros.
* `ds_principal`: write `b` (with `div b = divBC D`) as `Σⱼ eⱼ·bcMap(cⱼ)`; every `cⱼ` has
  `div cⱼ ≥ D`; for `cⱼ ≠ 0`, `bcMap(cⱼ)/b` has no poles, hence no zeros, and a place over each `P`
  gives `div cⱼ = D`. **M2-S7** is `ds_principal` at `K = NF P`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Rat

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)

/-- `K[X]` is integral over `ℚ[X]` (`K` algebraic). -/
lemma ds_polyIntegral (hK : Algebra.IsAlgebraic ℚ K) :
    letI : Algebra ℚ[X] K[X] := (mapRingHom (Rat.castHom K)).toAlgebra
    Algebra.IsIntegral ℚ[X] K[X] :=
  Risch.GK.BC.dk_polyIntegral (K := ℚ) ⟨fun x => (hK.isAlgebraic x).isIntegral⟩

/-- A nonzero `q ∈ K[X]` divides some nonzero `c ∈ ℚ[X]`. -/
lemma ds_dvd_rat (hK : Algebra.IsAlgebraic ℚ K) (q : K[X]) (hq : q ≠ 0) :
    ∃ c : ℚ[X], c ≠ 0 ∧ q ∣ c.map (Rat.castHom K) :=
  Risch.GK.BC.dk_dvd_base (K := ℚ) ⟨fun x => (hK.isAlgebraic x).isIntegral⟩ q hq

/-- Coordinates of a polynomial over `K` in a `ℚ`-basis. -/
noncomputable def ds_polyCoord (p : K[X]) (j : ι) : ℚ[X] :=
  ∑ m ∈ p.support, Polynomial.C (e.repr (p.coeff m) j) * X ^ m

lemma ds_polyCoord_coeff (p : K[X]) (j : ι) (m : ℕ) :
    (ds_polyCoord e p j).coeff m = e.repr (p.coeff m) j :=
  Risch.GK.BC.dk_polyCoord_coeff e p j m

lemma ds_polyCoord_sum (p : K[X]) :
    p = ∑ j, Polynomial.C (e j) * (ds_polyCoord e p j).map (Rat.castHom K) :=
  Risch.GK.BC.dk_polyCoord_sum e p

/-- **`K(x)` is spanned by `K` over `ℚ(x)`.** -/
lemma ds_rat_span (hK : Algebra.IsAlgebraic ℚ K) (r : RatFunc K) :
    ∃ s : ι → RatFunc ℚ, r = ∑ j, algebraMap K (RatFunc K) (e j) * ratBC K (s j) :=
  Risch.GK.BC.dk_rat_span e ⟨fun x => (hK.isAlgebraic x).isIntegral⟩ r

/-- **`K` is linearly independent over `ℚ(x)`** in `K(x)`. -/
lemma ds_rat_indep (s : ι → RatFunc ℚ)
    (h : ∑ j, algebraMap K (RatFunc K) (e j) * ratBC K (s j) = 0) : ∀ j, s j = 0 :=
  fun j => Risch.GK.BC.dk_rat_indep e s h j

end Rat

section TraceGen

variable {K : Type} [Field K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)
variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E] [Algebra F E] (κ : K →+* E)
  (hli : LinearIndependent F (fun j => κ (e j)))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => κ (e j)))

lemma ds_kappa_smul (q : ℚ) (x : K) : κ (q • x) = algebraMap F E (q : F) * κ x := by
  rw [Rat.smul_def, map_mul, map_ratCast, map_ratCast]

include hli hsp in
/-- The trace of a constant: `Tr_{E/F}(κ x) = Tr_{K/ℚ}(x)`. -/
lemma ds_trace_const (x : K) : Algebra.trace F E (κ x) = ((Algebra.trace ℚ K x : ℚ) : F) :=
  by rw [Risch.GK.BC.dk_trace_const e κ (fun q => by simp only [eq_ratCast, map_ratCast]) hli hsp x,
    eq_ratCast]

include hli hsp in
/-- **Coordinates by traces**: against the trace-dual basis. -/
lemma ds_trace_coord [FiniteDimensional ℚ K] (c : ι → F) (i : ι) :
    Algebra.trace F E (κ ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) e i) *
      ∑ j, κ (e j) * algebraMap F E (c j)) = c i :=
  Risch.GK.BC.dk_trace_coord e κ (fun q => by simp only [eq_ratCast, map_ratCast]) hli hsp c i

end TraceGen

section FF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)
variable {C' : Curve} [Fact (Irreducible C'.toPolyK)] {D' : Curve K} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C' →+* FF D')

lemma ds_psi_mk
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (g : (RatFunc ℚ)[X]) :
    ψ (AdjoinRoot.mk C'.toPolyK g) = AdjoinRoot.mk D'.toPolyK (g.map (ratBC K)) :=
  Risch.GK.BC.dk_psi_mk ψ hψ hy g

/-- Every element of `FF D'` is `Σⱼ eⱼ · ψ(cⱼ)`. -/
lemma ds_ff_span (hK : Algebra.IsAlgebraic ℚ K)
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (z : FF D') :
    ∃ c : ι → FF C', z = ∑ j, algebraMap K (FF D') (e j) * ψ (c j) :=
  Risch.GK.BC.dk_ff_span e ψ ⟨fun x => (hK.isAlgebraic x).isIntegral⟩ hψ hy z

/-- The `eⱼ` are linearly independent over `FF C'` (through `ψ`). -/
lemma ds_ff_indep
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (c : ι → FF C') (h : ∑ j, algebraMap K (FF D') (e j) * ψ (c j) = 0) : ∀ j, c j = 0 :=
  fun j => Risch.GK.BC.dk_ff_indep e ψ hψ hy hpoly c h j

end FF

section Local

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [FiniteDimensional ℚ K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)
variable {C' : Curve} [Fact (Irreducible C'.toPolyK)] {D' : Curve K} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C' →+* FF D')

lemma ds_charZero (C' : Curve) [Fact (Irreducible C'.toPolyK)] : CharZero (FF C') :=
  charZero_of_injective_algebraMap (algebraMap ℚ (FF C')).injective

lemma ds_charZeroK (D' : Curve K) [Fact (Irreducible D'.toPolyK)] : CharZero (FF D') :=
  charZero_of_injective_algebraMap (algebraMap K (FF D')).injective

lemma ds_hli
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K)) :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    LinearIndependent (FF C') (fun j => algebraMap K (FF D') (e j)) :=
  Risch.GK.BC.dk_hli e ψ hψ hy hpoly

lemma ds_hsp
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    ⊤ ≤ Submodule.span (FF C') (Set.range fun j => algebraMap K (FF D') (e j)) :=
  Risch.GK.BC.dk_hsp e ψ hψ hy

/-- The trace of an element integral over `K[x]` has no pole at a finite place. -/
lemma ds_trace_int
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (v : HeightOneSpectrum (OC C')) (u : FF D') (huK : IsIntegral K[X] u) :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    v.valuation (FF C') (Algebra.trace (FF C') (FF D') u) ≤ 1 :=
  Risch.GK.BC.dk_trace_int ψ hψ hy hpoly v u huK

/-- **The trace bound at a place** (the local step): if `z` has no pole at any place over `v`, its
trace has no pole at `v`. Multiply by `ψ(t)^N`, `t ∉ v` vanishing at the places under the poles of
`z`, to land in `OC D'`; integral elements have integral traces. -/
lemma ds_trace_le
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (v : HeightOneSpectrum (OC C')) (z : FF D')
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n) →
      Q.valuation (FF D') z ≤ 1) :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    v.valuation (FF C') (Algebra.trace (FF C') (FF D') z) ≤ 1 :=
  Risch.GK.BC.dk_trace_le ψ (Algebra.IsAlgebraic.of_finite ℚ K) hψ hy hpoly v z hz

/-- **The component bound** (M1's `cl_fin`, by traces): if `Σⱼ eⱼ ψ(cⱼ)` has order `≥ n·m` at every
place over `v` (index `n`), every `cⱼ` has order `≥ m` at `v`. -/
lemma ds_comp_bound
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (v : HeightOneSpectrum (OC C')) (m : ℤ) (c : ι → FF C')
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n) →
      Q.valuation (FF D') (∑ j, algebraMap K (FF D') (e j) * ψ (c j)) ≤
        WithZero.exp (-((n : ℤ) * m)))
    (i : ι) : v.valuation (FF C') (c i) ≤ WithZero.exp (-m) :=
  Risch.GK.BC.dk_comp_bound e ψ (Algebra.IsAlgebraic.of_finite ℚ K) hψ hy hpoly
    (fun q => by simp only [eq_ratCast, map_ratCast]) v m c hz i

/-- **Every place of `C'` has a place of `D'` over it** (lying over, `OC D'` integral over `OC C'`). -/
lemma ds_exists_over
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (v : HeightOneSpectrum (OC C')) :
    ∃ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n ∧
      ∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n :=
  Risch.GK.BC.dk_exists_over ψ (Algebra.IsAlgebraic.of_finite ℚ K) hψ v

end Local

/-! ### A function without poles has no zeros -/

lemma ds_val_le_one_of_root {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    (p : F[X]) (hp : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) (x : F) (hx : p.eval x = 0) :
    v x ≤ 1 :=
  Risch.GK.BC.ds_val_le_one_of_root v p hp hc x hx

section NoPoles

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma ds_sig_const (a b : K[X])
    (h : Risch.GC.K.sigG (algebraMap K[X] (RatFunc K) a) = algebraMap K[X] (RatFunc K) b) :
    a.natDegree = 0 :=
  Risch.GK.BC.ds_sig_const a b h

/-- **No poles ⇒ algebraic over `K`**: `z` is integral over `K[x]` and (through `phiInf`) over
`K[1/x]`, so the coefficients of its minimal polynomial over `K(x)` lie in `K[x] ∩ K[1/x] = K`. -/
lemma ds_isAlgebraic (D : Curve K) [Fact (Irreducible D.toPolyK)] (z : FF D)
    (hz : ∀ p : Risch.GC.K.Place D, Risch.GC.K.Place.val D p z ≤ 1) : IsAlgebraic K z :=
  Risch.GK.BC.ds_isAlgebraic D z hz

/-- A nonzero function without poles has no zeros. -/
lemma ds_val_eq_one (D : Curve K) [Fact (Irreducible D.toPolyK)] (z : FF D) (hz0 : z ≠ 0)
    (hz : ∀ p : Risch.GC.K.Place D, Risch.GC.K.Place.val D p z ≤ 1) (p : Risch.GC.K.Place D) :
    Risch.GC.K.Place.val D p z = 1 :=
  Risch.GK.BC.ds_val_eq_one D z hz0 hz p

end NoPoles

/-! ### The descent -/

lemma ds_val_divK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (Q : Risch.GC.K.Place D) (x y : FF D) :
    Risch.GC.K.Place.val D Q (x / y) = Risch.GC.K.Place.val D Q x / Risch.GC.K.Place.val D Q y :=
  Risch.GK.BC.ds_val_divK D Q x y

lemma ds_val_ne_zeroK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (Q : Risch.GC.K.Place D) {x : FF D} (hx : x ≠ 0) :
    Risch.GC.K.Place.val D Q x ≠ 0 :=
  Risch.GK.BC.ds_val_ne_zeroK D Q hx

/-- **M2-S7 for any number field `K`** (`FiniteDimensional ℚ K`). -/
theorem ds_principal (K : Type) [Field K] [DecidableEq K] [CharZero K] [FiniteDimensional ℚ K]
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (D : Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel (C.baseChange K) (divBC K C D) 0 a) :
    ∃ a, PrincipalRel C D 0 a := by
  classical
  have hK : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have heq : divBC K C D = divBCK (Rat.castHom K) C (C.baseChange K) D := by
    ext Q
    obtain ⟨P, e, he, hQ⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C) Q
    rw [divBC_spec K C (bcMap K C) (bcMap_x K C) (bcMap_y K C) D Q P e he hQ,
      divBCK_spec (Rat.castHom K) C (C.baseChange K) ⟨rfl, rfl⟩ (bcMap K C) (bcMap_x K C) (bcMap_y K C)
        (fun c => by simp only [eq_ratCast, map_ratCast]) D Q
        P e he (fun z => by rw [hQ, Risch.K0.Wrap.placeVal_eq])]
    rfl
  rw [heq] at h
  obtain ⟨a, ha⟩ := Risch.GK.BC.principal_of_baseChange (Algebra.IsAlgebraic.of_finite ℚ ℚ) (Rat.castHom K) C
    (C.baseChange K) ⟨rfl, rfl⟩ D h
  exact ⟨a, (Risch.K0.Wrap.PrincipalRel_iff _ _ _ _).1 ha⟩

/-- **M2-S7 (new; descent, step a4).** For a number field `K`, a ℚ-divisor whose base change is
principal over `K` is principal over ℚ (`L_K(D) = L_ℚ(D) ⊗ K`; M1-S25's rank argument). -/
theorem principal_of_baseChange (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (D : Divisor C)
    (h : ∃ a, Risch.GC.K.PrincipalRel (C.baseChange (Risch.NumField.NF P))
      (divBC (Risch.NumField.NF P) C D) 0 a) :
    ∃ a, PrincipalRel C D 0 a :=
  ds_principal (Risch.NumField.NF P) C D h

end Risch.AlgC.M2
