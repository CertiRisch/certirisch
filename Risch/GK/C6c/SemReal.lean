import Risch.GK.C6c5.RatK1Exits
import Risch.GK.GCInt.Real
import Risch.Algebraic.Generic.GCInt.Places

/-!
# ADR 0065 GK group 5 (over a constant field `K`): a realization of an accepted curve is a GI realization

Ported from `Risch/AlgC/M1/Real.lean` (`AlgReal.{ψ,Kx,eψ,σ,fK,deg_of,toGd}`) and `Risch/GC/C6c/SoundIrr.lean`
(`CHyp`, `chyp_of_accept`, `fK_irreducible_C`, `deg_C`, `toGC`, `phiC` and its values), for D-K0's `AlgRealK` over a
constant field `K` (ADR 0065 §28.49–§28.52, route R). Internal, unsigned. The realization's constants `Ck` fix `K`
(`[Algebra K Ck] [IsScalarTower K Ck L]`, as `CompleteOn2K.sound` provides). The ℚ files are unchanged.

* `AlgRealK.{ψ,Kx,eψ,σ,fK}`, `AlgRealK.deg_of` (`[L : Ck⟮x⟯] = n` when `f` is irreducible over `Ck⟮x⟯`);
* `CHypK` (the shape, and `f` irreducible over every field of characteristic `0` receiving `K`), `chyp_of_acceptK`;
* `fK_irreducible_K`, `deg_K`, `toGK` (GK's `GReal`), `phiK = (toGK R hC).toFF` with its values on `K[x]`, `y`, the
  integrand (`gFK`) and an answer read at `z = 0` (`aeltVal0K`, `rowAt0K`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) : Fact C.toPolyK.Monic :=
  ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## The integrand and an answer at `z = 0`, in `FF C` -/

/-- The integrand `(Σᵢ numᵢ yⁱ)/den` in `FF C` (C6c's `gF` over `K`). -/
noncomputable def gFK (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] : FF inp.C :=
  (∑ i ∈ Finset.range inp.num.length,
      algebraMap (Polynomial K) (FF inp.C) (tp (inp.num.getD i 0)) * Risch.GC.yF inp.C ^ i) /
    algebraMap (Polynomial K) (FF inp.C) (tp inp.den)

/-- A row (a polynomial in `x` with coefficients in `K[z]`) at `z = 0` (C6c's `rowAt0` over `K`). -/
noncomputable def rowAt0K (a : List (Poly K)) : Polynomial K :=
  ∑ j ∈ Finset.range a.length, Polynomial.C ((tp (a.getD j 0)).eval 0) * Polynomial.X ^ j

/-- An `AEltK` read at `z = 0`, in `FF C` (C6c's `aeltVal0` over `K`). -/
noncomputable def aeltVal0K (C : Curve K) [Fact (Irreducible C.toPolyK)] (e : AEltK K) : FF C :=
  (∑ i ∈ Finset.range e.num.length, algebraMap (Polynomial K) (FF C) (rowAt0K (e.num.getD i [])) *
      Risch.GC.yF C ^ i) / algebraMap (Polynomial K) (FF C) (rowAt0K e.den)

/-! ## Irreducibility from the check -/

/-- The hypotheses the realization lemmas use (C6c's `CHyp` over `K`): the shape, and `f` irreducible over every
field of characteristic `0` that receives `K`. -/
structure CHypK (C : Curve K) : Prop where
  hn : 2 ≤ C.n
  hl : C.low.length = C.n
  irr : ∀ (F : Type) [Field F] [CharZero F] (φ : K →+* F), Irreducible (C.toPoly.map (mapRingHom φ))

/-- A passing acceptance certificate on a curve of valid shape gives `CHypK`. -/
theorem chyp_of_acceptK {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :
    CHypK C := by
  refine ⟨hn, hl, fun F _ _ φ => ?_⟩
  classical
  have hA' : AC.checkAccept (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ mc) (CM.mapB φ Bi) (CM.mapMC φ mci) δ = true := by
    rw [AC.checkAccept_map]; exact hA
  have h := AC.irreducible_of_checkAccept _ _ _ _ _ _ hA'
  rwa [AC.toPoly_mapC] at h

/-! ## The realization over `Ck⟮x⟯` -/

section Real

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)

lemma _root_.Risch.AlgCK.AlgRealK.aeval_x_ne_zero_Ck {p : Ck[X]} (hp : p ≠ 0) : aeval R.x p ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Risch.GCInt.mem_range_of_isIntegral_algClosed
    (show IsAlgebraic Ck R.x from ⟨p, hp, h0⟩).isIntegral
  have := R.x_deriv
  rw [← hk, R.const k] at this
  exact zero_ne_one this

/-- `ψ : Ck(X) → L`, `X ↦ x`. -/
noncomputable def _root_.Risch.AlgCK.AlgRealK.ψ : RatFunc Ck →+* L :=
  RatFunc.liftRingHom (aeval R.x).toRingHom fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero_Ck (nonZeroDivisors.ne_zero hp))

lemma _root_.Risch.AlgCK.AlgRealK.ψ_algebraMap (p : Ck[X]) : R.ψ (algebraMap Ck[X] (RatFunc Ck) p) = aeval R.x p := by
  have := RatFunc.liftRingHom_apply_div (aeval R.x).toRingHom (fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero_Ck (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma _root_.Risch.AlgCK.AlgRealK.ψ_C (k : Ck) : R.ψ (RatFunc.C k) = algebraMap Ck L k := by
  rw [← RatFunc.algebraMap_C, R.ψ_algebraMap, aeval_C]

lemma _root_.Risch.AlgCK.AlgRealK.ψ_X : R.ψ RatFunc.X = R.x := by
  rw [← RatFunc.algebraMap_X, R.ψ_algebraMap, aeval_X]

/-- `Ck⟮x⟯` inside `L`. -/
abbrev _root_.Risch.AlgCK.AlgRealK.Kx : IntermediateField Ck L := IntermediateField.adjoin Ck {R.x}

lemma _root_.Risch.AlgCK.AlgRealK.ψ_mem (r : RatFunc Ck) : R.ψ r ∈ R.Kx := by
  induction r using RatFunc.induction_on with
  | f p q =>
    rw [map_div₀, R.ψ_algebraMap, R.ψ_algebraMap]
    have hx : R.x ∈ R.Kx := IntermediateField.mem_adjoin_simple_self Ck R.x
    have hmem : ∀ p : Ck[X], aeval R.x p ∈ R.Kx := by
      intro p
      induction p using Polynomial.induction_on with
      | C a => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ a
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial k a _ =>
        rw [map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hx _)
    exact div_mem (hmem p) (hmem q)

lemma _root_.Risch.AlgCK.AlgRealK.Kx_le_range :
    R.Kx ≤ (R.ψ.fieldRange).toIntermediateField (fun k => ⟨RatFunc.C k, R.ψ_C k⟩) := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact ⟨RatFunc.X, R.ψ_X⟩

/-- `ψ : Ck(X) ≃ Ck⟮x⟯`. -/
noncomputable def _root_.Risch.AlgCK.AlgRealK.eψ : RatFunc Ck ≃+* R.Kx :=
  RingEquiv.ofBijective (R.ψ.codRestrict R.Kx.toSubfield R.ψ_mem)
    ⟨fun a b h => R.ψ.injective (congrArg Subtype.val h), fun z => by
      obtain ⟨r, hr⟩ := R.Kx_le_range z.2
      exact ⟨r, Subtype.ext hr⟩⟩

lemma _root_.Risch.AlgCK.AlgRealK.eψ_apply (r : RatFunc Ck) : (R.eψ r : L) = R.ψ r := rfl

/-- `K[x] → Ck⟮x⟯`. -/
noncomputable def _root_.Risch.AlgCK.AlgRealK.σ : K[X] →+* R.Kx :=
  R.eψ.toRingHom.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap K Ck)))

lemma _root_.Risch.AlgCK.AlgRealK.σ_val (p : K[X]) : (R.σ p : L) = p.eval₂ (algebraMap K L) R.x := by
  show R.ψ _ = _
  rw [RingHom.comp_apply, coe_mapRingHom, R.ψ_algebraMap, aeval_def, eval₂_map, IsScalarTower.algebraMap_eq K Ck L]

/-- `f` over `Ck⟮x⟯`. -/
noncomputable def _root_.Risch.AlgCK.AlgRealK.fK : R.Kx[X] := inp.C.toPoly.map R.σ

lemma _root_.Risch.AlgCK.AlgRealK.fK_monic : R.fK.Monic := (Risch.GC.K.toPoly_monic inp.C).map _

lemma _root_.Risch.AlgCK.AlgRealK.aeval_y_fK : aeval R.y R.fK = 0 := by
  rw [AlgRealK.fK, aeval_def, eval₂_map]
  have : (algebraMap R.Kx L).comp R.σ = Polynomial.eval₂RingHom (algebraMap K L) R.x :=
    RingHom.ext fun p => R.σ_val p
  rw [this]; exact R.curve

lemma _root_.Risch.AlgCK.AlgRealK.y_isIntegral : IsIntegral R.Kx R.y := ⟨R.fK, R.fK_monic, R.aeval_y_fK⟩

lemma _root_.Risch.AlgCK.AlgRealK.adjoin_y_eq_top : IntermediateField.adjoin R.Kx {R.y} = ⊤ := by
  have h := IntermediateField.adjoin_simple_adjoin_simple Ck (α := R.x) R.y
  rw [show (IntermediateField.adjoin Ck {R.x, R.y} : IntermediateField Ck L) = ⊤ from R.gen] at h
  exact IntermediateField.restrictScalars_injective Ck (h.trans IntermediateField.restrictScalars_top.symm)

/-- **`[L : Ck⟮x⟯] = n`** when `f` is irreducible over `Ck⟮x⟯`. -/
theorem _root_.Risch.AlgCK.AlgRealK.deg_of (hirr : Irreducible R.fK) :
    Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n := by
  have hmin : minpoly R.Kx R.y = R.fK :=
    (minpoly.eq_of_irreducible_of_monic hirr R.aeval_y_fK R.fK_monic).symm
  have hfin : Module.finrank R.Kx (IntermediateField.adjoin R.Kx {R.y}) = inp.C.n := by
    rw [IntermediateField.adjoin.finrank R.y_isIntegral, hmin, AlgRealK.fK,
      (Risch.GC.K.toPoly_monic inp.C).natDegree_map, Risch.GK.GCInt.toPoly_natDegree' inp.C]
  rw [R.adjoin_y_eq_top, IntermediateField.finrank_top'] at hfin
  exact hfin

/-- `f` is irreducible over `Ck⟮x⟯` (Gauss's lemma over `Ck[x]`). -/
theorem fK_irreducible_K (hC : CHypK inp.C) : Irreducible R.fK := by
  have h : Irreducible (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap K Ck)))) := by
    rw [← Polynomial.map_map]
    exact (Monic.irreducible_iff_irreducible_map_fraction_map
      ((Risch.GC.K.toPoly_monic inp.C).map _)).1 (hC.irr Ck (algebraMap K Ck))
  have he : R.fK = (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp
      (mapRingHom (algebraMap K Ck)))).map R.eψ.toRingHom := by
    rw [AlgRealK.fK, Polynomial.map_map]; rfl
  rw [he]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv R.eψ)).2 h

/-- **C6-3 over `K`.** `[L : Ck⟮x⟯] = n` in every realization of a `CHypK` curve. -/
theorem deg_K (hC : CHypK inp.C) : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n :=
  R.deg_of (fK_irreducible_K R hC)

/-- GK's GI realization of a realization of a `CHypK` curve. -/
noncomputable def toGK (hC : CHypK inp.C) : GReal inp Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen, deg_K R hC⟩

variable [Differential K] [Fact (∀ c : K, c′ = 0)] [Fact (Irreducible inp.C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF inp.C)

/-- `toFF` on `FF inp.C` (C6c's `phiC` over `K`). -/
noncomputable def phiK (hC : CHypK inp.C) : FF inp.C →+* L := (toGK R hC).toFF

lemma phiK_injective (hC : CHypK inp.C) : Function.Injective (phiK R hC) := (phiK R hC).injective

lemma phiK_deriv (hC : CHypK inp.C) (z : FF inp.C) : phiK R hC (z′) = (phiK R hC z)′ :=
  (toGK R hC).toFF_deriv z

lemma phiK_alg (hC : CHypK inp.C) (q : K[X]) : phiK R hC (ιA q) = aeval R.x q := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF inp.C), AdjoinRoot.algebraMap_eq]
  exact ((toGK R hC).toFF_of _).trans ((toGK R hC).Φ₀_algebraMap q)

lemma phiK_yF (hC : CHypK inp.C) : phiK R hC (Risch.GC.yF inp.C) = R.y := (toGK R hC).toFF_root

lemma phiK_const (hC : CHypK inp.C) (c : K) : phiK R hC (algebraMap (Polynomial K) (FF inp.C) (Polynomial.C c)) =
    algebraMap Ck L (algebraMap K Ck c) := by
  rw [phiK_alg, aeval_C, ← IsScalarTower.algebraMap_apply]

/-- A row at `z = 0` is `R.kx 0`. -/
lemma aeval_rowAt0K (a : List (Poly K)) : aeval R.x (rowAt0K a) = R.kx 0 a := by
  rw [rowAt0K, map_sum, AlgRealK.kx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_C, cvalK, Polynomial.eval₂_at_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, IsScalarTower.algebraMap_apply K Ck L]

lemma phiK_aeltVal0 (hC : CHypK inp.C) (e : AEltK K) : phiK R hC (aeltVal0K inp.C e) = R.eval 0 e := by
  rw [aeltVal0K, map_div₀, map_sum, phiK_alg, aeval_rowAt0K, AlgRealK.eval]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, phiK_alg, aeval_rowAt0K, phiK_yF]

lemma phiK_gF (hC : CHypK inp.C) : phiK R hC (gFK inp) = R.gVal := by
  rw [gFK, map_div₀, map_sum, phiK_alg, AlgRealK.gVal]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, phiK_alg, phiK_yF]
    rfl

end Real

end Risch.GK.C6c
