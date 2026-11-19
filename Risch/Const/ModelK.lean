import Risch.Const.RealK
import Risch.Tower.Realization
import Risch.Run.ParamAns
import Risch.StructureK.RegularK
import Risch.Run.Core2

/-!
# ADR 0039 M1: the model of a tower over `K₀` (option (a))

The model `MO C n` (iterated `RatFunc` over `C`, independent of the constant field), with the
level over `K₀` embedded through `κ : K₀ →+* C` (`embK`) and the tower's model derivation `MDK`
(copies beside `emb`/`MD`, `Risch/Tower/ModelOver.lean`). On a tower regular over `K₀` the model's
constants are `C` (`MOK_constants`, beside `MO_constants`), so they are algebraically closed
(`constantsAlgClosed_MOK`) and a log step adds none (`MOK_log_noNewConstants`); the model is a
realization over `K₀` (`exists_realizationK`, M2's goal). `K₀` is algebraically closed in every
level (`LvlK.eq_cst_of_isAlgebraic`), so a monic divisor of a `K₀`-polynomial is over `K₀`
(`monic_dvd_cst`, beside `monic_dvd_toK_rat`).
-/

namespace Risch.S2

universe u

open Risch Risch.Run Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

section Model

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

/-- The executable level over `K₀` inside the model (`emb` with `algebraMap ℚ C ↦ κ`). -/
noncomputable def embK : (n : ℕ) → LvlK K₀ n →+* MO C n
  | 0 => (ratFuncMap κ).comp Frac.toRFHom
  | n + 1 => (ratFuncMap (embK n)).comp (Frac.toRFHom (K := LvlK K₀ n))

/-- The model derivation of a tower over `K₀` (`MD` with `emb ↦ embK`). -/
noncomputable def MDK : {n : ℕ} → TowerK K₀ n → Derivation ℤ (MO C n) (MO C n)
  | 0, .base =>
    letI : Differential C := ⟨0⟩
    monomialDerivation (1 : RatFunc C)
  | n + 1, .snoc T (.log u _) =>
    letI : Differential (MO C n) := ⟨MDK T⟩
    monomialDerivation (RatFunc.C (embK C κ n (T.D u / u)))
  | n + 1, .snoc T (.exp b) =>
    letI : Differential (MO C n) := ⟨MDK T⟩
    monomialDerivation (RatFunc.C (embK C κ n (T.D b)) * RatFunc.X)

/-- **`embK` carries the tower's derivation to the model derivation** (`emb_D`). -/
theorem embK_D : {n : ℕ} → (T : TowerK K₀ n) → (a : LvlK K₀ n) →
    embK C κ n (T.D a) = MDK C κ T (embK C κ n a)
  | 0, .base, a => by
    let _ : Differential K₀ := ⟨0⟩
    let _ : Differential C := ⟨0⟩
    have hφ : ∀ k : K₀, κ k′ = (κ k)′ := fun _ => by
      change κ 0 = 0; exact map_zero _
    change ratFuncMap κ (Frac.toRF (Frac.derivation _ a)) = _
    erw [Frac.toRF_derivation]
    rw [ratFuncMap_monomialDeriv _ hφ, Frac.tpRF_C, ratFuncMap_C, map_one, map_one]
    rfl
  | n + 1, .snoc T (.log u hu), a => by
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have hφ : ∀ k : LvlK K₀ n, embK C κ n k′ = (embK C κ n k)′ := fun k => embK_D T k
    change ratFuncMap (embK C κ n) (Frac.toRF (Frac.derivation _ a)) = _
    erw [Frac.toRF_derivation]
    rw [ratFuncMap_monomialDeriv _ hφ, Frac.tpRF_C, ratFuncMap_C]
    rfl
  | n + 1, .snoc T (.exp b), a => by
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have hφ : ∀ k : LvlK K₀ n, embK C κ n k′ = (embK C κ n k)′ := fun k => embK_D T k
    change ratFuncMap (embK C κ n) (Frac.toRF (Frac.derivation _ a)) = _
    erw [Frac.toRF_derivation]
    rw [ratFuncMap_monomialDeriv _ hφ, Frac.tpRF_C_mul_X, map_mul,
      ratFuncMap_C, ratFuncMap_X]
    rfl

/-- The constants are constants of the model derivation (`MD_algC`). -/
theorem MDK_algC : {n : ℕ} → (T : TowerK K₀ n) → (c : C) → MDK C κ T (algC C n c) = 0
  | 0, .base, c => by
    let _ : Differential C := ⟨0⟩
    change monomialDerivation (1 : RatFunc C) (RatFunc.C c) = 0
    rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap]
    change algebraMap C (RatFunc C) 0 = 0
    exact map_zero _
  | n + 1, .snoc T s, c => by
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have h : (algC C n c)′ = 0 := MDK_algC T c
    cases s with
    | log u hu =>
      change monomialDerivation _ (RatFunc.C (algC C n c)) = 0
      rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, h, map_zero]
    | exp b =>
      change monomialDerivation _ (RatFunc.C (algC C n c)) = 0
      rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, h, map_zero]

theorem embK_up (n : ℕ) (a : LvlK K₀ n) :
    embK C κ (n + 1) (LvlK.up a) = RatFunc.C (embK C κ n a) := by
  change ratFuncMap (embK C κ n) (Frac.toRF (Frac.C a)) = _
  rw [Frac.toRF_C, ratFuncMap_C]

theorem embK_t (n : ℕ) : embK C κ (n + 1) (LvlK.t n) = RatFunc.X := by
  change ratFuncMap (embK C κ n) (Frac.toRF Frac.X) = _
  rw [Frac.toRF_X, ratFuncMap_X]

theorem embK_x0 : embK C κ 0 (LvlK.x 0) = RatFunc.X := by
  change ratFuncMap κ (Frac.toRF Frac.X) = _
  rw [Frac.toRF_X, ratFuncMap_X]

/-- `embK` sends `K₀`'s constants to `C` through `κ`. -/
theorem embK_cst : (n : ℕ) → (c : K₀) →
    embK C κ n (LvlK.cst n c) = algebraMap C (MO C n) (κ c)
  | 0, c => by
    change ratFuncMap κ (Frac.toRF (Frac.C c)) = _
    rw [Frac.toRF_C, ratFuncMap_C]
    rfl
  | n + 1, c => by
    change embK C κ (n + 1) (LvlK.up (LvlK.cst n c)) = _
    rw [embK_up, embK_cst n c]
    rfl

/-- **Generation** (`emb_gen`): the model is generated over `C` by the level's image. -/
theorem embK_gen : (n : ℕ) → IntermediateField.adjoin C (Set.range (embK C κ n)) = ⊤
  | 0 => by
    let A := IntermediateField.adjoin C (Set.range (embK C κ 0))
    let S : Subfield (MO C 0) := A.toSubfield
    have hC : ∀ k : C, (algC C 0 k : MO C 0) ∈ S := fun k => A.algebraMap_mem k
    have hX : (embK C κ 0 (LvlK.x 0) : MO C 0) ∈ S :=
      IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    rw [embK_x0] at hX
    have h : S = ⊤ := subfield_eq_top_of_C_X (K := C) S hC hX
    exact IntermediateField.toSubfield_injective (h.trans IntermediateField.top_toSubfield.symm)
  | n + 1 => by
    let A := IntermediateField.adjoin C (Set.range (embK C κ (n + 1)))
    let ψ : MO C n →ₐ[C] MO C (n + 1) :=
      { (RatFunc.C : MO C n →+* RatFunc (MO C n)) with commutes' := fun _ => rfl }
    have hsub : ψ '' Set.range (embK C κ n) ⊆ Set.range (embK C κ (n + 1)) := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨LvlK.up a, embK_up C κ n a⟩
    let S : Subfield (MO C (n + 1)) := A.toSubfield
    have hC : ∀ k : MO C n, RatFunc.C k ∈ S := fun k => by
      have hk : k ∈ IntermediateField.adjoin C (Set.range (embK C κ n)) := by
        rw [embK_gen n]; trivial
      have : ψ k ∈ (IntermediateField.adjoin C (Set.range (embK C κ n))).map ψ := ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      exact IntermediateField.adjoin.mono C _ _ hsub this
    have hX : (embK C κ (n + 1) (LvlK.t n) : MO C (n + 1)) ∈ S :=
      IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    rw [embK_t] at hX
    have h : S = ⊤ := subfield_eq_top_of_C_X (K := MO C n) S hC hX
    exact IntermediateField.toSubfield_injective (h.trans IntermediateField.top_toSubfield.symm)

end Model

/-! ### Constants of the model over `K₀` (regular towers) -/

section Constants

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

/-- `embK` is `κ`-semilinear for a `K₀`-module structure on the level through `LvlK.cst`. -/
theorem embK_smul (n : ℕ) [Algebra K₀ (LvlK K₀ n)]
    (hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n) (c : K₀) (a : LvlK K₀ n) :
    embK C κ n (c • a) = κ c • embK C κ n a := by
  rw [Algebra.smul_def, map_mul, hA, embK_cst, Algebra.smul_def]

/-- The `C`-algebra generated by the level lies in the `C`-span of a `K₀`-basis' image
(`adjoin_le_span`). -/
theorem adjoin_le_spanK (n : ℕ) [Algebra K₀ (LvlK K₀ n)]
    (hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n) {ι : Type} (B : Module.Basis ι K₀ (LvlK K₀ n)) :
    Subalgebra.toSubmodule (Algebra.adjoin C (Set.range (embK C κ n))) ≤
      Submodule.span C (Set.range (embK C κ n ∘ B)) := by
  rw [Algebra.adjoin_eq_span]
  refine Submodule.span_le.2 fun y hy => ?_
  have hcl : Submonoid.closure (Set.range (embK C κ n)) ≤ (embK C κ n).rangeS.toSubmonoid :=
    Submonoid.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
  obtain ⟨a, rfl⟩ := hcl hy
  change embK C κ n a ∈ _
  rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [embK_smul C κ n hA]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- On a tower regular over `K₀`, a `K₀`-basis is independent over the level's constants
(`linearIndependent_constants`). -/
theorem linearIndependent_constantsK {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T)
    [Algebra K₀ (LvlK K₀ n)] (hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n) {ι : Type}
    (B : Module.Basis ι K₀ (LvlK K₀ n)) (s : Finset ι) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    LinearIndependent (Constants (LvlK K₀ n)) (fun i : s => B i) := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hq : ∀ j : s, ∃ q : K₀, ((g j : Constants (LvlK K₀ n)) : LvlK K₀ n) = LvlK.cst n q :=
    fun j => hreg _ (g j).2
  choose q hq using hq
  have hsum : ∑ j : s, q j • B j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, hq j, Algebra.smul_def, hA]
  have hli : LinearIndependent K₀ (fun j : s => B j) :=
    B.linearIndependent.comp _ Subtype.val_injective
  have h0 := Fintype.linearIndependent_iff.mp hli q hsum i
  apply Subtype.ext
  rw [hq i, h0, map_zero]
  rfl

/-- **The constants of the model are `C`** on a tower regular over `K₀` (`MO_constants`). -/
theorem MOK_constants {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (y : MO C n)
    (hy : MDK C κ T y = 0) : y ∈ (algebraMap C (MO C n)).range := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  let _ : Algebra K₀ (LvlK K₀ n) := (LvlK.cst n).toAlgebra
  have hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n := rfl
  let B := Module.Basis.ofVectorSpace K₀ (LvlK K₀ n)
  let _ : Algebra (LvlK K₀ n) (MO C n) := (embK C κ n).toAlgebra
  have : DifferentialAlgebra (LvlK K₀ n) (MO C n) := ⟨fun a => (embK_D C κ T a).symm⟩
  have hy' : y ∈ IntermediateField.adjoin C (Set.range (embK C κ n)) := by
    rw [embK_gen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy'
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hs0, div_zero, map_zero]⟩
  have hr' := adjoin_le_spanK C κ n hA B hr
  have hs' := adjoin_le_spanK C κ n hA B hs
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hr' hs'
  obtain ⟨cr, hcr⟩ := hr'
  obtain ⟨cs, hcs⟩ := hs'
  set S := cr.support ∪ cs.support
  have hsum : ∀ c : Module.Basis.ofVectorSpaceIndex K₀ (LvlK K₀ n) →₀ C, c.support ⊆ S →
      (c.sum fun i a => a • (embK C κ n ∘ B) i) =
        ∑ i : S, algC C n (c i) * algebraMap (LvlK K₀ n) (MO C n) (B i) := fun c hc => by
    rw [Finsupp.sum_of_support_subset c hc (fun i a => a • (embK C κ n ∘ B) i)
      (fun _ _ => zero_smul _ _), ← Finset.sum_coe_sort]
    rfl
  have er := (hsum cr Finset.subset_union_left).symm.trans hcr
  have es := (hsum cs Finset.subset_union_right).symm.trans hcs
  have key : ∑ i : S, (r / s * algC C n (cs i) - algC C n (cr i)) *
      algebraMap (LvlK K₀ n) (MO C n) (B i) = 0 := by
    have e1 : ∑ i : S, (r / s * algC C n (cs i) - algC C n (cr i)) *
        algebraMap (LvlK K₀ n) (MO C n) (B i) =
        r / s * (∑ i : S, algC C n (cs i) * algebraMap (LvlK K₀ n) (MO C n) (B i)) -
          ∑ i : S, algC C n (cr i) * algebraMap (LvlK K₀ n) (MO C n) (B i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, er, es, div_mul_cancel₀ _ hs0, sub_self]
  have hc : ∀ i : S, (r / s * algC C n (cs i) - algC C n (cr i))′ = 0 := fun i => by
    have h1 : (algC C n (cs i))′ = 0 := MDK_algC C κ T _
    have h2 : (algC C n (cr i))′ = 0 := MDK_algC C κ T _
    rw [Derivation.map_sub, Derivation.leibniz, h1, h2]
    change _ + _ • MDK C κ T (r / s) - 0 = 0
    rw [hy]
    simp
  have hzero := eq_zero_of_sum_const_mul (linearIndependent_constantsK T hreg hA B S) _ hc key
  obtain ⟨i, hi⟩ : ∃ i : S, cs i ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [← es]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, map_zero, zero_mul]
  have hci : algC C n (cs i) ≠ 0 := (_root_.map_ne_zero _).mpr hi
  refine ⟨cr i / cs i, ?_⟩
  rw [algebraMap_MO, map_div₀, div_eq_iff hci]
  exact (sub_eq_zero.mp (hzero i)).symm

/-- The model's constants are algebraically closed (`constantsAlgClosed_MO`). -/
theorem constantsAlgClosed_MOK [IsAlgClosed C] {n : ℕ} {T : TowerK K₀ n}
    (hreg : IsRegularTowerK T) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ConstantsAlgClosed (MO C n) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  have hmem : ∀ c : C, algebraMap C (MO C n) c ∈ Constants (MO C n) := fun c => by
    rw [mem_constants_iff]; exact MDK_algC C κ T c
  let φ : C →+* Constants (MO C n) :=
    (algebraMap C (MO C n)).codRestrict (Constants (MO C n)) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C (MO C n)).injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨c, hc⟩ := MOK_constants C κ T hreg y.1 y.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Constants (MO C n)) (RingEquiv.ofBijective φ hbij)

/-- **No new constants in the model step, log case** (`MO_log_noNewConstants`). -/
theorem MOK_log_noNewConstants [IsAlgClosed C] {n : ℕ} {T : TowerK K₀ n} {u : LvlK K₀ n}
    {hu : u ≠ 0} (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ModelNoNewConstants (Polynomial.C (embK C κ n (T.D u / u))) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  intro y hy
  rw [RatFunc.algebraMap_C] at hy
  obtain ⟨γ, hγ⟩ := MOK_constants C κ (T.snoc (.log u hu)) hreg y hy
  exact ⟨algC C n γ, by rw [← hγ, algebraMap_MO]; rfl⟩

end Constants

/-! ### `K₀` is algebraically closed in every level -/

section Alg

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **`K₀` is algebraically closed in every level** (`Lvl.eq_ratCast_of_isAlgebraic`), for the
`K₀`-algebra structure through `LvlK.cst`. -/
theorem LvlK.eq_cst_of_isAlgebraic : (n : ℕ) → (a : LvlK K₀ n) →
    (letI : Algebra K₀ (LvlK K₀ n) := (LvlK.cst n).toAlgebra; IsAlgebraic K₀ a) →
      ∃ c : K₀, a = LvlK.cst n c
  | 0, a, h => by
    let _ : Algebra K₀ (LvlK K₀ 0) := (LvlK.cst 0).toAlgebra
    let φ : LvlK K₀ 0 →ₐ[K₀] RatFunc K₀ :=
      { (Frac.toRFHom (K := K₀)) with
        commutes' := fun c => by
          change Frac.toRF (Frac.C c) = _
          rw [Frac.toRF_C, RatFunc.algebraMap_eq_C] }
    have h' : IsAlgebraic K₀ (φ a) := (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h
    obtain ⟨c, hc⟩ := RatFunc.eq_C_of_isAlgebraic h'
    refine ⟨c, Frac.toRF_injective ?_⟩
    change φ a = Frac.toRF (Frac.C c)
    rw [hc, Frac.toRF_C]
  | n + 1, a, h => by
    let _ : Algebra K₀ (LvlK K₀ n) := (LvlK.cst n).toAlgebra
    let _ : Algebra K₀ (LvlK K₀ (n + 1)) := (LvlK.cst (n + 1)).toAlgebra
    let _ : Algebra (LvlK K₀ n) (LvlK K₀ (n + 1)) := (LvlK.up (n := n)).toAlgebra
    have : IsScalarTower K₀ (LvlK K₀ n) (LvlK K₀ (n + 1)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h1 : IsAlgebraic (LvlK K₀ n) a := h.tower_top (LvlK K₀ n)
    let φ : LvlK K₀ (n + 1) →ₐ[LvlK K₀ n] RatFunc (LvlK K₀ n) :=
      { (Frac.toRFHom (K := LvlK K₀ n)) with
        commutes' := fun c => by
          change Frac.toRF (Frac.C c) = _
          rw [Frac.toRF_C, RatFunc.algebraMap_eq_C] }
    have h2 : IsAlgebraic (LvlK K₀ n) (φ a) :=
      (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h1
    obtain ⟨c, hc⟩ := RatFunc.eq_C_of_isAlgebraic h2
    have hac : a = LvlK.up c := Frac.toRF_injective (by
      change φ a = Frac.toRF (Frac.C c)
      rw [hc, Frac.toRF_C])
    let upA : LvlK K₀ n →ₐ[K₀] LvlK K₀ (n + 1) :=
      { (LvlK.up (n := n)) with commutes' := fun _ => rfl }
    have hcalg : IsAlgebraic K₀ c := by
      rw [hac] at h
      exact (isAlgebraic_algHom_iff upA LvlK.up_injective).mp h
    obtain ⟨q, hq⟩ := LvlK.eq_cst_of_isAlgebraic n c hcalg
    exact ⟨q, by rw [hac, hq]; rfl⟩

/-- **A monic divisor of a `K₀`-polynomial is over `K₀`** (`monic_dvd_toK_rat` with `ℚ ↦ K₀`). -/
theorem monic_dvd_cst (n : ℕ) (R : Poly K₀) (hR : R ≠ 0) (G : Poly (LvlK K₀ n))
    (hG : G.leadingCoeff = 1) (hdvd : G ∣ CompPoly.CPolynomial.mapRingHom (LvlK.cst n) R) :
    ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom (LvlK.cst n) Gq := by
  let _ : Algebra K₀ (LvlK K₀ n) := (LvlK.cst n).toAlgebra
  set r := CompPoly.CPolynomial.toPoly R
  have hr0 : r ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR
  set f : K₀[X] := Polynomial.C r.leadingCoeff⁻¹ * r
  have hf : f.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hr0))
  have hGm : (CompPoly.CPolynomial.toPoly G).Monic := by
    rw [Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hG
  have hcast : LvlK.cst n = algebraMap K₀ (LvlK K₀ n) := rfl
  have hd : CompPoly.CPolynomial.toPoly G ∣ f.map (algebraMap K₀ (LvlK K₀ n)) := by
    obtain ⟨c, hc⟩ := hdvd
    have hτ := congrArg CompPoly.CPolynomial.toPoly hc
    rw [CompPoly.CPolynomial.toPoly_mapRingHom, CompPoly.CPolynomial.toPoly_mul] at hτ
    refine ⟨Polynomial.C (algebraMap K₀ (LvlK K₀ n) r.leadingCoeff⁻¹) *
      CompPoly.CPolynomial.toPoly c, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, ← hcast, hτ]; ring
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map (LvlK K₀ n) hf hGm hd
  have hcoeff : ∀ i, ∃ q : K₀, (CompPoly.CPolynomial.toPoly G).coeff i = LvlK.cst n q := fun i => by
    obtain ⟨p, hp⟩ := (lifts_iff_coeff_lifts _).mp hlift i
    exact LvlK.eq_cst_of_isAlgebraic n _ (hp ▸ (p.2.isAlgebraic))
  have hl : CompPoly.CPolynomial.toPoly G ∈ Polynomial.lifts (LvlK.cst (K := K₀) n) :=
    (lifts_iff_coeff_lifts _).mpr fun i => by
      obtain ⟨q, hq⟩ := hcoeff i
      exact ⟨q, by rw [hq]⟩
  obtain ⟨p, hp⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨(CompPoly.CPolynomial.ringEquiv (R := K₀)).symm p,
    CompPoly.CPolynomial.toPoly_injective ?_⟩
  rw [CompPoly.CPolynomial.toPoly_mapRingHom]
  have : CompPoly.CPolynomial.toPoly ((CompPoly.CPolynomial.ringEquiv (R := K₀)).symm p) = p := by
    rw [← CompPoly.CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  rw [this, hp]

end Alg

/-- **(M2's goal, proved at M1; v2 M-4) Non-vacuity over `K₀`:** the model `MO C n` with `embK`
is a realization over `K₀` with constant map `κ` (`exists_realization` with `ℚ ↦ K₀`). -/
theorem exists_realizationK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  exact ⟨MO C n, inferInstance, inferInstance, inferInstance,
    { ρ := embK C κ n
      κ := κ
      cst := embK_cst C κ n
      deriv := embK_D C κ T
      const := MDK_algC C κ T
      constants := fun y hy => MOK_constants C κ T hT y hy
      gen := embK_gen C κ n }, rfl⟩

end Risch.S2
