import Risch.Trig.Tower

/-!
# Trig descent: the scaled model and the tower (ADR 0022, stage S3 helpers)

With `w = (t′)⁻¹` and `M = Scaled L w` (derivation `w·D`): `M` has the constants of `L`, `t′ = 1`
there, and `e_t` is defined at `t` (`scaled_hyps`). Over the values field `F` of `e_t` (inside
`M`), `M` is an elementary tower (`towerOverValField`; review L-3 (c)): first `θ₀ = σ(iq)·X`, a
logarithm of `u ∈ F` (`θ₀′ = u′/u` under `w·D`), then `X = θ₀/σ(iq)` (algebraic), then the values
of `e`'s `exp` and `log` nodes (`good_exprK`).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [Algebra C L]

omit [Differential L] in
lemma scaled_algebraMap (w : L) (c : C) :
    (algebraMap C (Scaled L w) c) = Scaled.of (algebraMap C L c) := rfl

omit [Differential L] in
lemma scaled_val_div (w : L) (a b : Scaled L w) : (a / b).val = a.val / b.val :=
  map_div₀ (Scaled.ringEquiv w) a b

/-- The constants of `Scaled L w` (for `w ≠ 0`) are those of `L`. -/
lemma scaled_const (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (w : L) (c : C) :
    (algebraMap C (Scaled L w) c)′ = 0 :=
  Scaled.val_injective w (by
    rw [Scaled.val_deriv, scaled_algebraMap, hconst, mul_zero]; rfl)

lemma scaled_constants (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) {w : L}
    (hw : w ≠ 0) (y : Scaled L w) (hy : y′ = 0) : y ∈ (algebraMap C (Scaled L w)).range := by
  have h1 : w * y.val′ = 0 := congrArg Scaled.val hy
  obtain ⟨c, hc⟩ := hC y.val ((mul_eq_zero.mp h1).resolve_left hw)
  exact ⟨c, Scaled.val_injective w hc⟩

/-- A constant of `L` read in `Scaled L w` lies in every intermediate field over `C`. -/
lemma scaled_const_mem (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (w : L)
    (F : IntermediateField C (Scaled L w)) {y : L} (hy : y′ = 0) : Scaled.of y ∈ F := by
  obtain ⟨c, hc⟩ := hC y hy
  rw [← hc, ← scaled_algebraMap]
  exact F.algebraMap_mem c

/-- **The tower (L-3 (c)).** `Scaled L w` is an elementary tower over any intermediate field `F`
holding the constants, `t`, and on which `θ₀ = σ(iq)·X` is a logarithm of `u ∈ F`. -/
theorem towerOverValField (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (σ : QI →+* L) (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (e : ExprK QI)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (q : ℚ) (hq : q ≠ 0) (hA : σ (ι * (q : QI)) * X ∈ S.A)
    {w : L} (hw : w ≠ 0) (F : IntermediateField C (Scaled L w))
    (huF : Scaled.of (uOf σ S X q) ∈ F) :
    Nonempty (ElementaryTower F (Scaled L w)) := by
  have _ : CharZero L := charZero_of_sigma σ
  set M := Scaled L w
  set σ' := scaleHom σ w
  set X' : M := Scaled.of X
  have hc0 : σ (ι * (q : QI)) ≠ 0 := by
    rw [sigma_iota_mul]; exact mul_ne_zero (sigma_iota_ne_zero σ) (Rat.cast_ne_zero.mpr hq)
  set c0 : L := σ (ι * (q : QI))
  set θ0 : M := Scaled.of (c0 * X)
  set u := uOf σ S X q
  have hu0 : u ≠ 0 := S.P_ne_zero _ (S.E_mem _ hA)
  have hσF : ∀ c, σ' c ∈ F := fun c => scaled_const_mem hC w F (hσ c)
  -- `θ₀` is a logarithm of `u`
  have hθ : IsElementaryOver (IntermediateField.adjoin F {z | z ∈ ([] : List M)}) θ0 := by
    refine Or.inr (Or.inl ⟨⟨Scaled.of u, base_mem_adjoin [] huF⟩, fun h => hu0 ?_, ?_⟩)
    · exact congrArg Scaled.val (congrArg Subtype.val h :)
    · apply Scaled.val_injective w
      change w * (c0 * X)′ = (Differential.logDeriv (Scaled.of u : M)).val
      rw [Differential.logDeriv, scaled_val_div, Scaled.val_deriv]
      change w * (c0 * X)′ = w * u′ / u
      rw [uOf_deriv σ hσ S X hX hA, Derivation.leibniz, hσ, hX, smul_eq_mul, smul_eq_mul,
        mul_one, mul_zero, add_zero, ← sigma_iota_mul]
      change w * c0 = w * (c0 * u) / u
      field_simp
  have hg1 : Good F [θ0] := by simpa using good_snoc good_nil hθ
  -- `X = θ₀ / σ(iq)` is algebraic over `F(θ₀)`
  have hXmem : X' ∈ IntermediateField.adjoin F {z | z ∈ [θ0]} := by
    have h1 : θ0 ∈ IntermediateField.adjoin F {z | z ∈ [θ0]} := mem_adjoin_list (by simp)
    have h2 : Scaled.of c0 ∈ IntermediateField.adjoin F {z | z ∈ [θ0]} :=
      base_mem_adjoin _ (hσF _)
    have : X' = θ0 * (Scaled.of c0)⁻¹ := by
      apply Scaled.val_injective w
      change X = (θ0 * (Scaled.of c0 : M)⁻¹).val
      rw [Scaled.val_mul, show ((Scaled.of c0 : M)⁻¹).val = c0⁻¹ from
        map_inv₀ (Scaled.ringEquiv w) _]
      change X = c0 * X * c0⁻¹
      field_simp
    rw [this]; exact mul_mem h1 (inv_mem h2)
  have hg2 : Good F [θ0, X'] := by
    have := good_snoc hg1 (t := X') (Or.inl (by
      have := isAlgebraic_algebraMap (R := IntermediateField.adjoin F {z | z ∈ [θ0]}) (A := M)
        ⟨X', hXmem⟩
      exact this))
    simpa using this
  have hX2 : X' ∈ IntermediateField.adjoin F {z | z ∈ [θ0, X']} := mem_adjoin_list (by simp)
  have hdef' : e.Defined σ' (S.scale w) X' := (exprK_eval_scale σ S w X e).2.mpr hdef
  obtain ⟨l, hgl, -, hsub⟩ := good_exprK σ' (S.scale w) X' hσF e hdef' [θ0, X'] hg2 hX2
  refine ⟨towerOfGood _ hgl ?_⟩
  -- the top: `L = C(X, values)`, read in `M`
  apply top_le_iff.mp
  intro z _
  have hz := G0.adjoin_image (RingEquiv.refl C) (Scaled.ringEquiv w).symm (fun _ => rfl)
    (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X})
  rw [hgen] at hz
  have hzmem : z ∈ (IntermediateField.adjoin C ((Scaled.ringEquiv w).symm ''
      (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X})) : Set M) := by
    rw [hz]; exact ⟨z.val, trivial, rfl⟩
  have hle : IntermediateField.adjoin C ((Scaled.ringEquiv w).symm ''
      (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X})) ≤
      (IntermediateField.adjoin F {z | z ∈ [θ0, X'] ++ l}).restrictScalars C := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨y, hy | ⟨s, hs, rfl⟩, rfl⟩
    · rw [hy]
      exact adjoin_append_left hX2
    · have := hsub s (ExprK.mem_subterms.mp hs)
      rw [(exprK_eval_scale σ S w X s).1] at this
      exact this
  exact hle hzmem

end Risch.Trig
