import Risch.AlgC.M3.RedPrin3
import Risch.AlgC.M3.RedEqK3
import Risch.AlgC.M3.InfCount3
import Risch.G5.K.RiemPlace

/-!
# ADR 0060 stage S4: the pullback of a divisor to `PtK3` over `K` (for `exists_reducedK3`)

Milestone 2's `ptsKσ`/`liftDivK` (`Risch/G5/K/LiftDiv.lean`, `RiemPlace.lean`) on the K1 model: the points
over a place are `OverPlσ3`'s. Proof-internal helpers (no signed text reads them):

* `ptsKσ3`, `liftDivσ3` and their linearity;
* `liftDivσ3_over`: at a point over `v` the pullback is `D v` (finiteness `overPl3_finiteσ` and uniqueness
  `overPl3_atMostOneσ`, which need no `gcd`);
* `one_le_degK3_ptsKσ3`: every place has a point over it (`exists_overPlσ3`: M2's at finite places,
  `exists_over_inr` at infinity);
* `liftDivσ3_ratK3`: the pullback is defined over `σ(K)`, at affine points (M2's `overPl_conj_iffK`) and at
  the points at infinity (`overPlσ3_inr_conj_iff`);
* `liftDivσ3_alg`, `exists_clear_poles3`: the affine support is integral over `σ(K)`, so its poles clear.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Generic

variable {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)

open Classical in
/-- The points over `v` on `PtK3`, with `OverPlσ3`. -/
noncomputable def ptsKσ3 (v : Risch.GC.K.Place C) : PtK3 T →₀ ℤ :=
  if h : {P | OverPlσ3 σp C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

/-- The pullback of a divisor to `PtK3`. -/
noncomputable def liftDivσ3 (D : Risch.GC.K.Divisor C) : PtK3 T →₀ ℤ :=
  D.sum fun v m => m • ptsKσ3 σp C f v

open Classical in
lemma ptsKσ3_apply (v : Risch.GC.K.Place C) (P : PtK3 T) :
    ptsKσ3 σp C f v P = if {P | OverPlσ3 σp C f v P}.Finite then
      (if OverPlσ3 σp C f v P then 1 else 0) else 0 := by
  unfold ptsKσ3
  split_ifs with hfin hP
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single P]
    · simp
    · intro Q _ hQ; simp [hQ]
    · intro h; exact absurd (hfin.mem_toFinset.2 hP) h
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    have hQP : Q ≠ P := fun h => hP (h ▸ hfin.mem_toFinset.1 hQ)
    simp [hQP]
  · rfl

lemma liftDivσ3_apply (D : Risch.GC.K.Divisor C) (P : PtK3 T) :
    liftDivσ3 σp C f D P = ∑ v ∈ D.support, D v * ptsKσ3 σp C f v P := by
  rw [liftDivσ3, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.smul_apply, smul_eq_mul]

lemma liftDivσ3_add (D E : Risch.GC.K.Divisor C) :
    liftDivσ3 σp C f (D + E) = liftDivσ3 σp C f D + liftDivσ3 σp C f E :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma liftDivσ3_zsmul (r : ℤ) (D : Risch.GC.K.Divisor C) :
    liftDivσ3 σp C f (r • D) = r • liftDivσ3 σp C f D := by
  unfold liftDivσ3
  rw [Finsupp.sum_of_support_subset (r • D) Finsupp.support_smul
    (fun v m => m • ptsKσ3 σp C f v) (fun _ _ => zero_smul _ _), Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma liftDivσ3_single (v : Risch.GC.K.Place C) :
    liftDivσ3 σp C f (Finsupp.single v 1) = ptsKσ3 σp C f v := by
  simp [liftDivσ3]

lemma liftDivσ3_not_over (D : Risch.GC.K.Divisor C) (P : PtK3 T)
    (h : ∀ v, ¬ OverPlσ3 σp C f v P) : liftDivσ3 σp C f D P = 0 := by
  classical
  rw [liftDivσ3_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [ptsKσ3_apply, if_neg (h v)]
  split_ifs <;> simp

lemma exists_over_of_liftDivσ3 (D : Risch.GC.K.Divisor C) (P : PtK3 T)
    (h : liftDivσ3 σp C f D P ≠ 0) : ∃ v, OverPlσ3 σp C f v P := by
  by_contra hno
  push Not at hno
  exact h (liftDivσ3_not_over σp C f D P hno)

/-- **`OverPlσ3` at infinity is invariant under embeddings of `σ_p(K)(u)` over `σ_p(K)`.** -/
theorem overPlσ3_inr_conj_iff (v : Risch.GC.K.Place C) (u : T)
    (σ' : IntermediateField.adjoin σp.fieldRange ({u} : Set T) →ₐ[σp.fieldRange] T) :
    OverPlσ3 σp C f v (.inr (σ' ⟨u, IntermediateField.subset_adjoin _ _ (by simp)⟩)) ↔
      OverPlσ3 σp C f v (.inr u) := by
  let k := σp.fieldRange
  let A := IntermediateField.adjoin k ({u} : Set T)
  let u' : A := ⟨u, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let ρ : K →+* A := (algebraMap k A).comp (σp.codRestrict k σp.mem_fieldRange_self)
  have hρ : ∀ τ : A →ₐ[k] T, (τ : A →+* T).comp ρ = σp := fun τ => by
    ext a
    simp only [ρ, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.commutes]
    rfl
  let ι : A →ₐ[k] T := A.val
  have hev : ∀ τ : A →ₐ[k] T, ∀ Q : K[X], Q.eval₂ σp (τ u') = 0 ↔ Q.eval₂ ρ u' = 0 := by
    intro τ Q
    rw [show τ u' = (τ : A →+* T) u' from rfl, ← hρ τ, ← Polynomial.hom_eval₂]
    exact map_eq_zero_iff _ (τ : A →+* T).injective
  have hroot : ∀ τ : A →ₐ[k] T, ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map σp).IsRoot (τ u') ↔
      (infDatumK1 C.n (CPolynomial.toPoly f)).R.eval₂ ρ u' = 0 := by
    intro τ; rw [IsRoot.def, eval_map]; exact hev τ _
  rcases v with v | w
  · simp [OverPlσ3]
  · change _ ↔ OverPlσ3 σp C f (.inr w) (.inr (ι u'))
    simp only [OverPlσ3]
    exact and_congr ((hroot σ').trans (hroot ι).symm)
      (forall_congr' fun Q => imp_congr_right fun _ => (hev σ' Q).trans (hev ι Q).symm)

end Generic

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : Risch.GC.K.GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **A point over every place.** -/
theorem exists_overPlσ3 (σ : K →+* 𝕂) (v : Risch.GC.K.Place C) : ∃ P : PtK3 𝕂, OverPlσ3 σ C f v P := by
  rcases v with v | w
  · obtain ⟨P, hP⟩ := Risch.G5.K.exists_overPlσ C hf gw hgw σ (.inl v)
    rcases P with _ | x
    · exact absurd hP (by simp [Risch.G5.K.OverPlσ])
    · exact ⟨.inl x, (overPlσ3_inl_iff σ C f (.inl v) x).2 hP⟩
  · obtain ⟨u, hu⟩ := exists_over_inr σ hf w
    exact ⟨.inr u, hu⟩

include hf gw hgw in
lemma liftDivσ3_over (σ : K →+* 𝕂) (D : Risch.GC.K.Divisor C) (v : Risch.GC.K.Place C) (P : PtK3 𝕂)
    (hP : OverPlσ3 σ C f v P) : liftDivσ3 σ C f D P = D v := by
  classical
  rw [liftDivσ3_apply]
  have hpt : ∀ w, ptsKσ3 σ C f w P = if w = v then 1 else 0 := by
    intro w
    rw [ptsKσ3_apply, if_pos (overPl3_finiteσ hf gw hgw σ w)]
    by_cases hw : w = v
    · rw [if_pos hw, if_pos (hw ▸ hP)]
    · rw [if_neg hw, if_neg fun h => hw (overPl3_atMostOneσ hf gw hgw σ w v P h hP)]
  simp only [hpt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; exact h.symm

/-- The pullback lies on the curve. -/
lemma liftDivσ3_onCurve (σ : K →+* 𝕂) (D : Risch.GC.K.Divisor C) (P : PtK3 𝕂)
    (h : liftDivσ3 σ C f D P ≠ 0) :
    onCurveK3 C.n (Risch.G5.K.toKKσ σ (CPolynomial.toPoly f)) P := by
  obtain ⟨v, hv⟩ := exists_over_of_liftDivσ3 σ C f D P h
  exact overPl3_onCurveσ C σ v P hv

include hf gw hgw in
/-- **A place pulls back to at least one point.** -/
lemma one_le_degK3_ptsKσ3 (σ : K →+* 𝕂) (v : Risch.GC.K.Place C) : 1 ≤ degK3 (ptsKσ3 σ C f v) := by
  classical
  have hfin := overPl3_finiteσ hf gw hgw σ v
  obtain ⟨P, hP⟩ := exists_overPlσ3 C hf gw hgw σ v
  rw [ptsKσ3, dif_pos hfin, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [Finsupp.sum_single_index, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.2 ⟨P, hfin.mem_toFinset.2 hP⟩

/-- **The pullback is defined over `σ(K)`** (E-D3′'s `RatK3`). -/
theorem liftDivσ3_ratK3 (σ : K →+* 𝕂) (D : Risch.GC.K.Divisor C) :
    RatK3 σ.fieldRange (liftDivσ3 σ C f D) := by
  classical
  refine ⟨fun ξ η σ' => ?_, fun u σ' => ?_⟩
  · rw [liftDivσ3_apply, liftDivσ3_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ptsKσ3_apply, ptsKσ3_apply,
      if_congr ((overPlσ3_inl_iff σ C f v _).trans ((Risch.G5.K.overPl_conj_iffK σ C f v ξ η σ').trans
        (overPlσ3_inl_iff σ C f v _).symm)) rfl rfl]
  · rw [liftDivσ3_apply, liftDivσ3_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ptsKσ3_apply, ptsKσ3_apply, if_congr (overPlσ3_inr_conj_iff σ C f v u σ') rfl rfl]

include hf gw hgw in
/-- **The affine support of the pullback is integral over `σ(K)`** (M2's `liftDiv_algK`). -/
theorem liftDivσ3_alg (σ : K →+* 𝕂) (D : Risch.GC.K.Divisor C) (ξ η : 𝕂)
    (h : liftDivσ3 σ C f D (.inl (ξ, η)) ≠ 0) : IsIntegral σ.fieldRange ξ ∧ IsIntegral σ.fieldRange η := by
  classical
  obtain ⟨v, hv⟩ := exists_over_of_liftDivσ3 σ C f D _ h
  have hv' := (overPlσ3_inl_iff σ C f v (ξ, η)).1 hv
  refine Risch.G5.K.liftDiv_algK σ C hf gw hgw (Finsupp.single v 1) ξ η ?_
  rw [Risch.G5.K.liftDiv_singleσ, Risch.G5.K.ptsKσ_apply,
    if_pos (Risch.G5.K.overPl_finiteσ C hf gw hgw σ v), if_pos hv']
  exact one_ne_zero

end Padic

/-- **Clearing the affine poles on `PtK3`** (M2's `exists_clear_poles`, on the affine restriction). -/
lemma exists_clear_poles3 {L k : Type*} [Field L] [IsAlgClosed L] [Field k] [Algebra k L] (n : ℕ) (hn : 0 < n)
    (F : k[X]) (D : PtK3 L →₀ ℤ) (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral k ξ) :
    ∃ q : k[X], q ≠ 0 ∧ ∀ ξ η, ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
      ordK3 n (F.map (algebraMap k L)) (Risch.G5.cstK n (q.map (algebraMap k L))) (.inl (ξ, η)) := by
  classical
  let D' : Risch.G5.PtK L →₀ ℤ := Finsupp.comapDomain (fun P : Risch.G5.PtK L => P.elim (.inr 0) Sum.inl)
    D (fun P _ Q _ h => by
      rcases P with _ | x <;> rcases Q with _ | y <;> simp_all)
  have hD' : ∀ ξ η, D' (some (ξ, η)) = D (.inl (ξ, η)) := fun ξ η => rfl
  obtain ⟨q, hq, hle⟩ := Risch.G5.exists_clear_poles n hn F D' (fun ξ η h => halg ξ η (by rwa [hD'] at h))
  exact ⟨q, hq, fun ξ η => by rw [← hD']; exact hle ξ η⟩

end Risch.AlgC.M3
