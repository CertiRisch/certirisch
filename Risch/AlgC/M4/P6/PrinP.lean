import Risch.AlgC.M4.P6.DegZero

/-!
# ADR 0062 P6 (C): `PrinP`, `LinEqP`, and orders at least `D` give a principal divisor (`prinP_of_ge`)

**P6-D (B, §2.27.3): `PrinP`, `LinEqP`.** Milestone 3's `PrinK3`/`LinEqK3` (M3-D29) on P's model, word for word
with `onCurveP`/`ordP` in place of `onCurveK3`/`ordK3`.

**`prinP_of_ge`** (the plane `prinK3_of_ge`): over an algebraically closed field, if `ordP b ≥ ordP q + D` at every
point of the curve, `D` of degree 0 supported on the curve, and `Res_y(F, b) ≠ 0`, then `D = div(b/q)`. The
differences are nonnegative and sum to `0 − 0 − deg D = 0` (`sum_ordP_zero`, twice).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

/-- **P6-D (`PrinP`).** `D = div(b/q)` on P's model. -/
def PrinP {K : Type} [Field K] (n : ℕ) (F : K[X][X]) (D : PtK3 K →₀ ℤ) (b : Fin n → K[X]) (q : K[X]) : Prop :=
  q ≠ 0 ∧ (∀ P, D P ≠ 0 → onCurveP n F P) ∧
    ∀ P, onCurveP n F P → ordP n F b P = ordP n F (Risch.G5.cstK n q) P + ((D P : ℤ) : WithTop ℤ)

/-- **P6-D (`LinEqP`).** `D ∼ E` on P's model. -/
def LinEqP {K : Type} [Field K] (n : ℕ) (F : K[X][X]) (D E : PtK3 K →₀ ℤ) : Prop :=
  ∃ (b : Fin n → K[X]) (q : K[X]), PrinP n F (D - E) b q

variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L]

section Facts

variable (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hmon : F.Monic)
  (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)

include hmon hsm in
lemma ordAff_ne_top (B : L[X][X]) (hR : resultant F B ≠ 0) (ξ η : L) (h0 : evalAt F ξ η = 0) :
    ordAff F B ξ η ≠ ⊤ := by
  intro h
  have hη : η ∈ (F.map (evalRingHom ξ)).roots.toFinset :=
    Multiset.mem_toFinset.2 ((mem_roots (hmon.map _).ne_zero).2 h0)
  have h1 : ∑ η ∈ (F.map (evalRingHom ξ)).roots.toFinset, ordAff F B ξ η = ⊤ := WithTop.sum_eq_top.2 ⟨η, hη, h⟩
  rw [fibre_sum F hmon hsm.1 B hR ξ] at h1
  exact ENat.coe_ne_top _ h1

include hmon hsm in
lemma ordAff_eq_zero_of_not_root (B : L[X][X]) (hR : resultant F B ≠ 0) (ξ η : L) (h0 : evalAt F ξ η = 0)
    (hξ : ¬ (resultant F B).IsRoot ξ) : ordAff F B ξ η = 0 := by
  have hη : η ∈ (F.map (evalRingHom ξ)).roots.toFinset :=
    Multiset.mem_toFinset.2 ((mem_roots (hmon.map _).ne_zero).2 h0)
  have h := fibre_sum F hmon hsm.1 B hR ξ
  rw [rootMultiplicity_eq_zero hξ, Nat.cast_zero, Finset.sum_eq_zero_iff] at h
  exact h η hη

include hsh hmon hdeg hsep in
lemma ordInfP_ne_top (b : Fin n → L[X]) (hR : resultant F (bivOfVec b) ≠ 0) (u : L) (hu : (topF n F).IsRoot u) :
    ordInfDatum (infDatumP n F) b u ≠ ⊤ := by
  intro h
  have hu' : u ∈ (topF n F).roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hsep.ne_zero).2 hu)
  have h1 := WithTop.sum_eq_top.2 ⟨u, hu', h⟩
  rw [inf_sum n F hsh hmon hdeg hsep b hR] at h1
  exact WithTop.coe_ne_top h1

include hsh hmon hdeg hsm hsep in
lemma ordP_ne_top (b : Fin n → L[X]) (hR : resultant F (bivOfVec b) ≠ 0) (P : PtK3 L) (hP : onCurveP n F P) :
    ordP n F b P ≠ ⊤ := by
  rcases P with ⟨ξ, η⟩ | u
  · show Risch.G5.ofENat _ ≠ ⊤
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ordAff_ne_top n F hmon hsm _ hR ξ η hP)
    rw [← hm]; exact WithTop.coe_ne_top
  · exact ordInfP_ne_top n F hsh hmon hdeg hsep b hR u hP

lemma resultant_cstK (hn : 1 ≤ n) (q : L[X]) (hq : q ≠ 0) :
    resultant F (bivOfVec (Risch.G5.cstK n q)) ≠ 0 := by
  rw [bivOfVec_cstK n hn q, show resultant F (Polynomial.C q) = resultant F (Polynomial.C q) F.natDegree 0 by
    rw [natDegree_C], resultant_C_zero_right]
  exact pow_ne_zero _ hq

end Facts

/-- The affine points of `F` over the roots of `R`. -/
noncomputable def affPts (F : L[X][X]) (R : L[X]) : Finset (PtK3 L) :=
  R.roots.toFinset.biUnion fun ξ => (F.map (evalRingHom ξ)).roots.toFinset.image fun η => .inl (ξ, η)

lemma mem_affPts (F : L[X][X]) (hmon : F.Monic) (R : L[X]) (hR : R ≠ 0) (ξ η : L) (h0 : evalAt F ξ η = 0)
    (hξ : R.IsRoot ξ) : (.inl (ξ, η) : PtK3 L) ∈ affPts F R :=
  Finset.mem_biUnion.2 ⟨ξ, Multiset.mem_toFinset.2 ((mem_roots hR).2 hξ),
    Finset.mem_image.2 ⟨η, Multiset.mem_toFinset.2 ((mem_roots (hmon.map _).ne_zero).2 h0), rfl⟩⟩

/-- **Orders at least `D`, with `deg D = 0`, give `D = div(b/q)` on P.** -/
theorem prinP_of_ge (n : ℕ) (hn : 1 ≤ n) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hmon : F.Monic) (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)
    (D : PtK3 L →₀ ℤ) (b : Fin n → L[X]) (q : L[X]) (hq : q ≠ 0) (hb : resultant F (bivOfVec b) ≠ 0)
    (hDc : ∀ P, D P ≠ 0 → onCurveP n F P) (hdeg0 : degK3 D = 0)
    (hge : ∀ P, onCurveP n F P →
      ordP n F (Risch.G5.cstK n q) P + ((D P : ℤ) : WithTop ℤ) ≤ ordP n F b P) :
    PrinP n F D b q := by
  classical
  have hq' := resultant_cstK n F hn q hq
  set Rb := resultant F (bivOfVec b)
  set Rq := resultant F (bivOfVec (Risch.G5.cstK n q))
  set I : Finset (PtK3 L) := (topF n F).roots.toFinset.image Sum.inr
  set T : Finset (PtK3 L) := affPts F Rb ∪ affPts F Rq ∪ D.support ∪ I with hT
  have hAb : ∀ ξ η, evalAt F ξ η = 0 → Rb.IsRoot ξ → (.inl (ξ, η) : PtK3 L) ∈ T := fun ξ η h0 hξ => by
    simp only [hT, Finset.mem_union]; left; left; left; exact mem_affPts F hmon Rb hb ξ η h0 hξ
  have hAq : ∀ ξ η, evalAt F ξ η = 0 → Rq.IsRoot ξ → (.inl (ξ, η) : PtK3 L) ∈ T := fun ξ η h0 hξ => by
    simp only [hT, Finset.mem_union]; left; left; right; exact mem_affPts F hmon Rq hq' ξ η h0 hξ
  have hI : ∀ u, (topF n F).IsRoot u → (.inr u : PtK3 L) ∈ T := fun u hu => by
    simp only [hT, Finset.mem_union]; right
    exact Finset.mem_image.2 ⟨u, Multiset.mem_toFinset.2 ((mem_roots hsep.ne_zero).2 hu), rfl⟩
  have hsb := sum_ordP_zero n F hsh hmon hdeg hsm hsep b hb T hAb hI
  have hsq := sum_ordP_zero n F hsh hmon hdeg hsm hsep _ hq' T hAq hI
  have hsD : ∑ P ∈ T, (if onCurveP n F P then D P else 0) = 0 := by
    have h1 : ∀ P, (if onCurveP n F P then D P else 0) = D P := by
      intro P
      split_ifs with h
      · rfl
      · by_contra h0; exact h (hDc P (Ne.symm h0))
    rw [Finset.sum_congr rfl fun P _ => h1 P]
    have h2 : ∑ P ∈ T, D P = ∑ P ∈ D.support, D P :=
      (Finset.sum_subset (fun P hP => by simp [hT, hP])
        (fun P _ hP => Finsupp.notMem_support_iff.1 hP)).symm
    rw [h2]
    exact hdeg0
  have hfin : ∀ c : Fin n → L[X], resultant F (bivOfVec c) ≠ 0 → ∀ P, onCurveP n F P →
      ordP n F c P = (((ordP n F c P).untopD 0 : ℤ) : WithTop ℤ) := by
    intro c hc P hP
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (ordP_ne_top n F hsh hmon hdeg hsm hsep c hc P hP)
    rw [← hz]; rfl
  set δ : PtK3 L → ℤ := fun P =>
    if onCurveP n F P then (ordP n F b P).untopD 0 - (ordP n F (Risch.G5.cstK n q) P).untopD 0 - D P else 0
    with hδ
  have hδ0 : ∀ P, 0 ≤ δ P := by
    intro P
    simp only [hδ]
    split_ifs with hP
    · have h := hge P hP
      rw [hfin _ hq' P hP, hfin _ hb P hP, ← WithTop.coe_add] at h
      have := WithTop.coe_le_coe.1 h
      omega
    · exact le_refl 0
  have hδsum : ∑ P ∈ T, δ P = 0 := by
    have : ∀ P, δ P = (if onCurveP n F P then (ordP n F b P).untopD 0 else 0) -
        (if onCurveP n F P then (ordP n F (Risch.G5.cstK n q) P).untopD 0 else 0) -
        (if onCurveP n F P then D P else 0) := by
      intro P; simp only [hδ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun P _ => this P, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsb, hsq, hsD]
    ring
  have hδT : ∀ P ∈ T, δ P = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => hδ0 P).1 hδsum
  refine ⟨hq, hDc, fun P hP => ?_⟩
  by_cases hPT : P ∈ T
  · have h := hδT P hPT
    simp only [hδ, if_pos hP] at h
    rw [hfin _ hb P hP, hfin _ hq' P hP, ← WithTop.coe_add]
    congr 1
    omega
  · rcases P with ⟨ξ, η⟩ | u
    · have h0 : evalAt F ξ η = 0 := hP
      have hb0 := ordAff_eq_zero_of_not_root n F hmon hsm _ hb ξ η h0 fun h => hPT (hAb ξ η h0 h)
      have hq0 := ordAff_eq_zero_of_not_root n F hmon hsm _ hq' ξ η h0 fun h => hPT (hAq ξ η h0 h)
      have hD0 : D (.inl (ξ, η)) = 0 := by
        by_contra h0'; exact hPT (by simp [hT, Finsupp.mem_support_iff.2 h0'])
      show Risch.G5.ofENat (ordAff F _ ξ η) = Risch.G5.ofENat (ordAff F _ ξ η) + _
      rw [hb0, hq0, hD0]
      rfl
    · exact absurd (hI u hP) hPT

end Risch.AlgC.M4.P6
