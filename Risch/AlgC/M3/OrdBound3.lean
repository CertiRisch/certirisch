import Risch.AlgC.M3.RiemFrob3
import Risch.AlgC.M3.RiemCore3
import Risch.AlgC.M3.NonTors3a
import Risch.AlgC.M3.SumInf3
import Risch.AlgC.M3.LiftDiv3
import Risch.AlgC.M1.OrdBound

/-!
# ADR 0060 stage S5b1: the order bound on K1 (`ordFuel3` v2, §11u (A))

Every Frobenius-stable degree-0 divisor on `PtK3` with algebraic support has a positive multiple
`N ≤ ordFuel3 p n d` that is principal (`ordFuel3_bound`). G5's `torsion_of_frob_count` on `PtK3`, with the base
divisor `t·A∞` (`A∞` the sum of the `r` distinct points at infinity, `1 ≤ r ≤ g ≤ n`, `t = ⌈g'/r⌉`): `D_N = N·D + t·A∞`
has degree `t·r ≥ g'`, so Riemann's inequality on K1 (`riemann_core3`) gives `b_N ≠ 0` in `q_N·L(D_N)`, and
`E_N = div(b_N/q_N) + D_N` is effective of degree `t·r < g' + n`. Two `E_N` coincide and `prinK3_sub` makes the
difference principal. The count (`card_codeD3`): the affine part is milestone 1's `CodeD` encoding (Frobenius-stable,
read through `decode`), and the `≤ n` multiplicities at infinity are counted freely, each `≤ t·r`; so no Frobenius
equivariance at infinity is needed.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial IntermediateField Risch.G5

section Frob

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p]

lemma frobPt3_iterate_inr (i : ℕ) (u : K) : (frobPt3 p)^[i] (.inr u : PtK3 K) = .inr (u ^ p ^ i) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, show frobPt3 p (.inr u : PtK3 K) = .inr (frobenius K p u) from rfl, ih,
      frobenius_def, ← pow_mul, pow_succ', mul_comm]

lemma iterate_frob3_stable {α : Type*} (D : PtK3 K → α) (hD : ∀ P, D (frobPt3 p P) = D P) (i : ℕ)
    (P : PtK3 K) : D ((frobPt3 p)^[i] P) = D P := by
  induction i generalizing P with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, hD]

/-- **A Frobenius-stable divisor on `PtK3` with algebraic support is defined over `𝔽_p`** (`RatK3`). -/
lemma ratK3_of_frob (D : PtK3 K →₀ ℤ) (hD : ∀ P, D (frobPt3 p P) = D P)
    (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η)
    (halgI : ∀ u, D (.inr u) ≠ 0 → IsIntegral (ZMod p) u) : RatK3 (ZMod p) D := by
  classical
  refine ⟨?_, ?_⟩
  · let D' : PtK K →₀ ℤ := Finsupp.comapDomain (fun P : PtK K => P.elim (.inr 0) Sum.inl)
      D (fun P _ Q _ h => by rcases P with _ | x <;> rcases Q with _ | y <;> simp_all)
    have hD' : ∀ ξ η, D' (some (ξ, η)) = D (.inl (ξ, η)) := fun ξ η => rfl
    have hfr : ∀ P, D' (frobPt p P) = D' P := by
      rintro (_ | ⟨ξ, η⟩)
      · rfl
      · exact hD (.inl (ξ, η))
    intro ξ η σ
    have h := ratK_of_frob p D' hfr (fun ξ η h => halg ξ η (by rwa [hD'] at h)) ξ η σ
    rwa [hD', hD'] at h
  · intro u σ
    by_cases hu : IsIntegral (ZMod p) u
    · have hS : ({u, u} : Set K) = {u} := Set.pair_eq_singleton u
      let σ' : adjoin (ZMod p) ({u, u} : Set K) →ₐ[ZMod p] K :=
        σ.comp (IntermediateField.equivOfEq (congrArg (adjoin (ZMod p)) hS)).toAlgHom
      obtain ⟨i, hi⟩ := exists_pow_of_algHom p u u hu hu σ'
      have h1 := hi ⟨u, subset_adjoin _ _ (by simp)⟩
      have h2 : σ' ⟨u, subset_adjoin _ _ (by simp)⟩ = σ ⟨u, subset_adjoin _ _ (by simp)⟩ := rfl
      rw [← h2, h1, ← frobPt3_iterate_inr]
      exact iterate_frob3_stable p D hD i _
    · have h0 : D (.inr u) = 0 := by by_contra h; exact hu (halgI u h)
      rw [h0]
      by_contra h
      apply hu
      have h1 := halgI _ h
      have hv : Function.Injective σ := σ.injective
      have e1 := (isIntegral_algHom_iff σ hv).1 h1
      have hval : Function.Injective ((adjoin (ZMod p) ({u} : Set K)).val) := Subtype.val_injective
      exact (isIntegral_algHom_iff _ hval).2 e1

end Frob

section Main

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

/-- The points at infinity of `yⁿ = F̄` over `K`. -/
noncomputable def rtInf (n : ℕ) (F : (ZMod p)[X]) : Finset K :=
  (infDatumK1 n (F.map (algebraMap (ZMod p) K))).R.roots.toFinset

/-- `A∞`: the sum of the points at infinity. -/
noncomputable def aInf (n : ℕ) (F : (ZMod p)[X]) : PtK3 K →₀ ℤ :=
  ∑ u ∈ rtInf (K := K) p n F, Finsupp.single (.inr u) 1

lemma mem_rtInf (n : ℕ) (hn : 0 < n) (F : (ZMod p)[X]) (u : K) :
    u ∈ rtInf (K := K) p n F ↔ onCurveK3 n (F.map (algebraMap (ZMod p) K)) (.inr u) := by
  rw [rtInf, Multiset.mem_toFinset, mem_roots (infR_ne_zero n hn _)]
  exact Iff.rfl

open Classical in
lemma aInf_apply (n : ℕ) (F : (ZMod p)[X]) (P : PtK3 K) :
    aInf (K := K) p n F P = if ∃ u ∈ rtInf (K := K) p n F, P = .inr u then 1 else 0 := by
  rw [aInf, Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨u, hu, rfl⟩ := h
    rw [Finset.sum_eq_single u (fun v _ hv => by simp [hv]) (fun h' => absurd hu h')]
    simp
  · refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finsupp.single_apply]
    split_ifs with h'
    · exact absurd ⟨v, hv, h'.symm⟩ h
    · rfl

lemma degK3_aInf (n : ℕ) (F : (ZMod p)[X]) : degK3 (aInf (K := K) p n F) = (rtInf (K := K) p n F).card := by
  classical
  rw [degK3, aInf, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

lemma infR_eq_map (n : ℕ) (F : (ZMod p)[X]) :
    (infDatumK1 n (F.map (algebraMap (ZMod p) K))).R =
      (X ^ Nat.gcd n F.natDegree - C F.leadingCoeff).map (algebraMap (ZMod p) K) := by
  show X ^ _ - C _ = _
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, natDegree_map,
    leadingCoeff_map_of_injective (algebraMap (ZMod p) K).injective]

lemma mem_rtInf_frob (n : ℕ) (hn : 0 < n) (F : (ZMod p)[X]) (v : K) :
    frobenius K p v ∈ rtInf (K := K) p n F ↔ v ∈ rtInf (K := K) p n F := by
  rw [mem_rtInf p n hn, mem_rtInf p n hn]
  show (infDatumK1 _ _).R.IsRoot (frobenius K p v) ↔ (infDatumK1 _ _).R.IsRoot v
  rw [IsRoot.def, IsRoot.def, infR_eq_map, eval_frob_of_fixed p _ (map_frobenius_zmod p _)]
  exact ⟨fun h => (frobenius_inj K p) (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

lemma aInf_frob (n : ℕ) (hn : 0 < n) (F : (ZMod p)[X]) (P : PtK3 K) :
    aInf (K := K) p n F (frobPt3 p P) = aInf (K := K) p n F P := by
  classical
  rw [aInf_apply, aInf_apply]
  rcases P with ⟨ξ, η⟩ | u
  · simp [frobPt3]
  · simp only [show frobPt3 p (.inr u : PtK3 K) = .inr (frobenius K p u) from rfl, Sum.inr.injEq,
      exists_eq_right', mem_rtInf_frob p n hn]

lemma rtInf_card_pos (n : ℕ) (hn : 0 < n) (F : (ZMod p)[X]) : 0 < (rtInf (K := K) p n F).card := by
  have hg0 : 0 < Nat.gcd n (F.map (algebraMap (ZMod p) K)).natDegree := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (F.map (algebraMap (ZMod p) K)).leadingCoeff hg0
  refine Finset.card_pos.2 ⟨u, (mem_rtInf p n hn F u).2 ?_⟩
  show (X ^ _ - C _ : K[X]).IsRoot u
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, hu, sub_self]

lemma rtInf_card_le (n : ℕ) (hn : 0 < n) (F : (ZMod p)[X]) : (rtInf (K := K) p n F).card ≤ n := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  show (X ^ _ - C _ : K[X]).natDegree ≤ n
  rw [natDegree_X_pow_sub_C]
  exact Nat.gcd_le_left _ hn

open Classical in
/-- **G5's `torsion_of_frob_count` on `PtK3`** (base divisor `t·A∞`): for any family `S d` containing every effective
divisor of degree `d` on the curve that is Frobenius-stable at affine points, some `N ∈ [1, |S d|]` makes `N·D`
principal, for a `d < g' + n`. -/
theorem torsion_of_frob_count3 (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : (ZMod p)[X])
    (hF : (F.map (algebraMap (ZMod p) K)).Separable) (hd1 : 1 ≤ F.natDegree)
    (D : PtK3 K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK3 n (F.map (algebraMap (ZMod p) K)) P)
    (hdeg : degK3 D = 0) (hfrob : ∀ P, D (frobPt3 p P) = D P)
    (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η)
    (S : ℕ → Finset (PtK3 K → ℤ))
    (hS : ∀ (d : ℕ) (E : PtK3 K → ℤ), d < kumGenus n F.natDegree + n → (∀ P, 0 ≤ E P) →
      (∀ ξ η, E (.inl (frobenius K p ξ, frobenius K p η)) = E (.inl (ξ, η))) →
      (∀ P, E P ≠ 0 → onCurveK3 n (F.map (algebraMap (ZMod p) K)) P) →
      (∃ T : Finset (PtK3 K), (∀ P, E P ≠ 0 → P ∈ T) ∧ ∑ P ∈ T, E P = d) → E ∈ S d) :
    ∃ N d : ℕ, d < kumGenus n F.natDegree + n ∧ 1 ≤ N ∧ N ≤ (S d).card ∧
      LinEqK3 n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
  have hn0 : 0 < n := by omega
  set FK := F.map (algebraMap (ZMod p) K) with hFKdef
  have hFK0 : FK ≠ 0 := fun h => by rw [h] at hF; exact not_separable_zero hF
  have hdK : FK.natDegree = F.natDegree := natDegree_map _
  -- a simple root of `F̄`
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root FK (by rw [degree_eq_natDegree hFK0]; exact_mod_cast (by omega))
  have hda : X - C a ∣ FK := dvd_iff_isRoot.2 ha
  have hda2 : ¬ (X - C a) ^ 2 ∣ FK := by
    intro h2; rw [sq] at h2; exact not_isUnit_X_sub_C a (hF.squarefree _ h2)
  set g' := kumGenus n F.natDegree with hg'
  set RT := rtInf (K := K) p n F with hRT
  set r := RT.card with hr
  have hr0 : 0 < r := rtInf_card_pos p n hn0 F
  have hrn : r ≤ n := rtInf_card_le p n hn0 F
  set t := (g' + r - 1) / r with ht
  have htr1 : g' ≤ t * r := by
    rw [ht, mul_comm]
    have h1 := Nat.div_add_mod (g' + r - 1) r
    have h2 := Nat.mod_lt (g' + r - 1) hr0
    generalize r * ((g' + r - 1) / r) = X at h1 ⊢
    omega
  have htr2 : t * r < g' + n := by
    have := Nat.div_mul_le_self (g' + r - 1) r
    rw [ht]; omega
  -- `D_N = N·D + t·A∞`
  let DN : ℕ → (PtK3 K →₀ ℤ) := fun N => N • D + (t : ℤ) • aInf (K := K) p n F
  have hDN : ∀ N P, DN N P = N * D P + t * aInf (K := K) p n F P := fun N P => by
    simp [DN, nsmul_eq_mul]
  have hDN_aff : ∀ N ξ η, DN N (.inl (ξ, η)) = N * D (.inl (ξ, η)) := fun N ξ η => by
    rw [hDN, aInf_apply, if_neg (by rintro ⟨u, -, h⟩; cases h)]; ring
  have hDN_frob : ∀ N P, DN N (frobPt3 p P) = DN N P := fun N P => by
    rw [hDN, hDN, hfrob, aInf_frob p n hn0]
  have hDN_curve : ∀ N P, DN N P ≠ 0 → onCurveK3 n FK P := by
    intro N P h
    by_cases hD : D P = 0
    · rw [hDN, hD, mul_zero, zero_add, aInf_apply] at h
      split_ifs at h with hu
      · obtain ⟨u, hu, rfl⟩ := hu; exact (mem_rtInf p n hn0 F u).1 hu
      · simp at h
    · exact hDc P hD
  have hDN_deg : ∀ N, degK3 (DN N) = t * r := by
    intro N
    have hadd : ∀ A B : PtK3 K →₀ ℤ, degK3 (A + B) = degK3 A + degK3 B := fun A B =>
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hsm : ∀ (c : ℤ) (A : PtK3 K →₀ ℤ), degK3 (c • A) = c * degK3 A := fun c A => by
      rw [degK3, degK3, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp
    have hns : degK3 (N • D) = N * degK3 D := by
      rw [degK3, degK3, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp
    simp only [DN]
    rw [hadd, hns, hsm, hdeg, degK3_aInf]
    push_cast; ring
  have hDN_rat : ∀ N, RatK3 (ZMod p) (DN N) := by
    intro N
    refine ratK3_of_frob p (DN N) (hDN_frob N) (fun ξ η h => halg ξ η ?_) (fun u h => ?_)
    · intro h0; apply h; rw [hDN_aff, h0, mul_zero]
    · have hon := hDN_curve N _ h
      have hR : (infDatumK1 n FK).R.IsRoot u := hon
      rw [infR_eq_map, IsRoot.def, eval_map, ← aeval_def] at hR
      exact ⟨_, monic_X_pow_sub_C _ (Nat.gcd_pos_of_pos_left _ hn0).ne', hR⟩
  -- the denominators and `b_N ≠ 0` in `q_N·L(D_N)` (Riemann over `𝔽_p`)
  have hpole := fun N => exists_clear_poles3 (k := ZMod p) n hn0 F (DN N) (fun ξ η h => (halg ξ η (by
    intro h0; apply h; rw [hDN_aff, h0, mul_zero])).1)
  choose q hq0 hqpole using hpole
  have hb : ∀ N, ∃ b : Fin n → (ZMod p)[X], b ≠ 0 ∧ b ∈ LKq3 (K := K) (ZMod p) n F (q N) (DN N) := by
    intro N
    obtain ⟨r', v, hv, hmem, hr'⟩ := Risch.G5.riemann_core3 n hn hnK F hF (DN N) (hDN_rat N)
      (hDN_curve N) (q N) (hq0 N) (fun ξ η _ => hqpole N ξ η)
    rw [hDN_deg N] at hr'
    have hr1 : 1 ≤ r' := by
      have : ((t * r : ℕ) : ℤ) ≥ (g' : ℤ) := by exact_mod_cast htr1
      push_cast at this hr'
      omega
    exact ⟨v ⟨0, hr1⟩, hv.ne_zero _, hmem _⟩
  choose b hb0 hbL using hb
  -- over `K`
  let bK : ℕ → Fin n → K[X] := fun N j => (b N j).map (algebraMap (ZMod p) K)
  let qK : ℕ → K[X] := fun N => (q N).map (algebraMap (ZMod p) K)
  have hqK0 : ∀ N, qK N ≠ 0 := fun N =>
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) K).injective).2 (hq0 N)
  have hbK0 : ∀ N, bK N ≠ 0 := by
    intro N h0
    apply hb0 N
    funext j
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).1 (congrFun h0 j)
  have hNb : ∀ N, nrmK n FK (bK N) ≠ 0 := fun N => nrmK_ne_zero n (by omega) FK a hda hda2 (bK N) (hbK0 N)
  have hNq : ∀ N, nrmK n FK (cstK n (qK N)) ≠ 0 := fun N => by
    rw [cstK_eq_polyB, nrmK_polyB]; exact pow_ne_zero _ (hqK0 N)
  have hcq : ∀ N, cstK n (qK N) = fun j => (cstK n (q N) j).map (algebraMap (ZMod p) K) :=
    fun N => cstK_map n (q N)
  have hfin : ∀ (v : Fin n → K[X]), nrmK n FK v ≠ 0 → ∀ P, onCurveK3 n FK P → ordK3 n FK v P ≠ ⊤ :=
    fun v hv P hP => ordK3_ne_top n hn hnK FK hFK0 v hv P hP
  -- `E_N = div(b_N/q_N) + D_N`
  let oZ : (Fin n → K[X]) → PtK3 K → ℤ := fun v P => (ordK3 n FK v P).untopD 0
  have hoZ : ∀ v, nrmK n FK v ≠ 0 → ∀ P, onCurveK3 n FK P → ordK3 n FK v P = ((oZ v P : ℤ) : WithTop ℤ) := by
    intro v hv P hP
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (hfin v hv P hP)
    simp only [oZ, ← hz, WithTop.untopD_coe]
  let E : ℕ → PtK3 K → ℤ := fun N P =>
    if onCurveK3 n FK P then oZ (bK N) P - oZ (cstK n (qK N)) P + DN N P else 0
  have hE0 : ∀ N P, 0 ≤ E N P := by
    intro N P
    simp only [E]
    split_ifs with hP
    · have h := hbL N P hP
      rw [show (fun i => (b N i).map (algebraMap (ZMod p) K)) = bK N from rfl, ← hFKdef] at h
      rw [show (cstK n ((q N).map (algebraMap (ZMod p) K))) = cstK n (qK N) from rfl,
        hoZ _ (hNq N) P hP, hoZ _ (hNb N) P hP, ← WithTop.coe_add] at h
      have := WithTop.coe_le_coe.1 h
      omega
    · exact le_refl 0
  have hEf : ∀ N ξ η, E N (.inl (frobenius K p ξ, frobenius K p η)) = E N (.inl (ξ, η)) := by
    intro N ξ η
    have hcf : onCurveK3 n FK (.inl (frobenius K p ξ, frobenius K p η)) ↔ onCurveK3 n FK (.inl (ξ, η)) :=
      onCurve_frob p n F (some (ξ, η))
    have h1 : oZ (bK N) (.inl (frobenius K p ξ, frobenius K p η)) = oZ (bK N) (.inl (ξ, η)) := by
      simp only [oZ]; exact congrArg (·.untopD 0) (ordK_frob p n hnK F (b N) (some (ξ, η)))
    have h2 : oZ (cstK n (qK N)) (.inl (frobenius K p ξ, frobenius K p η)) = oZ (cstK n (qK N)) (.inl (ξ, η)) := by
      simp only [oZ]; rw [hcq N]; exact congrArg (·.untopD 0) (ordK_frob p n hnK F (cstK n (q N)) (some (ξ, η)))
    have h3 : DN N (.inl (frobenius K p ξ, frobenius K p η)) = DN N (.inl (ξ, η)) :=
      hDN_frob N (.inl (ξ, η))
    simp only [E]
    by_cases hP : onCurveK3 n FK (.inl (ξ, η))
    · rw [if_pos (hcf.2 hP), if_pos hP, h1, h2, h3]
    · rw [if_neg (fun h => hP (hcf.1 h)), if_neg hP]
  -- the finite set carrying `E_N`
  let emb : PtK K → PtK3 K := fun P => P.elim (.inr 0) Sum.inl
  let T : ℕ → Finset (PtK3 K) := fun N =>
    (fibOver n FK (nrmK n FK (bK N))).image emb ∪ (fibOver n FK (nrmK n FK (cstK n (qK N)))).image emb ∪
      (DN N).support ∪ RT.image Sum.inr
  have hTaff : ∀ N (v : Fin n → K[X]), nrmK n FK v ≠ 0 → (fibOver n FK (nrmK n FK v)).image emb ⊆ T N →
      ∀ ξ η : K, η ^ n = FK.eval ξ → (nrmK n FK v).eval ξ = 0 → (.inl (ξ, η) : PtK3 K) ∈ T N := by
    intro N v hv hsub ξ η hon h0
    exact hsub (Finset.mem_image.2 ⟨some (ξ, η), (mem_fibOver n hn0 FK _ hv _).2 ⟨ξ, η, rfl, hon, h0⟩, rfl⟩)
  have hTinf : ∀ N u, (infDatumK1 n FK).R.IsRoot u → (.inr u : PtK3 K) ∈ T N := by
    intro N u hu
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, (mem_rtInf p n hn0 F u).2 hu, rfl⟩)
  have hsubb : ∀ N, (fibOver n FK (nrmK n FK (bK N))).image emb ⊆ T N := fun N P hP => by
    simp only [T, Finset.mem_union]; tauto
  have hsubq : ∀ N, (fibOver n FK (nrmK n FK (cstK n (qK N)))).image emb ⊆ T N := fun N P hP => by
    simp only [T, Finset.mem_union]; tauto
  have hT : ∀ N P, E N P ≠ 0 → P ∈ T N := by
    intro N P hne
    by_contra hPT
    apply hne
    simp only [E]
    split_ifs with hP
    · rcases P with ⟨ξ, η⟩ | u
      · have hnot : ∀ v : Fin n → K[X], nrmK n FK v ≠ 0 → (fibOver n FK (nrmK n FK v)).image emb ⊆ T N →
            oZ v (.inl (ξ, η)) = 0 := by
          intro v hv hsub
          have hξ : (nrmK n FK v).eval ξ ≠ 0 := fun h0 => hPT (hTaff N v hv hsub ξ η hP h0)
          simp only [oZ]
          rw [show ordK3 n FK v (.inl (ξ, η)) = ordK n FK v (some (ξ, η)) from rfl,
            ordK_eq_zero_of_not_root n hnK FK v hv ξ η hP hξ]
          rfl
        have hd : DN N (.inl (ξ, η)) = 0 := by
          by_contra h0
          exact hPT (by simp only [T, Finset.mem_union, Finsupp.mem_support_iff]; tauto)
        rw [hnot _ (hNb N) (hsubb N), hnot _ (hNq N) (hsubq N), hd]; rfl
      · exact absurd (hTinf N u hP) hPT
    · rfl
  -- `Σ_T E_N = t·r`
  have hEsum : ∀ N, ∑ P ∈ T N, E N P = ((t * r : ℕ) : ℤ) := by
    intro N
    have hsplit : ∀ P, E N P = (if onCurveK3 n FK P then oZ (bK N) P else 0) -
        (if onCurveK3 n FK P then oZ (cstK n (qK N)) P else 0) + DN N P := by
      intro P
      simp only [E]
      split_ifs with hP
      · rfl
      · have : DN N P = 0 := by by_contra h0; exact hP (hDN_curve N P h0)
        rw [this]; ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_ordK3_zero n hn hnK FK hFK0 _ (hNb N) (T N) (hTaff N _ (hNb N) (hsubb N)) (hTinf N),
      sum_ordK3_zero n hn hnK FK hFK0 _ (hNq N) (T N) (hTaff N _ (hNq N) (hsubq N)) (hTinf N)]
    have h4 : ∑ P ∈ T N, DN N P = degK3 (DN N) := by
      rw [degK3, Finsupp.sum]
      exact (Finset.sum_subset (fun P hP => by simp only [T, Finset.mem_union]; tauto) fun P _ hP =>
        Finsupp.notMem_support_iff.1 hP).symm
    rw [h4, hDN_deg]
    push_cast; ring
  -- the principal relation `div(b_N/q_N) = E_N − D_N`
  let EF : ℕ → (PtK3 K →₀ ℤ) := fun N => Finsupp.onFinset (T N) (E N) (fun P h => hT N P h)
  have hprin : ∀ N, PrinK3 n FK (EF N - DN N) (bK N) (qK N) := by
    intro N
    refine ⟨hqK0 N, fun P hP => ?_, fun P hP => ?_⟩
    · by_contra hc
      apply hP
      have h1 : E N P = 0 := by simp only [E, if_neg hc]
      have h2 : DN N P = 0 := by by_contra h0; exact hc (hDN_curve N P h0)
      simp [EF, h1, h2]
    · rw [hoZ _ (hNb N) P hP, hoZ _ (hNq N) P hP, ← WithTop.coe_add]
      congr 1
      simp only [EF, Finsupp.coe_sub, Pi.sub_apply, Finsupp.onFinset_apply, E, if_pos hP]
      ring
  -- the pigeonhole
  have hmem : ∀ N, E N ∈ S (t * r) := fun N =>
    hS (t * r) (E N) htr2 (hE0 N) (hEf N) (fun P h => by
      by_contra hc; apply h; simp only [E, if_neg hc]) ⟨T N, hT N, hEsum N⟩
  obtain ⟨N, hN, M, hM, hNM, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((S (t * r)).card + 1)) (t := S (t * r)) (f := E) (by simp) (fun N _ => hmem N)
  rw [Finset.mem_range] at hN hM
  have key : ∀ N M, M < N → E N = E M → LinEqK3 n FK ((N - M) • D) 0 := by
    intro N M hlt hEeq
    obtain ⟨b', q', hp'⟩ := prinK3_sub n hn hnK FK hFK0 a hda hda2 (hprin M) (hprin N)
    refine ⟨b', q', ?_⟩
    have hEF : EF N = EF M := by
      ext P; simp only [EF, Finsupp.onFinset_apply, hEeq]
    have : (N - M) • D - 0 = (EF M - DN M) - (EF N - DN N) := by
      rw [hEF, sub_zero]
      ext P
      simp only [DN, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
      push_cast [Nat.cast_sub hlt.le]
      simp only [Pi.mul_apply, Pi.natCast_apply]
      ring
    rw [this]; exact hp'
  rcases lt_or_gt_of_ne hNM with h | h
  · exact ⟨M - N, t * r, htr2, by omega, by omega, key M N h hf.symm⟩
  · exact ⟨N - M, t * r, htr2, by omega, by omega, key N M h hf⟩

/-! ### The count -/

open Classical in
/-- The divisor a code names on `PtK3`: milestone 1's `decode` at affine points, and the listed multiplicities at the
points at infinity. -/
noncomputable def decode3 (n : ℕ) (F : (ZMod p)[X]) (d : ℕ)
    (x : Risch.AlgC.M1.CodeD p n d × (rtInf (K := K) p n F → Fin (d + 1))) : PtK3 K → ℤ
  | .inl a => Risch.AlgC.M1.decode (K := K) p n F d x.1 (some a)
  | .inr u => if h : u ∈ rtInf (K := K) p n F then ((x.2 ⟨u, h⟩ : ℕ) : ℤ) else 0

open Classical in
/-- The counting family. -/
noncomputable def codes3 (n : ℕ) (F : (ZMod p)[X]) (d : ℕ) : Finset (PtK3 K → ℤ) :=
  Finset.univ.image (decode3 (K := K) p n F d)

lemma card_codes3 (n : ℕ) (hn : 0 < n) (F : (ZMod p)[X]) (d : ℕ) :
    (codes3 (K := K) p n F d).card ≤ (p * n + 1) ^ d * (d + 1) ^ n := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Risch.AlgC.M1.card_codeD]
  refine Nat.mul_le_mul (Risch.AlgC.M1.sum_pow_le_succ_pow _ _) ?_
  rw [Fintype.card_coe]
  exact Nat.pow_le_pow_right (by omega) (rtInf_card_le p n hn F)

open Classical in
lemma mem_codes3 (n : ℕ) (hn : 2 ≤ n) (F : (ZMod p)[X]) (d : ℕ) (E : PtK3 K → ℤ) (hE0 : ∀ P, 0 ≤ E P)
    (hEf : ∀ ξ η, E (.inl (frobenius K p ξ, frobenius K p η)) = E (.inl (ξ, η)))
    (hEc : ∀ P, E P ≠ 0 → onCurveK3 n (F.map (algebraMap (ZMod p) K)) P)
    (T : Finset (PtK3 K)) (hT : ∀ P, E P ≠ 0 → P ∈ T) (hsum : ∑ P ∈ T, E P = d) :
    E ∈ codes3 (K := K) p n F d := by
  have hn0 : 0 < n := by omega
  set RT := rtInf (K := K) p n F
  -- the affine part, with the points at infinity's total at `∞`
  let E' : PtK K → ℤ := fun P => P.elim (∑ u ∈ RT, E (.inr u)) fun a => E (.inl a)
  let TA : Finset (K × K) := T.preimage Sum.inl (fun _ _ _ _ h => Sum.inl_injective h)
  let T' : Finset (PtK K) := insert none (TA.image some)
  have hinr : ∀ u, E (.inr u) ≠ 0 → u ∈ RT := fun u h => (mem_rtInf p n hn0 F u).2 (hEc _ h)
  have hsupp : ∀ A B : Finset (PtK3 K), (∀ P, E P ≠ 0 → P ∈ A) → (∀ P, E P ≠ 0 → P ∈ B) →
      ∑ P ∈ A, E P = ∑ P ∈ B, E P := by
    intro A B hA hB
    have e1 := Finset.sum_subset (f := E) (Finset.subset_union_left : A ⊆ A ∪ B) fun P _ hP => by
      by_contra h; exact hP (hA P h)
    have e2 := Finset.sum_subset (f := E) (Finset.subset_union_right : B ⊆ A ∪ B) fun P _ hP => by
      by_contra h; exact hP (hB P h)
    rw [e1, e2]
  have hsplit : ∑ P ∈ T, E P = ∑ a ∈ TA, E (.inl a) + ∑ u ∈ RT, E (.inr u) := by
    rw [hsupp T (TA.image Sum.inl ∪ RT.image Sum.inr) hT (fun P h => by
        rcases P with a | u
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, by simpa [TA] using hT _ h, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, hinr u h, rfl⟩)),
      Finset.sum_union (Finset.disjoint_left.2 fun P h1 h2 => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨u, -, h⟩ := Finset.mem_image.1 h2
        cases h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
  have hdec := Risch.AlgC.M1.mem_image_decode (K := K) p n (by omega) F d E'
    (fun P => by
      rcases P with _ | a
      · exact Finset.sum_nonneg fun u _ => hE0 _
      · exact hE0 _)
    (fun P => by
      rcases P with _ | ⟨ξ, η⟩
      · rfl
      · exact hEf ξ η)
    (fun P h => by
      rcases P with _ | ⟨ξ, η⟩
      · trivial
      · exact hEc (.inl (ξ, η)) h)
    T' (fun P h => by
      rcases P with _ | a
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, by simpa [TA] using hT _ h, rfl⟩))
    (by
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h), ← hsum,
        hsplit]
      simp only [E', Option.elim]
      ring)
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hdec
  have hle : ∀ u, E (.inr u) ≤ d := by
    intro u
    by_cases h : E (.inr u) = 0
    · rw [h]; exact Nat.cast_nonneg _
    · rw [← hsum]
      exact Finset.single_le_sum (fun Q _ => hE0 Q) (hT _ h)
  let c : RT → Fin (d + 1) := fun u => ⟨(E (.inr u)).toNat, by
    have := hle u; have := hE0 (.inr (u : K)); omega⟩
  refine Finset.mem_image.2 ⟨(x, c), Finset.mem_univ _, funext fun P => ?_⟩
  rcases P with a | u
  · show Risch.AlgC.M1.decode p n F d x (some a) = E (.inl a)
    rw [hx]
    rfl
  · show (if h : u ∈ RT then ((c ⟨u, h⟩ : ℕ) : ℤ) else 0) = E (.inr u)
    split_ifs with h
    · simp only [c]; exact Int.toNat_of_nonneg (hE0 _)
    · by_contra h0; exact h (hinr u (Ne.symm h0))

/-- **The order bound on K1** (`ordFuel3` v2, §11u (A)). -/
theorem ordFuel3_bound (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : (ZMod p)[X])
    (hF : (F.map (algebraMap (ZMod p) K)).Separable) (hd1 : 1 ≤ F.natDegree)
    (D : PtK3 K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK3 n (F.map (algebraMap (ZMod p) K)) P)
    (hdeg : degK3 D = 0) (hfrob : ∀ P, D (frobPt3 p P) = D P)
    (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ ordFuel3 p n F.natDegree ∧
      LinEqK3 n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
  obtain ⟨N, d, hd, h1, h2, h3⟩ := torsion_of_frob_count3 p n hn hnK F hF hd1 D hDc hdeg hfrob halg
    (codes3 (K := K) p n F) (fun d E _ hE0 hEf hEc ⟨T, hT, hs⟩ => mem_codes3 p n hn F d E hE0 hEf hEc T hT hs)
  refine ⟨N, h1, ?_, h3⟩
  calc N ≤ _ := h2
    _ ≤ (p * n + 1) ^ d * (d + 1) ^ n := card_codes3 p n (by omega) F d
    _ ≤ (p * n + 1) ^ (kumGenus n F.natDegree + n) * (kumGenus n F.natDegree + n + 1) ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd.le) (Nat.pow_le_pow_left (by omega) _)
    _ = ordFuel3 p n F.natDegree := rfl

end Main

end Risch.AlgC.M3
