import Risch.AlgC.M4.P6.ClearP
import Risch.AlgC.M1.OrdBound

/-!
# ADR 0062 P6 (C, item (e)): the counting family on P

Milestone 1's `decode`/`mem_image_decode` with the fibre `F̄(ξ, ·)`'s roots in place of the `n`-th roots of `f(ξ)`
(`decodeP`, `mem_image_decodeP`), and milestone 3's `decode3`/`codes3`/`mem_codes3` with the `n` roots of
`F̄_n(1, ·)` at infinity (`codesP`, `card_codesP`, `mem_codesP`). Every effective Frobenius-stable divisor of degree `d`
on `C̄` is in `codesP d`, and `|codesP d| ≤ (p·n + 1)^d·(d + 1)^n`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M3 Risch.AlgC.M4

section Count

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

open Classical in
/-- The divisor a code names: `j·∞` plus, over the `i`-th root `ξ` of the `x`-norm (in a fixed
order), the `σ(i)`-th `n`-th root of `F(ξ)`. -/
noncomputable def decodeP (n : ℕ) (F : (ZMod p)[X][X]) (g : ℕ) (x : CodeD p n g) : PtK K → ℤ :=
  let rts := (((monicOf p x.2.1).map (algebraMap (ZMod p) K)).roots).toList
  let pts : List (PtK K) := List.ofFn fun i : Fin (g - x.1) =>
    some (rts.getD i 0,
      ((((F.map (mapRingHom (algebraMap (ZMod p) K))).map (evalRingHom (rts.getD i 0))).roots).toList).getD
        (x.2.2 i) 0)
  fun P => (if P = none then ((x.1 : ℕ) : ℤ) else 0) + (pts.count P : ℤ)

open Classical in
/-- Every effective Frobenius-stable divisor of degree `g` on `yⁿ = F` is the decoding of a code. -/
lemma mem_image_decodeP (n : ℕ) (F : (ZMod p)[X][X]) (hmon : F.Monic) (hdeg : F.natDegree = n) (g : ℕ)
    (E : PtK K → ℤ) (hE0 : ∀ P, 0 ≤ E P) (hEf : ∀ P, E (frobPt p P) = E P)
    (hEc : ∀ ξ η, E (some (ξ, η)) ≠ 0 → evalAt (F.map (mapRingHom (algebraMap (ZMod p) K))) ξ η = 0)
    (T : Finset (PtK K)) (hT : ∀ P, E P ≠ 0 → P ∈ T) (hsum : ∑ P ∈ T, E P = g) :
    E ∈ (Finset.univ : Finset (CodeD p n g)).image (decodeP (K := K) p n F g) := by
  classical
  set FK := F.map (mapRingHom (algebraMap (ZMod p) K)) with hFK
  have hFKm : ∀ ξ : K, (FK.map (evalRingHom ξ)).Monic := fun ξ => (hmon.map _).map _
  have hFKd : ∀ ξ : K, (FK.map (evalRingHom ξ)).natDegree = n := fun ξ => by
    rw [(hmon.map _).natDegree_map, hmon.natDegree_map, hdeg]
  -- the multiplicity at `∞`
  set j := (E none).toNat with hjdef
  have hjE : (j : ℤ) = E none := Int.toNat_of_nonneg (hE0 none)
  -- the affine part as a multiset
  let aff : PtK K → Multiset (K × K) := fun P => match P with
    | some xy => Multiset.replicate (E (some xy)).toNat xy
    | none => 0
  set M : Multiset (K × K) := ∑ P ∈ T, aff P with hMdef
  have hcount : ∀ xy, M.count xy = (E (some xy)).toNat := by
    intro xy
    rw [hMdef, Multiset.count_sum']
    by_cases hxy : some xy ∈ T
    · rw [Finset.sum_eq_single (some xy)]
      · simp [aff, Multiset.count_replicate]
      · intro P _ hP
        rcases P with _ | z
        · simp [aff]
        · simp only [aff, Multiset.count_replicate]
          rw [if_neg]
          intro h; exact hP (by rw [h])
      · intro h; exact absurd hxy h
    · have hE : E (some xy) = 0 := by by_contra h; exact hxy (hT _ h)
      rw [hE]
      refine Finset.sum_eq_zero fun P _ => ?_
      rcases P with _ | z
      · simp [aff]
      · simp only [aff, Multiset.count_replicate]
        split_ifs with h
        · rw [h, hE]; rfl
        · rfl
  -- its size
  have hcard : (Multiset.card M : ℤ) + j = g := by
    have hT' : ∀ P ∈ T, (Multiset.card (aff P) : ℤ) + (if P = none then E P else 0) = E P := by
      intro P _
      rcases P with _ | z
      · simp [aff]
      · simp only [aff, Multiset.card_replicate, reduceCtorEq, if_false, add_zero]
        exact Int.toNat_of_nonneg (hE0 _)
    have hj' : ∑ P ∈ T, (if P = none then E P else 0) = (j : ℤ) := by
      rw [Finset.sum_ite_eq' T none E, hjE]
      split_ifs with h
      · rfl
      · by_contra hne; exact h (hT _ (Ne.symm hne))
    rw [← hsum, ← Finset.sum_congr rfl hT', Finset.sum_add_distrib, hj', hMdef, Multiset.card_sum]
    push_cast
    rfl
  have hj : j ≤ g := by have := Multiset.card M; omega
  set m := g - j with hm
  have hMcard : Multiset.card M = m := by omega
  -- the `x`-norm
  set Xs := M.map Prod.fst with hXs
  set u : K[X] := (Xs.map fun ξ => X - C ξ).prod with hu
  have humon : u.Monic := monic_multiset_prod_of_monic _ _ fun ξ _ => monic_X_sub_C ξ
  have hudeg : u.natDegree = m := by
    rw [hu, natDegree_multiset_prod_X_sub_C_eq_card, hXs, Multiset.card_map, hMcard]
  have huroots : u.roots = Xs := roots_multiset_prod_X_sub_C Xs
  -- Frobenius-stable
  have hMfrob : M.map (Prod.map (frobenius K p) (frobenius K p)) = M := by
    have hinj : Function.Injective (Prod.map (frobenius K p) (frobenius K p)) :=
      Function.Injective.prodMap (frobenius_inj K p) (frobenius_inj K p)
    ext xy
    obtain ⟨z, rfl⟩ : ∃ z, Prod.map (frobenius K p) (frobenius K p) z = xy := by
      obtain ⟨a, ha⟩ := surjective_frobenius K p xy.1
      obtain ⟨b, hb⟩ := surjective_frobenius K p xy.2
      exact ⟨(a, b), by simp [ha, hb]⟩
    rw [Multiset.count_map_eq_count' _ _ hinj, hcount, hcount]
    congr 1
    exact (hEf (some z)).symm
  have hXfrob : Xs.map (frobenius K p) = Xs := by
    have := congrArg (Multiset.map Prod.fst) hMfrob
    rw [Multiset.map_map] at this
    rw [hXs, Multiset.map_map, ← this]
    rfl
  have hufrob : u.map (frobenius K p) = u := by
    rw [hu, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← hXfrob, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro ξ _
    simp
  obtain ⟨u₀, hu₀⟩ := lifts_of_frob_fixed p u hufrob
  have hu₀mon : u₀.Monic :=
    monic_of_injective (algebraMap (ZMod p) K).injective (by rw [hu₀]; exact humon)
  have hu₀deg : u₀.natDegree = m := by
    rw [← hudeg, ← hu₀, natDegree_map]
  -- the code
  let c : Fin m → ZMod p := fun i => u₀.coeff i
  have hc : monicOf p c = u₀ := by
    rw [monicOf, hu₀mon.as_sum, hu₀deg]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => C (u₀.coeff i) * X ^ i) m)
  -- `M` listed in the roots' order
  set rts := Xs.toList with hrts
  obtain ⟨Lp, hLp, hLpmap⟩ := exists_list_map_fst rts M (by rw [hrts, Multiset.coe_toList])
  have hLplen : Lp.length = m := by
    rw [← hMcard, ← hLp, Multiset.coe_card]
  have hrtslen : rts.length = m := by rw [← hLpmap, List.length_map, hLplen]
  -- the fibre indices
  have hon : ∀ i (hi : i < Lp.length), (Lp[i]).2 ∈ (FK.map (evalRingHom (Lp[i]).1)).roots := by
    intro i hi
    have hmem : Lp[i] ∈ M := by rw [← hLp]; exact Multiset.mem_coe.2 (List.getElem_mem hi)
    have hpos : 0 < M.count Lp[i] := Multiset.count_pos.2 hmem
    rw [hcount] at hpos
    have hne : E (some Lp[i]) ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
    have hc' := hEc _ _ hne
    exact (mem_roots (hFKm _).ne_zero).2 hc'
  let σ : Fin m → Fin n := fun i =>
    ⟨((FK.map (evalRingHom (Lp[i.1]'(by omega)).1)).roots.toList).idxOf (Lp[i.1]'(by omega)).2, by
      have h1 := List.idxOf_lt_length_iff.2 (Multiset.mem_toList.2 (hon i.1 (by omega)))
      have h2 : ((FK.map (evalRingHom (Lp[i.1]'(by omega)).1)).roots.toList).length ≤ n := by
        rw [Multiset.length_toList, ← hFKd (Lp[i.1]'(by omega)).1]; exact card_roots' _
      omega⟩
  refine Finset.mem_image.2 ⟨⟨⟨j, by omega⟩, (c, σ)⟩, Finset.mem_univ _, ?_⟩
  -- decoding
  have hroots : (((monicOf p c).map (algebraMap (ZMod p) K)).roots).toList = rts := by
    rw [hc, hu₀, huroots]
  have hpts : (List.ofFn fun i : Fin m =>
      some (rts.getD i 0,
        ((FK.map (evalRingHom (rts.getD i 0))).roots.toList).getD (σ i) 0) : List (PtK K)) =
      Lp.map some := by
    apply List.ext_getElem (by simp [hLplen])
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hi : i < Lp.length := by simpa using h2
    have hr : rts.getD i 0 = (Lp[i]).1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have := congrArg (fun l => l[i]?) hLpmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (show i < rts.length by omega), Option.map_some] at this
      exact (Option.some.inj this).symm
    rw [hr]
    congr 2
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (Multiset.mem_toList.2 (hon i hi)))]
    exact List.getElem_idxOf _
  funext P
  simp only [decodeP]
  rw [hroots]
  show (if P = none then ((j : ℕ) : ℤ) else 0) + ((List.ofFn fun i : Fin m =>
      some (rts.getD i 0,
        ((FK.map (evalRingHom (rts.getD i 0))).roots.toList).getD (σ i) 0) : List (PtK K)).count P : ℤ) = E P
  rw [hpts]
  rcases P with _ | xy
  · simp only [if_true]
    have : (Lp.map some).count (none : PtK K) = 0 := List.count_eq_zero.2 (by simp)
    rw [this]; simp [hjE]
  · simp only [reduceCtorEq, if_false, zero_add]
    rw [List.count_map_of_injective _ _ (Option.some_injective _), ← Multiset.coe_count, hLp, hcount]
    exact Int.toNat_of_nonneg (hE0 _)

end Count

section Inf

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

/-- The points at infinity of `C̄` over `K`. -/
noncomputable def rtInfP (n : ℕ) (F : (ZMod p)[X][X]) : Finset K := (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).roots.toFinset

/-- `A∞`: the sum of the points at infinity. -/
noncomputable def aInfP (n : ℕ) (F : (ZMod p)[X][X]) : PtK3 K →₀ ℤ :=
  ∑ u ∈ rtInfP (K := K) p n F, Finsupp.single (.inr u) 1

variable (n : ℕ) (F : (ZMod p)[X][X])

lemma mem_rtInfP (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable) (u : K) :
    u ∈ rtInfP (K := K) p n F ↔ onCurveP n (F.map (mapRingHom (algebraMap (ZMod p) K))) (.inr u) := by
  rw [rtInfP, Multiset.mem_toFinset, mem_roots hsep.ne_zero]; rfl

open Classical in
lemma aInfP_apply (P : PtK3 K) :
    aInfP (K := K) p n F P = if ∃ u ∈ rtInfP (K := K) p n F, P = .inr u then 1 else 0 := by
  rw [aInfP, Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨u, hu, rfl⟩ := h
    rw [Finset.sum_eq_single u (fun v _ hv => by simp [hv]) (fun h' => absurd hu h')]
    simp
  · refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finsupp.single_apply]
    split_ifs with h'
    · exact absurd ⟨v, hv, h'.symm⟩ h
    · rfl

lemma degK3_aInfP : degK3 (aInfP (K := K) p n F) = (rtInfP (K := K) p n F).card := by
  classical
  rw [degK3, aInfP, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

lemma aInfP_frob (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable) (P : PtK3 K) :
    aInfP (K := K) p n F (frobPt3 p P) = aInfP (K := K) p n F P := by
  classical
  rw [aInfP_apply, aInfP_apply]
  rcases P with ⟨ξ, η⟩ | u
  · simp [frobPt3]
  · have h := onCurveP_frob p n F (.inr u)
    simp only [show frobPt3 p (.inr u : PtK3 K) = .inr (frobenius K p u) from rfl, Sum.inr.injEq,
      exists_eq_right', mem_rtInfP p n F hsep]
    exact if_congr h rfl rfl

lemma rtInfP_card (hmon : F.coeff n = 1) (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable) :
    (rtInfP (K := K) p n F).card = n := by
  have hmonK : (F.map (mapRingHom (algebraMap (ZMod p) K))).coeff n = 1 := by rw [coeff_map, hmon, map_one]
  rw [rtInfP, Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    topF_natDegree n (F.map (mapRingHom (algebraMap (ZMod p) K))) hmonK]

open Classical in
/-- The divisor a code names on `PtK3` (milestone 3's `decode3` on P). -/
noncomputable def decode3P (d : ℕ) (x : CodeD p n d × (rtInfP (K := K) p n F → Fin (d + 1))) : PtK3 K → ℤ
  | .inl a => decodeP (K := K) p n F d x.1 (some a)
  | .inr u => if h : u ∈ rtInfP (K := K) p n F then ((x.2 ⟨u, h⟩ : ℕ) : ℤ) else 0

open Classical in
/-- The counting family. -/
noncomputable def codesP (d : ℕ) : Finset (PtK3 K → ℤ) := Finset.univ.image (decode3P (K := K) p n F d)

lemma card_codesP (hmon : F.coeff n = 1) (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable) (d : ℕ) :
    (codesP (K := K) p n F d).card ≤ (p * n + 1) ^ d * (d + 1) ^ n := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_codeD]
  refine Nat.mul_le_mul (sum_pow_le_succ_pow _ _) ?_
  rw [Fintype.card_coe, rtInfP_card p n F hmon hsep]

open Classical in
lemma mem_codesP (n : ℕ) (F : (ZMod p)[X][X]) (hmon : F.Monic) (hdeg : F.natDegree = n)
    (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable) (d : ℕ) (E : PtK3 K → ℤ)
    (hE0 : ∀ P, 0 ≤ E P)
    (hEf : ∀ ξ η, E (.inl (frobenius K p ξ, frobenius K p η)) = E (.inl (ξ, η)))
    (hEc : ∀ P, E P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap (ZMod p) K))) P)
    (T : Finset (PtK3 K)) (hT : ∀ P, E P ≠ 0 → P ∈ T) (hsum : ∑ P ∈ T, E P = d) :
    E ∈ codesP (K := K) p n F d := by
  set RT := rtInfP (K := K) p n F
  -- the affine part, with the points at infinity's total at `∞`
  let E' : PtK K → ℤ := fun P => P.elim (∑ u ∈ RT, E (.inr u)) fun a => E (.inl a)
  let TA : Finset (K × K) := T.preimage Sum.inl (fun _ _ _ _ h => Sum.inl_injective h)
  let T' : Finset (PtK K) := insert none (TA.image some)
  have hinr : ∀ u, E (.inr u) ≠ 0 → u ∈ RT := fun u h => (mem_rtInfP p n F hsep u).2 (hEc _ h)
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
  have hdec := mem_image_decodeP (K := K) p n F hmon hdeg d E'
    (fun P => by
      rcases P with _ | a
      · exact Finset.sum_nonneg fun u _ => hE0 _
      · exact hE0 _)
    (fun P => by
      rcases P with _ | ⟨ξ, η⟩
      · rfl
      · exact hEf ξ η)
    (fun ξ η h => hEc (.inl (ξ, η)) h)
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
  · show decodeP p n F d x (some a) = E (.inl a)
    rw [hx]
    rfl
  · show (if h : u ∈ RT then ((c ⟨u, h⟩ : ℕ) : ℤ) else 0) = E (.inr u)
    split_ifs with h
    · simp only [c]; exact Int.toNat_of_nonneg (hE0 _)
    · by_contra h0; exact h (hinr u (Ne.symm h0))


end Inf

end Risch.AlgC.M4.P6
