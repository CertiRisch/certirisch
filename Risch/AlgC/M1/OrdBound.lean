import Risch.G5.RiemTors
import Risch.AlgC.M1.BasePt

/-!
# ADR 0054 amendment E item 7: `ordFuel_bound`

Every degree-0 reduced class has a positive multiple `N ≤ ordFuel` that is principal. From
`torsion_of_frob_count` (G5; the effective rational representatives of degree `g`) with the counting
set: an effective Frobenius-stable divisor of degree `g` is `j·∞` plus an affine part whose
`x`-norm is a monic polynomial over `𝔽_p` of degree `g − j`, with one of at most `n` points over each
root. So there are at most `Σ_{k ≤ g} (n·p)^k ≤ (n·p + 1)^g ≤ ordFuel` of them.
-/

namespace Risch.AlgC.M1

open Polynomial Risch.G5

section Descent

variable {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

/-- A Frobenius-fixed element comes from `𝔽_p`. -/
lemma mem_range_of_frob_fixed (x : K) (hx : frobenius K p x = x) :
    ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  classical
  have hp := (Fact.out : p.Prime)
  set Q : K[X] := X ^ p - X
  have hQ0 : Q ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.one_lt
  have hroot : ∀ y : K, frobenius K p y = y → y ∈ Q.roots := by
    intro y hy
    rw [mem_roots hQ0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact hy
  set R := (Finset.univ : Finset (ZMod p)).image (algebraMap (ZMod p) K)
  have hRcard : R.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ,
      ZMod.card]
  have hRsub : R ⊆ Q.roots.toFinset := by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact Multiset.mem_toFinset.2 (hroot _ (frobenius_algebraMap p c))
  have hQcard : Q.roots.toFinset.card ≤ p := by
    calc Q.roots.toFinset.card ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := card_roots' Q
      _ = p := by
        simp only [Q]
        rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
  have heq : R = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hRsub (by omega)
  have hxR : x ∈ R := by rw [heq]; exact Multiset.mem_toFinset.2 (hroot x hx)
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hxR
  exact ⟨c, hc⟩

/-- A polynomial fixed by Frobenius has coefficients in `𝔽_p`. -/
lemma lifts_of_frob_fixed (u : K[X]) (hu : u.map (frobenius K p) = u) :
    ∃ u₀ : (ZMod p)[X], u₀.map (algebraMap (ZMod p) K) = u := by
  have : u ∈ Polynomial.lifts (algebraMap (ZMod p) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have := congrArg (fun q => q.coeff i) hu
    simp only [coeff_map] at this
    obtain ⟨c, hc⟩ := mem_range_of_frob_fixed p _ this
    exact ⟨c, hc⟩
  obtain ⟨u₀, hu₀⟩ := this
  exact ⟨u₀, by rw [← hu₀]; rfl⟩

end Descent

/-- A multiset of pairs whose first coordinates are the elements of a list can be listed in that
order. -/
lemma exists_list_map_fst {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ (L : List α) (M : Multiset (α × β)), M.map Prod.fst = (L : Multiset α) →
      ∃ Lp : List (α × β), (Lp : Multiset (α × β)) = M ∧ Lp.map Prod.fst = L
  | [], M, h => ⟨[], by simp at h; simp [h], rfl⟩
  | a :: L, M, h => by
    have ha : a ∈ M.map Prod.fst := by rw [h]; simp
    obtain ⟨pr, hpr, rfl⟩ := Multiset.mem_map.1 ha
    have h' : (M.erase pr).map Prod.fst = (L : Multiset α) := by
      rw [Multiset.map_erase_of_mem _ _ hpr, h]
      simp
    obtain ⟨Lp, hLp, hmap⟩ := exists_list_map_fst L (M.erase pr) h'
    refine ⟨pr :: Lp, ?_, by simp [hmap]⟩
    rw [← Multiset.cons_coe, hLp, Multiset.cons_erase hpr]

section Count

variable {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

/-- The counting domain: the multiplicity `j` at `∞`, the lower coefficients of a monic `x`-norm of
degree `g − j` over `𝔽_p`, and a fibre index for each of its roots. -/
abbrev CodeD (n g : ℕ) := Σ j : Fin (g + 1), (Fin (g - j) → ZMod p) × (Fin (g - j) → Fin n)

/-- The monic polynomial of degree `m` with lower coefficients `c`. -/
noncomputable def monicOf {m : ℕ} (c : Fin m → ZMod p) : (ZMod p)[X] :=
  X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)

open Classical in
/-- The divisor a code names: `j·∞` plus, over the `i`-th root `ξ` of the `x`-norm (in a fixed
order), the `σ(i)`-th `n`-th root of `F(ξ)`. -/
noncomputable def decode (n : ℕ) (F : (ZMod p)[X]) (g : ℕ) (x : CodeD p n g) : PtK K → ℤ :=
  let rts := (((monicOf p x.2.1).map (algebraMap (ZMod p) K)).roots).toList
  let pts : List (PtK K) := List.ofFn fun i : Fin (g - x.1) =>
    some (rts.getD i 0,
      ((nthRoots n ((F.map (algebraMap (ZMod p) K)).eval (rts.getD i 0))).toList).getD (x.2.2 i) 0)
  fun P => (if P = none then ((x.1 : ℕ) : ℤ) else 0) + (pts.count P : ℤ)

open Classical in
/-- Every effective Frobenius-stable divisor of degree `g` on `yⁿ = F` is the decoding of a code. -/
lemma mem_image_decode (n : ℕ) (hn : 1 ≤ n) (F : (ZMod p)[X]) (g : ℕ) (E : PtK K → ℤ)
    (hE0 : ∀ P, 0 ≤ E P) (hEf : ∀ P, E (frobPt p P) = E P)
    (hEc : ∀ P, E P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P)
    (T : Finset (PtK K)) (hT : ∀ P, E P ≠ 0 → P ∈ T) (hsum : ∑ P ∈ T, E P = g) :
    E ∈ (Finset.univ : Finset (CodeD p n g)).image (decode (K := K) p n F g) := by
  classical
  set FK := F.map (algebraMap (ZMod p) K) with hFK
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
  have hon : ∀ i (hi : i < Lp.length), (Lp[i]).2 ∈ nthRoots n (FK.eval (Lp[i]).1) := by
    intro i hi
    have hmem : Lp[i] ∈ M := by rw [← hLp]; exact Multiset.mem_coe.2 (List.getElem_mem hi)
    have hpos : 0 < M.count Lp[i] := Multiset.count_pos.2 hmem
    rw [hcount] at hpos
    have hne : E (some Lp[i]) ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
    have hc' := hEc _ hne
    rw [mem_nthRoots (by omega)]
    exact hc'
  let σ : Fin m → Fin n := fun i =>
    ⟨((nthRoots n (FK.eval (Lp[i.1]'(by omega)).1)).toList).idxOf (Lp[i.1]'(by omega)).2, by
      have h1 := List.idxOf_lt_length_iff.2 (Multiset.mem_toList.2 (hon i.1 (by omega)))
      have h2 : ((nthRoots n (FK.eval (Lp[i.1]'(by omega)).1)).toList).length ≤ n := by
        rw [Multiset.length_toList]; exact card_nthRoots n _
      omega⟩
  refine Finset.mem_image.2 ⟨⟨⟨j, by omega⟩, (c, σ)⟩, Finset.mem_univ _, ?_⟩
  -- decoding
  have hroots : (((monicOf p c).map (algebraMap (ZMod p) K)).roots).toList = rts := by
    rw [hc, hu₀, huroots]
  have hpts : (List.ofFn fun i : Fin m =>
      some (rts.getD i 0,
        ((nthRoots n (FK.eval (rts.getD i 0))).toList).getD (σ i) 0) : List (PtK K)) =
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
  simp only [decode]
  rw [hroots]
  show (if P = none then ((j : ℕ) : ℤ) else 0) + ((List.ofFn fun i : Fin m =>
      some (rts.getD i 0,
        ((nthRoots n (FK.eval (rts.getD i 0))).toList).getD (σ i) 0) : List (PtK K)).count P : ℤ) = E P
  rw [hpts]
  rcases P with _ | xy
  · simp only [if_true]
    have : (Lp.map some).count (none : PtK K) = 0 := List.count_eq_zero.2 (by simp)
    rw [this]; simp [hjE]
  · simp only [reduceCtorEq, if_false, zero_add]
    rw [List.count_map_of_injective _ _ (Option.some_injective _), ← Multiset.coe_count, hLp, hcount]
    exact Int.toNat_of_nonneg (hE0 _)

end Count

/-! ### The count and the bound -/

lemma card_codeD (p : ℕ) [Fact p.Prime] (n g : ℕ) :
    Fintype.card (CodeD p n g) = ∑ j : Fin (g + 1), (p * n) ^ (g - j) := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_fin, mul_pow]

lemma sum_pow_le_succ_pow (a g : ℕ) : ∑ j : Fin (g + 1), a ^ (g - j) ≤ (a + 1) ^ g := by
  have h1 : ∑ j : Fin (g + 1), a ^ (g - j) = ∑ k ∈ Finset.range (g + 1), a ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun j => a ^ (g - j)) (g + 1)]
    exact Finset.sum_range_reflect (fun k => a ^ k) (g + 1)
  rw [h1, add_pow]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [one_pow, mul_one]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk))

lemma succ_pow_le_ordFuel (p n d : ℕ) (hp : 2 ≤ p) :
    (p * n + 1) ^ supGenus n d ≤ ordFuel p n d := by
  unfold ordFuel
  rcases Nat.eq_zero_or_pos (supGenus n d) with h0 | hg
  · rw [h0, pow_zero, pow_zero]
  · have hn : 1 ≤ n := by
      by_contra h
      have : n = 0 := by omega
      simp [supGenus, this] at hg
    apply Nat.pow_le_pow_left
    have : p ≤ p ^ supGenus n d := Nat.le_self_pow (by omega) p
    have : p * n ≤ n * p ^ supGenus n d := by rw [mul_comm]; exact Nat.mul_le_mul_left n this
    nlinarith

open Classical in
/-- **Amendment E item 7 (the order bound; replaces `ordFuel`'s "unproved reading").** On `yⁿ = F`
over `𝔽_p`, every Frobenius-stable degree-0 divisor with algebraic support (a degree-0 reduced class)
has a positive multiple `N ≤ ordFuel` that is principal. (`torsion_of_frob` with the bound: every
class has an effective rational representative `E − g·∞`, and there are at most
`Σ_{k ≤ g} (n·p)^{g−k} ≤ ordFuel` effective rational divisors of degree `g`.) -/
theorem ordFuel_bound {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0)
    (F : Polynomial (ZMod p)) (hF : (F.map (algebraMap (ZMod p) K)).Separable)
    (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P)
    (hdeg : degK D = 0) (hfrob : ∀ P, D (frobPt p P) = D P)
    (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ ordFuel p n F.natDegree ∧
      LinEqK n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
  classical
  obtain ⟨N, h1, h2, h3⟩ := torsion_of_frob_count p n hn hnK F hF hgcd D hDc hdeg hfrob halg
    ((Finset.univ : Finset (CodeD p n (supGenus n F.natDegree))).image
      (decode (K := K) p n F (supGenus n F.natDegree)))
    (fun E hE0 hEf hEc hT => by
      obtain ⟨T, hT, hsum⟩ := hT
      exact mem_image_decode p n (by omega) F _ E hE0 hEf hEc T hT hsum)
  refine ⟨N, h1, ?_, h3⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  calc N ≤ _ := h2
    _ ≤ (Finset.univ : Finset (CodeD p n (supGenus n F.natDegree))).card := Finset.card_image_le
    _ = ∑ j : Fin (supGenus n F.natDegree + 1), (p * n) ^ (supGenus n F.natDegree - j) := by
      rw [Finset.card_univ, card_codeD]
    _ ≤ (p * n + 1) ^ supGenus n F.natDegree := sum_pow_le_succ_pow _ _
    _ ≤ ordFuel p n F.natDegree := succ_pow_le_ordFuel p n F.natDegree hp2

end Risch.AlgC.M1
