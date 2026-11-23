import Risch.G5.RiemTorsAux
import Risch.G5.RedSpec

/-!
# G5c milestone 3 (C3c): a Frobenius-stable divisor of degree `0` is torsion

The generic step of E-S5, over an algebraically closed `K` that is an `F_p`-algebra, for the curve
`yⁿ = F`, `F` over `F_p` (`torsion_of_frob`): `D` supported on the curve, of degree `0`, stable
under Frobenius, with algebraic support. Then `N·D ∼ 0` for some `N ≥ 1`.

Proof (the ADR's E-S5 sketch, with `∞` as base point):
* `D_N = N·D + g·∞` is defined over `F_p` (`ratK_of_frob`); a `q_N` over `F_p` clears its affine
  poles (`exists_clear_poles`); E-S1 over `F_p` gives `b_N ≠ 0` in `q_N·L(D_N)`.
* `E_N = div(b_N/q_N) + D_N` is effective, Frobenius-invariant and of degree `g`
  (`deg div = 0`, `sum_ordK_fibOver`), so its support is fixed by `Frob^{g!}` (`fixed_of_bound`),
  a finite set (`finite_fixed`), and `E_N` takes values in `[0, g]`.
* Two of the `E_N` agree (pigeonhole), `E_N = E_M` with `N > M`; then
  `(N − M)·D = div(b_M/q_M) − div(b_N/q_N)` is principal: `q_N·b_M·b̃_N / (q_M·N(b_N))`
  (`exists_invRep`, `exists_prodRep`, `ordK_mul`).
-/

namespace Risch.G5

open Polynomial IntermediateField

section Deg

variable {K : Type*}

lemma degK_add (A B : PtK K →₀ ℤ) : degK (A + B) = degK A + degK B :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

lemma degK_nsmul (N : ℕ) (A : PtK K →₀ ℤ) : degK (N • A) = N * degK A := by
  rw [degK, degK, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp

end Deg

section Gen

variable {K : Type*} [Field K]

/-- Proof-internal: `ordK` as an integer (`0` for `⊤`). -/
noncomputable def ordZ (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (P : PtK K) : ℤ :=
  (ordK n F b P).untopD 0

lemma isProdRep_cstK (n : ℕ) (hn : 0 < n) (F a b : K[X]) :
    IsProdRep n F (cstK n a) (cstK n b) (cstK n (a * b)) := by
  unfold IsProdRep
  rw [sumCX_cstK n hn, sumCX_cstK n hn, sumCX_cstK n hn, ← C_mul, sub_self]
  exact dvd_zero _

lemma nrmK_cstK (n : ℕ) (F q : K[X]) : nrmK n F (cstK n q) = q ^ n := by
  rw [cstK_eq_polyB, nrmK_polyB]

variable [IsAlgClosed K]

lemma ordK_ne_top (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0)
    (P : PtK K) (hP : onCurveK n F P) : ordK n F b P ≠ ⊤ := by
  classical
  rcases P with _ | ⟨ξ, η⟩
  · simp [ordK, hN]
  · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
    have hs := sum_fibre n hn F b hN ξ
    intro htop
    have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset :=
      Multiset.mem_toFinset.2 ((mem_nthRoots hn0).2 hP)
    have : ∑ η' ∈ (nthRoots n (F.eval ξ)).toFinset, ordK n F b (some (ξ, η')) = ⊤ :=
      WithTop.sum_eq_top.2 ⟨η, hmem, htop⟩
    rw [hs] at this
    exact WithTop.coe_ne_top this

lemma ordK_eq_ordZ (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0)
    (P : PtK K) (hP : onCurveK n F P) : ordK n F b P = ((ordZ n F b P : ℤ) : WithTop ℤ) := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (ordK_ne_top n hn F b hN P hP)
  rw [ordZ, ← hz, WithTop.untopD_coe]

omit [IsAlgClosed K] in
/-- **A denominator over `k` clearing the affine poles** of a divisor with algebraic support. -/
lemma exists_clear_poles {k : Type*} [Field k] [Algebra k K] (n : ℕ) (hn : 0 < n) (F : k[X])
    (D : PtK K →₀ ℤ) (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral k ξ) :
    ∃ q : k[X], q ≠ 0 ∧ ∀ ξ η, ((D (some (ξ, η)) : ℤ) : WithTop ℤ) ≤
      ordK n (F.map (algebraMap k K)) (cstK n (q.map (algebraMap k K))) (some (ξ, η)) := by
  classical
  set Sa := D.support.filter fun P => P ≠ none
  let m : PtK K → k[X] := fun P => minpoly k (P.getD (0, 0)).1
  have hm0 : ∀ P ∈ Sa, m P ≠ 0 := by
    intro P hP
    obtain ⟨hs, hne⟩ := Finset.mem_filter.1 hP
    rcases P with _ | ⟨ξ, η⟩
    · exact absurd rfl hne
    · exact minpoly.ne_zero (halg ξ η (Finsupp.mem_support_iff.1 hs))
  set Q := ∏ P ∈ Sa, m P
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 hm0
  set E := ∑ P ∈ Sa, (D P).toNat
  have hQK0 : Q.map (algebraMap k K) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hQ0
  refine ⟨Q ^ E, pow_ne_zero _ hQ0, fun ξ η => ?_⟩
  have hqK0 : (Q ^ E).map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 (pow_ne_zero _ hQ0)
  rw [ordK_cstK_aff n hn _ _ hqK0]
  have hrm : (((Q ^ E).map (algebraMap k K)).rootMultiplicity ξ : ℤ) ≤ oqZ n ((Q ^ E).map (algebraMap k K)) ξ η := by
    unfold oqZ
    split_ifs
    · push_cast
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hn)
    · exact le_refl _
  refine WithTop.coe_le_coe.2 (le_trans ?_ hrm)
  by_cases hD : D (some (ξ, η)) ≤ 0
  · exact hD.trans (Nat.cast_nonneg _)
  · push Not at hD
    have hP : some (ξ, η) ∈ Sa := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hD.ne', by simp⟩
    have h1 : 1 ≤ (Q.map (algebraMap k K)).rootMultiplicity ξ := by
      rw [le_rootMultiplicity_iff hQK0, pow_one]
      have hdv : (m (some (ξ, η))).map (algebraMap k K) ∣ Q.map (algebraMap k K) :=
        Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ hP)
      refine dvd_trans ?_ hdv
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact minpoly.aeval k ξ
    have h2 : ((Q ^ E).map (algebraMap k K)).rootMultiplicity ξ =
        E * (Q.map (algebraMap k K)).rootMultiplicity ξ := by
      rw [Polynomial.map_pow, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
    have h3 : (D (some (ξ, η))).toNat ≤ E :=
      Finset.single_le_sum (f := fun P => (D P).toNat) (fun _ _ => Nat.zero_le _) hP
    rw [h2]
    have h4 : D (some (ξ, η)) = ((D (some (ξ, η))).toNat : ℤ) := (Int.toNat_of_nonneg hD.le).symm
    rw [h4]
    exact_mod_cast le_trans h3 (Nat.le_mul_of_pos_right E h1)

/-- A nonzero element has a nonzero norm (`gcd(n, deg F) = 1`). -/
lemma nrmK_ne_zero_of_ne (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0)
    (hgcd : Nat.gcd n F.natDegree = 1) (b : Fin n → K[X]) (hb : b ≠ 0) : nrmK n F b ≠ 0 := by
  classical
  have hne : (Finset.univ.filter fun j => b j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hb (funext fun j => by simpa using h (Finset.mem_univ j))
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => b j ≠ 0)
    (fun j : Fin n => n * (b j).natDegree + (j : ℕ) * F.natDegree) hne
  exact (natDegree_nrmK_eq n hn F hF0 hgcd b k₀ (Finset.mem_filter.1 hk₀).2 fun j hj =>
    hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).1

end Gen

section Main

variable {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

omit [IsAlgClosed K] in
lemma onCurve_frob (n : ℕ) (F : (ZMod p)[X]) (P : PtK K) :
    onCurveK n (F.map (algebraMap (ZMod p) K)) (frobPt p P) ↔
      onCurveK n (F.map (algebraMap (ZMod p) K)) P := by
  rcases P with _ | ⟨ξ, η⟩
  · exact Iff.rfl
  · show (frobenius K p η) ^ n = (F.map (algebraMap (ZMod p) K)).eval (frobenius K p ξ) ↔ _
    rw [eval_frob_of_fixed p _ (map_frobenius_zmod p F), ← map_pow]
    exact (frobenius_inj K p).eq_iff

/-- `torsion_of_frob` with a bound: for any finite set `S` containing every effective, Frobenius-stable
divisor on the curve of degree `g` (as a function), some `N ∈ [1, |S|]` makes `N·D` principal. -/
theorem torsion_of_frob_count (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : (ZMod p)[X])
    (hF : (F.map (algebraMap (ZMod p) K)).Separable) (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P)
    (hdeg : degK D = 0) (hfrob : ∀ P, D (frobPt p P) = D P)
    (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η)
    (S : Finset (PtK K → ℤ))
    (hS : ∀ E : PtK K → ℤ, (∀ P, 0 ≤ E P) → (∀ P, E (frobPt p P) = E P) →
      (∀ P, E P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P) →
      (∃ T : Finset (PtK K), (∀ P, E P ≠ 0 → P ∈ T) ∧
        ∑ P ∈ T, E P = (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ)) → E ∈ S) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ S.card ∧ LinEqK n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
  classical
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ F.natDegree := by
    by_contra h
    have h0 : F.natDegree = 0 := by omega
    rw [h0, Nat.gcd_zero_right] at hgcd
    omega
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hd1; omega
  have hFK0 : F.map (algebraMap (ZMod p) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) K).injective).2 hF0
  have hgcdK : Nat.gcd n (F.map (algebraMap (ZMod p) K)).natDegree = 1 := by
    rw [natDegree_map]; exact hgcd
  set g := supGenus n F.natDegree with hgdef
  -- `D_N = N·D + g·∞`
  let DN : ℕ → (PtK K →₀ ℤ) := fun N => N • D + (g : ℤ) • Finsupp.single none 1
  have hDN_aff : ∀ N ξ η, DN N (some (ξ, η)) = N * D (some (ξ, η)) := by
    intro N ξ η
    simp [DN]
  have hDN_frob : ∀ N P, DN N (frobPt p P) = DN N P := by
    intro N P
    rcases P with _ | ⟨ξ, η⟩
    · rfl
    · rw [show frobPt p (some (ξ, η)) = some (frobenius K p ξ, frobenius K p η) from rfl, hDN_aff,
        hDN_aff, ← hfrob (some (ξ, η))]
      rfl
  have hDN_alg : ∀ N ξ η, DN N (some (ξ, η)) ≠ 0 →
      IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η := by
    intro N ξ η h
    apply halg
    intro h0
    apply h
    rw [hDN_aff, h0, mul_zero]
  have hDN_curve : ∀ N P, DN N P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P := by
    intro N P h
    rcases P with _ | ⟨ξ, η⟩
    · trivial
    · apply hDc
      intro h0
      apply h
      rw [hDN_aff, h0, mul_zero]
  have hDN_deg : ∀ N, degK (DN N) = g := by
    intro N
    rw [degK_add, degK_nsmul, hdeg, mul_zero, zero_add, degK]
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum_single_index (by simp)]
    simp
  have hDN_rat : ∀ N, RatK (ZMod p) (DN N) := fun N =>
    ratK_of_frob p (DN N) (hDN_frob N) (hDN_alg N)
  -- the denominators and the nonzero elements of `q_N·L(D_N)` (E-S1 over `F_p`)
  have hpole := fun N => exists_clear_poles n hn0 F (DN N) (fun ξ η h => (hDN_alg N ξ η h).1)
  choose q hq0 hqpole using hpole
  have hb : ∀ N, ∃ b : Fin n → (ZMod p)[X], b ≠ 0 ∧ b ∈ LKq (K := K) (ZMod p) n F (q N) (DN N) := by
    intro N
    obtain ⟨r, v, hv, hmem, hr⟩ := riemann_core n hn hnK F hF hgcd (DN N) (hDN_rat N)
      (hDN_curve N) (q N) (hq0 N) (fun ξ η _ => hqpole N ξ η)
    rw [hDN_deg N] at hr
    have hr1 : 1 ≤ r := by
      have : (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) = (g : ℤ) := rfl
      omega
    exact ⟨v ⟨0, hr1⟩, hv.ne_zero _, hmem _⟩
  choose b hb0 hbL using hb
  -- over `K`
  set FK := F.map (algebraMap (ZMod p) K) with hFKdef
  let bK : ℕ → Fin n → K[X] := fun N j => (b N j).map (algebraMap (ZMod p) K)
  let qK : ℕ → K[X] := fun N => (q N).map (algebraMap (ZMod p) K)
  have hqK0 : ∀ N, qK N ≠ 0 := fun N =>
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) K).injective).2 (hq0 N)
  have hbK0 : ∀ N, bK N ≠ 0 := by
    intro N h0
    apply hb0 N
    funext j
    have := congrFun h0 j
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).1 this
  have hNb : ∀ N, nrmK n FK (bK N) ≠ 0 := fun N =>
    nrmK_ne_zero_of_ne n hnK FK hFK0 hgcdK (bK N) (hbK0 N)
  have hNq : ∀ N, nrmK n FK (cstK n (qK N)) ≠ 0 := fun N => by
    rw [nrmK_cstK]; exact pow_ne_zero _ (hqK0 N)
  have hcq : ∀ N, cstK n (qK N) = fun j => (cstK n (q N) j).map (algebraMap (ZMod p) K) :=
    fun N => cstK_map n (q N)
  -- `E_N = div(b_N/q_N) + D_N`
  let E : ℕ → PtK K → ℤ := fun N P =>
    if onCurveK n FK P then ordZ n FK (bK N) P - ordZ n FK (cstK n (qK N)) P + DN N P else 0
  have hE0 : ∀ N P, 0 ≤ E N P := by
    intro N P
    simp only [E]
    split_ifs with hP
    · have h := hbL N P hP
      rw [ordK_eq_ordZ n hnK FK _ (hNq N) P hP, ordK_eq_ordZ n hnK FK _ (hNb N) P hP,
        ← WithTop.coe_add] at h
      have := WithTop.coe_le_coe.1 h
      omega
    · exact le_refl 0
  have hEf : ∀ N P, E N (frobPt p P) = E N P := by
    intro N P
    have hcf : onCurveK n FK (frobPt p P) ↔ onCurveK n FK P := onCurve_frob p n F P
    have h1 : ordZ n FK (bK N) (frobPt p P) = ordZ n FK (bK N) P := by
      unfold ordZ; rw [ordK_frob p n hnK F (b N) P]
    have h2 : ordZ n FK (cstK n (qK N)) (frobPt p P) = ordZ n FK (cstK n (qK N)) P := by
      unfold ordZ; rw [hcq N, ordK_frob p n hnK F (cstK n (q N)) P]
    simp only [E]
    by_cases hP : onCurveK n FK P
    · rw [if_pos (hcf.2 hP), if_pos hP, h1, h2, hDN_frob]
    · rw [if_neg (fun h => hP (hcf.1 h)), if_neg hP]
  -- the finite set carrying `E_N`, and its total `g`
  let T : ℕ → Finset (PtK K) := fun N =>
    fibOver n FK (nrmK n FK (bK N)) ∪ fibOver n FK (nrmK n FK (cstK n (qK N))) ∪ (DN N).support ∪ {none}
  have hT : ∀ N P, E N P ≠ 0 → P ∈ T N := by
    intro N P hne
    by_contra hPT
    apply hne
    simp only [E]
    split_ifs with hP
    · rcases P with _ | ⟨ξ, η⟩
      · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hPT
      · have hnot : ∀ Nm : K[X], Nm ≠ 0 → some (ξ, η) ∉ fibOver n FK Nm → Nm.eval ξ ≠ 0 := by
          intro Nm hNm hnf h0
          exact hnf ((mem_fibOver n hn0 FK Nm hNm _).2 ⟨ξ, η, rfl, hP, h0⟩)
        have hb' := ordK_eq_zero_of_not_root n hnK FK (bK N) (hNb N) ξ η hP
          (hnot _ (hNb N) fun h => hPT (by simp only [T]; simp [h]))
        have hq' := ordK_eq_zero_of_not_root n hnK FK _ (hNq N) ξ η hP
          (hnot _ (hNq N) fun h => hPT (by simp only [T]; simp [h]))
        have hd' : DN N (some (ξ, η)) = 0 := by
          by_contra h0; exact hPT (by simp only [T]; simp [Finsupp.mem_support_iff.2 h0])
        simp only [ordZ, hb', hq', hd']
        rfl
    · rfl
  -- `Σ_T ordZ = 0` for an element with nonzero norm
  have hsum0 : ∀ N (c : Fin n → K[X]), nrmK n FK c ≠ 0 →
      fibOver n FK (nrmK n FK c) ⊆ T N →
      ∑ P ∈ T N, (if onCurveK n FK P then ordZ n FK c P else 0) = 0 := by
    intro N c hc hsub
    have hsub' : fibOver n FK (nrmK n FK c) ∪ {none} ⊆ T N :=
      Finset.union_subset hsub (Finset.subset_union_right)
    rw [← Finset.sum_subset hsub' fun P _ hP => ?_]
    · rw [Finset.sum_union (Finset.disjoint_singleton_right.2 fun h => by
          obtain ⟨ξ, η, he, -⟩ := (mem_fibOver n hn0 FK _ hc _).1 h; cases he)]
      rw [Finset.sum_singleton, if_pos (show onCurveK n FK none from trivial)]
      have h1 := sum_ordK_fibOver n hnK FK c hc
      have h2 : ∑ P ∈ fibOver n FK (nrmK n FK c), (if onCurveK n FK P then ordZ n FK c P else 0) =
          (nrmK n FK c).natDegree := by
        have : ∀ P ∈ fibOver n FK (nrmK n FK c), ordK n FK c P =
            (((if onCurveK n FK P then ordZ n FK c P else 0 : ℤ)) : WithTop ℤ) := by
          intro P hP
          obtain ⟨ξ, η, rfl, hon, -⟩ := (mem_fibOver n hn0 FK _ hc _).1 hP
          rw [if_pos (show onCurveK n FK (some (ξ, η)) from hon)]
          exact ordK_eq_ordZ n hnK FK c hc _ hon
        rw [Finset.sum_congr rfl this, ← WithTop.coe_sum] at h1
        exact WithTop.coe_injective h1
      rw [h2]
      have h3 : ordZ n FK c none = -((nrmK n FK c).natDegree : ℤ) := by
        simp only [ordZ, ordK, if_neg hc]
        exact WithTop.untopD_coe _ _
      rw [h3]; ring
    · rcases P with _ | ⟨ξ, η⟩
      · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hP
      · split_ifs with hon
        · have hξ : (nrmK n FK c).eval ξ ≠ 0 := fun h0 =>
            hP (Finset.mem_union_left _ ((mem_fibOver n hn0 FK _ hc _).2 ⟨ξ, η, rfl, hon, h0⟩))
          simp [ordZ, ordK_eq_zero_of_not_root n hnK FK c hc ξ η hon hξ]
        · rfl
  have hEsum : ∀ N, ∑ P ∈ T N, E N P = g := by
    intro N
    have hsplit : ∀ P, E N P = (if onCurveK n FK P then ordZ n FK (bK N) P else 0) -
        (if onCurveK n FK P then ordZ n FK (cstK n (qK N)) P else 0) + DN N P := by
      intro P
      simp only [E]
      split_ifs with hP
      · rfl
      · have : DN N P = 0 := by by_contra h0; exact hP (hDN_curve N P h0)
        rw [this]; ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum0 N _ (hNb N) (fun P hP => by simp only [T]; simp [hP]),
      hsum0 N _ (hNq N) (fun P hP => by simp only [T]; simp [hP])]
    have h4 : ∑ P ∈ T N, DN N P = degK (DN N) := by
      rw [degK, Finsupp.sum]
      exact (Finset.sum_subset (fun P hP => by simp only [T]; simp [hP]) fun P _ hP =>
        Finsupp.notMem_support_iff.1 hP).symm
    rw [h4, hDN_deg]
    ring
  -- the support lies in the `Frob^{g!}`-fixed points
  have hfix : ∀ N P, E N P ≠ 0 → (frobPt p)^[g.factorial] P = P := by
    intro N P hne
    refine fixed_of_bound p (E N) (hE0 N) (hEf N) (T N) (hT N) g (le_of_eq (hEsum N)) P ?_
    have := hE0 N P
    omega
  have hEle : ∀ N P, E N P ≤ g := by
    intro N P
    by_cases hP : P ∈ T N
    · rw [← hEsum N]
      exact Finset.single_le_sum (fun Q _ => hE0 N Q) hP
    · have : E N P = 0 := by by_contra h; exact hP (hT N P h)
      rw [this]; exact Nat.cast_nonneg _
  have key : ∀ N M, M < N → (∀ P, E N P = E M P) →
      LinEqK n (F.map (algebraMap (ZMod p) K)) ((N - M) • D) 0 := by
    intro N M hlt hEeq
    -- the principal divisor `q_N·b_M·b̃_N / (q_M·N(b_N))`
    obtain ⟨c, hc⟩ := exists_invRep n hn0 FK (bK N)
    obtain ⟨d, hd⟩ := exists_prodRep n hn0 FK (bK M) c
    obtain ⟨e, he⟩ := exists_prodRep n hn0 FK (cstK n (qK N)) d
    have hNc : nrmK n FK c ≠ 0 := by
      have := nrmK_mul n hnK FK hFK0 _ _ _ hc
      rw [nrmK_cstK] at this
      intro h0
      rw [h0, mul_zero] at this
      exact pow_ne_zero n (hNb N) this
    have hNd : nrmK n FK d ≠ 0 := by
      rw [nrmK_mul n hnK FK hFK0 _ _ _ hd]; exact mul_ne_zero (hNb M) hNc
    have hNe : nrmK n FK e ≠ 0 := by
      rw [nrmK_mul n hnK FK hFK0 _ _ _ he]; exact mul_ne_zero (hNq N) hNd
    have hq0' : qK M * nrmK n FK (bK N) ≠ 0 := mul_ne_zero (hqK0 M) (hNb N)
    have hNqq : nrmK n FK (cstK n (qK M * nrmK n FK (bK N))) ≠ 0 := by
      rw [nrmK_cstK]; exact pow_ne_zero _ hq0'
    have hNnrm : nrmK n FK (cstK n (nrmK n FK (bK N))) ≠ 0 := by
      rw [nrmK_cstK]; exact pow_ne_zero _ (hNb N)
    refine ⟨e, qK M * nrmK n FK (bK N), hq0', fun P hP => ?_, fun P hP => ?_⟩
    · rw [sub_zero] at hP
      apply hDc
      intro h0
      apply hP
      rw [Finsupp.smul_apply, h0, smul_zero]
    · -- the orders, as integers
      have o1 := ordK_mul n hnK FK hFK0 _ _ _ hc P hP
      have o2 := ordK_mul n hnK FK hFK0 _ _ _ hd P hP
      have o3 := ordK_mul n hnK FK hFK0 _ _ _ he P hP
      have o4 := ordK_mul n hnK FK hFK0 _ _ _ (isProdRep_cstK n hn0 FK (qK M) (nrmK n FK (bK N))) P hP
      rw [ordK_eq_ordZ n hnK FK _ hNnrm P hP, ordK_eq_ordZ n hnK FK _ (hNb N) P hP,
        ordK_eq_ordZ n hnK FK _ hNc P hP, ← WithTop.coe_add] at o1
      rw [ordK_eq_ordZ n hnK FK _ hNd P hP, ordK_eq_ordZ n hnK FK _ (hNb M) P hP,
        ordK_eq_ordZ n hnK FK _ hNc P hP, ← WithTop.coe_add] at o2
      rw [ordK_eq_ordZ n hnK FK _ hNe P hP, ordK_eq_ordZ n hnK FK _ (hNq N) P hP,
        ordK_eq_ordZ n hnK FK _ hNd P hP, ← WithTop.coe_add] at o3
      rw [ordK_eq_ordZ n hnK FK _ hNqq P hP, ordK_eq_ordZ n hnK FK _ (hNq M) P hP,
        ordK_eq_ordZ n hnK FK _ hNnrm P hP, ← WithTop.coe_add] at o4
      have i1 := WithTop.coe_injective o1
      have i2 := WithTop.coe_injective o2
      have i3 := WithTop.coe_injective o3
      have i4 := WithTop.coe_injective o4
      have hEP := hEeq P
      have hP' : onCurveK n FK P := hP
      simp only [E] at hEP
      rw [if_pos hP', if_pos hP'] at hEP
      rw [ordK_eq_ordZ n hnK FK _ hNe P hP, ordK_eq_ordZ n hnK FK _ hNqq P hP, ← WithTop.coe_add]
      congr 1
      have hDNP : DN N P - DN M P = ((N - M : ℕ) : ℤ) * D P := by
        simp only [DN, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
        push_cast [Nat.cast_sub hlt.le]
        ring
      simp only [sub_zero, Finsupp.smul_apply, nsmul_eq_mul]
      linarith
  have hEcurve : ∀ N P, E N P ≠ 0 → onCurveK n FK P := by
    intro N P h
    by_contra hc
    apply h
    simp only [E]
    rw [if_neg hc]
  have hmem : ∀ N, E N ∈ S := fun N =>
    hS (E N) (hE0 N) (hEf N) (hEcurve N) ⟨T N, hT N, hEsum N⟩
  obtain ⟨N, hN, M, hM, hNM, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := E) (by simp) (fun N _ => hmem N)
  rw [Finset.mem_range] at hN hM
  have hEeq : ∀ P, E N P = E M P := fun P => congrFun hf P
  rcases lt_or_gt_of_ne hNM with h | h
  · exact ⟨M - N, by omega, by omega, key M N h fun P => (hEeq P).symm⟩
  · exact ⟨N - M, by omega, by omega, key N M h hEeq⟩

/-- **A Frobenius-stable divisor of degree `0` with algebraic support is torsion.** -/
theorem torsion_of_frob (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : (ZMod p)[X])
    (hF : (F.map (algebraMap (ZMod p) K)).Separable) (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P)
    (hdeg : degK D = 0) (hfrob : ∀ P, D (frobPt p P) = D P)
    (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
    ∃ N : ℕ, 1 ≤ N ∧ LinEqK n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
  classical
  set g := (n - 1) * (F.natDegree - 1) / 2 with hg
  have hfin := finite_fixed (K := K) p g.factorial (Nat.factorial_pos g)
  set Pts := hfin.toFinset
  let ext : (Pts → Fin (g + 1)) → (PtK K → ℤ) := fun φ P =>
    if h : P ∈ Pts then ((φ ⟨P, h⟩ : ℕ) : ℤ) else 0
  obtain ⟨N, hN, -, hlin⟩ := torsion_of_frob_count p n hn hnK F hF hgcd D hDc hdeg hfrob halg
    (Finset.univ.image ext) (fun E hE0 hEf _ hT => by
      obtain ⟨T, hT, hsum⟩ := hT
      have hle : ∀ P, E P ≤ g := fun P => by
        by_cases hP : P ∈ T
        · rw [← hsum]; exact Finset.single_le_sum (fun Q _ => hE0 Q) hP
        · have : E P = 0 := by by_contra h; exact hP (hT P h)
          rw [this]; exact Nat.cast_nonneg _
      have hfix : ∀ P, E P ≠ 0 → (frobPt p)^[g.factorial] P = P := fun P h =>
        fixed_of_bound p E hE0 hEf T hT g (le_of_eq hsum) P (by have := hE0 P; omega)
      rw [Finset.mem_image]
      refine ⟨fun P => ⟨(E P.1).toNat, by have := hle P.1; omega⟩, Finset.mem_univ _, ?_⟩
      funext P
      simp only [ext]
      split_ifs with hP
      · have := hE0 P; omega
      · by_contra hne
        exact hP (hfin.mem_toFinset.2 (hfix P (Ne.symm hne))))
  exact ⟨N, hN, hlin⟩
end Main

end Risch.G5
