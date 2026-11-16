import Risch.NumField.Subset
import Risch.NumField.Hensel

/-!
# ADR 0033 N1, S1f: the lifted factor is a candidate

`eq_candidate`: under `checkLift`, a monic integer factor `g` of `f` with `2·deg g ≤ n` is the
candidate `G_S` of a sublist `S` of the lifts, with degree sum `deg g` (Hensel uniqueness mod
`p^k`, then the Mignotte bound and `symRep`).
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

namespace S1f

/-- Reduction of an integer list (read as a polynomial) mod `N`. -/
noncomputable def red (N : ℕ) (cs : List ℤ) : (ZMod N)[X] :=
  (toPolyZ cs).map (Int.castRingHom (ZMod N))

theorem prod_range_getD {α M : Type*} [CommMonoid M] (l : List α) (d : α) (F : α → M) :
    ∏ j ∈ Finset.range l.length, F (l.getD j d) = (l.map F).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

theorem prod_filter_range {M : Type*} [CommMonoid M] (q : ℕ → Prop) [DecidablePred q]
    (F : ℕ → M) (m : ℕ) :
    (((List.range m).filter (fun j => decide (q j))).map F).prod =
      ∏ j ∈ (Finset.range m).filter q, F j := by
  rw [Finset.prod_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]
    by_cases hq : q m <;> simp [hq]

theorem sum_filter_range (q : ℕ → Prop) [DecidablePred q] (F : ℕ → ℕ) (m : ℕ) :
    (((List.range m).filter (fun j => decide (q j))).map F).sum =
      ∑ j ∈ (Finset.range m).filter q, F j := by
  rw [Finset.sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases hq : q m <;> simp [hq]

/-- Unpacking `checkModFac`. -/
theorem modFac_spec {fz : List ℤ} {pc : ModFac} {ds : List ℕ} (h : checkModFac fz pc = some ds) :
    pc.p.Prime ∧
      (∀ j < pc.facs.length, (red pc.p (pc.facs.getD j [])).Monic) ∧
      (∀ j < pc.facs.length, Irreducible (red pc.p (pc.facs.getD j []))) ∧
      (∀ i < pc.facs.length, ∀ j < pc.facs.length, i ≠ j →
        red pc.p (pc.facs.getD i []) ≠ red pc.p (pc.facs.getD j [])) ∧
      ∏ j ∈ Finset.range pc.facs.length, red pc.p (pc.facs.getD j []) = red pc.p fz := by
  unfold checkModFac at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hp
  have : Fact pc.p.Prime := ⟨hp⟩
  have : Fact (1 < pc.p) := ⟨hp.one_lt⟩
  dsimp only at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hc
  set gs := pc.facs.map (polyZ pc.p) with hgs
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hmon, hprod⟩, hdist⟩, hlen⟩, hrab⟩ := hc
  have hlen' : gs.length = pc.facs.length := List.length_map _
  have hgsj : ∀ j (hj : j < pc.facs.length),
      CPolynomial.toPoly (gs[j]'(by rw [hlen']; exact hj)) = red pc.p (pc.facs.getD j []) := by
    intro j hj
    rw [List.getElem_map, List.getD_eq_getElem _ _ hj, toPoly_polyZ]; rfl
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [← hgsj j hj]
    have := hmon _ (List.getElem_mem (by rw [hlen']; exact hj))
    rw [Polynomial.Monic.def, ← CPolynomial.leadingCoeff_toPoly]; exact this.1
  · intro j hj
    rw [← hgsj j hj]
    have hj' : j < gs.length := by rw [hlen']; exact hj
    have hm := hmon _ (List.getElem_mem hj')
    have hi2 : j < pc.rabin.length := by rw [← hlen]; exact hj'
    have hpair : (gs[j], pc.rabin[j]) ∈ gs.zip pc.rabin := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [List.length_zip, hlen]; exact hi2, by simp⟩
    have hmon' : (CPolynomial.toPoly gs[j]).Monic := by
      rw [Polynomial.Monic.def, ← CPolynomial.leadingCoeff_toPoly]; exact hm.1
    have hdeg : 1 ≤ CPolynomial.natDegree gs[j] := of_decide_eq_true hm.2
    have hr := hrab _ hpair
    dsimp only at hr
    exact irreducible_of_rabinCheck pc.p gs[j] hmon' hdeg (pc.rabin[j]) hr
  · intro i hi j hj hij hG
    rw [← hgsj i hi, ← hgsj j hj] at hG
    have hne := hdist
    unfold allDistinct at hne
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne] at hne
    rcases hne i (by rw [hlen']; exact hi) j (by rw [hlen']; exact hj) with h1 | h1
    · exact hij h1
    · apply h1
      rw [List.getElem?_eq_getElem (by rw [hlen']; exact hi),
        List.getElem?_eq_getElem (by rw [hlen']; exact hj)]
      exact congrArg some (CPolynomial.toPoly_injective hG)
  · have : ∀ j ∈ Finset.range pc.facs.length, red pc.p (pc.facs.getD j []) =
        CPolynomial.toPoly (polyZ pc.p (pc.facs.getD j [])) := fun j _ => by
      rw [toPoly_polyZ]; rfl
    rw [Finset.prod_congr rfl this,
      prod_range_getD pc.facs [] (fun l => CPolynomial.toPoly (polyZ pc.p l))]
    rw [red, ← toPoly_polyZ, ← hprod, ← CPolynomial.ringEquiv_apply, map_list_prod, hgs,
      List.map_map]
    simp [CPolynomial.ringEquiv_apply, Function.comp_def]

/-- Unpacking `checkLift`. -/
theorem checkLift_spec {fz : List ℤ} {n : ℕ} {allowed : List ℕ} {pc : ModFac} {k : ℕ}
    {lifts : List (List ℤ)} (h : checkLift fz n allowed pc k lifts = true) :
    1 < pc.p ^ k ∧ 1 < pc.p ∧ 1 ≤ k ∧ lifts.length = pc.facs.length ∧
      (∀ j < lifts.length, (red (pc.p ^ k) (lifts.getD j [])).Monic) ∧
      (∀ j < lifts.length, red pc.p (lifts.getD j []) = red pc.p (pc.facs.getD j [])) ∧
      ∏ j ∈ Finset.range lifts.length, red (pc.p ^ k) (lifts.getD j []) = red (pc.p ^ k) fz ∧
      4 * (n / 2).choose (n / 4) ^ 2 * (fz.map fun a => a.natAbs ^ 2).sum < (pc.p ^ k) ^ 2 := by
  unfold checkLift at h
  dsimp only at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hN
  have : Fact (1 < pc.p ^ k) := ⟨hN.1⟩
  have : Fact (1 < pc.p) := ⟨hN.2⟩
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hk, hlen⟩, hmon⟩, hred⟩, hprod⟩, hb⟩, -⟩ := h
  have hr : ∀ (N : ℕ) [Fact (1 < N)] (j : ℕ) (hj : j < lifts.length),
      red N (lifts.getD j []) = CPolynomial.toPoly (polyZ N lifts[j]) := by
    intro N _ j hj
    rw [List.getD_eq_getElem _ _ hj, toPoly_polyZ]; rfl
  refine ⟨hN.1, hN.2, hk, hlen, ?_, ?_, ?_, hb⟩
  · intro j hj
    rw [hr _ j hj, Polynomial.Monic.def, ← CPolynomial.leadingCoeff_toPoly]
    exact hmon _ (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
  · intro j hj
    have hj2 : j < pc.facs.length := hlen ▸ hj
    have hpair : (lifts[j], pc.facs[j]) ∈ lifts.zip pc.facs := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [List.length_zip, hlen]; exact hj2, by simp⟩
    have he := hred _ hpair
    dsimp only at he
    rw [hr _ j hj, List.getD_eq_getElem _ _ hj2, red, ← toPoly_polyZ, he]
  · have : ∀ j ∈ Finset.range lifts.length, red (pc.p ^ k) (lifts.getD j []) =
        CPolynomial.toPoly (polyZ (pc.p ^ k) (lifts.getD j [])) := fun j _ => by
      rw [toPoly_polyZ]; rfl
    rw [Finset.prod_congr rfl this,
      prod_range_getD lifts [] (fun l => CPolynomial.toPoly (polyZ (pc.p ^ k) l))]
    rw [red, ← toPoly_polyZ, ← hprod, ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map]
    simp [CPolynomial.ringEquiv_apply, Function.comp_def]


theorem sum_range_getD {α M : Type*} [AddCommMonoid M] (l : List α) (d : α) (F : α → M) :
    ∑ j ∈ Finset.range l.length, F (l.getD j d) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

open Classical in
/-- **Mod-`p` subset step.** A monic factorization `A·B` of a product of pairwise distinct monic
irreducibles splits it into the factors dividing `A` and the rest. -/
theorem subset_step {K : Type*} [Field K] (m : ℕ) (G : ℕ → K[X])
    (hGm : ∀ j < m, (G j).Monic) (hGi : ∀ j < m, Irreducible (G j))
    (hGd : ∀ i < m, ∀ j < m, i ≠ j → G i ≠ G j) {A B : K[X]} (hA : A.Monic)
    (hAB : A * B = ∏ j ∈ Finset.range m, G j) :
    A = ∏ j ∈ (Finset.range m).filter (fun j => G j ∣ A), G j ∧
      B = ∏ j ∈ (Finset.range m).filter (fun j => ¬ G j ∣ A), G j := by
  have h1 := eq_prod_of_dvd_prod (Finset.range m) G (fun j hj => hGm j (Finset.mem_range.mp hj))
    (fun j hj => hGi j (Finset.mem_range.mp hj))
    (fun i hi j hj hij => hGd i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij) hA
    ⟨B, hAB.symm⟩
  refine ⟨h1, ?_⟩
  have h2 : (∏ j ∈ (Finset.range m).filter (fun j => G j ∣ A), G j) *
      (∏ j ∈ (Finset.range m).filter (fun j => ¬ G j ∣ A), G j) = A * B := by
    rw [Finset.prod_filter_mul_prod_filter_not, hAB]
  rw [← h1] at h2
  exact (mul_left_cancel₀ hA.ne_zero h2).symm

/-- The two complementary sub-products of pairwise distinct monic irreducibles are coprime. -/
theorem coprime_split {K : Type*} [Field K] (m : ℕ) (G : ℕ → K[X])
    (hGm : ∀ j < m, (G j).Monic) (hGi : ∀ j < m, Irreducible (G j))
    (hGd : ∀ i < m, ∀ j < m, i ≠ j → G i ≠ G j) (q : ℕ → Prop) [DecidablePred q] :
    IsCoprime (∏ j ∈ (Finset.range m).filter q, G j)
      (∏ j ∈ (Finset.range m).filter (fun j => ¬ q j), G j) := by
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hi hj
  exact isCoprime_of_monic_irreducible (hGm i hi.1) (hGm j hj.1) (hGi i hi.1) (hGi j hj.1)
    (hGd i hi.1 j hj.1 (by rintro rfl; exact hj.2 hi.2))

/-- **Hensel step.** Over `ZMod (p^k)`, a monic factor `A` of `∏ Lⱼ` (with cofactor `B`) whose
reductions mod `p` are complementary sub-products of the `Lⱼ`'s reductions equals the corresponding
sub-product of the `Lⱼ`. -/
theorem hensel_step (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (m : ℕ) (L : ℕ → (ZMod (p ^ k))[X])
    (G : ℕ → (ZMod p)[X]) (hLm : ∀ j < m, (L j).Monic)
    (hLG : ∀ j < m, (L j).map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) = G j)
    (hGm : ∀ j < m, (G j).Monic) (hGi : ∀ j < m, Irreducible (G j))
    (hGd : ∀ i < m, ∀ j < m, i ≠ j → G i ≠ G j) (q : ℕ → Prop) [DecidablePred q]
    {A B : (ZMod (p ^ k))[X]} (hA : A.Monic) (hAB : A * B = ∏ j ∈ Finset.range m, L j)
    (hAr : A.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) =
      ∏ j ∈ (Finset.range m).filter q, G j)
    (hBr : B.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) =
      ∏ j ∈ (Finset.range m).filter (fun j => ¬ q j), G j) :
    A = ∏ j ∈ (Finset.range m).filter q, L j := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set φ := Polynomial.mapRingHom (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p))
    with hφ
  have hsurj : Function.Surjective φ := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  have hker : ∀ x, φ x = 0 → IsNilpotent x := fun x hx => ker_nilpotent p k hk x hx
  have hφL : ∀ r : ℕ → Prop, [DecidablePred r] →
      φ (∏ j ∈ (Finset.range m).filter r, L j) = ∏ j ∈ (Finset.range m).filter r, G j := by
    intro r _
    rw [hφ, Polynomial.coe_mapRingHom, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j hj => hLG j ?_
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hcop := coprime_split m G hGm hGi hGd q
  refine hensel_unique hA (monic_prod_of_monic _ _ fun j hj => hLm j
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)) (B := B) (B' := ∏ j ∈ (Finset.range m).filter
      (fun j => ¬ q j), L j) ?_ ?_ ?_
  · rw [hAB, Finset.prod_filter_mul_prod_filter_not]
  · apply isCoprime_of_map φ hsurj hker
    rw [hφL q, hφ, Polynomial.coe_mapRingHom, hBr]; exact hcop
  · apply isCoprime_of_map φ hsurj hker
    rw [hφL (fun j => ¬ q j), hφ, Polynomial.coe_mapRingHom, hAr]; exact hcop

/-- `Σ_{j ∈ supp f} fⱼ² = Σ |fz|²` for `f = toPolyZ fz`. -/
theorem sum_sq_support (fz : List ℤ) :
    ∑ j ∈ (toPolyZ fz).support, ((toPolyZ fz).coeff j : ℝ) ^ 2 =
      (((fz.map fun a => a.natAbs ^ 2).sum : ℕ) : ℝ) := by
  rw [Finset.sum_subset (s₂ := Finset.range fz.length)]
  · simp only [coeff_toPolyZ]
    rw [sum_range_getD fz 0 (fun a : ℤ => ((a : ℝ)) ^ 2)]
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [Nat.cast_natAbs, sq_abs]
  · intro j hj
    rw [Finset.mem_range]
    by_contra hc
    apply Polynomial.mem_support_iff.mp hj
    rw [coeff_toPolyZ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj]
    simp

/-- **Bound step.** Every coefficient of a monic factor of degree `≤ n/2` is recovered by the
symmetric representative mod `N`. -/
theorem coeff_bound {fz : List ℤ} {n N : ℕ} {g h' : ℤ[X]} (hh : h'.Monic)
    (hgh : g * h' = toPolyZ fz) (hdeg : 2 * g.natDegree ≤ n)
    (hb : 4 * (n / 2).choose (n / 4) ^ 2 * (fz.map fun a => a.natAbs ^ 2).sum < N ^ 2) (i : ℕ) :
    2 * |g.coeff i| < N := by
  have hm := mignotte_int hh hgh i
  rw [sum_sq_support] at hm
  have hc : g.natDegree.choose i ≤ (n / 2).choose (n / 4) := by
    calc g.natDegree.choose i ≤ (n / 2).choose i := Nat.choose_le_choose i (by omega)
      _ ≤ (n / 2).choose (n / 2 / 2) := Nat.choose_le_middle i (n / 2)
      _ = (n / 2).choose (n / 4) := by rw [Nat.div_div_eq_div_mul]
  have hcR : ((g.natDegree.choose i : ℕ) : ℝ) ≤ (((n / 2).choose (n / 4) : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hbR : 4 * (((n / 2).choose (n / 4) : ℕ) : ℝ) ^ 2 *
      (((fz.map fun a => a.natAbs ^ 2).sum : ℕ) : ℝ) < (N : ℝ) ^ 2 := by exact_mod_cast hb
  have hS : (0 : ℝ) ≤ (((fz.map fun a => a.natAbs ^ 2).sum : ℕ) : ℝ) := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ ((g.natDegree.choose i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : ((g.natDegree.choose i : ℕ) : ℝ) ^ 2 ≤ (((n / 2).choose (n / 4) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ h0 hcR 2
  have h4 : (2 * (g.coeff i : ℝ)) ^ 2 < (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsq hS
    nlinarith
  have := abs_lt_of_sq_lt_sq h4 (Nat.cast_nonneg N)
  rw [abs_mul, abs_two] at this
  exact_mod_cast this

/-- The candidate's coefficients are symmetric representatives of themselves. -/
theorem coeff_candidate (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) (S : List ℕ) (i : ℕ) :
    (toPolyZ (candidate N ls S)).coeff i =
      symRep N (((toPolyZ (candidate N ls S)).coeff i : ℤ) : ZMod N) := by
  rw [coeff_toPolyZ]
  unfold candidate
  set G := (S.map fun j => ls.getD j 0).prod with hG
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < G.natDegree + 1
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, symRep_cast]
  · rw [List.getElem?_eq_none (by simpa using hi)]
    simp [symRep]

end S1f

open Classical in
/-- **S1f (ADR 0033).** Every monic integer factor `g` of `f` of degree at most `n/2` is the
candidate of some subset `S` of the lifted factors, and `S`'s degree sum is `deg g`. -/
theorem eq_candidate {fz : List ℤ} {n : ℕ} {allowed : List ℕ} {pc : ModFac} {k : ℕ}
    {lifts : List (List ℤ)} {ds : List ℕ} (hpc : checkModFac fz pc = some ds)
    (h : checkLift fz n allowed pc k lifts = true) (hn : n = (toPolyZ fz).natDegree)
    {g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic) (hgh : g * h' = toPolyZ fz)
    (hdeg : 2 * g.natDegree ≤ n) :
    ∃ (S : List ℕ) (_ : S.Sublist (List.range lifts.length)) (_ : Fact (1 < pc.p ^ k)),
      toPolyZ (candidate (pc.p ^ k) (lifts.map (polyZ (pc.p ^ k))) S) = g ∧
      (S.map fun j => ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).getD j 0).sum =
        g.natDegree := by
  obtain ⟨hp, hGm, hGi, hGd, hGprod⟩ := S1f.modFac_spec hpc
  obtain ⟨hN, -, hk, hlen, hLm, hLred, hLprod, hb⟩ := S1f.checkLift_spec h
  have hP : Fact pc.p.Prime := ⟨hp⟩
  have hF : Fact (1 < pc.p ^ k) := ⟨hN⟩
  rw [← hlen] at hGm hGi hGd hGprod
  set m := lifts.length with hm
  set G : ℕ → (ZMod pc.p)[X] := fun j => S1f.red pc.p (pc.facs.getD j []) with hG
  set L : ℕ → (ZMod (pc.p ^ k))[X] := fun j => S1f.red (pc.p ^ k) (lifts.getD j []) with hL
  have hk0 : k ≠ 0 := by omega
  have hcomp : (ZMod.castHom (dvd_pow_self pc.p hk0) (ZMod pc.p)).comp
      (Int.castRingHom (ZMod (pc.p ^ k))) = Int.castRingHom (ZMod pc.p) := RingHom.ext_int _ _
  have hred : ∀ P : ℤ[X], (P.map (Int.castRingHom (ZMod (pc.p ^ k)))).map
      (ZMod.castHom (dvd_pow_self pc.p hk0) (ZMod pc.p)) = P.map (Int.castRingHom (ZMod pc.p)) :=
    fun P => by rw [Polynomial.map_map, hcomp]
  have hLG : ∀ j < m, (L j).map (ZMod.castHom (dvd_pow_self pc.p hk0) (ZMod pc.p)) = G j := by
    intro j hj
    simp only [hL, hG, S1f.red] at hLred ⊢
    rw [hred]; exact hLred j hj
  -- mod `p`: the subset `T`
  have hABp : g.map (Int.castRingHom (ZMod pc.p)) * h'.map (Int.castRingHom (ZMod pc.p)) =
      ∏ j ∈ Finset.range m, G j := by
    rw [← Polynomial.map_mul, hgh, hGprod]; rfl
  obtain ⟨hAp, hBp⟩ := S1f.subset_step m G hGm hGi hGd (hg.map _) hABp
  -- mod `N`: Hensel uniqueness
  have hAN := S1f.hensel_step pc.p k hk m L G hLm hLG hGm hGi hGd
    (fun j => G j ∣ g.map (Int.castRingHom (ZMod pc.p)))
    (A := g.map (Int.castRingHom (ZMod (pc.p ^ k))))
    (B := h'.map (Int.castRingHom (ZMod (pc.p ^ k)))) (hg.map _)
    (by rw [← Polynomial.map_mul, hgh, hLprod]; rfl) (by rw [hred]; exact hAp)
    (by rw [hred]; exact hBp)
  refine ⟨(List.range m).filter (fun j => decide (G j ∣ g.map (Int.castRingHom (ZMod pc.p)))),
    List.filter_sublist, hF, ?_, ?_⟩
  · have hmemS : ∀ j ∈ (List.range m).filter
        (fun j => decide (G j ∣ g.map (Int.castRingHom (ZMod pc.p)))), j < m := fun j hj =>
      List.mem_range.mp (List.mem_filter.mp hj).1
    have hprodS : CPolynomial.toPoly ((((List.range m).filter
        (fun j => decide (G j ∣ g.map (Int.castRingHom (ZMod pc.p))))).map
          fun j => (lifts.map (polyZ (pc.p ^ k))).getD j 0).prod) =
        ∏ j ∈ (Finset.range m).filter (fun j => G j ∣ g.map (Int.castRingHom (ZMod pc.p))),
          L j := by
      rw [← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map, ← S1f.prod_filter_range]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := hmemS j hj
      have hj2 : j < (lifts.map (polyZ (pc.p ^ k))).length := by simpa using hj'
      simp only [Function.comp_apply, CPolynomial.ringEquiv_apply, hL, S1f.red]
      rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, toPoly_polyZ,
        List.getD_eq_getElem _ _ hj']
    have hmapeq : (toPolyZ (candidate (pc.p ^ k) (lifts.map (polyZ (pc.p ^ k)))
        ((List.range m).filter (fun j => decide (G j ∣ g.map (Int.castRingHom (ZMod pc.p))))))).map
          (Int.castRingHom (ZMod (pc.p ^ k))) = g.map (Int.castRingHom (ZMod (pc.p ^ k))) := by
      rw [map_toPolyZ_candidate, hprodS, hAN]
    ext i
    rw [S1f.coeff_candidate]
    have hi := congrArg (·.coeff i) hmapeq
    simp only [Polynomial.coeff_map, eq_intCast] at hi
    rw [hi, symRep_intCast _ _ (S1f.coeff_bound hh hgh hdeg hb i)]
  · rw [List.map_congr_left (g := fun j => (L j).natDegree), S1f.sum_filter_range,
      ← natDegree_prod_of_monic _ _ fun j hj => hLm j
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1), ← hAN, hg.natDegree_map]
    intro j hj
    have hj' : j < m := List.mem_range.mp (List.mem_filter.mp hj).1
    have hj2 : j < ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).length := by simpa using hj'
    simp only [hL, S1f.red]
    rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, List.getElem_map,
      CPolynomial.natDegree_toPoly, toPoly_polyZ, List.getD_eq_getElem _ _ hj']

end Risch.NumField

