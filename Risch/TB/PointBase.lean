import Risch.TB.PointFacts

/-!
# ADR 0051 S2b-P1, part P4: a factor base

In a unique factorization domain, finitely many nonzero elements are, up to units, products of
powers of one finite set `S` of pairwise non-associated irreducibles (`exists_factorBase`).
-/

namespace Risch.TB.FQOps

open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- Representatives, pairwise non-associated, of the irreducibles of a multiset. -/
theorem exists_reps (F : Multiset R) (hF : ∀ f ∈ F, Irreducible f) :
    ∃ S : Finset R, (∀ P ∈ S, Irreducible P) ∧ (S : Set R).Pairwise (fun a b => ¬ Associated a b) ∧
      ∀ f ∈ F, ∃ P ∈ S, Associated f P := by
  classical
  induction F using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | cons a F ih =>
    obtain ⟨S, hirr, hpw, hcov⟩ := ih fun f hf => hF f (Multiset.mem_cons_of_mem hf)
    by_cases ha : ∃ P ∈ S, Associated a P
    · refine ⟨S, hirr, hpw, fun f hf => ?_⟩
      rcases Multiset.mem_cons.1 hf with rfl | hf
      · exact ha
      · exact hcov f hf
    · push_neg at ha
      refine ⟨insert a S, ?_, ?_, ?_⟩
      · intro P hP
        rcases Finset.mem_insert.1 hP with rfl | hP
        · exact hF _ (Multiset.mem_cons_self _ _)
        · exact hirr P hP
      · rw [Finset.coe_insert]
        refine hpw.insert fun P hP _ => ⟨ha P hP, fun h => ha P hP h.symm⟩
      · intro f hf
        rcases Multiset.mem_cons.1 hf with rfl | hf
        · exact ⟨f, Finset.mem_insert_self _ _, Associated.refl _⟩
        · obtain ⟨P, hP, h⟩ := hcov f hf
          exact ⟨P, Finset.mem_insert_of_mem hP, h⟩

theorem associated_multiset_prod_map (m : Multiset R) (g : R → R)
    (h : ∀ f ∈ m, Associated f (g f)) : Associated m.prod (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul_mul
      (ih fun f hf => h f (Multiset.mem_cons_of_mem hf))

/-- **(P4) A factor base.** Finitely many nonzero elements of a UFD are, up to units, products of
powers of one finite set of pairwise non-associated irreducibles. -/
theorem exists_factorBase (ys : List R) (hys : ∀ y ∈ ys, y ≠ 0) :
    ∃ S : Finset R, (∀ P ∈ S, Irreducible P) ∧ (S : Set R).Pairwise (fun a b => ¬ Associated a b) ∧
      ∀ y ∈ ys, ∃ (u : Rˣ) (e : R → ℕ), y = u * ∏ P ∈ S, P ^ e P := by
  classical
  obtain ⟨S, hirr, hpw, hcov⟩ := exists_reps ((ys : Multiset R).bind factors) (fun f hf => by
    obtain ⟨y, -, hf⟩ := Multiset.mem_bind.1 hf
    exact irreducible_of_factor _ hf)
  refine ⟨S, hirr, hpw, fun y hy => ?_⟩
  have hcov' : ∀ f ∈ factors y, ∃ P ∈ S, Associated f P := fun f hf =>
    hcov f (Multiset.mem_bind.2 ⟨y, Multiset.mem_coe.2 hy, hf⟩)
  choose! g hgS hg using hcov'
  have h1 : Associated y ((factors y).map g).prod :=
    (factors_prod (hys y hy)).symm.trans (associated_multiset_prod_map _ g hg)
  have h2 : ((factors y).map g).prod = ∏ P ∈ S, P ^ ((factors y).map g).count P := by
    rw [Finset.prod_multiset_count]
    refine Finset.prod_subset (fun P hP => ?_) (fun P _ hP => ?_)
    · obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hP)
      exact hgS f hf
    · rw [Multiset.count_eq_zero.2 (fun h => hP (Multiset.mem_toFinset.2 h)), pow_zero]
  obtain ⟨u, hu⟩ := h1
  refine ⟨u⁻¹, fun P => ((factors y).map g).count P, ?_⟩
  rw [← h2, ← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]

end Risch.TB.FQOps

namespace Risch.TB.FQOps


/-- `a^(Σ g) = Π a^g` for a nonzero element of a field. -/
theorem zpow_finsum' {ι F : Type*} [Fintype ι] [Field F] {a : F} (ha : a ≠ 0) (g : ι → ℤ) :
    a ^ (∑ i, g i) = ∏ i, a ^ g i := by
  classical
  have : ∀ s : Finset ι, a ^ (∑ i ∈ s, g i) = ∏ i ∈ s, a ^ g i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ ha, ih]
  exact this _

/-- **(P4) Relations at a good point hold generically, up to sign.** Elements `X i` of a field are
signs times products of powers of a base `S` (exponents `f i`), and their values `Q i` at a point
have `|Q i| = Π |ev P|^{f i P}`. If the base's values determine exponents (`hvc`), every relation
`Π |Q i|^{a i} = 1` among the values gives `(Π X i^{a i})² = 1`. -/
theorem sq_eq_one_of_vals {ι F R : Type*} [Fintype ι] [Field F] (S : Finset R) (P' : R → F)
    (ev : R → ℚ) (X : ι → F) (Q : ι → ℚ) (s : ι → F) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (f : ι → R → ℤ) (hP : ∀ P ∈ S, P' P ≠ 0)
    (hX : ∀ i, X i = s i * ∏ P ∈ S, P' P ^ f i P)
    (hQ : ∀ i, |Q i| = ∏ P ∈ S, |ev P| ^ f i P) (hev : ∀ P ∈ S, ev P ≠ 0)
    (hvc : ∀ c : R → ℤ, ∏ P ∈ S, |ev P| ^ c P = 1 → ∀ P ∈ S, c P = 0)
    (a : ι → ℤ) (ha : ∏ i, |Q i| ^ a i = 1) : (∏ i, X i ^ a i) ^ 2 = 1 := by
  classical
  set c : R → ℤ := fun P => ∑ i, a i * f i P
  have hc : ∏ P ∈ S, |ev P| ^ c P = 1 := by
    rw [← ha]
    simp only [hQ, c, ← Finset.prod_zpow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun P hPS => ?_
    have hne : |ev P| ≠ 0 := abs_ne_zero.2 (hev P hPS)
    rw [zpow_finsum' hne]
    exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm]
  have hc0 := hvc c hc
  have hX' : ∏ i, X i ^ a i = (∏ i, s i ^ a i) * ∏ P ∈ S, P' P ^ c P := by
    simp only [hX, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_zpow]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun P hPS => ?_
    simp only [c]
    rw [zpow_finsum' (hP P hPS)]
    exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm]
  have hone : ∏ P ∈ S, P' P ^ c P = 1 :=
    Finset.prod_eq_one fun P hPS => by rw [hc0 P hPS, zpow_zero]
  rw [hX', hone, mul_one, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases hs i with h | h <;> rw [h]
  · simp
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp

end Risch.TB.FQOps
