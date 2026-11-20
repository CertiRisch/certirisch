import Risch.NumField.Hensel
import Mathlib.Algebra.Polynomial.Lifts

/-!
# General number fields: Hensel lifting, existence (milestone W, W1e)

The completeness of `checkIrrZ` (`Risch/NumField/Complete.lean`) needs lifts mod `pᵏ` of a
factorization mod `p`. Soundness only needed Hensel *uniqueness* (`hensel_unique`); this file proves
*existence*:

* `lift2_aux`: the linear lifting step, iterated, over `ℤ[X]` with congruences as divisibility by
  `C c` (two factors, the first monic, with a Bézout pair mod `c`);
* `lift2`: the same read in `ZMod (p^k)`, with both lifts monic;
* `liftList`: pairwise coprime monic factors mod `p` of a monic `F ∈ ℤ[X]` lift to monic integer
  factors whose product is `F` mod `p^k` (induction on the number of factors, splitting off one).
-/

open Polynomial

namespace Risch.NumField

namespace W1

/-- Reduction mod `N` is zero iff `N` divides every coefficient. -/
theorem map_eq_zero_iff_dvd (N : ℕ) (P : ℤ[X]) :
    P.map (Int.castRingHom (ZMod N)) = 0 ↔ C (N : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem map_eq_map_iff (N : ℕ) (P Q : ℤ[X]) :
    P.map (Int.castRingHom (ZMod N)) = Q.map (Int.castRingHom (ZMod N)) ↔ C (N : ℤ) ∣ P - Q := by
  rw [← map_eq_zero_iff_dvd, Polynomial.map_sub, sub_eq_zero]

/-- **The linear lifting step, iterated.** With `A` monic, `s·A + t·B ≡ 1` and `F ≡ A·B` mod `c`,
for every `k` there are `A' ≡ A`, `B' ≡ B` mod `c`, `A'` monic, with `F ≡ A'·B'` mod `c^(k+1)`. -/
theorem lift2_aux (c : ℤ) (hc : c ≠ 0) (F A B s t : ℤ[X]) (hA : A.Monic)
    (h1 : C c ∣ s * A + t * B - 1) (h2 : C c ∣ F - A * B) :
    ∀ k : ℕ, ∃ A' B' : ℤ[X], A'.Monic ∧ C c ∣ A' - A ∧ C c ∣ B' - B ∧
      C c ^ (k + 1) ∣ F - A' * B' := by
  intro k
  induction k with
  | zero => exact ⟨A, B, hA, by simp, by simp, by simpa using h2⟩
  | succ k ih =>
    obtain ⟨A₁, B₁, hA₁, hAA, hBB, hF⟩ := ih
    obtain ⟨E, hE⟩ := hF
    obtain ⟨w, hw⟩ : C c ∣ s * A₁ + t * B₁ - 1 := by
      have : s * A₁ + t * B₁ - 1 = (s * A + t * B - 1) + s * (A₁ - A) + t * (B₁ - B) := by ring
      rw [this]
      exact dvd_add (dvd_add h1 (dvd_mul_of_dvd_right hAA _)) (dvd_mul_of_dvd_right hBB _)
    set a := (E * t) %ₘ A₁ with ha
    set Q := (E * t) /ₘ A₁ with hQ
    have hdiv : a + A₁ * Q = E * t := modByMonic_add_div _ _
    refine ⟨A₁ + C c ^ (k + 1) * a, B₁ + C c ^ (k + 1) * (E * s + Q * B₁), ?_, ?_, ?_, ?_⟩
    · apply hA₁.add_of_left
      rw [← C_pow, degree_C_mul (pow_ne_zero _ hc)]
      exact degree_modByMonic_lt _ hA₁
    · have : A₁ + C c ^ (k + 1) * a - A = (A₁ - A) + C c * (C c ^ k * a) := by ring
      rw [this]; exact dvd_add hAA (dvd_mul_right _ _)
    · have : B₁ + C c ^ (k + 1) * (E * s + Q * B₁) - B =
          (B₁ - B) + C c * (C c ^ k * (E * s + Q * B₁)) := by ring
      rw [this]; exact dvd_add hBB (dvd_mul_right _ _)
    · refine ⟨-(E * w) - C c ^ k * (a * (E * s + Q * B₁)), ?_⟩
      linear_combination hE - C c ^ (k + 1) * E * hw - C c ^ (k + 1) * B₁ * hdiv

/-- Reduction mod `p` factors through reduction mod `p^k`. -/
theorem map_map_castHom (p k : ℕ) (hk : k ≠ 0) (P : ℤ[X]) :
    (P.map (Int.castRingHom (ZMod (p ^ k)))).map (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) =
      P.map (Int.castRingHom (ZMod p)) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **Two-factor Hensel lifting mod `p^k`.** A monic `F ∈ ℤ[X]` with `F ≡ A·B` mod `p`, `A` monic and
`A`, `B` coprime mod `p`, has monic `A' ≡ A`, `B' ≡ B` mod `p` with `F ≡ A'·B'` mod `p^k`. -/
theorem lift2 (p k : ℕ) (hp : 1 < p) (hk : 1 ≤ k) (F A B : ℤ[X]) (hF : F.Monic) (hA : A.Monic)
    (hAB : F.map (Int.castRingHom (ZMod p)) =
      A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)))
    (hcop : IsCoprime (A.map (Int.castRingHom (ZMod p))) (B.map (Int.castRingHom (ZMod p)))) :
    ∃ A' B' : ℤ[X], A'.Monic ∧ B'.Monic ∧
      A'.map (Int.castRingHom (ZMod p)) = A.map (Int.castRingHom (ZMod p)) ∧
      B'.map (Int.castRingHom (ZMod p)) = B.map (Int.castRingHom (ZMod p)) ∧
      F.map (Int.castRingHom (ZMod (p ^ k))) =
        A'.map (Int.castRingHom (ZMod (p ^ k))) * B'.map (Int.castRingHom (ZMod (p ^ k))) := by
  have hsurj : ∀ M : ℕ, Function.Surjective (Polynomial.map (Int.castRingHom (ZMod M))) :=
    fun M => Polynomial.map_surjective _ ZMod.intCast_surjective
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨s, rfl⟩ := hsurj p u
  obtain ⟨t, rfl⟩ := hsurj p v
  have h1 : C (p : ℤ) ∣ s * A + t * B - 1 := by
    rw [← map_eq_zero_iff_dvd]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, huv,
      sub_self]
  have h2 : C (p : ℤ) ∣ F - A * B := by
    rw [← map_eq_map_iff, Polynomial.map_mul, hAB]
  obtain ⟨A₁, B₁, hA₁, hAA, hBB, hF₁⟩ :=
    lift2_aux p (by exact_mod_cast (show p ≠ 0 by omega)) F A B s t hA h1 h2 (k - 1)
  have hN : 1 < p ^ k := Nat.one_lt_pow (by omega) hp
  have : Fact (1 < p ^ k) := ⟨hN⟩
  have hFN : F.map (Int.castRingHom (ZMod (p ^ k))) =
      A₁.map (Int.castRingHom (ZMod (p ^ k))) * B₁.map (Int.castRingHom (ZMod (p ^ k))) := by
    rw [← Polynomial.map_mul, map_eq_map_iff]
    rw [show k - 1 + 1 = k by omega, ← C_pow] at hF₁
    exact_mod_cast hF₁
  -- `B₁` is monic mod `p^k`; lift it to a monic integer polynomial
  have hBm : (B₁.map (Int.castRingHom (ZMod (p ^ k)))).Monic := by
    have := (hF.map (Int.castRingHom (ZMod (p ^ k)))).leadingCoeff
    rw [hFN, leadingCoeff_monic_mul (hA₁.map _)] at this
    exact this
  obtain ⟨B', hB'map, -, hB'⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts _).mpr ⟨B₁, rfl⟩) hBm
  have hk0 : k ≠ 0 := by omega
  refine ⟨A₁, B', hA₁, hB', (map_eq_map_iff p _ _).mpr hAA, ?_, by rw [hB'map]; exact hFN⟩
  rw [← map_map_castHom p k hk0, hB'map, map_map_castHom p k hk0]
  exact (map_eq_map_iff p _ _).mpr hBB

theorem monic_list_prod {R : Type*} [CommSemiring R] (l : List R[X]) (h : ∀ x ∈ l, x.Monic) :
    l.prod.Monic := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem isCoprime_list_prod {R : Type*} [CommSemiring R] (x : R) (l : List R)
    (h : ∀ y ∈ l, IsCoprime x y) : IsCoprime x l.prod := by
  induction l with
  | nil => exact isCoprime_one_right
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul_right (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Multi-factor Hensel lifting mod `p^k` (existence).** Pairwise coprime monic factors mod `p`
of a monic `F ∈ ℤ[X]` lift to monic integer polynomials, one per factor, with the same reductions
mod `p` and product `F` mod `p^k`. -/
theorem liftList (p k : ℕ) (hp : 1 < p) (hk : 1 ≤ k) :
    ∀ (gs : List (ZMod p)[X]) (F : ℤ[X]), F.Monic →
      F.map (Int.castRingHom (ZMod p)) = gs.prod → (∀ g ∈ gs, g.Monic) →
      gs.Pairwise IsCoprime →
      ∃ ls : List ℤ[X], (∀ l ∈ ls, l.Monic) ∧
        ls.map (Polynomial.map (Int.castRingHom (ZMod p))) = gs ∧
        (ls.map (Polynomial.map (Int.castRingHom (ZMod (p ^ k))))).prod =
          F.map (Int.castRingHom (ZMod (p ^ k))) := by
  have : Fact (1 < p) := ⟨hp⟩
  intro gs
  induction gs with
  | nil =>
    intro F hF hFp _ _
    have h0 : F.natDegree = 0 := by
      rw [← hF.natDegree_map (Int.castRingHom (ZMod p)), hFp, List.prod_nil, natDegree_one]
    rw [hF.natDegree_eq_zero] at h0
    exact ⟨[], by simp, rfl, by simp [h0]⟩
  | cons g gs ih =>
    intro F hF hFp hm hpw
    have hsurj : Function.Surjective (Polynomial.map (Int.castRingHom (ZMod p))) :=
      Polynomial.map_surjective _ ZMod.intCast_surjective
    have hgm : g.Monic := hm g List.mem_cons_self
    have hgsm : gs.prod.Monic := monic_list_prod gs fun x hx => hm x (List.mem_cons_of_mem _ hx)
    obtain ⟨A, hAmap, -, hA⟩ := lifts_and_degree_eq_and_monic ((mem_lifts _).mpr (hsurj g)) hgm
    obtain ⟨B, hBmap, -, hB⟩ := lifts_and_degree_eq_and_monic
      ((mem_lifts _).mpr (hsurj gs.prod)) hgsm
    rw [List.pairwise_cons] at hpw
    have hcop : IsCoprime g gs.prod := isCoprime_list_prod g gs hpw.1
    obtain ⟨A', B', hA', hB', hAA, hBB, hFN⟩ := lift2 p k hp hk F A B hF hA
      (by rw [hAmap, hBmap, hFp, List.prod_cons]) (by rw [hAmap, hBmap]; exact hcop)
    obtain ⟨ls, hls, hlsp, hlsN⟩ := ih B' hB' (by rw [hBB, hBmap])
      (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hpw.2
    refine ⟨A' :: ls, ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hA'
      · exact hls l hl
    · rw [List.map_cons, hlsp, hAA, hAmap]
    · rw [List.map_cons, List.prod_cons, hlsN, hFN]

end W1

end Risch.NumField
