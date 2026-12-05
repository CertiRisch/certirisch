import Risch.AlgC.M3.PrinOfInf3
import Risch.AlgC.M3.InfMatch3
import Risch.AlgC.M3.OrdInf3

/-!
# ADR 0060 stage S5a: `precPK3` gives `r′ < N′` at every listed place at infinity

`place_rows_iff` reads `θ_w` from `ys[r′]`, so `prinOfK3`'s completeness needs `r′ < #ys` (`HintInfK`'s fourth
conjunct). Under `prinOfK_spec3`'s hypotheses it follows from `precPK3`'s clause with `infReadK′` (§11w) and the
place check's uniformizer (`#ys ≥ 2`): the bound is at least `(n − 1)·r′ − e + 2` (the column `n − 1` has unknowns)
or `(n − 1)·r′ + 2` (it has none), and `r′ < e ≤ n`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Polynomial

/-- A column with unknowns bounds `infReadK`. -/
lemma infReadK_ge (n d E dδ : ℕ) (mn : ℤ) (i : ℕ) (hi : i < n)
    (hb : 0 ≤ (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n) :
    (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n + E * i ≤ infReadK n d E dδ mn := by
  unfold infReadK
  dsimp only
  set F : ℤ → ℤ → ℤ := fun a i =>
    if (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n < 0 then a
    else max a ((((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n + E * i) with hF
  have mono : ∀ (l : List ℤ) (a : ℤ), a ≤ l.foldl F a := by
    intro l; induction l with
    | nil => intro a; simp
    | cons j l ih =>
      intro a; rw [List.foldl_cons]
      refine le_trans ?_ (ih _)
      simp only [hF]; split_ifs
      · exact le_rfl
      · exact le_max_left _ _
  have key : ∀ (l : List ℤ) (a : ℤ), (i : ℤ) ∈ l →
      (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n + E * i ≤ l.foldl F a := by
    intro l; induction l with
    | nil => intro a h; simp at h
    | cons j l ih =>
      intro a h; rw [List.foldl_cons]
      rcases List.mem_cons.1 h with h | h
      · subst h
        refine le_trans ?_ (mono _ _)
        simp only [hF, if_neg (not_lt.2 hb)]
        exact le_max_right _ _
      · exact ih _ h
  exact key _ _ (by simp; omega)

/-- **The arithmetic:** `e·(infReadK′ − dδ) + m < N`, `m ≥ mn`, `N ≥ 2` give `r′ < N`. -/
theorem rp_lt_of_prec (n d E dδ N : ℕ) (mn mi : ℤ) (hn : 2 ≤ n) (hdE : d ≤ n * E) (hEd : n * E < d + n)
    (hmn : mn ≤ mi) (hN : 2 ≤ N)
    (h : ((n / Nat.gcd n d : ℕ) : ℤ) * (infReadK' n d E dδ mn - dδ) + mi < N) :
    (n * E - d) / Nat.gcd n d < N := by
  set g := Nat.gcd n d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨e, he⟩ : g ∣ n := Nat.gcd_dvd_left n d
  obtain ⟨β, hβ⟩ : g ∣ d := Nat.gcd_dvd_right n d
  have hgr : g ∣ n * E - d := Nat.dvd_sub (Dvd.dvd.mul_right (Nat.gcd_dvd_left n d) E) (Nat.gcd_dvd_right n d)
  obtain ⟨r, hr⟩ := hgr
  have hne : n / g = e := by rw [he, Nat.mul_div_cancel_left _ hg0]
  have hrq : (n * E - d) / g = r := by rw [hr, Nat.mul_div_cancel_left _ hg0]
  rw [hne] at h
  rw [hrq]
  -- `r < e`
  have hre : r < e := by
    have : g * r < g * e := by rw [← hr, ← he]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg0
  have hnZ : (n : ℤ) = g * e := by exact_mod_cast he
  have hdZ : (d : ℤ) = g * β := by exact_mod_cast hβ
  have hrZ : (n : ℤ) * E - d = g * r := by
    have : ((n * E - d : ℕ) : ℤ) = n * E - d := by push_cast [Nat.cast_sub hdE]; ring
    rw [← this]; exact_mod_cast hr
  have hK1 : ((E * (n - 1) : ℕ) : ℤ) ≤ infReadK' n d E dδ mn := le_max_right _ _
  set X : ℤ := ((n * dδ : ℕ) : ℤ) - g * mn - d * ((n - 1 : ℕ) : ℤ) with hX
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring
  have hnpos : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  -- a lower bound `e·(K − dδ) > (n − 1)·r − mn − e`
  have hlow : ((n - 1 : ℕ) : ℤ) * r - mn - e < (e : ℤ) * (infReadK' n d E dδ mn - dδ) := by
    by_cases hb : 0 ≤ X / n
    · have hK2 : X / n + E * ((n - 1 : ℕ) : ℤ) ≤ infReadK' n d E dδ mn :=
        le_trans (by exact_mod_cast infReadK_ge n d E dδ mn (n - 1) (by omega) hb) (le_max_left _ _)
      have hdiv : X - n < n * (X / n) := by
        have := Int.emod_lt_of_pos X hnpos
        have := Int.mul_ediv_add_emod X n
        linarith
      have h1 : (g : ℤ) * (((n - 1 : ℕ) : ℤ) * r - mn - e) < g * ((e : ℤ) * (infReadK' n d E dδ mn - dδ)) := by
        rw [hn1] at hK2 ⊢
        push_cast at hX
        have : (g : ℤ) * ((n - 1) * r) = (n - 1) * (n * E - d) := by rw [hrZ]; ring
        nlinarith
      exact lt_of_mul_lt_mul_left h1 hgZ.le
    · push Not at hb
      have hXn : X < 0 := by
        by_contra hX0; push Not at hX0
        exact absurd (Int.ediv_nonneg hX0 hnpos.le) (not_le.2 hb)
      have hK1' : (E : ℤ) * ((n : ℤ) - 1) ≤ infReadK' n d E dδ mn := by
        have := hK1; push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this; exact this
      have h1 : (g : ℤ) * (((n - 1 : ℕ) : ℤ) * r - mn) < g * ((e : ℤ) * (infReadK' n d E dδ mn - dδ)) := by
        rw [hn1]
        rw [hn1] at hX
        push_cast at hX
        have : (g : ℤ) * ((n - 1) * r) = (n - 1) * (n * E - d) := by rw [hrZ]; ring
        nlinarith
      have := lt_of_mul_lt_mul_left h1 hgZ.le
      linarith
  have hN' : ((n - 1 : ℕ) : ℤ) * r - e + 2 ≤ N := by
    generalize (e : ℤ) * (infReadK' n d E dδ mn - dδ) = Y at h hlow
    generalize ((n - 1 : ℕ) : ℤ) * r = Z at hlow ⊢
    omega
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · omega
  · have hen : e ≤ n := by rw [he]; exact Nat.le_mul_of_pos_left e hg0
    have hn3 : 3 ≤ n := by omega
    rw [hn1] at hN'
    have : (r : ℤ) + 1 ≤ ((n : ℤ) - 1) * r - e + 2 := by
      have h2 : (2 : ℤ) ≤ r := by exact_mod_cast hr2
      have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
      have h4 : (e : ℤ) ≤ n := by exact_mod_cast hen
      nlinarith
    omega

section Supp

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : Risch.AlgC.IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "tp" => CPolynomial.toPoly

/-- **`precPK3` gives `r′ < N′`** at every listed place at infinity (`HintInfK`'s fourth conjunct, for
`prinOfK3`'s completeness). -/
theorem hlen_of_precPK3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    {m : Mults} (hm : Risch.GC.K.checkMults s m = true) (hp : precPK3 C s m = true)
    (i : ℕ) (hi : i < s.inf.places.length) :
    (infArith C.n f.natDegree).2.2.2 < (s.inf.places[i]).ys.length := by
  have hn2 := Risch.G5.K.two_le_n_of_superFK hf
  obtain ⟨-, -, hinf⟩ := Risch.GC.K.checkMults_spec hm
  have hi' : i < m.inf.length := by omega
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.getElem_mem hi))
  have hX : tp s.inf.π = X := by rw [hs.piInf, pXK, CPolynomial.X_toPoly]
  have : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨w, -, -, -, huniq, -⟩ :=
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  obtain ⟨ε, hε, hval⟩ := (huniq w).2 rfl
  have hWe : (s.inf.places[i]).e = C.n / Nat.gcd C.n f.natDegree := wi_e_eq hε pc hf hX w hval
  have hN : 2 ≤ (s.inf.places[i]).ys.length := by have := pc.unif.1; omega
  -- `precPK3`'s clause at place `i`
  simp only [precPK3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  have hmem : (s.inf.places[i], m.inf[i]) ∈ s.inf.places.zip m.inf :=
    List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
  have hc := hp.2 _ hmem
  simp only [hf, Option.getD_some] at hc
  rw [hWe] at hc
  have hE := infExp_eq_of_superF hf
  rw [hE] at hc
  have h1 := Nat.div_add_mod (f.natDegree + C.n - 1) C.n
  have h2 := Nat.mod_lt (f.natDegree + C.n - 1) (show 0 < C.n by omega)
  have hdE : f.natDegree ≤ C.n * ((f.natDegree + C.n - 1) / C.n) := by
    generalize C.n * ((f.natDegree + C.n - 1) / C.n) = P at h1 ⊢
    omega
  have hEd : C.n * ((f.natDegree + C.n - 1) / C.n) < f.natDegree + C.n := by
    generalize C.n * ((f.natDegree + C.n - 1) / C.n) = P at h1 ⊢
    omega
  exact rp_lt_of_prec C.n f.natDegree _ _ _ _ _ hn2 hdE hEd (minInf_le _ _ (List.getElem_mem hi')) hN hc

end Supp

end Risch.AlgC.M3
