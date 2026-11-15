import Risch.NumField.Candidate
import Risch.NumField.Scale
import Risch.NumField.Patterns
import Risch.NumField.RemMonic

/-!
# ADR 0033 N1, S1: the soundness of `checkIrrZ`

`irreducible_of_checkIrrZ` (S1, the headline; signed off 2026-11-15): a monic `m ∈ ℚ[z]` accepted by
`checkIrrZ` is irreducible. Assembled from the stage lemmas S1a (`exists_int_factor`), S1b
(`natDegree_mem_subSums`), S1f (`eq_candidate`) and S1g (`remMonic_eq_zero_iff`).
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

namespace S1asm

/-- `mapM` in `Option`: the head of a successful run. -/
theorem mapM_cons_some {α β : Type*} {f : α → Option β} {a : α} {l : List α} {L : List β}
    (h : (a :: l).mapM f = some L) : ∃ b L', f a = some b ∧ l.mapM f = some L' ∧ L = b :: L' := by
  rw [List.mapM_cons] at h
  rcases ha : f a with _ | b
  · simp [ha] at h
  rcases hl : l.mapM f with _ | L'
  · simp [ha, hl] at h
  simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at h
  exact ⟨b, L', rfl, rfl, h.symm⟩

/-- `mapM` in `Option`: every output entry comes from an input entry. -/
theorem mapM_some_mem {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (L : List β), l.mapM f = some L → ∀ b ∈ L, ∃ a ∈ l, f a = some b
  | [], L, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, L, h => by
    obtain ⟨b', L', hb', hl, rfl⟩ := mapM_cons_some h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hb'⟩
    · obtain ⟨a', ha', h'⟩ := mapM_some_mem f l L' hl b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- The set of degrees `checkIrrZ` allows. -/
def allowedOf (n : ℕ) (pats : List (List ℕ)) : List ℕ :=
  (List.range n).filter fun d => 0 < d && pats.all fun pat => (subSums pat).contains d

/-- Unpacking `checkIrrZ`. -/
theorem checkIrrZ_unpack {m : PQ} {c : ZCert} (h : checkIrrZ m c = true) :
    m.leadingCoeff = 1 ∧ 1 ≤ m.natDegree ∧ (m.natDegree = 1 ∨
      (1 ≤ c.D ∧ (scaled m c.D).all (·.den == 1) = true ∧
        ∃ pc rest d0 ds, c.pats = pc :: rest ∧
          c.pats.mapM (checkModFac ((scaled m c.D).map (·.num))) = some (d0 :: ds) ∧
          ((allowedOf m.natDegree (d0 :: ds)).isEmpty = true ∨
           checkLift ((scaled m c.D).map (·.num)) m.natDegree (allowedOf m.natDegree (d0 :: ds))
             pc c.k c.lifts = true))) := by
  unfold checkIrrZ at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨⟨h4, h5⟩, h6⟩
  · exact Or.inl h3
  right
  refine ⟨h4, h5, ?_⟩
  split at h6
  · simp at h6
  · simp at h6
  · rename_i d0 ds hm
    simp only [Bool.or_eq_true] at h6
    rcases hp : c.pats with _ | ⟨pc, rest⟩
    · rw [hp] at hm; simp at hm
    · refine ⟨pc, rest, d0, ds, rfl, hp ▸ hm, ?_⟩
      rw [hp] at h6
      exact h6

/-- Unpacking `checkLift`'s exhaustion conjunct: every allowed small degree sum has a candidate with
a nonzero remainder. -/
theorem checkLift_exhaust {fz : List ℤ} {n : ℕ} {allowed : List ℕ} {pc : ModFac} {k : ℕ}
    {lifts : List (List ℤ)} (h : checkLift fz n allowed pc k lifts = true) [Fact (1 < pc.p ^ k)]
    (S : List ℕ) (hS : S.Sublist (List.range lifts.length))
    (hd : allowed.contains
      ((S.map fun j => ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).getD j 0).sum) = true)
    (h2 : 2 * (S.map fun j => ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).getD j 0).sum
      ≤ n) :
    (remMonic fz (candidate (pc.p ^ k) (lifts.map (polyZ (pc.p ^ k))) S)).any (· != 0) = true := by
  dsimp only [checkLift] at h
  split at h
  case isFalse => simp at h
  simp only [Bool.and_eq_true] at h
  have hall := h.2
  rw [List.all_eq_true] at hall
  have := hall S (List.mem_sublists.mpr hS)
  simp only [hd, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  exact this

/-- A candidate whose integer polynomial is monic ends in `1`. -/
theorem candidate_getLast_of_monic (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N)))
    (S : List ℕ) (hm : (toPolyZ (candidate N ls S)).Monic) :
    (candidate N ls S).getLast? = some 1 := by
  set G := (S.map fun j => ls.getD j 0).prod with hG
  have hlen : (candidate N ls S).length = G.natDegree + 1 := by
    show ((List.range (G.natDegree + 1)).map fun i => symRep N (G.coeff i)).length = _
    simp
  have hget : ∀ i, i < G.natDegree + 1 → (candidate N ls S).getD i 0 = symRep N (G.coeff i) := by
    intro i hi
    show ((List.range (G.natDegree + 1)).map fun i => symRep N (G.coeff i)).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hle : (toPolyZ (candidate N ls S)).natDegree ≤ G.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
      natDegree_toPolyZ_candidate_le N ls S i (by omega)
  by_cases h0 : symRep N (G.coeff G.natDegree) = 0
  · exfalso
    have hc : G.coeff G.natDegree = 0 := by rw [← symRep_cast N (G.coeff _), h0, Int.cast_zero]
    have hG0 : G.natDegree = 0 := by
      rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly] at hc
      have : (CPolynomial.toPoly G) = 0 := leadingCoeff_eq_zero.mp hc
      rw [CPolynomial.natDegree_toPoly, this, natDegree_zero]
    have hz : toPolyZ (candidate N ls S) = 0 := by
      rw [eq_C_of_natDegree_le_zero (p := toPolyZ (candidate N ls S)) (hG0 ▸ hle), coeff_toPolyZ,
        hget _ (by omega), ← hG0, h0, C_0]
    exact hm.ne_zero hz
  · have hne : (toPolyZ (candidate N ls S)).coeff G.natDegree ≠ 0 := by
      rw [coeff_toPolyZ, hget _ (by omega)]; exact h0
    have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle hne
    have h1 : (candidate N ls S).getD G.natDegree 0 = 1 := by
      rw [← coeff_toPolyZ, ← hnd]; exact hm.leadingCoeff
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), ← List.getD_eq_getElem _ 0, h1]

/-- The integer polynomial `fz` of a monic `m` with integral scaled coefficients has degree
`deg m`. -/
theorem natDegree_toPolyZ_fz {m : PQ} {D : ℕ} (hlc : m.leadingCoeff = 1) :
    (toPolyZ ((scaled m D).map (·.num))).natDegree = m.natDegree := by
  have hlen : ((scaled m D).map (·.num)).length = m.natDegree + 1 := by simp [scaled]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [coeff_toPolyZ, List.getD_eq_default _ _ (by omega)]
  · have hc : m.coeff m.natDegree = 1 := by
      rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly, ← leadingCoeff,
        ← CPolynomial.leadingCoeff_toPoly, hlc]
    rw [coeff_toPolyZ, List.getD_eq_getElem _ _ (by omega)]
    simp only [scaled, List.getElem_map, List.getElem_range, Nat.sub_self, pow_zero, mul_one, hc]
    decide

end S1asm

end Risch.NumField

namespace Risch.NumField

open S1asm

/-- **S1 (ADR 0033).** A monic `m ∈ ℚ[z]` accepted by `checkIrrZ` is irreducible. -/
theorem irreducible_of_checkIrrZ (m : PQ) (c : ZCert) (h : checkIrrZ m c = true) :
    Irreducible (CPolynomial.toPoly m) := by
  obtain ⟨hlc, h1, hrest⟩ := checkIrrZ_unpack h
  have hm : (CPolynomial.toPoly m).Monic := by
    rw [Monic.def, ← CPolynomial.leadingCoeff_toPoly]; exact hlc
  rcases hrest with hn1 | ⟨hD, hint, pc, rest, d0, ds, hpats, hmap, hall⟩
  · apply Polynomial.irreducible_of_degree_eq_one
    rw [show (1 : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) from rfl,
      degree_eq_iff_natDegree_eq hm.ne_zero, ← CPolynomial.natDegree_toPoly, hn1]
  by_contra hred
  obtain ⟨g, h', hg, hh, hgh, hg0, hh0⟩ := exists_int_factor m c.D hm hD hint hred h1
  set fz := (scaled m c.D).map (·.num) with hfz
  set n := m.natDegree with hndef
  have hdegF : (toPolyZ fz).natDegree = n := natDegree_toPolyZ_fz hlc
  -- the factor of degree at most `n / 2`
  obtain ⟨g₀, h₀, hg₀, hh₀, hgh₀, hg₀pos, hh₀pos, hsmall⟩ : ∃ g₀ h₀ : ℤ[X], g₀.Monic ∧ h₀.Monic ∧
      g₀ * h₀ = toPolyZ fz ∧ 0 < g₀.natDegree ∧ 0 < h₀.natDegree ∧ 2 * g₀.natDegree ≤ n := by
    have hd := hg.natDegree_mul hh
    rw [hgh, hdegF] at hd
    rcases le_total g.natDegree h'.natDegree with hle | hle
    · exact ⟨g, h', hg, hh, hgh, hg0, hh0, by omega⟩
    · exact ⟨h', g, hh, hg, by rw [mul_comm]; exact hgh, hh0, hg0, by omega⟩
  have hdsum : g₀.natDegree + h₀.natDegree = n := by
    rw [← hdegF, ← hgh₀, hg₀.natDegree_mul hh₀]
  -- its degree is allowed
  have hmem : g₀.natDegree ∈ allowedOf n (d0 :: ds) := by
    unfold allowedOf
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
    refine ⟨hg₀pos, fun pat hpat => ?_⟩
    obtain ⟨pc', _, hpc'⟩ := mapM_some_mem _ _ _ hmap pat hpat
    exact natDegree_mem_subSums hpc' hg₀ hh₀ hgh₀
  have hcl : checkLift fz n (allowedOf n (d0 :: ds)) pc c.k c.lifts = true := by
    rcases hall with he | hcl
    · exfalso
      rw [List.isEmpty_iff] at he
      rw [he] at hmem
      simp at hmem
    · exact hcl
  have hpc : checkModFac fz pc = some d0 := by
    rw [hpats] at hmap
    obtain ⟨b, L', hb, _, hL⟩ := mapM_cons_some hmap
    rw [List.cons.injEq] at hL
    rw [hb, hL.1]
  -- the candidate for `g₀`
  obtain ⟨S, hS, hfact, hcand, hsum⟩ :=
    eq_candidate hpc hcl hdegF.symm hg₀ hh₀ hgh₀ hsmall
  have hany := checkLift_exhaust hcl S hS (by rw [hsum, List.contains_iff_mem]; exact hmem)
    (by rw [hsum]; exact hsmall)
  have hlast := candidate_getLast_of_monic _ _ S (hcand ▸ hg₀)
  have hzero := (remMonic_eq_zero_iff fz _ hlast).mpr (by rw [hcand, ← hgh₀]; exact dvd_mul_right _ _)
  rw [List.any_eq_true] at hany
  rw [List.all_eq_true] at hzero
  obtain ⟨x, hx, hx0⟩ := hany
  have := hzero x hx
  simp only [bne_iff_ne, ne_eq] at hx0
  simp only [beq_iff_eq] at this
  exact hx0 this

end Risch.NumField

