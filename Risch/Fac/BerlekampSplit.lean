import Risch.Fac.BerlekampAlg

/-!
# F1a: Berlekamp's splitting is complete (ADR 0052 F-S1)

For `f` monic squarefree over `𝔽_p` (GCL §8.4, pp. 347–352):

* an element `b` of the Berlekamp subalgebra (`f ∣ b^p − b`) is constant modulo each irreducible
  factor `g` of `f` (`exists_residue`: `X^p − X = Π_c (X − c)`);
* two distinct irreducible factors are separated by some basis polynomial (`exists_separating`:
  a Chinese-remainder element of the subalgebra, which the basis spans);
* the basis has at least as many elements as `f` has irreducible factors (`card_factors_le`);
* `berlekamp`'s loop keeps the product and refines the factors, so it ends with irreducible
  factors (`berlekamp_spec`, F-S1).
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

section Split

variable (p : ℕ) [Fact p.Prime]

/-- `X^p − X = Π_{c ∈ 𝔽_p} (X − c)`. -/
theorem X_pow_sub_X_eq_prod :
    (X ^ p - X : (ZMod p)[X]) = ((Finset.univ : Finset (ZMod p)).val.map fun a => X - C a).prod := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [hcard] at hroots
  rw [← hroots]
  refine (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ?_ ?_).symm
  · exact (monic_X_pow p).sub_of_left (by
      rw [degree_X, degree_X_pow]; exact_mod_cast hp1)
  · rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp1]
    simp [hcard]

/-- **(L1)** An element of the Berlekamp subalgebra is constant modulo an irreducible factor. -/
theorem exists_residue (g b : (ZMod p)[X]) (hg : Irreducible g) (hgb : g ∣ b ^ p - b) :
    ∃ c : ZMod p, g ∣ b - C c := by
  have hprod : b ^ p - b = ((Finset.univ : Finset (ZMod p)).val.map fun a => b - C a).prod := by
    have := congrArg (aeval b) (X_pow_sub_X_eq_prod p)
    rw [map_sub, map_pow, aeval_X, map_multiset_prod, Multiset.map_map] at this
    rw [this]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp [Function.comp, aeval_C]
  rw [hprod] at hgb
  obtain ⟨a, -, ha⟩ := Prime.exists_mem_multiset_map_dvd hg.prime hgb
  exact ⟨a, ha⟩

/-- **(L2)** The residue constant is unique (for a non-unit modulus). -/
theorem residue_unique (g b : (ZMod p)[X]) (hg : ¬ IsUnit g) {c c' : ZMod p}
    (h1 : g ∣ b - C c) (h2 : g ∣ b - C c') : c = c' := by
  by_contra hne
  have hd : g ∣ C (c' - c) := by
    have := dvd_sub h1 h2
    rwa [show b - C c - (b - C c') = C (c' - c) by rw [C_sub]; ring] at this
  exact hg (isUnit_of_dvd_unit hd (isUnit_C.2 (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne)))))

/-- **(L3) A Chinese-remainder element** of the Berlekamp subalgebra for the irreducible factor
`g` of the squarefree `F`: `≡ 1 (mod g)`, `≡ 0` modulo every other irreducible factor. -/
theorem exists_crt (F g : (ZMod p)[X]) (hF0 : F ≠ 0) (hsq : Squarefree F) (hg : Irreducible g)
    (hgF : g ∣ F) :
    ∃ e : (ZMod p)[X], e.degree < F.natDegree ∧ F ∣ e ^ p - e ∧ g ∣ e - 1 ∧
      ∀ g', Irreducible g' → g' ∣ F → ¬ Associated g' g → g' ∣ e := by
  obtain ⟨H, hH⟩ := hgF
  have hcop : IsCoprime g H := by
    rw [hg.coprime_iff_not_dvd]
    intro hd
    exact hg.not_isUnit (hsq g (by rw [hH]; exact mul_dvd_mul_left g hd))
  obtain ⟨u, w, huw⟩ := hcop
  set e0 := w * H with he0
  set e := e0 % F with he
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hg1 : g ∣ e0 - 1 := ⟨-u, by linear_combination huw⟩
  have he0p : F ∣ e0 ^ p - e0 := by
    rw [hH]
    refine IsCoprime.mul_dvd ⟨u, w, huw⟩ ?_ ?_
    · have h1 : e0 - 1 ∣ e0 ^ p - 1 := by
        have := sub_dvd_pow_sub_pow e0 1 p; rwa [one_pow] at this
      have : e0 ^ p - e0 = (e0 ^ p - 1) - (e0 - 1) := by ring
      rw [this]; exact dvd_sub (hg1.trans h1) hg1
    · have : e0 ^ p - e0 = e0 * (e0 ^ (p - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp1]
      rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_left H w) _
  have hFe : F ∣ e0 - e := by
    have := EuclideanDomain.div_add_mod e0 F
    exact ⟨e0 / F, by rw [he]; linear_combination (-1 : (ZMod p)[X]) * this⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [he, ← degree_eq_natDegree hF0]; exact degree_mod_lt _ hF0
  · have : e ^ p - e = (e0 ^ p - e0) - ((e0 ^ p - e ^ p) - (e0 - e)) := by ring
    rw [this]
    exact dvd_sub he0p (dvd_sub (hFe.trans (sub_dvd_pow_sub_pow _ _ _)) hFe)
  · have : e - 1 = (e0 - 1) - (e0 - e) := by ring
    rw [this]
    exact dvd_sub hg1 ((Dvd.intro H hH.symm).trans hFe)
  · intro g' hg' hg'F hna
    have hg'H : g' ∣ H := by
      rw [hH] at hg'F
      rcases hg'.prime.dvd_or_dvd hg'F with h | h
      · exact absurd (hg'.associated_of_dvd hg h) hna
      · exact h
    have : e = e0 - (e0 - e) := by ring
    rw [this]
    exact dvd_sub (hg'H.trans (dvd_mul_left H w)) (hg'F.trans hFe)

/-- **(L4) Separation.** Two non-associated irreducible factors of the squarefree `f` are
separated by some basis polynomial `b`: `gi ∣ b − c` and `gj ∤ b − c` for some constant `c`. -/
theorem exists_separating (f : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic)
    (hsq : Squarefree (CPolynomial.toPoly f)) (gi gj : (ZMod p)[X]) (hi : Irreducible gi)
    (hj : Irreducible gj) (hiF : gi ∣ CPolynomial.toPoly f) (hjF : gj ∣ CPolynomial.toPoly f)
    (hne : ¬ Associated gj gi) :
    ∃ b ∈ bpolys p f, ∃ c : ZMod p, gi ∣ CPolynomial.toPoly b - C c ∧
      ¬ gj ∣ CPolynomial.toPoly b - C c := by
  by_contra hcon
  push Not at hcon
  set F := CPolynomial.toPoly f
  have hnF : F.natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  let S : Submodule (ZMod p) (ZMod p)[X] :=
    { carrier := {a | ∃ c : ZMod p, gi ∣ a - C c ∧ gj ∣ a - C c}
      add_mem' := by
        rintro a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
        refine ⟨c + d, ?_, ?_⟩
        · have := dvd_add h1 h3; rwa [show a - C c + (b - C d) = a + b - C (c + d) by
            rw [C_add]; ring] at this
        · have := dvd_add h2 h4; rwa [show a - C c + (b - C d) = a + b - C (c + d) by
            rw [C_add]; ring] at this
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro k a ⟨c, h1, h2⟩
        refine ⟨k * c, ?_, ?_⟩
        · have := dvd_mul_of_dvd_right h1 (C k)
          rwa [show C k * (a - C c) = k • a - C (k * c) by rw [C_mul, smul_eq_C_mul]; ring] at this
        · have := dvd_mul_of_dvd_right h2 (C k)
          rwa [show C k * (a - C c) = k • a - C (k * c) by rw [C_mul, smul_eq_C_mul]; ring] at this }
  have hspan : Submodule.span (ZMod p) {x | ∃ b ∈ bpolys p f, x = CPolynomial.toPoly b} ≤ S := by
    rw [Submodule.span_le]
    rintro x ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := exists_residue p gi _ hi (hiF.trans (bpolys_mem p f hm b hb))
    exact ⟨c, hc, hcon b hb c hc⟩
  obtain ⟨e, hdeg, hep, he1, he0⟩ := exists_crt p F gi hm.ne_zero hsq hi hiF
  obtain ⟨c, hc1, hc2⟩ := hspan (bpolys_span p f hm e (by rw [← hnF]; exact hdeg) hep)
  have h1 : c = 1 := residue_unique p gi e hi.not_isUnit hc1 (by rw [C_1]; exact he1)
  have h0 : c = 0 := residue_unique p gj e hj.not_isUnit hc2 (by rw [C_0, sub_zero]; exact he0 gj hj hjF hne)
  exact one_ne_zero (h1.symm.trans h0)

/-- **(L5) The count.** `f` has at most as many irreducible factors as `berlekamp` has basis
polynomials: the Chinese-remainder elements, one per factor, are independent and lie in the span
of the basis (B2). -/
theorem card_factors_le (f : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic)
    (hsq : Squarefree (CPolynomial.toPoly f)) :
    (normalizedFactors (CPolynomial.toPoly f)).card ≤ (bpolys p f).length := by
  classical
  set F := CPolynomial.toPoly f with hFdef
  have hnF : F.natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  set N := (normalizedFactors F).toFinset with hN
  have hmemN : ∀ q ∈ N, Irreducible q ∧ q ∣ F ∧ normalize q = q := fun q hq => by
    rw [hN, Multiset.mem_toFinset] at hq
    exact ⟨irreducible_of_normalized_factor q hq, dvd_of_mem_normalizedFactors hq,
      normalize_normalized_factor q hq⟩
  have hE : ∀ q : N, ∃ e : (ZMod p)[X], e.degree < F.natDegree ∧ F ∣ e ^ p - e ∧ (q : (ZMod p)[X]) ∣ e - 1 ∧
      ∀ g', Irreducible g' → g' ∣ F → ¬ Associated g' q → g' ∣ e := fun q =>
    exists_crt p F q hm.ne_zero hsq (hmemN q q.2).1 (hmemN q q.2).2.1
  choose E hEdeg hEp hE1 hE0 using hE
  -- the span of the basis
  set T : Finset (ZMod p)[X] := ((bpolys p f).map CPolynomial.toPoly).toFinset with hT
  set W := Submodule.span (ZMod p) (T : Set (ZMod p)[X]) with hW
  have hset : {x | ∃ b ∈ bpolys p f, x = CPolynomial.toPoly b} = (T : Set (ZMod p)[X]) := by
    ext x; simp [hT, eq_comm]
  have hEW : ∀ q, E q ∈ W := fun q => by
    rw [hW, ← hset]; exact bpolys_span p f hm (E q) (by rw [← hnF]; exact hEdeg q) (hEp q)
  -- independence
  have hind : LinearIndependent (ZMod p) E := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q0
    have hq0 := hmemN q0 q0.2
    have hd : (q0 : (ZMod p)[X]) ∣ ∑ q, (g q • E q - if q = q0 then C (g q) else 0) := by
      refine Finset.dvd_sum fun q _ => ?_
      by_cases hq : q = q0
      · rw [iteP hq, smul_eq_C_mul, show C (g q) * E q - C (g q) = C (g q) * (E q - 1) by ring]
        exact dvd_mul_of_dvd_right (hq ▸ hE1 q) _
      · rw [iteN hq, sub_zero, smul_eq_C_mul]
        refine dvd_mul_of_dvd_right (hE0 q _ hq0.1 hq0.2.1 fun ha => hq ?_) _
        exact Subtype.ext (ha.eq_of_normalized hq0.2.2 (hmemN q q.2).2.2).symm
    rw [Finset.sum_sub_distrib, hg, Finset.sum_ite_eq', iteP (Finset.mem_univ _), zero_sub,
      dvd_neg] at hd
    by_contra hne
    exact hq0.1.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.2 (isUnit_iff_ne_zero.2 hne)))
  -- the count
  have : FiniteDimensional (ZMod p) W := FiniteDimensional.span_finset (ZMod p) T
  let E' : N → W := fun q => ⟨E q, hEW q⟩
  have hind' : LinearIndependent (ZMod p) E' := LinearIndependent.of_comp W.subtype hind
  have h1 := hind'.fintype_card_le_finrank
  have h2 : Module.finrank (ZMod p) W ≤ T.card := finrank_span_finset_le_card T
  have h3 : T.card ≤ (bpolys p f).length := by
    rw [hT]; exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  have h4 : (normalizedFactors F).card = Fintype.card N := by
    rw [Fintype.card_coe, hN, Multiset.toFinset_card_of_nodup]
    exact (squarefree_iff_nodup_normalizedFactors hm.ne_zero).1 hsq
  omega

/-- `berlekamp`'s refinement of one factor `g` by `gcd(g, v − s)` (F-D1's body). -/
def splitOne (v : Poly (ZMod p)) (s : ZMod p) (g : Poly (ZMod p)) : List (Poly (ZMod p)) :=
  if g.natDegree ≤ 1 then [g] else
  let h := fgcd p g (v - CPolynomial.C s)
  if 0 < h.natDegree && h.natDegree < g.natDegree then [h, fmonic p (g / h)] else [g]

/-- `g` divides `v − s` or is coprime to it. -/
def Sep (v : Poly (ZMod p)) (s : ZMod p) (g : Poly (ZMod p)) : Prop :=
  CPolynomial.toPoly g ∣ CPolynomial.toPoly v - C s ∨
    IsCoprime (CPolynomial.toPoly g) (CPolynomial.toPoly v - C s)

theorem sep_of_dvd {v : Poly (ZMod p)} {s : ZMod p} {g g' : Poly (ZMod p)}
    (h : CPolynomial.toPoly g' ∣ CPolynomial.toPoly g) (hs : Sep p v s g) : Sep p v s g' := by
  rcases hs with hs | hs
  · exact Or.inl (h.trans hs)
  · exact Or.inr (hs.of_isCoprime_of_dvd_left h)

theorem isCoprime_of_gcd_isUnit (a b : (ZMod p)[X]) (h : IsUnit (EuclideanDomain.gcd a b)) :
    IsCoprime a b := by
  obtain ⟨u, hu⟩ := h
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA a b, ↑u⁻¹ * EuclideanDomain.gcdB a b, ?_⟩
  have := EuclideanDomain.gcd_eq_gcd_ab a b
  rw [← hu] at this
  calc ↑u⁻¹ * EuclideanDomain.gcdA a b * a + ↑u⁻¹ * EuclideanDomain.gcdB a b * b
      = ↑u⁻¹ * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = 1 := by rw [← this, Units.inv_mul]

/-- **One factor's refinement**: the pieces multiply to `g`, are monic of positive degree, divide
`g`, and each divides `v − s` or is coprime to it. -/
theorem splitOne_spec (F : (ZMod p)[X]) (hsq : Squarefree F) (v : Poly (ZMod p)) (s : ZMod p)
    (g : Poly (ZMod p)) (hgm : (CPolynomial.toPoly g).Monic)
    (hgd : 0 < (CPolynomial.toPoly g).natDegree) (hgF : CPolynomial.toPoly g ∣ F) :
    ((splitOne p v s g).map CPolynomial.toPoly).prod = CPolynomial.toPoly g ∧
      ∀ g' ∈ splitOne p v s g, (CPolynomial.toPoly g').Monic ∧
        0 < (CPolynomial.toPoly g').natDegree ∧ CPolynomial.toPoly g' ∣ CPolynomial.toPoly g ∧
        Sep p v s g' := by
  classical
  set G := CPolynomial.toPoly g with hG
  set Xv := CPolynomial.toPoly v - C s with hXv
  have hXv' : CPolynomial.toPoly (v - CPolynomial.C s) = Xv := by
    rw [CPolynomial.toPoly_sub, CPolynomial.C_toPoly]
  have hnd : g.natDegree = G.natDegree := CPolynomial.natDegree_toPoly g
  have hsingle : ((([g] : List (Poly (ZMod p))).map CPolynomial.toPoly).prod = G) := by simp [hG]
  unfold splitOne
  by_cases h1 : g.natDegree ≤ 1
  · rw [iteP h1]
    refine ⟨hsingle, fun g' hg' => ?_⟩
    rw [List.mem_singleton.1 hg']
    refine ⟨hgm, hgd, dvd_rfl, ?_⟩
    have hirr : Irreducible G := irreducible_of_degree_eq_one (by
      rw [degree_eq_natDegree hgm.ne_zero]; exact_mod_cast (by omega : G.natDegree = 1))
    by_cases hd : G ∣ Xv
    · exact Or.inl hd
    · exact Or.inr ((hirr.coprime_iff_not_dvd).2 hd)
  · rw [iteN h1]
    simp only
    set h := fgcd p g (v - CPolynomial.C s) with hh
    set EG := EuclideanDomain.gcd G Xv with hEG
    have hH : CPolynomial.toPoly h = normalize EG := by
      rw [hh, fgcd, CPolynomial.normXgcd_fst_toPoly, hXv']
    have hEG0 : EG ≠ 0 := fun h0 => hgm.ne_zero ((EuclideanDomain.gcd_eq_zero_iff).1 h0).1
    have hHm : (CPolynomial.toPoly h).Monic := by rw [hH]; exact monic_normalize hEG0
    have hHG : CPolynomial.toPoly h ∣ G := by
      rw [hH, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_left _ _
    have hHX : CPolynomial.toPoly h ∣ Xv := by
      rw [hH, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_right _ _
    have hhd : h.natDegree = (CPolynomial.toPoly h).natDegree := CPolynomial.natDegree_toPoly h
    by_cases h2 : (0 < h.natDegree && h.natDegree < g.natDegree) = true
    · rw [iteP h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      set H := CPolynomial.toPoly h
      set Q := G / H with hQ
      have hGHQ : H * Q = G := EuclideanDomain.mul_div_cancel' hHm.ne_zero hHG
      have hQm : Q.Monic := hHm.of_mul_monic_left (by rw [hGHQ]; exact hgm)
      have hdiv : CPolynomial.toPoly (g / h) = Q := by
        rw [show g / h = g.div h from rfl, CPolynomial.div_toPoly_eq_div]
      have hfm : CPolynomial.toPoly (fmonic p (g / h)) = Q := by
        rw [fmonic, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly,
          hdiv, hQm.leadingCoeff, inv_one, C_1, one_mul]
      have hdegs : G.natDegree = H.natDegree + Q.natDegree := by
        rw [← hGHQ, hHm.natDegree_mul hQm]
      refine ⟨?_, fun g' hg' => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hfm]
        exact hGHQ
      · rcases List.mem_cons.1 hg' with heq | hg'
        · rw [heq]; exact ⟨hHm, by rw [← hhd]; exact h2.1, hHG, Or.inl hHX⟩
        · rw [List.mem_singleton.1 hg']
          unfold Sep
          rw [hfm]
          refine ⟨hQm, by omega, ⟨H, by rw [← hGHQ, mul_comm]⟩, Or.inr ?_⟩
          apply isCoprime_of_gcd_isUnit p
          apply hsq
          have hdQ : EuclideanDomain.gcd Q Xv ∣ Q := EuclideanDomain.gcd_dvd_left _ _
          have hdX : EuclideanDomain.gcd Q Xv ∣ Xv := EuclideanDomain.gcd_dvd_right _ _
          have hdG : EuclideanDomain.gcd Q Xv ∣ G := hdQ.trans ⟨H, by rw [← hGHQ, mul_comm]⟩
          have hdEG : EuclideanDomain.gcd Q Xv ∣ EG := EuclideanDomain.dvd_gcd hdG hdX
          have hdH : EuclideanDomain.gcd Q Xv ∣ H := by
            rw [hH]; exact hdEG.trans (normalize_associated EG).symm.dvd
          have hHQF : H * Q ∣ F := by rw [hGHQ]; exact hgF
          exact (mul_dvd_mul hdH hdQ).trans hHQF
    · rw [iteN h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h2
      refine ⟨hsingle, fun g' hg' => ?_⟩
      rw [List.mem_singleton.1 hg']
      refine ⟨hgm, hgd, dvd_rfl, ?_⟩
      by_cases h0 : h.natDegree = 0
      · right
        apply isCoprime_of_gcd_isUnit p
        have h1' : CPolynomial.toPoly h = 1 := eq_one_of_monic_natDegree_zero hHm (by omega)
        rw [hH] at h1'
        exact normalize_eq_one.1 h1'
      · left
        have := eq_of_monic_of_dvd_of_natDegree_le hHm hgm hHG (by rw [← hhd, ← hnd]; exact h2 (by omega))
        show G ∣ Xv
        rw [this]; exact hHX

/-- The residues `0, …, p − 1`, as `berlekamp`'s inner loop runs over them (F-D1's body:
`List.range p` read in `ZMod p`). -/
def resList : List (ZMod p) := do let a ← List.range p; pure (a : ZMod p)

theorem mem_resList (c : ZMod p) : c ∈ resList p := by
  simp only [resList, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton]
  exact ⟨c.val, ZMod.val_lt c, (ZMod.natCast_zmod_val c).symm⟩

/-- `berlekamp`'s inner step (F-D1's body). -/
def innerStep (r : ℕ) (v : Poly (ZMod p)) (facs : List (Poly (ZMod p))) (s : ZMod p) :
    List (Poly (ZMod p)) :=
  if r ≤ facs.length then facs else facs.flatMap (splitOne p v s)

theorem berlekamp_eq (f : Poly (ZMod p)) (hn : 2 ≤ f.natDegree) :
    berlekamp p f = (bpolys p f).foldl (fun facs v =>
      (resList p).foldl (innerStep p (bpolys p f).length v) facs) [fmonic p f] := by
  unfold berlekamp
  rw [iteN (by omega)]
  rfl

/-- A factorization of `F` into monic factors of positive degree. -/
structure Good (F : (ZMod p)[X]) (facs : List (Poly (ZMod p))) : Prop where
  prod : (facs.map CPolynomial.toPoly).prod = F
  mon : ∀ g ∈ facs, (CPolynomial.toPoly g).Monic ∧ 0 < (CPolynomial.toPoly g).natDegree

theorem Good.dvd {F : (ZMod p)[X]} {facs : List (Poly (ZMod p))} (h : Good p F facs) :
    ∀ g ∈ facs, CPolynomial.toPoly g ∣ F := fun g hg => by
  rw [← h.prod]; exact List.dvd_prod (List.mem_map_of_mem hg)

theorem prod_map_flatMap (facs : List (Poly (ZMod p))) (sp : Poly (ZMod p) → List (Poly (ZMod p))) :
    ((facs.flatMap sp).map CPolynomial.toPoly).prod =
      (facs.map fun g => ((sp g).map CPolynomial.toPoly).prod).prod := by
  induction facs with
  | nil => simp
  | cons a t ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih]; simp

/-- **One refinement pass** over all factors. -/
theorem good_flatMap (F : (ZMod p)[X]) (hsq : Squarefree F) (facs : List (Poly (ZMod p)))
    (h : Good p F facs) (v : Poly (ZMod p)) (s : ZMod p) :
    Good p F (facs.flatMap (splitOne p v s)) ∧
      (∀ g' ∈ facs.flatMap (splitOne p v s), ∃ g ∈ facs,
        CPolynomial.toPoly g' ∣ CPolynomial.toPoly g) ∧
      ∀ g' ∈ facs.flatMap (splitOne p v s), Sep p v s g' := by
  have hsp := fun g (hg : g ∈ facs) =>
    splitOne_spec p F hsq v s g (h.mon g hg).1 (h.mon g hg).2 (h.dvd p g hg)
  refine ⟨⟨?_, fun g' hg' => ?_⟩, fun g' hg' => ?_, fun g' hg' => ?_⟩
  · rw [prod_map_flatMap, ← h.prod]
    congr 1
    exact List.map_congr_left fun g hg => (hsp g hg).1
  · obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
    exact ⟨((hsp g hg).2 g' hg').1, ((hsp g hg).2 g' hg').2.1⟩
  · obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
    exact ⟨g, hg, ((hsp g hg).2 g' hg').2.2.1⟩
  · obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
    exact ((hsp g hg).2 g' hg').2.2.2

/-- The loop invariant: a good factorization that either reached `r` factors or is separated by
every processed pair `(v, s)`. -/
def LInv (F : (ZMod p)[X]) (r : ℕ) (D : Poly (ZMod p) → ZMod p → Prop) (facs : List (Poly (ZMod p))) :
    Prop :=
  Good p F facs ∧ (r ≤ facs.length ∨ ∀ v s, D v s → ∀ g ∈ facs, Sep p v s g)

theorem linv_inner (F : (ZMod p)[X]) (hsq : Squarefree F) (r : ℕ) (D : Poly (ZMod p) → ZMod p → Prop)
    (facs : List (Poly (ZMod p))) (h : LInv p F r D facs) (v : Poly (ZMod p)) (s : ZMod p) :
    LInv p F r (fun v' s' => D v' s' ∨ (v' = v ∧ s' = s)) (innerStep p r v facs s) := by
  unfold innerStep
  by_cases hr : r ≤ facs.length
  · rw [iteP hr]; exact ⟨h.1, Or.inl hr⟩
  · rw [iteN hr]
    obtain ⟨hg, href, hsep⟩ := good_flatMap p F hsq facs h.1 v s
    have hold := h.2.resolve_left hr
    refine ⟨hg, Or.inr fun v' s' hD g' hg' => ?_⟩
    rcases hD with hD | ⟨rfl, rfl⟩
    · obtain ⟨g, hgm, hdvd⟩ := href g' hg'
      exact sep_of_dvd p hdvd (hold v' s' hD g hgm)
    · exact hsep g' hg'

theorem linv_outer (F : (ZMod p)[X]) (hsq : Squarefree F) (r : ℕ) (v : Poly (ZMod p)) :
    ∀ (L : List (ZMod p)) (D : Poly (ZMod p) → ZMod p → Prop) (facs : List (Poly (ZMod p))),
      LInv p F r D facs →
      LInv p F r (fun v' s' => D v' s' ∨ (v' = v ∧ s' ∈ L)) (L.foldl (innerStep p r v) facs) := by
  intro L
  induction L with
  | nil =>
    intro D facs h
    exact ⟨h.1, h.2.imp id fun hs v' s' hD => hs v' s' (hD.resolve_right (by simp))⟩
  | cons c L ih =>
    intro D facs h
    rw [List.foldl_cons]
    have := ih _ _ (linv_inner p F hsq r D facs h v c)
    refine ⟨this.1, this.2.imp id fun hs v' s' hD => hs v' s' ?_⟩
    rcases hD with hD | ⟨rfl, hs'⟩
    · exact Or.inl (Or.inl hD)
    · rcases List.mem_cons.1 hs' with rfl | hs'
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr ⟨rfl, hs'⟩

theorem linv_basis (F : (ZMod p)[X]) (hsq : Squarefree F) (r : ℕ) :
    ∀ (bs : List (Poly (ZMod p))) (D : Poly (ZMod p) → ZMod p → Prop) (facs : List (Poly (ZMod p))),
      LInv p F r D facs →
      LInv p F r (fun v' s' => D v' s' ∨ (v' ∈ bs ∧ s' ∈ resList p))
        (bs.foldl (fun facs v => (resList p).foldl (innerStep p r v) facs) facs) := by
  intro bs
  induction bs with
  | nil =>
    intro D facs h
    exact ⟨h.1, h.2.imp id fun hs v' s' hD => hs v' s' (hD.resolve_right (by simp))⟩
  | cons b bs ih =>
    intro D facs h
    rw [List.foldl_cons]
    have := ih _ _ (linv_outer p F hsq r b (resList p) D facs h)
    refine ⟨this.1, this.2.imp id fun hs v' s' hD => hs v' s' ?_⟩
    rcases hD with hD | ⟨hm, hs'⟩
    · exact Or.inl (Or.inl hD)
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact Or.inl (Or.inr ⟨rfl, hs'⟩)
      · exact Or.inr ⟨hm, hs'⟩

theorem card_nf_pos (G : (ZMod p)[X]) (hm : G.Monic) (hd : 0 < G.natDegree) :
    0 < (normalizedFactors G).card := by
  by_contra h0
  have h : normalizedFactors G = 0 := Multiset.card_eq_zero.1 (by omega)
  have ha := prod_normalizedFactors hm.ne_zero
  rw [h, Multiset.prod_zero] at ha
  have := natDegree_eq_zero_of_isUnit (associated_one_iff_isUnit.1 ha.symm)
  omega

theorem irr_of_card_nf_one (G : (ZMod p)[X]) (h0 : G ≠ 0) (h : (normalizedFactors G).card = 1) :
    Irreducible G := by
  obtain ⟨q, hq⟩ := Multiset.card_eq_one.1 h
  have ha := prod_normalizedFactors h0
  rw [hq, Multiset.prod_singleton] at ha
  exact ha.irreducible (irreducible_of_normalized_factor q (by rw [hq]; exact Multiset.mem_singleton_self q))

theorem card_nf_prod (facs : List (Poly (ZMod p))) (h0 : ∀ g ∈ facs, CPolynomial.toPoly g ≠ 0) :
    (normalizedFactors (facs.map CPolynomial.toPoly).prod).card =
      (facs.map fun g => (normalizedFactors (CPolynomial.toPoly g)).card).sum := by
  induction facs with
  | nil => simp
  | cons a t ih =>
    have ht : (t.map CPolynomial.toPoly).prod ≠ 0 := by
      exact List.prod_ne_zero fun hm => by
        obtain ⟨g, hg, h⟩ := List.mem_map.1 hm
        exact h0 g (List.mem_cons_of_mem _ hg) h
    rw [List.map_cons, List.prod_cons, normalizedFactors_mul (h0 a List.mem_cons_self) ht,
      Multiset.card_add, ih fun g hg => h0 g (List.mem_cons_of_mem _ hg), List.map_cons,
      List.sum_cons]

theorem eq_one_of_sum_le {α : Type*} (l : List α) (c : α → ℕ) (h1 : ∀ x ∈ l, 1 ≤ c x)
    (hs : (l.map c).sum ≤ l.length) : ∀ x ∈ l, c x = 1 := by
  have hge : ∀ l' : List α, (∀ x ∈ l', 1 ≤ c x) → l'.length ≤ (l'.map c).sum := by
    intro l' h
    induction l' with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := h a List.mem_cons_self
      have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      omega
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hs
    have ha := h1 a List.mem_cons_self
    have ht := hge t fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) (by omega) x hx

theorem nodup_of_squarefree (l : List (Poly (ZMod p)))
    (hu : ∀ g ∈ l, ¬ IsUnit (CPolynomial.toPoly g))
    (hsq : Squarefree (l.map CPolynomial.toPoly).prod) : l.Nodup := by
  classical
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons] at hsq
    refine List.nodup_cons.2 ⟨fun ha => ?_, ih (fun g hg => hu g (List.mem_cons_of_mem _ hg))
      hsq.of_mul_right⟩
    have he := List.prod_map_erase CPolynomial.toPoly ha
    apply hu a List.mem_cons_self
    apply hsq
    rw [← he, ← mul_assoc]
    exact dvd_mul_right _ _

/-- **F-S1.** Berlekamp is correct: for `p` prime and `f` monic squarefree of degree `≥ 1` over
`𝔽_p`, the factors are monic irreducible, pairwise distinct, with product `f`. (`1 ≤ deg f` is
needed: `berlekamp p 1 = [1]`, and `1` is not irreducible; review H-1.) -/
theorem berlekamp_spec (f : Poly (ZMod p)) (hf : f.leadingCoeff = 1)
    (hdeg : 1 ≤ f.natDegree) (hsq : Squarefree (CPolynomial.toPoly f)) :
    (berlekamp p f).prod = f ∧ (berlekamp p f).Nodup ∧
      ∀ g ∈ berlekamp p f, g.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly g) := by
  classical
  set F := CPolynomial.toPoly f with hFdef
  have hm : F.Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hf]
  have hnF : F.natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  have hfm : CPolynomial.toPoly (fmonic p f) = F := by
    rw [fmonic, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hf, inv_one, C_1, one_mul]
  -- from a good factorization into irreducibles to the statement
  have hfin : ∀ facs, Good p F facs → (∀ g ∈ facs, Irreducible (CPolynomial.toPoly g)) →
      facs.prod = f ∧ facs.Nodup ∧
        ∀ g ∈ facs, g.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly g) := by
    intro facs hG hirr
    refine ⟨CPolynomial.toPoly_injective ?_, ?_, fun g hg => ⟨?_, hirr g hg⟩⟩
    · rw [W1.toPoly_list_prod, hG.prod]
    · exact nodup_of_squarefree p facs (fun g hg => (hirr g hg).not_isUnit) (by rw [hG.prod]; exact hsq)
    · rw [CPolynomial.leadingCoeff_toPoly]; exact (hG.mon g hg).1.leadingCoeff
  by_cases hn : f.natDegree ≤ 1
  · have hb : berlekamp p f = [fmonic p f] := by unfold berlekamp; rw [iteP hn]
    rw [hb]
    refine hfin _ ⟨by simp [hfm], fun g hg => ?_⟩ fun g hg => ?_
    · rw [List.mem_singleton.1 hg, hfm]; exact ⟨hm, by omega⟩
    · rw [List.mem_singleton.1 hg, hfm]
      exact irreducible_of_degree_eq_one (by
        rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast (by omega : F.natDegree = 1))
  · rw [berlekamp_eq p f (by omega)]
    set r := (bpolys p f).length with hr
    have h0 : LInv p F r (fun _ _ => False) [fmonic p f] :=
      ⟨⟨by simp [hfm], fun g hg => by rw [List.mem_singleton.1 hg, hfm]; exact ⟨hm, by omega⟩⟩,
        Or.inr fun _ _ h => h.elim⟩
    obtain ⟨hG, hcase⟩ := linv_basis p F hsq r (bpolys p f) _ [fmonic p f] h0
    set facs := (bpolys p f).foldl (fun facs v => (resList p).foldl (innerStep p r v) facs)
      [fmonic p f]
    refine hfin facs hG fun g hg => ?_
    have hgm := (hG.mon g hg).1
    have hgd := (hG.mon g hg).2
    have hgF := hG.dvd p g hg
    by_contra hni
    rcases hcase with hlen | hsep
    · -- the count
      have hc1 : ∀ x ∈ facs, 1 ≤ (normalizedFactors (CPolynomial.toPoly x)).card := fun x hx =>
        card_nf_pos p _ (hG.mon x hx).1 (hG.mon x hx).2
      have hsum := card_nf_prod p facs fun x hx => (hG.mon x hx).1.ne_zero
      rw [hG.prod] at hsum
      have hle := card_factors_le p f hm hsq
      have hsle : (facs.map fun x => (normalizedFactors (CPolynomial.toPoly x)).card).sum ≤
          facs.length := by
        rw [← hsum]; exact hle.trans (by rw [← hr]; exact hlen)
      have := eq_one_of_sum_le facs (fun x => (normalizedFactors (CPolynomial.toPoly x)).card) hc1
        hsle g hg
      exact hni (irr_of_card_nf_one p _ hgm.ne_zero this)
    · -- separation
      have hsqg : Squarefree (CPolynomial.toPoly g) := hsq.squarefree_of_dvd hgF
      have hnd := (squarefree_iff_nodup_normalizedFactors hgm.ne_zero).1 hsqg
      have hc2 : 2 ≤ (normalizedFactors (CPolynomial.toPoly g)).card := by
        have := card_nf_pos p _ hgm hgd
        by_contra h'
        exact hni (irr_of_card_nf_one p _ hgm.ne_zero (by omega))
      obtain ⟨gi, hgi⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.lt_of_lt_of_le two_pos hc2)
      obtain ⟨gj, hgj⟩ := Multiset.card_pos_iff_exists_mem.1 (show
        0 < ((normalizedFactors (CPolynomial.toPoly g)).erase gi).card by
        rw [Multiset.card_erase_of_mem hgi]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le one_lt_two hc2))
      have hji : gj ≠ gi := ((Multiset.Nodup.mem_erase_iff hnd).1 hgj).1
      have hgj' : gj ∈ normalizedFactors (CPolynomial.toPoly g) := Multiset.mem_of_mem_erase hgj
      have hirri := irreducible_of_normalized_factor gi hgi
      have hirrj := irreducible_of_normalized_factor gj hgj'
      have hdi := dvd_of_mem_normalizedFactors hgi
      have hdj := dvd_of_mem_normalizedFactors hgj'
      have hna : ¬ Associated gj gi := fun ha =>
        hji (ha.eq_of_normalized (normalize_normalized_factor gj hgj')
          (normalize_normalized_factor gi hgi))
      obtain ⟨b, hb, c, hci, hcj⟩ :=
        exists_separating p f hm hsq gi gj hirri hirrj (hdi.trans hgF) (hdj.trans hgF) hna
      rcases hsep b c (Or.inr ⟨hb, mem_resList p c⟩) g hg with hd | hcop
      · exact hcj (hdj.trans hd)
      · exact hirri.not_isUnit (hcop.isUnit_of_dvd' hdi hci)

end Split

end Risch.AlgC
