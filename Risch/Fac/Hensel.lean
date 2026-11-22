import Risch.Fac.Rabin

/-!
# F1a: Hensel lifting is correct (ADR 0052 F-S3)

`henselAll_spec`: for pairwise coprime monic factors `gs` of `f mod p` (`f ∈ ℤ[x]` monic), the
computed lifts `henselAll p k gs.length f gs` are monic mod `p^k`, reduce to `gs` mod `p`, and
multiply to `f` mod `p^k`.

GCL Theorem 6.2 (p. 230) and Algorithm 6.1 (p. 233): one linear step keeps `g·h ≡ f (mod p^(j+1))`
with both factors monic of the same degrees, by the Bézout pair mod `p` (`henselStep_spec`); the
two-factor lift iterates it (`hensel2_spec`); the multi-factor lift splits the factors in halves,
whose products are coprime (`henselAll_spec`). Congruences are divisibility by `C (p^j)` in `ℤ[X]`.
-/

open Polynomial CompPoly Risch.GC Risch.NumField

namespace Risch.AlgC

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- Reduction mod `N` of an integer polynomial. -/
local notation "red" N:max P:max => Polynomial.map (Int.castRingHom (ZMod N)) P

theorem toPoly_toFp (l : List ℤ) : CPolynomial.toPoly (toFp p l) = red p (toPolyZ l) :=
  toPoly_polyZ p l

theorem red_ofFp (g : Poly (ZMod p)) : red p (toPolyZ (ofFp p g)) = CPolynomial.toPoly g := by
  rw [← W1.toPoly_ofIntList, ofIntList_ofFp]

theorem coeff_toPolyZ_ofFp (g : Poly (ZMod p)) (i : ℕ) :
    (toPolyZ (ofFp p g)).coeff i = ((CPolynomial.toPoly g).coeff i).val := by
  rw [coeff_toPolyZ, ofFp, getD_ztrim, getD_range_map, ← CPolynomial.coeff_toPoly]
  split_ifs with hi
  · rfl
  · rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

theorem degree_ofFp_le (g : Poly (ZMod p)) :
    (toPolyZ (ofFp p g)).degree ≤ (CPolynomial.toPoly g).degree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [coeff_toPolyZ_ofFp, Polynomial.coeff_eq_zero_of_degree_lt hm]
  simp

theorem monic_ofFp (g : Poly (ZMod p)) (hg : (CPolynomial.toPoly g).Monic) :
    (toPolyZ (ofFp p g)).Monic ∧
      (toPolyZ (ofFp p g)).natDegree = (CPolynomial.toPoly g).natDegree := by
  have hc : (toPolyZ (ofFp p g)).coeff (CPolynomial.toPoly g).natDegree = 1 := by
    rw [coeff_toPolyZ_ofFp, ← Polynomial.leadingCoeff, hg.leadingCoeff, ZMod.val_one]; rfl
  have hle : (toPolyZ (ofFp p g)).natDegree ≤ (CPolynomial.toPoly g).natDegree :=
    natDegree_le_natDegree (degree_ofFp_le p g)
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hnd, hc], hnd⟩

/-- **One linear Hensel step** (GCL Thm 6.2, Alg. 6.1): from `g·h ≡ f (mod p^j)`, `j ≥ 1`, with
`g`, `h` monic and `f` monic of degree `deg g + deg h`, and `s·h + t·g ≡ 1 (mod p)`, the step gives
monic `g'`, `h'` of the same degrees, congruent to `g`, `h` mod `p^j`, with `g'·h' ≡ f (mod p^(j+1))`. -/
theorem henselStep_spec (j : ℕ) (hj : 1 ≤ j) (f g h : List ℤ) (s t : Poly (ZMod p))
    (hF : (toPolyZ f).Monic) (hG : (toPolyZ g).Monic) (hH : (toPolyZ h).Monic)
    (hn : (toPolyZ f).natDegree = (toPolyZ g).natDegree + (toPolyZ h).natDegree)
    (hdvd : C ((p : ℤ) ^ j) ∣ toPolyZ f - toPolyZ g * toPolyZ h)
    (hst : CPolynomial.toPoly s * red p (toPolyZ h) + CPolynomial.toPoly t * red p (toPolyZ g) = 1) :
    C ((p : ℤ) ^ (j + 1)) ∣ toPolyZ f -
        toPolyZ (henselStep p j f g h s t).1 * toPolyZ (henselStep p j f g h s t).2 ∧
      C ((p : ℤ) ^ j) ∣ toPolyZ (henselStep p j f g h s t).1 - toPolyZ g ∧
      C ((p : ℤ) ^ j) ∣ toPolyZ (henselStep p j f g h s t).2 - toPolyZ h ∧
      (toPolyZ (henselStep p j f g h s t).1).Monic ∧ (toPolyZ (henselStep p j f g h s t).2).Monic ∧
      (toPolyZ (henselStep p j f g h s t).1).natDegree = (toPolyZ g).natDegree ∧
      (toPolyZ (henselStep p j f g h s t).2).natDegree = (toPolyZ h).natDegree := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set F := toPolyZ f with hFdef
  set G := toPolyZ g with hGdef
  set H := toPolyZ h with hHdef
  set pj : ℤ := (p : ℤ) ^ j with hpj
  have hpj0 : pj ≠ 0 := pow_ne_zero _ hp0
  -- the error term `Q = (f − g h) / p^j`
  set Q := toPolyZ (zdivN pj (zsub f (zmul g h))) with hQdef
  have hQ : C pj * Q = F - G * H := by
    rw [hQdef, toPolyZ_zdivN, toPolyZ_zsub, toPolyZ_zmul]
    rwa [toPolyZ_zsub, toPolyZ_zmul]
  -- reductions mod `p`
  have hGb : (red p G).Monic := hG.map _
  have hHb : (red p H).Monic := hH.map _
  have hGbd : (red p G).natDegree = G.natDegree := hG.natDegree_map _
  have hHbd : (red p H).natDegree = H.natDegree := hH.natDegree_map _
  set e := toFp p (zdivN pj (zsub f (zmul g h))) with he
  have he' : CPolynomial.toPoly e = red p Q := toPoly_toFp p _
  set gb := toFp p g
  set hb := toFp p h
  have hgb : CPolynomial.toPoly gb = red p G := toPoly_toFp p g
  have hhb : CPolynomial.toPoly hb = red p H := toPoly_toFp p h
  set σ := e * s % gb with hσ
  set q := e * s / gb with hq
  set τ := e * t + q * hb with hτ
  have hσ' : CPolynomial.toPoly σ = (red p Q * CPolynomial.toPoly s) % red p G := by
    rw [hσ, toPoly_mod_monic (by rw [hgb]; exact hGb), CPolynomial.toPoly_mul, he', hgb]
  have hq' : CPolynomial.toPoly q = (red p Q * CPolynomial.toPoly s) / red p G := by
    rw [hq, show e * s / gb = (e * s).div gb from rfl, CPolynomial.div_toPoly_eq_div,
      CPolynomial.toPoly_mul, he', hgb]
  have hτ' : CPolynomial.toPoly τ =
      red p Q * CPolynomial.toPoly t + CPolynomial.toPoly q * red p H := by
    rw [hτ, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, he', hhb]
  have hdm := EuclideanDomain.div_add_mod (red p Q * CPolynomial.toPoly s) (red p G)
  -- the key identity `σ h + τ g ≡ e (mod p)`
  have hkey : CPolynomial.toPoly σ * red p H + CPolynomial.toPoly τ * red p G = red p Q := by
    rw [hσ', hτ', hq']
    linear_combination (red p Q) * hst + red p H * hdm
  -- the integer lifts of `σ`, `τ`
  set Sg := toPolyZ (ofFp p σ) with hSgdef
  set T := toPolyZ (ofFp p τ) with hT
  have hSr : red p Sg = CPolynomial.toPoly σ := red_ofFp p σ
  have hTr : red p T = CPolynomial.toPoly τ := red_ofFp p τ
  have h1 : toPolyZ (henselStep p j f g h s t).1 = G + C pj * Sg := by
    simp only [henselStep]; rw [toPolyZ_zadd, toPolyZ_zscale]
  have h2 : toPolyZ (henselStep p j f g h s t).2 = H + C pj * T := by
    simp only [henselStep]; rw [toPolyZ_zadd, toPolyZ_zscale]
  rw [h1, h2]
  -- degrees
  have hdσ : (CPolynomial.toPoly σ).degree < G.degree := by
    rw [hσ', ← hG.degree_map (Int.castRingHom (ZMod p))]
    exact degree_mod_lt _ hGb.ne_zero
  have hdS : (C pj * Sg).degree < G.degree :=
    (degree_C_mul hpj0).trans_lt ((degree_ofFp_le p σ).trans_lt hdσ)
  set n := G.natDegree + H.natDegree with hndef
  have hGH : (G * H).Monic := hG.mul hH
  have hGHd : (G * H).natDegree = n := hG.natDegree_mul hH
  have hA : (red p Q).degree < (n : WithBot ℕ) := by
    refine (degree_map_le).trans_lt ?_
    rw [← degree_C_mul hpj0, hQ]
    have := degree_sub_lt_left (p := F) (q := G * H)
      (by rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hGH.ne_zero, hGHd, hn])
      hF.ne_zero (by rw [hF.leadingCoeff, hGH.leadingCoeff])
    rwa [degree_eq_natDegree hF.ne_zero, hn] at this
  have hB : (CPolynomial.toPoly σ * red p H).degree < (n : WithBot ℕ) := by
    by_cases hσ0 : CPolynomial.toPoly σ = 0
    · rw [hσ0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe n
    · have hlt : (CPolynomial.toPoly σ).natDegree < G.natDegree :=
        natDegree_lt_natDegree hσ0 hdσ
      rw [degree_eq_natDegree (mul_ne_zero hσ0 hHb.ne_zero), natDegree_mul hσ0 hHb.ne_zero, hHbd]
      exact_mod_cast (by omega : (CPolynomial.toPoly σ).natDegree + H.natDegree < n)
  have hτd : (CPolynomial.toPoly τ).degree < H.degree := by
    by_cases hτ0 : CPolynomial.toPoly τ = 0
    · rw [hτ0, degree_zero, degree_eq_natDegree hH.ne_zero]; exact WithBot.bot_lt_coe _
    · have hC : (CPolynomial.toPoly τ * red p G).degree < (n : WithBot ℕ) := by
        have : CPolynomial.toPoly τ * red p G = red p Q - CPolynomial.toPoly σ * red p H := by
          rw [← hkey]; ring
        rw [this]
        exact (degree_sub_le _ _).trans_lt (max_lt hA hB)
      rw [degree_eq_natDegree (mul_ne_zero hτ0 hGb.ne_zero), natDegree_mul hτ0 hGb.ne_zero, hGbd]
        at hC
      have hlt : (CPolynomial.toPoly τ).natDegree < H.natDegree := by
        have h' : (CPolynomial.toPoly τ).natDegree + G.natDegree < n := by exact_mod_cast hC
        omega
      rw [degree_eq_natDegree hτ0, degree_eq_natDegree hH.ne_zero]
      exact_mod_cast hlt
  have hdT : (C pj * T).degree < H.degree :=
    (degree_C_mul hpj0).trans_lt ((degree_ofFp_le p τ).trans_lt hτd)
  -- the congruence mod `p^(j+1)`
  set R := Q - Sg * H - T * G with hR
  have hRr : red p R = 0 := by
    rw [hR, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hSr, hTr,
      ← hkey]
    ring
  have hRd : C (p : ℤ) ∣ R := (W1.map_eq_zero_iff_dvd p R).1 hRr
  have hexp : F - (G + C pj * Sg) * (H + C pj * T) = C pj * R - C (pj * pj) * (Sg * T) := by
    rw [C_mul, hR]
    linear_combination (-1 : ℤ[X]) * hQ
  refine ⟨?_, ⟨Sg, by ring⟩, ⟨T, by ring⟩, hG.add_of_left hdS, hH.add_of_left hdT,
    natDegree_add_eq_left_of_degree_lt hdS, natDegree_add_eq_left_of_degree_lt hdT⟩
  rw [hexp]
  refine dvd_sub ?_ (dvd_mul_of_dvd_left (_root_.map_dvd C ?_) _)
  · rw [pow_succ, C_mul]; exact mul_dvd_mul_left _ hRd
  · rw [hpj, ← pow_add]; exact pow_dvd_pow _ (by omega)

/-- The invariant of the two-factor lift at precision `p^m`. -/
def Lift2Inv (m : ℕ) (f : List ℤ) (g h : Poly (ZMod p)) (AB : List ℤ × List ℤ) : Prop :=
  C ((p : ℤ) ^ m) ∣ toPolyZ f - toPolyZ AB.1 * toPolyZ AB.2 ∧
    red p (toPolyZ AB.1) = CPolynomial.toPoly g ∧ red p (toPolyZ AB.2) = CPolynomial.toPoly h ∧
    (toPolyZ AB.1).Monic ∧ (toPolyZ AB.2).Monic ∧
    (toPolyZ AB.1).natDegree = (CPolynomial.toPoly g).natDegree ∧
    (toPolyZ AB.2).natDegree = (CPolynomial.toPoly h).natDegree

/-- **The two-factor lift** to `p^k` (`k ≥ 1`): for monic `g`, `h` over `𝔽_p`, coprime, with
`g h = f mod p` and `f ∈ ℤ[x]` monic, `hensel2` returns monic lifts of `g`, `h` (same degrees)
whose product is `f` mod `p^k`. -/
theorem hensel2_spec (k : ℕ) (hk : 1 ≤ k) (f : List ℤ) (g h : Poly (ZMod p))
    (hF : (toPolyZ f).Monic) (hg : (CPolynomial.toPoly g).Monic) (hh : (CPolynomial.toPoly h).Monic)
    (hgh : g * h = toFp p f) (hcop : IsCoprime (CPolynomial.toPoly g) (CPolynomial.toPoly h)) :
    Lift2Inv p k f g h (hensel2 p k f g h) := by
  have hred : red p (toPolyZ f) = CPolynomial.toPoly g * CPolynomial.toPoly h := by
    rw [← toPoly_toFp, ← hgh, CPolynomial.toPoly_mul]
  have hn : (toPolyZ f).natDegree = (CPolynomial.toPoly g).natDegree +
      (CPolynomial.toPoly h).natDegree := by
    rw [← hF.natDegree_map (Int.castRingHom (ZMod p)), hred, hg.natDegree_mul hh]
  -- the Bézout pair from `normXgcd h g`
  set st := CPolynomial.normXgcd h g with hst
  have hb := CPolynomial.normXgcd_bezout h g 0
  simp only [CPolynomial.Bezout] at hb
  have h1 : st.1 = 1 := by
    apply CPolynomial.toPoly_injective
    rw [hst, CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one, normalize_eq_one]
    exact hcop.symm.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _)
  have hst1 : CPolynomial.toPoly st.2.1 * CPolynomial.toPoly h +
      CPolynomial.toPoly st.2.2 * CPolynomial.toPoly g = 1 := by
    have hb' : st.1 = st.2.1 * h + st.2.2 * g := hb
    rw [← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add, ← hb', h1,
      CPolynomial.toPoly_one]
  set step : List ℤ × List ℤ → ℕ → List ℤ × List ℤ := fun gh j =>
    if j = 0 then gh else henselStep p j f gh.1 gh.2 st.2.1 st.2.2 with hstep
  have hunfold : hensel2 p k f g h = (List.range k).foldl step (ofFp p g, ofFp p h) := by
    simp only [hensel2, hstep, hst]
  rw [hunfold]
  clear hunfold
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, hstep, ↓reduceIte]
    obtain ⟨hA, hAd⟩ := monic_ofFp p g hg
    obtain ⟨hB, hBd⟩ := monic_ofFp p h hh
    refine ⟨?_, red_ofFp p g, red_ofFp p h, hA, hB, hAd, hBd⟩
    rw [pow_one]
    apply (W1.map_eq_zero_iff_dvd p _).1
    rw [Polynomial.map_sub, Polynomial.map_mul, red_ofFp, red_ofFp, hred, sub_self]
  | succ m hm ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set AB := (List.range m).foldl step (ofFp p g, ofFp p h)
    obtain ⟨hdvd, hrA, hrB, hA, hB, hAd, hBd⟩ := ih
    have hm0 : m ≠ 0 := by omega
    simp only [hstep, hm0, ↓reduceIte]
    have hst2 : CPolynomial.toPoly st.2.1 * red p (toPolyZ AB.2) +
        CPolynomial.toPoly st.2.2 * red p (toPolyZ AB.1) = 1 := by rw [hrA, hrB]; exact hst1
    obtain ⟨d1, d2, d3, m1, m2, n1, n2⟩ := henselStep_spec p m hm f AB.1 AB.2 st.2.1 st.2.2 hF hA hB
      (by rw [hAd, hBd, hn]) hdvd hst2
    refine ⟨d1, ?_, ?_, m1, m2, by rw [n1, hAd], by rw [n2, hBd]⟩
    · rw [← hrA]
      have := (W1.map_eq_zero_iff_dvd p _).2 ((dvd_pow_self _ hm0 |> _root_.map_dvd C).trans d2)
      rwa [Polynomial.map_sub, sub_eq_zero] at this
    · rw [← hrB]
      have := (W1.map_eq_zero_iff_dvd p _).2 ((dvd_pow_self _ hm0 |> _root_.map_dvd C).trans d3)
      rwa [Polynomial.map_sub, sub_eq_zero] at this

/-- Both outputs of `hensel2` are trimmed lists. -/
theorem hensel2_trim (k : ℕ) (f : List ℤ) (g h : Poly (ZMod p)) :
    ∃ a b, hensel2 p k f g h = (ztrim a, ztrim b) := by
  unfold hensel2
  generalize CPolynomial.normXgcd h g = st
  obtain ⟨d, s, t⟩ := st
  simp only
  suffices ∀ (L : List ℕ) (init : List ℤ × List ℤ), (∃ a b, init = (ztrim a, ztrim b)) →
      ∃ a b, L.foldl (fun gh j => if j = 0 then gh else henselStep p j f gh.1 gh.2 s t) init =
        (ztrim a, ztrim b) from this _ _ ⟨_, _, rfl⟩
  intro L
  induction L with
  | nil => intro init h; simpa using h
  | cons j L ih =>
    intro init hinit
    rw [List.foldl_cons]
    apply ih
    by_cases hj : j = 0
    · rw [iteP hj]; exact hinit
    · rw [iteN hj]; exact ⟨_, _, rfl⟩

/-- **Multi-factor lifting, in `ℤ[X]`**, for any fuel at least the number of factors. -/
theorem henselAll_aux (k : ℕ) (hk : 1 ≤ k) : ∀ (fuel : ℕ) (F : List ℤ) (gs : List (Poly (ZMod p))),
    gs.length ≤ fuel → (toPolyZ F).Monic → F.getLast? = some 1 → gs.prod = toFp p F →
    (∀ g ∈ gs, (CPolynomial.toPoly g).Monic) →
    gs.Pairwise (fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) →
    let ls := henselAll p k fuel F gs
    ls.length = gs.length ∧
      C ((p : ℤ) ^ k) ∣ toPolyZ F - (ls.map toPolyZ).prod ∧
      List.Forall₂ (fun l g => red p (toPolyZ l) = CPolynomial.toPoly g) ls gs ∧
      (∀ l ∈ ls, (toPolyZ l).Monic) ∧ ∀ l ∈ ls, l.getLast? = some 1 := by
  -- the empty factorization: `F ≡ 1 (mod p)` and monic, so `F = 1`
  have hnil : ∀ F : List ℤ, (toPolyZ F).Monic → ([] : List (Poly (ZMod p))).prod = toFp p F →
      C ((p : ℤ) ^ k) ∣ toPolyZ F - 1 := by
    intro F hF hp1
    have hr : red p (toPolyZ F) = 1 := by
      rw [← toPoly_toFp, ← hp1, List.prod_nil, CPolynomial.toPoly_one]
    have hd : (toPolyZ F).natDegree = 0 := by
      rw [← hF.natDegree_map (Int.castRingHom (ZMod p)), hr, natDegree_one]
    rw [Polynomial.eq_one_of_monic_natDegree_zero hF hd, sub_self]
    exact dvd_zero _
  intro fuel
  induction fuel with
  | zero =>
    intro F gs hlen hF _ hp1 _ _
    obtain rfl : gs = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [henselAll, List.length_nil, List.map_nil, List.prod_nil, List.Forall₂.nil,
      List.not_mem_nil, false_imp_iff, implies_true, true_and, and_true]
    exact hnil F hF hp1
  | succ fuel ih =>
    intro F gs hlen hF hFl hp1 hmon hcop
    match gs, hlen, hp1, hmon, hcop with
    | [], _, hp1, _, _ =>
      simp only [henselAll, List.length_nil, List.map_nil, List.prod_nil, List.Forall₂.nil,
        List.not_mem_nil, false_imp_iff, implies_true, true_and, and_true]
      exact hnil F hF hp1
    | [g], _, hp1, _, _ =>
      simp only [henselAll, List.length_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, sub_self, dvd_zero, true_and, List.forall₂_cons, List.Forall₂.nil,
        and_true, List.mem_singleton, forall_eq]
      refine ⟨?_, hF, hFl⟩
      rw [← toPoly_toFp, ← hp1, List.prod_singleton]
    | g1 :: g2 :: rest, hlen, hp1, hmon, hcop =>
      set gs := g1 :: g2 :: rest with hgs
      set m := gs.length / 2 with hm
      have hlen2 : 2 ≤ gs.length := by simp [hgs]
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < gs.length := by omega
      set A := gs.take m
      set B := gs.drop m
      have hAl : A.length = m := by simp [A]; omega
      have hBl : B.length = gs.length - m := by simp [B]
      have hAB : A ++ B = gs := List.take_append_drop m gs
      have hmonA : (CPolynomial.toPoly A.prod).Monic := by
        rw [W1.toPoly_list_prod]
        exact W1.monic_list_prod _ fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hmon y (List.mem_of_mem_take hy)
      have hmonB : (CPolynomial.toPoly B.prod).Monic := by
        rw [W1.toPoly_list_prod]
        exact W1.monic_list_prod _ fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hmon y (List.mem_of_mem_drop hy)
      have hpw := hcop
      rw [← hAB, List.pairwise_append] at hpw
      obtain ⟨hpA, hpB, hpAB⟩ := hpw
      have hcopAB : IsCoprime (CPolynomial.toPoly A.prod) (CPolynomial.toPoly B.prod) := by
        rw [W1.toPoly_list_prod, W1.toPoly_list_prod]
        apply IsCoprime.symm
        apply W1.isCoprime_list_prod
        intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        apply IsCoprime.symm
        apply W1.isCoprime_list_prod
        intro z hz
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
        exact hpAB a ha b hb
      have hgh : A.prod * B.prod = toFp p F := by rw [← List.prod_append, hAB, hp1]
      obtain ⟨d, rA, rB, mA, mB, -, -⟩ :=
        hensel2_spec p k hk F A.prod B.prod hF hmonA hmonB hgh hcopAB
      set F1 := (hensel2 p k F A.prod B.prod).1
      set F2 := (hensel2 p k F A.prod B.prod).2
      have hp1A : A.prod = toFp p F1 :=
        CPolynomial.toPoly_injective (by rw [toPoly_toFp, rA])
      have hp1B : B.prod = toFp p F2 :=
        CPolynomial.toPoly_injective (by rw [toPoly_toFp, rB])
      obtain ⟨a1, a2, hab⟩ := hensel2_trim p k F A.prod B.prod
      have hF1l : F1.getLast? = some 1 := by
        have h1 : F1 = ztrim a1 := by rw [show F1 = (hensel2 p k F A.prod B.prod).1 from rfl, hab]
        rw [h1]; apply getLast?_ztrim_of_monic; rw [← toPolyZ_ztrim, ← h1]; exact mA
      have hF2l : F2.getLast? = some 1 := by
        have h2 : F2 = ztrim a2 := by rw [show F2 = (hensel2 p k F A.prod B.prod).2 from rfl, hab]
        rw [h2]; apply getLast?_ztrim_of_monic; rw [← toPolyZ_ztrim, ← h2]; exact mB
      obtain ⟨lA, dA, fA, mlA, glA⟩ := ih F1 A (by omega) mA hF1l hp1A
        (fun g hg => hmon g (List.mem_of_mem_take hg)) hpA
      obtain ⟨lB, dB, fB, mlB, glB⟩ := ih F2 B (by omega) mB hF2l hp1B
        (fun g hg => hmon g (List.mem_of_mem_drop hg)) hpB
      have hunf : henselAll p k (fuel + 1) F gs =
          henselAll p k fuel F1 A ++ henselAll p k fuel F2 B := by
        rw [hgs]; rfl
      rw [hunf]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, lA, lB, ← List.length_append, hAB]
      · rw [List.map_append, List.prod_append]
        have : toPolyZ F - ((henselAll p k fuel F1 A).map toPolyZ).prod *
            ((henselAll p k fuel F2 B).map toPolyZ).prod =
            (toPolyZ F - toPolyZ F1 * toPolyZ F2) +
              (toPolyZ F1 - ((henselAll p k fuel F1 A).map toPolyZ).prod) * toPolyZ F2 +
              ((henselAll p k fuel F1 A).map toPolyZ).prod *
                (toPolyZ F2 - ((henselAll p k fuel F2 B).map toPolyZ).prod) := by ring
        rw [this]
        exact dvd_add (dvd_add d (dvd_mul_of_dvd_left dA _)) (dvd_mul_of_dvd_right dB _)
      · rw [← hAB]; exact List.rel_append fA fB
      · intro l hl
        rcases List.mem_append.1 hl with h | h
        · exact mlA l h
        · exact mlB l h
      · intro l hl
        rcases List.mem_append.1 hl with h | h
        · exact glA l h
        · exact glB l h

/-- **F-S3.** Hensel lifting is correct: for pairwise coprime monic factors `gs` of `f mod p`
with product `f mod p` (`f ∈ ℤ[x]` monic), the lifts are monic, reduce to `gs` mod `p`, and have
product `f` mod `p^k`. -/
theorem henselAll_spec (k : ℕ) (hk : 1 ≤ k) (fz : List ℤ)
    (hmon : fz.getLast? = some 1) (gs : List (Poly (ZMod p)))
    (hprod : gs.prod = toFp p fz) (hmonic : ∀ g ∈ gs, g.leadingCoeff = 1)
    (hcop : gs.Pairwise fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    [Fact (1 < p ^ k)] :
    let ls := henselAll p k gs.length fz gs
    ls.length = gs.length ∧ (ls.map (polyZ (p ^ k))).prod = polyZ (p ^ k) fz ∧
      (ls.zip gs).all (fun lg => polyZ p lg.1 == lg.2) = true ∧
      (ls.map (polyZ (p ^ k))).all (·.leadingCoeff == 1) = true := by
  intro ls
  obtain ⟨hl, hd, hf, hm, -⟩ := henselAll_aux p k hk gs.length fz gs le_rfl
    (W1.toPolyZ_monic_of_getLast fz hmon).1 hmon hprod
    (fun g hg => by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hmonic g hg]) hcop
  have hred : ∀ l, CPolynomial.toPoly (polyZ (p ^ k) l) = red (p ^ k) (toPolyZ l) :=
    fun l => toPoly_polyZ (p ^ k) l
  refine ⟨hl, ?_, ?_, ?_⟩
  · apply CPolynomial.toPoly_injective
    rw [W1.toPoly_list_prod, List.map_map, hred]
    have : (CPolynomial.toPoly ∘ polyZ (p ^ k)) = fun l => red (p ^ k) (toPolyZ l) :=
      funext hred
    rw [this, show (ls.map fun l => red (p ^ k) (toPolyZ l)) =
        (ls.map toPolyZ).map (Polynomial.map (Int.castRingHom (ZMod (p ^ k)))) by
      rw [List.map_map]; rfl, ← Polynomial.map_list_prod]
    refine ((W1.map_eq_map_iff (p ^ k) _ _).2 ?_).symm
    push_cast; exact hd
  · rw [List.all_eq_true]
    rintro ⟨l, g⟩ hlg
    have := (List.forall₂_iff_zip.1 hf).2 hlg
    rw [beq_iff_eq]
    exact CPolynomial.toPoly_injective (by rw [toPoly_polyZ]; exact this)
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    rw [beq_iff_eq, CPolynomial.leadingCoeff_toPoly, hred]
    exact ((hm l hl).map _).leadingCoeff

end ModP

end Risch.AlgC
