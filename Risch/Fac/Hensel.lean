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

end ModP

end Risch.AlgC
