import Risch.TB.Interface
import Risch.FF.CanonUnique

/-!
# `ordV` is the `x_v`-adic valuation (known debt 27, the restart alternative)

ADR 0051, the restart alternative (2026-12-09): `opsFQ`'s `splitSym` reads the exponents of the
exp symbols off a representative, `ordV v n − ordV v d`. For the cross-pass lemma's log case
(`hsplit`) these must be valuations: independent of the representative and compatible with the
re-basing. Here: on a well-formed nonzero `x`, `x_v ^ m ∣ ⟦x⟧ ↔ m ≤ ordV v x`
(`X_pow_dvd_den_iff`), through `ψ` of `FF/CanonCheck.lean`.
-/

namespace Risch.TB.FQOps

open Risch.FF Risch.FF.SP Risch.FF.CanonProof MvPolynomial

/-- The head term of a well-formed term list in `x_v`, under `ψ v`. -/
theorem ψ_denT_cons (v e : ℕ) (a : SP) (ts : List (ℕ × SP)) (h : WFT v ((e, a) :: ts)) :
    ∃ q, q ≠ 0 ∧ ψ v (den.denT v ((e, a) :: ts)) =
      Polynomial.X ^ e * Polynomial.C q + ψ v (den.denT v ts) ∧
      ∀ i, e ≤ i → (ψ v (den.denT v ts)).coeff i = 0 := by
  obtain ⟨ha0, ha, hav, hlt, hts⟩ := h
  obtain ⟨q, hq⟩ := ψ_den_const v a ha hav
  refine ⟨q, ?_, ?_, ψ_denT_coeff_high v ts e hts hlt⟩
  · rintro rfl
    exact den_ne_zero a ha ha0 ((map_eq_zero_iff _ (ψ v).injective).1 (by rw [hq, map_zero]))
  · simp only [den.denT, map_add, map_mul, map_pow, ψ_X_self, hq]

/-- **In the top variable:** `x_v ^ m` divides `Σ x_vᵉ·aₑ` (coefficients free of `x_v`) iff
`m` is at most the least exponent. -/
theorem X_pow_dvd_denT_self (v : ℕ) : ∀ (ts : List (ℕ × SP)), WFT v ts → ts ≠ [] → ∀ m,
    (Polynomial.X ^ m ∣ ψ v (den.denT v ts) ↔ m ≤ ordD ts)
  | [], _, h, _ => absurd rfl h
  | (e, a) :: ts, h, _, m => by
    obtain ⟨q, hq0, hsplit, hR⟩ := ψ_denT_cons v e a ts h
    have hts : WFT v ts := h.2.2.2.2
    rw [hsplit]
    constructor
    · intro hd
      have hme : m ≤ e := by
        by_contra hlt'
        push Not at hlt'
        have := (Polynomial.X_pow_dvd_iff.1 hd) e hlt'
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          Polynomial.coeff_C_zero, hR e le_rfl, add_zero] at this
        exact hq0 this
      have hR' : Polynomial.X ^ m ∣ ψ v (den.denT v ts) :=
        (dvd_add_right (dvd_mul_of_dvd_left (pow_dvd_pow _ hme) _)).1 hd
      cases ts with
      | nil => simpa [ordD] using hme
      | cons t ts' =>
        have := (X_pow_dvd_denT_self v (t :: ts') hts (List.cons_ne_nil _ _) m).1 hR'
        simp only [ordD]
        exact le_min hme this
    · intro hm
      cases ts with
      | nil =>
        simp only [ordD] at hm
        simp only [den.denT, map_zero, add_zero]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _
      | cons t ts' =>
        simp only [ordD] at hm
        exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (le_trans hm (min_le_left _ _))) _)
          ((X_pow_dvd_denT_self v (t :: ts') hts (List.cons_ne_nil _ _) m).2
            (le_trans hm (min_le_right _ _)))

/-- **In a lower variable:** a constant (in `x_w`) divides `Σ x_wᵉ·aₑ` iff it divides every
coefficient. -/
theorem C_dvd_denT (w : ℕ) (y : MvPolynomial {b // b ≠ w} ℤ) : ∀ (ts : List (ℕ × SP)), WFT w ts →
    (Polynomial.C y ∣ ψ w (den.denT w ts) ↔ ∀ t ∈ ts, Polynomial.C y ∣ ψ w (den t.2))
  | [], _ => by simp [den.denT]
  | (e, a) :: ts, h => by
    obtain ⟨q, -, hsplit, hR⟩ := ψ_denT_cons w e a ts h
    obtain ⟨ha0, ha, hav, hlt, hts⟩ := h
    obtain ⟨q', hq'⟩ := ψ_den_const w a ha hav
    have hqq : q' = q := by
      have := hsplit
      simp only [den.denT, map_add, map_mul, map_pow, ψ_X_self, hq', add_left_inj] at this
      exact (Polynomial.C_injective ((mul_right_injective₀ (pow_ne_zero _ Polynomial.X_ne_zero)) this))
    subst hqq
    rw [hsplit, List.forall_mem_cons, hq', ← C_dvd_denT w y ts hts]
    simp only [Polynomial.C_dvd_iff_dvd_coeff]
    constructor
    · intro hd
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := hd e
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          Polynomial.coeff_C_zero, hR e le_rfl, add_zero] at this
        rw [Polynomial.coeff_C]
        split_ifs
        · exact this
        · exact dvd_zero _
      · by_cases hie : i = e
        · subst hie; rw [hR i le_rfl]; exact dvd_zero _
        · have := hd i
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at this
          split_ifs at this with hle
          · rw [Polynomial.coeff_C, if_neg (by omega), zero_add] at this; exact this
          · rwa [zero_add] at this
    · rintro ⟨h1, h2⟩ i
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      refine dvd_add ?_ (h2 i)
      split_ifs
      · exact h1 _
      · exact dvd_zero _


/-- A nonzero constant (in `x_v`) is divisible by `x_v ^ m` only for `m = 0`. -/
theorem X_pow_dvd_C_iff {v : ℕ} {q : MvPolynomial {b // b ≠ v} ℤ} (hq : q ≠ 0) (m : ℕ) :
    Polynomial.X ^ m ∣ Polynomial.C q ↔ m ≤ 0 := by
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h
    by_contra hm
    have := h 0 (by omega)
    rw [Polynomial.coeff_C_zero] at this
    exact hq this
  · intro hm d hd; omega

mutual
/-- **`ordV` is the `x_v`-adic valuation** on well-formed nonzero polynomials. -/
theorem X_pow_dvd_den_iff (v : ℕ) : ∀ x : SP, WF x → x.isZero = false → ∀ m,
    ((X v : MvPolynomial ℕ ℤ) ^ m ∣ den x ↔ m ≤ ordV v x)
  | c a, _, h0, m => by
    have ha : (C a : MvPolynomial {b // b ≠ v} ℤ) ≠ 0 := by
      simp only [isZero_c, decide_eq_false_iff_not] at h0
      simpa using h0
    rw [← map_dvd_iff (ψ v), map_pow, ψ_X_self]
    simp only [den, ψ_C, ordV]
    exact X_pow_dvd_C_iff ha m
  | p w ts, hx, h0, m => by
    have hts : WFT w ts := hx.1
    have hne : ts ≠ [] := by
      obtain ⟨e0, a0, ts0, h1, -⟩ := hx.2; rw [h1]; exact List.cons_ne_nil _ _
    by_cases hwv : w = v
    · subst hwv
      rw [← map_dvd_iff (ψ w), map_pow, ψ_X_self]
      simp only [den, ordV, if_pos rfl]
      exact X_pow_dvd_denT_self w ts hts hne m
    · by_cases hlt : w < v
      · obtain ⟨q, hq⟩ := ψ_den_const v (p w ts) hx hlt
        have hq0 : q ≠ 0 := by
          rintro rfl
          exact den_ne_zero _ hx h0 ((map_eq_zero_iff _ (ψ v).injective).1 (by rw [hq, map_zero]))
        rw [← map_dvd_iff (ψ v), map_pow, ψ_X_self, hq]
        simp only [ordV, if_neg hwv, if_pos hlt]
        exact X_pow_dvd_C_iff hq0 m
      · have hvw : v ≠ w := fun h => hwv h.symm
        simp only [ordV, if_neg hwv, if_neg hlt]
        rw [← all_X_pow_dvd v w ts hts hne m, ← map_dvd_iff (ψ w), map_pow, ψ_X_ne hvw, ← map_pow]
        simp only [den]
        rw [C_dvd_denT w _ ts hts]
        refine forall₂_congr fun t _ => ?_
        rw [← map_dvd_iff (ψ w) (a := (X v : MvPolynomial ℕ ℤ) ^ m)]
        simp only [map_pow, ψ_X_ne hvw]
theorem all_X_pow_dvd (v w : ℕ) : ∀ ts : List (ℕ × SP), WFT w ts → ts ≠ [] → ∀ m,
    ((∀ t ∈ ts, (X v : MvPolynomial ℕ ℤ) ^ m ∣ den t.2) ↔ m ≤ ordTs v ts)
  | [], _, h, _ => absurd rfl h
  | (e, a) :: ts, h, _, m => by
    obtain ⟨ha0, ha, -, -, hts⟩ := h
    rw [List.forall_mem_cons]
    cases ts with
    | nil =>
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ordTs]
      exact X_pow_dvd_den_iff v a ha ha0 m
    | cons t ts' =>
      simp only [ordTs]
      rw [X_pow_dvd_den_iff v a ha ha0 m, all_X_pow_dvd v w (t :: ts') hts (List.cons_ne_nil _ _) m]
      exact le_min_iff.symm
end


/-- `ordV` as the multiplicity of the prime `x_v`. -/
theorem emult_den (v : ℕ) {x : SP} (hx : WF x) (h0 : x.isZero = false) :
    emultiplicity (X v : MvPolynomial ℕ ℤ) (den x) = ordV v x := by
  rw [emultiplicity_eq_coe, X_pow_dvd_den_iff v x hx h0, X_pow_dvd_den_iff v x hx h0]
  omega

/-- **The exponent read off a pair is the valuation of its value:** two well-formed pairs with the
same value (numerators nonzero) give the same `ordV v n − ordV v d`. -/
theorem ordV_pair_resp (v : ℕ) {n d n' d' : SP} (hn : WF n) (hd : WF d) (hn' : WF n') (hd' : WF d')
    (hn0 : n.isZero = false) (hd0 : d.isZero = false) (hn0' : n'.isZero = false)
    (hd0' : d'.isZero = false) (h : den n * den d' = den n' * den d) :
    (ordV v n : ℤ) - ordV v d = (ordV v n' : ℤ) - ordV v d' := by
  have hp : Prime (X v : MvPolynomial ℕ ℤ) := X_prime
  have e := congrArg (emultiplicity (X v : MvPolynomial ℕ ℤ)) h
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emult_den v hn hn0, emult_den v hd' hd0',
    emult_den v hn' hn0', emult_den v hd hd0] at e
  have e' : ordV v n + ordV v d' = ordV v n' + ordV v d := by exact_mod_cast e
  omega


theorem isoW_X_self (w : ℕ) : isoW w (X w : MvPolynomial ℕ ℤ) = Polynomial.X := ψ_X_self w

/-- **At the re-based variable the valuation scales by `d`.** -/
theorem emult_substPow_self {w d : ℕ} (hd : 0 < d) {q : MvPolynomial ℕ ℤ} {a : ℕ}
    (ha : emultiplicity (X w : MvPolynomial ℕ ℤ) q = a) :
    emultiplicity (X w : MvPolynomial ℕ ℤ) (substPow w d q) = (d * a : ℕ) := by
  rw [emultiplicity_eq_coe] at ha ⊢
  obtain ⟨⟨r, hr⟩, hna⟩ := ha
  have hX : substPow w d (X w : MvPolynomial ℕ ℤ) = X w ^ d := by simp [substPow]
  refine ⟨⟨substPow w d r, by rw [hr, map_mul, map_pow, hX, ← pow_mul]⟩, ?_⟩
  intro hdvd
  apply hna
  rw [← map_dvd_iff (isoW w), map_pow, isoW_X_self, Polynomial.X_pow_dvd_iff] at hdvd ⊢
  rw [isoW_substPow] at hdvd
  have hlow : ∀ i < a, (isoW w q).coeff i = 0 := by
    have : X w ^ a ∣ q := ⟨r, hr⟩
    rw [← map_dvd_iff (isoW w), map_pow, isoW_X_self, Polynomial.X_pow_dvd_iff] at this
    exact this
  intro i hi
  rcases Nat.lt_or_ge i a with h | h
  · exact hlow i h
  · have hia : i = a := by omega
    subst hia
    have := hdvd (i * d) (by nlinarith)
    rwa [Polynomial.coeff_expand_mul hd] at this

/-- `isoW v` turns the substitution at `w ≠ v` into a map of coefficients. -/
theorem isoW_substPow_ne {v w : ℕ} (hwv : w ≠ v) (d : ℕ) (q : MvPolynomial ℕ ℤ) :
    isoW v (substPow w d q) =
      Polynomial.map (substPow (⟨w, hwv⟩ : {b // b ≠ v}) d).toRingHom (isoW v q) := by
  have h : ((isoW v).toAlgHom.comp (substPow w d)) =
      ((Polynomial.mapAlgHom (substPow (⟨w, hwv⟩ : {b // b ≠ v}) d)).restrictScalars ℤ).comp
        (isoW v).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = v
    · subst hi
      have : (Equiv.optionSubtypeNe i).symm i = none := by
        rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_none]
      have hiw : i ≠ w := Ne.symm hwv
      simp [substPow, isoW, renameEquiv, this, optionEquivLeft_X_none, hiw]
    · have : (Equiv.optionSubtypeNe v).symm i = some ⟨i, hi⟩ := by
        rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_some]
      by_cases hiw : i = w
      · subst hiw
        simp [substPow, isoW, renameEquiv, this, optionEquivLeft_X_some]
      · have hne : (⟨i, hi⟩ : {b // b ≠ v}) ≠ ⟨w, hwv⟩ := fun h => hiw (congrArg Subtype.val h)
        simp [substPow, isoW, renameEquiv, this, optionEquivLeft_X_some, hiw, hne]
  exact congrArg (fun f : MvPolynomial ℕ ℤ →ₐ[ℤ] _ => f q) h

/-- **At another variable the valuation is unchanged.** -/
theorem emult_substPow_ne {v w d : ℕ} (hwv : w ≠ v) (hd : 0 < d) (q : MvPolynomial ℕ ℤ) :
    emultiplicity (X v : MvPolynomial ℕ ℤ) (substPow w d q) = emultiplicity (X v) q := by
  rw [emultiplicity_eq_emultiplicity_iff]
  intro m
  rw [← map_dvd_iff (isoW v), map_pow, isoW_X_self, isoW_substPow_ne hwv,
    ← map_dvd_iff (isoW v) (a := (X v : MvPolynomial ℕ ℤ) ^ m), map_pow, isoW_X_self,
    Polynomial.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  refine forall₂_congr fun i _ => ?_
  rw [Polynomial.coeff_map]
  exact map_eq_zero_iff _ (substPow_injective (⟨w, hwv⟩ : {b // b ≠ v}) hd)


/-- **`ordV` after `x_w ↦ x_wᵈ`.** -/
theorem ordV_powVar {v w d : ℕ} (hd : 0 < d) {x : SP} (hx : WF x) (h0 : x.isZero = false) :
    ordV v (powVar w d x) = (if v = w then d else 1) * ordV v x := by
  have h1 := emult_den v (wf_powVar (w := w) hd x hx) (by rw [isZero_powVar]; exact h0)
  rw [den_powVar w d x hx] at h1
  by_cases hvw : v = w
  · subst hvw
    rw [emult_substPow_self hd (emult_den v hx h0)] at h1
    rw [if_pos rfl]
    exact_mod_cast h1.symm
  · rw [emult_substPow_ne (Ne.symm hvw) hd, emult_den v hx h0] at h1
    rw [if_neg hvw, one_mul]
    exact_mod_cast h1.symm

end Risch.TB.FQOps
