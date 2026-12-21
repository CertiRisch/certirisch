import Risch.C7b.Sign

/-!
# ADR 0065 C7b: continuity audit of the sign lemma (lead, 2026-12-21; ADR 0065 §28.43; checklist item 16)

For each statement on a set (SG, SR′): an adversarial instance with discontinuous functions that meets every
hypothesis (the statement applies), and, for each continuity hypothesis, a proof that the statement fails without it.
SR and SR-odd are pointwise. SP was removed (false: `srp_needs_hqc` is the same failure).
-/


namespace Risch.C7b.Sign.Audit
open Risch.C7b.Sign

noncomputable def jmp (t : ℝ) : ℝ := if t < 0 then -1 else 1

lemma jmp_ne (t : ℝ) : jmp t ≠ 0 := by unfold jmp; split_ifs <;> norm_num
lemma jmp_sq (t : ℝ) : jmp t ^ 2 = 1 := by unfold jmp; split_ifs <;> norm_num

/-- SG, allowed discontinuity: a discontinuous root `r = ±1` whose monomial `r²` is continuous meets every
hypothesis, and SG gives the constant. -/
example : ∃ ζ : ℂ, ζ ^ 2 = 1 ∧ ∀ t ∈ (Set.univ : Set ℝ),
    mono (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ t => (jmp t : ℂ)) t = ζ * 1 := by
  have hm : ∀ t, mono (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ t => (jmp t : ℂ)) t = 1 := by
    intro t; simp only [mono, Finset.univ_unique, Finset.prod_singleton, Complex.ofReal_one, one_mul]
    exact_mod_cast jmp_sq t
  refine sign_general (J := Set.univ) two_pos (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ => 1)
    (fun _ t => (jmp t : ℂ)) (fun _ => 1) ?_ ?_ ?_ ?_ continuousOn_const
  · simpa using isPreconnected_univ
  · intro t _; rw [hm]; simp
  · intro t _; simp
  · rw [show mono (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ t => (jmp t : ℂ)) = fun _ => 1 from funext hm]
    exact continuousOn_const

/-- SG needs `hc`: without it, a discontinuous monomial (`k = 0`, `mono = q = ±1`) refutes the conclusion. -/
theorem sg_needs_hc : ¬ ∀ {J : Set ℝ} {k m : ℕ} (_hm : 0 < m) (e : Fin k → ℕ) (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ)
    (W : ℝ → ℂ) (_hJ : IsPreconnected {t | t ∈ J ∧ T t ≠ 0})
    (_hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (_hW : ∀ t ∈ J, W t ^ m = T t) (_hWc : ContinuousOn W J),
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  intro h
  obtain ⟨ζ, -, hζ⟩ := @h Set.univ 0 2 two_pos Fin.elim0 jmp (fun _ => 1) (fun i => Fin.elim0 i) (fun _ => 1)
    (by simpa using isPreconnected_univ)
    (fun t _ => by simp only [mono, Finset.univ_eq_empty, Finset.prod_empty, mul_one]; rw [← Complex.ofReal_pow, jmp_sq])
    (fun t _ => by simp) continuousOn_const
  have h1 := hζ (-1) trivial; have h2 := hζ 0 trivial
  simp [mono, jmp] at h1 h2
  rw [← h2] at h1; norm_num at h1

/-- SG needs `hWc`: a discontinuous branch `W = ±1` of `W² = 1` with `mono = 1`. -/
theorem sg_needs_hWc : ¬ ∀ {J : Set ℝ} {k m : ℕ} (_hm : 0 < m) (e : Fin k → ℕ) (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ)
    (W : ℝ → ℂ) (_hJ : IsPreconnected {t | t ∈ J ∧ T t ≠ 0})
    (_hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (_hW : ∀ t ∈ J, W t ^ m = T t)
    (_hc : ContinuousOn (mono e q r) J),
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  intro h
  have hm1 : mono (Fin.elim0 : Fin 0 → ℕ) (fun _ => 1) (fun i => Fin.elim0 i) = fun _ => 1 := by
    funext t; simp [mono]
  obtain ⟨ζ, -, hζ⟩ := @h Set.univ 0 2 two_pos Fin.elim0 (fun _ => 1) (fun _ => 1) (fun i => Fin.elim0 i)
    (fun t => (jmp t : ℂ)) (by simpa using isPreconnected_univ) (fun t _ => by rw [hm1]; simp)
    (fun t _ => by rw [← Complex.ofReal_pow, jmp_sq]) (by rw [hm1]; exact continuousOn_const)
  have h1 := hζ (-1) trivial; have h2 := hζ 0 trivial
  rw [hm1] at h1 h2; simp [jmp] at h1 h2
  rw [← h2] at h1; norm_num at h1

/-- SR′, allowed discontinuity: a discontinuous positive radicand (`a = 1` for `t < 0`, `4` otherwise) meets every
hypothesis; SR′ applies at every point. -/
example (t : ℝ) : (1 : ℝ) * ∏ _i : Fin 1, ((if t < 0 then (1 : ℝ) else 4) ^ ((1 : ℝ) / 2)) ^ 1 =
    (SignType.sign (1 : ℝ) : ℝ) * |(1 : ℝ) ^ mergeM (List.ofFn fun _ : Fin 1 => 2) (List.ofFn fun _ : Fin 1 => 1) *
      ∏ _i : Fin 1, (if t < 0 then (1 : ℝ) else 4) ^
        (mergeM (List.ofFn fun _ : Fin 1 => 2) (List.ofFn fun _ : Fin 1 => 1) * 1 / 2)| ^
      ((1 : ℝ) / mergeM (List.ofFn fun _ : Fin 1 => 2) (List.ofFn fun _ : Fin 1 => 1)) := by
  have := sign_real' (J := Set.univ) isPreconnected_univ (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ => two_pos)
    (fun _ t => if t < 0 then (1 : ℝ) else 4) (fun _ => 1) _ (fun _ => rfl)
    (fun _ t _ => by split_ifs <;> norm_num) (fun _ _ => one_ne_zero) continuousOn_const
    (t₀ := 0) trivial t trivial
  simpa using this.1

/-- SR′ needs `hqc` (the same failure as SP's, §28.43): a discontinuous `q = ±1` with `a ≡ 1`. -/
theorem srp_needs_hqc : ¬ ∀ {J : Set ℝ} (_hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (_hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (_hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (_ha : ∀ i, ∀ t ∈ J, 0 < a i t) (_hq : ∀ t ∈ J, q t ≠ 0) {t₀ : ℝ} (_ht₀ : t₀ ∈ J),
    ∀ t ∈ J, q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i =
        (SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) ∧
      ((SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e))) ^
        mergeM (List.ofFn n) (List.ofFn e) = T t := by
  intro h
  have := (@h Set.univ isPreconnected_univ 1 (fun _ => 2) (fun _ => 1) (fun _ => two_pos) (fun _ _ => 1) jmp _
    (fun _ => rfl) (fun _ _ _ => one_pos) (fun t _ => jmp_ne t) 0 trivial (-1) trivial).1
  simp [jmp] at this
  norm_num at this

/-- SR and SR-odd are pointwise (signs read at `t`): any functions, continuous or not, at any `t`. -/
example (t : ℝ) : jmp t * ∏ _i : Fin 1, oroot 3 (jmp t) ^ 1 =
    oroot (mergeM (List.ofFn fun _ : Fin 1 => 3) (List.ofFn fun _ : Fin 1 => 1))
      (jmp t ^ mergeM (List.ofFn fun _ : Fin 1 => 3) (List.ofFn fun _ : Fin 1 => 1) *
        ∏ _i : Fin 1, jmp t ^ (mergeM (List.ofFn fun _ : Fin 1 => 3) (List.ofFn fun _ : Fin 1 => 1) * 1 / 3)) :=
  sign_real_odd (fun _ : Fin 1 => 3) (fun _ => 1) (fun _ => rfl) (fun _ => jmp) jmp _ (fun _ => rfl) t

end Risch.C7b.Sign.Audit
