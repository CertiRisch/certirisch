import Risch.FF.CanonDefs

/-!
# ADR 0051 route A (A2-S2): the coprimality checker is sound

Proved in `den`'s ring `ℤ[x_ℕ]` (`check_sound_den`), then moved to `ℤ[c₀…c_k]` through `ρ`, `denK`'s
map, a retraction of `rename Fin.val` (`check_sound'`). The `lvl` step isolates `x_v` with `ψ v :
ℤ[x_ℕ] ≃ (ℤ[x_{≠v}])[X]`: a divisor of the nonzero `r`, free of `x_v`, is a constant there, so it
divides every coefficient of a level-`v` element (`ψ_denT_dvd_coeffs`).
-/

set_option autoImplicit false

namespace Risch.FF

open SP MvPolynomial

namespace CanonProof

/-! ## `ψ v`: `x_v` isolated (`ℤ[x_ℕ] ≃ (ℤ[x_{≠v}])[X]`) -/

/-- `x_v` as the polynomial variable over the other variables. -/
noncomputable def ψ (v : ℕ) : MvPolynomial ℕ ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {b // b ≠ v} ℤ) :=
  (renameEquiv ℤ (Equiv.optionSubtypeNe v).symm).trans (optionEquivLeft ℤ _)

theorem ψ_X_self (v : ℕ) : ψ v (X v) = Polynomial.X := by
  have : (Equiv.optionSubtypeNe v).symm v = none := by
    rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_none]
  simp [ψ, renameEquiv, this, optionEquivLeft_X_none]

theorem ψ_X_ne {v w : ℕ} (h : w ≠ v) : ψ v (X w) = Polynomial.C (X ⟨w, h⟩) := by
  have : (Equiv.optionSubtypeNe v).symm w = some ⟨w, h⟩ := by
    rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_some]
  simp [ψ, renameEquiv, this, optionEquivLeft_X_some]

theorem ψ_C (v : ℕ) (a : ℤ) : ψ v (C a) = Polynomial.C (C a) := by
  simp [ψ, renameEquiv]

/-! ## Polynomials free of `x_v` are constants under `ψ v` -/

mutual
theorem ψ_den_const (v : ℕ) : ∀ x : SP, WF x → varsBelow v x → ∃ q, ψ v (den x) = Polynomial.C q
  | c a, _, _ => ⟨C a, by simp [den]⟩
  | p w ts, hx, hb => ψ_denT_const v w ts hx.1 hb
theorem ψ_denT_const (v w : ℕ) : ∀ ts : List (ℕ × SP), WFT w ts → w < v →
    ∃ q, ψ v (den.denT w ts) = Polynomial.C q
  | [], _, _ => ⟨0, by simp [den.denT]⟩
  | (e, a) :: ts, h, hw => by
    obtain ⟨_, ha, hba, _, ht⟩ := h
    obtain ⟨qa, hqa⟩ := ψ_den_const v a ha (varsBelow_mono (le_of_lt hw) hba)
    obtain ⟨qt, hqt⟩ := ψ_denT_const v w ts ht hw
    exact ⟨X ⟨w, ne_of_lt hw⟩ ^ e * qa + qt, by
      simp [den.denT, map_add, map_mul, map_pow, ψ_X_ne (ne_of_lt hw), hqa, hqt]⟩
end

/-- The members of a well-formed term list. -/
theorem WFT.mem {v : ℕ} : ∀ {ts : List (ℕ × SP)}, WFT v ts → ∀ t ∈ ts,
    t.2.isZero = false ∧ WF t.2 ∧ varsBelow v t.2
  | [], _, t, ht => absurd ht (List.not_mem_nil)
  | (e, a) :: ts, h, t, ht => by
    obtain ⟨h1, h2, h3, _, h5⟩ := h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨h1, h2, h3⟩
    · exact WFT.mem h5 t ht

/-- Above the exponents of a term list, `ψ v` of it has no coefficients. -/
theorem ψ_denT_coeff_high (v : ℕ) : ∀ (ts : List (ℕ × SP)) (e : ℕ), WFT v ts →
    (∀ t ∈ ts, t.1 < e) → ∀ i, e ≤ i → (ψ v (den.denT v ts)).coeff i = 0
  | [], _, _, _, i, _ => by simp [den.denT]
  | (e', a) :: ts, e, h, hlt, i, hi => by
    have h' := h
    obtain ⟨_, ha, hba, _, ht⟩ := h'
    obtain ⟨qa, hqa⟩ := ψ_den_const v a ha hba
    have he' : e' < e := hlt _ List.mem_cons_self
    have rest := ψ_denT_coeff_high v ts e ht (fun t htm => hlt t (List.mem_cons_of_mem _ htm)) i hi
    simp only [den.denT, map_add, map_mul, map_pow, ψ_X_self, hqa, Polynomial.coeff_add, rest,
      add_zero, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
    split_ifs with h1 h2 <;> first | rfl | omega

/-- A constant divisor of a level-`v` polynomial divides each of its coefficients in `x_v`. -/
theorem ψ_denT_dvd_coeffs (v : ℕ) (g0 : MvPolynomial {b // b ≠ v} ℤ) :
    ∀ ts : List (ℕ × SP), WFT v ts → Polynomial.C g0 ∣ ψ v (den.denT v ts) →
      ∀ t ∈ ts, Polynomial.C g0 ∣ ψ v (den t.2)
  | [], _, _, t, ht => absurd ht (List.not_mem_nil)
  | (e, a) :: ts, h, hd, t, ht => by
    have h' := h
    obtain ⟨_, ha, hba, hlt, hts⟩ := h'
    obtain ⟨qa, hqa⟩ := ψ_den_const v a ha hba
    have hP : ψ v (den.denT v ((e, a) :: ts)) =
        Polynomial.X ^ e * Polynomial.C qa + ψ v (den.denT v ts) := by
      simp [den.denT, map_add, map_mul, map_pow, ψ_X_self, hqa]
    have hcoeff : (ψ v (den.denT v ((e, a) :: ts))).coeff e = qa := by
      rw [hP, Polynomial.coeff_add, ψ_denT_coeff_high v ts e hts hlt e le_rfl,
        Polynomial.coeff_X_pow_mul']
      simp
    have hqa_dvd : Polynomial.C g0 ∣ Polynomial.C qa :=
      Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 (fun i => by
        rw [Polynomial.coeff_C]; split_ifs
        · exact hcoeff ▸ (Polynomial.C_dvd_iff_dvd_coeff _ _).1 hd e
        · exact dvd_zero _)
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hqa ▸ hqa_dvd
    · refine ψ_denT_dvd_coeffs v g0 ts hts ?_ t ht
      have := dvd_sub hd (dvd_mul_of_dvd_right hqa_dvd (Polynomial.X ^ e))
      rwa [hP, add_sub_cancel_left] at this

/-- A divisor of a nonzero polynomial free of `x_v` is free of `x_v`. -/
theorem ψ_dvd_const {v : ℕ} {G : MvPolynomial ℕ ℤ} {r : SP} (hr : WF r) (hr0 : r.isZero = false)
    (hrv : varsBelow v r) (hG : G ∣ den r) : ∃ g0, ψ v G = Polynomial.C g0 := by
  obtain ⟨q, hq⟩ := ψ_den_const v r hr hrv
  have hne : ψ v (den r) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (ψ v).injective]; exact den_ne_zero r hr hr0
  have hdeg := Polynomial.natDegree_le_of_dvd (map_dvd (ψ v) hG) hne
  rw [hq, Polynomial.natDegree_C] at hdeg
  exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)⟩

/-! ## The combination `comb s L` -/

theorem mem_zipWith_mul : ∀ (s L : List SP) (z : SP), z ∈ List.zipWith mul s L →
    ∃ a ∈ s, ∃ b ∈ L, z = mul a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: s, b :: L, z, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := mem_zipWith_mul s L z h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', rfl⟩

theorem dvd_foldl_add {G : MvPolynomial ℕ ℤ} : ∀ (l : List SP) (acc : SP), G ∣ den acc →
    (∀ z ∈ l, G ∣ den z) → G ∣ den (l.foldl add acc)
  | [], _, h, _ => h
  | z :: l, acc, h, hl => by
    simp only [List.foldl_cons]
    exact dvd_foldl_add l _ (by rw [den_add]; exact dvd_add h (hl z List.mem_cons_self))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem dvd_den_comb {G : MvPolynomial ℕ ℤ} (s L : List SP) (hL : ∀ l ∈ L, G ∣ den l) :
    G ∣ den (CopCert.comb s L) := by
  refine dvd_foldl_add _ _ (by simp [den]) ?_
  intro z hz
  obtain ⟨a, -, b, hb, rfl⟩ := mem_zipWith_mul s L z hz
  rw [den_mul]; exact dvd_mul_of_dvd_right (hL b hb) _

theorem wf_foldl_add {b : ℕ} : ∀ (l : List SP) (acc : SP), WF acc ∧ varsBelow b acc →
    (∀ z ∈ l, WF z ∧ varsBelow b z) → WF (l.foldl add acc) ∧ varsBelow b (l.foldl add acc)
  | [], _, h, _ => h
  | z :: l, acc, h, hl => by
    simp only [List.foldl_cons]
    have hz := hl z List.mem_cons_self
    exact wf_foldl_add l _ (wf_add h.1 hz.1 h.2 hz.2) (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem wf_comb {b : ℕ} (s L : List SP) (hs : ∀ y ∈ s, WF y ∧ varsBelow b y)
    (hL : ∀ l ∈ L, WF l ∧ varsBelow b l) :
    WF (CopCert.comb s L) ∧ varsBelow b (CopCert.comb s L) := by
  refine wf_foldl_add _ _ ⟨trivial, trivial⟩ ?_
  intro z hz
  obtain ⟨a, ha, c', hc, rfl⟩ := mem_zipWith_mul s L z hz
  exact wf_mul (hs a ha).1 (hL c' hc).1 (hs a ha).2 (hL c' hc).2

/-! ## A2-S2 in `ℤ[x_ℕ]` -/

theorem isUnitSP_den {x : SP} (h : CopCert.isUnitSP x = true) : IsUnit (den x) := by
  unfold CopCert.isUnitSP at h
  split at h
  · simp [den]
  · simp [den]
  · exact absurd h (by simp)

theorem varsBelow_of_lvl_lt {v : ℕ} : ∀ {x : SP}, x.lvl < (v : ℤ) → varsBelow v x
  | c _, _ => trivial
  | p w _, h => by simp only [lvl] at h; exact (by omega : w < v)

theorem eq_c_of_lvl_neg : ∀ {x : SP}, x.lvl < 0 → x = c (CopCert.intOf x)
  | c _, _ => rfl
  | p w _, h => by simp only [lvl] at h; omega

theorem ints_dvd {G : MvPolynomial ℕ ℤ} : ∀ (l : List SP) (acc : ℕ), G ∣ C (acc : ℤ) →
    (∀ x ∈ l, x.lvl < 0 ∧ G ∣ den x) →
    G ∣ C ((l.foldl (fun g x => Nat.gcd g (CopCert.intOf x).natAbs) acc : ℕ) : ℤ)
  | [], _, h, _ => h
  | x :: l, acc, h, hl => by
    simp only [List.foldl_cons]
    refine ints_dvd l _ ?_ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx0, hxG⟩ := hl x List.mem_cons_self
    rw [eq_c_of_lvl_neg hx0] at hxG
    simp only [den] at hxG
    have e : ((Nat.gcd acc (CopCert.intOf x).natAbs : ℕ) : ℤ) =
        (acc : ℤ) * Int.gcdA acc (CopCert.intOf x) + CopCert.intOf x * Int.gcdB acc (CopCert.intOf x) := by
      rw [← Int.gcd_eq_gcd_ab]; simp [Int.gcd]
    rw [e, map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hxG _)

theorem lvl_eq_nat {x : SP} {v : ℕ} (h : x.lvl = (v : ℤ)) : ∃ ts, x = p v ts := by
  cases x with
  | c a => simp only [lvl] at h; omega
  | p w ts => simp only [lvl, Nat.cast_inj] at h; exact ⟨ts, h ▸ rfl⟩

theorem den_p (v : ℕ) (ts : List (ℕ × SP)) : den (p v ts) = den.denT v ts := by simp [den]

/-- **A2-S2 in `ℤ[x_ℕ]`.** -/
theorem check_sound_den (b : ℕ) : ∀ (cert : CopCert) (L : List SP), CopCert.check b cert L = true →
    (∀ l ∈ L, WF l ∧ varsBelow b l) → ∀ G : MvPolynomial ℕ ℤ, (∀ l ∈ L, G ∣ den l) → IsUnit G
  | .unit i, L, hc, _, G, hG => by
    simp only [CopCert.check] at hc
    split at hc
    · rename_i x hx
      exact isUnit_of_dvd_unit (hG x (List.mem_of_getElem? hx)) (isUnitSP_den hc)
    · exact absurd hc (by simp)
  | .ints, L, hc, _, G, hG => by
    simp only [CopCert.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hc
    have := ints_dvd L 0 (by simp) (fun x hx => ⟨hc.1 x hx, hG x hx⟩)
    rw [hc.2] at this
    exact isUnit_of_dvd_unit this (by simp)
  | .lvl v s sub, L, hc, hL, G, hG => by
    simp only [CopCert.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at hc
    obtain ⟨⟨⟨-, hs⟩, hr0, hrv⟩, hsub⟩ := hc
    have hs' : ∀ y ∈ s, WF y ∧ varsBelow b y := fun y hy =>
      ⟨wfB_sound (hs y hy).1, bdB_sound (hs y hy).2⟩
    have hr := wf_comb s L hs' hL
    obtain ⟨g0, hg0⟩ := ψ_dvd_const hr.1 hr0 (varsBelow_of_lvl_lt hrv) (dvd_den_comb s L hG)
    have hGψ : G = (ψ v).symm (Polynomial.C g0) := by rw [← hg0, AlgEquiv.symm_apply_apply]
    refine check_sound_den b sub (CopCert.coeffsV v L) hsub ?_ G ?_
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
      split at hyx
      · rename_i hxv
        obtain ⟨ts, rfl⟩ := lvl_eq_nat hxv
        · simp only [terms, ite_true, List.mem_map] at hyx
          obtain ⟨t, ht, rfl⟩ := hyx
          have hxw := hL _ hx
          have m := WFT.mem hxw.1.1 t ht
          exact ⟨m.2.1, varsBelow_mono (le_of_lt hxw.2) m.2.2⟩
      · rw [List.mem_singleton] at hyx; rw [hyx]; exact hL x hx
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
      split at hyx
      · rename_i hxv
        obtain ⟨ts, rfl⟩ := lvl_eq_nat hxv
        · simp only [terms, ite_true, List.mem_map] at hyx
          obtain ⟨t, ht, rfl⟩ := hyx
          have hxw := hL _ hx
          have hd : Polynomial.C g0 ∣ ψ v (den.denT v ts) := by
            rw [← den_p, ← hg0]; exact map_dvd (ψ v) (hG _ hx)
          have := map_dvd (ψ v).symm (ψ_denT_dvd_coeffs v g0 ts hxw.1.1 hd t ht)
          rwa [AlgEquiv.symm_apply_apply, ← hGψ] at this
      · rw [List.mem_singleton] at hyx; rw [hyx]; exact hG x hx

/-- `denK k`'s map, a retraction of `rename Fin.val`. -/
noncomputable def ρ (k : ℕ) : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (Fin (k + 1)) ℤ :=
  aeval (fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0)

theorem ρ_rename (k : ℕ) (g : MvPolynomial (Fin (k + 1)) ℤ) :
    ρ k (rename (fun i : Fin (k + 1) => (i : ℕ)) g) = g := by
  have : (ρ k).comp (rename (fun i : Fin (k + 1) => (i : ℕ))) = AlgHom.id ℤ _ :=
    algHom_ext fun i => by simp [ρ]; intro h; exact absurd i.isLt (by omega)
  exact congrArg (fun f : MvPolynomial (Fin (k + 1)) ℤ →ₐ[ℤ] _ => f g) this

/-- **A2-S2.** -/
theorem check_sound' {k : ℕ} (cert : CopCert) (L : List SP)
    (hc : CopCert.check (k + 1) cert L = true) (hL : ∀ l ∈ L, WF l ∧ varsBelow (k + 1) l)
    (g : MvPolynomial (Fin (k + 1)) ℤ) (hg : ∀ l ∈ L, g ∣ denK k l) : IsUnit g := by
  have hG : IsUnit (rename (fun i : Fin (k + 1) => (i : ℕ)) g) :=
    check_sound_den (k + 1) cert L hc hL _ fun l hl => by
      rw [← rename_denK (hL l hl).1 (hL l hl).2]; exact map_dvd _ (hg l hl)
  simpa [ρ_rename] using hG.map (ρ k)

end CanonProof

end Risch.FF
