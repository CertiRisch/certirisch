import Risch.FF.CanonCheck
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# ADR 0051 route A (A2-S1, A2-S4): canonicity of `SP` and uniqueness of the accepted pair

S1 in `den`'s ring (`eq_of_den_eq`, with `eqT_of_denT_eq` on term lists): under `ψ w` a well-formed
`p w us` has a nonzero coefficient at its leading exponent `e > 0`, where anything free of `x_w` has
none; term lists are compared head by head. S4 (`okCanon_unique'`): both pairs are coprime (S2),
`N·D' = N'·D` gives `D ∣ D'` and `D' ∣ D`, so `D' = ±D` (units of `ℤ[c₀…c_k]` are `±1`), and the
positive `lint` excludes `−D`; then S1.
-/

set_option autoImplicit false

namespace Risch.FF

open SP MvPolynomial

namespace CanonProof

/-- The head coefficient of a well-formed term list in `x_w`, under `ψ w`: nonzero. -/
theorem ψ_denT_coeff_head (w e : ℕ) (b : SP) (us : List (ℕ × SP)) (h : WFT w ((e, b) :: us)) :
    ∃ qb, ψ w (den b) = Polynomial.C qb ∧ qb ≠ 0 ∧
      (ψ w (den.denT w ((e, b) :: us))).coeff e = qb := by
  obtain ⟨hb0, hb, hbw, hlt, hus⟩ := h
  obtain ⟨qb, hqb⟩ := ψ_den_const w b hb hbw
  refine ⟨qb, hqb, ?_, ?_⟩
  · rintro rfl
    have : ψ w (den b) = 0 := by rw [hqb, map_zero]
    exact den_ne_zero b hb hb0 ((map_eq_zero_iff _ (ψ w).injective).1 this)
  · simp only [den.denT, map_add, map_mul, map_pow, ψ_X_self, hqb, Polynomial.coeff_add,
      ψ_denT_coeff_high w us e hus hlt e le_rfl, Polynomial.coeff_X_pow_mul']
    simp

/-- A polynomial free of `x_w` has no coefficient at a positive power of `x_w`. -/
theorem ψ_coeff_pos_of_free {w e : ℕ} {x : SP} (hx : WF x) (hxw : varsBelow w x) (he : 0 < e) :
    (ψ w (den x)).coeff e = 0 := by
  obtain ⟨q, hq⟩ := ψ_den_const w x hx hxw
  rw [hq, Polynomial.coeff_C]; simp; omega

mutual
/-- **A2-S1 in `ℤ[x_ℕ]`.** Well-formed polynomials with the same meaning are equal. -/
theorem eq_of_den_eq : ∀ x y : SP, WF x → WF y → den x = den y → x = y
  | c a, c a', _, _, h => by
    simp only [den] at h; rw [C_inj] at h; rw [h]
  | c a, p w us, _, hy, h => by
    obtain ⟨e, b, us', rfl, he⟩ := hy.2
    obtain ⟨qb, -, hqb0, hcoeff⟩ := ψ_denT_coeff_head w e b us' hy.1
    have := ψ_coeff_pos_of_free (w := w) (x := c a) trivial trivial he
    rw [h, den_p, hcoeff] at this; exact absurd this hqb0
  | p v ts, c a', hx, _, h => by
    obtain ⟨e, b, ts', rfl, he⟩ := hx.2
    obtain ⟨qb, -, hqb0, hcoeff⟩ := ψ_denT_coeff_head v e b ts' hx.1
    have := ψ_coeff_pos_of_free (w := v) (x := c a') trivial trivial he
    rw [← h, den_p, hcoeff] at this; exact absurd this hqb0
  | p v ts, p w us, hx, hy, h => by
    rcases lt_trichotomy v w with hvw | rfl | hvw
    · obtain ⟨e, b, us', rfl, he⟩ := hy.2
      obtain ⟨qb, -, hqb0, hcoeff⟩ := ψ_denT_coeff_head w e b us' hy.1
      have := ψ_coeff_pos_of_free (w := w) (x := p v ts) hx hvw he
      rw [h, den_p, hcoeff] at this; exact absurd this hqb0
    · rw [den_p, den_p] at h
      rw [eqT_of_denT_eq v ts us hx.1 hy.1 h]
    · obtain ⟨e, b, ts', rfl, he⟩ := hx.2
      obtain ⟨qb, -, hqb0, hcoeff⟩ := ψ_denT_coeff_head v e b ts' hx.1
      have := ψ_coeff_pos_of_free (w := v) (x := p w us) hy hvw he
      rw [← h, den_p, hcoeff] at this; exact absurd this hqb0
/-- The term-list form: well-formed term lists in `x_v` with the same meaning are equal. -/
theorem eqT_of_denT_eq (v : ℕ) : ∀ ts us : List (ℕ × SP), WFT v ts → WFT v us →
    den.denT v ts = den.denT v us → ts = us
  | [], [], _, _, _ => rfl
  | [], (e, b) :: us, _, hu, h => by
    obtain ⟨qb, -, hqb0, hcoeff⟩ := ψ_denT_coeff_head v e b us hu
    rw [← h] at hcoeff; simp [den.denT] at hcoeff; exact absurd hcoeff.symm hqb0
  | (e, a) :: ts, [], ht, _, h => by
    obtain ⟨qa, -, hqa0, hcoeff⟩ := ψ_denT_coeff_head v e a ts ht
    rw [h] at hcoeff; simp [den.denT] at hcoeff; exact absurd hcoeff.symm hqa0
  | (e, a) :: ts, (e', b) :: us, ht, hu, h => by
    obtain ⟨qa, hqa, hqa0, hca⟩ := ψ_denT_coeff_head v e a ts ht
    obtain ⟨qb, hqb, hqb0, hcb⟩ := ψ_denT_coeff_head v e' b us hu
    have hP := congrArg (ψ v) h
    -- the leading exponents agree
    have hee : e = e' := by
      rcases lt_trichotomy e e' with hl | hl | hl
      · have := ψ_denT_coeff_high v ((e, a) :: ts) e' ht
          (fun t htm => by
            rcases List.mem_cons.mp htm with rfl | htm
            · exact hl
            · exact lt_trans (ht.2.2.2.1 t htm) hl) e' le_rfl
        rw [hP, hcb] at this; exact absurd this hqb0
      · exact hl
      · have := ψ_denT_coeff_high v ((e', b) :: us) e hu
          (fun t htm => by
            rcases List.mem_cons.mp htm with rfl | htm
            · exact hl
            · exact lt_trans (hu.2.2.2.1 t htm) hl) e le_rfl
        rw [← hP, hca] at this; exact absurd this hqa0
    subst hee
    -- the head coefficients agree
    have hq : qa = qb := by rw [← hca, ← hcb, hP]
    have hab : a = b := eq_of_den_eq a b ht.2.1 hu.2.1
      ((ψ v).injective (by rw [hqa, hqb, hq]))
    subst hab
    -- the tails agree
    have htail : den.denT v ts = den.denT v us := by
      simp only [den.denT] at h; exact add_left_cancel h
    rw [eqT_of_denT_eq v ts us ht.2.2.2.2 hu.2.2.2.2 htail]
end

/-- **A2-S1.** -/
theorem eq_of_denK_eq' {k : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow (k + 1) x)
    (by' : varsBelow (k + 1) y) (h : denK k x = denK k y) : x = y :=
  eq_of_den_eq x y hx hy (by rw [← rename_denK hx bx, ← rename_denK hy by', h])

theorem lint_neg : ∀ x : SP, lint (neg x) = - lint x
  | c _ => rfl
  | p _ [] => by simp [neg, negT, lint]
  | p v ((e, a) :: ts) => by simp only [neg, negT, lint]; exact lint_neg a

end CanonProof

/-- The class check, in meaning (P-S5, P-S6). -/
theorem cls_iff {k : ℕ} (x : FQpair k) {n d : SP} (hn : WF n) (bn : varsBelow (k + 1) n)
    (hd : WF d) (bd : varsBelow (k + 1) d) :
    (sub (mul n x.d.val) (mul x.n.val d)).isZero = true ↔
      denK k n * denK k x.d.val = denK k x.n.val * denK k d := by
  have h1 := wf_mul hn x.d.wf bn x.d.bd
  have h2 := wf_mul x.n.wf hd x.n.bd bd
  have h3 := wf_neg h2.1 h2.2
  have h4 := wf_add h1.1 h3.1 h1.2 h3.2
  rw [show sub (mul n x.d.val) (mul x.n.val d) = add (mul n x.d.val) (neg (mul x.n.val d)) from rfl,
    ← denK_eq_zero_iff h4.1 h4.2, denK_add, denK_neg, denK_mul, denK_mul, ← sub_eq_add_neg,
    sub_eq_zero]

namespace CanonProof

/-- The accepted pair is coprime in meaning (A2-S2). -/
theorem okCanon_relPrime {k : ℕ} {x : FQpair k} {n d : SP} {cert : CopCert}
    (h : okCanon x n d cert = true) : IsRelPrime (denK k n) (denK k d) := by
  obtain ⟨h1, h2, h3, h4, -, -, -, h8⟩ := okCanon_parts h
  intro g hn hd
  refine check_sound' cert [n, d] h8 ?_ g ?_
  · intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact ⟨wfB_sound h1, bdB_sound h2⟩
    · exact ⟨wfB_sound h3, bdB_sound h4⟩
  · intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact hn
    · exact hd

/-- **A2-S4.** -/
theorem okCanon_unique' {k : ℕ} {x : FQpair k} {n d n' d' : SP} {cert cert' : CopCert}
    (h : okCanon x n d cert = true) (h' : okCanon x n' d' cert' = true) : n = n' ∧ d = d' := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, -⟩ := okCanon_parts h
  obtain ⟨h1', h2', h3', h4', -, h6', h7', -⟩ := okCanon_parts h'
  have wn := wfB_sound h1; have bn := bdB_sound h2; have wd := wfB_sound h3; have bd := bdB_sound h4
  have wn' := wfB_sound h1'; have bn' := bdB_sound h2'; have wd' := wfB_sound h3'
  have bd' := bdB_sound h4'
  have e := (cls_iff x wn bn wd bd).1 h7
  have e' := (cls_iff x wn' bn' wd' bd').1 h7'
  have hY := x.d.denK_ne_zero x.hd
  have key : denK k n * denK k d' = denK k n' * denK k d := by
    apply mul_right_cancel₀ hY
    calc denK k n * denK k d' * denK k x.d.val
        = (denK k n * denK k x.d.val) * denK k d' := by ring
      _ = (denK k x.n.val * denK k d) * denK k d' := by rw [e]
      _ = (denK k x.n.val * denK k d') * denK k d := by ring
      _ = (denK k n' * denK k x.d.val) * denK k d := by rw [e']
      _ = denK k n' * denK k d * denK k x.d.val := by ring
  have r := okCanon_relPrime h
  have r' := okCanon_relPrime h'
  have hdd' : denK k d ∣ denK k d' := by
    have hm : denK k d ∣ denK k n * denK k d' := by rw [key]; exact dvd_mul_left _ _
    exact r.symm.dvd_of_dvd_mul_left hm
  have hd'd : denK k d' ∣ denK k d := by
    have hm : denK k d' ∣ denK k n' * denK k d := by rw [← key]; exact dvd_mul_left _ _
    exact r'.symm.dvd_of_dvd_mul_left hm
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdd' hd'd
  obtain ⟨z, hz, hzu⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have hdd : d' = d := by
    rcases Int.isUnit_iff.1 hz with rfl | rfl
    · rw [hzu, map_one, mul_one] at hu
      exact (eq_of_denK_eq' wd wd' bd bd' hu).symm
    · rw [hzu, map_neg, map_one, mul_neg_one, ← denK_neg] at hu
      have hn := wf_neg wd bd
      have := eq_of_denK_eq' hn.1 wd' hn.2 bd' hu
      rw [← this, lint_neg] at h6'
      omega
  subst hdd
  refine ⟨eq_of_denK_eq' wn wn' bn bn' (mul_right_cancel₀ hY ?_), rfl⟩
  rw [e, e']

end CanonProof

end Risch.FF
