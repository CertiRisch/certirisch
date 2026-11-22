import Risch.TanP.Defs

/-!
# ADR 0053 T1: the front end's readers (TP-S1a–c)

`ratOf?` decides rationality over a `ConstSpan` field (TP-S1a), `linT` reads exactly TD8's
`Affine` forms (TP-S1b), and `qgcd` is the positive generator of the group the ratios generate
(TP-S1c).
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run

section Readers

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

omit [DecidableEq K] in
/-- `frame [1] (r·1) = r • frame [1] 1` (`frame_lin` at `F = [1]`). -/
private theorem frame_one_rat (r : ℚ) :
    ConstSpan.frame [(1 : K)] (r : K) = r • ConstSpan.frame [(1 : K)] 1 := by
  have h := ConstSpan.frame_lin [(1 : K)] (fun _ => r)
  simpa using h

omit [DecidableEq K] in
/-- `frame [1] 1 ≠ 0` (`frame_inj` at `F = [1]`). -/
private theorem frame_one_ne : ConstSpan.frame [(1 : K)] 1 ≠ 0 := by
  intro h
  have h1 := ConstSpan.frame_inj [(1 : K)] (fun _ => 1)
  simp only [Rat.cast_one, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    List.get_eq_getElem, List.length_singleton] at h1
  exact one_ne_zero (h1 (by simpa using h))

/-- **TP-S1a. `ratOf?` decides rationality** (sound and complete). -/
theorem ratOf?_spec (c : K) (r : ℚ) : ratOf? c = some r ↔ c = (r : K) := by
  constructor
  · intro h
    unfold ratOf? at h
    dsimp only at h
    split at h
    · simp at h
    · split_ifs at h with hc
      cases h; exact hc.symm
  · rintro rfl
    have hw := frame_one_ne (K := K)
    have hv := frame_one_rat (K := K) r
    unfold ratOf?
    dsimp only
    split
    · rename_i hn
      exfalso; apply hw; funext j
      have := List.find?_eq_none.mp hn j (List.mem_finRange j)
      simpa using this
    · rename_i j hj
      have hj0 : ConstSpan.frame [(1 : K)] 1 j ≠ 0 := by
        simpa using List.find?_some hj
      have hr : ConstSpan.frame [(1 : K)] (r : K) j / ConstSpan.frame [(1 : K)] 1 j = r := by
        rw [hv, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hj0, mul_one]
      simp [hr]

set_option linter.unusedSectionVars false in
/-- **TP-S1b. `linT` reads exactly the affine forms** of TD8. -/
theorem linT_iff (e : ExprT K) (α β : K) : linT e = some (α, β) ↔ Affine e α β := by
  constructor
  · intro h
    induction e generalizing α β with
    | x => simp [linT] at h; obtain ⟨rfl, rfl⟩ := h; exact .x
    | cst c => simp [linT] at h; obtain ⟨rfl, rfl⟩ := h; exact .cst c
    | add a b iha ihb =>
      simp only [linT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨a₁, b₁⟩, h1, ⟨a₂, b₂⟩, h2, rfl, rfl⟩ := h
      exact .add (iha _ _ h1) (ihb _ _ h2)
    | neg a iha =>
      simp only [linT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨a₁, b₁⟩, h1, rfl, rfl⟩ := h
      exact .neg (iha _ _ h1)
    | mul a b iha ihb =>
      simp only [linT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a₁, b₁⟩, h1, ⟨a₂, b₂⟩, h2, h⟩ := h
      split_ifs at h with ha hb
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .mulL (ha ▸ iha _ _ h1) (ihb _ _ h2)
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .mulR (iha _ _ h1) ha (hb ▸ ihb _ _ h2)
    | inv a iha =>
      simp only [linT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a₁, b₁⟩, h1, h⟩ := h
      split_ifs at h with hab
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inv (hab.1 ▸ iha _ _ h1) hab.2
    | zpow a k _ => simp [linT] at h
    | sin a _ => simp [linT] at h
    | cos a _ => simp [linT] at h
  · intro h
    induction h with
    | x => rfl
    | cst c => rfl
    | add _ _ h1 h2 => simp [linT, h1, h2]
    | neg _ h1 => simp [linT, h1]
    | mulL _ _ h1 h2 => simp [linT, h1, h2]
    | mulR _ hα _ h1 h2 => simp [linT, h1, h2, hα]
    | inv _ hβ h1 => simp [linT, h1, hβ]

end Readers

/-! ## TP-S1c: `qgcd` -/

section QGcd

/-- The numerator part of `qgcd`: the gcd of the numerators' absolute values. -/
private def gF (rs : List ℚ) : ℕ := rs.foldl (fun (g : ℕ) r => Nat.gcd g r.num.natAbs) 0
/-- The denominator part of `qgcd`: the lcm of the denominators. -/
private def lF (rs : List ℚ) : ℕ := rs.foldl (fun (l : ℕ) r => Nat.lcm l r.den) 1

private theorem qgcd_eq (rs : List ℚ) : qgcd rs = (gF rs : ℚ) / (lF rs : ℚ) := rfl

private theorem gF_snoc (rs : List ℚ) (r : ℚ) : gF (rs ++ [r]) = Nat.gcd (gF rs) r.num.natAbs := by
  simp [gF, List.foldl_append]

private theorem lF_snoc (rs : List ℚ) (r : ℚ) : lF (rs ++ [r]) = Nat.lcm (lF rs) r.den := by
  simp [lF, List.foldl_append]

private theorem lF_pos (rs : List ℚ) : 0 < lF rs := by
  induction rs using List.reverseRecOn with
  | nil => simp [lF]
  | append_singleton rs r ih => rw [lF_snoc]; exact Nat.lcm_pos ih r.den_pos

private theorem den_dvd_lF (rs : List ℚ) : ∀ r ∈ rs, r.den ∣ lF rs := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton rs r ih =>
    intro s hs
    rw [lF_snoc]
    rcases List.mem_append.mp hs with hs | hs
    · exact (ih s hs).trans (Nat.dvd_lcm_left _ _)
    · rw [List.mem_singleton.mp hs]; exact Nat.dvd_lcm_right _ _

private theorem gF_dvd (rs : List ℚ) : ∀ r ∈ rs, gF rs ∣ r.num.natAbs := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton rs r ih =>
    intro s hs
    rw [gF_snoc]
    rcases List.mem_append.mp hs with hs | hs
    · exact (Nat.gcd_dvd_left _ _).trans (ih s hs)
    · rw [List.mem_singleton.mp hs]; exact Nat.gcd_dvd_right _ _

private theorem coprime_gF_lF (rs : List ℚ) : Nat.Coprime (gF rs) (lF rs) := by
  induction rs using List.reverseRecOn with
  | nil => simp [gF, lF]
  | append_singleton rs r ih =>
    rw [gF_snoc, lF_snoc]
    have h1 : Nat.Coprime (Nat.gcd (gF rs) r.num.natAbs) (lF rs) :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) ih
    have h2 : Nat.Coprime (Nat.gcd (gF rs) r.num.natAbs) r.den :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) r.reduced
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right h1 h2)

/-- The two-term step: for `a/b` in lowest terms and `c/d` in lowest terms, `gcd(a,c)/lcm(b,d)`
is an integer combination of them. -/
private theorem two_step (a b c d : ℕ) (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (hb : 0 < b) (hd : 0 < d) :
    ∃ x y : ℤ, ((Nat.gcd a c : ℕ) : ℚ) / (Nat.lcm b d : ℕ) =
      x * ((a : ℚ) / b) + y * ((c : ℚ) / d) := by
  set g := Nat.gcd b d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hb
  obtain ⟨b', hb'⟩ : g ∣ b := Nat.gcd_dvd_left b d
  obtain ⟨d', hd'⟩ : g ∣ d := Nat.gcd_dvd_right b d
  have hb'0 : 0 < b' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hb'; omega)
  have hd'0 : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hd'; omega)
  have hcop : Nat.Coprime b' d' := by
    have := Nat.coprime_div_gcd_div_gcd (m := b) (n := d) hg0
    rw [← hg] at this
    rwa [hb', Nat.mul_div_cancel_left _ hg0, hd', Nat.mul_div_cancel_left _ hg0] at this
  have hlcm : Nat.lcm b d = g * b' * d' := by
    have h := Nat.gcd_mul_lcm b d
    rw [← hg, hb', hd'] at h
    have : g * Nat.lcm (g * b') (g * d') = g * (g * b' * d') := by rw [h]; ring
    rw [hb', hd']; exact Nat.eq_of_mul_eq_mul_left hg0 this
  -- `gcd (a d', c b') = gcd a c`
  have hd'c : Nat.Coprime d' c := (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hd'.symm) hcd).symm
  have hb'a : Nat.Coprime b' a := (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hb'.symm) hab).symm
  have hgg : Nat.gcd (a * d') (c * b') = Nat.gcd a c := by
    rw [Nat.Coprime.gcd_mul_right_cancel a (Nat.Coprime.mul_right hd'c hcop.symm)]
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel c hb'a, Nat.gcd_comm]
  refine ⟨(a * d').gcdA (c * b'), (a * d').gcdB (c * b'), ?_⟩
  have hB := Nat.gcd_eq_gcd_ab (a * d') (c * b')
  rw [hgg] at hB
  have hBq : ((Nat.gcd a c : ℕ) : ℚ) =
      ((a * d' : ℕ) : ℚ) * ((a * d').gcdA (c * b') : ℚ) +
        ((c * b' : ℕ) : ℚ) * ((a * d').gcdB (c * b') : ℚ) := by exact_mod_cast hB
  rw [hBq, hlcm, hb', hd']
  have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'0.ne'
  have : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'0.ne'
  push_cast
  field_simp

/-- `|n|/d` for `r = n/d` is `± r`. -/
private theorem natAbs_div_den (r : ℚ) : ∃ s : ℤ, ((r.num.natAbs : ℕ) : ℚ) / r.den = s * r := by
  rcases le_or_gt 0 r.num with h | h
  · refine ⟨1, ?_⟩
    rw [Int.cast_one, one_mul]; conv_rhs => rw [← Rat.num_div_den r]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]
  · refine ⟨-1, ?_⟩
    conv_rhs => rw [← Rat.num_div_den r]
    have : ((r.num.natAbs : ℕ) : ℚ) = -(r.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [this]; push_cast; ring

private theorem zip_scale (x : ℤ) (m : List ℤ) (rs : List ℚ) :
    (List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) (m.map (fun a => x * a)) rs).sum =
      x * (List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) m rs).sum := by
  induction m generalizing rs with
  | nil => simp
  | cons a m ih =>
    cases rs with
    | nil => simp
    | cons r rs => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]; push_cast; ring

private theorem gF_lattice (rs : List ℚ) :
    ∃ m : List ℤ, m.length = rs.length ∧
      (gF rs : ℚ) / (lF rs : ℚ) = (List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) m rs).sum := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp [gF]⟩
  | append_singleton rs r ih =>
    obtain ⟨m, hm, hs⟩ := ih
    obtain ⟨x, y, hxy⟩ := two_step (gF rs) (lF rs) r.num.natAbs r.den (coprime_gF_lF rs) r.reduced
      (lF_pos rs) r.den_pos
    obtain ⟨s, hsr⟩ := natAbs_div_den r
    refine ⟨m.map (fun a => x * a) ++ [y * s], by simp [hm], ?_⟩
    rw [gF_snoc, lF_snoc, hxy, hsr, hs,
      List.zipWith_append (by simp [hm])]
    simp only [List.sum_append, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
      List.sum_nil, add_zero]
    rw [zip_scale]
    push_cast; ring

/-- **TP-S1c. `qgcd`.** For a nonempty list of nonzero rationals, `qgcd rs > 0`, every `r` is an
integer multiple of it, and it is an integer combination of them. -/
theorem qgcd_spec (rs : List ℚ) (hne : rs ≠ []) (h0 : ∀ r ∈ rs, r ≠ 0) :
    0 < qgcd rs ∧ (∀ r ∈ rs, (r / qgcd rs).den = 1) ∧
      ∃ m : List ℤ, m.length = rs.length ∧ qgcd rs = (List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) m rs).sum := by
  obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil rs hne
  have hG : 0 < gF rs := by
    refine Nat.pos_of_ne_zero fun hz => ?_
    have := gF_dvd rs r₀ hr₀
    rw [hz, zero_dvd_iff, Int.natAbs_eq_zero, Rat.num_eq_zero] at this
    exact h0 r₀ hr₀ this
  have hL := lF_pos rs
  have hGq : (0 : ℚ) < gF rs := by exact_mod_cast hG
  have hLq : (0 : ℚ) < lF rs := by exact_mod_cast hL
  refine ⟨by rw [qgcd_eq]; positivity, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, hk⟩ := (Int.natCast_dvd.mpr (gF_dvd rs r hr) : ((gF rs : ℕ) : ℤ) ∣ r.num)
    obtain ⟨l, hl⟩ := den_dvd_lF rs r hr
    have : r / qgcd rs = ((k * l : ℤ) : ℚ) := by
      rw [qgcd_eq]
      conv_lhs => rw [← Rat.num_div_den r]
      rw [hk, hl]
      have : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
      push_cast
      field_simp
    rw [this, Rat.den_intCast]
  · rw [qgcd_eq]; exact gF_lattice rs

end QGcd

end Risch.TanP
