import Risch.JacK.MumChain

/-!
# ADR 0027 K6 (F8): the reduction homomorphism, Mumford-level pieces

* `ordAt_u_split`: for a valid pair, `ord(u) = mult(u, v) + mult(u, −v)` at every point
  (`div u(x) = X + ιX` at the finite points);
* (more to come: the normalized function `ψ = χ·u_X`, its specialization, the pattern of `X`.)
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type} [Field k]

/-- **`div u = X + ιX`** at the finite points. -/
theorem ordAt_u_split {P u v : k[X]} (hu : u ≠ 0) (hdv : u ∣ P - v ^ 2) {a b : k}
    (hab : b ^ 2 = P.eval a) (h2 : (2 : k) ≠ 0) :
    ordAt P u 0 a b = mpDivK u v a b + mpDivK u (-v) a b := by
  classical
  have hvb : u.eval a = 0 → v.eval a ^ 2 = b ^ 2 := fun h0 => by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero hdv h0
    rw [eval_sub, eval_pow, sub_eq_zero] at this; rw [hab, this]
  unfold ordAt mpDivK
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl, nrm, zero_pow two_ne_zero, zero_mul, sub_zero, order_sh_eq _ (pow_ne_zero 2 hu) a,
      pow_two, rootMultiplicity_mul (mul_ne_zero hu hu)]
    by_cases hu0 : u.eval a = 0
    · have hv0 : v.eval a = 0 := by
        have := hvb hu0; rw [zero_pow two_ne_zero] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [if_pos ⟨hu0, hv0⟩, if_pos ⟨hu0, by rw [eval_neg, hv0, neg_zero]⟩]; push_cast; ring
    · rw [if_neg (fun h => hu0 h.1), if_neg (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]; simp
  · rw [if_neg hb]
    simp only [sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← sh, order_sh_eq u hu a]
    by_cases hu0 : u.eval a = 0
    · have hneq : -b ≠ b := fun h => hb (by
        have h3 : (2 : k) * b = 0 := by linear_combination -h
        exact (mul_eq_zero.1 h3).resolve_left h2)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hvb hu0) with h | h
      · rw [if_pos ⟨hu0, h⟩, if_neg (fun h' => hneq (by rw [eval_neg, h] at h'; exact h'.2))]
        simp
      · rw [if_neg (fun h' => hneq (by rw [← h]; exact h'.2)),
          if_pos ⟨hu0, by rw [eval_neg, h, neg_neg]⟩]
        simp
    · rw [if_neg (fun h => hu0 h.1), if_neg (fun h => hu0 h.1), rootMultiplicity_eq_zero hu0]; simp

section Psi

open Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] {ι : K →+* k}

/-- **The normalized function `ψ = χ·u_X`** (F8, re-review M-1 (i)): for `X` representing `m·D₀`,
some `A + B·y` over `K` has, at every point over an algebraically closed `k`, the orders
`m·div(D₀) + div(ιX)`. -/
theorem exists_psi [IsAlgClosed k] (h2 : (2 : k) ≠ 0) {P : Poly K} (hsep : (mapP ι P).Separable)
    (hodd : Odd (mapP ι P).natDegree) {D₀ X : MP K} {m : ℕ} (hR : RelK (ι := ι) P D₀ X m) :
    ∃ A B : K[X], ∀ x y : k, y ^ 2 = (mapP ι P).eval x →
      ordAt (mapP ι P) (A.map ι) (B.map ι) x y =
        m * mpDivK (mapP ι D₀.u) (mapP ι D₀.v) x y + mpDivK (mapP ι X.u) (-mapP ι X.v) x y := by
  obtain ⟨hXv, F, G, n, hn, hrel⟩ := hR
  obtain ⟨hXu, hXd⟩ := valid_map (ι := ι) hXv
  set Pk := mapP ι P
  set u := X.u
  -- `n` monic
  set n' := C (n.leadingCoeff)⁻¹ * n with hn'
  have hn'm : n'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hn))
  have hordn : ∀ x y : k, y ^ 2 = Pk.eval x → ordAt Pk (n'.map ι) 0 x y = ordAt Pk (n.map ι) 0 x y := by
    intro x y hxy
    rw [hn', Polynomial.map_mul, Polynomial.map_C, ordAt_mul_x h2 _ _ hxy,
      ordAt_C ((map_ne_zero ι).2 (inv_ne_zero (leadingCoeff_ne_zero.2 hn))), zero_add]
  -- `(F + G·y)·u` has no finite poles over `n`
  have hle : ∀ x y : k, y ^ 2 = Pk.eval x →
      ordAt Pk (n'.map ι) 0 x y ≤ ordAt Pk ((F * tp u).map ι) ((G * tp u).map ι) x y := by
    intro x y hxy
    have e1 : ordAt Pk ((F * tp u).map ι) ((G * tp u).map ι) x y =
        ordAt Pk (F.map ι) (G.map ι) x y + ordAt Pk (mapP ι u) 0 x y := by
      rw [← ordAt_mul h2 Pk _ _ _ _ x y (fun _ => hxy)]
      congr 1 <;> simp [mulA, mulB, mapP, Polynomial.map_mul] <;> ring
    rw [e1, ordAt_u_split hXu hXd hxy h2, hordn x y hxy]
    calc ordAt Pk (n.map ι) 0 x y ≤ ordAt Pk (n.map ι) 0 x y +
          ((m * mpDivK (mapP ι D₀.u) (mapP ι D₀.v) x y : ℕ) : ℕ∞) := le_self_add
      _ = ordAt Pk (F.map ι) (G.map ι) x y + mpDivK (mapP ι u) (mapP ι X.v) x y := by
          rw [hrel x y hxy]; push_cast; ring
      _ ≤ _ := by
          rw [← add_assoc]; exact le_self_add
  have hdvd := dvd_of_ordAt_le h2 hsep.squarefree ((hn'm.map ι).ne_zero) hle
  rw [Polynomial.map_dvd_map ι ι.injective hn'm, Polynomial.map_dvd_map ι ι.injective hn'm] at hdvd
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hdvd
  refine ⟨A, B, fun x y hxy => ?_⟩
  have e2 : ordAt Pk ((F * tp u).map ι) ((G * tp u).map ι) x y =
      ordAt Pk (n'.map ι) 0 x y + ordAt Pk (A.map ι) (B.map ι) x y := by
    rw [← ordAt_mul h2 Pk _ _ _ _ x y (fun _ => hxy), hA, hB]
    congr 1 <;> simp [mulA, mulB, Polynomial.map_mul] <;> ring
  have e1 : ordAt Pk ((F * tp u).map ι) ((G * tp u).map ι) x y =
      ordAt Pk (F.map ι) (G.map ι) x y + ordAt Pk (mapP ι u) 0 x y := by
    rw [← ordAt_mul h2 Pk _ _ _ _ x y (fun _ => hxy)]
    congr 1 <;> simp [mulA, mulB, mapP, Polynomial.map_mul] <;> ring
  rw [e1, ordAt_u_split hXu hXd hxy h2, hordn x y hxy, ← add_assoc, hrel x y hxy] at e2
  have hfin : ordAt Pk (n.map ι) 0 x y ≠ ⊤ :=
    ordAt_x_ne_top ((Polynomial.map_ne_zero_iff ι.injective).2 hn)
  rw [add_assoc] at e2
  exact (WithTop.add_left_cancel hfin e2).symm

end Psi

end Risch.JacK.Mum
