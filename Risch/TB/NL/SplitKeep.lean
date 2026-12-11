import Risch.TB.NL.SIn

/-!
# ADR 0063 step 2: `splitIn` keeps the base in class at every level

Inserting pieces in class at their levels keeps every level's base in class and every recorded
radical a union of covered atoms of its level (`splitIn_keep`), by `step0` at the piece's level and
`baseAt_setAt_ne` elsewhere.
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB.BC Risch.TB.Sat Risch.TB.R3

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
  [ConstSpan K] {φ : K₀ →+* K} {κ : K₀ →+* ℂ}

/-- The level-`j` update of `splitIn` for one piece. -/
def bjOf {F : Type} [Field F] [DecidableEq F] (L : List (Poly F × Bool)) (a : Poly F) :
    List (Poly F × Bool) :=
  (insertF L a).1.map fun bc => if ((insertF L a).2.2.any fun q => decide (bc.1 = q)) ||
    ((insertF L a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc

theorem UCP_of_ne {base : List (Piece K × Bool)} {j : ℕ} {L : List (PolyLv K j × Bool)} {pc : Piece K}
    (hne : pc.1 ≠ j) (h : UCP φ κ base pc) : UCP φ κ (setAt base j L) pc := by
  rcases pc with ⟨_ | ℓ, a⟩
  · show UC _ (baseAt (setAt base j L) 0) _; rw [baseAt_setAt_ne hne]; exact h
  · show UC _ (baseAt (setAt base j L) (ℓ + 1)) _; rw [baseAt_setAt_ne hne]; exact h

theorem BasL_of_ne {base : List (Piece K × Bool)} {j : ℕ} {L : List (PolyLv K j × Bool)} {ℓ : ℕ}
    (hne : ℓ ≠ j) (h : BasL φ κ base ℓ) : BasL φ κ (setAt base j L) ℓ := by
  rcases ℓ with _ | ℓ
  · show BasOK _ _ (baseAt (setAt base j L) 0); rw [baseAt_setAt_ne hne]; exact h
  · show BasOK _ _ (baseAt (setAt base j L) (ℓ + 1)); rw [baseAt_setAt_ne hne]; exact h

/-- **`splitIn` keeps the base in class and the recorded radicals covered, at every level.** -/
theorem splitIn_keep : ∀ (ps : List (Piece K × ℤ)) (B : List (Piece K × Bool)) (R : List (Piece K)),
    (∀ ℓ, BasL φ κ B ℓ) → (∀ pc ∈ R, UCP φ κ B pc) → (∀ x ∈ ps, QP φ x.1) →
    (∀ ℓ, BasL φ κ (splitIn B ps).1 ℓ) ∧ ∀ pc ∈ R, UCP φ κ (splitIn B ps).1 pc
  | [], B, R, hB, hR, _ => ⟨hB, hR⟩
  | (⟨j, a⟩, e) :: ps, B, R, hB, hR, hps => by
    have hps' : ∀ x ∈ ps, QP φ x.1 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have ha : QP φ ⟨j, a⟩ := hps _ (List.mem_cons_self ..)
    cases j with
    | zero =>
      have hsplit : (splitIn B ((⟨0, a⟩, e) :: ps)).1 =
          (splitIn (setAt B 0 (bjOf (baseAt B 0) a)) ps).1 := rfl
      obtain ⟨s1, s2, -⟩ := step0 (rsAxL0 φ κ) (baseAt B 0) (hB 0) a ha.1
        ((R.filterMap fun pc => match pc with | ⟨0, b⟩ => some (rs0 φ κ b) | _ => none))
        (fun T hT => by
          obtain ⟨pc, hpc, hT⟩ := List.mem_filterMap.mp hT
          rcases pc with ⟨_ | ℓ, b⟩
          · cases hT; exact hR _ hpc
          · cases hT)
      rw [hsplit]
      refine splitIn_keep ps _ R (fun ℓ => ?_) (fun pc hpc => ?_) hps'
      · rcases ℓ with _ | ℓ
        · show BasOK _ _ (baseAt (setAt B 0 _) 0); erw [baseAt_setAt_self]; exact s1
        · exact BasL_of_ne (by omega) (hB (ℓ + 1))
      · rcases pc with ⟨_ | ℓ, b⟩
        · show UC _ (baseAt (setAt B 0 _) 0) _
          erw [baseAt_setAt_self]
          exact s2 _ (List.mem_filterMap.mpr ⟨_, hpc, rfl⟩)
        · exact UCP_of_ne (by simp) (hR _ hpc)
    | succ j =>
      have hsplit : (splitIn B ((⟨j + 1, a⟩, e) :: ps)).1 =
          (splitIn (setAt B (j + 1) (bjOf (baseAt B (j + 1)) a)) ps).1 := rfl
      obtain ⟨s1, s2, -⟩ := step0 (rsAxLs φ κ j) (baseAt B (j + 1)) (hB (j + 1)) a ha.1
        ((R.filterMap fun pc => match pc with
          | ⟨ℓ + 1, b⟩ => if h : ℓ = j then some (rsS φ κ j (h ▸ b)) else none
          | _ => none))
        (fun T hT => by
          obtain ⟨pc, hpc, hT⟩ := List.mem_filterMap.mp hT
          rcases pc with ⟨_ | ℓ, b⟩
          · cases hT
          · simp only at hT
            split_ifs at hT with hℓ
            subst hℓ; cases hT; exact hR _ hpc)
      rw [hsplit]
      refine splitIn_keep ps _ R (fun ℓ => ?_) (fun pc hpc => ?_) hps'
      · by_cases hℓ : ℓ = j + 1
        · subst hℓ
          show BasOK _ _ (baseAt (setAt B (j + 1) _) (j + 1)); erw [baseAt_setAt_self]; exact s1
        · exact BasL_of_ne hℓ (hB ℓ)
      · rcases pc with ⟨_ | ℓ, b⟩
        · exact UCP_of_ne (by simp) (hR _ hpc)
        · by_cases hℓ : ℓ = j
          · subst hℓ
            show UC _ (baseAt (setAt B (ℓ + 1) _) (ℓ + 1)) _
            erw [baseAt_setAt_self]
            exact s2 _ (List.mem_filterMap.mpr ⟨_, hpc, by simp⟩)
          · exact UCP_of_ne (by simpa using hℓ) (hR _ hpc)

section Class

local notation "tp" => CPolynomial.toPoly

theorem sq_of_mapG {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F)
    {a₀ : Poly F₀} (h : Squarefree (tp (polyMapF ψ a₀))) : Squarefree (tp a₀) := by
  rw [polyMapF_toPoly] at h
  intro d hd
  have := h (d.map ψ) (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd ψ hd)
  rw [Polynomial.isUnit_iff] at this ⊢
  obtain ⟨r, hr, hdr⟩ := this
  have hdeg : d.natDegree = 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective ψ.injective, ← hdr, Polynomial.natDegree_C]
  refine ⟨d.coeff 0, ?_, (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩
  have h0 := congrArg (fun q => q.coeff 0) hdr
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_map] at h0
  rw [h0] at hr
  exact isUnit_iff_ne_zero.mpr fun h0 => (isUnit_iff_ne_zero.mp hr) (by rw [h0, map_zero])

theorem QG_of_good {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F)
    {a : Poly F} (hg : GoodP a) (hl : ∃ a₀, polyMapF ψ a₀ = a) : QG ψ a := by
  obtain ⟨a₀, rfl⟩ := hl
  have hsq : Squarefree (tp a₀) := sq_of_mapG ψ hg.2.2
  exact ⟨a₀, rfl, hsq, fun h0 => by rw [h0] at hsq; exact not_squarefree_zero hsq⟩

/-- **A good piece that lifts is in class.** -/
theorem qp_of_good : ∀ {j : ℕ} {a : PolyLv K j}, PGood j a → BC.LiftsLv φ j a → QP φ ⟨j, a⟩
  | 0, _, hg, hl => ⟨QG_of_good φ hg hl, hg.1⟩
  | _ + 1, _, hg, hl => ⟨QG_of_good _ hg hl, hg.1⟩

end Class

end Risch.TB.NL
