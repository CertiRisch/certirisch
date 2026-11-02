import Risch

/-!
# P9 tests: parametric problems, degenerate settings and review forgeries (ADR 0005, P9)

Permanent tests (pre-sign-off checklist item 2; rule 9b), from the signed-off draft:
* degenerate settings: the trivial solution, `m = 0`, `z = 1`, `β = 0`, non-constant parameters,
  the regularity hypothesis `hη₀`;
* **F1** (P9 review, H-1): the zero common multiple and the `d_s = 0` split are rejected; the v1
  statement was false on it;
* `yes_unique` (Lemma 6.3.2);
* degenerate witnesses: `LogDerivAns.yes 0`, the empty answer, `a = b = 0` in divide-by-`g`.

F2 (the false "no" in the primitive bound with `f ≠ 0`) concerns `boundPrim`, which is off the
limited-integration path and moves to P11 with it.
-/

namespace Risch.P9Test

open Polynomial Risch Risch.Rde
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

section Degenerate

/-- The trivial solution `c = 0`, `y = 0` always exists, so there is no parametric "no". -/
example (η : k[X]) (f : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k) :
    ParamRdeSol η f g 0 0 :=
  ⟨fun _ => by simp, by simp⟩

/-- With no parameters (`m = 0`), the problem is the homogeneous RDE. -/
example (η : k[X]) (f y : RatFunc k) (c : Fin 0 → k) :
    ParamRdeSol η f Fin.elim0 c y ↔ (Δ η) y + f * y = 0 := by
  simp [ParamRdeSol, IsConstVec]

/-- Limited integration with no parameters is integration in `k(t)`. -/
example (η : k[X]) (f v : RatFunc k) (c : Fin 0 → k) :
    LimIntSol η f Fin.elim0 c v ↔ f = (Δ η) v := by
  simp [LimIntSol, IsConstVec]

/-- `0` is the logarithmic derivative of an element (`z = 1`): CancelPrim with `b = 0` takes the
integration branch. -/
example : IsLogDerivElt (0 : k) := ⟨1, one_ne_zero, by simp⟩

/-- `β = 0`: the bound question becomes "is `α` a derivative". -/
example (α : k) : IntLimIntSolvable α 0 ↔ ∃ z : k, α = z′ := by
  simp [IntLimIntSolvable]

end Degenerate

section DegenerateQ
open scoped Risch

/-- Non-constant parameters are excluded: over `ℚ(x)`, `c = x` is not a constant vector. -/
example : ¬ IsConstVec (k := RatFunc ℚ) (fun _ : Fin 1 => RatFunc.X) := fun h => by
  have := h 0
  rw [deriv_X] at this
  exact one_ne_zero this

/-- The regularity hypothesis `hη₀` of the primitive bound is not vacuous: over `ℚ(x)`, `Dt = 1`
is a derivative (`x′ = 1`), so `t` with `Dt = 1` is irregular (`t − x` is constant) and is
excluded. -/
example : ¬ ∀ v : RatFunc ℚ, v′ ≠ 1 := fun h => h RatFunc.X deriv_X

end DegenerateQ

/-! ## Review forgeries, permanent

**F1** (H-1): the zero common multiple is rejected. The v1 statement was false on it: `y = 1/x`
solves, and no preimage exists. **F2** (M-2): a false "no" gives a wrong bound; the "yes" control
gives `2`. **`yes_unique`**: a passing "yes" witness pins `m` (Lemma 6.3.2). -/

section F1
open scoped Risch

local notation "ψ" => algebraMap ℚ[X] (RatFunc ℚ)

lemma F1_D (p : ℚ[X]) : Differential.implicitDeriv (1 : ℚ[X]) p = derivative p := by
  ext i
  simp [Differential.implicitDeriv]
  rfl

noncomputable def F1g : Fin 1 → RatFunc ℚ := fun _ => -(ψ (X ^ 2))⁻¹

noncomputable def F1ev : ParamNormalDenomEv ℚ 1 :=
  ⟨⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩, 0, fun _ => 0, ⟨0, 1, 1, 1, 1, 1, 1, 0, 0⟩,
    ⟨1, 1, 1, 1, 0⟩, ⟨1, 1, 0, 1, 0⟩, ⟨1, 1, 0, 1, 0⟩, 1⟩

/-- **F1 is now rejected**: `e = 0` fails `e ≠ 0`, and the `d_s = 0` split fails `SplitEv.Check`
(P8 hardening). -/
theorem F1_rejected : ¬ F1ev.Check (1 : ℚ[X]) 0 F1g := fun h => h.1 rfl

theorem F1_split_rejected : ¬ F1ev.se.Check (1 : ℚ[X]) 0 := fun h => h.2.2.2.2.2 rfl

theorem F1_hwn : IsWeaklyNormalized (k := ℚ) 1 0 := by
  intro p hp _ _ hpd
  rw [RatFunc.denom_zero] at hpd
  exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit

lemma F1_hX : (ψ (X : ℚ[X])) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact X_ne_zero

theorem F1_sol : ParamRdeSol (k := ℚ) 1 0 F1g (fun _ => 1) (ψ X)⁻¹ := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [Derivation.leibniz_inv, monomialDerivation_algebraMap_eq_implicitDeriv,
    Differential.implicitDeriv_X]
  simp only [map_one, smul_eq_mul, mul_one, zero_mul, add_zero, Fin.sum_univ_one, F1g, map_pow]
  have := F1_hX
  field_simp

lemma F1_denom : ((ψ X)⁻¹ : RatFunc ℚ).denom = X := by
  have h := RatFunc.associated_denom_inv F1_hX
  rw [RatFunc.num_algebraMap] at h
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) monic_X h

/-- The next problem has no preimage of `(1, 1/x)`: its `q` would be `1/x`, not in `k⟨t⟩`. -/
theorem F1_no_preimage :
    ¬ ∃ x' : (Fin 1 → ℚ) × RatFunc ℚ,
      ParamRdeSolSpecial (1 : ℚ[X]) (F1ev.sd.dn * F1ev.h)
        (ψ (F1ev.sd.dn * F1ev.h) * 0 - ψ (F1ev.sd.dn * Differential.implicitDeriv 1 F1ev.h))
        (fun i => ψ (F1ev.sd.dn * F1ev.h ^ 2) * F1g i) x'.1 x'.2 ∧
      (x'.1, x'.2 / ψ F1ev.h) = ((fun _ => 1 : Fin 1 → ℚ), (ψ X)⁻¹) := by
  rintro ⟨⟨c, q⟩, ⟨-, hsp, -⟩, hT⟩
  simp only [F1ev, map_one, div_one, Prod.mk.injEq] at hT
  obtain ⟨-, rfl⟩ := hT
  unfold HasSpecialDenom IsSpecialPoly at hsp
  rw [F1_denom, F1_D, derivative_X] at hsp
  exact absurd (isUnit_of_dvd_one hsp) not_isUnit_X


end F1

/-- A passing "yes" witness pins `m` (Lemma 6.3.2). -/
theorem yes_unique (α β : k) (hβ : ∀ v : k, v′ ≠ β) (m m' : ℤ) (z z' : k)
    (h : α = (m : k) * β + z′) (h' : α = (m' : k) * β + z'′) : m = m' := by
  by_contra hne
  have hk : ((m : k) - m') ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hne (Int.cast_injective h)
  apply hβ (((m : k) - m')⁻¹ * (z' - z))
  have hc : ((m : k) - m')′ = 0 := by simp
  have hcinv : (((m : k) - m')⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hc, smul_zero]
  have key : z'′ - z′ = ((m : k) - m') * β := by linear_combination h - h'
  rw [Derivation.leibniz, hcinv, smul_zero, add_zero, smul_eq_mul, map_sub, key,
    inv_mul_cancel_left₀ hk]

/-! ## Checklist item 2: degenerate witnesses, machine-checked -/

section DegenerateWitness

/-- `LogDerivAns.yes 0` is never correct: the witness must be nonzero. -/
example (α : k) : ¬ (LogDerivAns.yes (0 : k)).Correct α := fun h => h.1 rfl

/-- An empty parametric answer (`r = 0`, no rows) passes the check only when every `gᵢ` is `0`. -/
example {m : ℕ} (b : k) (g : Fin m → k)
    (h : (⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩ : ParamRdeAns k m).Check b g) : ∀ i, g i = 0 := by
  intro i
  have := h.2 (Fin.castAdd 0 i)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.addCases_left] at this
  exact neg_eq_zero.mp this.symm

/-- The divide-by-`g` stage needs `a ≠ 0`. For `a = b = 0`, `GcdEv` forces `g = 0` (Bézout) while
its quotients are free (as in P8's S1). -/
example (G : GcdEv k) (h : G.Check 0 0) : G.g = 0 := by
  obtain ⟨-, -, hst⟩ := h; simpa using hst.symm

end DegenerateWitness

end Risch.P9Test
