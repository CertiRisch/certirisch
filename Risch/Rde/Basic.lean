import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Risch.Monomial.Hermite

/-!
# The RDE problems and witnesses (ADR 0005, P8: S25–S27, signed off 2026-11-02)

`Dy + f·y = g` over the model `k(t)` (`t′ = η(t)`), `k` of characteristic 0 (Bronstein Ch. 6).

* **S25**, the problems: `RdeSolvable` ((6.1), p.181), `HasSpecialDenom` and `RdeSolvableSpecial`
  ((6.2), p.185), `PolyRdeSolvable` ((6.12)).
* **S26**, the witnesses, each with a `Check` that only multiplies, compares and divides
  (ADR 0003 §6):
  - `GcdEv`;
  - `SplitEv` (a splitting factorization, Def. 3.5.1, p.99, with normality of the squarefree
    part);
  - `NoPosIntRootQ` (decidable form) and `NoPosIntRootEv`, "no positive integer root" via the
    constants.
* **S27**, `IsWeaklyNormalized` (Def. 6.1.1, p.181).

Design and reviews: ADR 0005 "P8 design" and P8.6–P8.9; `notes/reviews/2026-11-02-p8*.md`.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-! ## S25: the problems -/

/-- **S25.** `Dy + f·y = g` has a solution in `k(t)` ((6.1), p.181). -/
def RdeSolvable (η : k[X]) (f g : RatFunc k) : Prop :=
  ∃ y : RatFunc k, (Δ η) y + f * y = g

/-- **S25.** `q ∈ k⟨t⟩`: the denominator of `q` is special (no normal pole; p.184). -/
def HasSpecialDenom (η : k[X]) (q : RatFunc k) : Prop := IsSpecialPoly η q.denom

/-- **S25 (review M-2).** `a·Dq + b·q = c` has a solution `q ∈ k⟨t⟩` ((6.2), p.185). -/
def RdeSolvableSpecial (η a : k[X]) (b c : RatFunc k) : Prop :=
  ∃ q : RatFunc k, HasSpecialDenom η q ∧ φ a * (Δ η) q + b * q = c

/-- **S25.** `a·Dq + b·q = c` has a solution `q ∈ k[t]` with `deg q ≤ n` (only `q = 0` for `n < 0`;
(6.12)). -/
def PolyRdeSolvable (η a b c : k[X]) (n : ℤ) : Prop :=
  ∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ a * (𝒟 η) q + b * q = c

/-! ## S26: witnesses, each with its check (multiply, compare, divide; no gcds) -/

/-- **S26.** `g` is a gcd of `a, b`: `g ∣ a`, `g ∣ b` by quotients, plus a Bézout identity. -/
structure GcdEv (k : Type*) [Field k] where
  g : k[X]
  qa : k[X]
  qb : k[X]
  s : k[X]
  t : k[X]

def GcdEv.Check (a b : k[X]) (e : GcdEv k) : Prop :=
  a = e.g * e.qa ∧ b = e.g * e.qb ∧ e.s * a + e.t * b = e.g

/-- **S26 (review H-3).** A splitting factorization `d = d_s·d_n` (Def. 3.5.1, **p.99**): `d_s`
special by a quotient, and every squarefree factor of `d_n` normal. That is witnessed by a
squarefree part `s` (`s ∣ d_n`, `d_n ∣ s^N`) with `s` normal by Bézout. `d_n` may have
multiplicities. **`d_s ≠ 0`** (P9 review, H-1): otherwise `0 = 0·d_n` with `D0 = 0·w` passes, so
`0` would count as special and `0` could be "split". -/
structure SplitEv (k : Type*) [Field k] where
  ds : k[X]
  dn : k[X]
  s : k[X]
  qs : k[X]
  N : ℕ
  qn : k[X]
  u : k[X]
  v : k[X]
  w : k[X]

def SplitEv.Check (η d : k[X]) (e : SplitEv k) : Prop :=
  d = e.ds * e.dn ∧ e.dn = e.s * e.qs ∧ e.s ^ e.N = e.dn * e.qn ∧
    e.u * e.s + e.v * (𝒟 η) e.s = 1 ∧ (𝒟 η) e.ds = e.ds * e.w ∧ e.ds ≠ 0

omit [CharZero k] in
/-- What a passing `SplitEv` gives: every irreducible factor of `d_n` is normal, and `d_s` is
special. -/
theorem SplitEv.sound {η d : k[X]} {e : SplitEv k} (h : e.Check η d) :
    (∀ p : k[X], Irreducible p → p ∣ e.dn → IsNormalPoly η p) ∧ IsSpecialPoly η e.ds := by
  obtain ⟨-, -, hsN, huv, hw, -⟩ := h
  refine ⟨fun p hp hpd => ?_, ⟨e.w, hw⟩⟩
  have hps : p ∣ e.s := hp.prime.dvd_of_dvd_pow (hsN ▸ dvd_mul_of_dvd_left hpd e.qn)
  exact IsNormalPoly.of_dvd ⟨e.u, e.v, huv⟩ hps

/-- **S26 (review L-2).** The decidable form of "no positive integer root" over `ℚ`: `r₀ ≠ 0`, and
`r₀(n) ≠ 0` for `1 ≤ n ≤ B`, where `B = 1 + ⌈Σ_{i<d} |c_i / c_d|⌉` is Cauchy's bound. -/
noncomputable def cauchyBound (r : ℚ[X]) : ℕ :=
  ⌈(∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff|)⌉₊ + 1

def NoPosIntRootQ (r : ℚ[X]) : Prop :=
  r ≠ 0 ∧ ∀ n ∈ Finset.Icc 1 (cauchyBound r), r.eval (n : ℚ) ≠ 0

/-- A natural-number root lies below the sum bound (via Mathlib's Cauchy bound). -/
theorem natRoot_lt_sumBound (r : ℚ[X]) (hr : r ≠ 0) (n : ℕ) (h0 : r.eval (n : ℚ) = 0) :
    (n : ℝ) < ((∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff| : ℚ) : ℝ) + 1 := by
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hr (a := (n : ℚ)) (by rw [IsRoot.def]; exact h0)
  have hnorm : ∀ q : ℚ, ‖q‖ = |(q : ℝ)| := fun q => rfl
  have h1 : (n : ℝ) < (Polynomial.cauchyBound r : ℝ) := by
    have := NNReal.coe_lt_coe.mpr hlt
    rw [coe_nnnorm, hnorm] at this
    simpa using this
  have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr
  have hsup : (((Finset.range r.natDegree).sup fun i => ‖r.coeff i‖₊ : NNReal) : ℝ) ≤
      ∑ i ∈ Finset.range r.natDegree, ‖r.coeff i‖ := by
    have : ((Finset.range r.natDegree).sup fun i => ‖r.coeff i‖₊) ≤
        ∑ i ∈ Finset.range r.natDegree, ‖r.coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖r.coeff i‖₊)
        (fun _ _ => zero_le) hi
    have := NNReal.coe_le_coe.mpr this
    rwa [NNReal.coe_sum] at this
  have hcb : (Polynomial.cauchyBound r : ℝ) =
      (((Finset.range r.natDegree).sup fun i => ‖r.coeff i‖₊ : NNReal) : ℝ) / ‖r.leadingCoeff‖ + 1 := by
    simp [Polynomial.cauchyBound]
  have hsum : ((∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff| : ℚ) : ℝ) =
      (∑ i ∈ Finset.range r.natDegree, ‖r.coeff i‖) / ‖r.leadingCoeff‖ := by
    rw [Finset.sum_div]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnorm, hnorm, abs_div]
  have hpos : 0 < ‖r.leadingCoeff‖ := norm_pos_iff.mpr hlc
  rw [hsum]
  calc (n : ℝ) < _ := h1
    _ = _ := hcb
    _ ≤ _ := by gcongr

/-- The decidable form is equivalent to the infinite statement. -/
theorem noPosIntRootQ_iff (r : ℚ[X]) :
    NoPosIntRootQ r ↔ r ≠ 0 ∧ ∀ n : ℕ, 0 < n → r.eval (n : ℚ) ≠ 0 := by
  constructor
  · rintro ⟨hr, hfin⟩
    refine ⟨hr, fun n hn h0 => ?_⟩
    have h1 := natRoot_lt_sumBound r hr n h0
    have h3 : ((∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff| : ℚ) : ℝ) ≤
        (⌈(∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff|)⌉₊ : ℝ) := by
      exact_mod_cast Nat.le_ceil _
    have hle : n ≤ cauchyBound r := by
      have : (n : ℝ) < ((cauchyBound r : ℕ) : ℝ) + 1 := by
        rw [cauchyBound]; push_cast; linarith
      exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast this))
    exact hfin n (Finset.mem_Icc.mpr ⟨hn, hle⟩) h0
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun n hn => h n (Finset.mem_Icc.mp hn).1⟩

/-- **S26.** "No root of `r ∈ k[z]` is a positive integer", via the constants (route (a)): a
positive integer is a constant, so a root of `r` is also a root of `κ_D r`. The witness is
`r₀ ∈ ℚ[z]` with `r₀ = A·r + B·κ_D r` and `NoPosIntRootQ r₀`. Complete for **squarefree** `r`
over `Lvl m` (constants `ℚ`), review M-1. The stage below makes `r` squarefree first. -/
structure NoPosIntRootEv (k : Type*) [Field k] where
  r₀ : ℚ[X]
  A : k[X]
  B : k[X]

def NoPosIntRootEv.Check (r : k[X]) (e : NoPosIntRootEv k) : Prop :=
  e.r₀.map (algebraMap ℚ k) = e.A * r + e.B * Differential.mapCoeffs r ∧ NoPosIntRootQ e.r₀

/-- Sound for any witness (the review's proof, adapted to the decidable form). -/
theorem NoPosIntRootEv.sound {r : k[X]} (e : NoPosIntRootEv k) (h : e.Check r) (n : ℕ)
    (hn : 0 < n) : r.eval (n : k) ≠ 0 := by
  intro h0
  obtain ⟨hid, hq⟩ := h
  have hroots := ((noPosIntRootQ_iff _).mp hq).2
  have hD : (Differential.mapCoeffs r).eval (n : k) = 0 := by
    have := Differential.deriv_aeval_eq (A := k) (R := k) (n : k) r
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_eq_eval_map, Polynomial.map_id, h0,
      map_zero, Derivation.map_natCast, mul_zero, add_zero] at this
    exact this.symm
  have h1 : (e.r₀.map (algebraMap ℚ k)).eval (n : k) = 0 := by
    rw [hid, eval_add, eval_mul, eval_mul, h0, hD, mul_zero, mul_zero, add_zero]
  rw [eval_map, eval₂_at_natCast] at h1
  exact hroots n hn ((algebraMap ℚ k).injective (by rw [h1, map_zero]))

/-! ## S27: weak normality -/

/-- **S27.** `f` is weakly normalized (Def. 6.1.1, p.181): at every normal irreducible `p` where `f`
has a simple pole, the residue `a/(d′·Dp) mod p` (`f = a/(p·d′)`) is not a positive integer, i.e.
`p ∤ a − n·Dp·d′` for every `n ∈ ℤ_{>0}`. Off simple poles the residue is `0`. -/
def IsWeaklyNormalized (η : k[X]) (f : RatFunc k) : Prop :=
  ∀ p : k[X], Irreducible p → IsNormalPoly η p → ¬ (p ^ 2 ∣ f.denom) → p ∣ f.denom →
    ∀ n : ℕ, 0 < n → ¬ (p ∣ f.num - C (n : k) * (𝒟 η) p * (f.denom / p))

end Risch.Rde
