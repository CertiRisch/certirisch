import Risch

/-!
# Regression test: `elemForm0` on residues congruent mod every small prime

Found while proving `elemForm0_no` (ADR P11a status 2): with the fast root finder the procedure
answered `.no` here although the input is in element form. The fix: the fast finder's result is
accepted only when it accounts for every root, else the complete `rationalRoots` runs (which on
this input must factor an 843-digit number). Since ADR 0007's option 2 (2026-11-08) the fast
finder is itself complete (`mem_fastRationalRoots_of_eval_eq_zero`) and finds both roots here, so
the fallback is not reached. The full `elemForm0` run is still not a test: forming
`z = x·(x−1)^(1+P)` by unary powering overflows the stack (`notes/p14-slow-inputs.md`).

`P = ∏_{p < 2000} p` (the primes `fastRationalRoots` tries). `α = 1 + 1/x + (1+P)/(x−1)`,
`η = 1 = Dx`. Then `α = 1·η + Dz/z` with `z = x·(x−1)^(1+P)`, so `IsExpLogDerivElt η α`.
But the residues `1` and `1 + P` are congruent mod every prime `p < 2000`, so the squarefree
`Rq = c·(t − 1)(t − 1 − P)` has a double root mod every such prime, `candidatesModP` rejects
every prime, and the earlier fast finder returned `[]` (then `elemForm0` answered `.no`).
-/

open Risch Risch.Exp
open scoped Differential Risch

namespace ElemForm0Cex

def P : ℕ := (Poly.smallPrimes 2000).prod
def x : Lvl 0 := Lvl.x 0
def α : Lvl 0 := 1 + 1 / x + ((1 + P : ℕ) : Lvl 0) / (x - 1)

def isNo (a : ExpLogDerivAns (Lvl 0)) : Bool := match a with | .no => true | _ => false
def isYes (a : ExpLogDerivAns (Lvl 0)) : Bool := match a with | .yes _ _ => true | _ => false

/-- The exit's inputs: `β = α − 1` has zero polynomial and non-simple parts, `d` is quadratic,
and `Rq` has degree 2; the (complete) fast finder lists both roots. -/
def rq : Poly ℚ :=
  let pβ := parts0 (α - 1)
  let a := pβ.2.2.1
  let d := pβ.2.2.2
  let R := Run.rtResultantF a (CompPoly.CPolynomial.derivative d) d
  CompPoly.CPolynomial.divR R (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R))
#guard (parts0 (α - 1)).1 = 0 ∧ (parts0 (α - 1)).2.1 = 0
#guard (parts0 (α - 1)).2.2.2.natDegree = 2
#guard forcedM 1 α = some 1
#guard rq.natDegree = 2
-- was `fastRationalRoots rq = []` before option 2 (rule 14; ADR 0007, option 2 record)
#guard (Poly.fastRationalRoots rq).length = 2
-- the honest roots are there: `Rq(1) = 0` and `Rq(1 + P) = 0`
#guard rq.eval 1 = 0 ∧ rq.eval ((1 + P : ℕ) : ℚ) = 0

-- Control: with a small second residue (`7` instead of `1 + P`) the answer is `yes`.
#guard isYes (elemForm0 1 (1 + 1 / x + (7 : Lvl 0) / (x - 1)))

local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- `toRF` on `Lvl 0` (the `Lvl 0` and `Frac ℚ` instances agree only up to unfolding). -/
noncomputable def rf (a : Lvl 0) : RatFunc ℚ := Frac.toRF a

lemma rf_injective : Function.Injective rf := Frac.toRF_injective
lemma rf_D (w : Lvl 0) : rf (Tower.base.D w) = (rf w)′ := by
  have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF w) := Frac.toRF_derivation _ w
  rw [Frac.tpRF_C, map_one] at h1
  refine h1.trans ?_
  rw [← monomialDerivation_apply, monomialDerivation_one]
  rfl
lemma rf_x : rf x = RatFunc.X := Frac.toRF_X
lemma rf_mul (a b : Lvl 0) : rf (a * b) = rf a * rf b := Frac.toRF_mul a b
lemma rf_add (a b : Lvl 0) : rf (a + b) = rf a + rf b := Frac.toRF_add a b
lemma rf_div (a b : Lvl 0) : rf (a / b) = rf a / rf b := Frac.toRF_div a b
lemma rf_one : rf (1 : Lvl 0) = 1 := Frac.toRF_one
lemma rf_zero : rf (0 : Lvl 0) = 0 := Frac.toRF_zero
lemma rf_sub (a b : Lvl 0) : rf (a - b) = rf a - rf b := Frac.toRF_sub a b
lemma rf_int (m : ℤ) : rf (m : Lvl 0) = (m : RatFunc ℚ) := Frac.toRF_intCast m
lemma rf_nat (m : ℕ) : rf (m : Lvl 0) = (m : RatFunc ℚ) := Frac.toRF_natCast m
lemma rf_pow (a : Lvl 0) (n : ℕ) : rf (a ^ n) = rf a ^ n := Frac.toRF_npow a n

/-- `α` with `P` replaced by any `N`. -/
def αN (N : ℕ) : Lvl 0 := 1 + 1 / x + ((1 + N : ℕ) : Lvl 0) / (x - 1)

/-- **But `α` is in element form**, for every `N` (so no computation with `P`'s 843 digits):
`α = 1·Dx + Dz/z`, `z = x·(x−1)^(1+N)`. (so no computation with `P`'s 843 digits): the input is in element form. -/
theorem holds_gen (N : ℕ) : IsExpLogDerivElt (1 : Lvl 0) (αN N) := by
  refine ⟨1, x * (x - 1) ^ (1 + N), ?_, ?_⟩
  · have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have hX1 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
      intro h
      have := congrArg RatFunc.intDegree (sub_eq_zero.mp h)
      simp at this
    intro h
    have h2 := congrArg rf h
    rw [rf_mul, rf_pow, rf_sub, rf_x, rf_one, rf_zero] at h2
    exact mul_ne_zero hX (pow_ne_zero _ hX1) h2
  · have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have hX1 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
      intro h
      have := congrArg RatFunc.intDegree (sub_eq_zero.mp h)
      simp at this
    have e : rf (αN N) = rf ((1 : Lvl 0) + Tower.base.D (x * (x - 1) ^ (1 + N)) /
        (x * (x - 1) ^ (1 + N))) := by
      rw [rf_add, rf_div, rf_D, rf_mul, rf_pow, rf_sub, rf_x, rf_one]
      simp only [αN, rf_add, rf_div, rf_one, rf_nat, rf_sub, rf_x]
      rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, deriv_X,
        Derivation.map_one_eq_zero]
      simp only [smul_eq_mul, sub_zero, mul_one]
      have hn : (1 + N : ℕ) = N + 1 := by omega
      rw [hn, pow_succ]
      simp only [Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have e2 := rf_injective e
    show αN N = ((1 : ℤ) : Lvl 0) * 1 + Tower.base.D (x * (x - 1) ^ (1 + N)) / (x * (x - 1) ^ (1 + N))
    rw [e2, Int.cast_one, one_mul]

theorem holds : IsExpLogDerivElt (1 : Lvl 0) α := holds_gen P

#print axioms holds

end ElemForm0Cex
