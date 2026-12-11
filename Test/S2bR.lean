import Risch.S2b.RelSound
import Risch.S2b.Kummer
import Risch.S2b.RelFree
import Risch.FF.Canon

/-!
# ADR 0051 S2b-R: sanity and degenerate rows (pre-sign-off checklist items 2 and 3)

(a) `FQ.freeSub` is neither vacuous nor trivial (theorems). (b) `freeOfVar`/`towerFreeOfVar` on
concrete inputs (`#guard`s, compiled representative `repT` as in `Test/S2bM1.lean`). (c) C-S4's
check: empty ledger, all `nᵢ = 0`, an honest relation and perturbed copies. (d) C-S5's `hirr`:
`β = 0`, `β = 1` violate it; `β = 2` over `ℚ`, `p = 2` satisfies it (non-vacuity).
-/

namespace Risch.S2b.TestsR

open Risch Risch.S2 Risch.FF Risch.TB Risch.S2b

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => Risch.FF.repCanon x

/-! ## (a) `FQ.freeSub` sanity -/

theorem toFrac_fvar (m : ℕ) (i : Fin (m + 1)) :
    FQ.toFrac (FQ.fvar m i) =
      algebraMap (MvPolynomial (Fin (m + 1)) ℤ) (FQpair.Fk m) (MvPolynomial.X i) := by
  have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
  rw [FQ.fvar, FQ.toFrac_mk, FQpair.value, FQpair.ι, FQpair.ι]
  simp [denK, SP.den, SP.den.denT, FQpair.pone, hi]

/-- `c_w ∈ K_v` for `w ≠ v`. -/
theorem fvar_mem_freeSub {m v : ℕ} (i : Fin (m + 1)) (hi : (i : ℕ) ≠ v) :
    FQ.fvar m i ∈ FQ.freeSub m v := by
  show shiftF m v (FQ.toFrac (FQ.fvar m i)) = FQ.toFrac (FQ.fvar m i)
  rw [toFrac_fvar, shiftF_algebraMap]
  simp only [shiftP, MvPolynomial.aeval_X, hi, ite_false]

/-- `c₀ ∉ K₀` at `m = 1`. -/
theorem c0_not_mem : FQ.fvar 1 0 ∉ FQ.freeSub 1 0 := fvar_not_mem_freeSub (by omega)

/-- `c₁ ∈ K₀` at `m = 1`. -/
theorem c1_mem : FQ.fvar 1 1 ∈ FQ.freeSub 1 0 := fvar_mem_freeSub 1 (by decide)

/-- Rationals are in `K₀`. -/
theorem rat_mem (q : ℚ) : (q : FQ 1) ∈ FQ.freeSub 1 0 := SubfieldClass.ratCast_mem _ q

/-- A nonconstant combination free of `c₀`: `c₁² + 1/c₁ ∈ K₀`. -/
theorem comb_mem : FQ.fvar 1 1 ^ 2 + 1 / FQ.fvar 1 1 ∈ FQ.freeSub 1 0 :=
  add_mem (pow_mem c1_mem 2) (div_mem (one_mem _) c1_mem)

theorem c1_ne_zero : FQ.fvar 1 1 ≠ 0 := fun h => by
  have := congrArg FQ.toFrac h
  rw [toFrac_fvar, FQ.toFrac_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
  exact MvPolynomial.X_ne_zero _ this

/-- `c₀·c₁ ∉ K₀`. -/
theorem mul_not_mem : FQ.fvar 1 0 * FQ.fvar 1 1 ∉ FQ.freeSub 1 0 := fun h =>
  c0_not_mem (by simpa [mul_div_cancel_right₀ _ c1_ne_zero] using div_mem h c1_mem)

/-- `c₀ + c₁ ∉ K₀`. -/
theorem add_not_mem : FQ.fvar 1 0 + FQ.fvar 1 1 ∉ FQ.freeSub 1 0 := fun h =>
  c0_not_mem (by simpa using sub_mem h c1_mem)

/-! ## (b) `freeOfVar`, `towerFreeOfVar` on concrete inputs (`FQ 1`, `v = 0`) -/

def c0 : FQ 1 := FQ.fvar 1 0
def c1 : FQ 1 := FQ.fvar 1 1
def xL : LvlK (FQ 1) 0 := LvlK.x 0
def cst0 (c : FQ 1) : LvlK (FQ 1) 0 := LvlK.cst 0 c

/-- Honest: `exp(c₁·x)` mentions only `c₁`. -/
def Tok : TowerK (FQ 1) 1 := TowerK.base.snoc (.exp (cst0 c1 * xL))
/-- Reject: `exp(c₀·x)`. -/
def TbadE : TowerK (FQ 1) 1 := TowerK.base.snoc (.exp (cst0 c0 * xL))
/-- Reject at the second step: `exp(c₁·x)`, then `exp(c₀·t₁)`. -/
def TbadE2 : TowerK (FQ 1) 2 := Tok.snoc (.exp (LvlK.up (cst0 c0) * LvlK.t 0))

#guard freeOfVar repT 0 c1 = true
#guard freeOfVar repT 0 (c1 ^ 2 + 1 / c1) = true
#guard freeOfVar repT 0 c0 = false
#guard freeOfVar repT 0 (c0 * c1) = false
#guard towerFreeOfVar repT 0 Tok = true
#guard towerFreeOfVar repT 0 TbadE = false
#guard towerFreeOfVar repT 0 TbadE2 = false
#guard towerFreeOfVar repT 1 TbadE = true
-- non-canonical encoding: `c₀ − c₀ + c₁` is the element `c₁` (FQ's operations normalize)
#guard freeOfVar repT 0 (c0 - c0 + c1) = true

/-! ## (c) C-S4's check (`m = 2`, `k = 0`: `σ₀ = c₁`, `σ₁ = c₂`, `σ₀`'s variable `symVar 0 0 = 1`) -/

def s0 : FQ 2 := FQ.fvar 2 1
def s1 : FQ 2 := FQ.fvar 2 2
def σ2 : List (FQ 2) := [s0, s1]
/-- `σ₀ = E(σ₁/2)`, `E(1·σ₁) = 4`: so `σ₀² = 4`. -/
def Lg2 : List (LedgerE (FQ 2)) := [.expK 0 (s1 / 2), .logK 1 1 4 false]
def honest : RelCert := ⟨0, 2, [0, 1]⟩

#guard RelCert.check repT (symVar 0 honest.j) σ2 Lg2 honest = true
#guard (honest.beta σ2 Lg2 == (4 : FQ 2))
-- perturbed: wrong `p`, wrong exponent, wrong length
#guard RelCert.check repT (symVar 0 0) σ2 Lg2 ⟨0, 3, [0, 1]⟩ = false
#guard RelCert.check repT (symVar 0 0) σ2 Lg2 ⟨0, 2, [0, 2]⟩ = false
#guard RelCert.check repT (symVar 0 0) σ2 Lg2 ⟨0, 2, [0]⟩ = false
-- non-prime `p = 4` with a matching identity (`4·(σ₁/2) = 2·σ₁`)
#guard RelCert.check repT (symVar 0 0) σ2 Lg2 ⟨0, 4, [0, 2]⟩ = false
-- empty ledger
#guard RelCert.check repT (symVar 0 0) σ2 [] ⟨0, 2, []⟩ = false
-- all `nᵢ = 0`: passes only with `a_j = 0` (then `σ_j = E(0) = 1 = β`)
#guard RelCert.check repT (symVar 0 0) σ2 Lg2 ⟨0, 2, [0, 0]⟩ = false
#guard RelCert.check repT (symVar 0 0) σ2 [.expK 0 0, .logK 1 1 4 false] ⟨0, 2, [0, 0]⟩ = true
-- an absolute log entry with `nᵢ ≠ 0` is refused
#guard RelCert.check repT (symVar 0 0) σ2 [.expK 0 (s1 / 2), .logK 1 1 4 true] honest = false
-- `β` mentioning `σ₀`'s variable is refused (`log`'s value `c₁ = σ₀`)
#guard RelCert.check repT (symVar 0 0) σ2 [.expK 0 (s1 / 2), .logK 1 1 s0 false] honest = false

/-! ## (d) C-S5's `hirr` -/

theorem hirr_zero (p : ℕ) (hp : p.Prime) : ¬ ∀ b : ℚ, b ^ p ≠ 0 :=
  fun h => h 0 (zero_pow hp.ne_zero)

theorem hirr_one (p : ℕ) : ¬ ∀ b : ℚ, b ^ p ≠ 1 := fun h => h 1 (one_pow p)

/-- Non-vacuity: over `ℚ`, `p = 2`, `β = 2` satisfies `hirr`. -/
theorem hirr_two : ∀ b : ℚ, b ^ 2 ≠ 2 := by
  intro b hb
  apply irrational_sqrt_two
  refine ⟨|b|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb]
  norm_num

end Risch.S2b.TestsR
