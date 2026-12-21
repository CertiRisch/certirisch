import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Risch.Lint.DroppedHyp

/-!
# ADR 0064 N1-S4: box reduction modulo the Kummer relations

For a field `F`, exponents `n_g > 0` and radicands `w_g`, the ideal `I = (X_g^{n_g} − w_g)` of
`F[X_g]` meets the box-reduced polynomials (every exponent `e_g < n_g`) only in `0`
(`boxReduced_mem_boxI`). The proof is by the `F`-linear reduction `red`, which kills `I` and fixes
box-reduced polynomials.

Consequences:
* `eval_inj_of_isField`: if `F[X]/I` is a field, any evaluation `X_g ↦ ρ_g` with `ρ_g^{n_g} = φ(w_g)`
  is injective on box-reduced polynomials;
* `linIndep_box_of_isField`: the box monomials `Π ρ_g^{e_g}` are linearly independent over
  `φ(F)`: `HypRad`'s degree clause from `KummerRun` (ADR 0064 §16.19, §16.20).
-/

namespace Risch.S2b.BoxRed

open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]

/-- The Kummer ideal `(X_g^{n_g} − w_g)`. -/
noncomputable def boxI (n : σ → ℕ) (w : σ → F) : Ideal (MvPolynomial σ F) :=
  Ideal.span (Set.range fun g => X g ^ n g - C (w g))

/-- An exponent reduced into the box. -/
noncomputable def redE (n : σ → ℕ) (e : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun g => e g % n g

/-- The coefficient the reduction contributes: `Π_g w_g^{⌊e_g / n_g⌋}`. -/
def redC (n : σ → ℕ) (w : σ → F) (e : σ →₀ ℕ) : F :=
  ∏ g, w g ^ (e g / n g)

/-- **The box reduction**, `F`-linear: `X^e ↦ (Π w_g^{⌊e_g/n_g⌋}) X^{e mod n}`. -/
noncomputable def red (n : σ → ℕ) (w : σ → F) : MvPolynomial σ F →ₗ[F] MvPolynomial σ F :=
  (basisMonomials σ F).constr F fun e => monomial (redE n e) (redC n w e)

theorem red_monomial (n : σ → ℕ) (w : σ → F) (e : σ →₀ ℕ) (a : F) :
    red n w (monomial e a) = monomial (redE n e) (redC n w e * a) := by
  have h1 : monomial e a = a • basisMonomials σ F e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, red, Module.Basis.constr_basis, smul_monomial, smul_eq_mul, mul_comm]

theorem redE_add_single (n : σ → ℕ) (e : σ →₀ ℕ) (g : σ) :
    redE n (e + Finsupp.single g (n g)) = redE n e := by
  ext i
  by_cases h : i = g
  · subst h; simp [redE]
  · simp [redE, Finsupp.single_apply, Ne.symm h]

theorem redC_add_single (n : σ → ℕ) (w : σ → F) (e : σ →₀ ℕ) (g : σ) (hg : 0 < n g) :
    redC n w (e + Finsupp.single g (n g)) = w g * redC n w e := by
  unfold redC
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g),
    ← Finset.mul_prod_erase (Finset.univ) (fun i => w i ^ (e i / n i)) (Finset.mem_univ g)]
  have h1 : (e + Finsupp.single g (n g)) g / n g = e g / n g + 1 := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    rw [Nat.add_div_right _ hg]
  have h2 : ∏ x ∈ Finset.univ.erase g, w x ^ ((e + Finsupp.single g (n g)) x / n x) =
      ∏ x ∈ Finset.univ.erase g, w x ^ (e x / n x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxg : x ≠ g := Finset.ne_of_mem_erase hx
    simp [Finsupp.single_apply, Ne.symm hxg]
  rw [h1, h2, pow_succ]; ring

/-- The reduction absorbs a factor `X_g^{n_g}` as `w_g`. -/
theorem red_mul_X_pow (n : σ → ℕ) (w : σ → F) (hn : ∀ g, 0 < n g) (g : σ)
    (p : MvPolynomial σ F) : red n w (p * X g ^ n g) = w g • red n w p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, red_monomial, red_monomial, redE_add_single,
      redC_add_single n w e g (hn g), mul_one, smul_monomial, smul_eq_mul, mul_assoc]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, smul_add]

/-- **The reduction kills the Kummer ideal.** -/
theorem red_boxI (n : σ → ℕ) (w : σ → F) (hn : ∀ g, 0 < n g) {p : MvPolynomial σ F}
    (hp : p ∈ boxI n w) : red n w p = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  rw [map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [smul_eq_mul, mul_sub, map_sub, red_mul_X_pow n w hn, mul_comm, ← smul_eq_C_mul, map_smul,
    sub_self]

/-- Box-reduced: every exponent in the support is below its bound. -/
def BoxReduced (n : σ → ℕ) (p : MvPolynomial σ F) : Prop :=
  ∀ e ∈ p.support, ∀ g, e g < n g

/-- **The reduction fixes box-reduced polynomials.** -/
theorem red_of_boxReduced (n : σ → ℕ) (w : σ → F) {p : MvPolynomial σ F} (hp : BoxReduced n p) :
    red n w p = p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hE : redE n e = e := by
    ext g; simp [redE, Nat.mod_eq_of_lt (hp e he g)]
  have hC : redC n w e = 1 := by
    unfold redC
    exact Finset.prod_eq_one fun g _ => by rw [Nat.div_eq_of_lt (hp e he g), pow_zero]
  rw [red_monomial, hE, hC, one_mul]

/-- **Box-reduced polynomials meet the Kummer ideal only in `0`.** -/
theorem boxReduced_mem_boxI (n : σ → ℕ) (w : σ → F) (hn : ∀ g, 0 < n g) {p : MvPolynomial σ F}
    (hp : BoxReduced n p) (hI : p ∈ boxI n w) : p = 0 := by
  rw [← red_of_boxReduced n w hp]; exact red_boxI n w hn hI

/-- **If `F[X]/I` is a field, an evaluation at roots of the radicands is injective on box-reduced
polynomials.** -/
theorem eval_inj_of_isField (n : σ → ℕ) (w : σ → F) (hn : ∀ g, 0 < n g)
    (hF : IsField (MvPolynomial σ F ⧸ boxI n w)) {E : Type*} [Field E] (φ : F →+* E) (ρ : σ → E)
    (hρ : ∀ g, ρ g ^ n g = φ (w g)) {p : MvPolynomial σ F} (hp : BoxReduced n p)
    (h0 : eval₂ φ ρ p = 0) : p = 0 := by
  have hker : ∀ a ∈ boxI n w, eval₂Hom φ ρ a = 0 := by
    intro a ha
    unfold boxI at ha
    refine Submodule.span_induction (p := fun a _ => eval₂Hom φ ρ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨g, rfl⟩; show eval₂Hom φ ρ (X g ^ n g - C (w g)) = 0; rw [map_sub, map_pow, coe_eval₂Hom, eval₂_X, eval₂_C, hρ, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  let _ : Field (MvPolynomial σ F ⧸ boxI n w) := hF.toField
  let ev := Ideal.Quotient.lift (boxI n w) (eval₂Hom φ ρ) hker
  have hmk : Ideal.Quotient.mk (boxI n w) p = 0 := by
    apply ev.injective
    rw [map_zero]
    exact h0
  exact boxReduced_mem_boxI n w hn hp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)

/-- The box. -/
abbrev Box (n : σ → ℕ) := {e : σ → ℕ // ∀ g, e g < n g}

noncomputable instance (n : σ → ℕ) : Fintype (Box n) :=
  Fintype.ofInjective (fun e : Box n => fun g : σ => (⟨e.1 g, e.2 g⟩ : Fin (n g)))
    (fun a b h => Subtype.ext (funext fun g => by
      have := congrFun h g; simpa using congrArg Fin.val this))

/-- **`HypRad`'s degree clause from a Kummer field**: the box monomials `Π ρ_g^{e_g}` are linearly
independent over `φ(F)`. -/
theorem linIndep_box_of_isField (n : σ → ℕ) (w : σ → F) (hn : ∀ g, 0 < n g)
    (hF : IsField (MvPolynomial σ F ⧸ boxI n w)) {E : Type*} [Field E] (φ : F →+* E) (ρ : σ → E)
    (hρ : ∀ g, ρ g ^ n g = φ (w g)) :
    LinearIndependent φ.fieldRange (fun e : Box n => ∏ g, ρ g ^ e.1 g) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc e
  -- preimages of the coefficients
  have hpre : ∀ e : Box n, ∃ f : F, φ f = (c e : E) := fun e => by
    exact (RingHom.mem_fieldRange (f := φ)).mp (c e).2
  choose f hf using hpre
  let toF : Box n → (σ →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm e.1
  have htoF : Function.Injective toF := fun a b h =>
    Subtype.ext (by simpa [toF] using congrArg Finsupp.equivFunOnFinite h)
  let p : MvPolynomial σ F := ∑ e, monomial (toF e) (f e)
  have hcoeff : ∀ e, p.coeff (toF e) = f e := by
    intro e
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (htoF h))]
    · simp
  have hbox : BoxReduced n p := by
    intro d hd g
    have : ∃ e, toF e = d := by
      by_contra hne
      push_neg at hne
      apply (mem_support_iff.mp hd)
      simp only [p, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero fun b _ => if_neg (hne b)
    obtain ⟨e, rfl⟩ := this
    simpa [toF] using e.2 g
  have heval : eval₂ φ ρ p = 0 := by
    simp only [p, eval₂_sum, eval₂_monomial]
    rw [← hc]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hf, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [toF, Algebra.smul_def]
    left; rfl
  have hp0 := eval_inj_of_isField n w hn hF φ ρ hρ hbox heval
  have : f e = 0 := by rw [← hcoeff e, hp0]; rfl
  apply Subtype.ext
  rw [← hf e, this, map_zero]; rfl

end Risch.S2b.BoxRed
