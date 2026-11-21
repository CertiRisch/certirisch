import Risch.NLM.Basic
import Risch.Hyp.EvenPart

/-!
# ADR 0028 amendment F (draft): G0X's complete certificate

The definitions (D-G1 `G0XFull`, `G0XFull.val`, `G0XResult.fullCert`; D-G2, X9's amended body,
with the pre-amendment body kept as `G0XResult.HoldsPre`) are in `Risch/NLM/Defs.lean`. Here:
- **S-G0** `deriv_up_x`: a ring hom respecting `Dη` reads `x` with derivative `1` (the
  hypothesis S-E2 needs; the re-review of amendment A's reading, now proved);
- **S-G1a** `certVal_baseInt_charZero`: amendment A's S-E2 with no hypothesis on `C`'s derivatives:
  `certVal C` reads `C` only at roots of `ℚ`-polynomials, which are algebraic over `ℚ` and so
  constant in any characteristic-0 differential field (`deriv_eq_zero_of_isAlgebraic`; the
  independent review's M-1 and its probe `NoHconst.lean`, adopted);
- **S-G1** `G0XFull.val_baseInt`: the complete certificate's value is the pre-amendment identity's
  right side (`(∫w)′ = w`);
- **S-G3** `G0XResult.holds_iff_holdsPre`: in every model, the amended X9 is the one signed off
  before the amendment;
- **S-G7b, S-G7c**: the complete certificate's value is the source wherever X9 holds, and it
  exists exactly on `integral` answers;
- **X-S9, X-S10** (ADR 0028, restated over the amended X9 with their signed-off hypotheses; names
  kept).
-/

universe u

namespace Risch.NLM

open Polynomial Risch Risch.Build Risch.Route Risch.Exp Risch.G0 Risch.Hyp.EvenPart
open scoped Differential

section AlgConst

/-- A derivation of a characteristic-0 field differentiates `aeval β q` (`q` over `ℚ`) by the
chain rule. (The independent review's probe, `~/scratch/review-g0xsuper/NoHconst.lean`.) -/
theorem deriv_aeval_rat {L : Type*} [Field L] [Differential L] [CharZero L] (β : L) (q : ℚ[X]) :
    (aeval β q)′ = aeval β (derivative q) * β′ := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr, add_mul]
  | monomial n a =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    have : (algebraMap ℚ L a)′ = 0 := by
      rw [eq_ratCast]; exact Risch.derivation_ratCast _ a
    rw [this]
    rcases n with _ | n
    · simp
    · simp [smul_eq_mul, Nat.cast_succ]; ring

/-- An element of a characteristic-0 differential field algebraic over `ℚ` is a constant (its
minimal polynomial is separable: `minpoly′(β)·β′ = 0` with `minpoly′(β) ≠ 0`). -/
theorem deriv_eq_zero_of_isAlgebraic {L : Type*} [Field L] [Differential L] [CharZero L] (β : L)
    (hβ : IsAlgebraic ℚ β) : β′ = 0 := by
  have hi := hβ.isIntegral
  have hsep : (minpoly ℚ β).Separable := (minpoly.irreducible hi).separable
  have h0 := congrArg (fun z : L => z′) (minpoly.aeval ℚ β)
  simp only [Derivation.map_zero] at h0
  rw [deriv_aeval_rat] at h0
  exact (mul_eq_zero.1 h0).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ β))

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-G1a.** Amendment A's S-E2 (`certVal_baseInt`) without `hconst`: `certVal C` agrees with
`certVal` over `K = algebraicClosure ℚ C` (the same root sums), and `K`'s image in `L` is constant
(`deriv_eq_zero_of_isAlgebraic`). (The independent review's probe, adopted.) -/
theorem certVal_baseInt_charZero (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  let K := algebraicClosure ℚ C
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let _ : Algebra K L := ((algebraMap C L).comp (algebraMap K C)).toAlgebra
  have hK : ∀ k : K, (algebraMap K L k)′ = 0 := by
    intro k
    apply deriv_eq_zero_of_isAlgebraic
    have hk : IsAlgebraic ℚ (k : C) := (mem_algebraicClosure_iff.1 k.2)
    exact hk.algHom ((IsScalarTower.toAlgHom ℚ C L))
  rw [← certVal_baseInt (C := K) ev hx hK A]
  -- certVal C = certVal K: the root sums agree
  unfold certVal
  congr 2
  refine List.map_congr_left fun rs _ => ?_
  have hsplit : ((rs.R : ℚ[X]).map (algebraMap ℚ K)).Splits :=
    IsAlgClosed.splits ((rs.R : ℚ[X]).map (algebraMap ℚ K))
  have hroots : ((rs.R : ℚ[X]).map (algebraMap ℚ C)).roots =
      ((rs.R : ℚ[X]).map (algebraMap ℚ K)).roots.map (algebraMap K C) := by
    rw [← hsplit.roots_map (algebraMap K C), Polynomial.map_map]
    congr 2
  rw [hroots, Multiset.toFinset_map, Finset.sum_image]
  · exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun _ _ => rfl)
  · intro a _ b _ hab; exact Subtype.ext hab

end AlgConst

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

omit [IsAlgClosed C] [CharZero C] in
/-- **S-G0.** A ring hom `ρ : ℚ(x)(t) → L` respecting `Dη` reads `x` (through `up`) with
derivative `1`: `Dη (up x) = up (x′) = 1`. -/
theorem deriv_up_x (α β : Lvl 0) (n : ℕ) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) : ((ρ.comp Lvl.up) (Lvl.x 0))′ = 1 := by
  rw [RingHom.comp_apply, ← hD]
  have : Dη α β n (Lvl.up (Lvl.x 0)) = Lvl.up (Tower.base.D (Lvl.x 0)) := Frac.derivation_C _ _
  rw [this, Tower.D_base_x, map_one, map_one]

/-- **S-G1.** The complete certificate's value through a `Dη`-respecting `ρ` is the pre-amendment
identity's right side. -/
theorem G0XFull.val_baseInt (α β : Lvl 0) (n : ℕ)
    (ρ : Lvl 1 →+* L) (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ =
      (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) := by
  unfold G0XFull.val
  rw [certVal_baseInt_charZero (ρ.comp Lvl.up) (deriv_up_x α β n ρ hD) w, RingHom.comp_apply]

/-- **S-G3.** In every model, the amended X9 is X9 as signed off before amendment F. -/
theorem G0XResult.holds_iff_holdsPre {e : Expr}
    (S : ExpLog L) (X : L) (r : G0XResult e) : r.Holds C S X ↔ r.HoldsPre S X := by
  cases r with
  | integral P h v c₀ w =>
    simp only [G0XResult.Holds, G0XResult.HoldsPre]
    refine and_congr_right fun _ => exists_congr fun ρ => ?_
    constructor
    · rintro ⟨hx, hD, hr, hF, hid⟩
      exact ⟨hx, hD, hr, hF, by rwa [G0XFull.val_baseInt _ _ _ ρ hD] at hid⟩
    · rintro ⟨hx, hD, hr, hF, hid⟩
      exact ⟨hx, hD, hr, hF, by rwa [G0XFull.val_baseInt _ _ _ ρ hD]⟩
  | notElementary P h j m => exact Iff.rfl
  | refused msg => exact Iff.rfl

omit [IsAlgClosed C] in
/-- **S-G7b.** Wherever X9 holds, a complete certificate's value is the source, through a
realization sending `x ↦ X` and respecting the model's derivation. -/
theorem G0XResult.fullCert_val {e : Expr} (S : ExpLog L) (X : L) (r : G0XResult e)
    (H : r.Holds C S X) {f : G0XFull} (hf : r.fullCert = some f) :
    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧ e.eval S X = G0XFull.val C ρ f := by
  cases r with
  | integral P h v c₀ w =>
    simp only [G0XResult.fullCert, Option.some.injEq] at hf
    subst hf
    obtain ⟨-, ρ, hx, -, -, -, hid⟩ := H
    exact ⟨ρ, hx, hid⟩
  | notElementary P h j m => simp [G0XResult.fullCert] at hf
  | refused msg => simp [G0XResult.fullCert] at hf

/-- **S-G7c.** `fullCert` is `some` exactly on the `integral` answers. -/
theorem G0XResult.fullCert_isSome_iff {e : Expr} (r : G0XResult e) :
    r.fullCert.isSome ↔ ∃ P h v c₀ w, r = .integral P h v c₀ w := by
  cases r with
  | integral P h v c₀ w => exact ⟨fun _ => ⟨P, h, v, c₀, w, rfl⟩, fun _ => rfl⟩
  | notElementary P h j m => simp [G0XResult.fullCert]
  | refused msg => simp [G0XResult.fullCert]

/-- **X-S9** (ADR 0028; restated over the amended X9 by amendment F, with its signed-off
hypotheses). If X9 holds, the certificate's identity is exactly `F` in `ℚ(x)(t)`. -/
theorem integral_holds_reads {e : Expr}
    (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (H : (G0XResult.integral P h v c₀ w).Holds C S X) :
    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F :=
  integral_holdsPre_reads S X P h v c₀ w ((G0XResult.holds_iff_holdsPre S X _).1 H)

/-- **X-S10** (ADR 0028; restated over the amended X9 by amendment F, with its signed-off
hypotheses). If X9 holds, the complete certificate's identity holds in **every** realization that
respects `Dη` and reads `e` as `F`. -/
theorem integral_holds_forall {e : Expr}
    (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (H : (G0XResult.integral P h v c₀ w).Holds C S X)
    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
    (hF' : e.eval S X = ρ' P.F) :
    e.eval S X = G0XFull.val C ρ' ⟨v, c₀, w, baseInt w⟩ := by
  rw [G0XFull.val_baseInt _ _ _ ρ' hD']
  exact integral_holdsPre_forall S X P h v c₀ w
    ((G0XResult.holds_iff_holdsPre S X _).1 H) ρ' hD' hF'

end G0X

end Risch.NLM
