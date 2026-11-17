import Risch.DifferentialAlgebra.MonomialDerivation
import Risch.Tower.Level

/-!
# ADR 0026, KC1's step: a local specialization extends over a new generator (S2)

The generic step of KC1 (`walkC_sound`), from the S2-0 spike
(`notes/2026-11-16-adr26-s2-0-kc1-spike.md`). A field `K` with a derivation, a subring `A ⊆ K`
closed under `′` and **local** (an element with nonzero image is a unit of `A`), and a ring hom
`ψ : A →+* L` into a differential field, compatible with `′`. A new generator `t` over `K` with
`t′ = w`, `w ∈ A[t]`, and a value `τ ∈ L` with `τ′ = ψ̃(w)(τ)`. Then on `K(t)` (`RatFunc K` with
`monomialDeriv`):

* `ext`: the fractions `P/Q` with `P, Q ∈ A[t]` and `ψ̃(Q)(τ) ≠ 0` (the partial `ψ`);
* `psiE : ext →+* L`, well defined (`psiE_eq`: any representative gives the value), using only
  that `A[t]` is a polynomial ring (`emb_injective`), whatever `τ` is;
* `ext` is local (`inv_mem`), closed under `′` (`deriv_mem`), and `psiE` is compatible with `′`
  (`psiE_deriv`);
* `A ⊆ ext` with `psiE (C a) = ψ a`, and `t ∈ ext` with `psiE t = τ`.

`LocalSpec.extend` packages this at the library's levels (`Frac K₀` with `Frac.derivation tp`,
through `Frac.toRF`): it is level 0 (`K₀ = ℚ`, `A = ⊤`, `τ = X`), a `log` or `exp` step, and a
constant step (`t′ = 0`, `τ = Lg κ`, nothing assumed about `τ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.Const

open Polynomial
open scoped Differential

variable {K L : Type*} [Field K] [Field L] [Differential K] [Differential L]

section Ext

variable (A : Subring K) (ψ : A →+* L) (τ : L)

/-- `A[t] → K(t)`. -/
noncomputable def emb : A[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (mapRingHom A.subtype)

theorem emb_injective : Function.Injective (emb A) := by
  intro P Q h
  have h1 := (IsFractionRing.injective K[X] (RatFunc K)) h
  exact Polynomial.map_injective _ A.subtype_injective h1

variable {A}

/-- `ψ̃(P)(τ)`. -/
noncomputable def ev : A[X] →+* L := eval₂RingHom ψ τ

/-- **The partial `ψ`'s domain**: fractions with a `ψ`-nonzero denominator. -/
noncomputable def ext : Subring (RatFunc K) where
  carrier := {f | ∃ P Q : A[X], ev ψ τ Q ≠ 0 ∧ f * emb A Q = emb A P}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨P, Q, hQ, hf⟩ ⟨P', Q', hQ', hg⟩
    refine ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], ?_⟩
    simp only [map_add, map_mul, ← hf, ← hg]; ring
  mul_mem' := by
    rintro f g ⟨P, Q, hQ, hf⟩ ⟨P', Q', hQ', hg⟩
    refine ⟨P * P', Q * Q', by simp [hQ, hQ'], ?_⟩
    simp only [map_mul, ← hf, ← hg]; ring
  neg_mem' := by
    rintro f ⟨P, Q, hQ, hf⟩
    exact ⟨-P, Q, hQ, by simp [← hf]⟩

variable {ψ τ}

theorem emb_ne_zero {Q : A[X]} (hQ : ev ψ τ Q ≠ 0) : emb A Q ≠ 0 := by
  intro h
  apply hQ
  have : Q = 0 := emb_injective A (h.trans (map_zero _).symm)
  simp [this]

/-- **Well-definedness**: two representatives give the same value. -/
theorem ev_div_eq {f : RatFunc K} {P Q P' Q' : A[X]} (hQ : ev ψ τ Q ≠ 0) (hQ' : ev ψ τ Q' ≠ 0)
    (hf : f * emb A Q = emb A P) (hf' : f * emb A Q' = emb A P') :
    ev ψ τ P / ev ψ τ Q = ev ψ τ P' / ev ψ τ Q' := by
  have hcross : P * Q' = P' * Q := by
    apply emb_injective A
    simp only [map_mul, ← hf, ← hf']; ring
  rw [div_eq_div_iff hQ hQ']
  simpa only [map_mul] using congrArg (ev ψ τ) hcross

/-- The value on `ext` (a chosen representative). -/
noncomputable def psiFun (f : ext ψ τ) : L :=
  ev ψ τ (Classical.choose f.2) / ev ψ τ (Classical.choose (Classical.choose_spec f.2))

/-- **Any representative gives the value.** -/
theorem psiFun_eq (f : ext ψ τ) {P Q : A[X]} (hQ : ev ψ τ Q ≠ 0)
    (hf : (f : RatFunc K) * emb A Q = emb A P) : psiFun f = ev ψ τ P / ev ψ τ Q := by
  have h := Classical.choose_spec (Classical.choose_spec f.2)
  exact ev_div_eq h.1 hQ h.2 hf

/-- **The partial `ψ` as a ring hom on `ext`.** -/
noncomputable def psiE : ext ψ τ →+* L where
  toFun := psiFun
  map_one' := by rw [psiFun_eq 1 (P := 1) (Q := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [psiFun_eq 0 (P := 0) (Q := 1) (by simp) (by simp)]; simp
  map_add' := by
    intro f g
    obtain ⟨P, Q, hQ, hf⟩ := f.2
    obtain ⟨P', Q', hQ', hg⟩ := g.2
    rw [psiFun_eq f hQ hf, psiFun_eq g hQ' hg,
      psiFun_eq (f + g) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simp [hQ, hQ']) (by simp only [Subring.coe_add, map_add, map_mul, ← hf, ← hg]; ring)]
    simp only [map_add, map_mul]
    field_simp
  map_mul' := by
    intro f g
    obtain ⟨P, Q, hQ, hf⟩ := f.2
    obtain ⟨P', Q', hQ', hg⟩ := g.2
    rw [psiFun_eq f hQ hf, psiFun_eq g hQ' hg,
      psiFun_eq (f * g) (P := P * P') (Q := Q * Q')
        (by simp [hQ, hQ']) (by simp only [Subring.coe_mul, map_mul, ← hf, ← hg]; ring)]
    simp only [map_mul]
    field_simp

theorem psiE_eq (f : ext ψ τ) {P Q : A[X]} (hQ : ev ψ τ Q ≠ 0)
    (hf : (f : RatFunc K) * emb A Q = emb A P) : psiE f = ev ψ τ P / ev ψ τ Q :=
  psiFun_eq f hQ hf

/-! ### The base and the generator -/

theorem C_mem (a : A) : algebraMap K (RatFunc K) a ∈ ext ψ τ :=
  ⟨C a, 1, by simp, by simp [emb, RatFunc.algebraMap_C]⟩

theorem psiE_C (a : A) : psiE ⟨_, C_mem (ψ := ψ) (τ := τ) a⟩ = ψ a := by
  rw [psiE_eq _ (P := C a) (Q := 1) (by simp) (by simp [emb, RatFunc.algebraMap_C])]
  simp [ev]

theorem X_mem : (RatFunc.X : RatFunc K) ∈ ext ψ τ :=
  ⟨X, 1, by simp, by simp [emb, RatFunc.algebraMap_X]⟩

theorem psiE_X : psiE ⟨_, X_mem (ψ := ψ) (τ := τ)⟩ = τ := by
  rw [psiE_eq _ (P := X) (Q := 1) (by simp) (by simp [emb, RatFunc.algebraMap_X])]
  simp [ev]

/-! ### Locality -/

/-- **Local**: an element with nonzero value is a unit of `ext`. -/
theorem inv_mem (f : ext ψ τ) (hf0 : psiE f ≠ 0) : (f : RatFunc K)⁻¹ ∈ ext ψ τ := by
  obtain ⟨P, Q, hQ, hf⟩ := f.2
  rw [psiE_eq f hQ hf] at hf0
  have hP : ev ψ τ P ≠ 0 := fun h => hf0 (by simp [h])
  have hf_ne : (f : RatFunc K) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hf
    exact emb_ne_zero hP hf.symm
  refine ⟨Q, P, hP, ?_⟩
  rw [← hf, ← mul_assoc, inv_mul_cancel₀ hf_ne, one_mul]

end Ext

/-! ### The derivation -/

section Deriv

variable (A : Subring K) (hD : ∀ a ∈ A, a′ ∈ A)

/-- `′` restricted to a `′`-closed subring. -/
def derivA : Derivation ℤ A A where
  toFun a := ⟨a.1′, hD _ a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' z a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp)

/-- Coefficientwise `′` on `A[t]`. -/
noncomputable def mcA (P : A[X]) : A[X] :=
  letI : Differential A := ⟨derivA A hD⟩
  Differential.mapCoeffs P

theorem map_mcA (P : A[X]) :
    (mcA A hD P).map A.subtype = Differential.mapCoeffs (P.map A.subtype) := by
  ext n
  simp only [mcA, coeff_map, Differential.coeff_mapCoeffs]
  rfl

variable {A} (ψ : A →+* L) (hψ : ∀ a : A, ψ (derivA A hD a) = (ψ a)′) (τ : L)

include hψ in
/-- **`ψ ∘ ′ = ′ ∘ ψ` on `A[t]`**, with `τ` for `t`. -/
theorem ev_deriv (P : A[X]) :
    (ev ψ τ P)′ = ev ψ τ (mcA A hD P) + ev ψ τ (derivative P) * τ′ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, mcA]
    ring
  | monomial n a =>
    let _ : Differential A := ⟨derivA A hD⟩
    have hmc : mcA A hD (monomial n a) = monomial n (a′) := by
      ext m; simp only [mcA, Differential.coeff_mapCoeffs, coeff_monomial]
      split_ifs <;> simp; rfl
    rw [hmc]
    have : ψ (a′) = (ψ a)′ := hψ a
    simp only [ev, coe_eval₂RingHom, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, this]
    rcases n with _ | n
    · simp
    · simp only [map_mul, map_natCast, Nat.add_sub_cancel, nsmul_eq_mul]; push_cast; ring

variable (wA : A[X])

/-- `Δ` on `A[t]`: `κ_D P + w·P′`. -/
noncomputable def DA (P : A[X]) : A[X] := mcA A hD P + wA * derivative P

theorem emb_DA (P : A[X]) :
    emb A (DA hD wA P) = monomialPolyDeriv (emb A wA) (P.map A.subtype) := by
  simp only [DA, emb, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_mcA, derivative_map, map_add, map_mul, monomialPolyDeriv]

theorem monomialDeriv_rep {f : RatFunc K} {P Q : A[X]} (hQ0 : emb A Q ≠ 0)
    (hf : f * emb A Q = emb A P) :
    monomialDeriv (emb A wA) f * emb A (Q * Q) = emb A (DA hD wA P * Q - P * DA hD wA Q) := by
  have hfe : f = RatFunc.mk (P.map A.subtype) (Q.map A.subtype) := by
    rw [RatFunc.mk_eq_div]; change f = emb A P / emb A Q; rw [eq_div_iff hQ0]; exact hf
  rw [hfe, monomialDeriv_mk, monomialDerivAux, ← emb_DA hD wA, ← emb_DA hD wA]
  change _ * emb A (Q * Q) = _
  have : (algebraMap K[X] (RatFunc K)) (Polynomial.map A.subtype Q) = emb A Q := rfl
  have hP : (algebraMap K[X] (RatFunc K)) (Polynomial.map A.subtype P) = emb A P := rfl
  rw [this, hP, map_mul, map_sub, map_mul, map_mul]
  field_simp

variable {wA} (hτ : τ′ = ev ψ τ wA)

include hD in
/-- **`ext` is closed under `′`** (here `monomialDeriv (emb wA)`, i.e. `t′ = w`). -/
theorem deriv_mem (f : ext ψ τ) : monomialDeriv (emb A wA) f ∈ ext ψ τ := by
  obtain ⟨P, Q, hQ, hf⟩ := f.2
  exact ⟨_, Q * Q, by simp [hQ], monomialDeriv_rep hD wA (emb_ne_zero hQ) hf⟩

include hψ hτ in
/-- **`psiE` is compatible with the derivations.** -/
theorem psiE_deriv (f : ext ψ τ) :
    psiE ⟨_, deriv_mem hD ψ τ (wA := wA) f⟩ = (psiE f)′ := by
  obtain ⟨P, Q, hQ, hf⟩ := f.2
  rw [psiE_eq _ (Q := Q * Q) (by simp [hQ]) (monomialDeriv_rep hD wA (emb_ne_zero hQ) hf),
    psiE_eq f hQ hf]
  have hd : ∀ R : A[X], ev ψ τ (DA hD wA R) = (ev ψ τ R)′ := fun R => by
    rw [ev_deriv hD ψ hψ τ R, hτ, DA, map_add, map_mul]; ring
  rw [Derivation.leibniz_div]
  simp only [map_sub, map_mul, hd, smul_eq_mul]
  rw [div_eq_iff (mul_ne_zero hQ hQ)]
  field_simp

end Deriv

/-! ### Inverses in `ext` (for `inv` and negative `zpow` nodes) -/

section Inv

variable {A : Subring K} {ψ : A →+* L} {τ : L}

theorem psiE_inv (f : ext ψ τ) (hf0 : psiE f ≠ 0) :
    psiE ⟨_, inv_mem f hf0⟩ = (psiE f)⁻¹ := by
  have hne : (f : RatFunc K) ≠ 0 := fun h => hf0 (by
    have : f = 0 := Subtype.ext h
    rw [this, map_zero])
  have h1 : (⟨_, inv_mem f hf0⟩ : ext ψ τ) * f = 1 := Subtype.ext (by simp [hne])
  have := congrArg psiE h1
  rw [map_mul, map_one] at this
  exact eq_inv_of_mul_eq_one_left this

end Inv


/-! ## The package at the library's levels (`Frac K₀`, `Frac.derivation tp`) -/

section Package

variable {L : Type*} [Field L] [Differential L]

/-- **KC1's data at one level**: a subring `A` of `K₀`, closed under `D` and local, with a ring hom
`ψ : A →+* L` compatible with the derivations. (A proof device of KC1, like ADR 0008's `RepInv`;
no statement mentions it.) -/
structure LocalSpec {K₀ : Type} [Field K₀] (D : Derivation ℤ K₀ K₀) (L : Type*) [Field L]
    [Differential L] where
  A : Subring K₀
  ψ : A →+* L
  hD : ∀ a ∈ A, D a ∈ A
  hψ : ∀ a (ha : a ∈ A), ψ ⟨D a, hD a ha⟩ = (ψ ⟨a, ha⟩)′
  hloc : ∀ a (ha : a ∈ A), ψ ⟨a, ha⟩ ≠ 0 → a⁻¹ ∈ A

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

/-- **The step.** Over a local, `D`-compatible `(A, ψ)` on `K₀`, a new generator `t` with
`t′ = tp ∈ A[t]` and any value `τ` with `τ′ = ψ̃(tp)(τ)` give a local, compatible `(A', ψ')` on
`K₀(t)` (`Frac K₀` with `Frac.derivation tp`) that extends `ψ` and sends `t` to `τ`. Nothing is
assumed about `τ` (no transcendence, no injectivity). -/
theorem LocalSpec.extend {D : Derivation ℤ K₀ K₀} (P : LocalSpec D L) (tp : Poly K₀)
    (wA : P.A[X]) (htp : (letI : Differential K₀ := ⟨D⟩; Frac.tpRF tp) = emb P.A wA)
    (τ : L) (hτ : τ′ = ev P.ψ τ wA) :
    ∃ Q : LocalSpec (letI : Differential K₀ := ⟨D⟩; Frac.derivation tp) L,
      (∀ a (ha : a ∈ P.A), ∃ h : Frac.C a ∈ Q.A, Q.ψ ⟨_, h⟩ = P.ψ ⟨a, ha⟩) ∧
      ∃ h : (Frac.X : Frac K₀) ∈ Q.A, Q.ψ ⟨_, h⟩ = τ := by
  let _ : Differential K₀ := ⟨D⟩
  have hD : ∀ a ∈ P.A, a′ ∈ P.A := P.hD
  have hψ : ∀ a : P.A, P.ψ (derivA P.A hD a) = (P.ψ a)′ := fun a => P.hψ a.1 a.2
  let A' : Subring (Frac K₀) := (ext P.ψ τ).comap Frac.toRFHom
  let r : A' →+* ext P.ψ τ := Frac.toRFHom.restrict A' (ext P.ψ τ) (fun _ hx => hx)
  have hr : ∀ f (hf : f ∈ A'), r ⟨f, hf⟩ = ⟨Frac.toRF f, hf⟩ := fun _ _ => rfl
  have hD' : ∀ f ∈ A', Frac.derivation tp f ∈ A' := fun f hf => by
    change Frac.toRF (Frac.derivation tp f) ∈ ext P.ψ τ
    rw [Frac.toRF_derivation, htp]
    exact deriv_mem hD P.ψ τ (wA := wA) ⟨_, hf⟩
  refine ⟨⟨A', psiE.comp r, hD', fun f hf => ?_, fun f hf h0 => ?_⟩, fun a ha => ?_, ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, hr, hr]
    have : (⟨Frac.toRF (Frac.derivation tp f), hD' f hf⟩ : ext P.ψ τ) =
        ⟨_, deriv_mem hD P.ψ τ (wA := wA) ⟨Frac.toRF f, hf⟩⟩ :=
      Subtype.ext (by simp only [Frac.toRF_derivation, htp])
    rw [this]
    exact psiE_deriv hD P.ψ hψ τ hτ ⟨Frac.toRF f, hf⟩
  · rw [RingHom.comp_apply, hr] at h0
    change Frac.toRFHom f⁻¹ ∈ ext P.ψ τ
    rw [map_inv₀]
    exact inv_mem _ h0
  · have hC : Frac.C a ∈ A' := by
      change Frac.toRF (Frac.C a) ∈ ext P.ψ τ
      rw [Frac.toRF_C, ← RatFunc.algebraMap_eq_C]
      exact C_mem (ψ := P.ψ) (τ := τ) ⟨a, ha⟩
    refine ⟨hC, ?_⟩
    rw [RingHom.comp_apply, hr]
    have : (⟨Frac.toRF (Frac.C a), hC⟩ : ext P.ψ τ) = ⟨_, C_mem (ψ := P.ψ) (τ := τ) ⟨a, ha⟩⟩ :=
      Subtype.ext (by simp [RatFunc.algebraMap_eq_C])
    rw [this, psiE_C]
  · have hX : (Frac.X : Frac K₀) ∈ A' := by
      change Frac.toRF Frac.X ∈ ext P.ψ τ
      rw [Frac.toRF_X]; exact X_mem
    refine ⟨hX, ?_⟩
    rw [RingHom.comp_apply, hr]
    have : (⟨Frac.toRF (Frac.X : Frac K₀), hX⟩ : ext P.ψ τ) = ⟨_, X_mem (ψ := P.ψ) (τ := τ)⟩ :=
      Subtype.ext (by simp)
    rw [this, psiE_X]

end Package

end Risch.Const
