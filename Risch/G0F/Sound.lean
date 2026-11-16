import Risch.G0F.Param
import Risch.G0.Answer
import Risch.G0.Exists

/-!
# ADR 0031 (G0-F), stage F3: S5 soundness, S6 elementarity, S8/S8b the meaning reads the run's
certificate, S9 provenance

For a certified factor and `ρ : ℚ(s) → L` with `ρ(X) = x`, the chain rule and `x′ = 1` give
`ρ(X′)·ρ(s)′ = 1`, so `ρ` followed by `L → Scaled L ρ(X′)` is a differential hom out of
`Tower.base`; v1's `checkTowerIntegral_sound_gen` (no `gen` needed; review L-1) then reads a checked
certificate for `W·X′` as `ρ(W) = certVal C ρ ic`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

universe u

section Chain

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **The chain rule** for a ring hom out of `ℚ(s)`: `(ρ a)′ = ρ(a′)·(ρ s)′`. -/
lemma deriv_comp_lvl0 (ρ : Lvl 0 →+* L) (a : Lvl 0) :
    (ρ a)′ = ρ (Tower.base.D a) * (ρ (Lvl.x 0))′ := by
  have := deriv_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0) ρ (fun a => (ρ a)′)
    (fun a => ρ (Tower.base.D a) * (ρ (Lvl.x 0))′)
    (fun a b => by simp) (fun a b => by simp [Derivation.leibniz])
    (fun a b => by simp; ring) (fun a b => by simp [Derivation.leibniz]; ring)
    (fun q => by rw [eq_ratCast, map_ratCast, derivation_ratCast])
    (fun q => by rw [eq_ratCast, derivation_ratCast, map_zero, zero_mul])
    (by rintro _ ⟨i, rfl⟩; simp [Lvl.gens, LvlK.gens])
  exact congrFun this a

end Chain

section Identity

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **The identity.** For a v1-checked certificate of `W·X′` and `ρ : ℚ(s) → L` with `ρ(X)′ = 1`
(here `ρ(X) = x`), `ρ(W) = certVal C ρ ic`. -/
lemma certVal_eq (fa : Factor) (ic : TowerIntegralCert Tower.base (gF fa))
    (h : checkTowerIntegral Tower.base (gF fa) ic = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (ρ : Lvl 0 →+* L) (hX : (ρ fa.X)′ = 1) :
    ρ fa.W = certVal C ρ ic := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  set w := ρ (Tower.base.D fa.X)
  have hws : w * (ρ (Lvl.x 0))′ = 1 := by rw [← deriv_comp_lvl0, hX]
  have hw : w ≠ 0 := left_ne_zero_of_mul_eq_one hws
  have : CharZero (Scaled L w) := (Scaled.ringEquiv w).toRingHom.charZero
  set ψ : Lvl 0 →+* Scaled L w := (Scaled.toS w).comp ρ
  have hψx : (ψ (Lvl.x 0))′ = 1 := by
    apply Scaled.val_injective
    show w * (ρ (Lvl.x 0))′ = 1
    exact hws
  have hψ : ∀ a, ψ (Tower.base.D a) = (ψ a)′ :=
    deriv_of_steps Tower.base ψ hψx (fun i p hp => by simp [argsTop] at hp)
  have key := checkTowerIntegral_sound_gen Tower.base ic h ψ hψ (Scaled.const_of w hconst)
  have hpoly : ∀ (p : Polynomial (Lvl 0)) (a : L),
      (p.map ψ).eval (Scaled.of a : Scaled L w) = Scaled.of ((p.map ρ).eval a) := by
    intro p a
    show (p.map ((Scaled.toS w).comp ρ)).eval (Scaled.toS w a) = _
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hls : ∀ l : List (Scaled L w), l.sum.val = (l.map Scaled.val).sum := fun l =>
    map_list_sum (Scaled.ringEquiv w) l
  have hfs : ∀ (s : Finset C) (f : C → Scaled L w), (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val :=
    fun s f => map_sum (Scaled.ringEquiv w) f s
  have hm : ∀ a b : Scaled L w, (a * b).val = a.val * b.val := fun _ _ => rfl
  have hq : ∀ q : ℚ, ((q : Scaled L w)).val = (q : L) := fun q =>
    map_ratCast (Scaled.ringEquiv w) q
  have h3 : ∀ a : L, (Differential.logDeriv (Scaled.of a : Scaled L w)).val =
      w * Differential.logDeriv a := fun a => by rw [Scaled.logDeriv_of]
  have h4 : ∀ α : C, (algebraMap C (Scaled L w) α) = Scaled.of (algebraMap C L α) :=
    fun _ => rfl
  have e := congrArg Scaled.val key
  have hψa : ∀ a, ψ a = Scaled.of (ρ a) := fun _ => rfl
  simp only [hψa, Scaled.val_add, Scaled.val_deriv, hls, hfs, List.map_map,
    Function.comp_def, hm, hq, h3, h4, hpoly] at e
  have hg : ρ (gF fa) = ρ fa.W * w := by simp [gF, w]
  apply mul_left_cancel₀ hw
  rw [mul_comm w (ρ fa.W), ← hg]
  rw [show ρ (gF fa) = (Scaled.of (ρ (gF fa)) : Scaled L w).val from rfl, e, certVal]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · congr 1; funext rs; exact Finset.sum_congr rfl fun α _ => by ring

end Identity

section Run

/-- **S9 (provenance).** The answer's certificates are v1's on the factors' `W·X′`, in order:
`runG0F`'s `integral` carries exactly `ratIntegrals c.factors`. -/
theorem runG0F_integral_eq (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics} (he : runG0F prod inp = .integral c hc ics) :
    prod inp = some c ∧ ratIntegrals c.factors = some ics := by
  unfold runG0F at he
  cases hp : prod inp with
  | none => rw [hp] at he; cases he
  | some c' =>
    rw [hp] at he
    simp only at he
    split_ifs at he with hc'
    cases hr : ratIntegrals c'.factors with
    | none => rw [hr] at he; cases he
    | some ics' =>
      rw [hr] at he
      simp only [G0FResult.integral.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact ⟨rfl, hr⟩

/-- Every factor has its entry in `ratIntegrals`. -/
lemma ratIntegrals_mem : ∀ (fas : List Factor) (ics : List (Σ fa : Factor, CheckedIC fa)),
    ratIntegrals fas = some ics → ∀ fa ∈ fas, ∃ p ∈ ics, p.1 = fa
  | [], _, _, fa, hfa => by simp at hfa
  | fa0 :: fas, ics, h, fa, hfa => by
    simp only [ratIntegrals, List.mapM_cons] at h
    cases h0 : icOf? (risch Tower.base (gF fa0)) with
    | none => simp [h0] at h
    | some ic0 =>
      cases h1 : fas.mapM (fun fa => ((icOf? (risch Tower.base (gF fa))).map fun ic =>
          (⟨fa, ic⟩ : Σ fa : Factor, CheckedIC fa))) with
      | none => simp [h0, h1] at h
      | some rest =>
        simp only [h0, h1, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hfa with heq | hfa'
        · exact ⟨⟨fa0, ic0⟩, List.mem_cons.mpr (Or.inl rfl), heq.symm⟩
        · obtain ⟨p, hp, hp1⟩ := ratIntegrals_mem fas rest h1 fa hfa'
          exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The core of S5: a certified factor that `E` satisfies, with its checked certificate, holds. -/
lemma certHolds_of {inp : G0FInput} (R : G0FRealization inp C L) (fa : Factor)
    (hcF : checkParamF fa = true) (hE : fa.evalAt R.ev R.srcVal = 0) (ic : CheckedIC fa) :
    CertHolds R fa ic.1 := by
  obtain ⟨ρ, ⟨hX, hW⟩, -⟩ := paramF_pins hcF R R.srcVal hE
  refine ⟨hE, ρ, hX, hW, ?_⟩
  rw [← hW]
  exact certVal_eq fa ic.1 ic.2 R.const ρ (by rw [hX]; exact R.x_deriv)

/-- **S5 (soundness).** Every answer holds in every realization, for every producer. -/
theorem runG0F_sound (prod : G0FInput → Option G0FCert) (inp : G0FInput)
    (R : G0FRealization inp C L) : (runG0F prod inp).Holds R := by
  unfold runG0F
  cases hp : prod inp with
  | none => trivial
  | some c =>
    simp only
    split_ifs with hc
    · cases hr : ratIntegrals c.factors with
      | none => trivial
      | some ics =>
        show ∃ p ∈ ics, CertHolds R p.1 p.2.1
        obtain ⟨fa, hfa, hE⟩ := annihilated hc R
        obtain ⟨p, hp, rfl⟩ := ratIntegrals_mem c.factors ics hr fa hfa
        have hcF : checkParamF p.1 = true := by
          simp only [checkG0F, Bool.and_eq_true] at hc
          obtain ⟨-, hm⟩ := hc
          split at hm
          · simp only [Bool.and_eq_true, List.all_eq_true] at hm
            exact hm.2 _ hfa
          · simp at hm
        exact ⟨p, hp, certHolds_of R p.1 hcF hE p.2⟩
    · trivial

/-- **S6 (an `integral` answer is elementary).** -/
theorem runG0F_hasElementaryIntegral (prod : G0FInput → Option G0FCert) (inp : G0FInput)
    (R : G0FRealization inp C L) {c : G0FCert} {hc : checkG0F inp c = true}
    {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) :
    HasElementaryIntegral L R.srcVal := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hs := runG0F_sound prod inp R
  rw [he] at hs
  obtain ⟨p, -, -, ρ, -, -, hE⟩ := hs
  rw [hE]
  exact Risch.Hyp.hasElementaryIntegral_of_hasLF (hasLF_certVal R.const ρ p.2.1)

/-- Ring homs out of `ℚ(s)` agree when they agree at `s`. -/
lemma lvl0_hom_ext {M : Type*} [Field M] (f g : Lvl 0 →+* M) (h : f (Lvl.x 0) = g (Lvl.x 0)) :
    f = g := by
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have hX : e.symm RatFunc.X = Lvl.x 0 := by
    rw [RingEquiv.symm_apply_eq]; exact toR0_x.symm
  have hfg : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom :=
    ringHom_ext_RF (fun c => congrArg (fun φ => φ c)
        (RingHom.ext_rat ((f.comp e.symm.toRingHom).comp RatFunc.C)
          ((g.comp e.symm.toRingHom).comp RatFunc.C)))
      (by simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hX, h])
  ext a
  have := congrArg (fun φ => φ (e a)) hfg
  simpa using this

/-- An answered factor of the run is certified. -/
lemma runG0F_cert_factor (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (p : Σ fa : Factor, CheckedIC fa) (hp : p ∈ ics) :
    checkParamF p.1 = true := by
  obtain ⟨-, hr⟩ := runG0F_integral_eq prod inp he
  clear he
  have hmem : p.1 ∈ c.factors := by
    generalize c.factors = fas at hr
    induction fas generalizing ics with
    | nil => simp [ratIntegrals] at hr; subst hr; simp at hp
    | cons fa fas ih =>
      simp only [ratIntegrals, List.mapM_cons] at hr
      cases h0 : icOf? (risch Tower.base (gF fa)) with
      | none => simp [h0] at hr
      | some ic0 =>
        cases h1 : fas.mapM (fun fa => ((icOf? (risch Tower.base (gF fa))).map fun ic =>
            (⟨fa, ic⟩ : Σ fa : Factor, CheckedIC fa))) with
        | none => simp [h0, h1] at hr
        | some rest =>
          simp only [h0, h1, Option.map_some, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at hr
          subst hr
          rcases List.mem_cons.mp hp with heq | hp'
          · rw [heq]; exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons_of_mem _ (ih hp' h1)
  simp only [checkG0F, Bool.and_eq_true] at hc
  obtain ⟨-, hm⟩ := hc
  split at hm
  · simp only [Bool.and_eq_true, List.all_eq_true] at hm
    exact hm.2 _ hmem
  · simp at hm

/-- With `ρ(X) = x`, `ρ(W) = w`, the coordinate reads `ρ(s) = coord(x, w)`. -/
lemma rho_s_coord {inp : G0FInput} (R : G0FRealization inp C L) {fa : Factor}
    (hcF : checkParamF fa = true) (ρ : Lvl 0 →+* L) (w : L) (hX : ρ fa.X = R.ev (Lvl.x 0))
    (hW : ρ fa.W = w) : ρ (Lvl.x 0) = fa.coordAt R.ev w := by
  simp only [checkParamF, Bool.and_eq_true, decide_eq_true_eq] at hcF
  obtain ⟨⟨⟨hn, -⟩, hcoord⟩, hdeg⟩ := hcF
  have hXd : 1 ≤ degX fa.X := hdeg ▸ hn
  -- `ρ ∘ subst X = ev` (both send `x` to `x`)
  have hsub : ∀ g, ρ (subst fa.X g) = R.ev g := by
    have := lvl0_hom_ext (ρ.comp (substHom fa.X hXd)) R.ev (by
      rw [RingHom.comp_apply, substHom_apply, subst_x fa.X hXd, hX])
    intro g; exact congrArg (fun φ => φ g) this
  rw [← hcoord, evalCoord, map_list_sum, List.map_map, Factor.coordAt]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [hsub, hW]

/-- **S8 (v2, review M-1: ADR 0028 X-S9's form; the meaning reads the run's certificate).** If an
answer of the run holds in `R`, then for some answered factor `F(x, E) = 0`, the coordinate map
exists (`∃ ρ, ρ(s) = coord(x, E)`; v3, re-review N-4), and `E` is that factor's **run**
certificate's value along it: a `ρ`-free reading, never another branch's. -/
theorem holds_reads (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (R : G0FRealization inp C L)
    (h : (runG0F prod inp).Holds R) :
    ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      (∃ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal) ∧
      ∀ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal →
        R.srcVal = certVal C ρ p.2.1 := by
  have hs := runG0F_sound prod inp R
  rw [he] at hs
  obtain ⟨p, hp, hE, ρ₀, hX, hW, hV⟩ := hs
  have hcF := runG0F_cert_factor prod inp he p hp
  have h0 := rho_s_coord R hcF ρ₀ R.srcVal hX hW
  refine ⟨p, hp, hE, ⟨ρ₀, h0⟩, fun ρ hρ => ?_⟩
  rw [lvl0_hom_ext ρ ρ₀ (by rw [hρ, h0])]
  exact hV

/-- **S8b (v2, review M-1: ADR 0028 X-S10's form; the `∀ ρ` half).** For an answer of the run, in
every realization, some answered factor has `F(x, E) = 0`, and **every** `ρ` with the source
equation reads `E` as its certificate's value. -/
theorem holds_forall (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (R : G0FRealization inp C L) :
    ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      ∀ ρ : Lvl 0 →+* L, ρ p.1.X = R.ev (Lvl.x 0) → ρ p.1.W = R.srcVal →
        R.srcVal = certVal C ρ p.2.1 := by
  have hs := runG0F_sound prod inp R
  rw [he] at hs
  obtain ⟨p, hp, hE, ρ₀, hX, hW, hV⟩ := hs
  refine ⟨p, hp, hE, fun ρ hρX hρW => ?_⟩
  have hcF := runG0F_cert_factor prod inp he p hp
  have := (paramF_pins hcF R R.srcVal hE).unique ⟨hρX, hρW⟩ ⟨hX, hW⟩
  rw [this]; exact hV

end Run

end Risch.G0F
