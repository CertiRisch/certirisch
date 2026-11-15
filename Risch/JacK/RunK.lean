import Risch.JacK.SoundK
import Risch.Jac.RunSpec

/-!
# ADR 0027 T15–T18: the torsion certificate, exclusion, the refusal, provenance

* T15 `checkKTor_principal`: `X = red(m·D)` with `deg u = 0` is `0`, so `m·D` is principal
  (`rel_cnsmul`);
* T16 `checkK_checkKTor`: T15 and T10 in a realization over `ℚ̄`;
* T17 `searchK_none_iff`: unfolding `searchK`;
* T18 `rischK_src`: unfolding `rischK`; a certificate `searchK` returns passes `checkK`, or (its `m`
  from `ordMod`, so `m ≥ 1`) the torsion check (`searchK_spec`).
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

lemma not_sq_num_den {d : ℚ} (h : ¬ IsSquare d) : ¬ (IsSquare d.num ∧ IsSquare (d.den : ℤ)) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  apply h
  have hb' : ((d.den : ℕ) : ℚ) = (b : ℚ) * b := by exact_mod_cast hb
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb'; exact d.den_nz (by exact_mod_cast hb')
  have ha' : ((d.num : ℤ) : ℚ) = (a : ℚ) * a := by exact_mod_cast ha
  refine ⟨(a : ℚ) / b, ?_⟩
  rw [← Rat.num_div_den d, ha', hb']
  field_simp

/-- `ordMod`'s answer is positive. -/
lemma ordMod_pos {p g : ℕ} [Fact (Nat.Prime p)] {Pbar : Poly (ZMod p)} {Dbar : MP (ZMod p)}
    {cap m : ℕ} (h : ordMod p g Pbar Dbar cap = some m) : 1 ≤ m := by
  have := (firstZero_spec g Pbar Dbar cap 0 m).1 h
  omega

/-- **What a step returns**: a certificate for `res` that passes `checkK`, or the torsion
certificate (passing `checkKTor` given `checkRes`). -/
lemma stepK_spec {bK : KBounds} {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)] {p : ℕ}
    [Fact (Nat.Prime p)] {c : KCert} (h : stepK bK inp res p = some c) :
    c.res = res ∧ (checkK inp c = true ∨ (checkRes inp res = true → checkKTor inp c = true)) := by
  unfold stepK at h
  obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some h
  split at hs
  · simp at hs
  · split at hs
    · simp at hs
    · next m hm =>
      dsimp only at hs
      split at hs
      · next hdeg =>
        simp only [Option.some.injEq] at hs
        subst hs
        refine ⟨rfl, Or.inr fun hr => ?_⟩
        have hd := not_sq_num_den (Fact.out : ¬ IsSquare res.d)
        simp only [checkKTor, hr, decide_eq_true_eq, Bool.true_and, Bool.and_eq_true, ordMod_pos hm,
          true_and, hd, not_false_eq_true, ↓reduceDIte]
        exact hdeg
      · obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some hs
        split at hk
        · next hc =>
          simp only [Option.some.injEq] at hk
          subst hk
          exact ⟨rfl, Or.inl hc⟩
        · simp at hk

lemma searchK_spec {bK : KBounds} {inp : HypInput} {res : TorCert} {c : KCert}
    (h : searchK bK inp res = some c) :
    c.res = res ∧ (checkK inp c = true ∨ (checkRes inp res = true → checkKTor inp c = true)) := by
  unfold searchK at h
  split at h
  · next hd =>
    have := QF.fact_not_isSquare hd
    obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
    split at hp
    · next hpr =>
      have : Fact (Nat.Prime p) := ⟨hpr⟩
      exact stepK_spec hp
    · simp at hp
  · simp at h

section Statements

open Classical

/-- **T15 (the torsion certificate).** If `checkKTor` passes, `m·D` is principal in every
realization (so the class's order divides `m`). -/
theorem checkKTor_principal {inp : HypInput} {c : KCert} (h : checkKTor inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) :
    ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkKTor, Bool.and_eq_true] at h; exact h.1.1)) R w
      ((c.m : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  have hres : checkRes inp c.res = true := by
    simp only [checkKTor, Bool.and_eq_true] at h; exact h.1.1
  set hcc := checkCurve_of_checkRes hres
  have hdeg : (XK inp c).u.natDegree = 0 := by
    simp only [checkKTor, Bool.and_eq_true] at h
    obtain ⟨-, h2⟩ := h
    split at h2
    · simpa using h2
    · simp at h2
  have hr := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hodd : Odd (pdeg inp.P) := hr.1.1.1.1.1.2
  have hD := resDiv_valid (inp := inp) (res := c.res) hodd hr.1.1.2
  have h1 : Rel hcc R σ (resDiv inp.P c.res) (resDiv inp.P c.res) 1 :=
    ⟨hD, prin_congr hcc R (by simp) (prin_zero hcc R)⟩
  obtain ⟨hXv, hX⟩ := rel_cnsmul hcc hodd R σ h1 c.m
  -- `X` has `u = 1`, so its divisor is `0`
  have hu : tp (XK inp c).u = 1 := by
    rw [valid_iff] at hXv
    exact eq_one_of_monic_natDegree_zero hXv.1 (by rw [← CPolynomial.natDegree_toPoly]; exact hdeg)
  have h0 : mpDiv σ (XK inp c) = 0 := mpDiv_of_u_one σ hu
  rw [mul_one] at hX
  change Prin hcc R ((c.m : ℤ) • mpDiv σ (resDiv inp.P c.res) - mpDiv σ (XK inp c)) at hX
  rw [h0, sub_zero] at hX
  exact hX

/-- **T16 (the torsion and non-torsion certificates exclude each other).** -/
theorem checkK_checkKTor {inp : HypInput} {c c' : KCert} (h : checkK inp c = true)
    (h' : checkKTor inp c' = true) (hres : c.res = c'.res) : False := by
  obtain ⟨res, e, m, w⟩ := c
  obtain ⟨res', e', m', w'⟩ := c'
  simp only at hres
  subst hres
  have hr : checkRes inp res = true := by simp only [checkK, Bool.and_eq_true] at h; exact h.1
  have hr' := hr
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hr'
  have := QF.fact_not_isSquare hr'.1.2
  have hm' : 1 ≤ m' := by
    simp only [checkKTor, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.1.2
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_hypRealization (checkCurve_of_checkRes hr) (AlgebraicClosure ℚ)
  let σ : QF res.d →+* AlgebraicClosure ℚ := (sigmaQF res.d (AlgebraicClosure ℚ)).toRingHom
  obtain ⟨w₀, hw₀⟩ := checkKTor_principal h' R σ
  exact checkK_infinite_order h R σ m' hm' ⟨w₀, hw₀⟩

/-- **T17 (the refusal, characterized; V13′/V14′).** With checked residue witnesses in scope,
`searchK` finds nothing iff at every prime `p ≤ maxP`, every `s ∈ sqrtsFor p inp res`, the step
finds no passing certificate. -/
theorem searchK_none_iff (bK : KBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] :
    searchK bK inp res = none ↔
      ∀ p, p ≤ bK.maxP → (hp : Nat.Prime p) →
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        stepK bK inp res p = none := by
  have hd := not_sq_num_den (Fact.out : ¬ IsSquare res.d)
  unfold searchK
  simp only [hd, not_false_eq_true, ↓reduceDIte]
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro H p hp hpr
    have h1 := H p (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hpr⟩)
    simpa only [hpr, ↓reduceDIte] using h1
  · intro H p hp
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    have hpr : Nat.Prime p := by simpa using hp2
    simp only [hpr, ↓reduceDIte]
    exact H p (by have := List.mem_range.1 hp1; omega) hpr

/-- **T18 (where the answers come from; V19′/V20′, unconditional).** `notElementaryK`, `torsionK`
and `noPrime` come after `rischJac` refused with `noCertificate`, from residue witnesses that `prodR`
produced and that passed `checkRes`, in scope, with `searchK`'s result. -/
theorem rischK_src (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds) (inp : HypInput)
    {res' : KResult K inp} (hres' : rischK prodA prodL prodK prodT prodR b bK inp = res')
    (hnot : ∀ j, res' ≠ .jac j) (hscope : ∀ r b', res' ≠ .refused r (.outOfScope b')) :
    ∃ r b' res, rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b') ∧
      prodR inp = some res ∧ checkRes inp res = true ∧ inScopeK inp = true ∧
      ((searchK bK inp res = none ∧ res' = .refused r (.noPrime b' bK)) ∨
       ∃ c, searchK bK inp res = some c ∧ c.res = res ∧
         ((checkKTor inp c = true ∧ res' = .refused r (.torsionK c.m)) ∨
          (∃ h : checkK inp c = true, res' = .notElementaryK c h))) := by
  unfold rischK at hres'
  split at hres'
  · next r b' hj =>
    split at hres'
    · exact absurd hres'.symm (hscope r b')
    · next res hR =>
      split at hres'
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        refine ⟨r, b', res, hj, hR, hc.1, hc.2, ?_⟩
        split at hres'
        · next hs => exact Or.inl ⟨hs, hres'.symm⟩
        · next c hs =>
          obtain ⟨hcr, hspec⟩ := searchK_spec hs
          refine Or.inr ⟨c, hs, hcr, ?_⟩
          split at hres'
          · next ht => exact Or.inl ⟨ht, hres'.symm⟩
          · next ht =>
            split at hres'
            · next hk => exact Or.inr ⟨hk, hres'.symm⟩
            · next hk =>
              exfalso
              rcases hspec with h1 | h1
              · exact hk h1
              · exact ht (h1 hc.1)
      · exact absurd hres'.symm (hscope r b')
  · next j _ => exact absurd hres'.symm (hnot _)

end Statements

end Risch.JacK
