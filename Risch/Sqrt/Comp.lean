import Risch.Sqrt.Source
import Risch.Sqrt.Indep
import Risch.G0.Answer

/-!
# ADR 0016 S2: a component's identity (Q3)

For each certificate kind, a checked certificate makes the component `ev(c_S)·y_S` its
certificate's derivative in every realization:
- `zero`, `rat` (`S = ∅`): direct; v1's `checkTowerIntegral_sound_gen` along `ev`;
- `log`: `y_S² = ev R_S` and `y_S′ = ev(R_S′/(2R_S))·y_S`; ADR 0013's per-term identity, with the
  norm non-zero by Q1 (`y_S ∉ ev(ℚ(x))`);
- `g0`: ADR 0009's parametrization gives a ring hom `ψ : ℚ(t) → L`, `t ↦ coord(x, y_S)`, with
  `ψ X = x`, `ψ Y = y_S` (`IsParam.realize`); v1's identity along `ψ` in `Scaled L (ψ X′)`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

/-- `ev` intertwines `d/dx`. -/
lemma SqRealization.ev_deriv (g : Lvl 0) : (R.ev g)′ = R.ev (D0 g) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  rw [chain_rule0 R.ev g, R.x_deriv, mul_one]; rfl

lemma SqRealization.yS_sq (n : ℕ) : R.yS n ^ 2 = R.ev (radProd inp.P n) := by
  have h := R.yS_mul n n
  rw [Nat.and_self, Nat.xor_self, R.yS_zero, mul_one] at h
  rw [sq, h]

/-- A non-empty component's radicand is not `0`, and not a square in `ℚ(x)`. -/
lemma radProd_not_sq {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ} (hn0 : n ≠ 0)
    (hn : n < 2 ^ inp.P.length) (g : Lvl 0) : g ^ 2 ≠ radProd inp.P n := by
  intro h
  have := checkIndep_sound hi hn0 hn ℚ (a := 1) one_ne_zero (iota (C := ℚ) g)
  apply this
  rw [map_one, one_mul, ← map_pow, h]

lemma radProd_ne_zero {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ} (hn0 : n ≠ 0)
    (hn : n < 2 ^ inp.P.length) : radProd inp.P n ≠ 0 := by
  intro h; exact radProd_not_sq hi hn0 hn 0 (by rw [h]; ring)

lemma SqRealization.yS_ne_zero {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) : R.yS n ≠ 0 := by
  intro h0
  apply (map_ne_zero R.ev).mpr (radProd_ne_zero hi hn0 hn)
  rw [← R.yS_sq, h0]; ring

/-- `y_S′ = ev(R′/(2R))·y_S`. -/
lemma SqRealization.yS_deriv {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) :
    (R.yS n)′ = R.ev (D0 (radProd inp.P n) / (2 * radProd inp.P n)) * R.yS n := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hy := R.yS_ne_zero hi hn0 hn
  have h2 : (2 : L) * R.yS n * (R.yS n)′ = R.ev (D0 (radProd inp.P n)) := by
    rw [← R.ev_deriv, ← R.yS_sq, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have h2' : (2 : L) ≠ 0 := two_ne_zero
  rw [map_div₀, map_mul, map_ofNat, ← h2, ← R.yS_sq]
  field_simp

/-- The norm of `a + b·y_S` vanishes only at `a = b = 0`. -/
lemma SqRealization.norm_ne_zero {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) {a b : Lvl 0} (hab : ¬ (a = 0 ∧ b = 0)) :
    (R.ev a + R.ev b * R.yS n) * (R.ev a - R.ev b * R.yS n) ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · apply hab; refine ⟨?_, hb⟩
    rw [hb, map_zero, zero_mul, add_zero, sub_zero, mul_self_eq_zero] at h
    exact (map_eq_zero R.ev).mp h
  · have hbe : R.ev b ≠ 0 := (map_ne_zero R.ev).mpr hb
    apply radProd_not_sq hi hn0 hn (a / b)
    apply R.ev.injective
    rw [map_pow, map_div₀, ← R.yS_sq]
    field_simp
    linear_combination h

/-- The paired log's odd part on `y_S`. -/
lemma SqRealization.logDeriv_pair {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) (l : LogTerm) :
    Differential.logDeriv (R.ev l.a + R.ev l.b * R.yS n) -
      Differential.logDeriv (R.ev l.a - R.ev l.b * R.yS n) =
      R.ev (logOdd (radProd inp.P n) l) * R.yS n := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  by_cases hab : l.a = 0 ∧ l.b = 0
  · obtain ⟨ha, hb⟩ := hab
    simp [logOdd, ha, hb, Differential.logDeriv]
  · have hN := R.norm_ne_zero hi hn0 hn hab
    have hu : R.ev l.a + R.ev l.b * R.yS n ≠ 0 := left_ne_zero_of_mul hN
    have hs : R.ev l.a - R.ev l.b * R.yS n ≠ 0 := right_ne_zero_of_mul hN
    have hP := radProd_ne_zero hi hn0 hn
    have hy := R.yS_ne_zero hi hn0 hn
    have hy' := R.yS_deriv hi hn0 hn
    have ha := R.ev_deriv l.a
    have hb := R.ev_deriv l.b
    have hNe : R.ev (l.a ^ 2 - l.b ^ 2 * radProd inp.P n) ≠ 0 := by
      rw [map_sub, map_mul, map_pow, map_pow, ← R.yS_sq]; intro h0; apply hN; linear_combination h0
    unfold Differential.logDeriv
    rw [div_sub_div _ _ hu hs, div_eq_iff (mul_ne_zero hu hs)]
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, smul_eq_mul, ha, hb, hy',
      logOdd]
    simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_ofNat] at hNe ⊢
    rw [← R.yS_sq] at hNe ⊢
    field_simp
    ring

lemma SqRealization.logVal_sum {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) (logs : List LogTerm) :
    (logs.map fun l => ((l.c : ℚ) : L) *
      (Differential.logDeriv (R.ev l.a + R.ev l.b * R.yS n) -
        Differential.logDeriv (R.ev l.a - R.ev l.b * R.yS n))).sum =
      R.ev ((logs.map fun l => (l.c : Lvl 0) * logOdd (radProd inp.P n) l).sum) * R.yS n := by
  induction logs with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, map_add, add_mul, map_mul, map_ratCast]
    rw [R.logDeriv_pair hi hn0 hn l, ih]
    ring

/-- The `log` case: `c_S·y_S = (w·y_S)′ + Σ c·((log u)′ − (log σu)′)`. -/
lemma SqRealization.log_identity {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) {w : Lvl 0} {logs : List LogTerm}
    (hl : checkLog (compHyp inp n) ⟨0, 0, w, logs⟩ = true) :
    R.ev (mqGet inp.comps n) * R.yS n = R.compVal n (.log w logs) := by
  simp only [checkLog, compHyp] at hl
  have hl' := of_decide_eq_true hl
  simp only [SqRealization.compVal]
  rw [R.logVal_sum hi hn0 hn, hl', Derivation.leibniz, smul_eq_mul, smul_eq_mul, R.ev_deriv,
    R.yS_deriv hi hn0 hn]
  simp only [map_add, map_mul, map_div₀, map_ofNat]
  ring

/-- The `rat` case (`S = ∅`): v1's identity along `ev`. -/
lemma SqRealization.rat_identity {v : Lvl 0} {logs : List (ℚ × Lvl 0)} {roots : List (RootSumX 0)}
    (hc : checkTowerIntegral Tower.base (mqGet inp.comps 0) ⟨v, logs, roots⟩ = true) :
    R.ev (mqGet inp.comps 0) * R.yS 0 = R.compVal 0 (.rat v logs roots) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  rw [R.yS_zero, mul_one]
  have key := checkTowerIntegral_sound_gen Tower.base ⟨v, logs, roots⟩ hc R.ev
    (fun a => (R.ev_deriv a).symm) R.const (C := C)
  simp only [SqRealization.compVal, certVal]
  convert key using 3

/-- The `g0` case: ADR 0009's parametrization of `y_S² = R_S` and v1's identity in `t`. -/
lemma SqRealization.g0_identity {n : ℕ} {X Y : Lvl 0} {coord : List (Lvl 0)} {v : Lvl 0}
    {logs : List (ℚ × Lvl 0)} {roots : List (RootSumX 0)}
    (hp : checkParam (compG0 inp n coord) ⟨X, Y⟩ = true)
    (ht : checkTowerIntegral Tower.base (subst X (mqGet inp.comps n) * Y * D0 X) ⟨v, logs, roots⟩
      = true) :
    R.ev (mqGet inp.comps n) * R.yS n = R.compVal n (.g0 X Y coord v logs roots) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  obtain ⟨hu, hP⟩ := checkParam_isParam hp
  change IsParam 2 (toR0 (radProd inp.P n)) (coord.map toR0) (toR0 X) (toR0 Y) hu at hP
  obtain ⟨-, -, -, hdeg⟩ := checkParam_iff.mp hp
  have hX1 : 1 ≤ degX X := by simp only [compG0] at hdeg; omega
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have he : ∀ g, e g = toR0 g := fun _ => rfl
  let ev' : RatFunc ℚ →+* L := R.ev.comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toR0 g) = R.ev g := fun g => by simp [ev', ← he]
  have hy : R.yS n ^ 2 = ev' (toR0 (radProd inp.P n)) := by rw [hev']; exact R.yS_sq n
  -- the hom ψ' : ℚ(t) → L through the parametrization
  let _ := Fact.mk hP.irreducible
  have hyev : (Polynomial.X ^ 2 - Polynomial.C (toR0 (radProd inp.P n)) : (RatFunc ℚ)[X]).eval₂ ev'
      (R.yS n) = 0 := by simp [hy]
  let χ := AdjoinRoot.lift ev' (R.yS n) hyev
  let ψ' : RatFunc ℚ →+* L := χ.comp hP.equiv.symm.toRingHom
  have hψX : ψ' RatFunc.X = coordVal ev' (coord.map toR0) (R.yS n) := by
    show χ (hP.equiv.symm RatFunc.X) = _
    rw [(RingEquiv.symm_apply_eq _).mpr hP.equiv_coord.symm, coordVal_map, AdjoinRoot.lift_root]
    congr 1
    ext z; simp [χ]
  have hC : ∀ c, ev' (RatFunc.C c) = ψ' (RatFunc.C c) := fun q =>
    congrArg (fun F : ℚ →+* L => F q) (RingHom.ext_rat (ev'.comp RatFunc.C) (ψ'.comp RatFunc.C))
  obtain ⟨hψu, hψv⟩ := hP.realize ev' ψ' (R.yS n) hC hy hψX
  let ψ : Lvl 0 →+* L := ψ'.comp toR0
  have hψ : ∀ g, ψ g = ψ' (toR0 g) := fun _ => rfl
  have hψXp : ψ X = R.ev (Lvl.x 0) := by rw [hψ, hψu, ← toR0_x, hev']
  have hψY : ψ Y = R.yS n := by rw [hψ, hψv]
  -- ψ(subst X g) = ev g
  have hsub : ∀ g, ψ (subst X g) = R.ev g := by
    intro g
    rw [hψ, toR0_subst X g hX1, ← hev' g]
    have hext : ψ'.comp (substRF (toR0 X) (not_const_of_degX X hX1) : RatFunc ℚ →+* RatFunc ℚ)
        = ev' := by
      apply ringHom_ext_RF
      · intro c
        rw [RingHom.comp_apply, RingHom.coe_coe, substRF_C]
        exact (hC c).symm
      · rw [RingHom.comp_apply, RingHom.coe_coe, substRF_X, hψu]
    exact congrArg (fun F : RatFunc ℚ →+* L => F (toR0 g)) hext
  -- t′ · ψ(X′) = 1
  set w := ψ (D0 X)
  have hxd0 := R.x_deriv
  rw [← hψXp, chain_rule0 ψ X] at hxd0
  have hxd : w * (ψ (Lvl.x 0))′ = 1 := hxd0
  have hw : w ≠ 0 := left_ne_zero_of_mul_eq_one hxd
  -- v1's identity along ψ in `Scaled L w`
  have : CharZero (Scaled L w) := (Scaled.ringEquiv w).toRingHom.charZero
  let ψS : Lvl 0 →+* Scaled L w := (Scaled.toS w).comp ψ
  have hψS : ∀ a, ψS (Tower.base.D a) = (ψS a)′ := by
    intro a
    apply Scaled.val_injective
    simp only [ψS, RingHom.comp_apply, Scaled.toS_apply, Scaled.val_deriv]
    show ψ (Tower.base.D a) = w * (ψ a)′
    rw [chain_rule0 ψ a, show w * (ψ (Tower.base.D a) * (ψ (Lvl.x 0))′) =
      ψ (Tower.base.D a) * (w * (ψ (Lvl.x 0))′) by ring, hxd, mul_one]
  have key := checkTowerIntegral_sound_gen Tower.base ⟨v, logs, roots⟩ ht ψS hψS
    (Scaled.const_of w R.const) (C := C)
  have hpoly : ∀ (p : Polynomial (Lvl 0)) (a : L),
      (p.map ψS).eval (Scaled.of a : Scaled L w) = Scaled.of ((p.map ψ).eval a) := by
    intro p a
    show (p.map ((Scaled.toS w).comp ψ)).eval (Scaled.toS w a) = _
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hls : ∀ l : List (Scaled L w), l.sum.val = (l.map Scaled.val).sum := fun l =>
    map_list_sum (Scaled.ringEquiv w) l
  have hfs : ∀ (s : Finset C) (f : C → Scaled L w), (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val :=
    fun s f => map_sum (Scaled.ringEquiv w) f s
  have hm : ∀ a b : Scaled L w, (a * b).val = a.val * b.val := fun _ _ => rfl
  have hq : ∀ q : ℚ, ((q : Scaled L w)).val = (q : L) := fun q => map_ratCast (Scaled.ringEquiv w) q
  have h3 : ∀ a : L, (Differential.logDeriv (Scaled.of a : Scaled L w)).val =
      w * Differential.logDeriv a := fun a => by rw [Scaled.logDeriv_of]
  have h4 : ∀ α : C, (algebraMap C (Scaled L w) α) = Scaled.of (algebraMap C L α) := fun _ => rfl
  have ekey := congrArg Scaled.val key
  simp only [ψS, RingHom.comp_apply, Scaled.toS_apply, Scaled.val_add, Scaled.val_deriv, hls,
    hfs, List.map_map, Function.comp_def, hm, hq, h3, h4, hpoly] at ekey
  -- the left side: ψ(c(X)·Y·X′) = ev(c)·y_S·w
  rw [map_mul, map_mul, hsub, hψY] at ekey
  -- `evalAt t` is ψ
  set t : L := (coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum with ht_def
  have htψ : ψ (Lvl.x 0) = t := by
    rw [hψ, toR0_x, hψX, coordVal_toR0]
    simp only [hev']
    exact ht_def.symm
  have hφ : ∀ (p : ℚ[X]), ψ' (algebraMap ℚ[X] (RatFunc ℚ) p) =
      p.eval₂ ((algebraMap C L).comp (algebraMap ℚ C)) t := by
    intro p
    conv_lhs => rw [← Polynomial.eval₂_C_X (p := p)]
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, RatFunc.algebraMap_X]
    rw [show ψ' RatFunc.X = t by rw [← htψ, hψ, toR0_x]]
    congr 1
    exact RingHom.ext_rat _ _
  have hev : ∀ g, evalAt C t g = ψ g := by
    intro g
    rw [hψ, toR0_eq, map_div₀, hφ, hφ, evalAt, CompPoly.CPolynomial.eval₂_toPoly,
      CompPoly.CPolynomial.eval₂_toPoly]
  simp only [SqRealization.compVal, certValAt]
  rw [← ht_def]
  simp only [hev]
  apply mul_left_cancel₀ hw
  rw [show w * (R.ev (mqGet inp.comps n) * R.yS n) = R.ev (mqGet inp.comps n) * R.yS n * w by ring,
    ekey]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum, map_ratCast]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · refine List.map_congr_left fun rs _ => Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    ring

/-- **Q3 (a component's identity)** (ADR 0016, signed off). With independence and a checked component
certificate, the component is its certificate's derivative, in every realization. -/
theorem checkComp_identity {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    {n : ℕ} (hn : n < 2 ^ inp.P.length) {cc : CompCert} (hc : checkComp inp n cc = true)
    (R : SqRealization inp C L) :
    R.ev (mqGet inp.comps n) * R.yS n = R.compVal n cc := by
  cases cc with
  | zero =>
    simp only [checkComp, decide_eq_true_eq] at hc
    simp [hc, SqRealization.compVal]
  | rat v logs roots =>
    simp only [checkComp, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact R.rat_identity hc
  | log w logs =>
    simp only [checkComp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact R.log_identity hi hc.1 hn hc.2
  | g0 X Y coord v logs roots =>
    simp only [checkComp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨h0, -⟩, hp⟩, ht⟩ := hc
    exact R.g0_identity hp ht

end Risch.Sqrt
