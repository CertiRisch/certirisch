import Risch.P11b.Spec.CoreSome
import Risch.P11b.Spec.ExpLevel

/-!
# P11b: the exp front end answers (toward S2)

* `expND_isSome`: ParamRdeNormalDenominator's `h` is never `0`.
* `sdStage_isSome`, `bdStage_isSome`: an `OracleCorrectAll` oracle's `yes` passes `yesOkX`, on a
  regular tower (where `η₀` is not a radical log-derivative).
* `expFront_back`: the exp front end is sound backward (`CoreBack`): with `y = p/H`,
  `A·Dp + B·p = dₙh²tᴺ⁺ˢ·(Dy + f·y)` and `Gsᵢ = dₙh²tᴺ⁺ˢ·gᵢ` (the forward computation of
  `expFront_spec`, read backward), for any `h ≠ 0` and any `n_s ≤ 0`.
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- `monicP` of a nonzero polynomial is nonzero. -/
theorem monicP_ne_zero {K : Type} [Field K] [DecidableEq K] {p : Poly K} (hp : p ≠ 0) :
    monicP p ≠ 0 := by
  intro h0
  have h1 := pm_monicP (RingHom.id K) p hp
  rw [h0, pm_zero] at h1
  have hP : pm (RingHom.id K) p ≠ 0 := fun h => hp ((pm_eq_zero_iff _ _).mp h)
  have hlc : p.leadingCoeff ≠ 0 := by
    have h := leadingCoeff_pm (RingHom.id K) p
    rw [RingHom.id_apply] at h
    rw [← h]; exact leadingCoeff_ne_zero.mpr hP
  exact mul_ne_zero hP (C_ne_zero.mpr (inv_ne_zero (by simpa using hlc))) h1.symm

/-- **ParamRdeNormalDenominator answers**: `h ≠ 0`. -/
theorem expND_isSome {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    ∃ F, expND T' b0 f g = some F := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  set fr := (ofL f).1
  set gr : Fin m → RatFn (Lvl n) := fun i => (ofL (g i)).1
  set e := lcmL fun i => (gr i).den
  have he0 : e ≠ 0 := lcmL_ne_zero gr
  obtain ⟨-, hXE⟩ := pm_split_X (RingHom.id (Lvl n)) e he0
  obtain ⟨-, hXD⟩ := pm_split_X (RingHom.id (Lvl n)) fr.den fr.den_ne_zero
  have hdn0 : CPolynomial.divR fr.den (CPolynomial.X ^ ordX fr.den) ≠ 0 := fun h0 =>
    hXD (by rw [h0, pm_zero]; exact dvd_zero X)
  have hen0 : CPolynomial.divR e (CPolynomial.X ^ ordX e) ≠ 0 := fun h0 =>
    hXE (by rw [h0, pm_zero]; exact dvd_zero X)
  obtain ⟨hx0, -⟩ := pm_hExec (RingHom.id (Lvl n)) _ _ hdn0 hen0
  unfold expND
  dsimp only
  split_ifs with h0
  · exact absurd h0 (monicP_ne_zero hx0)
  · exact ⟨_, rfl⟩

/-- An `OracleCorrectAll` `yes` passes `yesOkX` (for `η₀ = Dt/t` on a regular tower). -/
theorem yesOk_of_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (α : Lvl n) (s : ℤ) (z : Lvl n)
    (h : orc T' (T'.D b0) α = .yes s z) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    yesOkX (T'.D b0) α (.yes s z) = true := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have H := hc T' (IsRegularTower.of_snoc hreg) (T'.D b0) α hη
  dsimp only at H
  rw [h] at H
  exact decide_eq_true H

/-- **ParamRdeSpecialDenomExp's oracle step answers.** -/
theorem sdStage_isSome (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ} (F : ExpND n m) :
    ∃ r, sdStage orc T' b0 F = some r := by
  unfold sdStage
  split
  · rename_i α _
    split
    · rename_i s z hyes
      simp only [yesOk_of_correct T' b0 orc hc hreg α s z hyes, ↓reduceIte]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **ParamRdeBoundDegreeExp's oracle step answers.** -/
theorem bdStage_isSome (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ} (E : ExpBD n m) :
    ∃ r, bdStage orc T' b0 E = some r := by
  unfold bdStage
  split
  · rename_i α _
    split
    · rename_i s z hyes
      simp only [yesOk_of_correct T' b0 orc hc hreg α s z hyes, ↓reduceIte]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

section Back

variable {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : Lvl n →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

set_option maxHeartbeats 1600000 in
/-- **The exp front end is sound backward** (`CoreBack`; p.219, p.221, p.229 read backward). -/
theorem expFront_back (hD : letI : Differential (Lvl n) := ⟨T'.D⟩; ∀ x, φ x′ = (φ x)′)
    (orc : ElemOracleFam) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m)
    (hF : expND T' b0 f g = some F) {nS : ℤ} {qs₁ : List (PLDQ (T'.snoc (.exp b0)))}
    (hsd : sdStage orc T' b0 F = some (nS, qs₁)) (N' : ℕ) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    CoreBack φ (Kind.exp.tp (T'.D b0)) (ofL f) (fun i => ofL (g i))
      ⟨(expBD T' b0 F nS).A, (expBD T' b0 F nS).B, (expBD T' b0 F nS).Gs,
        (expBD T' b0 F nS).H, N'⟩ := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη' : pm φ (Kind.exp.tp (T'.D b0)) = C (φ (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  intro c p hsol
  obtain ⟨hc, heq⟩ := hsol
  simp only [hη'] at heq ⊢
  obtain ⟨hD0, -, hh0, -, hfsplit⟩ := expND_facts T' b0 φ f g F hF
  obtain ⟨hnS, hn0⟩ := sdStage_le T' b0 orc F hsd
  obtain ⟨-, -, -, -, haF, hbF, hGF⟩ := expND_eq_some T' b0 f g F hF
  obtain ⟨hA, hB, hGs, hH, -⟩ := expBD_fields T' b0 F nS
  set E := expBD T' b0 F nS
  set N : ℕ := (max 0 (-(F.nb.getD 0))).toNat with hN
  set s : ℕ := (-nS).toNat with hs
  have hsS : ((N : ℤ) - nS).toNat = N + s := by omega
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hXs : φk (X ^ s) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hh0' : φk (pm φ F.h) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  set q : RatFunc k := φk p / φk (X ^ s) with hqdef
  -- `b·tᴺ` is `mulXz bnum (N − kf)` (as in `expFront_spec`)
  have hcond : ((N : ℤ) - F.kf) < 0 → F.bnum ≠ 0 → (-((N : ℤ) - F.kf)).toNat ≤ ordX F.bnum := by
    intro _ hb
    have : F.nb = some ((ordX F.bnum : ℤ) - F.kf) := by
      unfold ExpND.nb ordNum; simp [hb]
    rw [hN, this] at *
    simp only [Option.getD_some] at *
    omega
  have hmul := pm_mulXz (k := k) φ (p := F.bnum) (e := (N : ℤ) - F.kf) hcond
  have hbX : φk (pm φ F.bnum) / φk (X ^ F.kf) * φk (X ^ N) =
      φk (pm φ (mulXz F.bnum ((N : ℤ) - F.kf))) := by
    have hXk : φk (X ^ F.kf) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
    rcases le_or_gt F.kf N with hle | hlt
    · rw [show (-((N : ℤ) - F.kf)).toNat = 0 by omega, pow_zero, map_one, mul_one,
        show ((N : ℤ) - F.kf).toNat = N - F.kf by omega] at hmul
      have hXN : (X : k[X]) ^ N = X ^ F.kf * X ^ (N - F.kf) := by
        rw [← pow_add]; congr 1; omega
      rw [hmul, hXN, map_mul]
      field_simp
    · rw [show ((N : ℤ) - F.kf).toNat = 0 by omega, pow_zero, map_one, mul_one,
        show (-((N : ℤ) - F.kf)).toNat = F.kf - N by omega] at hmul
      have hXk' : (X : k[X]) ^ F.kf = X ^ N * X ^ (F.kf - N) := by
        rw [← pow_add]; congr 1; omega
      rw [← hmul, hXk', map_mul]
      have hXN : φk (X ^ N) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      have hXr : φk (X ^ (F.kf - N)) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
      field_simp
  have hDq : (Δ (C (φ (T'.D b0)) * X)) q =
      φk (Differential.implicitDeriv (C (φ (T'.D b0)) * X) p - C (φ (T'.D b0) * s) * p) /
        φk (X ^ s) := by
    rw [hqdef, map_pow, monomialDerivation_div_X_pow]
  have hnSs : (nS : k) = -(s : k) := by
    have : nS = -(s : ℤ) := by omega
    rw [this]; push_cast; ring
  -- the identity `A·Dp + B·p = (a·Dq + b·q)·tᴺ⁺ˢ`
  have hid : φk (pm φ E.A) * (Δ (C (φ (T'.D b0)) * X)) (φk p) + φk (pm φ E.B) * φk p =
      (φk (pm φ F.a) * (Δ (C (φ (T'.D b0)) * X)) q +
        (φk (pm φ F.bnum) / φk (X ^ F.kf)) * q) * φk (X ^ (N + s)) := by
    rw [hDq, monomialDerivation_algebraMap_eq_implicitDeriv, hA, hB,
      pm_mul, pm_add, pm_mul, pm_mul, pm_C, pm_pow, pm_X, map_add, ← hbX, hqdef, haF]
    simp only [map_mul, map_sub, map_pow, map_neg, map_natCast, map_intCast, hnSs,
      RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, pm_mul]
    have hXs' : φk X ^ s ≠ 0 := pow_ne_zero _ hX
    field_simp
    ring
  have hRHS : ∀ i, rm φ (E.Gs i) = rm φ (F.G i) * φk (X ^ (N + s)) := by
    intro i
    rw [hGs i, rm_eq, rm_eq, pm_mul, pm_pow, pm_X, hsS, map_mul]
    ring
  -- the equation for `q`
  have hqeq : φk (pm φ F.a) * (Δ (C (φ (T'.D b0)) * X)) q +
      (φk (pm φ F.bnum) / φk (X ^ F.kf)) * q =
      ∑ i, algebraMap k (RatFunc k) (c i) * rm φ (F.G i) := by
    have hXNs : φk (X ^ (N + s)) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
    apply mul_right_cancel₀ hXNs
    rw [← hid, heq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hRHS, mul_assoc]
  -- the normal denominator, backward
  set y := φk p / φk (pm φ E.H) with hydef
  have hyq : y * φk (pm φ F.h) = q := by
    rw [hydef, hqdef, hH, pm_mul, pm_pow, pm_X, map_mul]
    field_simp
  have hpmη : pm φ (CPolynomial.C (T'.D b0) * CPolynomial.X) = C (φ (T'.D b0)) * X := by
    rw [pm_mul, pm_C, pm_X]
  have hb : φk (pm φ F.dn * pm φ F.h) * psiF φ (ofL f) -
      φk (pm φ F.dn * Differential.implicitDeriv (C (φ (T'.D b0)) * X) (pm φ F.h)) =
      φk (pm φ F.bnum) / φk (X ^ F.kf) := by
    rw [hbF, pm_sub, pm_mul, pm_mul, pm_mul, pm_pow, pm_X, pm_polyDM φ hD, hpmη, psiF_apply,
      rm_eq, hfsplit]
    have hXk' : φk X ^ F.kf ≠ 0 := pow_ne_zero _ (RatFunc.algebraMap_ne_zero X_ne_zero)
    simp only [map_mul, map_sub, map_pow]
    rw [eq_div_iff hXk']
    have hDk : φk (pm φ F.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
    field_simp
  refine (normalDenom_eq_iff (C (φ (T'.D b0)) * X) (psiF φ (ofL f))
    (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (ofL (g i))) y hD0 hh0).mpr ?_
  rw [hyq, hb, ← pm_mul, ← haF, hqeq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hGF i, rm_eq, psiF_apply, rm_eq]
  simp only [pm_mul, pm_pow, map_mul, map_pow]
  ring

end Back

end Risch.P11b
