import Risch.S2b.K1.BaseTotal
import Risch.P11b.Spec.ExpTotal
import Risch.P11b.Spec.ParamTotal

/-!
# E1b-T2: the exp front end over `K₀` answers (the port of `Risch.P11b`'s `ExpTotal`, same proofs)

* `expNDK_isSome`; `sdStageK_isSome`, `bdStageK_isSome` (a correct oracle's `yes` passes `yesOkX`);
* `expFrontK_back`: the exp front end is sound backward (`CoreBack`), for any `φ`.
-/

namespace Risch.S2b.K1

open Polynomial WithZero Risch.Rde Risch.Run Risch.Exp Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]
variable {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n)

/-- `sdStageK`'s bound is at most `n₀ ≤ 0`. -/
theorem sdStageK_le (orc : ElemOracleFamK K₀) {m : ℕ} (F : ExpNDK K₀ n m) {nS : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : sdStageK orc T' b0 F = some (nS, qs)) :
    nS ≤ F.n0 ∧ F.n0 ≤ 0 := by
  have hn0 : F.n0 ≤ 0 := by
    unfold ExpNDK.n0; dsimp only; split <;> omega
  refine ⟨?_, hn0⟩
  unfold sdStageK at h
  split at h
  · split at h
    · split_ifs at h; cases h; omega
    · cases h; omega
    · cases h; omega
  · cases h; omega

/-- **ParamRdeNormalDenominator answers**: `h ≠ 0`. -/
theorem expNDK_isSome {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) :
    ∃ F, expNDK T' b0 f g = some F := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  set fr := (ofLK f).1
  set gr : Fin m → RatFn (LvlK K₀ n) := fun i => (ofLK (g i)).1
  set e := lcmL fun i => (gr i).den
  have he0 : e ≠ 0 := lcmL_ne_zero gr
  obtain ⟨-, hXE⟩ := pm_split_X (RingHom.id (LvlK K₀ n)) e he0
  obtain ⟨-, hXD⟩ := pm_split_X (RingHom.id (LvlK K₀ n)) fr.den fr.den_ne_zero
  have hdn0 : CPolynomial.divR fr.den (CPolynomial.X ^ ordX fr.den) ≠ 0 := fun h0 =>
    hXD (by rw [h0, pm_zero]; exact dvd_zero X)
  have hen0 : CPolynomial.divR e (CPolynomial.X ^ ordX e) ≠ 0 := fun h0 =>
    hXE (by rw [h0, pm_zero]; exact dvd_zero X)
  obtain ⟨hx0, -⟩ := pm_hExecK (RingHom.id (LvlK K₀ n)) _ _ hdn0 hen0
  unfold expNDK
  dsimp only
  split_ifs with h0
  · exact absurd h0 (monicP_ne_zero hx0)
  · exact ⟨_, rfl⟩

/-- An `OracleCorrectAll` `yes` passes `yesOkX` (for `η₀ = Dt/t` on a regular tower). -/
theorem yesOk_of_correctK (orc : ElemOracleFamK K₀) (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (α : LvlK K₀ n) (s : ℤ) (z : LvlK K₀ n)
    (h : orc T' (T'.D b0) α = .yes s z) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    yesOkX (T'.D b0) α (.yes s z) = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη := not_radical_of_regular_expK T' b0 hreg
  have H := hc T' (hreg.of_snoc) (T'.D b0) α hη
  dsimp only at H
  rw [h] at H
  exact decide_eq_true H

/-- **ParamRdeSpecialDenomExp's oracle step answers.** -/
theorem sdStageK_isSome (orc : ElemOracleFamK K₀) (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) {m : ℕ} (F : ExpNDK K₀ n m) :
    ∃ r, sdStageK orc T' b0 F = some r := by
  unfold sdStageK
  split
  · rename_i α _
    split
    · rename_i s z hyes
      simp only [yesOk_of_correctK T' b0 orc hc hreg α s z hyes, ↓reduceIte]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **ParamRdeBoundDegreeExp's oracle step answers.** -/
theorem bdStageK_isSome (orc : ElemOracleFamK K₀) (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) {m : ℕ} (E : ExpBDK K₀ n m) :
    ∃ r, bdStageK orc T' b0 E = some r := by
  unfold bdStageK
  split
  · rename_i α _
    split
    · rename_i s z hyes
      simp only [yesOk_of_correctK T' b0 orc hc hreg α s z hyes, ↓reduceIte]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

section Back

variable {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : LvlK K₀ n →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

set_option maxHeartbeats 1600000 in
/-- **The exp front end is sound backward** (`CoreBack`; p.219, p.221, p.229 read backward). -/
theorem expFrontK_back (hD : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; ∀ x, φ x′ = (φ x)′)
    (orc : ElemOracleFamK K₀) {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) (F : ExpNDK K₀ n m)
    (hF : expNDK T' b0 f g = some F) {nS : ℤ} {qs₁ : List (PLDQ (T'.snoc (.exp b0)))}
    (hsd : sdStageK orc T' b0 F = some (nS, qs₁)) (N' : ℕ) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    CoreBack φ (Kind.exp.tp (T'.D b0)) (ofLK f) (fun i => ofLK (g i))
      ⟨(expBDK T' b0 F nS).A, (expBDK T' b0 F nS).B, (expBDK T' b0 F nS).Gs,
        (expBDK T' b0 F nS).H, N'⟩ := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη' : pm φ (Kind.exp.tp (T'.D b0)) = C (φ (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  intro c p hsol
  obtain ⟨hc, heq⟩ := hsol
  simp only [hη'] at heq ⊢
  obtain ⟨hD0, -, hh0, -, hfsplit⟩ := expNDK_facts T' b0 φ f g F hF
  obtain ⟨hnS, hn0⟩ := sdStageK_le T' b0 orc F hsd
  obtain ⟨-, -, -, -, haF, hbF, hGF⟩ := expNDK_eq_some T' b0 f g F hF
  obtain ⟨hA, hB, hGs, hH, -⟩ := expBDK_fields T' b0 F nS
  set E := expBDK T' b0 F nS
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
      unfold ExpNDK.nb ordNum; simp [hb]
    rw [hN, this] at *
    simp only [Option.getD_some] at *
    omega
  have hmul := pm_mulXzK (k := k) φ (p := F.bnum) (e := (N : ℤ) - F.kf) hcond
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
  have hb : φk (pm φ F.dn * pm φ F.h) * psiF φ (ofLK f) -
      φk (pm φ F.dn * Differential.implicitDeriv (C (φ (T'.D b0)) * X) (pm φ F.h)) =
      φk (pm φ F.bnum) / φk (X ^ F.kf) := by
    rw [hbF, pm_sub, pm_mul, pm_mul, pm_mul, pm_pow, pm_X, pm_polyDM φ hD, hpmη, psiF_apply,
      rm_eq, hfsplit]
    have hXk' : φk X ^ F.kf ≠ 0 := pow_ne_zero _ (RatFunc.algebraMap_ne_zero X_ne_zero)
    simp only [map_mul, map_sub, map_pow]
    rw [eq_div_iff hXk']
    have hDk : φk (pm φ F.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
    field_simp
  refine (normalDenom_eq_iff (C (φ (T'.D b0)) * X) (psiF φ (ofLK f))
    (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (ofLK (g i))) y hD0 hh0).mpr ?_
  rw [hyq, hb, ← pm_mul, ← haF, hqeq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hGF i, rm_eq, psiF_apply, rm_eq]
  simp only [pm_mul, pm_pow, map_mul, map_pow]
  ring

end Back

/-! ## The parametric drivers at a level answer -/

section Param

/-- **The exp level's front end and core answer** (`paramExpX0K`; the port of `paramExpX0_isSome`),
given a level below that answers with checked answers. The model is the level itself (`φ = id`):
no new constants by regularity (`hnc_of_regularK`). -/
theorem paramExpX0K_isSome (orc : ElemOracleFamK K₀) (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hbelow : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) :
    ∃ r, paramExpX0K orc T' b0 below f g = some r := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  obtain ⟨F, hF⟩ := expNDK_isSome T' b0 f g
  obtain ⟨⟨nS, qs₁⟩, hsd⟩ := sdStageK_isSome T' b0 orc hc hreg F
  obtain ⟨⟨nD, qs₂⟩, hbd⟩ := bdStageK_isSome T' b0 orc hc hreg (expBDK T' b0 F nS)
  let φ := RingHom.id (LvlK K₀ n)
  have hD : ∀ x, φ (T'.D x) = (φ x)′ := fun _ => rfl
  have hnc : ModelNoNewConstants (pm φ (Kind.exp.tp (T'.D b0))) := by
    rw [pm_id_eqK]
    exact hnc_of_regularK T' (.exp b0) hreg _ (fun _ => rfl)
  have hback := expFrontK_back T' b0 φ hD orc f g F hF hsd nD.toNat
  obtain ⟨hD0, -, hh0, -, -⟩ := expNDK_facts T' b0 φ f g F hF
  obtain ⟨-, -, -, -, haF, -, -⟩ := expNDK_eq_some T' b0 f g F hF
  obtain ⟨hA, -, -, hH, -⟩ := expBDK_fields T' b0 F nS
  have ha0 : (expBDK T' b0 F nS).A ≠ 0 := by
    intro h0
    have h1 := congrArg (pm φ) h0
    rw [hA, haF, pm_mul, pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero (mul_ne_zero hD0 hh0) (pow_ne_zero _ X_ne_zero) h1
  have hH0 : (expBDK T' b0 F nS).H ≠ 0 := by
    intro h0
    have h1 := congrArg (pm φ) h0
    rw [hH, pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero hh0 (pow_ne_zero _ X_ne_zero) h1
  obtain ⟨r, hr⟩ := coreG_isSome φ hD Kind.exp (T'.D b0) below hbelow hnc (ofLK f)
    (fun i => ofLK (g i)) _ hback ha0 hH0
  refine ⟨(r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.liftK (.exp b0))), ?_⟩
  unfold paramExpX0K
  rw [hF]
  dsimp only
  rw [hsd]
  dsimp only
  rw [hbd]
  dsimp only
  rw [hr]
  rfl

/-- `paramExpX0K`'s answers pass `ansCheckX` (structural; the port of `paramExpX0_ansCheck`). -/
theorem paramExpX0K_ansCheck (orc : ElemOracleFamK K₀) (below : BelowP T') {M : ℕ}
    (f : LvlK K₀ (n + 1)) (g : Fin M → LvlK K₀ (n + 1)) (a : ParamRdeAns (Frac (LvlK K₀ n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0K orc T' b0 below f g = some (a, qs)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
    ansCheckX (ofLK f) (fun i => ofLK (g i)) a = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  unfold paramExpX0K at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hre
  obtain ⟨rfl, -⟩ := hre
  exact coreG_ansCheck Kind.exp (T'.D b0) _ below (ofLK f) (fun i => ofLK (g i)) r.1 r.2 hr

/-- **The exp level answers** (`paramExpXK`, any `ops`: weak normalization, then `paramExpX0K`),
with checked answers. Of the weak normalizer only `q ≠ 0` is used. -/
theorem paramExpXK_isSome (orc : ElemOracleFamK K₀) (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (ops : Risch.S2b.ExpOps K₀ (LvlK K₀ n))
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hbelow : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
    ∃ a qs, paramExpXK orc ops T' b0 below f g = some (a, qs) ∧
      ansCheckX (ofLK f) (fun i => ofLK (g i)) a = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη := not_radical_of_regular_expK T' b0 hreg
  have hq0 : (Risch.S2b.weakNormWitK ops (T'.D b0) (ofLK f)).1 ≠ 0 :=
    weakNormWitGK_fst_ne_zero _ _ _ (fun d hd h0 => by
      have := (Risch.Exp.splitWitExp_check (T'.D b0) hη d hd).2.1
      rw [h0, CompPoly.CPolynomial.toPoly_zero] at this
      exact this (dvd_zero _)) _
  have hsolve : letI : Differential (Frac (LvlK K₀ n)) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)⟩
      ∀ (f' : Frac (LvlK K₀ n)) (M : ℕ) (g' : Fin M → Frac (LvlK K₀ n)), ∃ a qs,
        paramExpX0K orc T' b0 below (toLK f') (fun i => toLK (g' i)) = some (a, qs) ∧
          ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨⟨a, qs⟩, ha⟩ := paramExpX0K_isSome T' b0 orc hc hreg below hbelow (toLK f')
      (fun i => toLK (g' i))
    exact ⟨a, qs, ha, paramExpX0K_ansCheck T' b0 orc below _ _ a qs ha⟩
  exact viaWeak_isSome (Q := PLDQ (T'.snoc (.exp b0))) _ _ hq0
    (fun f' _ g' => paramExpX0K orc T' b0 below (toLK f') (fun i => toLK (g' i))) hsolve (ofLK f) _

/-- **LimitedIntegrateReduce answers** at an exp level (the port of `paramExpLI_isSome`, with the
level as its own model), given a level below that answers with checked answers. -/
theorem paramExpLIK_isSome (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (g : Fin m → Frac (LvlK K₀ n)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    ∃ r, paramExpLI (T'.D b0) below g = some r := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  let φ := RingHom.id (LvlK K₀ n)
  have hD : ∀ x, φ x′ = (φ x)′ := fun _ => rfl
  have hnc : ModelNoNewConstants (pm φ (Kind.exp.tp (T'.D b0))) := by
    rw [pm_id_eqK]
    exact hnc_of_regularK T' (.exp b0) hreg _ (fun _ => rfl)
  obtain ⟨hback, ha0, hH0⟩ := liFront_back φ hD (T'.D b0) g
  exact coreG_isSome φ hD Kind.exp (T'.D b0) below hb hnc 0 g _ hback ha0 hH0

end Param

/-- **A primitive level answers** (`paramPrimXK`, any `ops`; the port of `paramPrimX_isSome`), with
checked answers. Of the weak normalizer only `q ≠ 0` is used. -/
theorem paramPrimXK_isSome {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    [ToRat K] [FastResultant K] {Q : Type} {k : Type*} [Field k] [CharZero k] [Differential k]
    [DecidableEq k] (φ : K →+* k) (ops : Risch.S2b.ExpOps K₀ K) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (pm φ (Kind.prim.tp η₀)))
    (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β, ∃ r qs, li α β = some (r, qs) ∧ r ≠ .fail)
    (ld : K → Option (LogDerivAns K × List Q)) (hld : ∀ α, ld α ≠ none)
    (hldy : ∀ α z qs, ld α = some (.yes z, qs) → z ≠ 0 ∧ α = z′ / z)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) :
    letI : Differential (Frac K) := ⟨Frac.derivation (Kind.prim.tp η₀)⟩
    ∃ a qs, paramPrimXK ops η₀ li ld below f g = some (a, qs) ∧ ansCheckX f g a = true := by
  have hq0 : (Risch.S2b.weakNormWitGK ops (CPolynomial.C η₀) (splitWit (CPolynomial.C η₀)) f).1 ≠ 0 :=
    weakNormWitGK_fst_ne_zero _ _ _ (fun _ hd => hd) _
  have hsolve : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ (f' : Frac K) (M : ℕ) (g' : Fin M → Frac K), ∃ a qs,
        paramPrimX0 η₀ li ld below f' g' = some (a, qs) ∧ ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨⟨a, qs⟩, ha⟩ := paramPrimX0_isSome φ hD η₀ hnc li hli ld hld hldy below hbelow f' g'
    exact ⟨a, qs, ha, paramPrimX0_ansCheckG η₀ li ld below f' g' a qs ha⟩
  exact viaWeak_isSome (Q := Q) _ _ hq0 (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') hsolve f g

end Risch.S2b.K1
