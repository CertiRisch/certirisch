import Risch.GC.C4.Lift
import Risch.GC.K.Series
import Risch.GC.K.Expansion
import Risch.GC.Irreducible

/-!
# class C speed-up D1 (made for the old ℚ run, removed in ADR 0065 §28.59) (the lead, 2026-12-21): the Newton step reads only `G`'s `Z⁰` row

`liftW1` (C6c-2-D6c, `Risch/GC/C4/Lift.lean`) builds the bivariate series `G(t, Z) = f(x(t), Y(t) + t^N Z)` to
`Z`-degree `n`, then reads one coefficient of its `Z⁰` row. That row is `f(x(t), Y(t))` mod `t^T`: `gRow0` computes it
alone, by Horner in `y` over truncated series. `liftW1F` uses it when `μ` is monic (every place passing the place
check, `checkPlaceK`'s first conjunct) and is `liftW1` otherwise, so `liftW1F = liftW1` everywhere
(`liftW1F_eq`), through the place-series bridge of `Risch/GC/K/Series.lean` (`zapprox_G`, `approx_sevalQ`) and the
uniqueness of the reduced remainder mod `μ`.

The `@[csimp]` is on `liftWN`, which `liftSuppC` calls (it is compiled in `Risch/GC/C6c/Defs.lean`, which imports
this file): compiled code only; proofs keep reading `liftW1` and `liftWN`. Generic over any field `K` (the place
types are already generic), so it carries over to the generic run unchanged.
-/

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Risch.GC.K Polynomial

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- `G`'s `Z⁰` row: `f(x(t), Y(t))` mod `t^T`, by Horner in `y` (`a_n = 1`). -/
def gRow0 (D : Curve K) (w : PlaceWK K W) (T : ℕ) : List (Poly K) :=
  let xs := w.xs T
  let yser := (List.range T).map (lget w.ys)
  (List.range (D.n + 1)).reverse.foldl (fun acc i =>
    sadd T (smul' w.μ T acc yser) (sevalQ w.μ T (Risch.GC.K.coefA D i) xs)) []

/-- One Newton step reading only `gRow0` (when `μ` is monic; otherwise `liftW1` itself). -/
def liftW1F (D : Curve K) (w : PlaceWK K W) : PlaceWK K W :=
  if w.μ.leadingCoeff = 1 then
    let w1 : PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }
    { w1 with z0 := nred w.μ (-(lget (gRow0 D w1 (w1.M + 2)) w1.M) * w.dinv) }
  else liftW1 D w

/-- `k` fast Newton steps. -/
def liftWNF (D : Curve K) : PlaceWK K W → ℕ → PlaceWK K W
  | w, 0 => w
  | w, k + 1 => liftWNF D (liftW1F D w) k

section Bridge

variable [Inhabited W]

/-- The Horner fold of `gRow0` approximates the same fold of power series. -/
lemma approx_gRow0_fold {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) {T : ℕ} (D : Curve K)
    {xs ys : List (Poly K)} {X Y : PowerSeries (Risch.GC.K.Kμ μ)} (hx : Risch.GC.K.Approx μ T xs X) (hy : Risch.GC.K.Approx μ T ys Y)
    (l : List ℕ) {A : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} (hA : Risch.GC.K.Approx μ T A S) :
    Risch.GC.K.Approx μ T (l.foldl (fun acc i => sadd T (smul' μ T acc ys) (sevalQ μ T (Risch.GC.K.coefA D i) xs)) A)
      (l.foldl (fun s i => s * Y + Polynomial.aeval X (CPolynomial.toPoly (Risch.GC.K.coefA D i))) S) := by
  induction l generalizing A S with
  | nil => exact hA
  | cons i l ih =>
    exact ih (Risch.GC.K.approx_sadd le_rfl (Risch.GC.K.approx_smul' hμ le_rfl hA hy) (Risch.GC.K.approx_sevalQ hμ le_rfl _ hx))

/-- `gRow0` approximates `f(x(t), Y(t)) = Σ aᵢ(x(t)) Y(t)ⁱ`. -/
lemma approx_gRow0 (D : Curve K) (w : PlaceWK K W) (hμ : (CPolynomial.toPoly w.μ).Monic) (T : ℕ) :
    Risch.GC.K.Approx w.μ T (gRow0 D w T) (∑ i ∈ Finset.range (D.n + 1),
      Polynomial.aeval (Risch.GC.K.xPS w) (CPolynomial.toPoly (Risch.GC.K.coefA D i)) * Risch.GC.K.yPS w ^ i) := by
  have hy : Risch.GC.K.Approx w.μ T ((List.range T).map (lget w.ys)) (Risch.GC.K.yPS w) := by
    intro k hk
    rw [Risch.GC.K.lget_map_range _ hk, Risch.GC.K.yPS, PowerSeries.coeff_mk]
  have h := approx_gRow0_fold hμ D (Risch.GC.K.approx_xs w T) hy ((List.range (D.n + 1)).reverse) (Risch.GC.K.approx_zero T)
  rw [Risch.GC.K.horner_fold (fun i => Polynomial.aeval (Risch.GC.K.xPS w) (CPolynomial.toPoly (Risch.GC.K.coefA D i))) (Risch.GC.K.yPS w)] at h
  exact h

omit [Inhabited W] in
/-- `Risch.GC.K.fPS`'s `Z⁰` coefficient is `f(x(t), Y(t))`. -/
lemma fPS_coeff_zero (D : Curve K) (w : PlaceWK K W) :
    (Risch.GC.K.fPS D w).coeff 0 = ∑ i ∈ Finset.range (D.n + 1),
      Polynomial.aeval (Risch.GC.K.xPS w) (CPolynomial.toPoly (Risch.GC.K.coefA D i)) * Risch.GC.K.yPS w ^ i := by
  have hlist : ∀ (n : ℕ) (f : ℕ → (PowerSeries (Risch.GC.K.Kμ w.μ))[X]),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  have hy0 : (Risch.GC.K.yZ w).coeff 0 = Risch.GC.K.yPS w := by simp [Risch.GC.K.yZ]
  rw [Risch.GC.K.fPS, hlist, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hy0]

end Bridge

/-- Two values with the same image in `K[z]/(μ)` have the same remainder mod a monic `μ`. -/
lemma nred_eq_of_ev_eq {μ a b : Poly K} (hμ : (CPolynomial.toPoly μ).Monic)
    (h : Risch.GC.K.ev μ a = Risch.GC.K.ev μ b) : nred μ a = nred μ b := by
  apply CPolynomial.toPoly_injective
  rw [nred, nred, toPoly_mod_monic hμ, toPoly_mod_monic hμ, ← Polynomial.modByMonic_eq_mod _ hμ,
    ← Polynomial.modByMonic_eq_mod _ hμ]
  apply Polynomial.modByMonic_eq_of_dvd_sub hμ
  rw [Risch.GC.K.ev_apply, Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_mk] at h
  exact h

/-- **D1's equality**: the fast Newton step is the original on every input. -/
theorem liftW1F_eq (D : Curve K) (w : PlaceWK K W) : liftW1F D w = liftW1 D w := by
  unfold liftW1F
  split_ifs with hlc
  · have : Inhabited W := ⟨w.πIrr⟩
    have hμ := Risch.GC.K.monic_of_lc hlc
    unfold liftW1
    dsimp only
    congr 1
    apply nred_eq_of_ev_eq hμ
    rw [map_mul, map_mul, map_neg, map_neg]
    congr 2
    have hT : w.M + 1 < w.M + 1 + 2 := by omega
    have h1 := approx_gRow0 D { w with ys := w.ys ++ [w.z0], M := w.M + 1 } hμ (w.M + 1 + 2) (w.M + 1) hT
    have h2 := Risch.GC.K.zapprox_G D { w with ys := w.ys ++ [w.z0], M := w.M + 1 } hμ (w.M + 1 + 2) 0 (w.M + 1) hT
    rw [fPS_coeff_zero] at h2
    exact h1.trans h2.symm
  · rfl

/-- **The `@[csimp]`** (compiled code only): `liftWN` runs `liftW1F`'s steps. -/
@[csimp] theorem liftWN_eq_F : @liftWN = @liftWNF := by
  funext K _ _ W D w k
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [liftWN, liftWNF, liftW1F_eq, ih]

end Risch.GC.C6c
