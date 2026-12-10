import Risch.AlgC.M4.P6.RamWit
import Risch.GC.Places.Hensel

/-!
# ADR 0062 P6 (§2.27.26, A): the branch `x = a₀ + c·tᵉ`, `y = b₀ + t·W` without Puiseux

At a point `(a₀, b₀)` where `b₀` is a root of `F(a₀, ·)` of multiplicity at least `e ≥ 1`:
- `shP_eq`: `F(a₀ + c·tᵉ, b₀ + t·Z) = tᵉ·H(Z)` over `E⟦t⟧`, with `H mod t = c·g₀′(a₀) + a₀ₑ·Zᵉ`
  (`g₀ = F(·, b₀)`, `a₀ₑ` the `e`-th Taylor coefficient of `F(a₀, ·)` at `b₀`);
- **`branchH`**: a simple root `w₀` of `H mod t` lifts (Hensel in `Z`, `PowerSeries.exists_root_hensel`) to the branch
  `Y = b₀ + t·W`, with `F(x, Y) = 0`, `F_y(x, Y) = t^{e−1}·υ`, `υ(0) = e·a₀ₑ·w₀^{e−1}`, and every coefficient from
  `t²` on is fixed by the linear recurrence `Y_L·υ(0) = −[t^{L+e−1}] F(x, Y mod t^L)`.

This is the producer's mathematics (`supportP`): for `e = 1` take `c = 1`, `w₀ = −g₀′(a₀)/a₀₁`; for `e ≥ 2` take
`c = −a₀ₑ/g₀′(a₀)`, `w₀ = 1`. No `e`-th root and no series reversion is needed (§2.27.26).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC

variable {E : Type} [Field E] [CharZero E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

/-- `g(a + c·tᵉ) = tᵉ·G` with `G(0) = g′(a)·c`, when `g(a) = 0`. -/
lemma eval₂_ram_split (a c : E) {e : ℕ} (he : 1 ≤ e) (g : E[X]) (hg : g.eval a = 0) :
    ∃ G : PowerSeries E, g.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) =
      PowerSeries.X ^ e * G ∧ cc G = (derivative g).eval a * c := by
  obtain ⟨k, hk⟩ := (g.map (PowerSeries.C (R := E))).binomExpansion (PowerSeries.C a)
    (PowerSeries.C c * PowerSeries.X ^ e)
  simp only [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, hg, map_zero,
    zero_add] at hk
  refine ⟨PowerSeries.C ((derivative g).eval a * c) + k * PowerSeries.C (c ^ 2) * PowerSeries.X ^ e, ?_, ?_⟩
  · rw [hk]; simp only [map_mul, map_pow]; ring
  · rw [map_add, PowerSeries.constantCoeff_C, map_mul, map_mul, map_pow (PowerSeries.constantCoeff) PowerSeries.X,
      PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, add_zero]

lemma cc_eval₂C (g : E[X]) (x : PowerSeries E) : cc (g.eval₂ PowerSeries.C x) = g.eval (cc x) := by
  rw [Polynomial.hom_eval₂, show (PowerSeries.constantCoeff (R := E)).comp PowerSeries.C = RingHom.id E by
    ext; simp, Polynomial.eval₂_id]

lemma cc_evalP (P : (PowerSeries E)[X]) (Z : PowerSeries E) : cc (P.eval Z) = (P.map cc).eval (cc Z) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

section Shift

variable (F : E[X][X]) (a₀ b₀ c : E) (e : ℕ)

/-- `x(t) = a₀ + c·tᵉ`. -/
noncomputable abbrev xRam : PowerSeries E := PowerSeries.C a₀ + PowerSeries.C c * PowerSeries.X ^ e

/-- `Z ↦ F(x(t), b₀ + t·Z)` over `E⟦t⟧`. -/
noncomputable def shP : (PowerSeries E)[X] :=
  (F.map (eval₂RingHom PowerSeries.C (xRam a₀ c e))).comp
    (Polynomial.C (PowerSeries.C b₀) + Polynomial.C PowerSeries.X * X)

lemma shP_eval (Z : PowerSeries E) :
    (shP F a₀ b₀ c e).eval Z = evalSerL F (xRam a₀ c e) (PowerSeries.C b₀ + PowerSeries.X * Z) := by
  rw [shP, eval_comp, evalSerL]; simp

/-- `F`'s `j`-th Hasse derivative in `y`, at `y = b₀`: a polynomial in `x`. -/
noncomputable def gH (j : ℕ) : E[X] := (hasseDeriv j F).eval (Polynomial.C b₀)

lemma shP_coeff (j : ℕ) :
    (shP F a₀ b₀ c e).coeff j = (gH F b₀ j).eval₂ PowerSeries.C (xRam a₀ c e) * PowerSeries.X ^ j := by
  have h : shP F a₀ b₀ c e = (taylor (PowerSeries.C b₀) (F.map (eval₂RingHom PowerSeries.C (xRam a₀ c e)))).comp
      (Polynomial.C PowerSeries.X * X) := by
    rw [shP, taylor_apply, comp_assoc]
    congr 1
    simp [add_comm]
  rw [h, comp_C_mul_X_coeff, taylor_coeff, hasseDeriv_map, eval_map, gH]
  congr 1
  rw [show (PowerSeries.C b₀ : PowerSeries E) = eval₂RingHom PowerSeries.C (xRam a₀ c e) (Polynomial.C b₀) by
    simp, eval₂_at_apply]
  rfl

lemma gH_eval (j : ℕ) : (gH F b₀ j).eval a₀ = (taylor b₀ (F.map (evalRingHom a₀))).coeff j := by
  rw [taylor_coeff, hasseDeriv_map, map_evalRingHom_eval, gH]

/-- `H mod t`'s value: the `t^e` coefficient of `F(x, b₀ + tZ)`'s `Zʲ` coefficient. -/
lemma coeff_e_shP (he : 1 ≤ e) (hm : ∀ j < e, (taylor b₀ (F.map (evalRingHom a₀))).coeff j = 0) (j : ℕ) :
    PowerSeries.coeff e ((shP F a₀ b₀ c e).coeff j) =
      if j = 0 then c * (derivative (gH F b₀ 0)).eval a₀
      else if j = e then (taylor b₀ (F.map (evalRingHom a₀))).coeff e else 0 := by
  rw [shP_coeff, PowerSeries.coeff_mul_X_pow']
  rcases Nat.lt_trichotomy j e with hj | rfl | hj
  · rw [if_pos hj.le]
    have hg : (gH F b₀ j).eval a₀ = 0 := by rw [gH_eval]; exact hm j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨G, hG, hG0⟩ := eval₂_ram_split a₀ c he _ hg
      rw [if_pos rfl, Nat.sub_zero, xRam, hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, mul_comm]
    · rw [if_neg (by omega), if_neg (by omega)]
      have hd : (X - Polynomial.C a₀) ∣ gH F b₀ j := dvd_iff_isRoot.2 hg
      obtain ⟨q, hq⟩ := hd
      have : PowerSeries.X ^ e ∣ (gH F b₀ j).eval₂ PowerSeries.C (xRam a₀ c e) := by
        rw [hq, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, xRam, add_sub_cancel_left]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact PowerSeries.X_pow_dvd_iff.1 this _ (by omega)
  · rw [if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_eval₂C,
      if_neg (by omega), if_pos rfl, gH_eval]
    simp [zero_pow (show j ≠ 0 by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **`F(x, b₀ + tZ) = tᵉ·H(Z)`**, with `H mod t = c·g₀′(a₀) + a₀ₑ·Zᵉ`. -/
theorem shP_eq (he : 1 ≤ e) (hm : ∀ j < e, (taylor b₀ (F.map (evalRingHom a₀))).coeff j = 0) :
    ∃ H : (PowerSeries E)[X], shP F a₀ b₀ c e = Polynomial.C (PowerSeries.X ^ e) * H ∧
      H.map cc = Polynomial.C (c * (derivative (gH F b₀ 0)).eval a₀) +
        Polynomial.C ((taylor b₀ (F.map (evalRingHom a₀))).coeff e) * X ^ e := by
  have hdvd : Polynomial.C (PowerSeries.X ^ e) ∣ shP F a₀ b₀ c e := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm'
    rw [shP_coeff, PowerSeries.coeff_mul_X_pow']
    split_ifs with hjm
    · have hj : j < e := by omega
      have hg : (gH F b₀ j).eval a₀ = 0 := by rw [gH_eval]; exact hm j hj
      have hd : (X - Polynomial.C a₀) ∣ gH F b₀ j := dvd_iff_isRoot.2 hg
      obtain ⟨q, hq⟩ := hd
      have : PowerSeries.X ^ e ∣ (gH F b₀ j).eval₂ PowerSeries.C (xRam a₀ c e) := by
        rw [hq, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, xRam, add_sub_cancel_left]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact PowerSeries.X_pow_dvd_iff.1 this _ (by omega)
    · rfl
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨H, hH, ?_⟩
  ext j : 1
  rw [Polynomial.coeff_map]
  have h1 : PowerSeries.coeff e ((shP F a₀ b₀ c e).coeff j) = cc (H.coeff j) := by
    rw [hH, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [← h1, coeff_e_shP F a₀ b₀ c e he hm j, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  split_ifs <;> first | omega | simp

end Shift

section Branch

variable (F : E[X][X]) (a₀ b₀ c : E) (e : ℕ)

lemma trunc_succ_eq (W : PowerSeries E) (k : ℕ) :
    ((PowerSeries.trunc (k + 1) (PowerSeries.C b₀ + PowerSeries.X * W) : E[X]) : PowerSeries E) =
      PowerSeries.C b₀ + PowerSeries.X * (PowerSeries.trunc k W : PowerSeries E) := by
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  rcases m with _ | m
  · simp
  · rw [map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    split_ifs <;> first | rfl | omega

/-- **The branch, without Puiseux.** If `b₀` is a root of `F(a₀, ·)` of multiplicity at least `e ≥ 1`, and `w₀` is a
simple root of `H mod t = c·g₀′(a₀) + a₀ₑ·Zᵉ`, then `Y = b₀ + t·W` (Hensel) satisfies `F(a₀ + c·tᵉ, Y) = 0`,
`F_y(x, Y) = t^{e−1}·υ` with `υ(0) = e·a₀ₑ·w₀^{e−1}`, and from `t²` on its coefficients satisfy the recurrence
`Y_L·υ(0) = −[t^{L+e−1}] F(x, Y mod t^L)`. -/
theorem branchH (he : 1 ≤ e) (hm : ∀ j < e, (taylor b₀ (F.map (evalRingHom a₀))).coeff j = 0) (w₀ : E)
    (h0 : c * (derivative (gH F b₀ 0)).eval a₀ + (taylor b₀ (F.map (evalRingHom a₀))).coeff e * w₀ ^ e = 0)
    (h1 : (e : E) * (taylor b₀ (F.map (evalRingHom a₀))).coeff e * w₀ ^ (e - 1) ≠ 0) :
    ∃ Y υ : PowerSeries E, cc Y = b₀ ∧ PowerSeries.coeff 1 Y = w₀ ∧
      evalSerL F (xRam a₀ c e) Y = 0 ∧
      evalSerL (derivative F) (xRam a₀ c e) Y = PowerSeries.X ^ (e - 1) * υ ∧
      cc υ = (e : E) * (taylor b₀ (F.map (evalRingHom a₀))).coeff e * w₀ ^ (e - 1) ∧
      ∀ L, 2 ≤ L → PowerSeries.coeff L Y * cc υ =
        -PowerSeries.coeff (L + e - 1) (evalSerL F (xRam a₀ c e) (PowerSeries.trunc L Y : PowerSeries E)) := by
  set a0e := (taylor b₀ (F.map (evalRingHom a₀))).coeff e with ha0e
  set a10 := (derivative (gH F b₀ 0)).eval a₀ with ha10
  obtain ⟨H, hH, hHbar⟩ := shP_eq F a₀ b₀ c e he hm
  have hd : derivative (H.map cc) = Polynomial.C (a0e * e) * X ^ (e - 1) := by
    rw [hHbar, derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_X_pow, ← mul_assoc,
      ← Polynomial.C_mul]
  have hdw : (derivative (H.map cc)).eval w₀ = (e : E) * a0e * w₀ ^ (e - 1) := by
    rw [hd, eval_mul, eval_C, eval_pow, eval_X]; ring
  obtain ⟨W, hW, hW0⟩ := PowerSeries.exists_root_hensel H w₀
    (by rw [hHbar]; simp only [eval_add, eval_C, eval_mul, eval_pow, eval_X]; exact h0)
    (by rw [hdw]; exact h1)
  set Y := PowerSeries.C b₀ + PowerSeries.X * W with hY
  set υ := (derivative H).eval W with hυ
  have hυ0 : cc υ = (e : E) * a0e * w₀ ^ (e - 1) := by
    rw [hυ, cc_evalP, ← Polynomial.derivative_map, hW0, hdw]
  have hF0 : evalSerL F (xRam a₀ c e) Y = 0 := by
    rw [← shP_eval, hH, eval_mul, eval_C, hW.eq_zero, mul_zero]
  have hFy : evalSerL (derivative F) (xRam a₀ c e) Y = PowerSeries.X ^ (e - 1) * υ := by
    have hder : (derivative (shP F a₀ b₀ c e)).eval W =
        PowerSeries.X * evalSerL (derivative F) (xRam a₀ c e) Y := by
      rw [shP, derivative_comp, eval_mul, derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_X,
        mul_one, eval_C, eval_comp, Polynomial.derivative_map, evalSerL]
      simp [hY]
    have h2 : (derivative (shP F a₀ b₀ c e)).eval W = PowerSeries.X ^ e * υ := by
      rw [hH, derivative_C_mul, eval_mul, eval_C]
    rw [hder, show (PowerSeries.X : PowerSeries E) ^ e = PowerSeries.X * PowerSeries.X ^ (e - 1) by
      rw [← pow_succ']; congr 1; omega, mul_assoc] at h2
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h2
  refine ⟨Y, υ, by simp [hY], by rw [hY, map_add, PowerSeries.coeff_C, if_neg one_ne_zero, zero_add,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hW0],
    hF0, hFy, hυ0, ?_⟩
  intro L hL
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set V : PowerSeries E := (PowerSeries.trunc k W : PowerSeries E) with hV
  rw [hY, trunc_succ_eq, ← shP_eval, hH, eval_mul, eval_C, show k + 1 + e - 1 = e + k by omega,
    PowerSeries.coeff_X_pow_mul', if_pos (by omega), show e + k - e = k by omega,
    show k + 1 = k + 1 from rfl, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add,
    PowerSeries.coeff_succ_X_mul]
  -- the Taylor step at `V`
  obtain ⟨q, hq⟩ := H.binomExpansion V (W - V)
  rw [add_sub_cancel, hW.eq_zero, hV, trunc_add_tail] at hq
  set tl := PowerSeries.mk fun m => PowerSeries.coeff (m + k) W with htl
  have hc := congrArg (PowerSeries.coeff k) hq
  have hsq : PowerSeries.coeff k (q * (PowerSeries.X ^ k * tl) ^ 2) = 0 := by
    rw [show q * (PowerSeries.X ^ k * tl) ^ 2 = PowerSeries.X ^ (k * 2) * (q * tl ^ 2) by ring,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hlin : PowerSeries.coeff k ((derivative H).eval (PowerSeries.trunc k W : PowerSeries E) *
      (PowerSeries.X ^ k * tl)) = cc ((derivative H).eval (PowerSeries.trunc k W : PowerSeries E)) * cc tl := by
    rw [show (derivative H).eval (PowerSeries.trunc k W : PowerSeries E) * (PowerSeries.X ^ k * tl) =
      PowerSeries.X ^ k * ((derivative H).eval (PowerSeries.trunc k W : PowerSeries E) * tl) by ring,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul]
  rw [map_zero, map_add, map_add, hsq, add_zero, hlin, ← hV] at hc
  have hVc : cc V = w₀ := by
    rw [hV, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      if_pos (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hW0]
  have htl0 : cc tl = PowerSeries.coeff k W := by
    rw [htl, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
  rw [cc_evalP, ← Polynomial.derivative_map, hVc, hdw, htl0] at hc
  rw [hυ0]
  linear_combination -hc

end Branch

end Risch.AlgC.M4.P6
