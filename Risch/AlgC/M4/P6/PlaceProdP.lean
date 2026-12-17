import Risch.AlgC.M4.P6.BranchH
import Risch.AlgC.M4.P6.RamPlace
import Risch.GC.K.Series

/-!
# ADR 0062 P6 (§2.27.26, A): the computable place producer of `supportP`

One producer for unramified and ramified places of P (`BranchH`): at a residue point `(α, η)` over `K[z]/(μ)` with
multiplicity `e`,
- `a10 = [t] F(α + t, η)` (`= F_x(α, η)`) and `a0e = [tᵉ] F(α, η + t)` (the `e`-th Taylor coefficient in `y`);
- `e = 1`: `x = α + t`, `y = η + w₀t + …` with `w₀ = −a10/a01`;
- `e ≥ 2`: `x = α + c·tᵉ` with `c = −a0e/a10`, `y = η + t + …`;
- `liftYs`: the coefficients from `t²` on, by the linear recurrence `Y_L = −[t^{L+e−1}] F(x, Y mod t^L)·dinv`,
  with `dinv = (e·a0e·w₀^{e−1})⁻¹ mod μ`.

Every quantity is read off `PlaceWK.G` of a prefix witness (`coefF`), so its value is `zapprox_G`'s (`ev_coefF`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

section Defs

variable {K : Type} [Field K] [DecidableEq K]

/-- `a⁻¹` mod `μ` (`0` when not invertible). -/
def invModK (μ a : Poly K) : Poly K :=
  let r := CPolynomial.normXgcd (a % μ) μ
  if r.1 == 1 then r.2.1 % μ else 0

/-- A prefix witness: `PlaceWK.G` reads only `μ`, `α`, `e`, `c`, `ys`. -/
def preW (μ α c : Poly K) (e : ℕ) (ys : List (Poly K)) : PlaceWK K Unit :=
  { πIrr := (), μ := μ, μIrr := (), α := α, e := e, c := c, cinv := 0, ys := ys, M := 0, z0 := 0, dinv := 0,
    unif := [], resgen := [] }

/-- `[tʲ] F(α + c·tᵉ, Σ ysᵢ tⁱ)` mod `μ`. -/
def coefF (C : Curve K) (μ α c : Poly K) (e : ℕ) (ys : List (Poly K)) (j : ℕ) : Poly K :=
  nred μ (lget (zget ((preW μ α c e ys).G C (j + 1)) 0) j)

/-- The coefficient lift: `k` more coefficients by `Y_L = −[t^{L+e−1}] F(x, Y mod t^L)·dinv`. -/
def liftYs (C : Curve K) (μ α c dinv : Poly K) (e : ℕ) : ℕ → List (Poly K) → List (Poly K)
  | 0, ys => ys
  | k + 1, ys => liftYs C μ α c dinv e k (ys ++ [nred μ (-(coefF C μ α c e ys (ys.length + e - 1)) * dinv)])

/-- `F_x(α, η) = [t] F(α + t, η)`. -/
def a10P (C : Curve K) (μ α η : Poly K) : Poly K := coefF C μ α 1 1 [η] 1

/-- `[tᵉ] F(α, η + t)`, the `e`-th Taylor coefficient of `F(α, ·)` at `η`. -/
def a0eP (C : Curve K) (μ α η : Poly K) (e : ℕ) : Poly K := coefF C μ α 0 1 [η, 1] e

/-- The branch constants `(c, w₀)`. -/
def cwP (C : Curve K) (μ α η : Poly K) (e : ℕ) : Poly K × Poly K :=
  if e = 1 then (1, nred μ (-(a10P C μ α η) * invModK μ (a0eP C μ α η 1)))
  else (nred μ (-(a0eP C μ α η e) * invModK μ (a10P C μ α η)), 1)

/-- `(e·a0e·w₀^{e−1})⁻¹ mod μ`. -/
def dinvP (C : Curve K) (μ α η : Poly K) (e : ℕ) : Poly K :=
  invModK μ (nred μ (pCK (e : K) * a0eP C μ α η e * (cwP C μ α η e).2 ^ (e - 1)))

/-- The precision: at least `N`, and at least `e + 1` (so `≥ 2` and `≥ e`). -/
def precP (e N : ℕ) : ℕ := max N (e + 1)

/-- The coefficients `Y₀ … Y_L` (`L = precP e N`). -/
def ysP (C : Curve K) (μ α η : Poly K) (e N : ℕ) : List (Poly K) :=
  liftYs C μ α (cwP C μ α η e).1 (dinvP C μ α η e) e (precP e N - 1) [nred μ η, (cwP C μ α η e).2]

/-! ### ADR 0065 amendment D, G2: Horner `coefF` with the `aᵢ(x(t))` computed once (compiled code only)

`coefF` recomputes `PlaceWK.G` in every `Z`-degree for each new coefficient. `coefFH` evaluates only the `Z⁰` part,
`F(x(t), Y) = (…(Y + a_{n−1}(x))·Y + …) + a₀(x)`, by Horner in `Y`, reading the `aᵢ(x(t))` (`axsP`, computed once at
the largest truncation) as prefixes. For monic `μ` both are canonical remainders mod `μ` of the same residue, so they
agree (`coefFH_eq`); `ysPF` takes that branch only when `μ` is monic, and is `ysP`'s body otherwise. -/

/-- `[tʲ] F(x(t), Y)` mod `μ` by Horner in `Y`, `axs` holding the `aᵢ(x(t))`. -/
def coefFH (C : Curve K) (μ : Poly K) (axs : List (List (Poly K))) (ys : List (Poly K)) (j : ℕ) : Poly K :=
  let T := j + 1
  let Y := (List.range T).map (lget ys)
  let acc := (List.range C.n).reverse.foldl (fun acc i =>
    sadd T (smul' μ T acc Y) ((axs.getD i []).take T)) [1]
  nred μ (lget acc j)

/-- `liftYs` with `coefFH`. -/
def liftYsH (C : Curve K) (μ dinv : Poly K) (e : ℕ) (axs : List (List (Poly K))) :
    ℕ → List (Poly K) → List (Poly K)
  | 0, ys => ys
  | k + 1, ys => liftYsH C μ dinv e axs k (ys ++ [nred μ (-(coefFH C μ axs ys (ys.length + e - 1)) * dinv)])

/-- The `aᵢ(x(t))`, `i < n`, truncated at `T`. -/
def axsP (C : Curve K) (μ α c : Poly K) (e T : ℕ) : List (List (Poly K)) :=
  (List.range C.n).map fun i => sevalQ μ T (C.low.getD i 0) ((preW μ α c e []).xs T)

/-- `ysP` through `liftYsH`. -/
def ysPH (C : Curve K) (μ α η : Poly K) (e N : ℕ) : List (Poly K) :=
  let cw := cwP C μ α η e
  liftYsH C μ (dinvP C μ α η e) e (axsP C μ α cw.1 e (precP e N + e + 1)) (precP e N - 1) [nred μ η, cw.2]

/-- `ysPH` when `μ` is monic, `ysP`'s body otherwise. -/
def ysPF (C : Curve K) (μ α η : Poly K) (e N : ℕ) : List (Poly K) :=
  if μ.leadingCoeff = 1 then ysPH C μ α η e N
  else liftYs C μ α (cwP C μ α η e).1 (dinvP C μ α η e) e (precP e N - 1) [nred μ η, (cwP C μ α η e).2]

/-- Canonical remainders: for monic `μ`, `nred μ` is determined by the residue. -/
lemma nred_eq_of_ev {μ : Poly K} (hμ : (tp μ).Monic) {a b : Poly K} (h : Risch.GC.K.ev μ a = Risch.GC.K.ev μ b) :
    nred μ a = nred μ b := by
  apply CPolynomial.toPoly_injective
  rw [nred, nred, toPoly_mod_monic hμ, toPoly_mod_monic hμ]
  rw [Risch.GC.K.ev_apply, Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_mk] at h
  rw [Polynomial.mod_def, Polynomial.mod_def, hμ.leadingCoeff, inv_one, Polynomial.C_1, mul_one]
  exact Polynomial.modByMonic_eq_of_dvd_sub hμ h

lemma lget_takeH {l : List (Poly K)} {L i : ℕ} (hi : i < L) : lget (l.take L) i = lget l i := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_take, hi]

/-- Horner's fold from `S`: `S·Xⁿ + Σ_{i<n} cᵢ Xⁱ`. -/
lemma horner_fold_init {R : Type*} [CommRing R] (c : ℕ → R) (X : R) (n : ℕ) (S : R) :
    ((List.range n).reverse.foldl (fun s i => s * X + c i) S) = S * X ^ n + ∑ i ∈ Finset.range n, c i * X ^ i := by
  induction n generalizing S with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, Finset.sum_range_succ]
    ring

/-- `x(t) = α + c·tᵉ` and `Y(t) = Σ ysᵢ tⁱ` over `K[z]/(μ)`. -/
noncomputable abbrev xSer (μ α c : Poly K) (e : ℕ) : PowerSeries (Risch.GC.K.Kμ μ) :=
  PowerSeries.C (Risch.GC.K.ev μ α) + PowerSeries.C (Risch.GC.K.ev μ c) * PowerSeries.X ^ e
noncomputable abbrev ySer (μ : Poly K) (ys : List (Poly K)) : PowerSeries (Risch.GC.K.Kμ μ) :=
  PowerSeries.mk fun k => Risch.GC.K.ev μ (lget ys k)

/-- `coefF`'s residue: the `tʲ` coefficient of `Σ_{i ≤ n} aᵢ(x(t))·Y(t)ⁱ`. -/
lemma ev_coefF_AF {μ : Poly K} (hμ : (tp μ).Monic) (C : Curve K) (α c : Poly K) (e : ℕ) (ys : List (Poly K))
    (j : ℕ) :
    Risch.GC.K.ev μ (coefF C μ α c e ys j) = PowerSeries.coeff j (∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (xSer μ α c e) (tp (Risch.GC.K.coefA C i)) * ySer μ ys ^ i) := by
  unfold coefF
  rw [Risch.GC.K.ev_nred hμ]
  refine (Risch.GC.K.zapprox_G C (preW μ α c e ys) hμ (j + 1) 0 j (by omega)).trans ?_
  congr 1
  rw [Polynomial.coeff_zero_eq_eval_zero, Risch.GC.K.fPS, list_sum_range, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Risch.GC.K.yZ]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero]
  rfl

/-- The Horner fold approximates the same fold in `K⟦t⟧`. -/
lemma approx_hornerY {μ : Poly K} (hμ : (tp μ).Monic) {T : ℕ} {Y : List (Poly K)} {Ys : PowerSeries (Risch.GC.K.Kμ μ)}
    (hY : Risch.GC.K.Approx μ T Y Ys) (g : ℕ → List (Poly K)) (G : ℕ → PowerSeries (Risch.GC.K.Kμ μ)) (l : List ℕ)
    (hg : ∀ i ∈ l, Risch.GC.K.Approx μ T (g i) (G i)) {A : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)}
    (hA : Risch.GC.K.Approx μ T A S) :
    Risch.GC.K.Approx μ T (l.foldl (fun acc i => sadd T (smul' μ T acc Y) (g i)) A) (l.foldl (fun s i => s * Ys + G i) S) := by
  induction l generalizing A S with
  | nil => exact hA
  | cons i l ih =>
    exact ih (fun k hk => hg k (List.mem_cons_of_mem _ hk))
      (Risch.GC.K.approx_sadd le_rfl (Risch.GC.K.approx_smul' hμ le_rfl hA hY) (hg i (List.mem_cons_self ..)))

lemma approx_one {μ : Poly K} (T : ℕ) : Risch.GC.K.Approx μ T [1] 1 := by
  intro k _
  rcases k with _ | k
  · simp [lget]
  · simp [lget]

/-- **G2's key step:** for monic `μ` and `j < Tmax`, `coefFH` with the cached `aᵢ(x(t))` is `coefF`. -/
lemma coefFH_eq {μ : Poly K} (hμ : (tp μ).Monic) (C : Curve K) (α c : Poly K) (e Tmax : ℕ) (ys : List (Poly K))
    (j : ℕ) (hj : j + 1 ≤ Tmax) :
    coefFH C μ (axsP C μ α c e Tmax) ys j = coefF C μ α c e ys j := by
  have hx : Risch.GC.K.Approx μ (j + 1) ((preW μ α c e []).xs Tmax) (xSer μ α c e) :=
    Risch.GC.K.approx_mono hj (Risch.GC.K.approx_xs (preW μ α c e []) Tmax)
  have hY : Risch.GC.K.Approx μ (j + 1) ((List.range (j + 1)).map (lget ys)) (ySer μ ys) := by
    intro k hk
    rw [Risch.GC.K.lget_map_range _ hk, PowerSeries.coeff_mk]
  have hg : ∀ i ∈ (List.range C.n).reverse, Risch.GC.K.Approx μ (j + 1) (((axsP C μ α c e Tmax).getD i []).take (j + 1))
      (Polynomial.aeval (xSer μ α c e) (tp (Risch.GC.K.coefA C i))) := by
    intro i hi
    rw [List.mem_reverse, List.mem_range] at hi
    have hA : Risch.GC.K.coefA C i = C.low.getD i 0 := by rw [Risch.GC.K.coefA, if_neg (by omega)]
    rw [hA, axsP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    intro k hk
    rw [lget_takeH hk]
    exact Risch.GC.K.approx_sevalQ hμ hj _ hx k hk
  have h := approx_hornerY hμ hY _ _ _ hg (approx_one (j + 1))
  rw [horner_fold_init (fun i => Polynomial.aeval (xSer μ α c e) (tp (Risch.GC.K.coefA C i))) (ySer μ ys) C.n 1,
    one_mul] at h
  unfold coefFH
  refine nred_eq_of_ev hμ ?_
  rw [h j (by omega)]
  have h2 := ev_coefF_AF hμ C α c e ys j
  unfold coefF at h2
  rw [Risch.GC.K.ev_nred hμ] at h2
  rw [h2, Finset.sum_range_succ, Risch.GC.K.coefA, if_pos rfl, CPolynomial.toPoly_one, map_one, one_mul, add_comm]

/-- `liftYsH` is `liftYs` while the truncation `Tmax` covers every coefficient it reads. -/
lemma liftYsH_eq {μ : Poly K} (hμ : (tp μ).Monic) (C : Curve K) (α c dinv : Poly K) (e Tmax : ℕ) :
    ∀ (k : ℕ) (ys : List (Poly K)), 1 ≤ ys.length → ys.length + k + e ≤ Tmax →
      liftYsH C μ dinv e (axsP C μ α c e Tmax) k ys = liftYs C μ α c dinv e k ys := by
  intro k
  induction k with
  | zero => intro ys _ _; rfl
  | succ k ih =>
    intro ys h1 h2
    simp only [liftYsH, liftYs]
    rw [coefFH_eq hμ C α c e Tmax ys _ (by omega)]
    exact ih _ (by simp) (by simp; omega)

/-- **G2:** `ysP = ysPF` (compiled code only). -/
@[csimp] theorem ysP_eq_ysPF : @ysP = @ysPF := by
  funext K _ _ C μ α η e N
  unfold ysPF ysPH
  split_ifs with h
  · have hμ : (tp μ).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, h]
    exact (liftYsH_eq hμ C α _ _ e _ _ _ (by simp) (by simp [precP]; omega)).symm
  · rfl

/-- **The place witness** at `(α, η)` over `K[z]/(μ)` with multiplicity `e`, at precision `≥ N`, uniformizer and
residue generator coordinates `u`, `r`. -/
def placeP {W : Type} (S : IrrCertSystem K W) (C : Curve K) (π μ α η : Poly K) (e N : ℕ) (u r : List (Poly K)) :
    PlaceWK K W :=
  let ys := ysP C μ α η e N
  let L := precP e N
  { πIrr := S.produce π, μ := μ, μIrr := S.produce μ, α := α, e := e, c := (cwP C μ α η e).1,
    cinv := invModK μ (cwP C μ α η e).1, ys := ys.take L, M := L + e - 1, z0 := lget ys L,
    dinv := dinvP C μ α η e, unif := u, resgen := r }

end Defs

section Values

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `F` over the residue field `K[z]/(μ)`. -/
noncomputable abbrev Fμ (C : Curve K) (μ : Poly K) [Fact (Irreducible (tp μ))] : (Kμ μ)[X][X] := C.toPoly.map (mapRingHom (algebraMap K (Kμ μ)))

lemma ev_self' (μ : Poly K) : ev μ μ = 0 := by rw [Risch.GC.K.ev_apply]; exact AdjoinRoot.mk_self

/-- **`invModK` inverts** in `K[z]/(μ)`. -/
lemma ev_invModK {μ : Poly K} (hμ : (tp μ).Monic) (hirr : Irreducible (tp μ)) {a : Poly K} (ha : ev μ a ≠ 0) :
    ev μ (invModK μ a) * ev μ a = 1 := by
  classical
  have hamod : ev μ (a % μ) = ev μ a := ev_nred hμ a
  unfold invModK
  generalize hbdef : a % μ = b at hamod ⊢
  have hb := CPolynomial.normXgcd_bezout b μ 0
  simp only [CPolynomial.Bezout] at hb
  have hg := CPolynomial.normXgcd_fst_toPoly b μ
  generalize CPolynomial.normXgcd b μ 0 = r at hb hg ⊢
  have hr1 : r.1 = 1 := by
    apply CPolynomial.toPoly_injective
    rw [hg, CPolynomial.toPoly_one]
    have hGμ : EuclideanDomain.gcd (tp b) (tp μ) ∣ tp μ := EuclideanDomain.gcd_dvd_right _ _
    rcases hirr.dvd_iff.1 hGμ with hu | hass
    · exact normalize_eq_one.2 hu
    · exfalso
      have h1 : tp μ ∣ tp b := hass.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      apply ha
      rw [← hamod, Risch.GC.K.ev_apply]
      exact AdjoinRoot.mk_eq_zero.2 h1
  dsimp only
  rw [hr1, beq_self_eq_true, if_pos rfl]
  erw [ev_nred hμ]
  rw [← hamod]
  have h := congrArg (ev μ) hb
  rw [hr1, map_one, map_add, map_mul, map_mul, ev_self', mul_zero, add_zero] at h
  exact h.symm

/-- **`coefF`'s value**: the `tʲ` coefficient of `F(α + c·tᵉ, Σ ysᵢ tⁱ)` over `K[z]/(μ)`. -/
lemma ev_coefF {μ : Poly K} [Fact (Irreducible (tp μ))] (hμ : (tp μ).Monic) (C : Curve K) (α c : Poly K) (e : ℕ) (ys : List (Poly K))
    (j : ℕ) :
    ev μ (coefF C μ α c e ys j) = PowerSeries.coeff j (evalSerL (Fμ C μ)
      (PowerSeries.C (ev μ α) + PowerSeries.C (ev μ c) * PowerSeries.X ^ e)
      (PowerSeries.mk fun k => ev μ (lget ys k))) := by
  unfold coefF
  rw [ev_nred hμ]
  have h := zapprox_G C (preW μ α c e ys) hμ (j + 1) 0 j (by omega)
  refine h.trans ?_
  have h2 : (Risch.GC.K.fPS C (preW μ α c e ys)).coeff 0 = evalSerL (Fμ C μ)
      (PowerSeries.C (ev μ α) + PowerSeries.C (ev μ c) * PowerSeries.X ^ e)
      (PowerSeries.mk fun k => ev μ (lget ys k)) := by
    rw [evalSerL_toPoly_map, Polynomial.coeff_zero_eq_eval_zero, Risch.GC.K.fPS, list_sum_range,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Risch.GC.K.yZ]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero]
    rfl
  exact congrArg (PowerSeries.coeff j) h2

/-- The series of a list whose entries agree with `Y` below its length. -/
lemma mk_ev_eq_trunc {μ : Poly K} [Fact (Irreducible (tp μ))] (Y : PowerSeries (Kμ μ)) (ys : List (Poly K))
    (hys : ∀ i < ys.length, ev μ (lget ys i) = PowerSeries.coeff i Y) :
    (PowerSeries.mk fun k => ev μ (lget ys k)) = (PowerSeries.trunc ys.length Y : PowerSeries (Kμ μ)) := by
  ext k
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hk
  · exact hys k hk
  · rw [Risch.GC.K.lget_eq_zero (by omega), map_zero]

lemma lget_append_lt {l : List (Poly K)} {v : Poly K} {i : ℕ} (hi : i < l.length) : lget (l ++ [v]) i = lget l i := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma lget_append_eq (l : List (Poly K)) (v : Poly K) : lget (l ++ [v]) l.length = v := by
  simp [lget, List.getD_eq_getElem?_getD]

/-- **The lift computes the branch's coefficients**, given the recurrence (`branchH`) and `ev dinv · d = 1`. -/
lemma liftYs_spec {μ : Poly K} [Fact (Irreducible (tp μ))] (hμ : (tp μ).Monic) (C : Curve K) (α c dinv : Poly K) (e : ℕ)
    (Y : PowerSeries (Kμ μ)) (d : Kμ μ) (hd : ev μ dinv * d = 1)
    (hrec : ∀ L, 2 ≤ L → PowerSeries.coeff L Y * d = -PowerSeries.coeff (L + e - 1) (evalSerL (Fμ C μ)
      (PowerSeries.C (ev μ α) + PowerSeries.C (ev μ c) * PowerSeries.X ^ e) (PowerSeries.trunc L Y : PowerSeries (Kμ μ)))) :
    ∀ (k : ℕ) (ys : List (Poly K)), 2 ≤ ys.length → (∀ i < ys.length, ev μ (lget ys i) = PowerSeries.coeff i Y) →
      (liftYs C μ α c dinv e k ys).length = ys.length + k ∧
      ∀ i < ys.length + k, ev μ (lget (liftYs C μ α c dinv e k ys) i) = PowerSeries.coeff i Y := by
  intro k
  induction k with
  | zero => intro ys _ hys; exact ⟨rfl, hys⟩
  | succ k ih =>
    intro ys hlen hys
    set v := nred μ (-(coefF C μ α c e ys (ys.length + e - 1)) * dinv) with hv
    have hv' : ev μ v = PowerSeries.coeff ys.length Y := by
      rw [hv, ev_nred hμ, map_mul, map_neg, ev_coefF hμ, mk_ev_eq_trunc Y ys hys, ← hrec _ hlen,
        mul_assoc, mul_comm d, hd, mul_one]
    have hys' : ∀ i < (ys ++ [v]).length, ev μ (lget (ys ++ [v]) i) = PowerSeries.coeff i Y := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i ys.length with h | h
      · rw [lget_append_lt h]; exact hys i h
      · obtain rfl : i = ys.length := by omega
        rw [lget_append_eq]; exact hv'
    obtain ⟨h1, h2⟩ := ih (ys ++ [v]) (by simp; omega) hys'
    refine ⟨?_, ?_⟩
    · show (liftYs C μ α c dinv e k (ys ++ [v])).length = _
      rw [h1]; simp; omega
    · intro i hi
      show ev μ (lget (liftYs C μ α c dinv e k (ys ++ [v])) i) = _
      exact h2 i (by simp; omega)

end Values

end Risch.AlgC.M4.P6
