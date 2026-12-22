import Risch.Monomial.Hermite
import Risch.Rational.YunComplete

/-!
# Hermite reduction in `k(t)` (ADR 0005, P4; Bronstein Thm 5.3.1, pp.138–139)

For a field `k` of characteristic 0 with a derivation and the monomial derivation
`Dt = η` of `k(t)` (`monomialDerivation η`):

* `hermite_step_eq`: one quadratic Hermite step, `A/(U·Vᵐ⁺¹) = Δ(B/Vᵐ) + (C − U·DB)/(U·Vᵐ)`
  when `B·U·DV·(−m) + C·V = A` (p.138, with `D` for `d/dt`).
* `RatFn.hermiteReduceM η f`: the executable reduction, with gcds and extended Euclid only.
  1. Yun's squarefree factorization `d = ∏ qᵢ^(i+1)` of the denominator (total by
     Phase 1's `squarefreeFactor_eq_some`).
  2. Each `qᵢ` is split into `sᵢ = gcd(qᵢ, Dqᵢ)` (special) and `nᵢ = qᵢ/sᵢ` (normal)
     (`split_spec`, Thm 3.5.1(ii), p.99).
  3. A Bézout split of `A/d` gives `r = A·b₁/∏ sᵢ^(i+1)` (reduced) and `A·b₂/∏ nᵢ^(i+1)`.
  4. Hermite steps (`hstep`, `hinner`, `hlist`) reduce the latter to `Δg + a/∏ nᵢ`.
  The polynomial part is not split off: it stays in `h` (allowed by the spec, which only
  asks for a normal denominator).
* **`RatFn.hermiteReduceM_spec`** and **`hermite_exists`**: the two statements signed off in
  ADR 0005 ("P4 design").
-/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- On polynomials, the monomial derivation of `k(t)` is `implicitDeriv`. -/
theorem monomialDerivation_ι (η p : k[X]) : (Δ η) (ι p) = ι ((𝒟 η) p) := by
  rw [monomialDerivation_algebraMap_polynomial]
  simp [Differential.implicitDeriv, smul_eq_mul]

/-- `Δ(B/Vᵐ) = DB/Vᵐ − m·B·DV/Vᵐ⁺¹`. -/
theorem monomialDerivation_div_pow (η B V : k[X]) (hV : V ≠ 0) (m : ℕ) :
    (Δ η) (ι B / ι V ^ m) =
      ι ((𝒟 η) B) / ι V ^ m - (m : RatFunc k) * ι B * ι ((𝒟 η) V) / ι V ^ (m + 1) := by
  have hv : ι V ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hV
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, monomialDerivation_ι, monomialDerivation_ι]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- **One Hermite step** (Bronstein p.138, with `D` for `d/dt`): if
`B·U·DV·(−m) + C·V = A`, then `A/(U·Vᵐ⁺¹) = Δ(B/Vᵐ) + (C − U·DB)/(U·Vᵐ)`. -/
theorem hermite_step_eq (η A B Cc U V : k[X]) (hU : U ≠ 0) (hV : V ≠ 0) (m : ℕ)
    (hB : B * U * (𝒟 η) V * (-(m : k[X])) + Cc * V = A) :
    ι A / (ι U * ι V ^ (m + 1)) =
      (Δ η) (ι B / ι V ^ m) + ι (Cc - U * (𝒟 η) B) / (ι U * ι V ^ m) := by
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have hu : ι U ≠ 0 := (map_ne_zero_iff _ inj).mpr hU
  have hv : ι V ≠ 0 := (map_ne_zero_iff _ inj).mpr hV
  have hA := congrArg ι hB
  simp only [map_add, map_mul, map_neg, map_natCast] at hA
  rw [monomialDerivation_div_pow η B V hV m, map_sub, map_mul, ← hA]
  field_simp
  ring

end Risch

/-! ## The executable reduction -/

namespace Risch.Poly

open CompPoly CPolynomial
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- `D p` on `K[t]` with `Dt = η`: the coefficients' derivatives plus `η · dp/dt`. -/
def polyDM (η p : Poly K) : Poly K :=
  CPolynomial.ofArray (p.val.map (·′)) + derivative p * η

/-- `∏ vᵉ` over a list of pairs `(v, e)`. -/
def denP (ps : List (Poly K × ℕ)) : Poly K := (ps.map fun p => p.1 ^ p.2).prod

/-- Attach exponents `i, i+1, …` to a list. -/
def withExp : ℕ → List (Poly K) → List (Poly K × ℕ)
  | _, [] => []
  | i, q :: l => (q, i) :: withExp (i + 1) l

/-- One Hermite step (Bronstein p.138) for `A/(U·Vᵐ⁺¹)`, `m ≥ 1`: `(B, A')` with
`A/(U·Vᵐ⁺¹) = Δ(B/Vᵐ) + A'/(U·Vᵐ)`. `B` is reduced mod `V`. -/
def hstep (η A U V : Poly K) (m : ℕ) : Poly K × Poly K :=
  let ab := bezout (U * polyDM η V) V
  let c : K := (-(m : K))⁻¹
  let B₀ := C c * (ab.1 * A)
  let q := B₀ / V
  let B := B₀ - q * V
  let Cc := ab.2 * A + C (-(m : K)) * q * U * polyDM η V
  (B, Cc - U * polyDM η B)

/-- `B / Vʲ` as an executable fraction (`0` if `Vʲ = 0`, which does not occur). -/
def fracPow (B V : Poly K) (j : ℕ) : RatFn K :=
  if h : V ^ j = 0 then 0 else ⟨B, V ^ j, h⟩

/-- Reduce `A/(U·Vᵐ⁺¹)` to `Δ g + A'/(U·V)`. -/
def hinner (η U V : Poly K) : ℕ → Poly K → RatFn K × Poly K
  | 0, A => (0, A)
  | m + 1, A =>
    let BA := hstep η A U V (m + 1)
    let r := hinner η U V m BA.2
    (fracPow BA.1 V (m + 1) + r.1, r.2)

/-! ### `hinner` with its Bézout pair computed once (fastpow F4; the lead, 2026-12-22)

`hstep` recomputes `bezout (U·DV) V`, which depends on `U` and `V` only, at each of `hinner`'s `m` steps.
`hinner_eq_hinnerF` (`@[csimp]`): compiled code computes it once. `hinner`'s body is unchanged. Placed before `hlist`,
`hinner`'s only caller. -/

/-- `hstep` with its Bézout pair `ab = bezout (U·DV) V` given (it depends on `U`, `V` only). -/
def hstepB (ab : Poly K × Poly K) (η A U V : Poly K) (m : ℕ) : Poly K × Poly K :=
  let c : K := (-(m : K))⁻¹
  let B₀ := C c * (ab.1 * A)
  let q := B₀ / V
  let B := B₀ - q * V
  let Cc := ab.2 * A + C (-(m : K)) * q * U * polyDM η V
  (B, Cc - U * polyDM η B)

lemma hstep_eq_hstepB (η A U V : Poly K) (m : ℕ) :
    hstep η A U V m = hstepB (bezout (U * polyDM η V) V) η A U V m := rfl

/-- `hinner` with the Bézout pair given. -/
def hinnerB (ab : Poly K × Poly K) (η U V : Poly K) : ℕ → Poly K → RatFn K × Poly K
  | 0, A => (0, A)
  | m + 1, A =>
    let BA := hstepB ab η A U V (m + 1)
    let r := hinnerB ab η U V m BA.2
    (fracPow BA.1 V (m + 1) + r.1, r.2)

/-- `hinner` with the Bézout pair computed once, not at every step. -/
def hinnerF (η U V : Poly K) (m : ℕ) (A : Poly K) : RatFn K × Poly K :=
  hinnerB (bezout (U * polyDM η V) V) η U V m A

theorem hinner_eq_hinnerB (η U V : Poly K) (m : ℕ) (A : Poly K) :
    hinner η U V m A = hinnerB (bezout (U * polyDM η V) V) η U V m A := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih => simp only [hinner, hinnerB, hstep_eq_hstepB, ih]

@[csimp] theorem hinner_eq_hinnerF : @hinner = @hinnerF := by
  funext K _ _ _ η U V m A; exact hinner_eq_hinnerB η U V m A

/-- Reduce `A/(W·∏ vᵉ)` to `Δ g + A'/(W·∏ v)`, one factor at a time. -/
def hlist (η : Poly K) : Poly K → List (Poly K × ℕ) → Poly K → RatFn K × Poly K
  | _, [], A => (0, A)
  | W, p :: ps, A =>
    let r₁ := hinner η (W * denP ps) p.1 (p.2 - 1) A
    let r₂ := hlist η (W * p.1) ps r₁.2
    (r₁.1 + r₂.1, r₂.2)

/-- The special part `gcd(q, Dq)` of a squarefree `q`. -/
def specialPart (η q : Poly K) : Poly K := gcdU q (polyDM η q)

/-- `specialPart` computes `gcdMonic` (by `gcdU_eq`; the unscaled `gcdU` is the fast one, v0.5
review M-1). -/
lemma specialPart_eq (η q : Poly K) : specialPart η q = gcdMonic q (polyDM η q) :=
  CPolynomial.gcdU_eq _ _

/-! ### Specs through `toPoly` -/

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)
local notation "τ" => CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η
local notation "Δ" η => monomialDerivation (algebraMap (Polynomial K) (RatFunc K) η)

omit [Differential K] in
/-- `toPoly` as a ring hom. -/
noncomputable def toPolyHom : Poly K →+* Polynomial K where
  toFun := CPolynomial.toPoly
  map_one' := toPoly_one
  map_mul' := toPoly_mul
  map_zero' := toPoly_zero
  map_add' := toPoly_add

omit [Differential K] in
@[simp] lemma toPolyHom_apply (p : Poly K) : toPolyHom p = CPolynomial.toPoly p := rfl

omit [Differential K] in
lemma toPoly_denP (ps : List (Poly K × ℕ)) :
    CPolynomial.toPoly (denP ps) = (ps.map fun p => CPolynomial.toPoly p.1 ^ p.2).prod := by
  rw [denP, ← toPolyHom_apply, map_list_prod, List.map_map]
  simp [Function.comp_def]

lemma toPoly_polyDM (η p : Poly K) :
    CPolynomial.toPoly (polyDM η p) = (𝒟 (CPolynomial.toPoly η)) (CPolynomial.toPoly p) := by
  have hmap : (CPolynomial.ofArray (p.val.map (·′))).toPoly =
      Differential.mapCoeffs p.toPoly := by
    ext i
    rw [Differential.coeff_mapCoeffs, ← coeff_toPoly, ← coeff_toPoly, coeff_ofArray]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases h : p.val[i]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      have : p.coeff i = 0 := by
        simp [CPolynomial.coeff, CPolynomial.Raw.coeff, Array.getD_eq_getD_getElem?, h]
      exact (Derivation.map_zero _).symm
    | some c => simp only [Option.map_some, Option.getD_some]
  rw [polyDM, toPoly_add, toPoly_mul, hmap, derivative_toPoly]
  simp [Differential.implicitDeriv, smul_eq_mul, mul_comm]

variable [CharZero K]

/-- **Spec of one step.** -/
lemma hstep_spec (η A U V : Poly K) (m : ℕ) (hm : m ≠ 0) (hU : CPolynomial.toPoly U ≠ 0)
    (hV : CPolynomial.toPoly V ≠ 0)
    (hcop : IsCoprime (CPolynomial.toPoly U * (𝒟 (CPolynomial.toPoly η)) (CPolynomial.toPoly V))
      (CPolynomial.toPoly V)) :
    ι (CPolynomial.toPoly A) / (ι (CPolynomial.toPoly U) * ι (CPolynomial.toPoly V) ^ (m + 1)) =
      (Δ (CPolynomial.toPoly η)) (ι (CPolynomial.toPoly (hstep η A U V m).1) /
        ι (CPolynomial.toPoly V) ^ m) +
      ι (CPolynomial.toPoly (hstep η A U V m).2) /
        (ι (CPolynomial.toPoly U) * ι (CPolynomial.toPoly V) ^ m) := by
  set P := (CPolynomial.toPoly : Poly K → Polynomial K)
  have hb := bezout_spec (p := U * polyDM η V) (q := V)
    (by rw [toPoly_mul, toPoly_polyDM]; exact hcop)
  rw [toPoly_mul, toPoly_polyDM] at hb
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hc : Polynomial.C (-(m : K))⁻¹ * Polynomial.C (-(m : K)) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hmK), Polynomial.C_1]
  have hmC : (-(m : Polynomial K)) = Polynomial.C (-(m : K)) := by simp
  have key := hermite_step_eq (P η) (P A) (P (hstep η A U V m).1)
    (P ((bezout (U * polyDM η V) V).2 * A + CPolynomial.C (-(m : K)) *
      ((CPolynomial.C (-(m : K))⁻¹ * ((bezout (U * polyDM η V) V).1 * A)) / V) * U *
      polyDM η V)) (P U) (P V) hU hV m (by
      simp only [hstep, P, toPoly_sub, toPoly_mul, toPoly_add, C_toPoly, toPoly_div',
        toPoly_polyDM]
      rw [hmC]
      linear_combination (P A) * hb + (P (bezout (U * polyDM η V) V).1) * (P A) * (P U) *
        ((𝒟 (P η)) (P V)) * hc)
  have h2 : P (hstep η A U V m).2 = P ((bezout (U * polyDM η V) V).2 * A +
      CPolynomial.C (-(m : K)) * ((CPolynomial.C (-(m : K))⁻¹ *
        ((bezout (U * polyDM η V) V).1 * A)) / V) * U * polyDM η V) -
      P U * (𝒟 (P η)) (P (hstep η A U V m).1) := by
    simp only [P, hstep, toPoly_sub, toPoly_mul, toPoly_polyDM]
  rw [key, h2]

omit [Differential K] [CharZero K] in
lemma toRatFunc_fracPow (B V : Poly K) (j : ℕ) (hV : CPolynomial.toPoly V ≠ 0) :
    (fracPow B V j).toRatFunc = ι (CPolynomial.toPoly B) / ι (CPolynomial.toPoly V) ^ j := by
  have h : V ^ j ≠ 0 := fun h0 => pow_ne_zero j hV (by rw [← toPoly_pow, h0, toPoly_zero])
  simp only [fracPow, h, ↓reduceDIte]
  rw [RatFn.toRatFunc_def, toPoly_pow, map_pow]

/-- `x` has a representation over the denominator `P`. -/
def HasDen (P : Polynomial K) (x : RatFunc K) : Prop := ∃ a, x = ι a / ι P

omit [DecidableEq K] [Differential K] [CharZero K] in
lemma HasDen.add {P : Polynomial K} {x y : RatFunc K} (hx : HasDen P x) (hy : HasDen P y) :
    HasDen P (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [map_add, add_div]⟩

omit [DecidableEq K] [Differential K] [CharZero K] in
lemma HasDen.of_dvd {P Q : Polynomial K} (hQ : Q ≠ 0) (hPQ : P ∣ Q) {x : RatFunc K}
    (hx : HasDen P x) : HasDen Q x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hPQ
  have hc : c ≠ 0 := right_ne_zero_of_mul hQ
  have hP : P ≠ 0 := left_ne_zero_of_mul hQ
  have inj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  refine ⟨a * c, ?_⟩
  rw [map_mul, map_mul]
  field_simp [(map_ne_zero_iff _ inj).mpr hc, (map_ne_zero_iff _ inj).mpr hP]

omit [DecidableEq K] [Differential K] [CharZero K] in
lemma HasDen.zero (P : Polynomial K) : HasDen P 0 := ⟨0, by simp⟩

/-- **Spec of the inner loop**: `A/(U·Vᵐ⁺¹) = Δg + A'/(U·V)`, `g` over `Vᵐ`. -/
lemma hinner_spec (η U V : Poly K) (hU : CPolynomial.toPoly U ≠ 0)
    (hV : CPolynomial.toPoly V ≠ 0)
    (hcop : IsCoprime (CPolynomial.toPoly U * (𝒟 (CPolynomial.toPoly η)) (CPolynomial.toPoly V))
      (CPolynomial.toPoly V)) :
    ∀ (m : ℕ) (A : Poly K),
      ι (CPolynomial.toPoly A) / (ι (CPolynomial.toPoly U) * ι (CPolynomial.toPoly V) ^ (m + 1)) =
        (Δ (CPolynomial.toPoly η)) (hinner η U V m A).1.toRatFunc +
          ι (CPolynomial.toPoly (hinner η U V m A).2) /
            (ι (CPolynomial.toPoly U) * ι (CPolynomial.toPoly V)) ∧
      HasDen (CPolynomial.toPoly V ^ m) (hinner η U V m A).1.toRatFunc
  | 0, A => by
    refine ⟨?_, ?_⟩
    · simp [hinner]
    · simpa [hinner] using HasDen.zero _
  | m + 1, A => by
    obtain ⟨ih, ihd⟩ := hinner_spec η U V hU hV hcop m (hstep η A U V (m + 1)).2
    have hs := hstep_spec η A U V (m + 1) (Nat.succ_ne_zero m) hU hV hcop
    simp only [hinner, RatFn.toRatFunc_add, map_add, toRatFunc_fracPow _ _ _ hV]
    refine ⟨?_, ?_⟩
    · rw [hs, ih]; ring
    · refine HasDen.add ⟨_, by rw [← map_pow]⟩ (ihd.of_dvd (pow_ne_zero _ hV)
        (pow_dvd_pow _ (Nat.le_succ m)))

omit [Differential K] [CharZero K] in
lemma toPoly_denP_cons (p : Poly K × ℕ) (ps : List (Poly K × ℕ)) :
    CPolynomial.toPoly (denP (p :: ps)) =
      CPolynomial.toPoly p.1 ^ p.2 * CPolynomial.toPoly (denP ps) := by
  simp [denP, toPoly_mul, toPoly_pow]

omit [Differential K] [CharZero K] in
lemma toPoly_denP_ne_zero {ps : List (Poly K × ℕ)}
    (h : ∀ p ∈ ps, CPolynomial.toPoly p.1 ≠ 0) : CPolynomial.toPoly (denP ps) ≠ 0 := by
  induction ps with
  | nil => simp [denP, toPoly_one]
  | cons p ps ih =>
    have h1 : CPolynomial.toPoly p.1 ≠ 0 := h p List.mem_cons_self
    have h2 : CPolynomial.toPoly (denP ps) ≠ 0 :=
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [toPoly_denP_cons]
    exact _root_.mul_ne_zero (pow_ne_zero p.2 h1) (by exact h2)

omit [Differential K] [CharZero K] in
lemma isCoprime_toPoly_denP {ps : List (Poly K × ℕ)} {x : Polynomial K}
    (h : ∀ p ∈ ps, IsCoprime (CPolynomial.toPoly p.1) x) :
    IsCoprime (CPolynomial.toPoly (denP ps)) x := by
  induction ps with
  | nil => simpa [denP, toPoly_one] using isCoprime_one_left
  | cons p ps ih =>
    rw [toPoly_denP_cons]
    exact IsCoprime.mul_left ((h p (by simp)).pow_left) (ih fun q hq => h q (by simp [hq]))

omit [Differential K] [CharZero K] in
lemma toPoly_prod_fst_cons (p : Poly K × ℕ) (ps : List (Poly K × ℕ)) :
    CPolynomial.toPoly ((p :: ps).map Prod.fst).prod =
      CPolynomial.toPoly p.1 * CPolynomial.toPoly (ps.map Prod.fst).prod := by
  simp [toPoly_mul]

/-- **Spec of the list loop**: `A/(W·∏ vᵉ) = Δg + A'/(W·∏ v)` for pairwise coprime normal
`v`, `e ≥ 1`, and `W ≠ 0` coprime to every `v`; `g` is over `∏ vᵉ`. -/
lemma hlist_spec (η : Poly K) : ∀ (ps : List (Poly K × ℕ)) (W A : Poly K),
    CPolynomial.toPoly W ≠ 0 →
    (∀ p ∈ ps, IsNormalPoly (CPolynomial.toPoly η) (CPolynomial.toPoly p.1) ∧ 1 ≤ p.2) →
    ps.Pairwise (fun a b => IsCoprime (CPolynomial.toPoly a.1) (CPolynomial.toPoly b.1)) →
    (∀ p ∈ ps, IsCoprime (CPolynomial.toPoly W) (CPolynomial.toPoly p.1)) →
    ι (CPolynomial.toPoly A) / (ι (CPolynomial.toPoly W) * ι (CPolynomial.toPoly (denP ps))) =
        (Δ (CPolynomial.toPoly η)) (hlist η W ps A).1.toRatFunc +
          ι (CPolynomial.toPoly (hlist η W ps A).2) /
            (ι (CPolynomial.toPoly W) * ι (CPolynomial.toPoly (ps.map Prod.fst).prod)) ∧
      HasDen (CPolynomial.toPoly (denP ps)) (hlist η W ps A).1.toRatFunc
  | [], W, A, _, _, _, _ => by
    refine ⟨?_, ?_⟩
    · simp [hlist, denP]
    · simpa [hlist] using HasDen.zero _
  | p :: ps, W, A, hW, hn, hpw, hcW => by
    have hv := (hn p (by simp)).1
    have he := (hn p (by simp)).2
    have hrest : ∀ q ∈ ps, IsNormalPoly (τ η) (τ q.1) ∧ 1 ≤ q.2 := fun q hq => hn q (by simp [hq])
    have hpw' := List.pairwise_cons.mp hpw
    have hv0 : τ p.1 ≠ 0 := hv.ne_zero
    have hR0 : τ (denP ps) ≠ 0 := toPoly_denP_ne_zero fun q hq => (hrest q hq).1.ne_zero
    have hRv : IsCoprime (τ (denP ps)) (τ p.1) :=
      isCoprime_toPoly_denP fun q hq => (hpw'.1 q hq).symm
    have hU : τ (W * denP ps) ≠ 0 := by rw [toPoly_mul]; exact _root_.mul_ne_zero hW hR0
    have hcop : IsCoprime (τ (W * denP ps) * (𝒟 (τ η)) (τ p.1)) (τ p.1) := by
      rw [toPoly_mul]
      exact IsCoprime.mul_left (IsCoprime.mul_left (hcW p (by simp)) hRv) hv.symm
    obtain ⟨hi, hid⟩ := hinner_spec η (W * denP ps) p.1 hU hv0 hcop (p.2 - 1) A
    obtain ⟨ih, ihd⟩ := hlist_spec η ps (W * p.1) (hinner η (W * denP ps) p.1 (p.2 - 1) A).2
      (by rw [toPoly_mul]; exact _root_.mul_ne_zero hW hv0) hrest hpw'.2
      (fun q hq => by rw [toPoly_mul]; exact IsCoprime.mul_left (hcW q (by simp [hq])) (hpw'.1 q hq))
    have hpe : p.2 - 1 + 1 = p.2 := Nat.sub_add_cancel he
    rw [hpe] at hi
    simp only [hlist, RatFn.toRatFunc_add, map_add]
    have hd : τ (denP (p :: ps)) = τ p.1 ^ p.2 * τ (denP ps) := toPoly_denP_cons p ps
    refine ⟨?_, ?_⟩
    · rw [hd, toPoly_prod_fst_cons]
      have e1 : ι (τ A) / (ι (τ W) * ι (τ p.1 ^ p.2 * τ (denP ps))) =
          ι (τ A) / (ι (τ (W * denP ps)) * ι (τ p.1) ^ p.2) := by
        simp only [toPoly_mul, map_mul, map_pow]; ring
      have e2 : ι (τ (hinner η (W * denP ps) p.1 (p.2 - 1) A).2) /
          (ι (τ (W * denP ps)) * ι (τ p.1)) =
          ι (τ (hinner η (W * denP ps) p.1 (p.2 - 1) A).2) /
            (ι (τ (W * p.1)) * ι (τ (denP ps))) := by
        simp only [toPoly_mul, map_mul]; ring
      rw [e1, hi, e2, ih]
      simp only [toPoly_mul, map_mul]
      ring
    · have hd0 : τ (denP (p :: ps)) ≠ 0 := by rw [hd]; exact _root_.mul_ne_zero (pow_ne_zero _ hv0) hR0
      refine HasDen.add (hid.of_dvd hd0 ?_) (ihd.of_dvd hd0 ?_)
      · rw [hd]; exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (dvd_mul_right _ _)
      · rw [hd]; exact dvd_mul_left _ _

/-! ### Exponents, the split, and the two denominators -/

omit [DecidableEq K] [Differential K] [CharZero K] in
lemma mem_withExp : ∀ {k : ℕ} {l : List (Poly K)} {p : Poly K × ℕ}, p ∈ withExp k l →
    p.1 ∈ l ∧ k ≤ p.2
  | _, [], _, h => by simp [withExp] at h
  | k, q :: l, p, h => by
    simp only [withExp, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_withExp h
      exact ⟨List.mem_cons_of_mem _ h1, by omega⟩

omit [DecidableEq K] [Differential K] [CharZero K] in
lemma pairwise_withExp {R : Poly K → Poly K → Prop} : ∀ {k : ℕ} {l : List (Poly K)},
    l.Pairwise R → (withExp k l).Pairwise fun a b => R a.1 b.1
  | _, [], _ => by simp [withExp]
  | k, q :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [withExp, List.pairwise_cons]
    exact ⟨fun a ha => h.1 _ (mem_withExp ha).1, pairwise_withExp h.2⟩

omit [Differential K] [CharZero K] in
lemma toPoly_denP_withExp : ∀ (k : ℕ) (l : List (Poly K)),
    τ (denP (withExp k l)) = (l.mapIdx fun i a => τ a ^ (i + k)).prod
  | _, [] => by simp [withExp, denP, toPoly_one]
  | k, q :: l => by
    rw [withExp, toPoly_denP_cons, toPoly_denP_withExp (k + 1) l, List.mapIdx_cons,
      List.prod_cons]
    congr 2
    · simp
    · congr 1; funext i a; congr 1; omega

omit [DecidableEq K] [Differential K] [CharZero K] in
lemma isCoprime_of_squarefree_mul {s n : Polynomial K} (h : Squarefree (s * n)) :
    IsCoprime s n := by
  have hn0 : n ≠ 0 := right_ne_zero_of_mul h.ne_zero
  exact isCoprime_of_irreducible_dvd (fun h' => hn0 h'.2) fun π hπ hπs hπn =>
    hπ.not_isUnit (h π (mul_dvd_mul hπs hπn))

omit [CharZero K] in
/-- The split of one squarefree factor: `q = s·n`, `s` special, `n` normal, coprime. -/
lemma split_spec (η q : Poly K) (hq : Squarefree (τ q)) :
    τ q = τ (specialPart η q) * τ (q / specialPart η q) ∧
      IsSpecialPoly (τ η) (τ (specialPart η q)) ∧
      IsNormalPoly (τ η) (τ (q / specialPart η q)) ∧
      IsCoprime (τ (specialPart η q)) (τ (q / specialPart η q)) := by
  have hdvd : τ (specialPart η q) ∣ τ q := specialPart_eq η q ▸ gcdMonic_dvd_left _ _
  have hsq : τ q = τ (specialPart η q) * τ (q / specialPart η q) := by
    rw [toPoly_div']
    exact (EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hq.ne_zero hdvd) hdvd).symm
  have hsD : τ (specialPart η q) ∣ (𝒟 (τ η)) (τ q) := by
    rw [← toPoly_polyDM, specialPart_eq]; exact gcdMonic_dvd_right _ _
  have hgcd : ∀ π, π ∣ τ q → π ∣ (𝒟 (τ η)) (τ q) → π ∣ τ (specialPart η q) := by
    intro π h1 h2
    rw [specialPart_eq, gcdMonic_toPoly_eq_normalize_gcd, dvd_normalize_iff, toPoly_polyDM]
    exact EuclideanDomain.dvd_gcd h1 h2
  obtain ⟨hs, hn⟩ := split_squarefree hq hsq hsD hgcd
  exact ⟨hsq, hs, hn, isCoprime_of_squarefree_mul (hsq ▸ hq)⟩

omit [Differential K] [CharZero K] in
lemma toPoly_denP_map_mul (ps : List (Poly K × ℕ)) (f g : Poly K → Poly K)
    (h : ∀ p ∈ ps, τ p.1 = τ (f p.1) * τ (g p.1)) :
    τ (denP ps) = τ (denP (ps.map fun p => (f p.1, p.2))) *
      τ (denP (ps.map fun p => (g p.1, p.2))) := by
  induction ps with
  | nil => simp [denP, toPoly_one]
  | cons p ps ih =>
    simp only [List.map_cons, toPoly_denP_cons]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq), h p List.mem_cons_self, mul_pow]
    ring

omit [CharZero K] in
lemma isSpecialPoly_denP (η : Poly K) {ps : List (Poly K × ℕ)}
    (h : ∀ p ∈ ps, IsSpecialPoly (τ η) (τ p.1)) : IsSpecialPoly (τ η) (τ (denP ps)) := by
  induction ps with
  | nil => simpa [denP, toPoly_one] using IsSpecialPoly.of_isUnit isUnit_one
  | cons p ps ih =>
    rw [toPoly_denP_cons]
    exact ((h p List.mem_cons_self).pow _).mul (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

omit [CharZero K] in
lemma isNormalPoly_prod_fst (η : Poly K) {ps : List (Poly K × ℕ)}
    (h : ∀ p ∈ ps, IsNormalPoly (τ η) (τ p.1))
    (hpw : ps.Pairwise fun a b => IsCoprime (τ a.1) (τ b.1)) :
    IsNormalPoly (τ η) (τ (ps.map Prod.fst).prod) := by
  induction ps with
  | nil => simpa [toPoly_one, IsNormalPoly] using isCoprime_one_left
  | cons p ps ih =>
    rw [List.pairwise_cons] at hpw
    rw [toPoly_prod_fst_cons]
    refine (h p List.mem_cons_self).mul (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hpw.2) ?_
    have hprod : τ (ps.map Prod.fst).prod = ((ps.map Prod.fst).map toPolyHom).prod := by
      rw [← map_list_prod]; rfl
    rw [hprod, List.map_map]
    exact Yun.isCoprime_prod_of_forall fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hpw.1 q hq

omit [Differential K] [CharZero K] in
lemma prod_fst_dvd_denP {ps : List (Poly K × ℕ)} (h : ∀ p ∈ ps, 1 ≤ p.2) :
    τ (ps.map Prod.fst).prod ∣ τ (denP ps) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [toPoly_prod_fst_cons, toPoly_denP_cons]
    exact mul_dvd_mul (dvd_pow_self _ (by have := h p List.mem_cons_self; omega))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

omit [CharZero K] in
/-- `∏ sᵉ` and `∏ nᵉ` are coprime when the `q = s·n` are squarefree and pairwise coprime. -/
lemma isCoprime_denP_split (η : Poly K) : ∀ {ps : List (Poly K × ℕ)},
    (∀ p ∈ ps, Squarefree (τ p.1)) →
    ps.Pairwise (fun a b => IsCoprime (τ a.1) (τ b.1)) →
    IsCoprime (τ (denP (ps.map fun p => (specialPart η p.1, p.2))))
      (τ (denP (ps.map fun p => (p.1 / specialPart η p.1, p.2))))
  | [], _, _ => by simpa [denP, toPoly_one] using isCoprime_one_left
  | p :: ps, hsq, hpw => by
    rw [List.pairwise_cons] at hpw
    have hp := split_spec η p.1 (hsq p List.mem_cons_self)
    have hs_dvd : τ (specialPart η p.1) ∣ τ p.1 := hp.1 ▸ dvd_mul_right _ _
    have hn_dvd : τ (p.1 / specialPart η p.1) ∣ τ p.1 := hp.1 ▸ dvd_mul_left _ _
    -- the factors of the rest
    have hrest : ∀ q ∈ ps, τ (specialPart η q.1) ∣ τ q.1 ∧ τ (q.1 / specialPart η q.1) ∣ τ q.1 :=
      fun q hq => by
        have := split_spec η q.1 (hsq q (List.mem_cons_of_mem _ hq))
        exact ⟨this.1 ▸ dvd_mul_right _ _, this.1 ▸ dvd_mul_left _ _⟩
    have h1 : IsCoprime (τ (specialPart η p.1))
        (τ (denP (ps.map fun p => (p.1 / specialPart η p.1, p.2)))) :=
      (isCoprime_toPoly_denP fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact (((hpw.1 q' hq').of_isCoprime_of_dvd_left hs_dvd).of_isCoprime_of_dvd_right
          (hrest q' hq').2).symm).symm
    have h2 : IsCoprime (τ (denP (ps.map fun p => (specialPart η p.1, p.2))))
        (τ (p.1 / specialPart η p.1)) :=
      isCoprime_toPoly_denP fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact (((hpw.1 q' hq').of_isCoprime_of_dvd_left hn_dvd).of_isCoprime_of_dvd_right
          (hrest q' hq').1).symm
    have ih := isCoprime_denP_split η (fun q hq => hsq q (List.mem_cons_of_mem _ hq)) hpw.2
    simp only [List.map_cons, toPoly_denP_cons]
    exact IsCoprime.mul_left (IsCoprime.mul_right (hp.2.2.2.pow) h1.pow_left)
      (IsCoprime.mul_right h2.pow_right ih)

end Risch.Poly

namespace Risch.RatFn

open CompPoly CPolynomial Poly

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- **Executable Hermite reduction in `K(t)`, `Dt = η`** (Bronstein Thm 5.3.1, pp.138–139):
`(g, h, r)` with `f = Δg + h + r`, `h` simple and `r` reduced (`hermiteReduceM_spec`).

The denominator `d` of `f` is factored by Yun (`d = ∏ qᵢ^(i+1)`), each squarefree `qᵢ` is
split into its special part `sᵢ = gcd(qᵢ, Dqᵢ)` and normal part `nᵢ = qᵢ/sᵢ`
(Thm 3.5.1(ii)), `f = A/d` is split by Bézout into `r = A·b₁/∏ sᵢ^(i+1)` and
`A·b₂/∏ nᵢ^(i+1)`, and Hermite steps reduce the latter to `h = a/∏ nᵢ`.

Gcds are the unscaled `gcdU` (in `normalizeR`, `yun`, `specialPart`), equal to `gcdMonic` by
`gcdU_eq` / `normalizeR_eq`; CompPoly's `gcdMonic` takes minutes on degree-6 denominators over
`ℚ(x)` (v0.5 review M-1). -/
def hermiteReduceM (η : Poly K) (f : RatFn K) : RatFn K × RatFn K × RatFn K :=
  let f' := f.normalizeR
  let ps := withExp 1 (yun f'.den)
  let pS := ps.map fun p => (specialPart η p.1, p.2)
  let pN := ps.map fun p => (p.1 / specialPart η p.1, p.2)
  let ds := denP pS
  let dn := denP pN
  let b := bezout dn ds
  let r : RatFn K := if h : ds = 0 then 0 else ⟨f'.num * b.1, ds, h⟩
  let gh := hlist η 1 pN (f'.num * b.2)
  let hd := (pN.map Prod.fst).prod
  let h : RatFn K := if hh : hd = 0 then 0 else ⟨gh.2, hd, hh⟩
  (gh.1.normalizeR, h.normalizeR, r.normalizeR)

/-- The outputs of `hermiteReduceM` are reduced (they are `normalizeR`d). -/
lemma hermiteReduceM_isReduced (η : Poly K) (f : RatFn K) :
    (hermiteReduceM η f).1.IsReduced ∧ (hermiteReduceM η f).2.1.IsReduced ∧
      (hermiteReduceM η f).2.2.IsReduced := by
  simp only [hermiteReduceM, normalizeR_eq]
  exact ⟨normalize_isReduced _, normalize_isReduced _, normalize_isReduced _⟩

/-! ### The spec -/

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)
local notation "τ" => CPolynomial.toPoly
local notation "Δ" η => monomialDerivation (algebraMap (Polynomial K) (RatFunc K) η)

/-- **P4-H (executable agreement), as signed off** (ADR 0005, S23 and "P4 design"; Bronstein
Thm 5.3.1, pp.138–139): `f = Δg + h + r` with `h` simple, `r` reduced, and the
denominators of `g`, `h`, `r` dividing that of `f`. -/
theorem hermiteReduceM_spec [CharZero K] (η : Poly K) (f : RatFn K) :
    let (g, h, r) := hermiteReduceM η f
    f.toRatFunc = (Δ (CompPoly.CPolynomial.toPoly η)) g.toRatFunc + h.toRatFunc + r.toRatFunc ∧
      IsSimpleElt (CompPoly.CPolynomial.toPoly η) h.toRatFunc ∧
      IsReducedElt (CompPoly.CPolynomial.toPoly η) r.toRatFunc ∧
      g.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      h.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      r.toRatFunc.denom ∣ f.toRatFunc.denom := by
  set f' := f.normalize with hf'
  have hfn : f.toRatFunc = ι (τ f'.num) / ι (τ f'.den) := by
    rw [← toRatFunc_normalize f, toRatFunc_def]
  have hred := normalize_isReduced f
  have hDdvd : τ f'.den ∣ f.toRatFunc.denom := by
    rw [hfn]
    exact dvd_denom_div_of_isCoprime (Poly.toPoly_ne_zero f'.den_ne_zero)
      (Poly.isCoprime_of_gcdMonic_eq_one hred.2)
  have hmon : (τ f'.den).Monic := (CPolynomial.monic_toPoly_iff _).mp hred.1
  have hd0 : τ f'.den ≠ 0 := hmon.ne_zero
  -- Yun's factorization
  obtain ⟨hprod, hsqf, hpw⟩ := squarefreeFactor_spec (squarefreeFactor_eq_some f'.den_ne_zero)
  rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at hprod
  set ps := withExp 1 (yun f'.den) with hps
  have hd : τ f'.den = τ (denP ps) := by rw [hprod, toPoly_denP_withExp]
  have hps_sq : ∀ p ∈ ps, Squarefree (τ p.1) := fun p hp => hsqf _ (mem_withExp hp).1
  have hps_pw : ps.Pairwise (fun a b => IsCoprime (τ a.1) (τ b.1)) := pairwise_withExp hpw
  -- the special and normal parts
  set pS := ps.map fun p => (specialPart η p.1, p.2) with hpS
  set pN := ps.map fun p => (p.1 / specialPart η p.1, p.2) with hpN
  have hsplit : ∀ p ∈ ps, τ p.1 = τ (specialPart η p.1) * τ (p.1 / specialPart η p.1) ∧
      IsSpecialPoly (τ η) (τ (specialPart η p.1)) ∧
      IsNormalPoly (τ η) (τ (p.1 / specialPart η p.1)) ∧
      IsCoprime (τ (specialPart η p.1)) (τ (p.1 / specialPart η p.1)) :=
    fun p hp => split_spec η p.1 (hps_sq p hp)
  have hdsn := toPoly_denP_map_mul ps (specialPart η) (fun q => q / specialPart η q)
    fun p hp => (hsplit p hp).1
  beta_reduce at hdsn
  rw [← hpS, ← hpN] at hdsn
  have hds_sp : IsSpecialPoly (τ η) (τ (denP pS)) := isSpecialPoly_denP η fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hsplit q hq).2.1
  have hpN_norm : ∀ p ∈ pN, IsNormalPoly (τ η) (τ p.1) ∧ 1 ≤ p.2 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hsplit q hq).2.2.1, (mem_withExp hq).2⟩
  have hpN_pw : pN.Pairwise (fun a b => IsCoprime (τ a.1) (τ b.1)) := by
    rw [hpN, List.pairwise_map]
    refine hps_pw.imp_of_mem fun {a b} ha hb hab => ?_
    have ha' := (hsplit a ha).1
    have hb' := (hsplit b hb).1
    exact (hab.of_isCoprime_of_dvd_left (ha' ▸ dvd_mul_left _ _)).of_isCoprime_of_dvd_right
      (hb' ▸ dvd_mul_left _ _)
  have hcop : IsCoprime (τ (denP pN)) (τ (denP pS)) := (isCoprime_denP_split η hps_sq hps_pw).symm
  have hdsn0 : τ (denP pS) * τ (denP pN) ≠ 0 := by rw [← hdsn, ← hd]; exact hd0
  have hds0 : τ (denP pS) ≠ 0 := left_ne_zero_of_mul hdsn0
  have hdn0 : τ (denP pN) ≠ 0 := right_ne_zero_of_mul hdsn0
  have hb := bezout_spec hcop
  set b := bezout (denP pN) (denP pS)
  -- the list loop on the normal part
  obtain ⟨hl, hlg⟩ := hlist_spec η pN 1 (f'.num * b.2) (by rw [toPoly_one]; exact one_ne_zero)
    hpN_norm hpN_pw (fun _ _ => by rw [toPoly_one]; exact isCoprime_one_left)
  have hPi : IsNormalPoly (τ η) (τ (pN.map Prod.fst).prod) :=
    isNormalPoly_prod_fst η (fun p hp => (hpN_norm p hp).1) hpN_pw
  have hPi0 : τ (pN.map Prod.fst).prod ≠ 0 := hPi.ne_zero
  have hPidvd : τ (pN.map Prod.fst).prod ∣ τ (denP pN) :=
    prod_fst_dvd_denP fun p hp => (hpN_norm p hp).2
  -- the three outputs
  have hdsP : denP pS ≠ 0 := Poly.ne_zero_of_toPoly_ne_zero hds0
  have hPiP : (pN.map Prod.fst).prod ≠ 0 := Poly.ne_zero_of_toPoly_ne_zero hPi0
  have eg : (hermiteReduceM η f).1.toRatFunc = (hlist η 1 pN (f'.num * b.2)).1.toRatFunc := by
    simp only [hermiteReduceM, normalizeR_eq, toRatFunc_normalize]; rfl
  have eh : (hermiteReduceM η f).2.1.toRatFunc =
      ι (τ (hlist η 1 pN (f'.num * b.2)).2) / ι (τ (pN.map Prod.fst).prod) := by
    simp only [hermiteReduceM, normalizeR_eq, toRatFunc_normalize]
    rw [dite_eq_right hPiP]; rfl
  have er : (hermiteReduceM η f).2.2.toRatFunc = ι (τ (f'.num * b.1)) / ι (τ (denP pS)) := by
    simp only [hermiteReduceM, normalizeR_eq, toRatFunc_normalize]
    rw [dite_eq_right hdsP]; rfl
  show f.toRatFunc = (Δ (τ η)) (hermiteReduceM η f).1.toRatFunc +
      (hermiteReduceM η f).2.1.toRatFunc + (hermiteReduceM η f).2.2.toRatFunc ∧
    IsSimpleElt (τ η) (hermiteReduceM η f).2.1.toRatFunc ∧
    IsReducedElt (τ η) (hermiteReduceM η f).2.2.toRatFunc ∧
    (hermiteReduceM η f).1.toRatFunc.denom ∣ f.toRatFunc.denom ∧
    (hermiteReduceM η f).2.1.toRatFunc.denom ∣ f.toRatFunc.denom ∧
    (hermiteReduceM η f).2.2.toRatFunc.denom ∣ f.toRatFunc.denom
  rw [eg, eh, er]
  have hdS : τ (denP pS) ∣ f.toRatFunc.denom :=
    (Dvd.intro _ (hdsn.symm.trans hd.symm)).trans hDdvd
  have hdN : τ (denP pN) ∣ f.toRatFunc.denom :=
    (Dvd.intro_left _ (hdsn.symm.trans hd.symm)).trans hDdvd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the equation
    have inj := IsFractionRing.injective (Polynomial K) (RatFunc K)
    have hS : ι (τ (denP pS)) ≠ 0 := (map_ne_zero_iff _ inj).mpr hds0
    have hN : ι (τ (denP pN)) ≠ 0 := (map_ne_zero_iff _ inj).mpr hdn0
    rw [toPoly_one, map_one, one_mul, one_mul] at hl
    rw [← hl, hfn, hd, hdsn]
    have hb' := congrArg ι hb
    simp only [map_add, map_mul, map_one] at hb'
    rw [toPoly_mul, toPoly_mul, map_mul, map_mul, map_mul]
    field_simp
    linear_combination (-ι (τ f'.num)) * hb'
  · exact hPi.of_dvd (RatFunc.denom_div_dvd _ _)
  · exact hds_sp.of_dvd hds0 (RatFunc.denom_div_dvd _ _)
  · obtain ⟨a, ha⟩ := hlg
    rw [ha]
    exact (RatFunc.denom_div_dvd _ _).trans hdN
  · exact (RatFunc.denom_div_dvd _ _).trans (hPidvd.trans hdN)
  · exact (RatFunc.denom_div_dvd _ _).trans hdS

end Risch.RatFn

namespace Risch

open Polynomial
open scoped Differential

/-- **P4-H (spec), as signed off** (ADR 0005, S23 and "P4 design"): Bronstein Thm 5.3.1
(pp.138–139), existence form. For any monomial derivation `Dt = η` on `k(t)` (`k` of
characteristic 0), every `f` is `Δg + h + r` with `h` simple, `r` reduced, and the
denominators of `g, h, r` dividing that of `f`. From `hermiteReduceM_spec`, run on a
representative of `f` (with classical decidable equality on `k`). -/
theorem hermite_exists {k : Type*} [Field k] [CharZero k] [Differential k] (η : k[X])
    (f : RatFunc k) : ∃ g h r : RatFunc k,
    f = (monomialDerivation (algebraMap k[X] (RatFunc k) η)) g + h + r ∧
      IsSimpleElt η h ∧ IsReducedElt η r ∧
      g.denom ∣ f.denom ∧ h.denom ∣ f.denom ∧ r.denom ∣ f.denom := by
  classical
  let lift : k[X] → Poly k := fun p => ⟨p.toImpl, CompPoly.CPolynomial.Raw.isCanonical_toImpl p⟩
  have hlift : ∀ p, CompPoly.CPolynomial.toPoly (lift p) = p :=
    fun p => CompPoly.CPolynomial.toPoly_mk_toImpl p
  have hden : lift f.denom ≠ 0 := fun h0 => by
    have := congrArg CompPoly.CPolynomial.toPoly h0
    rw [hlift, CompPoly.CPolynomial.toPoly_zero] at this
    exact f.denom_ne_zero this
  let F : RatFn k := ⟨lift f.num, lift f.denom, hden⟩
  have hF : F.toRatFunc = f := by
    rw [RatFn.toRatFunc_def]
    simp only [F, hlift]
    exact RatFunc.num_div_denom f
  have := RatFn.hermiteReduceM_spec (lift η) F
  rw [hlift, hF] at this
  exact ⟨_, _, _, this⟩

end Risch
