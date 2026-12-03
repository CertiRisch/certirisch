import Risch.P11b.Spec.PrimLevel

/-!
# P11b: the base level `ℚ(x)` (`baseParamW`, S1's base case)

* `degBound_base`: ParamRdeBoundDegreeBase (p.228) for `a·p′ + b·p = c` over any field of
  characteristic `0` (the model's constants `C`, not only `ℚ` as P9's `boundBase_param_sound`).
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- **ParamRdeBoundDegreeBase (p.228)** over a field of characteristic `0`: with `s = −lc b/lc a`,
`deg p ≤ max(n₀, s, dc − deg b)` when `deg b = deg a − 1` and `s ∈ ℕ`, else `n₀`, where
`n₀ = max(0, dc − max(deg b, deg a − 1))`. -/
theorem degBound_base {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b c p : F[X]) (ha : a ≠ 0) (dc : ℕ)
    (hc : c.natDegree ≤ dc) (hp : a * derivative p + b * p = c) (B : ℤ)
    (hB0 : max 0 ((dc : ℤ) - max (if b = 0 then -1 else (b.natDegree : ℤ))
      ((a.natDegree : ℤ) - 1)) ≤ B)
    (hBs : b ≠ 0 → (b.natDegree : ℤ) = a.natDegree - 1 →
      ((dc : ℤ) - b.natDegree ≤ B) ∧ ∀ N : ℕ, ((N : F) = -(b.leadingCoeff / a.leadingCoeff)) →
        (N : ℤ) ≤ B) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ B := by
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  set N := p.natDegree
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]; push_cast; exact le_trans (le_max_left _ _) hB0
  -- the coefficient of `a·p′` at `deg a + N − 1`
  have hder : (derivative p).natDegree = N - 1 ∧ (derivative p).leadingCoeff = N * p.leadingCoeff := by
    have hd : (derivative p).coeff (N - 1) = p.leadingCoeff * N := by
      have e : ((N - 1 : ℕ) : F) + 1 = N := by
        rw [← Nat.cast_succ]; congr 1; omega
      rw [coeff_derivative, e, Nat.sub_add_cancel hNpos]; rfl
    have hne : (derivative p).coeff (N - 1) ≠ 0 := by
      rw [hd]; exact mul_ne_zero hlp (by exact_mod_cast hNpos.ne')
    have hdeg : (derivative p).natDegree = N - 1 :=
      le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero hne)
    refine ⟨hdeg, ?_⟩
    rw [leadingCoeff, hdeg, hd, mul_comm]
  have hadp : (a * derivative p).coeff (a.natDegree + (N - 1)) = a.leadingCoeff * (N * p.leadingCoeff) := by
    rw [← hder.1, natDegree_add_coeff_mul, ← hder.2]; rfl
  have key : ∀ M : ℕ, c.coeff M ≠ 0 → (M : ℤ) ≤ dc := fun M h =>
    by exact_mod_cast (le_natDegree_of_ne_zero h).trans hc
  by_cases hb : b = 0
  · subst hb
    have hc' : c.coeff (a.natDegree + (N - 1)) ≠ 0 := by
      rw [← hp, zero_mul, add_zero, hadp]
      exact mul_ne_zero hla (mul_ne_zero (by exact_mod_cast hNpos.ne') hlp)
    have := key _ hc'
    have h0 : ((dc : ℤ) - max (-1) ((a.natDegree : ℤ) - 1)) ≤ B := by
      rw [if_pos rfl] at hB0; exact le_trans (le_max_right _ _) hB0
    push_cast at this; omega
  have hbp : (b * p).coeff (b.natDegree + N) = b.leadingCoeff * p.leadingCoeff :=
    natDegree_add_coeff_mul b p
  have hlb : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  rw [if_neg hb] at hB0
  rcases lt_trichotomy (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1) with hlt | heq | hgt
  · have hc' : c.coeff (a.natDegree + (N - 1)) ≠ 0 := by
      rw [← hp, coeff_add, hadp, coeff_eq_zero_of_natDegree_lt (p := b * p)
        ((natDegree_mul_le).trans_lt (by omega)), add_zero]
      exact mul_ne_zero hla (mul_ne_zero (by exact_mod_cast hNpos.ne') hlp)
    have := key _ hc'
    have h0 := le_trans (le_max_right _ _) hB0
    push_cast at this; omega
  · obtain ⟨h1, h2⟩ := hBs hb heq
    by_cases h0 : a.leadingCoeff * (N * p.leadingCoeff) + b.leadingCoeff * p.leadingCoeff = 0
    · have hs : ((N : ℕ) : F) = -(b.leadingCoeff / a.leadingCoeff) := by
        field_simp
        have : (a.leadingCoeff * N + b.leadingCoeff) * p.leadingCoeff = 0 := by
          linear_combination h0
        rcases mul_eq_zero.mp this with h | h
        · linear_combination h
        · exact absurd h hlp
      exact h2 N hs
    · have hc' : c.coeff (b.natDegree + N) ≠ 0 := by
        have e : b.natDegree + N = a.natDegree + (N - 1) := by omega
        rw [← hp, coeff_add, e, hadp, ← e, hbp]
        exact h0
      have := key _ hc'
      push_cast at this; omega
  · have hc' : c.coeff (b.natDegree + N) ≠ 0 := by
      rw [← hp, coeff_add, hbp, coeff_eq_zero_of_natDegree_lt (p := a * derivative p)
        ((natDegree_mul_le).trans_lt (by rw [hder.1]; omega)), zero_add]
      exact mul_ne_zero hlb hlp
    have := key _ hc'
    have h0 := le_trans (le_max_right _ _) hB0
    push_cast at this; omega

section Named

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀]
variable (f : Frac K₀) {m : ℕ} (g : Fin m → Frac K₀)

def bE : Poly K₀ := lcmL fun i => (g i).1.den
def bH : Poly K₀ :=
  monicP (CPolynomial.divR (CPolynomial.gcdU (bE g) (CPolynomial.derivative (bE g)))
    (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (bE g))
      (CPolynomial.derivative (CPolynomial.gcdU f.1.den (bE g)))))
def bA : Poly K₀ := f.1.den * bH f g
def bB : Poly K₀ := bH f g * f.1.num - f.1.den * CPolynomial.derivative (bH f g)
def bG : Fin m → RatFn K₀ := fun i =>
  ⟨f.1.den * bH f g ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
def bQ : Fin m → Poly K₀ := fun i =>
  CPolynomial.divR ((bG f g i).num * CPolynomial.divR (lcmL fun i => (bG f g i).den)
    (bG f g i).den) (lcmL fun i => (bG f g i).den)
def bNB : ℕ := boundBaseParamK (bA f g) (bB f g) (maxDeg (bQ f g))
def bBasis (hh : bH f g ≠ 0) : Fin (bNB f g + 1) → Frac K₀ := fun e =>
  Frac.mk ⟨CPolynomial.X ^ (e : ℕ), bH f g, hh⟩
def bVec (hh : bH f g ≠ 0) : Fin (m + (bNB f g + 1)) → Frac K₀ :=
  letI : Differential K₀ := ⟨0⟩
  letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  Fin.addCases (fun i => -g i) (fun e => (bBasis f g hh e)′ + f * bBasis f g hh e)

def baseParamXAlt : Option (ParamRdeAns (Frac K₀) m) :=
  letI : Differential K₀ := ⟨0⟩
  letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  if hh : bH f g = 0 then none else
  if hE : (coeffRows fun j => (bVec f g hh j).1).1 = 0 then none else
  let ans : ParamRdeAns (Frac K₀) m :=
    ⟨bNB f g + 1, bBasis f g hh, (coeffRows fun j => (bVec f g hh j).1).2.length,
      fun l j => Frac.C ((coeffRows fun j => (bVec f g hh j).1).2.get l j),
      fun l => Frac.mk ⟨CPolynomial.X ^ (l : ℕ), (coeffRows fun j => (bVec f g hh j).1).1, hE⟩⟩
  if ansCheckX f g ans then some ans else none

theorem baseParamXK_eq_alt : baseParamXK f g = baseParamXAlt f g := rfl

theorem baseParamX_eq_alt (f : Frac ℚ) {m : ℕ} (g : Fin m → Frac ℚ) :
    baseParamX f g = baseParamXAlt f g := rfl

/-- What `baseParamXK` returning `some` means. -/
theorem baseParamXK_eq_some (ans : ParamRdeAns (Frac K₀) m) (h : baseParamXK f g = some ans) :
    ∃ hh : bH f g ≠ 0, ∃ hE : (coeffRows fun j => (bVec f g hh j).1).1 ≠ 0,
      ans = ⟨bNB f g + 1, bBasis f g hh, (coeffRows fun j => (bVec f g hh j).1).2.length,
        fun l j => Frac.C ((coeffRows fun j => (bVec f g hh j).1).2.get l j),
        fun l => Frac.mk ⟨CPolynomial.X ^ (l : ℕ), (coeffRows fun j => (bVec f g hh j).1).1, hE⟩⟩ ∧
      (letI : Differential K₀ := ⟨0⟩;
        letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩;
        ansCheckX f g ans = true) := by
  rw [baseParamXK_eq_alt] at h
  unfold baseParamXAlt at h
  by_cases hh : bH f g = 0
  · rw [dif_pos hh] at h; cases h
  rw [dif_neg hh] at h
  by_cases hE : (coeffRows fun j => (bVec f g hh j).1).1 = 0
  · rw [dif_pos hE] at h; cases h
  rw [dif_neg hE] at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  exact ⟨hh, hE, rfl, hc⟩

/-- What `baseParamX` returning `some` means. -/
theorem baseParamX_eq_some (f : Frac ℚ) {m : ℕ} (g : Fin m → Frac ℚ) (ans : ParamRdeAns (Frac ℚ) m)
    (h : baseParamX f g = some ans) :
    ∃ hh : bH f g ≠ 0, ∃ hE : (coeffRows fun j => (bVec f g hh j).1).1 ≠ 0,
      ans = ⟨bNB f g + 1, bBasis f g hh, (coeffRows fun j => (bVec f g hh j).1).2.length,
        fun l j => Frac.C ((coeffRows fun j => (bVec f g hh j).1).2.get l j),
        fun l => Frac.mk ⟨CPolynomial.X ^ (l : ℕ), (coeffRows fun j => (bVec f g hh j).1).1, hE⟩⟩ ∧
      (letI : Differential ℚ := ⟨0⟩;
        letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩;
        ansCheckX f g ans = true) :=
  baseParamXK_eq_some f g ans h

end Named

/-- What `boundBaseParam` guarantees. -/
theorem boundBaseParam_ge (a b : Poly ℚ) (dc : ℕ) :
    max 0 ((dc : ℤ) - max (degZ b) ((a.natDegree : ℤ) - 1)) ≤ (boundBaseParam a b dc : ℤ) ∧
      (b ≠ 0 → degZ b = (a.natDegree : ℤ) - 1 →
        ((dc : ℤ) - degZ b ≤ boundBaseParam a b dc) ∧
        ∀ N : ℕ, (N : ℚ) = -(b.leadingCoeff / a.leadingCoeff) →
          (N : ℤ) ≤ boundBaseParam a b dc) := by
  unfold boundBaseParam
  dsimp only
  set n0 : ℤ := max 0 ((dc : ℤ) - max (degZ b) ((a.natDegree : ℤ) - 1)) with hn0
  have hn00 : 0 ≤ n0 := le_max_left _ _
  split_ifs with h1 h2
  · have hle : n0 ≤ max n0 (max (-(b.leadingCoeff / a.leadingCoeff)).num ((dc : ℤ) - degZ b)) :=
      le_max_left _ _
    rw [Int.toNat_of_nonneg (hn00.trans hle)]
    refine ⟨hle, fun _ _ => ⟨le_trans (le_max_right _ _) (le_max_right _ _), fun N hN => ?_⟩⟩
    have : (-(b.leadingCoeff / a.leadingCoeff)).num = N := by
      rw [← hN]; simp
    rw [this]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  · rw [Int.toNat_of_nonneg hn00]
    refine ⟨le_rfl, fun _ hd => ⟨by rw [hn0, hd]; omega, fun N hN => absurd ?_ h2⟩⟩
    rw [← hN]; simp
  · rw [Int.toNat_of_nonneg hn00]
    exact ⟨le_rfl, fun hb hd => absurd ⟨hb, hd⟩ h1⟩

/-- What `boundBaseParamK` guarantees, for a reader complete on rationals (`boundBaseParam_ge`
over `K₀`): an integer `N = −lc b/lc a` is read, so it is below the bound. -/
theorem boundBaseParamK_ge {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀]
    (hrat : ∀ q : ℚ, ToRat.toRat? (q : K₀) = some q) (a b : Poly K₀) (dc : ℕ) :
    max 0 ((dc : ℤ) - max (degZ b) ((a.natDegree : ℤ) - 1)) ≤ (boundBaseParamK a b dc : ℤ) ∧
      (b ≠ 0 → degZ b = (a.natDegree : ℤ) - 1 →
        ((dc : ℤ) - degZ b ≤ boundBaseParamK a b dc) ∧
        ∀ N : ℕ, (N : K₀) = -(b.leadingCoeff / a.leadingCoeff) →
          (N : ℤ) ≤ boundBaseParamK a b dc) := by
  unfold boundBaseParamK
  dsimp only
  set n0 : ℤ := max 0 ((dc : ℤ) - max (degZ b) ((a.natDegree : ℤ) - 1)) with hn0
  have hn00 : 0 ≤ n0 := le_max_left _ _
  have hread : ∀ N : ℕ, (N : K₀) = -(b.leadingCoeff / a.leadingCoeff) →
      ToRat.toRat? (-(b.leadingCoeff / a.leadingCoeff)) = some (N : ℚ) := fun N hN => by
    rw [← hN, ← Rat.cast_natCast]; exact hrat _
  split_ifs with h1
  · rcases hs : ToRat.toRat? (-(b.leadingCoeff / a.leadingCoeff)) with _ | s
    · rw [Int.toNat_of_nonneg hn00]
      refine ⟨le_rfl, fun _ hd => ⟨by rw [hn0, hd]; omega, fun N hN => ?_⟩⟩
      rw [hread N hN] at hs; cases hs
    · dsimp only
      split_ifs with h2
      · have hle : n0 ≤ max n0 (max s.num ((dc : ℤ) - degZ b)) := le_max_left _ _
        rw [Int.toNat_of_nonneg (hn00.trans hle)]
        refine ⟨hle, fun _ _ => ⟨le_trans (le_max_right _ _) (le_max_right _ _), fun N hN => ?_⟩⟩
        rw [hread N hN] at hs
        cases hs
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [Int.toNat_of_nonneg hn00]
        refine ⟨le_rfl, fun _ hd => ⟨by rw [hn0, hd]; omega, fun N hN => absurd ?_ h2⟩⟩
        rw [hread N hN] at hs
        cases hs
        rfl
  · rw [Int.toNat_of_nonneg hn00]
    exact ⟨le_rfl, fun hb hd => absurd ⟨hb, hd⟩ h1⟩

theorem coeffRows_snd {K : Type} [Field K] [DecidableEq K] {N : ℕ} (v : Fin N → RatFn K) :
    (coeffRows v).2 = (List.range (maxDeg (fun j => (v j).num *
        CPolynomial.divR (lcmL fun j => (v j).den) (v j).den) + 1)).map
      fun e j => ((v j).num * CPolynomial.divR (lcmL fun j => (v j).den) (v j).den).coeff e :=
  rfl

section Model

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]

local notation "φk" => algebraMap k[X] (RatFunc k)

/-- With the zero derivation on the coefficients, `𝒟 (C 1)` is `d/dx`. -/
theorem implicitDeriv_C_one_zero (p : k[X]) :
    letI : Differential k := ⟨0⟩
    Differential.implicitDeriv (Polynomial.C 1) p = derivative p := by
  letI : Differential k := ⟨0⟩
  have h1 : (Differential.implicitDeriv (Polynomial.C (1 : k))) p =
      Differential.mapCoeffs p + Polynomial.C 1 * derivative p := by
    simp [Differential.implicitDeriv]
  have : Differential.mapCoeffs p = 0 := by
    ext n; exact Derivation.mapCoeffs_apply _ p n
  rw [h1, this, zero_add, map_one, one_mul]

/-- Rows over `K₀`, mapped by `φ`, vanish on constants `x` when they vanish in `k`. -/
theorem rows_of_sumK {K₀ : Type} [Field K₀] [DecidableEq K₀] (φ : K₀ →+* k) {N s : ℕ}
    (A : Fin s → Fin N → K₀) (x : Fin N → k)
    (xx : Fin N → RatFunc k) (hxx : ∀ j, xx j = algebraMap k (RatFunc k) (x j))
    (h : ∀ l, ∑ j, φ (A l j) * x j = 0) :
    ∀ l, ∑ j, psiF φ (Frac.C (A l j)) * xx j = 0 := by
  intro l
  have e : ∀ j, psiF φ (Frac.C (A l j)) * xx j =
      algebraMap k (RatFunc k) (φ (A l j) * x j) := fun j => by
    rw [psiF_C, hxx, map_mul]
  rw [Finset.sum_congr rfl fun j _ => e j, ← map_sum, h l, map_zero]

/-- Rows over `ℚ`, mapped, vanish on constants `x` when they vanish in `k`. -/
theorem rows_of_sum {N s : ℕ} (A : Fin s → Fin N → ℚ) (x : Fin N → k)
    (xx : Fin N → RatFunc k) (hxx : ∀ j, xx j = algebraMap k (RatFunc k) (x j))
    (h : ∀ l, ∑ j, algebraMap ℚ k (A l j) * x j = 0) :
    ∀ l, ∑ j, psiF (algebraMap ℚ k) (Frac.C (A l j)) * xx j = 0 :=
  rows_of_sumK (algebraMap ℚ k) A x xx hxx h

set_option maxHeartbeats 1600000 in
/-- **The base level spans** (`baseParamXK`, for weakly normalized `f`), along any `φ : K₀ →+* k`
and a reader complete on rationals (`baseParamX_spans` over `K₀`). -/
theorem baseParamXK_spans {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀]
    (hrat : ∀ q : ℚ, ToRat.toRat? (q : K₀) = some q) (φ : K₀ →+* k)
    {m : ℕ} (f : Frac K₀) (g : Fin m → Frac K₀) (ans : ParamRdeAns (Frac K₀) m)
    (h : baseParamXK f g = some ans) :
    letI : Differential k := ⟨0⟩
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (Polynomial.C 1))⟩
    IsWeaklyNormalized (Polynomial.C 1) (psiF φ f) →
    (ParamRdeAns.map (psiF φ) ans).Spans (psiF φ f) (fun i => psiF φ (g i)) := by
  letI : Differential k := ⟨0⟩
  letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (Polynomial.C 1))⟩
  letI : Differential K₀ := ⟨0⟩
  intro hwn
  have hD : ∀ x : K₀, φ x′ = (φ x)′ := fun x => by
    show φ 0 = 0; exact map_zero φ
  obtain ⟨hh, hE, rfl, -⟩ := baseParamXK_eq_some f g ans h
  intro c y hc hy
  -- the parameters are constants of `k`
  have hnc : ModelNoNewConstants (Polynomial.C (1 : k)) :=
    modelNoNewConstants_of_primitive 1 (fun v hv => by
      have : (v′ : k) = 0 := rfl
      rw [this] at hv; exact zero_ne_one hv)
  have hpre : ∀ i, ∃ c' : k, algebraMap k (RatFunc k) c' = c i := fun i => hnc (c i) (hc i)
  choose c' hc'e using hpre
  have hce : c = fun i => algebraMap k (RatFunc k) (c' i) := funext fun i => (hc'e i).symm
  subst hce
  have hc' : IsConstVec c' := fun i => rfl
  have hfden0 : f.1.den ≠ 0 := f.1.den_ne_zero
  have he0 : bE g ≠ 0 := lcmL_ne_zero (fun i => (g i).1)
  have hD0 : pm φ f.1.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hfden0
  have hE0 : pm φ (bE g) ≠ 0 := (pm_eq_zero_iff φ _).not.mpr he0
  obtain ⟨hx0, hpmx⟩ := pm_hExecG φ f.1.den (bE g) hfden0 he0
  have hlc0 : (CPolynomial.divR (CPolynomial.gcdU (bE g) (CPolynomial.derivative (bE g)))
      (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (bE g))
        (CPolynomial.derivative (CPolynomial.gcdU f.1.den (bE g))))).leadingCoeff ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr ((pm_eq_zero_iff φ _).not.mpr hx0)
    rw [leadingCoeff_pm] at this
    exact fun h => this (by rw [h, map_zero])
  have hpmh : pm φ (bH f g) = hNDn (pm φ f.1.den) (pm φ (bE g)) *
      Polynomial.C (φ (CPolynomial.divR (CPolynomial.gcdU (bE g)
        (CPolynomial.derivative (bE g))) (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (bE g))
          (CPolynomial.derivative (CPolynomial.gcdU f.1.den (bE g))))).leadingCoeff)⁻¹ := by
    unfold bH; rw [pm_monicP φ _ hx0, hpmx]
  have hh0' : pm φ (bH f g) ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hh
  have hfr := rm_num_denom_of_isReduced φ f.1 f.2
  have hfd : (psiF φ f).denom = pm φ f.1.den := by rw [psiF_apply, hfr.2]
  have hy' : (monomialDerivation (φk (Polynomial.C 1))) y + psiF φ f * y =
      ∑ i, algebraMap k (RatFunc k) (c' i) * psiF φ (g i) := hy
  have hloc : ∀ (π : k[X]) (hπ : Irreducible π),
      valuationAt hπ (y * φk (pm φ (bH f g))) ≤ 1 := by
    intro π hπ
    have hπn : IsNormalPoly (Polynomial.C 1) π :=
      (Irreducible.coprime_iff_not_dvd hπ).mpr (not_dvd_implicitDeriv_of_primitive 1 hnc hπ)
    obtain ⟨d, -, hd⟩ := val_eq_exp_of_ne_zero hπ hD0
    obtain ⟨e, -, he⟩ := val_eq_exp_of_ne_zero hπ hE0
    have hδ : valuationAt hπ (φk (psiF φ f).denom) = exp (-d) := by rw [hfd, hd]
    have hgε : valuationAt hπ (∑ i, algebraMap k (RatFunc k) (c' i) * psiF φ (g i)) ≤ exp e := by
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      refine (mul_le_of_le_one_left' (val_const_le_one hπ _)).trans ?_
      have hdvd : pm φ (g i).1.den ∣ pm φ (bE g) := by
        obtain ⟨u, hu⟩ := den_dvd_lcmL (fun i => (g i).1) i
        exact ⟨u.map φ, by
          show (CPolynomial.toPoly (bE g)).map φ = (CPolynomial.toPoly (g i).1.den).map φ * u.map φ
          rw [show CPolynomial.toPoly (bE g) = _ from hu, Polynomial.map_mul]⟩
      have hden0 : pm φ (g i).1.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr (g i).1.den_ne_zero
      have hve : valuationAt hπ (φk (pm φ (bE g))) ≤ valuationAt hπ (φk (pm φ (g i).1.den)) := by
        obtain ⟨u, hu⟩ := hdvd
        rw [hu, map_mul, map_mul]
        exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hπ _)
      rw [he] at hve
      rw [psiF_apply, rm_eq, map_div₀]
      have hnum := valuation_algebraMap_le_one hπ (pm φ (g i).1.num)
      calc valuationAt hπ (φk (pm φ (g i).1.num)) / valuationAt hπ (φk (pm φ (g i).1.den))
          ≤ 1 / valuationAt hπ (φk (pm φ (g i).1.den)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
        _ ≤ 1 / exp (-e) := by
            rw [one_div, one_div]; exact inv_anti₀ (zero_lt_iff.mpr exp_ne_zero) hve
        _ = exp e := by rw [one_div, ← exp_neg, neg_neg]
    refine valuation_mul_le_one_param _ (psiF φ f) _ hwn y hy' hπ hπn hδ hgε
      (φk (pm φ (bH f g))) (valuation_algebraMap_le_one hπ _) fun n hn hne => ?_
    rw [hpmh, val_mul_C hπ (inv_ne_zero ((map_ne_zero φ).mpr hlc0)),
      (val_hNDn hD0 hE0 hπ hd he).1, exp_le_exp]
    omega
  set q := y * φk (pm φ (bH f g)) with hqdef
  have hq := eq_poly_of_val hloc
  have hND := (normalDenom_eq_iff (Polynomial.C 1) (psiF φ f)
    (∑ i, algebraMap k (RatFunc k) (c' i) * psiF φ (g i)) y hD0 hh0').mp hy'
  have hb : φk (pm φ f.1.den * pm φ (bH f g)) * psiF φ f -
      φk (pm φ f.1.den * Differential.implicitDeriv (Polynomial.C 1) (pm φ (bH f g))) =
      φk (pm φ (bB f g)) := by
    rw [bB, pm_sub, pm_mul, pm_mul, pm_derivative, implicitDeriv_C_one_zero, psiF_apply, rm_eq]
    simp only [map_mul, map_sub]
    have hDk : φk (pm φ f.1.den) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
    field_simp
  rw [hb, ← hqdef] at hND
  have heqP : φk (pm φ (bA f g)) * (monomialDerivation (φk (Polynomial.C 1))) (φk q.num) +
      φk (pm φ (bB f g)) * φk q.num =
      ∑ i, algebraMap k (RatFunc k) (c' i) * rm φ (bG f g i) := by
    rw [← hq, bA, pm_mul, hND, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bG, rm_eq, psiF_apply, rm_eq]
    simp only [pm_mul, pm_pow, map_mul, map_pow]
    ring
  -- LinearConstraints and the bound (p.228)
  have hlcc := linCons_lcm (bG f g)
  obtain ⟨qd', hd0, hqd, hdiv, hr⟩ := linConsCheckX_map φ _ _ _ _ _ hlcc
  obtain ⟨-, -, hpoly⟩ := (linearConstraints_sound (Polynomial.C 1) (pm φ (bA f g))
    (pm φ (bB f g)) (fun i => rm φ (bG f g i)) _ hd0 qd' hqd _ _ hdiv hr c' q.num).mp ⟨hc', heqP⟩
  rw [implicitDeriv_C_one_zero] at hpoly
  have hA0 : pm φ (bA f g) ≠ 0 := by rw [bA, pm_mul]; exact mul_ne_zero hD0 hh0'
  have hcdeg : (∑ i, Polynomial.C (c' i) * pm φ (bQ f g i)).natDegree ≤ maxDeg (bQ f g) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pm]
    exact Finset.le_sup (f := fun i => (bQ f g i).natDegree) (Finset.mem_univ i)
  -- the bound
  obtain ⟨hB0, hBs⟩ := boundBaseParamK_ge hrat (bA f g) (bB f g) (maxDeg (bQ f g))
  have hbd := degBound_base (pm φ (bA f g)) (pm φ (bB f g)) _ q.num hA0 (maxDeg (bQ f g)) hcdeg
    hpoly (bNB f g) (by
      have hz : (pm φ (bB f g) = 0) ↔ bB f g = 0 := pm_eq_zero_iff φ _
      unfold degZ at hB0
      rw [natDegree_pm, natDegree_pm]
      by_cases hb0 : bB f g = 0
      · rw [if_pos (hz.mpr hb0)]; rw [if_pos hb0] at hB0; exact hB0
      · rw [if_neg (fun h => hb0 (hz.mp h))]; rw [if_neg hb0] at hB0; exact hB0)
    (fun hb0 hdeg => by
      have hb0' : bB f g ≠ 0 := fun h => hb0 (by rw [h, pm_zero])
      simp only [natDegree_pm] at hdeg ⊢
      have hdz : degZ (bB f g) = ((bA f g).natDegree : ℤ) - 1 := by
        unfold degZ; rw [if_neg hb0']; exact hdeg
      obtain ⟨h1, h2⟩ := hBs hb0' hdz
      unfold degZ at h1; rw [if_neg hb0'] at h1
      refine ⟨h1, fun N hN => h2 N ?_⟩
      apply φ.injective
      rw [map_natCast, hN, leadingCoeff_pm, leadingCoeff_pm, ← map_div₀, ← map_neg])
  have hcoef0 : ∀ e : ℕ, bNB f g < e → q.num.coeff e = 0 := fun e he => by
    rcases hbd with h0 | hle
    · rw [h0, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  -- the coefficients `d`
  set x : Fin (m + (bNB f g + 1)) → k := Fin.append c' fun e => q.num.coeff (e : ℕ) with hx
  have hpsum : q.num = ∑ e : Fin (bNB f g + 1), Polynomial.C (q.num.coeff e) * X ^ (e : ℕ) := by
    conv_lhs => rw [q.num.as_sum_range' (bNB f g + 1) (by
      rcases hbd with h0 | hle
      · rw [h0]; simp
      · omega)]
    rw [Finset.sum_range (fun e => Polynomial.monomial e (q.num.coeff e))]
    exact Finset.sum_congr rfl fun e _ => by rw [← C_mul_X_pow_eq_monomial]
  letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  have hψD : ∀ z : Frac K₀, psiF φ (Frac.derivation (CPolynomial.C 1) z) = (psiF φ z)′ :=
    fun z => by rw [psiF_derivG φ hD _ z, pm_C, map_one]; rfl
  have hbasis : ∀ e : Fin (bNB f g + 1),
      psiF φ (bBasis f g hh e) = φk (X ^ (e : ℕ)) / φk (pm φ (bH f g)) := fun e => by
    rw [bBasis, psiF_mk, rm_eq, pm_pow, pm_X]
  have hyB : y = ∑ e : Fin (bNB f g + 1), algebraMap k (RatFunc k) (q.num.coeff e) *
      psiF φ (bBasis f g hh e) := by
    have hyq : y = φk q.num / φk (pm φ (bH f g)) := by
      rw [← hq, hqdef, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hh0')]
    rw [hyq]
    conv_lhs => rw [hpsum]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hbasis, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    ring
  -- `Σ xⱼ·vecⱼ = 0`
  have hvec : ∑ j, algebraMap k (RatFunc k) (x j) * psiF φ (bVec f g hh j) = 0 := by
    rw [Fin.sum_univ_add]
    simp only [hx, Fin.append_left, Fin.append_right, bVec, Fin.addCases_left,
      Fin.addCases_right, map_neg, map_add, map_mul, hψD]
    have e2 : ∑ e : Fin (bNB f g + 1), algebraMap k (RatFunc k) (q.num.coeff e) *
        ((psiF φ (bBasis f g hh e))′ + psiF φ f * psiF φ (bBasis f g hh e)) = y′ + psiF φ f * y := by
      rw [hyB, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hc0 : (algebraMap k (RatFunc k) (q.num.coeff e))′ = 0 := by
        show monomialDerivation _ _ = 0
        rw [monomialDerivation_algebraMap]
        show algebraMap k (RatFunc k) ((0 : Derivation ℤ k k) _) = 0
        rw [Derivation.zero_apply, map_zero]
      rw [hc0, mul_zero, add_zero]
      ring
    rw [e2, hy]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_add_cancel]
  -- the polynomial identity behind the rows
  obtain ⟨V, hV⟩ : ∃ V : Fin (m + (bNB f g + 1)) → RatFn K₀, V = fun j => (bVec f g hh j).1 :=
    ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Poly K₀, E' = lcmL fun j => (V j).den := ⟨_, rfl⟩
  have hE'0 : E' ≠ 0 := hE' ▸ lcmL_ne_zero V
  have hnums : ∀ j, φk (pm φ ((V j).num * CPolynomial.divR E' (V j).den)) =
      φk (pm φ E') * psiF φ (bVec f g hh j) := fun j => by
    have hdv : E' = (V j).den * CompPoly.CPolynomial.divR E' (V j).den := by
      rw [hE']; exact eq_mul_divR_of_dvd (den_dvd_lcmL V j)
    have hden0 : φk (pm φ (V j).den) ≠ 0 :=
      RatFunc.algebraMap_ne_zero ((pm_eq_zero_iff φ _).not.mpr (V j).den_ne_zero)
    have hVj : (bVec f g hh j).1 = V j := by rw [hV]
    rw [psiF_apply, rm_eq, hVj]
    conv_rhs => rw [hdv]
    simp only [pm_mul, map_mul]
    field_simp
  have hP : ∑ j, Polynomial.C (x j) * pm φ ((V j).num * CPolynomial.divR E' (V j).den) = 0 := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    rw [map_sum, map_zero]
    have : ∑ j, φk (Polynomial.C (x j) * pm φ ((V j).num * CPolynomial.divR E' (V j).den)) =
        φk (pm φ E') * ∑ j, algebraMap k (RatFunc k) (x j) * psiF φ (bVec f g hh j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hnums, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      ring
    rw [this, hvec, mul_zero]
  refine ⟨fun e => algebraMap k (RatFunc k) (q.num.coeff e), fun e => ?_, fun l => ?_, ?_⟩
  · show monomialDerivation _ _ = 0
    rw [monomialDerivation_algebraMap]
    show algebraMap k (RatFunc k) ((0 : Derivation ℤ k k) _) = 0
    rw [Derivation.zero_apply, map_zero]
  · have hall : ∀ v ∈ (coeffRows fun j => (bVec f g hh j).1).2, ∑ j, φ (v j) * x j = 0 := by
      intro v hv
      rw [coeffRows_snd] at hv
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hv
      have hcoef := congrArg (fun P : k[X] => P.coeff e) hP
      simp only [finset_sum_coeff, coeff_C_mul, coeff_pm, coeff_zero] at hcoef
      rw [hE', hV] at hcoef
      rw [← hcoef]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hlift : ∀ j, Fin.append (fun i => algebraMap k (RatFunc k) (c' i))
        (fun e => algebraMap k (RatFunc k) (q.num.coeff (e : ℕ))) j =
        algebraMap k (RatFunc k) (x j) := fun j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [hx]
      · simp [hx]
    exact rows_of_sumK φ (fun l j => (coeffRows fun j => (bVec f g hh j).1).2.get l j) x _ hlift
      (fun l' => hall _ (List.get_mem _ l')) l
  · exact hyB

/-- **The base level spans** (`baseParamX`, for weakly normalized `f`). -/
theorem baseParamX_spans {m : ℕ} (f : Frac ℚ) (g : Fin m → Frac ℚ) (ans : ParamRdeAns (Frac ℚ) m)
    (h : baseParamX f g = some ans) :
    letI : Differential k := ⟨0⟩
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (Polynomial.C 1))⟩
    IsWeaklyNormalized (Polynomial.C 1) (psiF (algebraMap ℚ k) f) →
    (ParamRdeAns.map (psiF (algebraMap ℚ k)) ans).Spans (psiF (algebraMap ℚ k) f)
      (fun i => psiF (algebraMap ℚ k) (g i)) :=
  baseParamXK_spans (fun q => by simp [ToRat.toRat?]) (algebraMap ℚ k) f g ans h

end Model

universe u

set_option maxHeartbeats 1600000 in
/-- **The base level** (`baseParamW`): the base case of S1 (statements v4 `belowBase_spec`). -/
theorem belowBase_spec (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    BelowSpec Tower.base C belowBase := by
  classical
  intro f M g a qs h
  letI : Differential C := ⟨0⟩
  letI : Differential ℚ := ⟨0⟩
  letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  letI : Differential (RatFunc C) :=
    ⟨monomialDerivation (algebraMap C[X] (RatFunc C) (Polynomial.C 1))⟩
  have hD : ∀ x : ℚ, algebraMap ℚ C x′ = (algebraMap ℚ C x)′ := fun x => by
    show algebraMap ℚ C 0 = 0; exact map_zero _
  have hψD : ∀ z : Frac ℚ, psiF (algebraMap ℚ C) (z′) = (psiF (algebraMap ℚ C) z)′ :=
    fun z => by rw [show z′ = Frac.derivation (CPolynomial.C 1) z from rfl,
      psiF_derivG _ hD _ z, pm_C, map_one]; rfl
  suffices H : (ParamRdeAns.map (psiF (algebraMap ℚ C)) a).Check (psiF (algebraMap ℚ C) f)
      (fun i => psiF (algebraMap ℚ C) (g i)) ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (psiF (algebraMap ℚ C)) a).Spans (psiF (algebraMap ℚ C) f)
          (fun i => psiF (algebraMap ℚ C) (g i))) by
    have hMD : MD C (Tower.base : Tower 0) =
        monomialDerivation (algebraMap C[X] (RatFunc C) (Polynomial.C 1)) := by
      show monomialDerivation (1 : RatFunc C) = _
      rw [map_one, map_one]
    rw [hMD]
    exact H
  have hP : baseParamW f g = some a := by
    obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hae
    rw [← hae.1]; exact ha'
  unfold baseParamW at hP
  obtain ⟨⟨a', u⟩, hv, ha'⟩ := Option.map_eq_some_iff.mp hP
  simp only at ha'
  subst ha'
  set q := (weakNormWitG (CPolynomial.C (1 : ℚ)) (splitWit (CPolynomial.C 1)) f).1 with hqdef
  have hpsiP : ∀ p : Poly ℚ, psiF (algebraMap ℚ C) (ofP p) = algebraMap C[X] (RatFunc C)
      (pm (algebraMap ℚ C) p) := fun p => by rw [ofP, psiF_mk, rm_ofPoly]
  have hwnq : IsWeaklyNormalized (Polynomial.C 1) (psiF (algebraMap ℚ C)
      (ofL0 f - ofP (Poly.polyDM (CPolynomial.C 1) q) / ofP q)) := by
    have hc := WN.weakNorm_total_base' f
    have hM := weakNormCheck_sound _ _ _
      (WeakNormEvX.check_map (algebraMap ℚ C) hD _ _ _ hc)
    rw [pm_C, map_one] at hM
    exact hM
  have hx := viaWeak_some (K := ℚ) (Q := Unit) (CPolynomial.C 1) q
    (fun f' _ g' => (baseParamX f' g').map fun a => (a, [])) f g a' u hv
  dsimp only at hx
  obtain ⟨hq0, hcase⟩ := hx
  rcases hcase with ⟨hq1, hP1⟩ | ⟨hq1, a₀, hinner, ha, hchk⟩
  · obtain ⟨a1, hb1, hae⟩ := Option.map_eq_some_iff.mp hP1
    simp only [Prod.mk.injEq] at hae
    obtain ⟨rfl, -⟩ := hae
    have hwn : IsWeaklyNormalized (Polynomial.C 1) (psiF (algebraMap ℚ C) f) := by
      have hz : ofP (0 : Poly ℚ) / ofP 1 = (0 : Frac ℚ) := by
        apply Frac.toRF_injective
        rw [Frac.toRF_div, toRF_ofP, toRF_ofP]
        simp
      rw [hq1, polyDM_one, hz, sub_zero] at hwnq
      exact hwnq
    obtain ⟨-, -, -, hc1⟩ := baseParamX_eq_some f g _ hb1
    exact ⟨(ParamRdeAns.check_map_iff _ hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hc1),
      fun _ => baseParamX_spans (k := C) f g _ hb1 hwn⟩
  · have hb1 : baseParamX (ofL0 f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) / Run.ofP q)
        (fun i => (Run.ofP q : Frac ℚ) * ofL0 (g i)) = some a₀ := by
      obtain ⟨a1, hb1, hae⟩ := Option.map_eq_some_iff.mp hinner
      simp only [Prod.mk.injEq] at hae
      exact hae.1 ▸ hb1
    refine ⟨(ParamRdeAns.check_map_iff _ hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hchk),
      fun _ => ?_⟩
    subst ha
    have hqf : psiF (algebraMap ℚ C) (Run.ofP q : Frac ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hq0
    have hwn : IsWeaklyNormalized (Polynomial.C 1) (psiF (algebraMap ℚ C)
        (ofL0 f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) / (Run.ofP q : Frac ℚ))) := by
      have e : psiF (algebraMap ℚ C) (ofL0 f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) /
          (Run.ofP q : Frac ℚ)) = psiF (algebraMap ℚ C)
            (ofL0 f - ofP (Poly.polyDM (CPolynomial.C 1) q) / ofP q) := by
        rw [map_sub, map_sub, map_div₀, map_div₀]
        congr 2
        rw [show Frac.derivation (CPolynomial.C 1) (ofP q) = (ofP q : Frac ℚ)′ from rfl, hψD,
          hpsiP, hpsiP, pm_polyDM _ hD, ← monomialDerivation_algebraMap_eq_implicitDeriv, pm_C,
          map_one]
        rfl
      rw [e]; exact hwnq
    have hsp := baseParamX_spans (k := C) _ _ a₀ hb1 hwn
    have e1 : psiF (algebraMap ℚ C) (ofL0 f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) /
        (Run.ofP q : Frac ℚ)) = psiF (algebraMap ℚ C) f -
          (psiF (algebraMap ℚ C) (Run.ofP q : Frac ℚ))′ / psiF (algebraMap ℚ C) (Run.ofP q) := by
      rw [map_sub, map_div₀]
      congr 2
      exact hψD _
    have e2 : (fun i => psiF (algebraMap ℚ C) ((Run.ofP q : Frac ℚ) * ofL0 (g i))) =
        fun i => psiF (algebraMap ℚ C) (Run.ofP q : Frac ℚ) * psiF (algebraMap ℚ C) (g i) :=
      funext fun i => by rw [map_mul]; rfl
    rw [e1, e2] at hsp
    have hdq := spans_divQ (psiF (algebraMap ℚ C) f) (fun i => psiF (algebraMap ℚ C) (g i))
      (psiF (algebraMap ℚ C) (Run.ofP q : Frac ℚ)) hqf _ hsp
    have hmap : ParamRdeAns.map (psiF (algebraMap ℚ C)) ⟨a₀.r, fun j => a₀.f j /
        (Run.ofP q : Frac ℚ), a₀.s, a₀.A, fun l => a₀.W l / (Run.ofP q : Frac ℚ)⟩ =
        divQ (psiF (algebraMap ℚ C) (Run.ofP q : Frac ℚ)) (ParamRdeAns.map (psiF (algebraMap ℚ C)) a₀) := by
      simp only [ParamRdeAns.map, divQ, map_div₀]
    rw [hmap]
    exact hdq

end Risch.P11b
