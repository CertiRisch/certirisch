import Risch.P11b.Spec.ExpTotal
import Risch.P11b.Spec.ExpLI
import Risch.Exp.Spec.LogLevelDriverSpec
import Risch.P11b.Spec.LiReduce
import Risch.P11b.Spec.PrimLevel

/-!
# P11b: the parametric drivers answer (S2, `drvs_param_ne_none`)

* `viaWeak_isSome`: weak normalization answers when its inner solver does (with checked
  answers), for `q ≠ 0` (`check_divQ`).
* `paramExpX0_isSome`, `paramExpX_isSome`: the exp level answers, given a level below that
  answers with checked answers.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- **Weak normalization answers** when the inner solver always does, with checked answers. -/
theorem viaWeak_isSome {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K) (hq : q ≠ 0)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hsolve : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      ∀ (f' : Frac K) (m : ℕ) (g' : Fin m → Frac K), ∃ a qs, solve f' g' = some (a, qs) ∧
        ansCheckX f' g' a = true)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ a qs, viaWeak tp q solve f g = some (a, qs) ∧ ansCheckX f g a = true := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have hqf : (Run.ofP q : Frac K) ≠ 0 := fun h0 =>
    hq (ofP_injective'' (by rw [h0, OracleSpec.ofP_zero']))
  unfold viaWeak
  dsimp only
  simp only [hqf, ↓reduceIte]
  by_cases h1 : q = 1
  · simp only [h1, ↓reduceIte]
    exact hsolve f m g
  · simp only [h1, ↓reduceIte]
    obtain ⟨a, qs, ha, hc⟩ := hsolve (f - Frac.derivation tp (Run.ofP q) / Run.ofP q) m
      (fun i => Run.ofP q * g i)
    rw [ha]
    dsimp only
    have hchk : ansCheckX f g ⟨a.r, fun j => a.f j / Run.ofP q, a.s, a.A,
        fun l => a.W l / Run.ofP q⟩ = true :=
      (ansCheckX_iff _ _ _).mpr (check_divQ f g _ hqf a ((ansCheckX_iff _ _ _).mp hc))
    simp only [hchk, ↓reduceIte]
    exact ⟨_, _, rfl, hchk⟩

section Exp

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **The exp level's front end and core answer** (S2 at an exp level, before weak
normalization), given a level below that answers with checked answers. -/
theorem paramExpX0_isSome (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T')
    (hbelow : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    ∃ r, paramExpX0 orc T' b0 below f g = some r := by
  classical
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨F, hF⟩ := expND_isSome T' b0 f g
  obtain ⟨⟨nS, qs₁⟩, hsd⟩ := sdStage_isSome T' b0 orc hc hreg F
  obtain ⟨⟨nD, qs₂⟩, hbd⟩ := bdStage_isSome T' b0 orc hc hreg (expBD T' b0 F nS)
  let C := AlgebraicClosure ℚ
  letI : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hD : ∀ x, emb C n (T'.D x) = (emb C n x)′ := fun x => emb_D C T' x
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hpη : pm (emb C n) (Kind.exp.tp (T'.D b0)) = Polynomial.C (emb C n (T'.D b0)) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  have hnc : ModelNoNewConstants (pm (emb C n) (Kind.exp.tp (T'.D b0))) := by
    rw [hpη]; exact modelNoNewConstants_of_hyperexp _ hηm
  have hback := expFront_back T' b0 (emb C n) hD orc f g F hF hsd nD.toNat
  obtain ⟨hD0, -, hh0, -, -⟩ := expND_facts T' b0 (emb C n) f g F hF
  obtain ⟨-, -, -, -, haF, -, -⟩ := expND_eq_some T' b0 f g F hF
  obtain ⟨hA, -, -, hH, -⟩ := expBD_fields T' b0 F nS
  have ha0 : (expBD T' b0 F nS).A ≠ 0 := by
    intro h0
    have h1 := congrArg (pm (emb C n)) h0
    rw [hA, haF, pm_mul, pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero (mul_ne_zero hD0 hh0) (pow_ne_zero _ X_ne_zero) h1
  have hH0 : (expBD T' b0 F nS).H ≠ 0 := by
    intro h0
    have h1 := congrArg (pm (emb C n)) h0
    rw [hH, pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero hh0 (pow_ne_zero _ X_ne_zero) h1
  obtain ⟨r, hr⟩ := coreG_isSome (emb C n) hD Kind.exp (T'.D b0) below hbelow hnc (ofL f)
    (fun i => ofL (g i)) _ hback ha0 hH0
  refine ⟨(r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.lift (.exp b0))), ?_⟩
  unfold paramExpX0
  rw [hF]
  dsimp only
  rw [hsd]
  dsimp only
  rw [hbd]
  dsimp only
  rw [hr]
  rfl

/-- **S2 at an exp level** (`paramExpX`: weak normalization, then `paramExpX0`), with checked
answers. -/
theorem paramExpX_isSome (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (below : BelowP T')
    (hbelow : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation (Kind.exp.tp (T'.D b0))⟩
    ∃ a qs, paramExpX orc T' b0 below f g = some (a, qs) ∧
      ansCheckX (ofL f) (fun i => ofL (g i)) a = true := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hq0 : (weakNormWit (T'.D b0) (ofL f)).1 ≠ 0 :=
    weakNormWitG_fst_ne_zero _ _ (fun d hd h0 => by
      have := (Risch.Exp.splitWitExp_check (T'.D b0) hη d hd).2.1
      rw [h0, CompPoly.CPolynomial.toPoly_zero] at this
      exact this (dvd_zero _)) _
  have hsolve : letI : Differential (Frac (Lvl n)) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)⟩
      ∀ (f' : Frac (Lvl n)) (M : ℕ) (g' : Fin M → Frac (Lvl n)), ∃ a qs,
        paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i)) = some (a, qs) ∧
          ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨⟨a, qs⟩, ha⟩ := paramExpX0_isSome T' b0 orc hc hreg below hbelow (toL f')
      (fun i => toL (g' i))
    exact ⟨a, qs, ha, paramExpX0_ansCheck T' b0 orc below _ _ a qs ha⟩
  rw [paramExpX_eq]
  exact viaWeak_isSome (Q := PLDQ (T'.snoc (.exp b0))) _ _ hq0
    (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i))) hsolve (ofL f) _

end Exp

section LI

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

set_option maxHeartbeats 1600000 in
/-- **LimitedIntegrateReduce is sound backward** (`CoreBack`, p.248 read backward): with
`y = p/(hₙtᵏ)`, `hₙ·Dp − (Dhₙ + k·η₀·hₙ)·p = hₙ²tᵏ·Dy` and `Gᵢ = hₙ²tᵏ·gᵢ`; and `a ≠ 0`,
`H ≠ 0`. -/
theorem liFront_back (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) {m : ℕ} (g : Fin m → Frac K) :
    CoreBack φ (Kind.exp.tp η₀) 0 g (liReduceExp η₀ g) ∧ (liReduceExp η₀ g).a ≠ 0 ∧
      (liReduceExp η₀ g).H ≠ 0 := by
  have hpη : pm φ (Kind.exp.tp η₀) = Polynomial.C (φ η₀) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  obtain ⟨ks, hks⟩ : ∃ ks : Fin m → ℕ, ks = fun i => ordX (g i).1.den := ⟨_, rfl⟩
  obtain ⟨dns, hdns⟩ : ∃ dns : Fin m → Poly K,
      dns = fun i => CPolynomial.divR (g i).1.den (CPolynomial.X ^ ks i) := ⟨_, rfl⟩
  have hsplit : ∀ i, pm φ (g i).1.den = X ^ ks i * pm φ (dns i) ∧ ¬ X ∣ pm φ (dns i) := by
    intro i; rw [hdns, hks]; exact pm_split_X φ _ (g i).1.den_ne_zero
  obtain ⟨cc, hcc⟩ : ∃ cc : Poly K, cc = lcmL dns := ⟨_, rfl⟩
  have hXE : ¬ X ∣ pm φ cc := by rw [hcc]; exact not_X_dvd_lcmL φ dns fun i => (hsplit i).2
  have hE0 : pm φ cc ≠ 0 := fun h0 => hXE (h0 ▸ dvd_zero X)
  obtain ⟨hn, hhn⟩ : ∃ hn : Poly K,
      hn = monicP (CPolynomial.gcdU cc (CPolynomial.derivative cc)) := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ, kk = Finset.univ.sup ks := ⟨_, rfl⟩
  have hli : liReduceExp η₀ g = ⟨hn, -(Poly.polyDM (CPolynomial.C η₀ * CPolynomial.X) hn +
      CPolynomial.C ((kk : K) * η₀) * hn),
      fun i => ⟨hn ^ 2 * CPolynomial.X ^ kk * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩,
      hn * CPolynomial.X ^ kk, (hn.natDegree + kk + max 0 (-muX fun i => (g i).1)).toNat⟩ := by
    rw [hhn, hkk, hcc, hdns, hks]; rfl
  rw [hli]
  have hx0 : CPolynomial.gcdU cc (CPolynomial.derivative cc) ≠ 0 := by
    intro h0
    have := congrArg (pm φ) h0
    rw [pm_gcdU, pm_zero, normalize_eq_zero] at this
    exact hE0 (EuclideanDomain.gcd_eq_zero_iff.mp this).1
  have hn0 : hn ≠ 0 := by rw [hhn]; exact monicP_ne_zero hx0
  have hh0 : pm φ hn ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hn0
  have hH0 : hn * CPolynomial.X ^ kk ≠ 0 := by
    intro h0
    have h1 := congrArg (pm φ) h0
    rw [pm_mul, pm_pow, pm_X, pm_zero] at h1
    exact mul_ne_zero hh0 (pow_ne_zero _ X_ne_zero) h1
  refine ⟨?_, hn0, hH0⟩
  intro c p hsol
  obtain ⟨hc, heq⟩ := hsol
  simp only [hpη] at heq ⊢
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hXk : φk X ^ kk ≠ 0 := pow_ne_zero _ hX
  have hhk : φk (pm φ hn) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  set y := φk p / φk (pm φ (hn * CPolynomial.X ^ kk)) with hydef
  have hyq : y * φk (pm φ hn) = φk p / φk X ^ kk := by
    rw [hydef, pm_mul, pm_pow, pm_X, map_mul, map_pow]
    field_simp
  rw [map_zero, zero_mul, add_zero]
  have h0 := (normalDenom_eq_iff (Polynomial.C (φ η₀) * X) 0
    (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i)) y (d := 1) one_ne_zero hh0).mpr
  rw [zero_mul, add_zero] at h0
  refine h0 ?_
  rw [hyq, monomialDerivation_div_X_pow]
  rw [monomialDerivation_algebraMap_eq_implicitDeriv] at heq
  have hG : ∀ i, rm φ (⟨hn ^ 2 * CPolynomial.X ^ kk * (g i).1.num, (g i).1.den,
      (g i).1.den_ne_zero⟩ : RatFn K) = φk (pm φ hn) ^ 2 * φk X ^ kk * psiF φ (g i) := by
    intro i
    rw [rm_eq, psiF_apply, rm_eq]
    simp only [pm_mul, pm_pow, pm_X, map_mul, map_pow]
    ring
  simp only [hG] at heq
  have hsum : ∑ i, algebraMap k (RatFunc k) (c i) *
      (φk (pm φ hn) ^ 2 * φk X ^ kk * psiF φ (g i)) =
      φk (pm φ hn) ^ 2 * φk X ^ kk * ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at heq
  simp only [pm_neg, pm_add, pm_mul, pm_C, pm_polyDM φ hD, pm_X, map_neg, map_add, map_mul,
    map_sub, map_natCast, RatFunc.algebraMap_C, one_mul, map_one, map_pow] at heq ⊢
  field_simp
  linear_combination heq

end LI

section Prim

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}

/-- ParamRdeNormalDenominator's `h` at a primitive level is never `0`. -/
theorem ppH_ne_zero (f : Frac K) {m : ℕ} (g : Fin m → Frac K) : ppH f g ≠ 0 := by
  obtain ⟨hx0, -⟩ := pm_hExecG (RingHom.id K) f.1.den (ppE g) f.1.den_ne_zero (lcmL_ne_zero _)
  exact monicP_ne_zero hx0

/-- `intLimFrom` answers when LimitedIntegrate answers without `.fail`. -/
theorem intLimFrom_isSome (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β, ∃ r qs, li α β = some (r, qs) ∧ r ≠ .fail) (α η₀ : K) :
    ∃ r, intLimFrom li α η₀ = some r := by
  obtain ⟨r, qs, hr, hf⟩ := hli α η₀
  unfold intLimFrom
  rw [hr]
  rcases r with ⟨z, c⟩ | _ | _
  · dsimp only
    split
    · split_ifs <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact absurd rfl hf

variable {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)

/-- **The primitive front end is sound backward** (`CoreBack`, p.219 read backward): with
`y = p/h`, `a·Dp + b·p = dₙh²·(Dy + f·y)` and `Gᵢ = dₙh²·gᵢ`. -/
theorem primFront_back (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (f : Frac K) {m : ℕ}
    (g : Fin m → Frac K) (N : ℕ) :
    CoreBack φ (Kind.prim.tp η₀) f g ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g, N⟩ := by
  have hpη : pm φ (Kind.prim.tp η₀) = Polynomial.C (φ η₀) := by simp [Kind.tp, pm_C]
  intro c p hsol
  obtain ⟨hc, heq⟩ := hsol
  simp only [hpη] at heq ⊢
  have hd0 : pm φ f.1.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr f.1.den_ne_zero
  have hh0 : pm φ (ppH f g) ≠ 0 := (pm_eq_zero_iff φ _).not.mpr (ppH_ne_zero f g)
  have hhk : φk (pm φ (ppH f g)) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  have hdk : φk (pm φ f.1.den) ≠ 0 := RatFunc.algebraMap_ne_zero hd0
  refine (normalDenom_eq_iff (Polynomial.C (φ η₀)) (psiF φ f)
    (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i)) (φk p / φk (pm φ (ppH f g)))
    hd0 hh0).mpr ?_
  have hyh : φk p / φk (pm φ (ppH f g)) * φk (pm φ (ppH f g)) = φk p := by field_simp
  have hb : φk (pm φ f.1.den * pm φ (ppH f g)) * psiF φ f -
      φk (pm φ f.1.den * Differential.implicitDeriv (Polynomial.C (φ η₀)) (pm φ (ppH f g))) =
      φk (pm φ (ppB η₀ f g)) := by
    rw [ppB, pm_sub, pm_mul, pm_mul, pm_polyDM φ hD, pm_C, psiF_apply, rm_eq]
    simp only [map_mul, map_sub]
    field_simp
  have hG : ∀ i, rm φ (ppG f g i) = φk (pm φ f.1.den * pm φ (ppH f g) ^ 2) * psiF φ (g i) := by
    intro i
    rw [ppG, rm_eq, psiF_apply, rm_eq]
    simp only [pm_mul, pm_pow, map_mul, map_pow]
    ring
  rw [hyh, hb, show pm φ f.1.den * pm φ (ppH f g) = pm φ (ppA f g) by rw [ppA, pm_mul], heq]
  simp only [hG, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The primitive level's front end and core answer** (S2 at a primitive level, before weak
normalization), given LimitedIntegrate and P9b one level down that answer, and a level below
that answers with checked answers. -/
theorem paramPrimX0_isSome (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (pm φ (Kind.prim.tp η₀)))
    (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β, ∃ r qs, li α β = some (r, qs) ∧ r ≠ .fail)
    (ld : K → Option (LogDerivAns K × List Q)) (hld : ∀ α, ld α ≠ none)
    (hldy : ∀ α z qs, ld α = some (.yes z, qs) → z ≠ 0 ∧ α = z′ / z)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) :
    ∃ r, paramPrimX0 η₀ li ld below f g = some r := by
  classical
  rw [paramPrimX0_eq_alt]
  unfold paramPrimX0Alt
  simp only [ppH_ne_zero f g, ↓reduceIte]
  obtain ⟨⟨ans1, q1⟩, h1⟩ : ∃ r, ppO1 η₀ f g li = some r := by
    unfold ppO1
    split_ifs
    · exact intLimFrom_isSome li hli _ _
    · exact ⟨_, rfl⟩
  obtain ⟨⟨ansL, qL⟩, hL⟩ : ∃ r, ppOL η₀ f g ld = some r := by
    unfold ppOL
    split_ifs
    · exact Option.ne_none_iff_exists'.mp (hld _)
    · exact ⟨_, rfl⟩
  obtain ⟨⟨ans2, q2⟩, h2⟩ : ∃ r, ppO2 η₀ f g li ansL = some r := by
    cases ansL with
    | yes z =>
      have hz : ld (ppR1 η₀ f g) = some (.yes z, qL) := by
        unfold ppOL at hL
        split_ifs at hL
        · exact hL
        · cases hL
      have hck := hldy _ z qL hz
      unfold ppO2
      simp only [hck, not_true_eq_false, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
      exact intLimFrom_isSome li hli _ _
    | no => exact ⟨_, rfl⟩
  rw [h1, hL]
  dsimp only
  rw [h2]
  dsimp only
  have ha0 : ppA f g ≠ 0 := by
    intro h0
    have h1 := congrArg (pm φ) h0
    rw [ppA, pm_mul, pm_zero] at h1
    exact mul_ne_zero ((pm_eq_zero_iff φ _).not.mpr f.1.den_ne_zero)
      ((pm_eq_zero_iff φ _).not.mpr (ppH_ne_zero f g)) h1
  obtain ⟨r, hr⟩ := coreG_isSome φ hD Kind.prim η₀ below hbelow hnc f g _
    (primFront_back φ hD η₀ f g _) ha0 (ppH_ne_zero f g)
  rw [hr]
  exact ⟨_, rfl⟩

/-- `paramPrimX0`'s answers pass `ansCheckX` (any `K`). -/
theorem paramPrimX0_ansCheckG (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : paramPrimX0 η₀ li ld below f g = some (a, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (Kind.prim.tp η₀)⟩
    ansCheckX f g a = true := by
  obtain ⟨-, ans1, q1, ansL, qL, ans2, q2, r, -, -, -, hr, rfl, -⟩ :=
    paramPrimX0_eq_some η₀ f g li ld below a qs h
  exact coreG_ansCheck Kind.prim η₀ _ below f g r.1 r.2 hr

/-- **S2 at a primitive level** (`paramPrimX`: weak normalization, then `paramPrimX0`), with
checked answers. -/
theorem paramPrimX_isSome [FastResultant K] (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (pm φ (Kind.prim.tp η₀)))
    (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β, ∃ r qs, li α β = some (r, qs) ∧ r ≠ .fail)
    (ld : K → Option (LogDerivAns K × List Q)) (hld : ∀ α, ld α ≠ none)
    (hldy : ∀ α z qs, ld α = some (.yes z, qs) → z ≠ 0 ∧ α = z′ / z)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hbelow : ∀ b' M rhs, ∃ a qs, below b' M rhs = some (a, qs) ∧ ansCheckX b' rhs a = true)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) :
    letI : Differential (Frac K) := ⟨Frac.derivation (Kind.prim.tp η₀)⟩
    ∃ a qs, paramPrimX η₀ li ld below f g = some (a, qs) ∧ ansCheckX f g a = true := by
  have hq0 : (weakNormWitG (CPolynomial.C η₀) (splitWit (CPolynomial.C η₀)) f).1 ≠ 0 :=
    weakNormWitG_fst_ne_zero _ _ (fun _ hd => hd) _
  have e : paramPrimX η₀ li ld below f g = viaWeak (CPolynomial.C η₀)
      (weakNormWitG (CPolynomial.C η₀) (splitWit (CPolynomial.C η₀)) f).1
      (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') f g := rfl
  have hsolve : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ (f' : Frac K) (M : ℕ) (g' : Fin M → Frac K), ∃ a qs,
        paramPrimX0 η₀ li ld below f' g' = some (a, qs) ∧ ansCheckX f' g' a = true := by
    intro f' M g'
    obtain ⟨⟨a, qs⟩, ha⟩ := paramPrimX0_isSome φ hD η₀ hnc li hli ld hld hldy below hbelow f' g'
    exact ⟨a, qs, ha, paramPrimX0_ansCheckG η₀ li ld below f' g' a qs ha⟩
  rw [e]
  exact viaWeak_isSome (Q := Q) _ _ hq0 (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') hsolve f g

end Prim

end Risch.P11b
