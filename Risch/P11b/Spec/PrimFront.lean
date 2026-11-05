import Risch.P11b.Spec.ExpLevel

/-!
# P11b: the front end of a primitive level (`paramPrimX0`), with named pieces

`paramPrimX0` restated with named pieces (`paramPrimX0_eq_alt`, by `rfl`), and what it returning
`some` means (`paramPrimX0_eq_some`).
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

section Named

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  (η₀ : K) (f : Frac K) {m : ℕ} (g : Fin m → Frac K)

def ppE : Poly K := lcmL fun i => (g i).1.den
def ppH : Poly K :=
  monicP (CPolynomial.divR (CPolynomial.gcdU (ppE g) (CPolynomial.derivative (ppE g)))
    (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (ppE g))
      (CPolynomial.derivative (CPolynomial.gcdU f.1.den (ppE g)))))
def ppA : Poly K := f.1.den * ppH f g
def ppB : Poly K := ppH f g * f.1.num - f.1.den * Poly.polyDM (CPolynomial.C η₀) (ppH f g)
def ppG : Fin m → RatFn K := fun i =>
  ⟨f.1.den * ppH f g ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
def ppQp : Fin m → Poly K := fun i =>
  CPolynomial.divR ((ppG f g i).num * CPolynomial.divR (lcmL fun i => (ppG f g i).den)
    (ppG f g i).den) (lcmL fun i => (ppG f g i).den)
def ppR1 : K := -(ppB η₀ f g).leadingCoeff / (ppA f g).leadingCoeff

def ppO1 (li : K → K → Option (LIAnswer K × List Q)) : Option (IntLimAns K × List Q) :=
  if ppB η₀ f g ≠ 0 ∧ ((ppB η₀ f g).natDegree : ℤ) = (ppA f g).natDegree - 1 then
    intLimFrom li (ppR1 η₀ f g) η₀ else some (.no, [])

def ppOL (ld : K → Option (LogDerivAns K × List Q)) : Option (LogDerivAns K × List Q) :=
  if ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree then ld (ppR1 η₀ f g)
  else some (.no, [])

def ppAlpha2 (z : K) : K :=
  -(ppA f g * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) +
    ppB η₀ f g * CPolynomial.C z).leadingCoeff / (z * (ppA f g).leadingCoeff)

def ppO2 (li : K → K → Option (LIAnswer K × List Q)) :
    LogDerivAns K → Option (IntLimAns K × List Q)
  | .yes z => if ¬ (z ≠ 0 ∧ ppR1 η₀ f g = z′ / z) then none else
      intLimFrom li (ppAlpha2 η₀ f g z) η₀
  | .no => some (.no, [])

def paramPrimX0Alt (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) :
    Option (ParamRdeAns (Frac K) m × List Q) :=
  if ppH f g = 0 then none else
  match ppO1 η₀ f g li, ppOL η₀ f g ld with
  | some (ans1, q1), some (ansL, qL) =>
    match ppO2 η₀ f g li ansL with
    | some (ans2, q2) =>
      (coreG .prim η₀ below f g ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g,
        (boundPrimX (ppA f g) (ppB η₀ f g) (maxDeg (ppQp f g)) ans1 ansL ans2).toNat⟩).map
        fun r => (r.1, q1 ++ qL ++ q2 ++ r.2)
    | none => none
  | _, _ => none

theorem paramPrimX0_eq_alt (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) :
    paramPrimX0 η₀ li ld below f g = paramPrimX0Alt η₀ f g li ld below := by
  unfold paramPrimX0 paramPrimX0Alt
  rfl

theorem paramPrimX0_eq_some (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : paramPrimX0 η₀ li ld below f g = some (a, qs)) :
    ppH f g ≠ 0 ∧ ∃ ans1 q1 ansL qL ans2 q2 r, ppO1 η₀ f g li = some (ans1, q1) ∧
      ppOL η₀ f g ld = some (ansL, qL) ∧ ppO2 η₀ f g li ansL = some (ans2, q2) ∧
      coreG .prim η₀ below f g ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g,
        (boundPrimX (ppA f g) (ppB η₀ f g) (maxDeg (ppQp f g)) ans1 ansL ans2).toNat⟩ = some r ∧
      a = r.1 ∧ qs = q1 ++ qL ++ q2 ++ r.2 := by
  rw [paramPrimX0_eq_alt] at h
  unfold paramPrimX0Alt at h
  by_cases hh : ppH f g = 0
  · rw [if_pos hh] at h; cases h
  rw [if_neg hh] at h
  refine ⟨hh, ?_⟩
  split at h
  · rename_i ans1 q1 ansL qL h1 hL
    split at h
    · rename_i ans2 q2 h2
      obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hre
      obtain ⟨rfl, rfl⟩ := hre
      exact ⟨ans1, q1, ansL, qL, ans2, q2, r, h1, hL, h2, hr, rfl, rfl⟩
    · cases h
  · cases h

end Named

section Model

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- Answers mapped to the model. -/
def _root_.Risch.Rde.IntLimAns.mapR {k' : Type*} [Field k'] (ψ : K →+* k') :
    IntLimAns K → IntLimAns k'
  | .yes m z => .yes m (ψ z)
  | .no => .no

def _root_.Risch.Rde.LogDerivAns.mapR {k' : Type*} [Field k'] (ψ : K →+* k') :
    LogDerivAns K → LogDerivAns k'
  | .yes z => .yes (ψ z)
  | .no => .no

theorem boundPrimX_pm (a b : Poly K) (dc : ℕ) (ans1 : IntLimAns K) (ansL : LogDerivAns K)
    (ans2 : IntLimAns K) :
    boundPrim (pm φ a) (pm φ b) dc (ans1.mapR φ) (ansL.mapR φ) (ans2.mapR φ) =
      boundPrimX a b dc ans1 ansL ans2 := by
  unfold boundPrimX boundPrim
  have hb : (pm φ b = 0) ↔ b = 0 := pm_eq_zero_iff φ b
  simp only [natDegree_pm, ne_eq, hb]
  split_ifs <;> (try cases ans1) <;> (try cases ansL) <;> (try cases ans2) <;> rfl

/-- `pm` of the executable `h`: a unit multiple of `hNDn D E` (any `K`). -/
theorem pm_hExecG (dn en : Poly K) (hdn : dn ≠ 0) (hen : en ≠ 0) :
    let p := CPolynomial.gcdU dn en
    let hx := CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
      (CPolynomial.gcdU p (CPolynomial.derivative p))
    hx ≠ 0 ∧ pm φ hx = hNDn (pm φ dn) (pm φ en) := by
  intro p hx
  have hpm : pm φ hx = hNDn (pm φ dn) (pm φ en) := by
    simp only [hx, p, hNDn, pm_divR, pm_gcdU, pm_derivative]
  refine ⟨fun h0 => ?_, hpm⟩
  have := hNDn_ne_zero ((pm_eq_zero_iff φ dn).not.mpr hdn) ((pm_eq_zero_iff φ en).not.mpr hen)
  rw [← hpm, h0, pm_zero] at this
  exact this rfl

/-- A fraction with no poles is a polynomial. -/
theorem eq_poly_of_val {x : RatFunc k}
    (h : ∀ (π : k[X]) (hπ : Irreducible π), valuationAt hπ x ≤ 1) : x = φk x.num := by
  have hd1 : x.denom = 1 := by
    by_contra hne
    have hnu : ¬ IsUnit x.denom := fun hu => hne ((RatFunc.monic_denom x).isUnit_iff.mp hu)
    obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (RatFunc.denom_ne_zero x)
    exact (valuation_le_one_iff hπ x).mp (h π hπ) hπd
  conv_lhs => rw [← RatFunc.num_div_denom x, hd1, map_one, div_one]

/-- **The primitive front end establishes `CoreFront`** (p.219 with every irreducible normal,
p.227), given the answers' correctness in the model. -/
theorem primFront_spec (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (Polynomial.C (φ η₀))) (hη₀ : ∀ v : k, v′ ≠ φ η₀)
    (li : K → K → Option (LIAnswer K × List Q)) (ld : K → Option (LogDerivAns K × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (hwn : IsWeaklyNormalized (Polynomial.C (φ η₀)) (psiF φ f)) (hh : ppH f g ≠ 0)
    (ans1 : IntLimAns K) (ansL : LogDerivAns K) (ans2 : IntLimAns K)
    (h1 : ppB η₀ f g ≠ 0 → ((ppB η₀ f g).natDegree : ℤ) = (ppA f g).natDegree - 1 →
      (ans1.mapR φ).Correct (φ (ppR1 η₀ f g)) (φ η₀))
    (hL : ppB η₀ f g ≠ 0 → (ppB η₀ f g).natDegree = (ppA f g).natDegree →
      (ansL.mapR φ).Correct (φ (ppR1 η₀ f g)))
    (h2 : ppB η₀ f g ≠ 0 → (ppB η₀ f g).natDegree = (ppA f g).natDegree → ∀ z, ansL = .yes z →
      (ans2.mapR φ).Correct (φ (ppAlpha2 η₀ f g z)) (φ η₀)) :
    CoreFront φ (Kind.prim.tp η₀) f g ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g,
      (boundPrimX (ppA f g) (ppB η₀ f g) (maxDeg (ppQp f g)) ans1 ansL ans2).toNat⟩ := by
  have hpη : pm φ (Kind.prim.tp η₀) = Polynomial.C (φ η₀) := by simp [Kind.tp, pm_C]
  intro c y hc hy
  have hy' : (Δ (Polynomial.C (φ η₀))) y + psiF φ f * y =
      ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i) := by
    rw [← hpη]; exact hy
  simp only [hpη]
  have hfden0 : f.1.den ≠ 0 := f.1.den_ne_zero
  have he0 : ppE g ≠ 0 := lcmL_ne_zero (fun i => (g i).1)
  have hD0 : pm φ f.1.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hfden0
  have hE0 : pm φ (ppE g) ≠ 0 := (pm_eq_zero_iff φ _).not.mpr he0
  obtain ⟨hx0, hpmx⟩ := pm_hExecG φ f.1.den (ppE g) hfden0 he0
  have hlc0 : (CPolynomial.divR (CPolynomial.gcdU (ppE g) (CPolynomial.derivative (ppE g)))
      (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (ppE g))
        (CPolynomial.derivative (CPolynomial.gcdU f.1.den (ppE g))))).leadingCoeff ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr ((pm_eq_zero_iff φ _).not.mpr hx0)
    rw [leadingCoeff_pm] at this
    exact fun h => this (by rw [h, map_zero])
  have hpmh : pm φ (ppH f g) = hNDn (pm φ f.1.den) (pm φ (ppE g)) *
      Polynomial.C (φ (CPolynomial.divR (CPolynomial.gcdU (ppE g)
        (CPolynomial.derivative (ppE g))) (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (ppE g))
          (CPolynomial.derivative (CPolynomial.gcdU f.1.den (ppE g))))).leadingCoeff)⁻¹ := by
    unfold ppH; rw [pm_monicP φ _ hx0, hpmx]
  have hh0' : pm φ (ppH f g) ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hh
  have hfr := rm_num_denom_of_isReduced φ f.1 f.2
  have hfd : (psiF φ f).denom = pm φ f.1.den := by rw [psiF_apply, hfr.2]
  -- no poles anywhere (every irreducible is normal)
  have hloc : ∀ (π : k[X]) (hπ : Irreducible π),
      valuationAt hπ (y * φk (pm φ (ppH f g))) ≤ 1 := by
    intro π hπ
    have hπn : IsNormalPoly (Polynomial.C (φ η₀)) π :=
      (Irreducible.coprime_iff_not_dvd hπ).mpr (not_dvd_implicitDeriv_of_primitive (φ η₀) hnc hπ)
    obtain ⟨d, -, hd⟩ := val_eq_exp_of_ne_zero hπ hD0
    obtain ⟨e, -, he⟩ := val_eq_exp_of_ne_zero hπ hE0
    have hδ : valuationAt hπ (φk (psiF φ f).denom) = exp (-d) := by rw [hfd, hd]
    have hgε : valuationAt hπ (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i)) ≤ exp e := by
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      refine (mul_le_of_le_one_left' (val_const_le_one hπ _)).trans ?_
      have hgi := rm_num_denom_of_isReduced φ (g i).1 (g i).2
      have hdvd : pm φ (g i).1.den ∣ pm φ (ppE g) := by
        obtain ⟨u, hu⟩ := den_dvd_lcmL (fun i => (g i).1) i
        exact ⟨u.map φ, by
          show (CPolynomial.toPoly (ppE g)).map φ = (CPolynomial.toPoly (g i).1.den).map φ * u.map φ
          rw [show CPolynomial.toPoly (ppE g) = _ from hu, Polynomial.map_mul]⟩
      have hden0 : pm φ (g i).1.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr (g i).1.den_ne_zero
      have hve : valuationAt hπ (φk (pm φ (ppE g))) ≤ valuationAt hπ (φk (pm φ (g i).1.den)) := by
        obtain ⟨u, hu⟩ := hdvd
        rw [hu, map_mul, map_mul]
        exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hπ _)
      have hvd0 : valuationAt hπ (φk (pm φ (g i).1.den)) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (RatFunc.algebraMap_ne_zero hden0)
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
      (φk (pm φ (ppH f g))) (valuation_algebraMap_le_one hπ _) fun n hn hne => ?_
    rw [hpmh, val_mul_C hπ (inv_ne_zero ((map_ne_zero φ).mpr hlc0)),
      (val_hNDn hD0 hE0 hπ hd he).1, exp_le_exp]
    omega
  set q := y * φk (pm φ (ppH f g)) with hqdef
  have hq := eq_poly_of_val hloc
  -- the equation for `q`
  have hND := (normalDenom_eq_iff (Polynomial.C (φ η₀)) (psiF φ f)
    (∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i)) y hD0 hh0').mp hy'
  have hDk : φk (pm φ f.1.den) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hb : φk (pm φ f.1.den * pm φ (ppH f g)) * psiF φ f -
      φk (pm φ f.1.den * Differential.implicitDeriv (Polynomial.C (φ η₀)) (pm φ (ppH f g))) =
      φk (pm φ (ppB η₀ f g)) := by
    rw [ppB, pm_sub, pm_mul, pm_mul, pm_polyDM φ hD, pm_C, psiF_apply, rm_eq]
    simp only [map_mul, map_sub]
    field_simp
  rw [hb, ← hqdef] at hND
  have heqP : φk (pm φ (ppA f g)) * (Δ (Polynomial.C (φ η₀))) (φk q.num) +
      φk (pm φ (ppB η₀ f g)) * φk q.num =
      ∑ i, algebraMap k (RatFunc k) (c i) * rm φ (ppG f g i) := by
    rw [← hq, ppA, pm_mul, hND, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ppG, rm_eq, psiF_apply, rm_eq]
    simp only [pm_mul, pm_pow, map_mul, map_pow]
    ring
  have hyq : y = φk q.num / φk (pm φ (ppH f g)) := by
    rw [← hq, hqdef, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hh0')]
  -- LinearConstraints, then the bound (p.227)
  have hlcc := linCons_lcm (ppG f g)
  obtain ⟨qd', hd0, hqd, hdiv, hr⟩ := linConsCheckX_map φ _ _ _ _ _ hlcc
  obtain ⟨-, -, hpoly⟩ := (linearConstraints_sound (Polynomial.C (φ η₀)) (pm φ (ppA f g))
    (pm φ (ppB η₀ f g)) (fun i => rm φ (ppG f g i)) _ hd0 qd' hqd _ _ hdiv hr c q.num).mp
      ⟨hc, heqP⟩
  have hA0 : pm φ (ppA f g) ≠ 0 := by rw [ppA, pm_mul]; exact mul_ne_zero hD0 hh0'
  have hcdeg : (∑ i, Polynomial.C (c i) * pm φ (ppQp f g i)).natDegree ≤ maxDeg (ppQp f g) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pm]
    exact Finset.le_sup (f := fun i => (ppQp f g i).natDegree) (Finset.mem_univ i)
  have hr1 : -(pm φ (ppB η₀ f g)).leadingCoeff / (pm φ (ppA f g)).leadingCoeff =
      φ (ppR1 η₀ f g) := by
    rw [ppR1, leadingCoeff_pm, leadingCoeff_pm, map_div₀, map_neg]
  have hbd := boundPrim_sound (φ η₀) hη₀ (pm φ (ppA f g)) (pm φ (ppB η₀ f g)) _ hA0
    (maxDeg (ppQp f g)) hcdeg (ans1.mapR φ)
    (fun hb0 hdeg => by
      rw [hr1]
      exact h1 (fun h => hb0 (by rw [h, pm_zero])) (by rwa [natDegree_pm, natDegree_pm] at hdeg))
    (ansL.mapR φ)
    (fun hb0 hdeg => by
      rw [hr1]
      exact hL (fun h => hb0 (by rw [h, pm_zero])) (by rwa [natDegree_pm, natDegree_pm] at hdeg))
    (ans2.mapR φ)
    (fun hb0 hdeg z hz => by
      cases ansL with
      | no => cases hz
      | yes z0 =>
        cases hz
        have := h2 (fun h => hb0 (by rw [h, pm_zero]))
          (by rwa [natDegree_pm, natDegree_pm] at hdeg) z0 rfl
        convert this using 2
        rw [ppAlpha2, map_div₀, map_neg, map_mul, ← leadingCoeff_pm, ← leadingCoeff_pm, pm_add,
          pm_mul, pm_mul, pm_polyDM φ hD, pm_C, pm_C])
    q.num hpoly
  rw [boundPrimX_pm] at hbd
  refine ⟨q.num, ?_, hyq, hc, heqP⟩
  rcases hbd with h0 | hle
  · exact Or.inl h0
  · exact Or.inr (by omega)

end Model

end Risch.P11b
