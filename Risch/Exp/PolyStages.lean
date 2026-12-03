import Risch.Exp.Cancel
import Risch.Rde.NoCancel
import Risch.Rde.Spde
import Risch.Run.Witness
import Risch.Rde.NormalDenom
import Risch.Run.ResultantSide
import Risch.Rational.Integrate
import Risch.Rational.NoRootMod

/-!
# P11a item 2: P8's polynomial stages, executable, at an exp level (`Dt = η₀·t`)

* **NoCancel1** (p.208): `noCancel1X` on `Poly K`; `noCancel1X_agree` (it computes P8's
  `noCancel1` with `η = η₀·t`, through `toPoly`).
* **SPDE** (p.203): the executable witness `SpdeEvX`, its check, `SpdeEvX.check_map` (a passing check
  is P8's `SpdeEv.Check` on the image under any `φ : K →+* L`), and the producer `spdeWit`
  (unverified; its output is checked).
-/

namespace Risch.Exp

open Polynomial Risch Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

/-! ## NoCancel1 (p.208) -/

/-- **PolyRischDENoCancel1 (p.208), executable** with `D = dPolyX η₀` (`Dt = η₀·t`). -/
def noCancel1X (η₀ : K) (b c : Poly K) (n : ℤ) : Option (Poly K) :=
  if c = 0 then some 0
  else if h : n < 0 ∨ (c.natDegree : ℤ) - b.natDegree < 0 ∨ (c.natDegree : ℤ) - b.natDegree > n then
    none
  else
    let m : ℤ := (c.natDegree : ℤ) - b.natDegree
    let p := CompPoly.CPolynomial.C (c.leadingCoeff / b.leadingCoeff) * CompPoly.CPolynomial.X ^ m.toNat
    (noCancel1X η₀ b (c - dPolyX η₀ p - b * p) (m - 1)).map (· + p)
termination_by (n + 1).toNat
decreasing_by
  push Not at h
  omega

/-- **`noCancel1X` computes P8's `noCancel1`.** -/
theorem noCancel1X_agree (η₀ : K) (b : Poly K) :
    ∀ (c : Poly K) (n : ℤ),
      (noCancel1X η₀ b c n).map τ = noCancel1 (C η₀ * X) (τ b) (τ c) n := by
  suffices H : ∀ N : ℕ, ∀ (n : ℤ) (c : Poly K), (n + 1).toNat = N →
      (noCancel1X η₀ b c n).map τ = noCancel1 (C η₀ * X) (τ b) (τ c) n from
    fun c n => H _ n c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro n c hN
  rw [noCancel1X, noCancel1]
  have hc : (τ c = 0) ↔ c = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff c
  simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly, hc]
  split_ifs with h1 h2
  · simp
  · rfl
  · push Not at h2
    have hp : τ (CompPoly.CPolynomial.C (c.leadingCoeff / b.leadingCoeff) *
        CompPoly.CPolynomial.X ^ ((c.natDegree : ℤ) - b.natDegree).toNat) =
        C (c.leadingCoeff / b.leadingCoeff) * X ^ ((c.natDegree : ℤ) - b.natDegree).toNat := by
      rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
    set pX := CompPoly.CPolynomial.C (c.leadingCoeff / b.leadingCoeff) *
      CompPoly.CPolynomial.X ^ ((c.natDegree : ℤ) - b.natDegree).toNat with hpX
    have hnew : τ (c - dPolyX η₀ pX - b * pX) =
        τ c - (𝒟 (C η₀ * X)) (τ pX) - τ b * τ pX := by
      rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_sub,
        CompPoly.CPolynomial.toPoly_mul, toPoly_dPolyX]
    rw [← hp, ← hnew, ← IH _ (by omega) _ _ rfl, Option.map_map, Option.map_map]
    congr 1
    funext q
    simp only [Function.comp, CompPoly.CPolynomial.toPoly_add]

/-! ## SPDE (p.203) -/

/-- The executable SPDE witness: `g = gcd(a, b)`, `c = g·qc`, `qc = (a/g)·z + (b/g)·r`, `deg r < deg (a/g)`. -/
structure SpdeEvX (K : Type*) [Field K] where
  g : GcdEvX K
  qc : Poly K
  r : Poly K
  z : Poly K

def SpdeEvX.check (a b c : Poly K) (e : SpdeEvX K) : Bool :=
  e.g.check a b && decide (c = e.g.g * e.qc) && decide (e.qc = e.g.qa * e.z + e.g.qb * e.r) &&
    decide (e.r = 0 ∨ e.r.natDegree < e.g.qa.natDegree)

variable {L : Type*} [Field L]

/-- The witness on the model, through `φ`. -/
noncomputable def SpdeEvX.toModel (φ : K →+* L) (e : SpdeEvX K) : SpdeEv L :=
  ⟨e.g.toModel φ, pm φ e.qc, pm φ e.r, pm φ e.z⟩

/-- **A passing check is P8's `SpdeEv.Check` on the image** (any field hom `φ`). -/
theorem SpdeEvX.check_map (φ : K →+* L) (a b c : Poly K) (e : SpdeEvX K)
    (h : e.check a b c = true) : (e.toModel φ).Check (pm φ a) (pm φ b) (pm φ c) := by
  simp only [SpdeEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, h1⟩, h2⟩, h3⟩ := h
  refine ⟨(GcdEvX.check_map φ a b e.g hg).1, ?_, ?_, ?_⟩
  · show pm φ c = pm φ e.g.g * pm φ e.qc; rw [h1, pm_mul]
  · show pm φ e.qc = pm φ e.g.qa * pm φ e.z + pm φ e.g.qb * pm φ e.r
    rw [h2, pm_add, pm_mul, pm_mul]
  · show pm φ e.r = 0 ∨ (pm φ e.r).natDegree < (pm φ e.g.qa).natDegree
    rw [natDegree_pm, natDegree_pm, pm_eq_zero_iff]; exact h3

/-- **The SPDE witness producer** (unverified; `SpdeEvX.check` decides whether it is used). From
`s·a + t·b = g`: `s·(a/g) + t·(b/g) = 1`, so `r = t·qc mod (a/g)` and `z = (qc − (b/g)·r)/(a/g)`. -/
def spdeWit (a b c : Poly K) : SpdeEvX K :=
  let g := gcdWit a b
  let qc := CompPoly.CPolynomial.divR c g.g
  let r := CompPoly.CPolynomial.modU (g.t * qc) g.qa
  let z := CompPoly.CPolynomial.divR (qc - g.qb * r) g.qa
  ⟨g, qc, r, z⟩

/-! ## The normal denominator (p.185), executable witness -/

/-- For a reduced representative, the image's denominator is the image of its denominator. -/
theorem rm_denom_of_reduced (φ : K →+* L) (f : Frac K) : (rm φ f.1).denom = pm φ f.1.den := by
  have hcop : IsCoprime (pm φ f.1.num) (pm φ f.1.den) :=
    (Risch.Poly.isCoprime_of_gcdMonic_eq_one f.2.2).map (Polynomial.mapRingHom φ)
  have hmon : (pm φ f.1.den).Monic :=
    ((CompPoly.CPolynomial.monic_toPoly_iff f.1.den).mp f.2.1).map φ
  rw [rm_eq]
  exact (num_denom_div_of_isCoprime hcop hmon).2

/-- For a reduced representative, the image's numerator is the image of its numerator. -/
theorem rm_num_of_reduced (φ : K →+* L) (f : Frac K) : (rm φ f.1).num = pm φ f.1.num := by
  have hcop : IsCoprime (pm φ f.1.num) (pm φ f.1.den) :=
    (Risch.Poly.isCoprime_of_gcdMonic_eq_one f.2.2).map (Polynomial.mapRingHom φ)
  have hmon : (pm φ f.1.den).Monic :=
    ((CompPoly.CPolynomial.monic_toPoly_iff f.1.den).mp f.2.1).map φ
  rw [rm_eq]
  exact (num_denom_div_of_isCoprime hcop hmon).1

/-- The executable normal-denominator witness (P8's `NormalDenomEv`). -/
structure NormalDenomEvX (K : Type*) [Field K] where
  sd : SplitEvX K
  se : SplitEvX K
  c₀ : GcdEvX K
  c₁ : GcdEvX K
  c₂ : GcdEvX K
  h : Poly K

def NormalDenomEvX.check (η : Poly K) (f g : Frac K) (e : NormalDenomEvX K) : Bool :=
  e.sd.check η f.1.den && e.se.check η g.1.den && e.c₀.check e.sd.dn e.se.dn &&
    e.c₁.check e.se.dn (Poly.polyDM η e.se.dn) && e.c₂.check e.c₀.g (Poly.polyDM η e.c₀.g) &&
    decide (e.c₁.g = e.h * e.c₂.g)

noncomputable def NormalDenomEvX.toModel (φ : K →+* L) (e : NormalDenomEvX K) : NormalDenomEv L :=
  ⟨e.sd.toModel φ, e.se.toModel φ, e.c₀.toModel φ, e.c₁.toModel φ, e.c₂.toModel φ, pm φ e.h⟩

/-- **A passing check is P8's `NormalDenomEv.Check` on the image** (a differential field hom). -/
theorem NormalDenomEvX.check_map [Differential L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′)
    (η : Poly K) (f g : Frac K) (e : NormalDenomEvX K) (h : e.check η f g = true) :
    (e.toModel φ).Check (pm φ η) (rm φ f.1) (rm φ g.1) := by
  simp only [NormalDenomEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨?_, ?_, (GcdEvX.check_map φ _ _ _ h3).1, ?_, ?_, ?_⟩
  · rw [rm_denom_of_reduced]; exact SplitEvX.check_map φ hD η _ _ h1
  · rw [rm_denom_of_reduced]; exact SplitEvX.check_map φ hD η _ _ h2
  · have := (GcdEvX.check_map φ _ _ _ h4).1
    rwa [pm_polyDM φ hD] at this
  · have := (GcdEvX.check_map φ _ _ _ h5).1
    rwa [pm_polyDM φ hD] at this
  · show pm φ e.c₁.g = pm φ e.h * pm φ e.c₂.g; rw [h6, pm_mul]

/-! ## Producers at an exp level (unverified; every output is checked) -/

/-- **The exp-level splitting** `d = tᵏ·d_n` (`t` is the only special irreducible when `η₀` is
regular, Thm 5.1.2): `d_s = tᵏ` with `D(tᵏ) = tᵏ·(k·η₀)`, `d_n = d/tᵏ`, `s` the squarefree part of
`d_n`, and Bézout `u·s + v·Ds = 1` for `s` normal. -/
def splitWitExp (η₀ : K) (d : Poly K) : SplitEvX K :=
  let η := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
  let k := ordX d
  let ds := CompPoly.CPolynomial.X ^ k
  let dn := CompPoly.CPolynomial.divR d ds
  let s := CompPoly.CPolynomial.divR dn (CompPoly.CPolynomial.gcdU dn (CompPoly.CPolynomial.derivative dn))
  let N := dn.natDegree
  let G := gcdWit s (Poly.polyDM η s)
  ⟨ds, dn, s, CompPoly.CPolynomial.divR dn s, N, CompPoly.CPolynomial.divR (s ^ N) dn, G.s, G.t,
    CompPoly.CPolynomial.C ((k : K) * η₀)⟩

/-- **The normal-denominator witness** for `Dy + f·y = g` (RdeNormalDenominator, p.185), for a
derivation `Dt = tp` and a splitting producer: `p = gcd(d_n, e_n)`, `h = gcd(e_n, De_n)/gcd(p, Dp)`. -/
def ndWitG (tp : Poly K) (split : Poly K → SplitEvX K) (f g : Frac K) : NormalDenomEvX K :=
  let sd := split f.1.den
  let se := split g.1.den
  let c₀ := gcdWit sd.dn se.dn
  let c₁ := gcdWit se.dn (Poly.polyDM tp se.dn)
  let c₂ := gcdWit c₀.g (Poly.polyDM tp c₀.g)
  ⟨sd, se, c₀, c₁, c₂, CompPoly.CPolynomial.divR c₁.g c₂.g⟩

/-- The normal-denominator witness at an exp level. -/
def ndWitExp (η₀ : K) (f g : Frac K) : NormalDenomEvX K :=
  ndWitG (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (splitWitExp η₀) f g

/-! ## "No positive integer root", executable -/

/-- Cauchy's bound, executable (`cauchyBound` on `toPoly`). -/
def cauchyBoundX (r : Poly ℚ) : ℕ :=
  ⌈(∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff|)⌉₊ + 1

/-- `r ≠ 0`, and `r(n) ≠ 0` for `1 ≤ n ≤ B` (P8's `NoPosIntRootQ`, executable). -/
def noPosIntRootX (r : Poly ℚ) : Bool :=
  decide (r ≠ 0) && (List.range (cauchyBoundX r)).all fun i => decide (r.eval ((i + 1 : ℕ) : ℚ) ≠ 0)

theorem noPosIntRootX_iff (r : Poly ℚ) : noPosIntRootX r = true ↔ NoPosIntRootQ (τ r) := by
  have hb : cauchyBoundX r = Rde.cauchyBound (τ r) := by
    simp only [cauchyBoundX, Rde.cauchyBound, ← CompPoly.CPolynomial.natDegree_toPoly,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly, ← CompPoly.CPolynomial.coeff_toPoly]
  simp only [noPosIntRootX, NoPosIntRootQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, hb, CompPoly.CPolynomial.eval_toPoly, Ne,
    CompPoly.CPolynomial.toPoly_eq_zero_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    exact h i (by omega)
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun i hi => h (i + 1) ⟨by omega, by omega⟩⟩

/-! ## Weak normalization (Thm 6.1.1, p.182), executable witness -/

/-- The executable weak-normality witness (P8's `WeakNormEv`): the split of `den f`, the normal part
`d₁` with `f = a/d₁ + b/c` (`deg a < deg d₁`), `rs = gcd(r, r′)` for `r = res_t(d₁, a − z·Dd₁)`, and
"no positive integer root" of the squarefree part via `r₀ = A·r̄ + B·κ r̄`. -/
structure WeakNormEvX (K : Type*) [Field K] where
  sp : SplitEvX K
  g1 : GcdEvX K
  g2 : GcdEvX K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdEvX K
  r₀ : Poly ℚ
  A : Poly K
  B : Poly K

variable [CharZero K]

/-- The resultant the witness is about, computed. -/
def WeakNormEvX.res [FastResultant K] (η : Poly K) (e : WeakNormEvX K) : Poly K :=
  rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa

def WeakNormEvX.check [FastResultant K] (η : Poly K) (f : Frac K) (e : WeakNormEvX K) : Bool :=
  e.sp.check η f.1.den && e.g1.check e.sp.dn (Poly.polyDM η e.sp.dn) &&
    e.g2.check e.g1.qa e.g1.g && decide (f.1.den = e.g2.qa * e.c) &&
    decide (f.1.num = e.a * e.c + e.b * e.g2.qa) &&
    e.rs.check (e.res η) (CompPoly.CPolynomial.derivative (e.res η)) &&
    decide (toK K e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa) && noPosIntRootX e.r₀

noncomputable def WeakNormEvX.toModel (φ : K →+* L) (e : WeakNormEvX K) : WeakNormEv L :=
  ⟨e.sp.toModel φ, e.g1.toModel φ, e.g2.toModel φ, pm φ e.c, pm φ e.a, pm φ e.b, e.rs.toModel φ,
    ⟨CompPoly.CPolynomial.toPoly e.r₀, pm φ e.A, pm φ e.B⟩⟩

lemma pm_toK [CharZero L] (φ : K →+* L) (r : Poly ℚ) :
    pm φ (toK K r) = (CompPoly.CPolynomial.toPoly r).map (algebraMap ℚ L) := by
  rw [pm, toPoly_toK, Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

lemma pm_dz [Differential L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (p : Poly K) :
    pm φ (dz p) = Differential.mapCoeffs (pm φ p) := by
  rw [dz, pm_polyDM φ hD, pm_zero]
  simp [Differential.implicitDeriv]

lemma pm_res [FastResultant K] [Differential L] [CharZero L] (φ : K →+* L)
    (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (e : WeakNormEvX K) :
    pm φ (e.res η) = weakNormRes (pm φ η) (pm φ e.a) (pm φ e.g2.qa) := by
  rw [weakNormRes_eq, WeakNormEvX.res, rtResultantF_eq, pm,
    toPoly_rtResultantM' (CompPoly.CPolynomial.toPoly η) _ _ _ (Poly.toPoly_polyDM _ _),
    monoRTResultant_map φ φ.injective hD]
  rfl

/-- **The structural part of a passing check** (all but `r₀`'s two conjuncts) is P8's
`WeakNormEv.CheckCore` on the image (`check_map` split in place, E2-c: shared with the witness over
`K₀`, whose `r₀ ∈ K₀[z]`). -/
theorem WeakNormEvX.check_map_core [FastResultant K] [Differential L] [CharZero L] (φ : K →+* L)
    (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (f : Frac K) (e : WeakNormEvX K)
    (h : (e.sp.check η f.1.den && e.g1.check e.sp.dn (Poly.polyDM η e.sp.dn) &&
      e.g2.check e.g1.qa e.g1.g && decide (f.1.den = e.g2.qa * e.c) &&
      decide (f.1.num = e.a * e.c + e.b * e.g2.qa) &&
      e.rs.check (e.res η) (CompPoly.CPolynomial.derivative (e.res η))) = true) :
    (e.toModel φ).CheckCore (pm φ η) (rm φ f.1) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩ := h
  refine ⟨?_, ?_, (GcdEvX.check_map φ _ _ _ h3).1, ?_, ?_, ?_⟩
  · rw [rm_denom_of_reduced]; exact SplitEvX.check_map φ hD η _ _ h1
  · have := (GcdEvX.check_map φ _ _ _ h2).1
    rwa [pm_polyDM φ hD] at this
  · show (rm φ f.1).denom = pm φ e.g2.qa * pm φ e.c
    rw [rm_denom_of_reduced, h4, pm_mul]
  · show (rm φ f.1).num = pm φ e.a * pm φ e.c + pm φ e.b * pm φ e.g2.qa
    rw [rm_num_of_reduced, h5, pm_add, pm_mul, pm_mul]
  · have := (GcdEvX.check_map φ _ _ _ h7).1
    have hder : pm φ (CompPoly.CPolynomial.derivative (e.res η)) = derivative (pm φ (e.res η)) := by
      rw [pm, pm, CompPoly.CPolynomial.derivative_toPoly, Polynomial.derivative_map]
    rw [hder, pm_res φ hD η e] at this
    exact this

/-- **A passing check is P8's `WeakNormEv.Check` on the image.** -/
theorem WeakNormEvX.check_map [FastResultant K] [Differential L] [CharZero L] (φ : K →+* L)
    (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (f : Frac K) (e : WeakNormEvX K)
    (h : e.check η f = true) : (e.toModel φ).Check (pm φ η) (rm φ f.1) := by
  unfold WeakNormEvX.check at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hpre, h8⟩, h9⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := WeakNormEvX.check_map_core φ hD η f e hpre
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, (noPosIntRootX_iff e.r₀).mp h9⟩
  show (CompPoly.CPolynomial.toPoly e.r₀).map (algebraMap ℚ L) =
    pm φ e.A * pm φ e.rs.qa + pm φ e.B * Differential.mapCoeffs (pm φ e.rs.qa)
  rw [← pm_toK φ, of_decide_eq_true h8, pm_add, pm_mul, pm_mul, pm_dz φ hD]

/-- The weak-normality witness for `f` (unverified producer; `WeakNormEvX.check` decides), for
`Dt = tp` and a splitting producer. -/
def weakNormEvForG [FastResultant K] [ToRat K] (tp : Poly K) (split : Poly K → SplitEvX K)
    (f : Frac K) : WeakNormEvX K :=
  let sp := split f.1.den
  let g1 := gcdWit sp.dn (Poly.polyDM tp sp.dn)
  let g2 := gcdWit g1.qa g1.g
  let d₁ := g2.qa
  let c := CompPoly.CPolynomial.divR f.1.den d₁
  let bz := gcdWit c d₁
  let a := CompPoly.CPolynomial.modU (bz.s * f.1.num) d₁
  let b := CompPoly.CPolynomial.divR (f.1.num - a * c) d₁
  let r := rtResultantF a (Poly.polyDM tp d₁) d₁
  let rs := gcdWit r (CompPoly.CPolynomial.derivative r)
  let gk := gcdWit rs.qa (dz rs.qa)
  let r₀ := (readMonic gk.g).getD 1
  ⟨sp, g1, g2, c, a, b, rs, r₀, gk.s, gk.t⟩

/-- **Weak normalization** (Thm 6.1.1, unverified producer): `q` and the witness for
`f − Dq/q`, with `q = ∏ gcd(a − n·Dd₁, d₁)ⁿ` over the positive integer roots `n` of `r₀`. -/
def weakNormWitG [FastResultant K] [ToRat K] (tp : Poly K) (split : Poly K → SplitEvX K)
    (f : Frac K) : Poly K × WeakNormEvX K :=
  let e := weakNormEvForG tp split f
  -- all rational roots of `r₀`: the fast finder, then the complete `rationalRoots` on the deflated
  -- rest (as `integrateRational`); the fast finder alone missed residues `1, 1/P` (`P` the primorial
  -- of its primes; `Test/SpdeFuel.lean`), and the witness check then failed (`err`)
  let fast := Poly.fastRationalRoots e.r₀
  let p₁ := Poly.deflateRoots e.r₀ fast
  let slow := if p₁.natDegree = 0 ∨ (Poly.noRootPrime p₁).isSome then [] else Poly.rationalRoots p₁
  let ns : List ℚ := (fast ++ slow).dedup.filter fun (n : ℚ) => decide (0 < n ∧ n.den = 1)
  if ns.isEmpty then (1, e) else
  let d₁ := e.g2.qa
  let q := ns.foldl (fun (acc : Poly K) (n : ℚ) => acc * CompPoly.CPolynomial.gcdU
    (e.a - CompPoly.CPolynomial.C (n : K) * Poly.polyDM tp d₁) d₁ ^ n.num.toNat) 1
  let f' := f - Run.ofP (Poly.polyDM tp q) / Run.ofP q
  (q, weakNormEvForG tp split f')

/-- The weak-normality witness at an exp level. -/
def weakNormEvFor [FastResultant K] [ToRat K] (η₀ : K) (f : Frac K) : WeakNormEvX K :=
  weakNormEvForG (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (splitWitExp η₀) f

/-- Weak normalization at an exp level. -/
def weakNormWit [FastResultant K] [ToRat K] (η₀ : K) (f : Frac K) : Poly K × WeakNormEvX K :=
  weakNormWitG (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (splitWitExp η₀) f

end Risch.Exp
