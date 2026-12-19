import Risch.Loc.Spec
import Risch.Analytic.Tau

/-!
# Localization route, layer T: the exclusion polynomials and the checker (draft)
-/

set_option autoImplicit false


/-! # Layer T: the exclusion polynomial `D` and its soundness (statements for sign-off; proofs `sorry`)

`D : List (R k)` is the tool's output (a witness, rule 9c: any `D` passing the checks is sound). The
claim printed is "for every `a` with `d(a) ≠ 0` for each `d ∈ D`". `DRegT D T` is the certified
regularity: the four classes, read from `D` alone, never from `a₀`. -/

namespace Risch.Loc
open Risch Risch.FF Risch.Analytic Risch.S2 Polynomial
open scoped Differential

variable {k : ℕ}

/-- Products of elements of `D` and nonzero integers. -/
noncomputable def DMon (D : List (R k)) : Submonoid (R k) :=
  Submonoid.closure ({d | d ∈ D} ∪ {d | ∃ z : ℤ, z ≠ 0 ∧ d = MvPolynomial.C z})

/-- **LOC-D14.** `x ∈ FQ k` has a denominator in `DMon D` (so it is regular wherever `D` is
nonzero). -/
def DRegQ (D : List (R k)) (x : FQ k) : Prop :=
  ∃ p d : R k, d ∈ DMon D ∧ FQ.toFrac x = algebraMap (R k) (FQpair.Fk k) p / algebraMap (R k) (FQpair.Fk k) d
/-- **LOC-D14.** ... and also its numerator (so its value is nonzero wherever `D` is nonzero). -/
def DNZQ (D : List (R k)) (x : FQ k) : Prop :=
  ∃ p d : R k, p ∈ DMon D ∧ d ∈ DMon D ∧
    FQ.toFrac x = algebraMap (R k) (FQpair.Fk k) p / algebraMap (R k) (FQpair.Fk k) d

/-- One level's certified elements over certified coefficients `Rg`, with certified-nonzero
denominators `CQ`: `z = p/q`, coefficients certified, `q` certified. -/
def fracD {K : Type} [Field K] [DecidableEq K] (Rg : K → Prop) (CQ : K[X] → Prop) (z : Frac K) : Prop :=
  ∃ p q : K[X], (∀ i, Rg (p.coeff i)) ∧ (∀ i, Rg (q.coeff i)) ∧ CQ q ∧
    Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
/-- ... and nonzero: the numerator certified too. -/
def fracDNZ {K : Type} [Field K] [DecidableEq K] (Rg : K → Prop) (CQ : K[X] → Prop) (z : Frac K) : Prop :=
  ∃ p q : K[X], (∀ i, Rg (p.coeff i)) ∧ (∀ i, Rg (q.coeff i)) ∧ CQ p ∧ CQ q ∧
    Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q

/-- **LOC-D15. Certified regularity on a tower** (`.1`: regular, `.2`: regular with a nonzero germ),
classes 1–3 of the design:
* level 0 (class 1): coefficients in `DRegQ`, a polynomial certified nonzero by its leading
  coefficient in `DNZQ`;
* level `n+1`, denominators `q` in `t` either (class 2) a monomial `c·tᵐ` with `c` certified nonzero,
  and for a log step `t = log u` with `m > 0`, `D u` certified nonzero (`u` nonconstant, so `t ≢ 0`);
  or (class 3) a polynomial with level-0 coefficients and a level-0 certified-nonzero leading
  coefficient, over a step whose argument is level-0 and nonconstant (`b` certified and `D b`
  certified nonzero, resp. `u` and `D u` certified nonzero, at level 0; `b`'s clause added while
  proving LOC-T2, 2026-12-18: `D b` regular does not make `b` regular). -/
noncomputable def DRegT0 (D : List (R k)) : (LvlK (FQ k) 0 → Prop) × (LvlK (FQ k) 0 → Prop) :=
  let CQ : (FQ k)[X] → Prop := fun q => DNZQ D q.leadingCoeff
  (fracD (DRegQ D) CQ, fracDNZ (DRegQ D) CQ)

/-- Class 2: a monomial `c·tᵐ`, `c` certified nonzero, with the step's condition when `m > 0`. -/
def DMono {K : Type} [Field K] (P2 : K → Prop) (stepP : Prop) (q : K[X]) : Prop :=
  ∃ c m, P2 c ∧ q = Polynomial.C c * Polynomial.X ^ m ∧ (0 < m → stepP)

/-- Class 3: level-`0` coefficients, a level-`0` certified-nonzero leading coefficient, and the
step's condition. -/
def DOne {n : ℕ} (P01 P02 : LvlK (FQ k) 0 → Prop) (stepP : Prop) (q : (LvlK (FQ k) n)[X]) : Prop :=
  (∀ i, ∃ c₀, P01 c₀ ∧ q.coeff i = Risch.TB.AI.upZ n c₀) ∧
    (∃ c₀, P02 c₀ ∧ q.leadingCoeff = Risch.TB.AI.upZ n c₀) ∧ stepP

@[inherit_doc DRegT0]
noncomputable def DRegT (D : List (R k)) : {n : ℕ} → TowerK (FQ k) n →
    (LvlK (FQ k) n → Prop) × (LvlK (FQ k) n → Prop)
  | 0, .base => DRegT0 D
  | n + 1, .snoc T s =>
    let P := DRegT D T
    let P0 := DRegT0 D
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let monoP : Prop := match s with
      | .exp _ => True
      | .log u _ => P.2 (T.D u)
    let oneP : Prop := match s with
      | .exp b => ∃ b₀, b = Risch.TB.AI.upZ n b₀ ∧ P0.1 b₀ ∧ P0.2 (D0 b₀)
      | .log u _ => ∃ u₀, u = Risch.TB.AI.upZ n u₀ ∧ P0.2 u₀ ∧ P0.2 (D0 u₀)
    let CQ : (LvlK (FQ k) n)[X] → Prop := fun q => DMono P.2 monoP q ∨ DOne P0.1 P0.2 oneP q
    (fracD P.1 CQ, fracDNZ P.1 CQ)

/-- **LOC-D16. The tower's step data are certified** (what `GensOK` needs from `a₀`): each exp
argument regular, each log argument regular and nonzero. -/
def DTower (D : List (R k)) : {n : ℕ} → TowerK (FQ k) n → Prop
  | 0, .base => True
  | _ + 1, .snoc T (.exp b) => DTower D T ∧ (DRegT D T).1 b
  | _ + 1, .snoc T (.log u _) => DTower D T ∧ (DRegT D T).2 u

/-- **LOC-D17. Every datum of the certificate is certified** (`AllReg`'s clauses, read from `D`;
class 4 for root sums: `lc R`, `e` certified nonzero; distinct roots come from `u·R + v·R′ = 1`). -/
def DAll (D : List (R k)) {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n)
    (c : TowerIntegralCertK T f) : Prop :=
  let P := DRegT D T
  let RP : CompPoly.CPolynomial (FQ k) → Prop := fun p =>
    ∀ i, DRegQ D ((CompPoly.CPolynomial.toPoly p).coeff i)
  let LP : CompPoly.CPolynomial (LvlK (FQ k) n) → Prop := fun p =>
    ∀ i, P.1 ((CompPoly.CPolynomial.toPoly p).coeff i)
  DTower D T ∧ P.1 f ∧ P.1 c.v ∧ (∀ cu ∈ c.logs, DRegQ D cu.1 ∧ P.2 cu.2) ∧
  ∀ rs ∈ c.roots, RP rs.R ∧ RP rs.u ∧ RP rs.v ∧
    DNZQ D (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ∧ DNZQ D rs.e ∧ P.2 rs.B ∧
    LP rs.S ∧ LP rs.A ∧ LP rs.Q ∧ LP rs.g ∧ LP rs.H

variable {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ}

theorem dMon_ev {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) {d : R k} (hd : d ∈ DMon D) :
    evPoly a₀ d ≠ 0 := by
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, rfl⟩
    · exact hD x hx
    · simpa [evPoly] using hz
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_ne_zero hx hy

/-- A fraction `p/d` with `d(a₀) ≠ 0` is regular at `a₀`, with value `p(a₀)/d(a₀)`. -/
theorem regAt_of_frac {x : FQ k} {p d : R k} (hd : evPoly a₀ d ≠ 0)
    (hx : FQ.toFrac x = algebraMap (R k) (FQpair.Fk k) p / algebraMap (R k) (FQpair.Fk k) d) :
    RegAt a₀ x ∧ evalAt a₀ x = evPoly a₀ p / evPoly a₀ d := by
  have hm : d ∈ (P a₀).primeCompl := fun h => hd (by simpa [P] using h)
  set y := IsLocalization.mk' (LocRing a₀) p (⟨d, hm⟩ : (P a₀).primeCompl)
  have hs := IsLocalization.mk'_spec (LocRing a₀) p (⟨d, hm⟩ : (P a₀).primeCompl)
  have hd0 : d ≠ 0 := fun h => hd (by rw [h, map_zero])
  have hdF : algebraMap (R k) (FQpair.Fk k) d ≠ 0 :=
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective (R k) (FQpair.Fk k))).2 hd0
  have h1 := congrArg (ι a₀) hs
  rw [map_mul, ι_algebraMap, ι_algebraMap] at h1
  have h2 := congrArg (evLoc a₀) hs
  rw [map_mul, evLoc_algebraMap, evLoc_algebraMap] at h2
  have hy : ι a₀ y = FQ.toFrac x := by rw [hx, eq_div_iff hdF]; exact h1
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [evalAt_of a₀ y hy, eq_div_iff hd]; exact h2

/-- **LOC-T1.** Certified coefficients are regular at every `a₀` where `D` is nonzero. -/
theorem dRegQ_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) {x : FQ k} (hx : DRegQ D x) :
    RegAt a₀ x := by
  obtain ⟨p, d, hd, he⟩ := hx
  exact (regAt_of_frac (dMon_ev hD hd) he).1
theorem dNZQ_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) {x : FQ k} (hx : DNZQ D x) :
    RegAt a₀ x ∧ evalAt a₀ x ≠ 0 := by
  obtain ⟨p, d, hp, hd, he⟩ := hx
  obtain ⟨h1, h2⟩ := regAt_of_frac (dMon_ev hD hd) he
  exact ⟨h1, by rw [h2]; exact div_ne_zero (dMon_ev hD hp) (dMon_ev hD hd)⟩

/-! ### Class 3's core: a one-step tower over `ℂ(x)` with a nonconstant argument is regular, so its
generator germ is transcendental over `ℂ(x)` (Liouville's base case `Risch.CC.cc_base`, then
`stepLawK_transcendental`) -/

section Gen
open Risch.M2I

/-- `ℂ(x)` as `RatFunc ℂ`. -/
noncomputable abbrev eC : LvlK ℂ 0 ≃+* RatFunc ℂ := Frac.toRFEquiv

/-- The base derivation of `ℂ(x)`, read in `RatFunc ℂ`. -/
theorem eC_baseD (a : LvlK ℂ 0) :
    letI : Differential ℂ := ⟨0⟩
    eC ((TowerK.base (K := ℂ)).D a) =
      monomialDerivation (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C 1)) (eC a) := by
  letI : Differential ℂ := ⟨0⟩
  show Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C 1) (show Frac ℂ from a)) = _
  rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF, CompPoly.CPolynomial.C_toPoly]
  rfl

/-- A level-`0` element over `ℂ` read as a constant has derivative `0`. -/
theorem baseD_of_const {a : LvlK ℂ 0} {c : ℂ} (h : eC a = algebraMap ℂ (RatFunc ℂ) c) :
    (TowerK.base (K := ℂ)).D a = 0 := by
  let _ : Differential ℂ := ⟨0⟩
  apply eC.injective
  rw [eC_baseD, h, map_zero, RatFunc.algebraMap_eq_C, monomialDerivation_apply,
    Frac.monomialDeriv_C']
  show RatFunc.C (0 : ℂ) = 0
  rw [map_zero]

/-- **A one-step tower over `ℂ(x)` whose argument is nonconstant is regular.** -/
theorem regular_one_step (s : StepK ℂ 0)
    (hs : match s with
      | .exp b => (TowerK.base (K := ℂ)).D b ≠ 0
      | .log u _ => (TowerK.base (K := ℂ)).D u ≠ 0) :
    IsRegularTowerK ((TowerK.base (K := ℂ)).snoc s) := by
  let _ : Differential ℂ := ⟨0⟩
  have hγ1 : LinearIndependent ℚ ![(1 : ℂ)] := linearIndependent_unique_iff.2 (by simp)
  cases s with
  | log u hu =>
    refine (IsRegularTowerK.snoc_log_iffK IsRegularTowerK.base hu).2 fun v hv => hs ?_
    have hU : eC u ≠ 0 := (map_ne_zero eC).2 hu
    have h := congrArg eC hv
    rw [map_div₀, eC_baseD, eC_baseD] at h
    obtain ⟨hc, -⟩ := Risch.CC.cc_base ![(1 : ℂ)] hγ1 ![eC u] (fun k => by
      fin_cases k; exact hU) (eC v) (by simpa using h)
    obtain ⟨c, -, hc⟩ := hc 0
    exact baseD_of_const (by simpa using hc)
  | exp b =>
    refine IsRegularTowerK.snoc_expK IsRegularTowerK.base ?_
    letI : Differential (LvlK ℂ 0) := ⟨(TowerK.base (K := ℂ)).D⟩
    rintro ⟨m, v, hm, hv, hmv⟩
    apply hs
    have hV : eC v ≠ 0 := (map_ne_zero eC).2 hv
    have hγ : LinearIndependent ℚ ![((m : ℂ))⁻¹] :=
      linearIndependent_unique_iff.2 (by simpa using hm)
    have h := congrArg eC hmv
    rw [Differential.logDeriv, map_div₀, map_mul, map_intCast] at h
    change (m : RatFunc ℂ) * eC ((TowerK.base (K := ℂ)).D b) =
      eC ((TowerK.base (K := ℂ)).D v) / eC v at h
    rw [eC_baseD, eC_baseD] at h
    have hm' : (m : RatFunc ℂ) ≠ 0 := by exact_mod_cast hm
    obtain ⟨-, c, hc⟩ := Risch.CC.cc_base ![((m : ℂ))⁻¹] hγ ![eC v] (fun k => by
      fin_cases k; exact hV) (eC b) (by
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_inv₀, map_intCast]
        rw [← h, ← mul_assoc, inv_mul_cancel₀ hm', one_mul])
    exact baseD_of_const hc

/-- **The generator germ is transcendental over `ℂ(x)`**: no nonzero polynomial over `ℂ(x)`,
read by a differential embedding `φ`, vanishes at a lawful value. -/
theorem gen_eval₂_ne_zero {L : Type} [Field L] [Differential L] (φ : LvlK ℂ 0 →+* L)
    (hφ : ∀ a, φ ((TowerK.base (K := ℂ)).D a) = (φ a)′) (s : StepK ℂ 0)
    (hs : match s with
      | .exp b => (TowerK.base (K := ℂ)).D b ≠ 0
      | .log u _ => (TowerK.base (K := ℂ)).D u ≠ 0) (y : L) (hy : StepLawK TowerK.base φ s y)
    {W : (LvlK ℂ 0)[X]} (hW : W ≠ 0) : W.eval₂ φ y ≠ 0 := by
  have htr := stepLawK_transcendental TowerK.base φ hφ s (regular_one_step s hs) y hy
  letI : Algebra (LvlK ℂ 0) L := φ.toAlgebra
  exact fun h0 => htr ⟨W, hW, by rw [aeval_def]; exact h0⟩

end Gen

/-! ### Class 3 at `a₀`: level-`0` germs lie in `φ(ℂ(x))`, and `upZ` specializes as level `0` -/

section Bridge
variable {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ}

/-- The embedding `ℂ(x) → M z₀`, `x ↦ X`, commuting with the derivations. -/
theorem exists_φ (z₀ : ℂ) : ∃ φ : LvlK ℂ 0 →+* M z₀,
    (∀ a, φ ((TowerK.base (K := ℂ)).D a) = (φ a)′) ∧
    (∀ c, φ (LvlK.const c) = algebraMap ℂ (M z₀) c) ∧ φ (LvlK.x 0) = X z₀ := by
  letI : Differential ℂ := ⟨0⟩
  haveI : DifferentialAlgebra ℂ (M z₀) := ⟨fun c => by
    rw [Risch.Analytic.const_deriv]; exact (map_zero _).symm⟩
  have htr := Risch.Route.transcendental_of_deriv_eq_one (fun c => Risch.Analytic.const_deriv z₀ c)
    (Risch.Analytic.X_deriv z₀)
  obtain ⟨φ, hD, hC, hX⟩ := Risch.Build.exists_fracLift (X z₀) htr (CompPoly.CPolynomial.C 1)
    (by rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, map_one, Risch.Analytic.X_deriv])
  exact ⟨φ, hD, hC, hX⟩

/-- The level-`0` reading at `a₀` is a polynomial reading. -/
theorem evalF_base (p : (FQ k)[X]) (y : M z₀) :
    evalF (fun c : FQ k => algebraMap ℂ (M z₀) (evalAt a₀ c)) p y =
      (specPoly a₀ p).eval₂ (algebraMap ℂ (M z₀)) y := by
  have hb := base_isPHom (k := k) a₀ z₀
  set N := max p.natDegree (specPoly a₀ p).natDegree + 1
  rw [hb.evalF_range _ (show p.natDegree < N by omega),
    eval₂_eq_sum_range' _ (show (specPoly a₀ p).natDegree < N by omega)]
  exact Finset.sum_congr rfl fun i _ => by rw [specPoly_coeff]

/-- A polynomial over `ℂ` as an element of `ℂ(x)`. -/
noncomputable def liftC (P : ℂ[X]) : LvlK ℂ 0 := P.eval₂ LvlK.const (LvlK.x 0)

theorem φ_liftC {φ : LvlK ℂ 0 →+* M z₀} (hC : ∀ c, φ (LvlK.const c) = algebraMap ℂ (M z₀) c)
    (hX : φ (LvlK.x 0) = X z₀) (P : ℂ[X]) : φ (liftC P) = P.eval₂ (algebraMap ℂ (M z₀)) (X z₀) := by
  rw [liftC, Polynomial.hom_eval₂, hX]
  congr 1
  exact RingHom.ext hC

/-- A nonzero polynomial over `ℂ` at `X` is a nonzero germ. -/
theorem eval₂_X_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : P.eval₂ (algebraMap ℂ (M z₀)) (X z₀) ≠ 0 :=
  Risch.Analytic.Tau.eval₂_ne_zero (Risch.Analytic.X_not_const z₀) hP

theorem specPoly_ne_zero {p : (FQ k)[X]} (h : evalAt a₀ p.leadingCoeff ≠ 0) : specPoly a₀ p ≠ 0 :=
  fun h0 => h (by rw [leadingCoeff, ← specPoly_coeff, h0, coeff_zero])

/-- Level-`0` germs are in `φ(ℂ(x))`. -/
theorem base_mem_range {φ : LvlK ℂ 0 →+* M z₀} (hC : ∀ c, φ (LvlK.const c) = algebraMap ℂ (M z₀) c)
    (hX : φ (LvlK.x 0) = X z₀) {G : Fin 1 → M z₀} (hG : G 0 = X z₀) {c₀ : LvlK (FQ k) 0}
    (hc : (specT a₀ z₀ TowerK.base G).1 c₀) : ∃ w, φ w = (specT a₀ z₀ TowerK.base G).2 c₀ := by
  obtain ⟨p, q, -, -, -, -, hv⟩ := fracReg.rep (base_isPHom a₀ z₀) hc
  refine ⟨liftC (specPoly a₀ p) / liftC (specPoly a₀ q), ?_⟩
  change _ = fracSp _ _ (G 0) c₀
  rw [hv, map_div₀, φ_liftC hC hX, φ_liftC hC hX, evalF_base, evalF_base, hG]

/-- `GensOK` fixes `x`. -/
theorem GensOK.x {n : ℕ} {T : TowerK (FQ k) n} {g : Fin (n + 1) → M z₀} (hg : GensOK a₀ z₀ T g) :
    g 0 = X z₀ := by
  induction T with
  | base => exact hg
  | snoc T s ih =>
    cases s with
    | exp b => exact ih hg.1
    | log u hu => exact ih hg.1

/-- `upZ` specializes as level `0`. -/
theorem specT_upZ {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {c₀ : LvlK (FQ k) 0}
    (hc : (specT a₀ z₀ TowerK.base (fun _ => g 0)).1 c₀) :
    (specT a₀ z₀ T g).1 (Risch.TB.AI.upZ n c₀) ∧
      (specT a₀ z₀ T g).2 (Risch.TB.AI.upZ n c₀) = (specT a₀ z₀ TowerK.base (fun _ => g 0)).2 c₀ := by
  induction T with
  | base =>
    have e : (fun _ : Fin 1 => g 0) = g := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [e] at hc ⊢; exact ⟨hc, rfl⟩
  | snoc T s ih =>
    obtain ⟨h1, h2⟩ := ih (Fin.init g) hc
    have := fracSp_C (specT_isPHom T (Fin.init g)) (g (Fin.last _)) h1
    rw [h2] at this
    exact this

end Bridge

/-- One level's certification, given certified coefficients are regular and certified
denominators nonzero at `g`. -/
theorem fracD_sound {K : Type} [Field K] [DecidableEq K] {M : Type*} [Field M] {Reg : K → Prop}
    {sp : K → M} (h : IsPHom Reg sp) (g : M) {Rg : K → Prop} {CQ : K[X] → Prop}
    (hRg : ∀ c, Rg c → Reg c) (hCQ : ∀ q, (∀ i, Reg (q.coeff i)) → CQ q → evalF sp q g ≠ 0) :
    (∀ z, fracD Rg CQ z → fracReg Reg sp g z) ∧
      (∀ z, fracDNZ Rg CQ z → fracReg Reg sp g z ∧ fracSp Reg sp g z ≠ 0) := by
  refine ⟨fun z ⟨p, q, hp, hq, hc, he⟩ => ?_, fun z ⟨p, q, hp, hq, hcp, hcq, he⟩ => ?_⟩
  · exact (fracSp_eq h g (fun i => hRg _ (hp i)) (fun i => hRg _ (hq i))
      (hCQ q (fun i => hRg _ (hq i)) hc) he).1
  · have hm := fracSp_eq h g (fun i => hRg _ (hp i)) (fun i => hRg _ (hq i))
      (hCQ q (fun i => hRg _ (hq i)) hcq) he
    refine ⟨hm.1, ?_⟩
    rw [hm.2]
    exact div_ne_zero (hCQ p (fun i => hRg _ (hp i)) hcp) (hCQ q (fun i => hRg _ (hq i)) hcq)

/-- LOC-T2 at level `0` (class 1). -/
theorem dRegT0_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (G : Fin 1 → M z₀)
    (hG : G 0 = X z₀) :
    (∀ z, (DRegT0 D).1 z → (specT a₀ z₀ TowerK.base G).1 z) ∧
      (∀ z, (DRegT0 D).2 z →
        (specT a₀ z₀ TowerK.base G).1 z ∧ (specT a₀ z₀ TowerK.base G).2 z ≠ 0) :=
  fracD_sound (CQ := fun q : (FQ k)[X] => DNZQ D q.leadingCoeff) (base_isPHom a₀ z₀) (G 0)
    (fun c hc => dRegQ_sound hD hc) fun q _ hc => by
    rw [evalF_base, hG]
    exact eval₂_X_ne_zero (specPoly_ne_zero (dNZQ_sound hD hc).2)

/-- **LOC-T2. Certified elements are regular, and certified-nonzero ones have nonzero germs**, at every
`a₀` where `D` is nonzero and for every realization of the generators (classes 1–3; class 3 by
`stepLawK_transcendental` on the one-step tower over `ℂ`). -/
theorem dRegT_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
    (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) :
    (∀ z, (DRegT D T).1 z → (specT a₀ z₀ T g).1 z) ∧
      (∀ z, (DRegT D T).2 z → (specT a₀ z₀ T g).1 z ∧ (specT a₀ z₀ T g).2 z ≠ 0) := by
  have hx := hg.x
  induction T with
  | base => exact dRegT0_sound hD g hx
  | @snoc n T s ih =>
    obtain ⟨φ, hφD, hφC, hφX⟩ := exists_φ z₀
    have hgT : GensOK a₀ z₀ T (Fin.init g) := by cases s <;> exact hg.1
    have IH := ih (Fin.init g) hgT hx
    have hP := specT_isPHom (a₀ := a₀) T (Fin.init g)
    set G0 : Fin 1 → M z₀ := fun _ => g 0
    have L0 := dRegT0_sound hD G0 hx
    have hG0 : GensOK a₀ z₀ TowerK.base G0 := hx
    -- level-0 certified elements specialize into `φ(ℂ(x))`, through `upZ`
    have up : ∀ c₀, (specT a₀ z₀ TowerK.base G0).1 c₀ →
        (specT a₀ z₀ T (Fin.init g)).1 (Risch.TB.AI.upZ n c₀) ∧
        ∃ w, φ w = (specT a₀ z₀ T (Fin.init g)).2 (Risch.TB.AI.upZ n c₀) ∧
          φ ((TowerK.base (K := ℂ)).D w) =
            (specT a₀ z₀ TowerK.base G0).2 ((TowerK.base (K := FQ k)).D c₀) := fun c₀ hc => by
      obtain ⟨h1, h2⟩ := specT_upZ (a₀ := a₀) T (Fin.init g) hc
      obtain ⟨w, hw⟩ := base_mem_range hφC hφX (G := G0) hx hc
      refine ⟨h1, w, by rw [hw, h2]; rfl, ?_⟩
      rw [hφD, hw, (specT_D TowerK.base G0 hG0 hc).2]
    refine fracD_sound (specT_isPHom (a₀ := a₀) T (Fin.init g)) (g (Fin.last _)) IH.1 ?_
    intro q hq hc
    rcases hc with ⟨c, m, hc, rfl, hm⟩ | ⟨hcoef, hlc, hstep⟩
    · -- class 2: a monomial
      obtain ⟨hc1, hc0⟩ := IH.2 c hc
      rw [Polynomial.C_mul_X_pow_eq_monomial, hP.evalF_monomial _ m hc1]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [pow_zero, mul_one]; exact hc0
      · refine mul_ne_zero hc0 (pow_ne_zero _ ?_)
        cases s with
        | exp b => exact hg.2.2.1
        | log u hu =>
          obtain ⟨-, hu1, hu0, hgl⟩ := hg
          obtain ⟨hDu1, hDu0⟩ := IH.2 _ (hm hm0)
          rw [(specT_D T (Fin.init g) hgT hu1).2] at hDu0
          intro h0
          have : (g (Fin.last _))′ = 0 := by rw [h0, map_zero]
          rw [hgl] at this
          exact div_ne_zero hDu0 hu0 this
    · -- class 3: level-0 coefficients over a step with a level-0 nonconstant argument
      have hw : ∀ i, ∃ w, φ w = (specT a₀ z₀ T (Fin.init g)).2 (q.coeff i) := fun i => by
        obtain ⟨c₀, hc₀, he⟩ := hcoef i
        obtain ⟨-, w, hw, -⟩ := up c₀ (L0.1 _ hc₀)
        exact ⟨w, by rw [hw, he]⟩
      choose W hW using hw
      set N := q.natDegree + 1
      set Wp : (LvlK ℂ 0)[X] := ∑ i ∈ Finset.range N, Polynomial.monomial i (W i)
      have hev : evalF (specT a₀ z₀ T (Fin.init g)).2 q (g (Fin.last _)) =
          Wp.eval₂ φ (g (Fin.last _)) := by
        rw [hP.evalF_range _ (show q.natDegree < N by omega), eval₂_finset_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [eval₂_monomial, hW]
      have hWp : Wp ≠ 0 := by
        intro h0
        have hc := congrArg (fun p => p.coeff q.natDegree) h0
        simp only [Wp, finset_sum_coeff, coeff_monomial, coeff_zero] at hc
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))] at hc
        obtain ⟨c₀, hc₀, he⟩ := hlc
        obtain ⟨hr, h0'⟩ := L0.2 _ hc₀
        obtain ⟨-, h2⟩ := specT_upZ (a₀ := a₀) T (Fin.init g) hr
        change _ = (specT a₀ z₀ TowerK.base G0).2 c₀ at h2
        apply h0'
        rw [← h2, ← he, leadingCoeff, ← hW, hc, map_zero]
      rw [hev]
      cases s with
      | exp b =>
        obtain ⟨-, hb1, hg0, hgl⟩ := hg
        obtain ⟨b₀, rfl, hb₀, hDb₀⟩ := hstep
        obtain ⟨-, w, hw, hDw⟩ := up b₀ (L0.1 _ hb₀)
        refine gen_eval₂_ne_zero φ hφD (.exp w) ?_ _ ⟨hg0, ?_⟩ hWp
        · intro h0
          apply (L0.2 _ hDb₀).2
          rw [← hDw, h0, map_zero]
        · rw [hgl, ← hw, hφD]
      | log u hu =>
        obtain ⟨-, hu1, hu0, hgl⟩ := hg
        obtain ⟨u₀, rfl, hu₀, hDu₀⟩ := hstep
        obtain ⟨-, w, hw, hDw⟩ := up u₀ (L0.2 _ hu₀).1
        have hw0 : w ≠ 0 := fun h0 => hu0 (by rw [← hw, h0, map_zero])
        refine gen_eval₂_ne_zero φ hφD (.log w hw0) ?_ _ ?_ hWp
        · intro h0
          apply (L0.2 _ hDu₀).2
          rw [← hDw, h0, map_zero]
        · show _ = φ ((TowerK.base (K := ℂ)).D w) / φ w
          rw [hgl, hφD, hw]

/-- **LOC-T3. `DAll` gives `AllReg`** at every `a₀` where `D` is nonzero (class 4 included). -/
theorem dAll_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
    (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (hc : DAll D T f c) :
    AllReg (a₀ := a₀) (z₀ := z₀) T g f c := by
  obtain ⟨-, hf, hv, hlogs, hroots⟩ := hc
  have H := dRegT_sound hD T g hg
  refine ⟨H.1 _ hf, H.1 _ hv, fun cu hcu => ?_, fun rs hrs => ?_⟩
  · obtain ⟨h1, h2⟩ := hlogs cu hcu
    exact ⟨dRegQ_sound hD h1, (H.2 _ h2).1, (H.2 _ h2).2⟩
  · obtain ⟨hR, hu, hv', hlc, he, hB, hS, hA, hQ, hg', hH⟩ := hroots rs hrs
    exact ⟨fun i => dRegQ_sound hD (hR i), fun i => dRegQ_sound hD (hu i),
      fun i => dRegQ_sound hD (hv' i), (dNZQ_sound hD hlc).2, (dNZQ_sound hD he).1,
      (dNZQ_sound hD he).2, (H.2 _ hB).1, (H.2 _ hB).2, fun i => H.1 _ (hS i),
      fun i => H.1 _ (hA i), fun i => H.1 _ (hQ i), fun i => H.1 _ (hg' i), fun i => H.1 _ (hH i)⟩

/-- **LOC-T (combined).** A checked certificate with `D` certifying it holds at every `a₀` where `D` is
nonzero, for every realization of the generators and every choice of local branches. -/
theorem loc_germ_of_D {D : List (R k)} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hDc : DAll D T f c)
    (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g)
    (ℓ : LvlK (FQ k) n → M z₀) (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀)
    (hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = (specT a₀ z₀ T g).2 cu.2)
    (hρ : ∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs,
      ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgAt (a₀ := a₀) T g rs α) :
    (antiGermAt (a₀ := a₀) T g c ℓ ρ)′ = (specT a₀ z₀ T g).2 f :=
  loc_germ T g c hc hg (dAll_sound hD T g hg c hDc) ℓ ρ hℓ hρ

end Risch.Loc


/-! # Layer T, computable: the checker deciding `DAll` from witnesses (statements; proofs `sorry`) -/

namespace Risch.Loc
open Risch Risch.FF Risch.S2
open scoped Differential

variable {k : ℕ}

/-- An integer polynomial as an element of `FQ k` (denominator `1`). -/
def polyFQ (p : PolyK k) : FQ k := FQ.mk ⟨p, FQpair.pone, rfl⟩

/-- **LOC-D18. The witness**: the exclusion factors `D`, and a table, per coefficient `x ∈ FQ k`, of
`(x, p, ns, ds, zd, zn)`: `zd · x · Πds = p` with `zd ≠ 0` (regular), and `zd · x · Πds = zn · Πns` with
`zd, zn ≠ 0` (nonzero). The integers `zd`, `zn` are `DMon`'s nonzero integer constants (lead, 2026-12-18). -/
structure DWit (k : ℕ) where
  D : List (PolyK k)
  tbl : List (FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ)

/-- `Π_{i ∈ is} D[i]` in `FQ k` (an index out of range reads `1`). -/
def DWit.prodD (w : DWit k) (is : List ℕ) : FQ k :=
  (is.map fun i => polyFQ (w.D.getD i FQpair.pone)).prod

/-- The table's entry for `x`. -/
def DWit.find (w : DWit k) (x : FQ k) : Option (FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ) :=
  w.tbl.find? fun e => decide (e.1 = x)

/-- `x` certified regular (`0` always). -/
def chkRegQ (w : DWit k) (x : FQ k) : Bool :=
  decide (x = 0) ||
    match w.find x with
    | some (_, p, _, ds, zd, _) => decide (zd ≠ 0) && decide ((zd : FQ k) * x * w.prodD ds = polyFQ p)
    | none => false

/-- `x` certified nonzero. -/
def chkNZQ (w : DWit k) (x : FQ k) : Bool :=
  match w.find x with
  | some (_, _, ns, ds, zd, zn) => decide (zd ≠ 0) && decide (zn ≠ 0) &&
      decide ((zd : FQ k) * x * w.prodD ds = (zn : FQ k) * w.prodD ns)
  | none => false

/-- An element of level `n+1` as a reduced fraction over level `n` (definitional). -/
def asFrac {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} (z : LvlK K (n + 1)) :
    Frac (LvlK K n) := z
/-- Level `0` likewise. -/
def asFrac0 {K : Type} [Field K] [DecidableEq K] [CharZero K] (z : LvlK K 0) : Frac K := z

/-- A level-`n` element coming from level `0`, if it does (constants all the way down). -/
def downZ {K : Type} [Field K] [DecidableEq K] [CharZero K] : (n : ℕ) → LvlK K n → Option (LvlK K 0)
  | 0, z => some z
  | n + 1, z =>
    let f := (asFrac z).1
    if f.num.natDegree = 0 ∧ f.den.natDegree = 0 then downZ n (f.num.coeff 0 / f.den.coeff 0) else none

/-- All coefficients of a polynomial satisfy `chk`. -/
def allCoeffs {K : Type} [Field K] [DecidableEq K] (chk : K → Bool) (p : CompPoly.CPolynomial K) : Bool :=
  (List.range (p.natDegree + 1)).all fun i => chk (p.coeff i)

/-- **LOC-D19. The checker on a tower's levels** (`.1` regular, `.2` regular and nonzero), deciding
`DRegT (w.D)`'s classes from the witness. -/
def chkT0 (w : DWit k) : (LvlK (FQ k) 0 → Bool) × (LvlK (FQ k) 0 → Bool) :=
  -- reduced fractions have monic denominators: class 1's leading coefficient is `1`
  (fun z => allCoeffs (chkRegQ w) (asFrac0 z).1.num && allCoeffs (chkRegQ w) (asFrac0 z).1.den,
   fun z => allCoeffs (chkRegQ w) (asFrac0 z).1.num && allCoeffs (chkRegQ w) (asFrac0 z).1.den &&
     chkNZQ w (asFrac0 z).1.num.leadingCoeff)

/-- `DMono`, decided. -/
def chkMono {K : Type} [Field K] [DecidableEq K] (P2 : K → Bool) (stepOK : Bool)
    (q : CompPoly.CPolynomial K) : Bool :=
  (List.range q.natDegree).all (fun i => decide (q.coeff i = 0)) && P2 q.leadingCoeff &&
    (decide (q.natDegree = 0) || stepOK)

/-- A level-`0` element under `downZ`, checked. -/
def chkDown {n : ℕ} (P : LvlK (FQ k) 0 → Bool) (z : LvlK (FQ k) n) : Bool :=
  match downZ n z with
  | some c₀ => P c₀
  | none => false

/-- `DOne`, decided. -/
def chkOne {n : ℕ} (P01 P02 : LvlK (FQ k) 0 → Bool) (stepOK : Bool)
    (q : CompPoly.CPolynomial (LvlK (FQ k) n)) : Bool :=
  (List.range (q.natDegree + 1)).all (fun i => chkDown P01 (q.coeff i)) &&
    chkDown P02 q.leadingCoeff && stepOK

@[inherit_doc chkT0]
def chkT (w : DWit k) : {n : ℕ} → TowerK (FQ k) n →
    (LvlK (FQ k) n → Bool) × (LvlK (FQ k) n → Bool)
  | 0, .base => chkT0 w
  | n + 1, .snoc T s =>
    let P := chkT w T
    let P0 := chkT0 w
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let monoOK : Bool := match s with
      | .exp _ => true
      | .log u _ => P.2 (T.D u)
    let oneOK : Bool := match s with
      | .exp b => chkDown (fun b₀ => P0.1 b₀ && P0.2 (D0 b₀)) b
      | .log u _ => chkDown (fun u₀ => P0.2 u₀ && P0.2 (D0 u₀)) u
    let CQ := fun q => chkMono P.2 monoOK q || chkOne P0.1 P0.2 oneOK q
    (fun z => allCoeffs P.1 (asFrac z).1.num && allCoeffs P.1 (asFrac z).1.den && CQ (asFrac z).1.den,
     fun z => allCoeffs P.1 (asFrac z).1.num && allCoeffs P.1 (asFrac z).1.den &&
       CQ (asFrac z).1.num && CQ (asFrac z).1.den)

/-- The step data. -/
def chkTower (w : DWit k) : {n : ℕ} → TowerK (FQ k) n → Bool
  | 0, .base => true
  | _ + 1, .snoc T (.exp b) => chkTower w T && (chkT w T).1 b
  | _ + 1, .snoc T (.log u _) => chkTower w T && (chkT w T).2 u

/-- **LOC-D20. The checker for `DAll`**, refusing a zero factor in `D` (a vacuous claim). -/
def checkDAll (w : DWit k) {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n)
    (c : TowerIntegralCertK T f) : Bool :=
  let P := chkT w T
  w.D.all (fun d => !d.val.isZero) && chkTower w T && P.1 f && P.1 c.v &&
  c.logs.all (fun cu => chkRegQ w cu.1 && P.2 cu.2) &&
  c.roots.all fun rs =>
    allCoeffs (chkRegQ w) rs.R && allCoeffs (chkRegQ w) rs.u && allCoeffs (chkRegQ w) rs.v &&
    chkNZQ w rs.R.leadingCoeff && chkNZQ w rs.e && P.2 rs.B &&
    allCoeffs P.1 rs.S && allCoeffs P.1 rs.A && allCoeffs P.1 rs.Q && allCoeffs P.1 rs.g &&
    allCoeffs P.1 rs.H

/-! ### LOC-T4's proof: coefficients -/

section T4
variable {k : ℕ}

/-- `D` read as integer polynomials. -/
noncomputable def DWit.DR (w : DWit k) : List (R k) := w.D.map fun d => denK k d.val

theorem toFrac_polyFQ (p : PolyK k) :
    FQ.toFrac (polyFQ p) = algebraMap (R k) (FQpair.Fk k) (denK k p.val) := by
  rw [polyFQ, FQ.toFrac_mk, FQpair.value, FQpair.ι, FQpair.ι]
  show _ / algebraMap _ _ (denK k (SP.c 1)) = _
  rw [denK_c, map_one, map_one, div_one]

theorem DWit.noZero {w : DWit k} (h : w.D.all (fun d => !d.val.isZero) = true) :
    ∀ d ∈ w.D, denK k d.val ≠ 0 := fun d hd => by
  have := List.all_eq_true.1 h d hd
  exact PolyK.denK_ne_zero d (by simpa using this)

theorem DWit.prodD_spec (w : DWit k) (h : w.D.all (fun d => !d.val.isZero) = true) (ds : List ℕ) :
    ∃ r : R k, r ∈ DMon w.DR ∧ r ≠ 0 ∧
      FQ.toFrac (w.prodD ds) = algebraMap (R k) (FQpair.Fk k) r := by
  induction ds with
  | nil => exact ⟨1, Submonoid.one_mem _, one_ne_zero, by simp [DWit.prodD, FQ.toFrac_one]⟩
  | cons i ds ih =>
    obtain ⟨r, hr, hr0, he⟩ := ih
    set d := w.D.getD i FQpair.pone
    have hd : denK k d.val ∈ DMon w.DR ∧ denK k d.val ≠ 0 := by
      rcases Nat.lt_or_ge i w.D.length with hi | hi
      · have hmem : d ∈ w.D := by
          simp only [d, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        exact ⟨Submonoid.subset_closure (Or.inl (by
          simp only [Set.mem_setOf_eq, DWit.DR]; exact List.mem_map_of_mem hmem)), w.noZero h d hmem⟩
      · have : d = FQpair.pone := by simp only [d]; exact List.getD_eq_default _ _ hi
        rw [this]
        show denK k (SP.c 1) ∈ _ ∧ denK k (SP.c 1) ≠ 0
        rw [denK_c, map_one]; exact ⟨Submonoid.one_mem _, one_ne_zero⟩
    refine ⟨denK k d.val * r, Submonoid.mul_mem _ hd.1 hr, mul_ne_zero hd.2 hr0, ?_⟩
    simp only [DWit.prodD, List.map_cons, List.prod_cons] at he ⊢
    rw [FQ.toFrac_mul, toFrac_polyFQ, map_mul]
    exact congrArg _ he

theorem intC_mem (w : DWit k) {z : ℤ} (hz : z ≠ 0) : MvPolynomial.C z ∈ DMon w.DR :=
  Submonoid.subset_closure (Or.inr ⟨z, hz, rfl⟩)

theorem algF_ne_zero {r : R k} (hr : r ≠ 0) : algebraMap (R k) (FQpair.Fk k) r ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective (R k) (FQpair.Fk k))).2 hr

theorem toFrac_intCast' (z : ℤ) :
    FQ.toFrac (z : FQ k) = algebraMap (R k) (FQpair.Fk k) (MvPolynomial.C z) := by
  rw [FQ.toFrac_intCast, eq_intCast MvPolynomial.C, map_intCast]

theorem DWit.find_spec {w : DWit k} {x : FQ k} {e : FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ}
    (h : w.find x = some e) : e.1 = x := by
  have := List.find?_some h
  simpa using this

theorem chkRegQ_sound {w : DWit k} (hz : w.D.all (fun d => !d.val.isZero) = true) {x : FQ k}
    (h : chkRegQ w x = true) : DRegQ w.DR x := by
  simp only [chkRegQ, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact ⟨0, 1, Submonoid.one_mem _, by rw [FQ.toFrac_zero, map_zero, zero_div]⟩
  · cases he : w.find x with
    | none => rw [he] at h; exact absurd h (by simp)
    | some e =>
      obtain ⟨x', p, ns, ds, zd, zn⟩ := e
      rw [he] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hzd, hx⟩ := h
      obtain ⟨r, hr, hr0, hre⟩ := w.prodD_spec hz ds
      refine ⟨denK k p.val, MvPolynomial.C zd * r, Submonoid.mul_mem _ (intC_mem w hzd) hr, ?_⟩
      have h2 := congrArg FQ.toFrac hx
      rw [FQ.toFrac_mul, FQ.toFrac_mul, toFrac_intCast', hre, toFrac_polyFQ] at h2
      have hC : (MvPolynomial.C zd : R k) ≠ 0 := by simpa using hzd
      rw [map_mul, eq_div_iff (mul_ne_zero (algF_ne_zero hC) (algF_ne_zero hr0)), ← h2]
      ring

theorem chkNZQ_sound {w : DWit k} (hz : w.D.all (fun d => !d.val.isZero) = true) {x : FQ k}
    (h : chkNZQ w x = true) : DNZQ w.DR x := by
  cases he : w.find x with
  | none => simp [chkNZQ, he] at h
  | some e =>
    obtain ⟨x', p, ns, ds, zd, zn⟩ := e
    simp only [chkNZQ, he, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hzd, hzn⟩, hx⟩ := h
    obtain ⟨r, hr, hr0, hre⟩ := w.prodD_spec hz ds
    obtain ⟨r', hr', -, hre'⟩ := w.prodD_spec hz ns
    refine ⟨MvPolynomial.C zn * r', MvPolynomial.C zd * r, Submonoid.mul_mem _ (intC_mem w hzn) hr',
      Submonoid.mul_mem _ (intC_mem w hzd) hr, ?_⟩
    have h2 := congrArg FQ.toFrac hx
    rw [FQ.toFrac_mul, FQ.toFrac_mul, FQ.toFrac_mul, toFrac_intCast', toFrac_intCast', hre, hre'] at h2
    have hC : (MvPolynomial.C zd : R k) ≠ 0 := by simpa using hzd
    rw [map_mul, map_mul, eq_div_iff (mul_ne_zero (algF_ne_zero hC) (algF_ne_zero hr0)), ← h2]
    ring

end T4

/-! ### LOC-T4's proof: levels -/

section T4b
open Polynomial
variable {k : ℕ}

theorem allCoeffs_spec {K : Type} [Field K] [DecidableEq K] {chk : K → Bool}
    {p : CompPoly.CPolynomial K} (h : allCoeffs chk p = true) {Q : K → Prop} (hQ0 : Q 0)
    (hQ : ∀ x, chk x = true → Q x) : ∀ i, Q ((CompPoly.CPolynomial.toPoly p).coeff i) := by
  intro i
  rw [← CompPoly.CPolynomial.coeff_toPoly]
  rcases Nat.lt_or_ge p.natDegree i with hi | hi
  · rw [CompPoly.CPolynomial.coeff_toPoly, coeff_eq_zero_of_natDegree_lt
      (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hi)]
    exact hQ0
  · exact hQ _ (List.all_eq_true.1 h i (List.mem_range.2 (by omega)))

theorem downZ_spec {K : Type} [Field K] [DecidableEq K] [CharZero K] :
    ∀ (n : ℕ) (z : LvlK K n) (c₀ : LvlK K 0), downZ n z = some c₀ → z = Risch.TB.AI.upZ n c₀
  | 0, z, c₀, h => by simp only [downZ, Option.some.injEq] at h; subst h; rfl
  | n + 1, z, c₀, h => by
    simp only [downZ] at h
    split_ifs at h with hd
    have e := downZ_spec n _ c₀ h
    rw [Risch.TB.AI.upZ_succ, ← e]
    apply Frac.toRF_injective (K := LvlK K n)
    show RatFn.toRatFunc (asFrac z).1 = Frac.toRF (Frac.C _)
    rw [Frac.toRF_C, RatFn.toRatFunc,
      Polynomial.eq_C_of_natDegree_eq_zero (p := CompPoly.CPolynomial.toPoly (asFrac z).1.num)
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hd.1),
      Polynomial.eq_C_of_natDegree_eq_zero (p := CompPoly.CPolynomial.toPoly (asFrac z).1.den)
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hd.2),
      RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← map_div₀, ← CompPoly.CPolynomial.coeff_toPoly,
      ← CompPoly.CPolynomial.coeff_toPoly]

theorem dRegQ_zero (D : List (R k)) : DRegQ D 0 :=
  ⟨0, 1, Submonoid.one_mem _, by rw [FQ.toFrac_zero, map_zero, zero_div]⟩
theorem dNZQ_one (D : List (R k)) : DNZQ D 1 :=
  ⟨1, 1, Submonoid.one_mem _, Submonoid.one_mem _, by rw [FQ.toFrac_one, map_one, div_one]⟩

/-- `0` certified, `1` certified nonzero, nonzero-certified implies certified. -/
theorem dRegT_basic (D : List (R k)) {n : ℕ} (T : TowerK (FQ k) n) :
    (DRegT D T).1 0 ∧ (DRegT D T).2 1 ∧ ∀ z, (DRegT D T).2 z → (DRegT D T).1 z := by
  have c1 : ∀ {K : Type} [Field K] [DecidableEq K] {Q : K → Prop}, Q 0 → Q 1 →
      ∀ i, Q ((1 : K[X]).coeff i) := fun h0 h1 i => by
    rw [coeff_one]; split_ifs; exacts [h1, h0]
  have c0 : ∀ {K : Type} [Field K] [DecidableEq K] {Q : K → Prop}, Q 0 →
      ∀ i, Q ((0 : K[X]).coeff i) := fun h0 i => by rw [coeff_zero]; exact h0
  induction T with
  | base =>
    have hr1 : DRegQ D (1 : FQ k) := by
      obtain ⟨p, d, -, hd, he⟩ := dNZQ_one D; exact ⟨p, d, hd, he⟩
    have hq1 : DNZQ D ((1 : (FQ k)[X]).leadingCoeff) := by rw [leadingCoeff_one]; exact dNZQ_one D
    refine ⟨⟨0, 1, c0 (dRegQ_zero D), c1 (dRegQ_zero D) hr1, hq1, ?_⟩,
      ⟨1, 1, c1 (dRegQ_zero D) hr1, c1 (dRegQ_zero D) hr1, hq1, hq1, ?_⟩,
      fun z hz => by obtain ⟨p, q, hp, hq, -, hcq, he⟩ := hz; exact ⟨p, q, hp, hq, hcq, he⟩⟩
    · show Frac.toRF (0 : Frac (FQ k)) = _
      rw [Frac.toRF_zero, map_zero, zero_div]
    · show Frac.toRF (1 : Frac (FQ k)) = _
      rw [Frac.toRF_one, map_one, div_one]
  | snoc T s ih =>
    obtain ⟨h0, h1, h21⟩ := ih
    have m1 : ∀ {P : Prop}, 0 < 0 → P := fun h => absurd h (lt_irrefl 0)
    refine ⟨⟨0, 1, c0 h0, c1 h0 (h21 _ h1), Or.inl ⟨1, 0, h1, by simp, fun h => m1 h⟩, ?_⟩,
      ⟨1, 1, c1 h0 (h21 _ h1), c1 h0 (h21 _ h1), Or.inl ⟨1, 0, h1, by simp, fun h => m1 h⟩,
        Or.inl ⟨1, 0, h1, by simp, fun h => m1 h⟩, ?_⟩,
      fun z hz => by obtain ⟨p, q, hp, hq, -, hcq, he⟩ := hz; exact ⟨p, q, hp, hq, hcq, he⟩⟩
    · show Frac.toRF (0 : Frac (LvlK (FQ k) _)) = _
      rw [Frac.toRF_zero, map_zero, zero_div]
    · show Frac.toRF (1 : Frac (LvlK (FQ k) _)) = _
      rw [Frac.toRF_one, map_one, div_one]

end T4b

section T4c
open Polynomial
variable {k : ℕ}

theorem chkDown_spec {n : ℕ} {P : LvlK (FQ k) 0 → Bool} {z : LvlK (FQ k) n}
    (h : chkDown P z = true) : ∃ c₀, P c₀ = true ∧ z = Risch.TB.AI.upZ n c₀ := by
  unfold chkDown at h
  split at h
  · rename_i c₀ hc; exact ⟨c₀, h, downZ_spec n z c₀ hc⟩
  · exact absurd h (by simp)

theorem toPoly_lc {K : Type} [Field K] [DecidableEq K] (q : CompPoly.CPolynomial K) :
    (CompPoly.CPolynomial.toPoly q).leadingCoeff = q.leadingCoeff :=
  (CompPoly.CPolynomial.leadingCoeff_toPoly q).symm

theorem chkMono_sound {K : Type} [Field K] [DecidableEq K] {P2 : K → Bool} {Q2 : K → Prop}
    (hP2 : ∀ x, P2 x = true → Q2 x) {ok : Bool} {stepP : Prop} (hok : ok = true → stepP)
    {q : CompPoly.CPolynomial K} (h : chkMono P2 ok q = true) :
    DMono Q2 stepP (CompPoly.CPolynomial.toPoly q) := by
  simp only [chkMono, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hz, hlc⟩, hdeg⟩ := h
  have hnd : (CompPoly.CPolynomial.toPoly q).natDegree = q.natDegree :=
    (CompPoly.CPolynomial.natDegree_toPoly _).symm
  refine ⟨q.leadingCoeff, q.natDegree, hP2 _ hlc, ?_, fun hm => ?_⟩
  · ext i
    rw [coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [hi, ← hnd, ← toPoly_lc]; rfl
    · rcases Nat.lt_or_gt_of_ne hi with hi | hi
      · rw [← CompPoly.CPolynomial.coeff_toPoly]; exact hz i hi
      · exact coeff_eq_zero_of_natDegree_lt (by rw [hnd]; exact hi)
  · rcases hdeg with h0 | h1
    · omega
    · exact hok h1

theorem chkOne_sound {n : ℕ} {P01 P02 : LvlK (FQ k) 0 → Bool} {Q01 Q02 : LvlK (FQ k) 0 → Prop}
    (h1 : ∀ x, P01 x = true → Q01 x) (h0 : Q01 0) (h2 : ∀ x, P02 x = true → Q02 x)
    {ok : Bool} {stepP : Prop} (hok : ok = true → stepP) {q : CompPoly.CPolynomial (LvlK (FQ k) n)}
    (h : chkOne P01 P02 ok q = true) : DOne Q01 Q02 stepP (CompPoly.CPolynomial.toPoly q) := by
  simp only [chkOne, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hc, hl⟩, hs⟩ := h
  refine ⟨fun i => ?_, ?_, hok hs⟩
  · rcases Nat.lt_or_ge q.natDegree i with hi | hi
    · refine ⟨0, h0, ?_⟩
      rw [map_zero]
      exact coeff_eq_zero_of_natDegree_lt (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hi)
    · obtain ⟨c₀, hc₀, he⟩ := chkDown_spec (hc i (by omega))
      exact ⟨c₀, h1 _ hc₀, by rw [← CompPoly.CPolynomial.coeff_toPoly]; exact he⟩
  · obtain ⟨c₀, hc₀, he⟩ := chkDown_spec hl
    exact ⟨c₀, h2 _ hc₀, by rw [toPoly_lc]; exact he⟩

theorem chkT0_sound {w : DWit k} (hz : w.D.all (fun d => !d.val.isZero) = true) :
    (∀ z, (chkT0 w).1 z = true → (DRegT0 w.DR).1 z) ∧
      (∀ z, (chkT0 w).2 z = true → (DRegT0 w.DR).2 z) := by
  have hco : ∀ p : CompPoly.CPolynomial (FQ k), allCoeffs (chkRegQ w) p = true →
      ∀ i, DRegQ w.DR ((CompPoly.CPolynomial.toPoly p).coeff i) := fun p hp =>
    allCoeffs_spec hp (dRegQ_zero _) fun x hx => chkRegQ_sound hz hx
  have hden : ∀ z : LvlK (FQ k) 0,
      DNZQ w.DR (CompPoly.CPolynomial.toPoly (asFrac0 z).1.den).leadingCoeff := fun z => by
    have hm := (asFrac0 z).2.1
    rw [toPoly_lc, show (asFrac0 z).1.den.leadingCoeff = 1 from by
      simpa [CompPoly.CPolynomial.monic] using hm]
    exact dNZQ_one _
  refine ⟨fun z h => ?_, fun z h => ?_⟩
  · simp only [chkT0, Bool.and_eq_true] at h
    exact ⟨_, _, hco _ h.1, hco _ h.2, hden z, rfl⟩
  · simp only [chkT0, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨_, _, hco _ h1, hco _ h2, ?_, hden z, rfl⟩
    show DNZQ w.DR (CompPoly.CPolynomial.toPoly (asFrac0 z).1.num).leadingCoeff
    rw [toPoly_lc]; exact chkNZQ_sound hz h3

theorem chkT_sound {w : DWit k} (hz : w.D.all (fun d => !d.val.isZero) = true) {n : ℕ}
    (T : TowerK (FQ k) n) :
    (∀ z, (chkT w T).1 z = true → (DRegT w.DR T).1 z) ∧
      (∀ z, (chkT w T).2 z = true → (DRegT w.DR T).2 z) := by
  have H0 := chkT0_sound hz
  have B := fun {m : ℕ} (T : TowerK (FQ k) m) => dRegT_basic w.DR T
  induction T with
  | base => exact H0
  | @snoc n T s ih =>
    have hco : ∀ p : CompPoly.CPolynomial (LvlK (FQ k) n), allCoeffs (chkT w T).1 p = true →
        ∀ i, (DRegT w.DR T).1 ((CompPoly.CPolynomial.toPoly p).coeff i) := fun p hp =>
      allCoeffs_spec hp (B T).1 fun x hx => ih.1 x hx
    have b0 : (DRegT0 w.DR).1 0 := (B TowerK.base).1
    have hCQ : ∀ q : CompPoly.CPolynomial (LvlK (FQ k) n),
        (chkMono (chkT w T).2 (match s with
          | .exp _ => true
          | .log u _ => (chkT w T).2 (T.D u)) q ||
         chkOne (chkT0 w).1 (chkT0 w).2 (match s with
          | .exp b => chkDown (fun b₀ => (chkT0 w).1 b₀ && (chkT0 w).2 ((TowerK.base (K := FQ k)).D b₀)) b
          | .log u _ => chkDown (fun u₀ => (chkT0 w).2 u₀ && (chkT0 w).2 ((TowerK.base (K := FQ k)).D u₀)) u) q) = true →
        DMono (DRegT w.DR T).2 (match s with
          | .exp _ => True
          | .log u _ => (DRegT w.DR T).2 (T.D u)) (CompPoly.CPolynomial.toPoly q) ∨
        DOne (DRegT0 w.DR).1 (DRegT0 w.DR).2 (match s with
          | .exp b => ∃ b₀, b = Risch.TB.AI.upZ n b₀ ∧ (DRegT0 w.DR).1 b₀ ∧
              (DRegT0 w.DR).2 ((TowerK.base (K := FQ k)).D b₀)
          | .log u _ => ∃ u₀, u = Risch.TB.AI.upZ n u₀ ∧ (DRegT0 w.DR).2 u₀ ∧
              (DRegT0 w.DR).2 ((TowerK.base (K := FQ k)).D u₀)) (CompPoly.CPolynomial.toPoly q) := by
      intro q h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · refine Or.inl (chkMono_sound ih.2 ?_ h)
        cases s with
        | exp b => exact fun _ => trivial
        | log u hu => exact ih.2 _
      · refine Or.inr (chkOne_sound H0.1 b0 H0.2 ?_ h)
        cases s with
        | exp b =>
          intro hb
          obtain ⟨b₀, hb₀, rfl⟩ := chkDown_spec hb
          simp only [Bool.and_eq_true] at hb₀
          exact ⟨b₀, rfl, H0.1 _ hb₀.1, H0.2 _ hb₀.2⟩
        | log u hu =>
          intro hu'
          obtain ⟨u₀, hu₀, rfl⟩ := chkDown_spec hu'
          simp only [Bool.and_eq_true] at hu₀
          exact ⟨u₀, rfl, H0.2 _ hu₀.1, H0.2 _ hu₀.2⟩
    refine ⟨fun z h => ?_, fun z h => ?_⟩
    · unfold chkT at h; simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact ⟨_, _, hco _ h1, hco _ h2, hCQ _ h3, rfl⟩
    · unfold chkT at h; simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      exact ⟨_, _, hco _ h1, hco _ h2, hCQ _ h3, hCQ _ h4, rfl⟩

theorem chkTower_sound {w : DWit k} (hz : w.D.all (fun d => !d.val.isZero) = true) {n : ℕ}
    (T : TowerK (FQ k) n) (h : chkTower w T = true) : DTower w.DR T := by
  induction T with
  | base => trivial
  | snoc T s ih =>
    cases s with
    | exp b =>
      simp only [chkTower, Bool.and_eq_true] at h
      exact ⟨ih h.1, (chkT_sound hz T).1 _ h.2⟩
    | log u hu =>
      simp only [chkTower, Bool.and_eq_true] at h
      exact ⟨ih h.1, (chkT_sound hz T).2 _ h.2⟩

end T4c

/-- **LOC-T4. The checker is sound**: any witness it accepts gives `DAll` for its `D` (rule 9c: the
witness is checked, never trusted), and `D` has no zero factor. -/
theorem checkDAll_sound (w : DWit k) {n : ℕ} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (h : checkDAll w T f c = true) :
    DAll w.DR T f c ∧ ∀ d ∈ w.D, denK k d.val ≠ 0 := by
  have hz : w.D.all (fun d => !d.val.isZero) = true := by
    have h' := h; simp only [checkDAll, Bool.and_eq_true] at h'; exact h'.1.1.1.1.1
  have HT := chkT_sound hz T
  have hq := fun x (hx : chkRegQ w x = true) => chkRegQ_sound hz hx
  have hn := fun x (hx : chkNZQ w x = true) => chkNZQ_sound hz hx
  have hcoQ : ∀ p : CompPoly.CPolynomial (FQ k), allCoeffs (chkRegQ w) p = true →
      ∀ i, DRegQ w.DR ((CompPoly.CPolynomial.toPoly p).coeff i) := fun p hp =>
    allCoeffs_spec hp (dRegQ_zero _) hq
  have hcoL : ∀ p : CompPoly.CPolynomial (LvlK (FQ k) n), allCoeffs (chkT w T).1 p = true →
      ∀ i, (DRegT w.DR T).1 ((CompPoly.CPolynomial.toPoly p).coeff i) := fun p hp =>
    allCoeffs_spec hp (dRegT_basic w.DR T).1 HT.1
  simp only [checkDAll, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, htw⟩, hf⟩, hv⟩, hlogs⟩, hroots⟩ := h
  refine ⟨⟨chkTower_sound hz T htw, HT.1 _ hf, HT.1 _ hv, fun cu hcu => ?_, fun rs hrs => ?_⟩,
    DWit.noZero hz⟩
  · obtain ⟨h1, h2⟩ := hlogs cu hcu
    exact ⟨hq _ h1, HT.2 _ h2⟩
  · have := hroots rs hrs
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hu⟩, hv'⟩, hlc⟩, he⟩, hB⟩, hS⟩, hA⟩, hQ⟩, hg⟩, hH⟩ := this
    exact ⟨hcoQ _ hR, hcoQ _ hu, hcoQ _ hv', by rw [toPoly_lc]; exact hn _ hlc, hn _ he, HT.2 _ hB,
      hcoL _ hS, hcoL _ hA, hcoL _ hQ, hcoL _ hg, hcoL _ hH⟩
