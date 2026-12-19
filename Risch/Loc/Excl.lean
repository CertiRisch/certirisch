import Risch.Loc.Spec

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
  coefficient, over a step whose argument is level-0 and nonconstant (`D b`, resp. `u` and `D u`,
  certified nonzero at level 0). -/
noncomputable def DRegT (D : List (R k)) : {n : ℕ} → TowerK (FQ k) n →
    (LvlK (FQ k) n → Prop) × (LvlK (FQ k) n → Prop)
  | 0, .base =>
    let CQ : (FQ k)[X] → Prop := fun q => DNZQ D q.leadingCoeff
    (fracD (DRegQ D) CQ, fracDNZ (DRegQ D) CQ)
  | n + 1, .snoc T s =>
    let P := DRegT D T
    let P0 := DRegT D (n := 0) .base
    let base : LvlK (FQ k) n → Prop := fun c => ∃ c₀, P0.1 c₀ ∧ c = Risch.TB.AI.upZ n c₀
    let baseNZ : LvlK (FQ k) n → Prop := fun c => ∃ c₀, P0.2 c₀ ∧ c = Risch.TB.AI.upZ n c₀
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let mono : (LvlK (FQ k) n)[X] → Prop := fun q =>
      ∃ c m, P.2 c ∧ q = Polynomial.C c * Polynomial.X ^ m ∧
        (0 < m → match s with
          | .exp _ => True
          | .log u _ => P.2 (T.D u))
    let one : (LvlK (FQ k) n)[X] → Prop := fun q =>
      (∀ i, base (q.coeff i)) ∧ baseNZ q.leadingCoeff ∧
        match s with
        | .exp b => ∃ b₀, b = Risch.TB.AI.upZ n b₀ ∧ P0.2 (D0 b₀)
        | .log u _ => ∃ u₀, u = Risch.TB.AI.upZ n u₀ ∧ P0.2 u₀ ∧ P0.2 (D0 u₀)
    let CQ : (LvlK (FQ k) n)[X] → Prop := fun q => mono q ∨ one q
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

/-- **LOC-T2. Certified elements are regular, and certified-nonzero ones have nonzero germs**, at every
`a₀` where `D` is nonzero and for every realization of the generators (classes 1–3; class 3 by
`stepLawK_transcendental` on the one-step tower over `ℂ`). -/
theorem dRegT_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
    (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) :
    (∀ z, (DRegT D T).1 z → (specT a₀ z₀ T g).1 z) ∧
      (∀ z, (DRegT D T).2 z → (specT a₀ z₀ T g).1 z ∧ (specT a₀ z₀ T g).2 z ≠ 0) := by
  sorry

/-- **LOC-T3. `DAll` gives `AllReg`** at every `a₀` where `D` is nonzero (class 4 included). -/
theorem dAll_sound {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
    (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (hc : DAll D T f c) :
    AllReg (a₀ := a₀) (z₀ := z₀) T g f c := by
  sorry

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
def chkT (w : DWit k) : {n : ℕ} → TowerK (FQ k) n →
    (LvlK (FQ k) n → Bool) × (LvlK (FQ k) n → Bool)
  | 0, .base =>
    -- reduced fractions have monic denominators: class 1's leading coefficient is `1`
    (fun z => allCoeffs (chkRegQ w) (asFrac0 z).1.num && allCoeffs (chkRegQ w) (asFrac0 z).1.den,
     fun z => allCoeffs (chkRegQ w) (asFrac0 z).1.num && allCoeffs (chkRegQ w) (asFrac0 z).1.den &&
       chkNZQ w (asFrac0 z).1.num.leadingCoeff)
  | n + 1, .snoc T s =>
    let P := chkT w T
    let P0 := chkT w (n := 0) .base
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let mono : CompPoly.CPolynomial (LvlK (FQ k) n) → Bool := fun q =>
      (List.range q.natDegree).all (fun i => decide (q.coeff i = 0)) && P.2 q.leadingCoeff &&
        (decide (q.natDegree = 0) || match s with
          | .exp _ => true
          | .log u _ => P.2 (T.D u))
    let one : CompPoly.CPolynomial (LvlK (FQ k) n) → Bool := fun q =>
      (List.range (q.natDegree + 1)).all (fun i => match downZ n (q.coeff i) with
        | some c₀ => P0.1 c₀ | none => false) &&
      (match downZ n q.leadingCoeff with | some c₀ => P0.2 c₀ | none => false) &&
      match s with
      | .exp b => match downZ n b with | some b₀ => P0.2 (D0 b₀) | none => false
      | .log u _ => match downZ n u with | some u₀ => P0.2 u₀ && P0.2 (D0 u₀) | none => false
    let CQ := fun q => mono q || one q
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

/-- **LOC-T4. The checker is sound**: any witness it accepts gives `DAll` for its `D` (rule 9c: the
witness is checked, never trusted), and `D` has no zero factor. -/
theorem checkDAll_sound (w : DWit k) {n : ℕ} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (h : checkDAll w T f c = true) :
    DAll (w.D.map fun d => denK k d.val) T f c ∧ ∀ d ∈ w.D, denK k d.val ≠ 0 := by
  sorry
