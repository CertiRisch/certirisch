import Risch.Loc.Real

/-!
# ADR 0073's statements (the localization route for parametric answers)

Each statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions are pinned by their equations
(recursive ones case by case; the structures `IsPHom`, `DWit` by their constructors). Negative controls:
`scripts/test_adr73_statements.py`. Docstrings are not compared.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

/-! ## ADR 0073 -/

namespace Adr73Check

set_option linter.unusedVariables false

open Filter Topology Polynomial
open Risch Risch.FF Risch.Analytic Risch.S2 Risch.Loc
open Risch.Analytic.A6 Risch.Analytic.A6b
open scoped Differential

/-! ### Definitions -/

section Gen
variable {K : Type} [Field K] [DecidableEq K] {L : Type*} [Field L]
-- evalF
example (sp : K → L) (p : K[X]) (g : L) : evalF sp p g = (p.sum fun i c => sp c * g ^ i : L) := rfl

-- fracReg
example (Reg : K → Prop) (sp : K → L) (g : L) (z : Frac K) : fracReg Reg sp g z =
    (∃ p q : K[X], (∀ i, Reg (p.coeff i)) ∧ (∀ i, Reg (q.coeff i)) ∧ evalF sp q g ≠ 0 ∧
    Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q : Prop) := rfl

-- fracSp
open Classical in
example (Reg : K → Prop) (sp : K → L) (g : L) (z : Frac K) : fracSp Reg sp g z =
    (if h : fracReg Reg sp g z then evalF sp h.choose g / evalF sp h.choose_spec.choose g else 0 : L) := rfl

end Gen

section GenR
variable {n : ℕ} {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {T : TowerK K₀ n} {f : LvlK K₀ n}
-- realFormG
example (κ : K₀ → ℂ) (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ)
    (U : LvlK K₀ n → ℝ → ℂ) (S : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℂ) (θ : RootSumC K₀ (LvlK K₀ n) → ℂ → ℝ → ℝ)
    (t : ℝ) : realFormG κ roots c V U S θ t =
    ((V t).re + (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 t‖).sum +
    (c.roots.map fun rs => ∑ α ∈ roots rs,
      (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum : ℝ) := rfl

-- antiGermG
example {z₀ : ℂ} (κ : K₀ → ℂ) (roots : RootSumC K₀ (LvlK K₀ n) → Finset ℂ) (c : TowerIntegralCertK T f)
    (sp : LvlK K₀ n → M z₀) (ℓ : LvlK K₀ n → M z₀)
    (ρ : RootSumC K₀ (LvlK K₀ n) → ℂ → M z₀) : antiGermG κ roots c sp ℓ ρ =
    (sp c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ cu.1) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ roots rs, algebraMap ℂ (M z₀) α * ρ rs α).sum : M z₀) := rfl

end GenR

section Main
variable {k n : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ}
-- evPoly
example (a₀ : Fin (k + 1) → ℂ) : evPoly a₀ = (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) a₀ : R k →+* ℂ) := rfl

-- P
example (a₀ : Fin (k + 1) → ℂ) : P a₀ = (RingHom.ker (evPoly a₀) : Ideal (R k)) := rfl

-- evLoc
example (a₀ : Fin (k + 1) → ℂ) : evLoc a₀ = (IsLocalization.lift (M := (P a₀).primeCompl) (g := evPoly a₀)
    fun y => isUnit_iff_ne_zero.mpr (evPoly_ne_zero y) : LocRing a₀ →+* ℂ) := rfl

-- ι
example (a₀ : Fin (k + 1) → ℂ) : ι a₀ =
    (IsLocalization.lift (M := (P a₀).primeCompl) (g := algebraMap (R k) (FQpair.Fk k))
    fun y => IsLocalization.map_units (FQpair.Fk k) (⟨y, primeCompl_le a₀ y.2⟩ : nonZeroDivisors (R k)) : LocRing a₀ →+* FQpair.Fk k) := rfl

-- RegAt
example (a₀ : Fin (k + 1) → ℂ) (x : FQ k) : RegAt a₀ x = (∃ y : LocRing a₀, ι a₀ y = FQ.toFrac x : Prop) := rfl

-- evalAt
open Classical in
example (a₀ : Fin (k + 1) → ℂ) (x : FQ k) : evalAt a₀ x = (if h : RegAt a₀ x then evLoc a₀ h.choose else 0 : ℂ) := rfl

-- specPoly
example (a₀ : Fin (k + 1) → ℂ) (p : (FQ k)[X]) : specPoly a₀ p =
    (p.sum fun i c => Polynomial.C (evalAt a₀ c) * Polynomial.X ^ i : ℂ[X]) := rfl

-- rootsAt
example (a₀ : Fin (k + 1) → ℂ) (rs : RootSumC (FQ k) (LvlK (FQ k) n)) : rootsAt a₀ rs =
    (open Classical in (specPoly a₀ (CompPoly.CPolynomial.toPoly rs.R)).roots.toFinset : Finset ℂ) := rfl

-- rootArgAt
example (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (rs : RootSumC (FQ k) (LvlK (FQ k) n)) (α : ℂ) : rootArgAt
    (a₀ := a₀) (z₀ := z₀) T g rs α =
    (evalF (specT a₀ z₀ T g).2 (CompPoly.CPolynomial.toPoly rs.S) (algebraMap ℂ (M z₀) α) : M z₀) := rfl

-- AllReg
example (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (f : LvlK (FQ k) n) (c : TowerIntegralCertK T f) : AllReg
    (a₀ := a₀) (z₀ := z₀) T g f c = (let Rg := (specT a₀ z₀ T g).1
  let sp := (specT a₀ z₀ T g).2
  let RP : CompPoly.CPolynomial (FQ k) → Prop := fun p =>
    ∀ i, RegAt a₀ ((CompPoly.CPolynomial.toPoly p).coeff i)
  let LP : CompPoly.CPolynomial (LvlK (FQ k) n) → Prop := fun p =>
    ∀ i, Rg ((CompPoly.CPolynomial.toPoly p).coeff i)
  Rg f ∧ Rg c.v ∧ (∀ cu ∈ c.logs, RegAt a₀ cu.1 ∧ Rg cu.2 ∧ sp cu.2 ≠ 0) ∧
  ∀ rs ∈ c.roots, RP rs.R ∧ RP rs.u ∧ RP rs.v ∧
    evalAt a₀ (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ≠ 0 ∧
    RegAt a₀ rs.e ∧ evalAt a₀ rs.e ≠ 0 ∧ Rg rs.B ∧ sp rs.B ≠ 0 ∧
    LP rs.S ∧ LP rs.A ∧ LP rs.Q ∧ LP rs.g ∧ LP rs.H : Prop) := rfl

-- antiGermAt
example (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f)
    (ℓ : LvlK (FQ k) n → M z₀) (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀) : antiGermAt (a₀ := a₀)
    (z₀ := z₀) T g c ℓ ρ =
    ((specT a₀ z₀ T g).2 c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (evalAt a₀ cu.1) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsAt a₀ rs, algebraMap ℂ (M z₀) α * ρ rs α).sum : M z₀) := rfl

-- DMon
example (D : List (R k)) : DMon D =
    (Submonoid.closure ({d | d ∈ D} ∪ {d | ∃ z : ℤ, z ≠ 0 ∧ d = MvPolynomial.C z}) : Submonoid (R k)) := rfl

-- DRegQ
example (D : List (R k)) (x : FQ k) : DRegQ D x =
    (∃ p d : R k, d ∈ DMon D ∧ FQ.toFrac x = algebraMap (R k) (FQpair.Fk k) p / algebraMap (R k) (FQpair.Fk k) d : Prop) := rfl

-- DNZQ
example (D : List (R k)) (x : FQ k) : DNZQ D x = (∃ p d : R k, p ∈ DMon D ∧ d ∈ DMon D ∧
    FQ.toFrac x = algebraMap (R k) (FQpair.Fk k) p / algebraMap (R k) (FQpair.Fk k) d : Prop) := rfl

-- fracD
example {K : Type} [Field K] [DecidableEq K] (Rg : K → Prop) (CQ : K[X] → Prop) (z : Frac K) : fracD Rg CQ z =
    (∃ p q : K[X], (∀ i, Rg (p.coeff i)) ∧ (∀ i, Rg (q.coeff i)) ∧ CQ q ∧
    Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q : Prop) := rfl

-- fracDNZ
example {K : Type} [Field K] [DecidableEq K] (Rg : K → Prop) (CQ : K[X] → Prop) (z : Frac K) : fracDNZ Rg CQ z =
    (∃ p q : K[X], (∀ i, Rg (p.coeff i)) ∧ (∀ i, Rg (q.coeff i)) ∧ CQ p ∧ CQ q ∧
    Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q : Prop) := rfl

-- DRegT0
example (D : List (R k)) : DRegT0 D = (let CQ : (FQ k)[X] → Prop := fun q => DNZQ D q.leadingCoeff
  (fracD (DRegQ D) CQ, fracDNZ (DRegQ D) CQ) : (LvlK (FQ k) 0 → Prop) × (LvlK (FQ k) 0 → Prop)) := rfl

-- DMono
example {K : Type} [Field K] (P2 : K → Prop) (stepP : Prop) (q : K[X]) : DMono P2 stepP q =
    (∃ c m, P2 c ∧ q = Polynomial.C c * Polynomial.X ^ m ∧ (0 < m → stepP) : Prop) := rfl

-- DOne
example {n : ℕ} (P01 P02 : LvlK (FQ k) 0 → Prop) (stepP : Prop) (q : (LvlK (FQ k) n)[X]) : DOne P01 P02 stepP q =
    ((∀ i, ∃ c₀, P01 c₀ ∧ q.coeff i = Risch.TB.AI.upZ n c₀) ∧
    (∃ c₀, P02 c₀ ∧ q.leadingCoeff = Risch.TB.AI.upZ n c₀) ∧ stepP : Prop) := rfl

-- DAll
example (D : List (R k)) {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n)
    (c : TowerIntegralCertK T f) : DAll D T f c = (let P := DRegT D T
  let RP : CompPoly.CPolynomial (FQ k) → Prop := fun p =>
    ∀ i, DRegQ D ((CompPoly.CPolynomial.toPoly p).coeff i)
  let LP : CompPoly.CPolynomial (LvlK (FQ k) n) → Prop := fun p =>
    ∀ i, P.1 ((CompPoly.CPolynomial.toPoly p).coeff i)
  DTower D T ∧ P.1 f ∧ P.1 c.v ∧ (∀ cu ∈ c.logs, DRegQ D cu.1 ∧ P.2 cu.2) ∧
  ∀ rs ∈ c.roots, RP rs.R ∧ RP rs.u ∧ RP rs.v ∧
    DNZQ D (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ∧ DNZQ D rs.e ∧ P.2 rs.B ∧
    LP rs.S ∧ LP rs.A ∧ LP rs.Q ∧ LP rs.g ∧ LP rs.H : Prop) := rfl

-- DWit.prodD
example (w : DWit k) (is : List ℕ) : DWit.prodD w is =
    ((is.map fun i => polyFQ (w.D.getD i FQpair.pone)).prod : FQ k) := rfl

-- DWit.find
example (w : DWit k) (x : FQ k) : DWit.find w x =
    (w.tbl.find? fun e => decide (e.1 = x) : Option (FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ)) := rfl

-- chkRegQ
example (w : DWit k) (x : FQ k) : chkRegQ w x = (decide (x = 0) ||
    match w.find x with
    | some (_, p, _, ds, zd, _) => decide (zd ≠ 0) && decide ((zd : FQ k) * x * w.prodD ds = polyFQ p)
    | none => false : Bool) := rfl

-- chkNZQ
example (w : DWit k) (x : FQ k) : chkNZQ w x = (match w.find x with
  | some (_, _, ns, ds, zd, zn) => decide (zd ≠ 0) && decide (zn ≠ 0) &&
      decide ((zd : FQ k) * x * w.prodD ds = (zn : FQ k) * w.prodD ns)
  | none => false : Bool) := rfl

-- asFrac
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} (z : LvlK K (n + 1)) : asFrac z =
    (z : Frac (LvlK K n)) := rfl

-- asFrac0
example {K : Type} [Field K] [DecidableEq K] [CharZero K] (z : LvlK K 0) : asFrac0 z = (z : Frac K) := rfl

-- allCoeffs
example {K : Type} [Field K] [DecidableEq K] (chk : K → Bool) (p : CompPoly.CPolynomial K) : allCoeffs chk p =
    ((List.range (p.natDegree + 1)).all fun i => chk (p.coeff i) : Bool) := rfl

-- chkT0
example (w : DWit k) : chkT0 w = (-- reduced fractions have monic denominators: class 1's leading coefficient is `1`
  (fun z => allCoeffs (chkRegQ w) (asFrac0 z).1.num && allCoeffs (chkRegQ w) (asFrac0 z).1.den,
   fun z => allCoeffs (chkRegQ w) (asFrac0 z).1.num && allCoeffs (chkRegQ w) (asFrac0 z).1.den &&
     chkNZQ w (asFrac0 z).1.num.leadingCoeff) : (LvlK (FQ k) 0 → Bool) × (LvlK (FQ k) 0 → Bool)) := rfl

-- chkMono
example {K : Type} [Field K] [DecidableEq K] (P2 : K → Bool) (stepOK : Bool)
    (q : CompPoly.CPolynomial K) : chkMono P2 stepOK q =
    ((List.range q.natDegree).all (fun i => decide (q.coeff i = 0)) && P2 q.leadingCoeff &&
    (decide (q.natDegree = 0) || stepOK) : Bool) := rfl

-- chkDown
example {n : ℕ} (P : LvlK (FQ k) 0 → Bool) (z : LvlK (FQ k) n) : chkDown P z = (match downZ n z with
  | some c₀ => P c₀
  | none => false : Bool) := rfl

-- chkOne
example {n : ℕ} (P01 P02 : LvlK (FQ k) 0 → Bool) (stepOK : Bool)
    (q : CompPoly.CPolynomial (LvlK (FQ k) n)) : chkOne P01 P02 stepOK q =
    ((List.range (q.natDegree + 1)).all (fun i => chkDown P01 (q.coeff i)) &&
    chkDown P02 q.leadingCoeff && stepOK : Bool) := rfl

-- checkDAll
example (w : DWit k) {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n)
    (c : TowerIntegralCertK T f) : checkDAll w T f c = (let P := chkT w T
  w.D.all (fun d => !d.val.isZero) && chkTower w T && P.1 f && P.1 c.v &&
  c.logs.all (fun cu => chkRegQ w cu.1 && P.2 cu.2) &&
  c.roots.all fun rs =>
    allCoeffs (chkRegQ w) rs.R && allCoeffs (chkRegQ w) rs.u && allCoeffs (chkRegQ w) rs.v &&
    chkNZQ w rs.R.leadingCoeff && chkNZQ w rs.e && P.2 rs.B &&
    allCoeffs P.1 rs.S && allCoeffs P.1 rs.A && allCoeffs P.1 rs.Q && allCoeffs P.1 rs.g &&
    allCoeffs P.1 rs.H : Bool) := rfl

-- DWit.DR
example (w : DWit k) : DWit.DR w = (w.D.map fun d => denK k d.val : List (R k)) := rfl

-- polyFQ
example (p : PolyK k) : polyFQ p = (FQ.mk ⟨p, FQpair.pone, rfl⟩ : FQ k) := rfl

-- realFormAt
example (a₀ : Fin (k + 1) → ℂ) {T : TowerK (FQ k) n} {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (V : ℝ → ℂ)
    (U : LvlK (FQ k) n → ℝ → ℂ) (S : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℂ)
    (θ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℝ) : realFormAt a₀ c V U S θ =
    (realFormG (evalAt a₀) (rootsAt a₀) c V U S θ : ℝ → ℝ) := rfl

-- LocRing
example (a₀ : Fin (k + 1) → ℂ) : LocRing a₀ = Localization.AtPrime (P a₀) := rfl

-- IsPHom (the structure: its constructor's fields, in order)
example {K L : Type} [Field K] [Field L] (Reg : K → Prop) (sp : K → L) :
    type_of% (@IsPHom.mk K L _ _ Reg sp) =
    ((Reg 0 ∧ sp 0 = 0) → (Reg 1 ∧ sp 1 = 1) →
    (∀ {x y}, Reg x → Reg y → Reg (x + y) ∧ sp (x + y) = sp x + sp y) →
    (∀ {x y}, Reg x → Reg y → Reg (x * y) ∧ sp (x * y) = sp x * sp y) →
    (∀ {x}, Reg x → Reg (-x) ∧ sp (-x) = -sp x) →
    (∀ {x}, Reg x → sp x ≠ 0 → Reg x⁻¹ ∧ sp x⁻¹ = (sp x)⁻¹) → IsPHom Reg sp) := rfl

-- DWit (the structure)
example : type_of% @DWit.mk = ∀ {k : ℕ}, List (PolyK k) → List
    (FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ) → DWit k := rfl

-- specT (both equations)
example (a₀ : Fin (k + 1) → ℂ) (z₀ : ℂ) (g : Fin 1 → M z₀) : specT a₀ z₀ .base g =
    (fracReg (RegAt a₀) (fun c => algebraMap ℂ (M z₀) (evalAt a₀ c)) (g 0),
     fracSp (RegAt a₀) (fun c => algebraMap ℂ (M z₀) (evalAt a₀ c)) (g 0)) := rfl
example (a₀ : Fin (k + 1) → ℂ) (z₀ : ℂ) (T : TowerK (FQ k) n) (s : StepK (FQ k) n) (g : Fin (n + 2) → M z₀) :
    specT a₀ z₀ (.snoc T s) g =
    (fracReg (specT a₀ z₀ T (Fin.init g)).1 (specT a₀ z₀ T (Fin.init g)).2 (g (Fin.last _)),
     fracSp (specT a₀ z₀ T (Fin.init g)).1 (specT a₀ z₀ T (Fin.init g)).2 (g (Fin.last _))) := rfl

-- GensOK (the three equations)
example (a₀ : Fin (k + 1) → ℂ) (z₀ : ℂ) (g : Fin 1 → M z₀) : GensOK a₀ z₀ .base g = (g 0 = X z₀) := rfl
example (a₀ : Fin (k + 1) → ℂ) (z₀ : ℂ) (T : TowerK (FQ k) n) (b : LvlK (FQ k) n) (g : Fin (n + 2) → M z₀) :
    GensOK a₀ z₀ (.snoc T (.exp b)) g = (GensOK a₀ z₀ T (Fin.init g) ∧ (specT a₀ z₀ T (Fin.init g)).1 b ∧
      g (Fin.last _) ≠ 0 ∧ (g (Fin.last _))′ = ((specT a₀ z₀ T (Fin.init g)).2 b)′ * g (Fin.last _)) := rfl
example (a₀ : Fin (k + 1) → ℂ) (z₀ : ℂ) (T : TowerK (FQ k) n) (u : LvlK (FQ k) n) (hu : u ≠ 0)
    (g : Fin (n + 2) → M z₀) :
    GensOK a₀ z₀ (.snoc T (.log u hu)) g = (GensOK a₀ z₀ T (Fin.init g) ∧ (specT a₀ z₀ T (Fin.init g)).1 u ∧
      (specT a₀ z₀ T (Fin.init g)).2 u ≠ 0 ∧
      (g (Fin.last _))′ = ((specT a₀ z₀ T (Fin.init g)).2 u)′ / (specT a₀ z₀ T (Fin.init g)).2 u) := rfl

-- DRegT (both equations)
example (D : List (R k)) : DRegT D .base = DRegT0 D := rfl
example (D : List (R k)) (T : TowerK (FQ k) n) (s : StepK (FQ k) n) : DRegT D (.snoc T s) =
    (let P := DRegT D T
    let P0 := DRegT0 D
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let monoP : Prop := match s with
      | .exp _ => True
      | .log u _ => P.2 (T.D u)
    let oneP : Prop := match s with
      | .exp b => ∃ b₀, b = Risch.TB.AI.upZ n b₀ ∧ P0.1 b₀ ∧ P0.2 (D0 b₀)
      | .log u _ => ∃ u₀, u = Risch.TB.AI.upZ n u₀ ∧ P0.2 u₀ ∧ P0.2 (D0 u₀)
    let CQ : (LvlK (FQ k) n)[X] → Prop := fun q => DMono P.2 monoP q ∨ DOne P0.1 P0.2 oneP q
    (fracD P.1 CQ, fracDNZ P.1 CQ)) := rfl

-- DTower (the three equations)
example (D : List (R k)) : DTower D .base = True := rfl
example (D : List (R k)) (T : TowerK (FQ k) n) (b : LvlK (FQ k) n) :
    DTower D (.snoc T (.exp b)) = (DTower D T ∧ (DRegT D T).1 b) := rfl
example (D : List (R k)) (T : TowerK (FQ k) n) (u : LvlK (FQ k) n) (hu : u ≠ 0) :
    DTower D (.snoc T (.log u hu)) = (DTower D T ∧ (DRegT D T).2 u) := rfl

-- downZ (both equations)
example {K : Type} [Field K] [DecidableEq K] [CharZero K] (z : LvlK K 0) : downZ 0 z = some z := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] (z : LvlK K (n + 1)) : downZ (n + 1) z =
    (let f := (asFrac z).1
    if f.num.natDegree = 0 ∧ f.den.natDegree = 0 then downZ n (f.num.coeff 0 / f.den.coeff 0) else none) := rfl

-- chkT (both equations)
example (w : DWit k) : chkT w .base = chkT0 w := rfl
example (w : DWit k) (T : TowerK (FQ k) n) (s : StepK (FQ k) n) : chkT w (.snoc T s) =
    (let P := chkT w T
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
       CQ (asFrac z).1.num && CQ (asFrac z).1.den)) := rfl

-- chkTower (the three equations)
example (w : DWit k) : chkTower w .base = true := rfl
example (w : DWit k) (T : TowerK (FQ k) n) (b : LvlK (FQ k) n) :
    chkTower w (.snoc T (.exp b)) = (chkTower w T && (chkT w T).1 b) := rfl
example (w : DWit k) (T : TowerK (FQ k) n) (u : LvlK (FQ k) n) (hu : u ≠ 0) :
    chkTower w (.snoc T (.log u hu)) = (chkTower w T && (chkT w T).2 u) := rfl

end Main

/-! ### Statements -/

-- base_isPHomC
theorem base_isPHomC :
    ∀ {k : ℕ} (a₀ : Fin (k + 1) → ℂ),
      IsPHom (RegAt a₀) (evalAt a₀) :=
  @_root_.Risch.Loc.base_isPHomC
example : type_of% @base_isPHomC = type_of% @_root_.Risch.Loc.base_isPHomC := rfl
#same_binders base_isPHomC _root_.Risch.Loc.base_isPHomC

-- evalAt_fvar
theorem evalAt_fvar :
    ∀ {k : ℕ} (a₀ : Fin (k + 1) → ℂ) (i : Fin (k + 1)),
      evalAt a₀ (FQ.fvar k i) = a₀ i :=
  @_root_.Risch.Loc.evalAt_fvar
example : type_of% @evalAt_fvar = type_of% @_root_.Risch.Loc.evalAt_fvar := rfl
#same_binders evalAt_fvar _root_.Risch.Loc.evalAt_fvar

-- evalAt_ratCast
theorem evalAt_ratCast :
    ∀ {k : ℕ} (a₀ : Fin (k + 1) → ℂ) (q : ℚ),
      evalAt a₀ (q : FQ k) = q :=
  @_root_.Risch.Loc.evalAt_ratCast
example : type_of% @evalAt_ratCast = type_of% @_root_.Risch.Loc.evalAt_ratCast := rfl
#same_binders evalAt_ratCast _root_.Risch.Loc.evalAt_ratCast

-- evalAt_real
theorem evalAt_real :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} (ha : ∀ i, (a₀ i).im = 0) (x : FQ k),
      (evalAt a₀ x).im = 0 :=
  @_root_.Risch.Loc.evalAt_real
example : type_of% @evalAt_real = type_of% @_root_.Risch.Loc.evalAt_real := rfl
#same_binders evalAt_real _root_.Risch.Loc.evalAt_real

-- specT_isPHom
theorem specT_isPHom :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀),
      IsPHom (specT a₀ z₀ T g).1 (specT a₀ z₀ T g).2 :=
  @_root_.Risch.Loc.specT_isPHom
example : type_of% @specT_isPHom = type_of% @_root_.Risch.Loc.specT_isPHom := rfl
#same_binders specT_isPHom _root_.Risch.Loc.specT_isPHom

-- specT_cst
theorem specT_cst :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {c : FQ k}
      (hc : RegAt a₀ c),
      (specT a₀ z₀ T g).1 (LvlK.cst n c) ∧
      (specT a₀ z₀ T g).2 (LvlK.cst n c) = algebraMap ℂ (M z₀) (evalAt a₀ c) :=
  @_root_.Risch.Loc.specT_cst
example : type_of% @specT_cst = type_of% @_root_.Risch.Loc.specT_cst := rfl
#same_binders specT_cst _root_.Risch.Loc.specT_cst

-- specT_D
theorem specT_D :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
      (hg : GensOK a₀ z₀ T g) {z : LvlK (FQ k) n} (hz : (specT a₀ z₀ T g).1 z),
      (specT a₀ z₀ T g).1 (T.D z) ∧ (specT a₀ z₀ T g).2 (T.D z) = ((specT a₀ z₀ T g).2 z)′ :=
  @_root_.Risch.Loc.specT_D
example : type_of% @specT_D = type_of% @_root_.Risch.Loc.specT_D := rfl
#same_binders specT_D _root_.Risch.Loc.specT_D

-- loc_sound
theorem loc_sound :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
      {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hg : GensOK a₀ z₀ T g)
      (hr : AllReg (a₀ := a₀) (z₀ := z₀) T g f c),
      (specT a₀ z₀ T g).2 f = ((specT a₀ z₀ T g).2 c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M z₀) (evalAt a₀ cu.1) *
        Differential.logDeriv ((specT a₀ z₀ T g).2 cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsAt a₀ rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArgAt (a₀ := a₀) T g rs α)).sum :=
  @_root_.Risch.Loc.loc_sound
example : type_of% @loc_sound = type_of% @_root_.Risch.Loc.loc_sound := rfl
#same_binders loc_sound _root_.Risch.Loc.loc_sound

-- loc_germ
theorem loc_germ :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
      {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hg : GensOK a₀ z₀ T g)
      (hr : AllReg (a₀ := a₀) (z₀ := z₀) T g f c) (ℓ : LvlK (FQ k) n → M z₀)
      (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀)
      (hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = (specT a₀ z₀ T g).2 cu.2)
      (hρ : ∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgAt (a₀ := a₀) T g rs α),
      (antiGermAt (a₀ := a₀) T g c ℓ ρ)′ = (specT a₀ z₀ T g).2 f :=
  @_root_.Risch.Loc.loc_germ
example : type_of% @loc_germ = type_of% @_root_.Risch.Loc.loc_germ := rfl
#same_binders loc_germ _root_.Risch.Loc.loc_germ

-- dRegT_sound
theorem dRegT_sound :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)
      (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g),
      (∀ z, (DRegT D T).1 z → (specT a₀ z₀ T g).1 z) ∧
      (∀ z, (DRegT D T).2 z → (specT a₀ z₀ T g).1 z ∧ (specT a₀ z₀ T g).2 z ≠ 0) :=
  @_root_.Risch.Loc.dRegT_sound
example : type_of% @dRegT_sound = type_of% @_root_.Risch.Loc.dRegT_sound := rfl
#same_binders dRegT_sound _root_.Risch.Loc.dRegT_sound

-- dAll_sound
theorem dAll_sound :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)
      (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hc : DAll D T f c),
      AllReg (a₀ := a₀) (z₀ := z₀) T g f c :=
  @_root_.Risch.Loc.dAll_sound
example : type_of% @dAll_sound = type_of% @_root_.Risch.Loc.dAll_sound := rfl
#same_binders dAll_sound _root_.Risch.Loc.dAll_sound

-- checkDAll_sound
theorem checkDAll_sound :
    ∀ {k : ℕ} (w : DWit k) {n : ℕ} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f)
      (h : checkDAll w T f c = true),
      DAll w.DR T f c ∧ ∀ d ∈ w.D, denK k d.val ≠ 0 :=
  @_root_.Risch.Loc.checkDAll_sound
example : type_of% @checkDAll_sound = type_of% @_root_.Risch.Loc.checkDAll_sound := rfl
#same_binders checkDAll_sound _root_.Risch.Loc.checkDAll_sound

-- loc_germ_of_D
theorem loc_germ_of_D :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} {D : List (R k)} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hDc : DAll D T f c)
      (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) (ℓ : LvlK (FQ k) n → M z₀)
      (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀)
      (hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = (specT a₀ z₀ T g).2 cu.2)
      (hρ : ∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgAt (a₀ := a₀) T g rs α),
      (antiGermAt (a₀ := a₀) T g c ℓ ρ)′ = (specT a₀ z₀ T g).2 f :=
  @_root_.Risch.Loc.loc_germ_of_D
example : type_of% @loc_germ_of_D = type_of% @_root_.Risch.Loc.loc_germ_of_D := rfl
#same_binders loc_germ_of_D _root_.Risch.Loc.loc_germ_of_D

-- loc_real
theorem loc_real :
    ∀ {k n : ℕ} {a₀ : Fin (k + 1) → ℂ} {D : List (R k)} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hDc : DAll D T f c)
      (hreal : ∀ i, (a₀ i).im = 0) (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (J : Set ℝ) (hJo : IsOpen J)
      (hJc : IsPreconnected J) (g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ))
      (hg : ∀ (s : ℝ) (hs : s ∈ J), GensOK a₀ (s : ℂ) T (g s hs)) (hcoh : ∀ i, CohF J fun s hs => g s hs i)
      (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
      (htop : ∀ (s : ℝ) (hs : s ∈ J), (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt),
      ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK (FQ k) n → ℝ → ℂ) (S : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℂ)
        (θ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℝ),
        RealRep (J \ Z) (fun s hs => (specT a₀ (s : ℂ) T (g s hs.1)).2 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => (specT a₀ (s : ℂ) T (g s hs.1)).2 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs,
          RealRep (J \ Z) (fun s hs => rootArgAt (a₀ := a₀) T (g s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormAt a₀ c V U S θ y = F t - realFormAt a₀ c V U S θ t :=
  @_root_.Risch.Loc.loc_real
example : type_of% @loc_real = type_of% @_root_.Risch.Loc.loc_real := rfl
#same_binders loc_real _root_.Risch.Loc.loc_real

-- realization_dense
theorem realization_dense :
    ∀ {k n : ℕ} {a₀ : Fin (k + 1) → ℂ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
      (hT : DTower D T) (a b : ℝ) (hab : a < b),
      ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧ ∃ G : Fin (n + 1) → ℂ → ℂ,
      ∃ hG : ∀ s ∈ Set.Ioo l u, ∀ i, AnalyticAt ℂ (G i) (s : ℂ),
        ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T fun i => mk (s : ℂ) (G i) (hG s hs i).meromorphicAt :=
  @_root_.Risch.Loc.realization_dense
example : type_of% @realization_dense = type_of% @_root_.Risch.Loc.realization_dense := rfl
#same_binders realization_dense _root_.Risch.Loc.realization_dense

-- loc_real_nonvacuous_at
theorem loc_real_nonvacuous_at :
    ∀ {k n : ℕ} {a₀ : Fin (k + 1) → ℂ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
      {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hDc : DAll D T f c) (a b : ℝ) (hab : a < b),
      ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
      ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
        (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
        (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
        (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
        ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
          (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt :=
  @_root_.Risch.Loc.loc_real_nonvacuous_at
example : type_of% @loc_real_nonvacuous_at = type_of% @_root_.Risch.Loc.loc_real_nonvacuous_at := rfl
#same_binders loc_real_nonvacuous_at _root_.Risch.Loc.loc_real_nonvacuous_at

-- exists_real_avoid
theorem exists_real_avoid :
    ∀ {k : ℕ} (D : List (R k)) (hD : ∀ d ∈ D, d ≠ 0),
      ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ ∀ d ∈ D, evPoly a₀ d ≠ 0 :=
  @_root_.Risch.Loc.exists_real_avoid
example : type_of% @exists_real_avoid = type_of% @_root_.Risch.Loc.exists_real_avoid := rfl
#same_binders exists_real_avoid _root_.Risch.Loc.exists_real_avoid

-- loc_real_nonvacuous
theorem loc_real_nonvacuous :
    ∀ {k n : ℕ} {D : List (R k)} (hD0 : ∀ d ∈ D, d ≠ 0) (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hDc : DAll D T f c),
      ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ (∀ d ∈ D, evPoly a₀ d ≠ 0) ∧
      ∀ a b : ℝ, a < b → ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
        ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
          (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
          (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
          (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
          ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
            (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt :=
  @_root_.Risch.Loc.loc_real_nonvacuous
example : type_of% @loc_real_nonvacuous = type_of% @_root_.Risch.Loc.loc_real_nonvacuous := rfl
#same_binders loc_real_nonvacuous _root_.Risch.Loc.loc_real_nonvacuous

-- loc_real_nonvacuous_of_check
theorem loc_real_nonvacuous_of_check :
    ∀ {k n : ℕ} (w : DWit k) (T : TowerK (FQ k) n) {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f)
      (h : checkDAll w T f c = true),
      ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ (∀ d ∈ w.DR, evPoly a₀ d ≠ 0) ∧
      ∀ a b : ℝ, a < b → ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
        ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
          (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
          (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
          (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
          ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
            (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt :=
  @_root_.Risch.Loc.loc_real_nonvacuous_of_check
example : type_of% @loc_real_nonvacuous_of_check = type_of% @_root_.Risch.Loc.loc_real_nonvacuous_of_check := rfl
#same_binders loc_real_nonvacuous_of_check _root_.Risch.Loc.loc_real_nonvacuous_of_check


end Adr73Check
