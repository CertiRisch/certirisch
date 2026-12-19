import Risch.Loc.Real
import Risch.Loc.Print
import Risch.S2b.CompleteOn
import Risch.TB.Instance
import Risch.FF.Canon

/-!
# Localization route (ADR 0070 §8.2): permanent tests

* Layer R's worked examples (non-vacuity, checklist item 10): `ex_exp` (`∫ e^{a x}`, `a₀ = 1`, `J = ℝ`)
  and `ex_atan` (`∫ 1/(x² + a²)`, `a₀ = 2`, `J = ℝ`), with `#guard`s that the run produces a
  certificate for exactly these `T`, `f`, that it is checked, that the producer's `D` is accepted by
  `checkDAll`, and that no factor of `D` vanishes at the example's `a₀`.
* Probes: `e^{a x}` at `a = 0` is outside the claim ("not covered by this proof"); every
  single-factor forgery of `D` (a factor replaced by `1`) and a zero factor are refused; integer
  content (`zd ≠ 1`) is accepted and its forgeries refused; the class-3 `b₀` clause (approved
  2026-12-18) refuses `b₀ = x/a + 1/(a(a−1))` where the clause without `P0.1 b₀` accepts it.
* Printing `D`: the factoring pass's re-check (multiplying back) and its forgeries; the wording "not
  covered by this proof".

The producer is untrusted (only `checkDAll` decides); it is a copy of the corpus probe's.
-/

set_option autoImplicit false


open Filter Topology

noncomputable section

namespace Risch.Loc.Ex
open Risch Risch.FF Risch.Analytic Risch.S2 Risch.Loc
open Risch.Analytic.A6 Risch.Analytic.A6b
open scoped Differential

/-! ## `∫ e^{a x}` at `a = 1` -/

/-- `a = 1`. -/
abbrev a1 : Fin 1 → ℂ := fun _ => 1

/-- `b = a·x`. -/
def bExp : LvlK (FQ 0) 0 := LvlK.cst 0 (FQ.fvar 0 0) * LvlK.x 0
/-- The tower `x, t = e^{a x}`. -/
def TExp : TowerK (FQ 0) 1 := .snoc .base (.exp bExp)
/-- The integrand `t`. -/
def fExp : LvlK (FQ 0) 1 := LvlK.t 0

/-- The generators at `s`: `z` and `exp z`. -/
def gExp (s : ℝ) : Fin 2 → M (s : ℂ) :=
  ![X (s : ℂ), mk (s : ℂ) Complex.exp (analyticAt_cexp).meromorphicAt]

theorem spec_bExp (s : ℝ) (g : Fin 1 → M (s : ℂ)) (hg : g 0 = X (s : ℂ)) :
    (specT a1 (s : ℂ) .base g).1 bExp ∧ (specT a1 (s : ℂ) .base g).2 bExp = X (s : ℂ) := by
  have h := specT_isPHom (a₀ := a1) (z₀ := (s : ℂ)) .base g
  have hc := specT_cst (a₀ := a1) (z₀ := (s : ℂ)) .base g (regAt_fvar a1 0)
  have hx : (specT a1 (s : ℂ) .base g).1 (LvlK.x 0) ∧ (specT a1 (s : ℂ) .base g).2 (LvlK.x 0) = g 0 :=
    fracSp_X (base_isPHom a1 (s : ℂ)) (g 0)
  have := RV.mul h hc hx
  refine ⟨this.1, ?_⟩
  rw [bExp, this.2, evalAt_fvar, hg]
  simp

theorem gensOK_exp (s : ℝ) : GensOK a1 (s : ℂ) TExp (gExp s) := by
  have h0 : Fin.init (gExp s) 0 = X (s : ℂ) := rfl
  have hb := spec_bExp s (Fin.init (gExp s)) h0
  have hl : gExp s (Fin.last 1) = mk (s : ℂ) Complex.exp (analyticAt_cexp).meromorphicAt := rfl
  refine ⟨h0, hb.1, ?_, ?_⟩
  · rw [hl]; exact mk_ne_zero _ analyticAt_cexp (Complex.exp_ne_zero _)
  · rw [hb.2, X_deriv, one_mul, hl, deriv_mk]
    congr 1
    exact Complex.deriv_exp

/-- **Worked example (`∫ e^{a x}`, `a₀ = 1`, `J = ℝ`).** -/
theorem ex_exp (c : TowerIntegralCertK TExp fExp) (hc : checkTowerIntegralK TExp fExp c = true)
    {D : List (R 0)} (hDc : DAll D TExp fExp c) (hD : ∀ d ∈ D, evPoly a1 d ≠ 0) :
    ∃ Z : Set ℝ, (∀ x : ℝ, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK (FQ 0) 1 → ℝ → ℂ) (S : RootSumC (FQ 0) (LvlK (FQ 0) 1) → ℂ → ℝ → ℂ)
        (θ : RootSumC (FQ 0) (LvlK (FQ 0) 1) → ℂ → ℝ → ℝ) (F : ℝ → ℝ),
        (∀ t : ℝ, HasDerivAt F (Real.exp t) t) ∧
          ∀ t ∉ Z, ∀ᶠ y in 𝓝 t, F y - realFormAt a1 c V U S θ y = F t - realFormAt a1 c V U S θ t := by
  have hF : ∀ s ∈ (Set.univ : Set ℝ), AnalyticAt ℂ Complex.exp (s : ℂ) := fun _ _ => analyticAt_cexp
  obtain ⟨Z, hZ, V, U, S, θ, -, -, -, -, F, hFd, hloc⟩ :=
    loc_real (a₀ := a1) TExp c hc hDc (fun _ => Complex.one_im) hD Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => gExp s) (fun s _ => gensOK_exp s)
      (fun i => fun r _ => ⟨fun z => (![fun z => z, Complex.exp] : Fin 2 → ℂ → ℂ) i z,
        Eventually.of_forall fun s _ => by
          refine Fin.cases ⟨MeromorphicAt.id _, rfl⟩ (fun j => ?_) i
          refine Fin.cases ⟨analyticAt_cexp.meromorphicAt, rfl⟩ (fun j' => j'.elim0) j⟩)
      Complex.exp hF (fun s _ => by
        show (specT a1 (s : ℂ) (.snoc .base (.exp bExp)) (gExp s)).2 (LvlK.t 0) = _
        exact (fracSp_X (specT_isPHom (a₀ := a1) (z₀ := (s : ℂ)) .base
          (Fin.init (gExp s))) (gExp s (Fin.last 1))).2)
  refine ⟨Z, fun x => hZ x trivial, V, U, S, θ, F, fun t => ?_, fun t ht => hloc t ⟨trivial, ht⟩⟩
  have := hFd t trivial
  rwa [← Complex.ofReal_exp, Complex.ofReal_re] at this

/-! ## `∫ 1/(x² + a²)` at `a = 2` -/

/-- `a = 2`. -/
abbrev a2 : Fin 1 → ℂ := fun _ => 2

/-- The integrand `1/(x² + a²)`. -/
def fAtan : LvlK (FQ 0) 0 := (LvlK.x 0 ^ 2 + LvlK.cst 0 (FQ.fvar 0 0) ^ 2)⁻¹

/-- `(z² + 4)⁻¹`. -/
def FcAtan : ℂ → ℂ := fun z => (z ^ 2 + 4)⁻¹

theorem atan_den_ne (s : ℝ) : (s : ℂ) ^ 2 + 4 ≠ 0 := by
  have : ((s ^ 2 + 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show s ^ 2 + 4 ≠ 0 by positivity)
  simpa using this

theorem atan_den_an (s : ℝ) : AnalyticAt ℂ (fun z : ℂ => z ^ 2 + 4) (s : ℂ) :=
  (analyticAt_id.pow 2).add analyticAt_const

theorem atan_an (s : ℝ) : AnalyticAt ℂ FcAtan (s : ℂ) := (atan_den_an s).inv (atan_den_ne s)

theorem spec_fAtan (s : ℝ) :
    (specT a2 (s : ℂ) .base fun _ => X (s : ℂ)).2 fAtan = mk (s : ℂ) FcAtan (atan_an s).meromorphicAt := by
  set g : Fin 1 → M (s : ℂ) := fun _ => X (s : ℂ)
  have h := specT_isPHom (a₀ := a2) (z₀ := (s : ℂ)) .base g
  have hc := specT_cst (a₀ := a2) (z₀ := (s : ℂ)) .base g (regAt_fvar a2 0)
  have hx : (specT a2 (s : ℂ) .base g).1 (LvlK.x 0) ∧ (specT a2 (s : ℂ) .base g).2 (LvlK.x 0) = g 0 :=
    fracSp_X (base_isPHom a2 (s : ℂ)) (g 0)
  have hden : (X (s : ℂ)) ^ 2 + algebraMap ℂ (M (s : ℂ)) (evalAt a2 (FQ.fvar 0 0)) ^ 2 =
      mk (s : ℂ) (fun z : ℂ => z ^ 2 + 4) (atan_den_an s).meromorphicAt := by
    rw [evalAt_fvar]
    show mk (s : ℂ) id _ ^ 2 + mk (s : ℂ) (fun _ => (2 : ℂ)) _ ^ 2 = _
    rw [mk_pow, mk_pow, mk_add]
    congr 1; funext z; simp; norm_num
  have hne : mk (s : ℂ) (fun z : ℂ => z ^ 2 + 4) (atan_den_an s).meromorphicAt ≠ 0 :=
    mk_ne_zero _ (atan_den_an s) (atan_den_ne s)
  have hs := RV.add h (RV.pow h hx 2) (RV.pow h hc 2)
  have hi := RV.inv h hs (by rw [hden]; exact hne)
  rw [fAtan, hi.2, hden, mk_inv (s : ℂ) (atan_den_an s) (atan_den_ne s)]
  rfl

/-- **Worked example (`∫ 1/(x² + a²)`, `a₀ = 2`, `J = ℝ`).** -/
theorem ex_atan (c : TowerIntegralCertK .base fAtan) (hc : checkTowerIntegralK .base fAtan c = true)
    {D : List (R 0)} (hDc : DAll D .base fAtan c) (hD : ∀ d ∈ D, evPoly a2 d ≠ 0) :
    ∃ Z : Set ℝ, (∀ x : ℝ, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK (FQ 0) 0 → ℝ → ℂ) (S : RootSumC (FQ 0) (LvlK (FQ 0) 0) → ℂ → ℝ → ℂ)
        (θ : RootSumC (FQ 0) (LvlK (FQ 0) 0) → ℂ → ℝ → ℝ) (F : ℝ → ℝ),
        (∀ t : ℝ, HasDerivAt F (t ^ 2 + 4)⁻¹ t) ∧
          ∀ t ∉ Z, ∀ᶠ y in 𝓝 t, F y - realFormAt a2 c V U S θ y = F t - realFormAt a2 c V U S θ t := by
  obtain ⟨Z, hZ, V, U, S, θ, -, -, -, -, F, hFd, hloc⟩ :=
    loc_real (a₀ := a2) .base c hc hDc (fun _ => by simp) hD Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => fun _ => X (s : ℂ)) (fun _ _ => rfl)
      (fun _ => cohF_mk id fun s _ => MeromorphicAt.id _)
      FcAtan (fun s _ => atan_an s) (fun s _ => spec_fAtan s)
  refine ⟨Z, fun x => hZ x trivial, V, U, S, θ, F, fun t => ?_, fun t ht => hloc t ⟨trivial, ht⟩⟩
  have := hFd t trivial
  have e : (FcAtan (t : ℂ)).re = (t ^ 2 + 4)⁻¹ := by
    have : FcAtan (t : ℂ) = ((t ^ 2 + 4)⁻¹ : ℝ) := by simp [FcAtan]
    rw [this, Complex.ofReal_re]
  rwa [e] at this

end Risch.Loc.Ex

/-! ## The run, the producer and the probes (compiled evaluation) -/

namespace Risch.Loc.Prod
open Lean Risch Risch.FF Risch.S2 Risch.Loc Risch.Run Risch.PF Risch.TB Risch.M2I Risch.S2b

variable {k : ℕ}

def coeffsOf {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K) : List K :=
  (List.range (p.natDegree + 1)).map p.coeff

/-- The requests `(x, needsNonzero)` of `chkT` (mirrored). -/
def colT : {n : ℕ} → TowerK (FQ k) n →
    (LvlK (FQ k) n → List (FQ k × Bool)) × (LvlK (FQ k) n → List (FQ k × Bool))
  | 0, .base =>
    let r := fun z : LvlK (FQ k) 0 =>
      (coeffsOf (asFrac0 z).1.num ++ coeffsOf (asFrac0 z).1.den).map (·, false)
    (r, fun z => r z ++ [((asFrac0 z).1.num.leadingCoeff, true)])
  | n + 1, .snoc T s =>
    let P := colT T
    let P0 := colT (TowerK.base (K := FQ k))
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let isMono : CompPoly.CPolynomial (LvlK (FQ k) n) → Bool := fun q =>
      (List.range q.natDegree).all (fun i => decide (q.coeff i = 0))
    let mono := fun q : CompPoly.CPolynomial (LvlK (FQ k) n) =>
      P.2 q.leadingCoeff ++ (if q.natDegree = 0 then [] else match s with
        | .exp _ => []
        | .log u _ => P.2 (T.D u))
    let one := fun q : CompPoly.CPolynomial (LvlK (FQ k) n) =>
      ((coeffsOf q).flatMap fun c => match downZ n c with | some c₀ => P0.1 c₀ | none => []) ++
      (match downZ n q.leadingCoeff with | some c₀ => P0.2 c₀ | none => []) ++
      match s with
      | .exp b => (match downZ n b with | some b₀ => P0.1 b₀ ++ P0.2 (D0 b₀) | none => [])
      | .log u _ => (match downZ n u with | some u₀ => P0.2 u₀ ++ P0.2 (D0 u₀) | none => [])
    let CQ := fun q => if isMono q then mono q else one q
    let base := fun z : LvlK (FQ k) (n + 1) =>
      ((coeffsOf (asFrac z).1.num ++ coeffsOf (asFrac z).1.den).flatMap P.1) ++ CQ (asFrac z).1.den
    (base, fun z => base z ++ CQ (asFrac z).1.num)

def colTower : {n : ℕ} → TowerK (FQ k) n → List (FQ k × Bool)
  | 0, .base => []
  | _ + 1, .snoc T (.exp b) => colTower T ++ (colT T).1 b
  | _ + 1, .snoc T (.log u _) => colTower T ++ (colT T).2 u

def colAll {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n) (c : TowerIntegralCertK T f) :
    List (FQ k × Bool) :=
  let P := colT T
  let rq := fun (p : CompPoly.CPolynomial (FQ k)) => (coeffsOf p).map (·, false)
  colTower T ++ P.1 f ++ P.1 c.v ++
  c.logs.flatMap (fun cu => [(cu.1, false)] ++ P.2 cu.2) ++
  c.roots.flatMap fun rs =>
    rq rs.R ++ rq rs.u ++ rq rs.v ++ [(rs.R.leadingCoeff, true), (rs.e, true)] ++ P.2 rs.B ++
    ([rs.S, rs.A, rs.Q, rs.g, rs.H].flatMap fun p => (coeffsOf p).flatMap P.1)

def constOf : SP → Option ℤ
  | .c z => some z
  | _ => none

/-- Index of `p` in `D` (appending it if new). -/
def idx (D : Array (PolyK k)) (p : PolyK k) : Array (PolyK k) × ℕ :=
  match D.findIdx? (fun q => decide (polyFQ q = polyFQ p)) with
  | some i => (D, i)
  | none => (D.push p, D.size)

/-- **The producer** (untrusted). -/
def produce {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n) (c : TowerIntegralCertK T f) : DWit k := Id.run do
  let reqs := colAll T f c
  -- merge duplicates: needs-nonzero wins
  let mut xs : Array (FQ k × Bool) := #[]
  for (x, b) in reqs do
    match xs.findIdx? (fun e => decide (e.1 = x)) with
    | some i => xs := xs.modify i (fun e => (e.1, e.2 || b))
    | none => xs := xs.push (x, b)
  let mut D : Array (PolyK k) := #[]
  let mut tbl : List (FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ) := []
  for (x, nz) in xs do
    if decide (x = 0) then continue
    let pr := repCanon x
    let (zd, ds) ← match constOf pr.d.val with
      | some z => pure (z, [])
      | none => do let (D', i) := idx D pr.d; D := D'; pure (1, [i])
    let (zn, ns) ← if nz then match constOf pr.n.val with
      | some z => pure (z, [])
      | none => do let (D', i) := idx D pr.n; D := D'; pure (1, [i])
      else pure (1, [])
    tbl := tbl ++ [(x, pr.n, ns, ds, zd, zn)]
  return ⟨D.toList, tbl⟩

def vname (v : ℕ) : String := s!"c{v}"

partial def spStr : SP → String
  | .c z => toString z
  | .p v ts => "(" ++ " + ".intercalate (ts.map fun (e, a) =>
      let m := if e = 0 then "" else if e = 1 then vname v else s!"{vname v}^{e}"
      match a with
      | .c 1 => if m = "" then "1" else m
      | a => if m = "" then spStr a else spStr a ++ "*" ++ m) ++ ")"

/-- The forgery for factor `i`: `D[i]` replaced by `1` (claims its zeros need no exclusion). -/
def dropFactor (w : DWit k) (i : ℕ) : DWit k := ⟨w.D.set i FQpair.pone, w.tbl⟩


def repT : FQRep := fun x => Risch.FF.repCanon x

/-- `SP` at an integer point. -/
partial def spEval (a : ℕ → ℤ) : SP → ℤ
  | .c z => z
  | .p v ts => (ts.map fun (e, c) => spEval a c * a v ^ e).sum

/-- Structural equality of towers over `FQ 0` (the steps' data compared as field elements). -/
def towerEq : {n m : ℕ} → TowerK (FQ 0) n → TowerK (FQ 0) m → Bool
  | 0, 0, .base, .base => true
  | n + 1, m + 1, .snoc T s, .snoc T' s' =>
    towerEq T T' && if h : n = m then
      match s, s' with
      | .exp b, .exp b' => decide (h ▸ b = b')
      | .log u _, .log u' _ => decide (h ▸ u = u')
      | _, _ => false
    else false
  | _, _, _, _ => false

/-- The parameter `a`. -/
def aE : ExprK (FQ 0) := .cst (FQ.fvar 0 0)
/-- `e^{a x}`. -/
def eExp : ExprK (FQ 0) := .exp (.mul aE .x)
/-- `1/(x² + a²)`. -/
def eAtan : ExprK (FQ 0) := .inv (.add (.zpow .x 2) (.zpow aE 2))
/-- `x/2` (integer content in the answer `x²/4`). -/
def eHalf : ExprK (FQ 0) := .mul (.cst (1 / 2 : FQ 0)) .x

/-- The run's certificate with the producer's witness, as a function of the witness's edit. -/
def withRun (e : ExprK (FQ 0)) (edit : DWit 0 → DWit 0) : Option Bool :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ o _ (.integral c _) => some (checkDAll (edit (produce o.T o.top c)) o.T o.top c)
  | _ => none

/-- The run answers `integral` for `e` with tower `T'` and top `f'`, the certificate is checked, the
producer's `D` passes `checkDAll`, and no factor of `D` vanishes at the integer point `a`. -/
def linkOK {m : ℕ} (e : ExprK (FQ 0)) (T' : TowerK (FQ 0) m) (f' : LvlK (FQ 0) m) (a : ℤ) : Bool :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ o _ (.integral c _) =>
    let w := produce o.T o.top c
    towerEq o.T T' && (if h : o.n = m then decide (h ▸ o.top = f') else false) &&
      checkTowerIntegralK o.T o.top c && checkDAll w o.T o.top c &&
      w.D.all (fun d => spEval (fun _ => a) d.val != 0)
  | _ => false

/-- `D` (printed) for `e`. -/
def dOf (e : ExprK (FQ 0)) : List String :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ o _ (.integral c _) => (produce o.T o.top c).D.map fun d => spStr d.val
  | _ => []

-- the worked examples' hypotheses come from the run
#guard linkOK eExp Risch.Loc.Ex.TExp Risch.Loc.Ex.fExp 1
#guard linkOK eAtan .base Risch.Loc.Ex.fAtan 2

-- `e^{a x}` at `a = 0`: a factor of `D` vanishes, so `a = 0` is not covered by this proof
#guard dOf eExp == ["(c0)"]
#guard (match runE (towerBuilderFQ 0) repT true eExp with
  | .viaP _ o _ (.integral c _) => (produce o.T o.top c).D.any fun d => spEval (fun _ => 0) d.val == 0
  | _ => false)

-- forged `D`: each factor replaced by `1` is refused, and so is a zero factor (honest: accepted)
#guard withRun eExp id == some true
#guard withRun eAtan id == some true
#guard withRun eExp (fun w => dropFactor w 0) == some false
#guard (List.range 4).all fun i => withRun eAtan (fun w => dropFactor w i) == some false
#guard withRun eExp (fun w => ⟨w.D.set 0 FQpair.pzero, w.tbl⟩) == some false
#guard withRun eExp (fun w => ⟨w.D ++ [FQpair.pzero], w.tbl⟩) == some false
-- `zn := 0` (a nonzero claim with a zero numerator witness) is refused where nonzero is needed
#guard withRun eAtan (fun w => ⟨w.D, w.tbl.map fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, 0)⟩) == some false

-- integer content: some entry has `zd ≠ 1`, accepted; `zd := 0` and `zd := 1` forgeries refused
#guard (match runE (towerBuilderFQ 0) repT true eHalf with
  | .viaP _ o _ (.integral c _) => (produce o.T o.top c).tbl.any fun e => e.2.2.2.2.1 != 1
  | _ => false)
#guard withRun eHalf id == some true
#guard withRun eHalf (fun w => ⟨w.D, w.tbl.map fun e => if e.2.2.2.2.1 != 1 then
  (e.1, e.2.1, e.2.2.1, e.2.2.2.1, 0, e.2.2.2.2.2) else e⟩) == some false
#guard withRun eHalf (fun w => ⟨w.D, w.tbl.map fun e => if e.2.2.2.2.1 != 1 then
  (e.1, e.2.1, e.2.2.1, e.2.2.2.1, 1, e.2.2.2.2.2) else e⟩) == some false

/-! ### The class-3 `b₀` clause (approved 2026-12-18)

`b₀ = x/a + 1/(a(a−1))`: `D b₀ = 1/a` is regular and nonzero at `a = 1`, `b₀` is not regular there.
With `D = [a]` and a table certifying `1/a` only, the clause without `P0.1 b₀` (the draft's) accepts
`b₀`; the approved clause refuses it. The tower check `chkTower` refuses it as well (it certifies
`b₀` regular on its own), so no certificate passed the full draft checker through this clause: the
clause is what the proof of `dRegT_sound` uses. -/

def aF : FQ 0 := FQ.fvar 0 0
/-- `b₀ = x/a + 1/(a(a−1))`. -/
def b0 : LvlK (FQ 0) 0 := LvlK.x 0 / LvlK.cst 0 aF + LvlK.cst 0 (1 / (aF * (aF - 1)))
/-- `D = [a]`, the table certifying `1/a` regular and nonzero (`1·(1/a)·a = 1`) and `1`. -/
def wB : DWit 0 :=
  ⟨[(repCanon aF).n], [(1 / aF, (repCanon (1 : FQ 0)).n, [], [0], 1, 1),
    (1, (repCanon (1 : FQ 0)).n, [], [], 1, 1)]⟩

#guard decide ((TowerK.base (K := FQ 0)).D b0 = LvlK.cst 0 (1 / aF))
#guard (chkT0 wB).2 ((TowerK.base (K := FQ 0)).D b0)
#guard chkDown (k := 0) (fun b₀ => (chkT0 wB).2 ((TowerK.base (K := FQ 0)).D b₀)) (n := 0) b0
#guard !chkDown (k := 0) (fun b₀ => (chkT0 wB).1 b₀ && (chkT0 wB).2 ((TowerK.base (K := FQ 0)).D b₀)) (n := 0) b0
#guard !chkTower wB (TowerK.snoc TowerK.base (.exp b0))

/-! ### Printing `D`: the factoring pass (re-checked) and the wording -/

/-- `a/(x² + 1)`: its answer `a·arctan x` holds at `a = 0`, which `D` does not cover. -/
def eA21 : ExprK (FQ 0) := .mul aE (.inv (.add (.zpow .x 2) (.cst 1)))

def dW (e : ExprK (FQ 0)) : List (PolyK 0) :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ o _ (.integral c _) => (produce o.T o.top c).D
  | _ => []

def claimOf (e : ExprK (FQ 0)) : String := Print.claimText Print.defaultNames (dW e)

#guard claimOf eAtan == "Proved for all parameter values with a ≠ 0; values with a = 0 are not covered by this proof."
#guard claimOf eExp == "Proved for all parameter values with a ≠ 0; values with a = 0 are not covered by this proof."
#guard claimOf eA21 == "Proved for all parameter values with a ≠ 0; values with a = 0 are not covered by this proof."
#guard claimOf eHalf == "Proved for all parameter values."
-- the wording never says the answer fails or has exceptions
#guard [eAtan, eExp, eA21, eHalf].all fun e =>
  let s := claimOf e; (s.splitOn "fail").length == 1 && (s.splitOn "except").length == 1

-- the re-check: honest factorization accepted; content, exponent and zero-factor forgeries refused
#guard (let (F, fs) := Print.factorD (dW eAtan); Print.checkFactored (dW eAtan) F fs)
#guard (let (F, fs) := Print.factorD (dW eAtan)
  !Print.checkFactored (dW eAtan) F (fs.modifyHead fun fa => ⟨2 * fa.content, fa.exps⟩))
#guard (let (F, fs) := Print.factorD (dW eAtan)
  !Print.checkFactored (dW eAtan) F (fs.modifyHead fun fa => ⟨fa.content, fa.exps.map (· + 1)⟩))
#guard (let (F, fs) := Print.factorD (dW eAtan); !Print.checkFactored (dW eAtan) (F.push FQpair.pzero) fs)
#guard (let (F, fs) := Print.factorD (dW eAtan)
  !Print.checkFactored (dW eAtan) F (fs.modifyHead fun fa => ⟨0, fa.exps⟩))
-- `4a²` prints as `a ≠ 0` (content and power removed)
#guard (dW eAtan).map (fun d => spStr d.val) == ["(4*c0^2)", "(4*c0^4)", "(2*c0^2)", "(8*c0^4)"]
#guard (Print.conditionFactors (dW eAtan)).map (Print.spText Print.defaultNames) == ["a"]

/-! ### Checker-level forgeries (each against a near-honest accepted control) -/

def one0 : PolyK 0 := (repCanon (1 : FQ 0)).n
def aP : PolyK 0 := (repCanon aF).n
/-- The table certifying `1` (regular and nonzero) only, `D = []`. -/
def w1 : DWit 0 := ⟨[], [(1, one0, [], [], 1, 1)]⟩

-- `zd = 0` with `p = 0` (the identity `0 = 0` holds) is refused; `1/a` with `D = [a]` is accepted
#guard !chkRegQ ⟨[], [(aF, FQpair.pzero, [], [], 0, 1)]⟩ aF
#guard chkRegQ ⟨[aP], [(1 / aF, one0, [], [0], 1, 1)]⟩ (1 / aF)
-- `0` certified nonzero through `zn = 0` is refused; `1` is certified nonzero
#guard !chkNZQ (⟨[], [(0, FQpair.pzero, [], [], 1, 0)]⟩ : DWit 0) 0
#guard chkNZQ w1 1
-- an out-of-range index reads `1` (so `p = 0` cannot certify `a`), not `0`
#guard !chkRegQ ⟨[], [(aF, FQpair.pzero, [], [7], 1, 1)]⟩ aF

-- through `chkT` at level 1: `1/(t + 1)` over `t = e^{a x}` is certified (class 3, `b₀ = a x` regular, `D b₀ = a`
-- nonzero); over `t = e^{b₀}` with `wB` it is refused (`b₀` not regular; `t + 1` is not a monomial)
def wH : DWit 0 := ⟨[aP], [(aF, aP, [0], [], 1, 1), (1, one0, [], [], 1, 1)]⟩
def bH : LvlK (FQ 0) 0 := LvlK.cst 0 aF * LvlK.x 0
#guard (chkT wH (TowerK.snoc TowerK.base (.exp bH))).1 (1 / (LvlK.t 0 + 1))
#guard !(chkT wB (TowerK.snoc TowerK.base (.exp b0))).1 (1 / (LvlK.t 0 + 1))

-- `checkDAll` reads `f`: with `D = []`, `f = 1/a` is refused (the certificate is otherwise empty); `f = 1` accepted
def cZ (f : LvlK (FQ 0) 0) : TowerIntegralCertK (TowerK.base (K := FQ 0)) f := ⟨0, [], []⟩
#guard !checkDAll w1 .base (LvlK.cst 0 (1 / aF)) (cZ _)
#guard checkDAll w1 .base 1 (cZ _)

-- `checkDAll` reads `R`'s coefficients: a root sum with `R = X + 1/a` is refused with `D = []`; `R = X + 1` accepted
def rsZ (r : FQ 0) : RootSumC (FQ 0) (LvlK (FQ 0) 0) :=
  ⟨CompPoly.CPolynomial.X + CompPoly.CPolynomial.C r, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩
def cR (r : FQ 0) : TowerIntegralCertK (TowerK.base (K := FQ 0)) 1 := ⟨0, [], [rsZ r]⟩
#guard !checkDAll w1 .base 1 (cR (1 / aF))
#guard checkDAll w1 .base 1 (cR 1)

-- the printer's re-check: a zero `d` with content `0` is refused; `1 = 1·(empty product)` accepted
#guard !Print.checkFactored (k := 0) [FQpair.pzero] #[] [⟨0, []⟩]
#guard Print.checkFactored [one0] #[] [⟨1, []⟩]

end Risch.Loc.Prod
