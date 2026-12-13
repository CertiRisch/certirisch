import Risch.S2b.CompleteOn

/-!
# ADR 0064 §16.10: (M), the proposer sees the walk; the amended texts, for sign-off

Compiles against `main` (`lake env lean -DautoImplicit=false` from a worktree of `main`). Names carry
an `M` suffix; on the branch they replace C-D12 `RelProp`, N1-D5 `radRoute` and C-D13's body
(`radDyn`, `reduceTop`).

- `RelProp` gains the input's subterms and the certificate's visits (both computed and checked by the
  run: rule 9c).
- `radRoute` gains the certificate `c` and passes `(e₀.mapC ι).subterms` and `c.visit`.
- C-D13's producer computes `top = A/B` by the **mirrored walk** (`mwalkW`): the visits re-run over
  the free tower in polynomials in the dependent symbols. A tower step's datum is the mirror pair's
  value, descended coefficientwise (`descendLv`, checked); `toPair` is no longer used. The
  reduction, the box inverse and the assembly (`splitFrom`) are §16.8's, unchanged.
-/

namespace Risch.S2b.N1S4MDraft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b Risch.S2b.RadDyn

variable {k : ℕ}

/-- **C-D12 (amended, W and M). The radical proposer** (untrusted): from the input's subterms and the
certificate's visits (both the run's), the symbols, the ledger and `top`: candidates, each re-checked
by N1-D2 and N1-D3; the run takes the first that passes. -/
abbrev RelPropM := ∀ {m n : ℕ}, List (ExprK (FQ m)) → List (ℕ × AnnC (FQ m)) → List (FQ m) →
  List (LedgerE (FQ m)) → LvlK (FQ m) n → List (RadCert × SplitCertR m n)

/-- **ADR 0064 N1-D5 (amended, W and M). The radical route**: as signed at §16.7, the proposer given
the input's subterms and the certificate's visits. -/
def radRouteM (P : (m : ℕ) → RunParamsE (FQ m)) (rad : RelPropM) (pp : PtProp) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀))) :
    Option (RadCert × SplitCertR (k + nEL e₀) o.n ×
      List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)) :=
  let cf := cfFQ rep k (nEL e₀)
  let ok := fun (cand : RadCert × SplitCertR (k + nEL e₀) o.n) =>
    cand.1.check rep k cf.σ o.ledger && cand.2.check k cf.σ o.ledger cand.1 o.top &&
      cand.1.dep.all (fun j => towerFreeOfVar rep (symVar k j) o.T) &&
      freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => !cand.1.dep.contains ent.idx)
  match (rad (e₀.mapC cf.ι).subterms c.visit cf.σ o.ledger o.top).find? ok with
  | none => none
  | some (rc, sc) => some (rc, sc, sc.parts.map fun fi =>
      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)

/-! ## C-D13's body (amended, M): the mirrored walk -/

section Mirror

variable {m : ℕ} {D : List ℕ}

/-- A pair's value in the full tower (`σ_v ↦ fvar v`; the `T` part is zero here). -/
def wpEmb {n : ℕ} (p : WP m D n) : LvlK (FQ m) n :=
  (p.map fun t => LvlK.cst n (((D.zip t.1).map fun ve =>
      (if h : ve.1 < m + 1 then FQ.fvar m ⟨ve.1, h⟩ else 0) ^ ve.2).prod) *
    LvlK.mapF (subD m D).subtype n t.2).sum

/-- A level element descended to the free tower, coefficientwise (each coefficient checked free). -/
def descendLv (rep : FQRep) {n : ℕ} (v : LvlK (FQ m) n) : Option (LvlK ↥(subD m D) n) :=
  if (coeffsF n v).all fun c => (toKF rep D c).isSome then
    some (LvlK.mapF (fun c => (toKF rep D c).getD 0) n v)
  else none

/-- The mirror's state: the level, its tower over the free field, and each visited position's pair. -/
structure MSt (m : ℕ) (D : List ℕ) where
  n : ℕ
  T : TowerK ↥(subD m D) n
  val : List (ℕ × (WP m D n × WP m D n))

def MSt.get (s : MSt m D) (p : ℕ) : Option (WP m D s.n × WP m D s.n) :=
  (s.val.find? (·.1 = p)).map (·.2)
def MSt.set (s : MSt m D) (p : ℕ) (v : WP m D s.n × WP m D s.n) : MSt m D :=
  ⟨s.n, s.T, s.val ++ [(p, v)]⟩
def MSt.push (s : MSt m D) (st : StepK ↥(subD m D) s.n) (p : ℕ)
    (f : WP m D (s.n + 1) × WP m D (s.n + 1)) : MSt m D :=
  ⟨s.n + 1, s.T.snoc st,
    (s.val.map fun pv => (pv.1, (pv.2.1.map fun u => (u.1, LvlK.up u.2),
      pv.2.2.map fun u => (u.1, LvlK.up u.2)))) ++ [(p, f)]⟩

/-- One mirrored visit (values only; the run's checks are not repeated). `V` variables (`D ++ T`). -/
def mvisitW (rep : FQRep) (G : ℕ) (σ : List (FQ m)) (L : List (LedgerE (FQ m)))
    (sub : List (ExprK (FQ m))) (s : MSt m D) (p : ℕ) (a : AnnC (FQ m)) : Option (MSt m D) := do
  let V := D.length + G
  let node ← sub[p]?
  let ch (c : ExprK (FQ m)) := s.get (posOf sub c)
  let pc := fun (x : LvlK ↥(subD m D) s.n) => ((WP.cst V x, WP.cst V 1) : WP m D s.n × WP m D s.n)
  let pmul := fun (a b : WP m D s.n × WP m D s.n) => (WP.mul a.1 b.1, WP.mul a.2 b.2)
  let val := fun (ab : WP m D s.n × WP m D s.n) => wpEmb ab.1 / wpEmb ab.2
  match node, a with
  | .x, .plain => pure (s.set p (pc (LvlK.x s.n)))
  | .cst c, .plain => pure (s.set p (← constWP rep G s.n c))
  | .add b c, .plain => pure (s.set p (fadd (← ch b) (← ch c)))
  | .mul b c, .plain => pure (s.set p (pmul (← ch b) (← ch c)))
  | .neg b, .plain => do let v ← ch b; pure (s.set p (WP.neg v.1, v.2))
  | .inv b, .plain => do let v ← ch b; pure (s.set p (v.2, v.1))
  | .zpow b z, .plain => do
      let v ← ch b
      pure (s.set p (if 0 ≤ z then (WP.pow V v.1 z.toNat, WP.pow V v.2 z.toNat)
        else (WP.pow V v.2 z.natAbs, WP.pow V v.1 z.natAbs)))
  | .log b, .genL h => do
      let v ← descendLv rep (val (← ch b))
      if hv : v = 0 then none else
      let hc ← constWP (D := D) rep G (s.n + 1) h
      let t : WP m D (s.n + 1) × WP m D (s.n + 1) := (WP.cst V (LvlK.t s.n), WP.cst V 1)
      pure (s.push (.log v hv) p (fadd t (WP.neg hc.1, hc.2)))
  | .exp b, .genE d c q mm => do
      let v ← descendLv rep (val (← ch b))
      let qk ← toKF rep D q
      let arg := (v - LvlK.cst s.n qk + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK ↥(subD m D) s.n)
      let cb ← constWP (D := D) rep G (s.n + 1) (combB σ L mm)
      let r : LvlK ↥(subD m D) (s.n + 1) :=
        npowB (LvlK.t s.n) d * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad)
      pure (s.push (.exp arg) p (WP.mul (WP.cst V r) cb.1, cb.2))
  | .exp _, .rwE k mm => do
      let cb ← constWP rep G s.n (combB σ L mm)
      pure (s.set p (WP.mul (WP.cst V (radProdK (vecOf k s.n) s.T.rad)) cb.1, cb.2))
  | .log _, .rwL N k mm => do
      let lam ← constWP rep G s.n ((combA σ L mm - 0) / (N : FQ m))
      pure (s.set p (fadd (pc (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta)) lam))
  | _, _ => none

/-- **The mirrored walk** (untrusted): the visits re-run over the free tower; `top`'s pair `(A, B)` at
the last subterm, at level `n`. -/
def mwalkW (rep : FQRep) (G n : ℕ) (σ : List (FQ m)) (L : List (LedgerE (FQ m)))
    (sub : List (ExprK (FQ m))) (vs : List (ℕ × AnnC (FQ m))) : Option (WP m D n × WP m D n) := do
  let st ← vs.foldlM (fun s pa => mvisitW rep G σ L sub s pa.1 pa.2) (⟨0, .base, []⟩ : MSt m D)
  let ab ← st.get (sub.length - 1)
  if h : st.n = n then pure (h ▸ ab) else none

/-- **The split from a fraction `A/B` over the free tower** (§16.8's `reduceTop` after its first
step, unchanged). -/
def splitFrom {n : ℕ} (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (A B : WP m (rc.dep.map (symVar k)) n) : Option (SplitCertR m n) := do
  let rep : FQRep := fun x => Risch.FF.repCanon x
  let D := rc.dep.map (symVar k)
  let G := rc.gens.length
  let box := boxIdx (rc.gens.map (·.n))
  let Tm := fun (e : List ℕ) => (WP.mono (List.replicate D.length 0 ++ e) : WP m D n)
  let cols ← box.mapM fun e => do
    let (c, _, _) ← reduceW rep σ Lg rc (WP.mul (Tm e) B)
    pure c
  let one := box.map fun e => if e.all (· == 0) then (1 : LvlK ↥(subD m D) n) else 0
  let rows := (List.range box.length).map fun i => cols.map (·.getD i 0) ++ [one.getD i 0]
  let z ← gaussSolve box.length rows
  let ZT : WP m D n := WP.norm ((box.zip z).map fun ez => (List.replicate D.length 0 ++ ez.1, ez.2))
  let ZD : WP m D n := (backW Lg rc rc.dep ZT).map fun t => (t.1 ++ List.replicate G 0, t.2)
  let d := WP.mul B ZD
  let (fd, hs', ks') ← reduceW rep σ Lg rc d
  let n0 := fd.headD 0
  if fd.tail.any (· ≠ 0) || n0 = 0 then none else
  let (fs, hs, ks) ← reduceW rep σ Lg rc (WP.mul ZD A)
  let bk := fun (p : WP m D n) => backW Lg rc rc.dep p
  let dD : RDE m D n := d.map fun t => (t.1.take D.length, t.2)
  pure ⟨D, fs, hs.map bk, ks.map bk, dD, n0, hs'.map bk, ks'.map bk⟩

end Mirror

/-- **`reduceTop` (amended, M; untrusted).** `top = A/B` by the mirrored walk, then `splitFrom`. -/
def reduceTopM {m n : ℕ} (k : ℕ) (sub : List (ExprK (FQ m))) (vs : List (ℕ × AnnC (FQ m)))
    (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert) : Option (SplitCertR m n) := do
  let rep : FQRep := fun x => Risch.FF.repCanon x
  let (A, B) ← mwalkW (D := rc.dep.map (symVar k)) rep rc.gens.length n σ Lg sub vs
  splitFrom k σ Lg rc A B

/-- **C-D13's body (amended, M). The radical proposer**: one candidate, its split from the mirrored
walk. -/
def radDynM : RelPropM := fun {m n} sub vs σ Lg _top =>
  let k := m - σ.length
  let (free, deps) := splitLedger σ Lg
  if deps = [] then [] else
  match gensOf Lg free deps with
  | none => []
  | some (gens, ders) =>
    let rc : RadCert := ⟨gens, ders⟩
    match reduceTopM (n := n) k sub vs σ Lg rc with
    | some sc => [(rc, sc)]
    | none => []

/-! ## Sanity tests: the mirrored producer's candidate passes the run's checks -/

section Tests

def repT : FQRep := fun x => Risch.FF.repCanon x
abbrev E0 := ExprK (FQ 0)
def q (a : ℤ) (b : ℕ := 1) : E0 := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def ex2 : E0 := .exp (.mul .x .x)
def rt (a : ℤ) (b : ℕ) (c : ℤ) : E0 := .exp (.mul (q a b) (.log (q c)))

/-- `radDynM` on the run's certificate: the generators' orders and the two checks. -/
def chkM (e₀ : E0) : String :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => "build refused"
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error _ => "unchecked"
    | .ok o =>
      match radDynM (e₀.mapC cf.ι).subterms c.visit cf.σ o.ledger o.top with
      | [] => "no candidate"
      | (rc, sc) :: _ =>
        s!"{rc.gens.map (·.n)} {rc.check repT 0 cf.σ o.ledger && sc.check 0 cf.σ o.ledger rc o.top}"

#guard chkM (.mul (rt 1 2 2) ex2) == "[2] true"
#guard chkM (.mul ex2 (.inv (.add .x (.neg (rt 1 2 2))))) == "[2] true"
#guard chkM (.mul ex2 (.inv (.add (q 1) (rt 1 2 2)))) == "[2] true"
#guard chkM (.inv (.add .x (.neg (rt 1 2 2)))) == "[2] true"
#guard chkM (.mul (.mul (rt 1 4 2) (rt 1 2 2)) ex2) == "[4] true"
#guard chkM (.mul (.mul (rt 1 6 2) (rt 1 3 2)) ex2) == "[6] true"
#guard chkM (.mul (.mul (rt 1 2 2) (rt 1 2 3)) ex2) == "[2, 2] true"
-- outside `KummerRun` (a perfect power with a zero-divisor denominator): no candidate
#guard chkM (.mul ex2 (.inv (.add (q 2) (rt 1 2 4)))) == "no candidate"

end Tests

end Risch.S2b.N1S4MDraft
