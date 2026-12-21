import Risch.Route.Run2
import Risch.BuildK.Expr
import Risch.G0.Scaled
import Risch.G0K.Defs
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Restrict

/-!
# Trig descent: the definitions (ADR 0022, T1–T8)

The definitions signed off in ADR 0022 (lead, 2026-11-12, draft v5), verbatim from its Appendix A:
the front end `toTrig` (T1–T5: linear forms and trig nodes, the generator `u = e^{iqx}`, the
normal form `Σ c(u)·A^γ`, the Möbius change `u = (1 + it)/(1 − it)` with the realness check, and
the problem `e_t` in `t = tan(qx/2)`), the run `routeTrig` (T6: `routeExpr2` on `e_t`), the
meaning `TrigRouted.Holds` (T7, with `g0Reads`/`subReads`/`trueReads`) and `ExpLog.scale` (T8).
The statements S1–S6, S5′ are proved in the stage files (`Risch/Trig/Run.lean`, …).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

/-- `ℚ(i)`. -/
abbrev QI := QF (-1)
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
/-- `i`. -/
def ι : QI := QF.ω (-1)

/-! ## T1: linear forms and trig nodes -/

/-- **T1.** `a·x + b` for an `ExprK ℚ(i)` built from `x`, constants, `+`, `−`, `·` by a constant,
and the inverse of a constant; `none` otherwise. -/
def linK : ExprK QI → Option (QI × QI)
  | .x => some (1, 0)
  | .cst c => some (0, c)
  | .add a b => do let (a₁, b₁) ← linK a; let (a₂, b₂) ← linK b; pure (a₁ + a₂, b₁ + b₂)
  | .neg a => do let (a₁, b₁) ← linK a; pure (-a₁, -b₁)
  | .mul a b => do
      let (a₁, b₁) ← linK a; let (a₂, b₂) ← linK b
      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)
      else if a₂ = 0 then pure (a₁ * b₂, b₁ * b₂) else none
  | .inv a => do let (a₁, b₁) ← linK a; if a₁ = 0 ∧ b₁ ≠ 0 then pure (0, b₁⁻¹) else none
  | _ => none

/-- **T1.** A trig node `exp(i·r·x)`, `r ∈ ℚ`, `r ≠ 0`: its `r`. -/
def trigNode? : ExprK QI → Option ℚ
  | .exp a => do
      let (c, b) ← linK a
      if b = 0 ∧ c.re = 0 ∧ c.im ≠ 0 then pure c.im else none
  | _ => none

/-- **T1.** A radical node `exp(c·log A)`, `c ∈ ℚ \ ℤ`: `(c, A)`. -/
def radNodeK? : ExprK QI → Option (ℚ × ExprK QI)
  | .exp (.mul (.cst c) (.log a)) | .exp (.mul (.log a) (.cst c)) =>
      if c.im = 0 ∧ c.re.den ≠ 1 then some (c.re, a) else none
  | _ => none

/-! ## T2: the generator `u = e^{iqx}` -/

/-- **T2.** The trig exponents `r` of `e` (subterms order, with repetitions). -/
def trigRs (e : ExprK QI) : List ℚ := e.subterms.filterMap trigNode?

/-- The gcd of `|a|` and `|b|` in `ℚ`: the gcd of the cross numerators over the product of the denominators.
`ratGcd a 0 = |a|`, `ratGcd 0 0 = 0`. (ADR 0022 amendment T2-gcd.) -/
def ratGcd (a b : ℚ) : ℚ :=
  ((Int.gcd (a.num * b.den) (b.num * a.den) : ℕ) : ℚ) / ((a.den * b.den : ℕ) : ℚ)

/-- The first element of least `|r|` (an earlier element wins ties). -/
def leastAbs (rs : List ℚ) : Option ℚ :=
  rs.foldl (fun acc q => match acc with
    | none => some q
    | some p => if |q| < |p| then some q else some p) none

/-- **T2 (amendment T2-gcd, signed off 2026-12-19).** `q = s·g`: `g` the gcd of the `|r|`, `s` the sign of the first
`r` of least `|r|`; `none` if `rs` is empty or `g = 0`. Every `r` is an integer multiple of `q`, and `q` is an integer
combination of the `r` (`chooseQ_spec`), so `u = e^{iqx}` is reached from the nodes' values. Where the former body (the
first `r` of least `|r|` dividing every `r`) answered, this one gives the same `q` (`chooseQ_eq_old`, for lists
without `0`). -/
def chooseQ (rs : List ℚ) : Option ℚ :=
  let g := rs.foldl ratGcd 0
  if g = 0 then none else
    match leastAbs rs with
    | none => none
    | some m => some (if m < 0 then -g else g)

/-! ## T3: the normal form `Σ c(u)·A^γ` -/

/-- **T3.** A term `c(u)·A^γ` (`c ∈ ℚ(i)(u)`, `u` read as `LvlK.x 0`, `γ ∈ ℚ`). -/
abbrev Term := ℚ × LvlK QI 0

/-- Add a term to a sum (merging equal `γ`; zero coefficients dropped). -/
def addTerm (s : List Term) (t : Term) : List Term :=
  match s.find? (·.1 = t.1) with
  | some p => (s.filter (·.1 ≠ t.1) ++ [(t.1, p.2 + t.2)]).filter (·.2 ≠ 0)
  | none => if t.2 = 0 then s else s ++ [t]

def addSum (s t : List Term) : List Term := t.foldl addTerm s

def mulSum (s t : List Term) : List Term :=
  s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) []

/-- **T3.** The normal form of `e` given `q` and the radicand `A` (`none` if `e` leaves the class:
`x` outside a trig node, another `exp`/`log`, a second radicand, a non-monomial inverse, or a
trig exponent not a multiple of `q`). -/
def nf (q : ℚ) (A : ExprK QI) : ExprK QI → Option (List Term)
  | e@(.exp _) =>
      match trigNode? e, radNodeK? e with
      | some r, _ => if (r / q).den = 1 then some [(0, LvlK.x 0 ^ (r / q).num)] else none
      | none, some (c, a) => if a = A then some [(c, 1)] else none
      | none, none => none
  | .x => none
  | .log _ => none
  | .cst c => some (if c = 0 then [] else [(0, LvlK.const c)])
  | .add a b => do pure (addSum (← nf q A a) (← nf q A b))
  | .mul a b => do pure (mulSum (← nf q A a) (← nf q A b))
  | .neg a => do pure ((← nf q A a).map fun t => (t.1, -t.2))
  | .inv a => do
      match ← nf q A a with
      | [(γ, c)] => if c = 0 then none else pure [(-γ, c⁻¹)]
      | _ => none
  | .zpow a k => do
      let s ← nf q A a
      if 0 ≤ k then pure ((List.range k.toNat).foldl (fun acc _ => mulSum acc s) [(0, 1)])
      else match s with
        | [(γ, c)] => if c = 0 then none else pure [(γ * k, c ^ k)]
        | _ => none

/-- **T3.** The radicand of `e`: the `A` of its first radical node (all must share it). -/
def radicandK (e : ExprK QI) : Option (ExprK QI) :=
  (e.subterms.filterMap radNodeK?).head?.map (·.2)

/-! ## T4: the Möbius change of generator and the realness check -/

/-- **T4.** `u = (1 + i·t)/(1 − i·t)` in `ℚ(i)(t)` (`t` read as `LvlK.x 0`). -/
def mobU : LvlK QI 0 := (1 + LvlK.const ι * LvlK.x 0) / (1 - LvlK.const ι * LvlK.x 0)

/-- **T4.** `c(u) ↦ c(u(t))`. -/
def toT (c : LvlK QI 0) : LvlK QI 0 := substK mobU c

/-- **T4.** `1/t′ = 2/(q·(1 + t²))`. -/
def invTp (q : ℚ) : LvlK QI 0 := LvlK.const ((2 / q : ℚ) : QI) / (1 + LvlK.x 0 ^ 2)

/-- A polynomial over `ℚ(i)` with all coefficients real, as one over `ℚ`. -/
def realPoly (p : Poly QI) : Option (Poly ℚ) :=
  let cs := (List.range (p.natDegree + 1)).map p.coeff
  if cs.all (·.im = 0) then some (CompPoly.CPolynomial.ofArray (cs.map (·.re)).toArray) else none

/-- **T4. Realness:** `c ∈ ℚ(i)(t)` with real coefficients in its reduced form (monic coprime
denominator: canonical, so `c ∈ ℚ(t)` iff this succeeds), as an element of `ℚ(t)`. -/
def realQ (c : LvlK QI 0) : Option (Lvl 0) := do
  let n ← realPoly (show Frac QI from c).1.num
  let d ← realPoly (show Frac QI from c).1.den
  pure (n.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0) / d.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0))

/-! ## T5: the problem in `t` -/

/-- A polynomial over `ℚ` as an `Expr` in `x` (Horner). -/
def polyExpr (p : Poly ℚ) : Expr :=
  (List.range (p.natDegree + 1)).reverse.foldl
    (fun acc i => .add (.mul acc .x) (.rat (p.coeff i))) (.rat 0)

/-- An element of `ℚ(t)` as an `Expr` (`num/den`). -/
def lvlExpr (g : Lvl 0) : Expr :=
  .mul (polyExpr (show Frac ℚ from g).1.num) (.inv (polyExpr (show Frac ℚ from g).1.den))

/-- **T5.** The problem `toTrig` computes from `e`. Problem data only (rule 9c). -/
structure TrigProblem where
  q : ℚ
  /-- the radicand in `t`, over `ℚ` -/
  aT : Lvl 0
  /-- the terms `(γ, c_t)`: `c_t = c(u(t))/t′ ∈ ℚ(t)` -/
  terms : List (ℚ × Lvl 0)
  /-- the routed expression `e_t = Σ c_t·exp(γ·log aT)` (`γ = 0`: `c_t` alone) -/
  et : Expr

/-- **T5.** `e_t` from the terms. -/
def etOf (aT : Lvl 0) (terms : List (ℚ × Lvl 0)) : Expr :=
  terms.foldl (fun acc p => .add acc
    (if p.1 = 0 then lvlExpr p.2
     else .mul (lvlExpr p.2) (.exp (.mul (.rat p.1) (.log (lvlExpr aT)))))) (.rat 0)

/-- **T5. `toTrig`:** the problem of `e`, or `none`. Computed from `e` (rule 9c): `q` (T2), the
radicand `A` (T3; `1` if there is none), the normal form, the Möbius change and the scaling
`1/t′` (T4), and realness of the radicand and of every coefficient. -/
def toTrig (e : ExprK QI) : Option TrigProblem := do
  let q ← chooseQ (trigRs e)
  let A := (radicandK e).getD (.cst 1)
  let s ← nf q A e
  let aK ← match radicandK e with
    | some a => match ← nf q A a with
        | [(0, c)] => pure c
        | _ => none
    | none => pure 1
  let aT ← realQ (toT aK)
  let terms ← s.mapM fun p => do pure (p.1, ← realQ (toT p.2 * invTp q))
  pure ⟨q, aT, terms, etOf aT terms⟩

/-! ## T6: the run -/

/-- **T6.** The trig route's answer: no problem, or `routeExpr2`'s answer on `e_t`. -/
inductive TrigRouted (e : ExprK QI) where
  | noRoute
  | routed (p : TrigProblem) (hp : toTrig e = some p) (r : Routed2 p.et)

/-- **T6. The run.** -/
def routeTrig (pr : Producers) (pr2 : Producers2) (e : ExprK QI) : TrigRouted e :=
  match h : toTrig e with
  | none => .noRoute
  | some p => .routed p h (routeExpr2 pr pr2 p.et)

/-- **T6.** The verdict: `routeExpr2`'s on `e_t`. -/
def TrigRouted.verdict {e : ExprK QI} : TrigRouted e → Option Bool
  | .noRoute => none
  | .routed _ _ r => r.verdict

/-! ## T7, T8: meaning -/

variable {L : Type u} [Field L] [Differential L]

/-- **T7.** The point `t = −i(u − 1)/(u + 1)` of `u` (`i` read by `σ`). -/
def tOf (σ : QI →+* L) (u : L) : L := -(σ ι) * (u - 1) / (u + 1)

/-- **T7.** `u = e^{iqx}`: the value `S.E(σ(i·q)·X)` (defined by S2). -/
def uOf (σ : QI →+* L) (S : ExpLog L) (X : L) (q : ℚ) : L := S.E (σ (ι * (q : QI)) * X)

/-- **T7.** The scale `w = (t′)⁻¹`, so that `t′ = 1` under `w·D` (`Scaled L w`, ADR 0009 D7). -/
def wOf (σ : QI →+* L) (S : ExpLog L) (X : L) (q : ℚ) : L := ((tOf σ (uOf σ S X q))′)⁻¹

/-- **T8.** `S` read in `Scaled L w`: the same `A`, `P`, `E`, `Lg` through `Scaled.of`/`val`.
`ExpLog`'s axioms are invariant under scaling the derivation (`(E a)′ = a′·E a` scales on both
sides). -/
def _root_.Risch.Build.ExpLog.scale (S : ExpLog L) (w : L) : ExpLog (Scaled L w) where
  A := S.A.comap (Scaled.ringEquiv w).toRingHom.toAddMonoidHom
  P := {p | p.val ∈ S.P}
  E := fun a => Scaled.of (S.E a.val)
  Lg := fun p => Scaled.of (S.Lg p.val)
  P_ne_zero := fun p hp h => S.P_ne_zero _ hp (by rw [h]; rfl)
  E_mem := fun a ha => S.E_mem _ ha
  Lg_mem := fun p hp => S.Lg_mem _ hp
  E_add := fun a ha b hb => Scaled.val_injective w (S.E_add _ ha _ hb)
  E_Lg := fun p hp => Scaled.val_injective w (S.E_Lg _ hp)
  Lg_E := fun a ha => Scaled.val_injective w (S.Lg_E _ ha)
  deriv_E := fun a ha => Scaled.val_injective w (by
    change w * (S.E a.val)′ = w * a.val′ * S.E a.val
    rw [S.deriv_E a.val ha, mul_assoc])

/-- **T7 (v4, re-review N-H1).** A G0 `integral` answer read in `L'`: realizations live in
`D`-stable subfields `K ⊆ L'`, as ADR 0017's `g0kReads` (ADR 0014's `Routed.Holds` asks for an
`OrigRealization` of the whole field, whose `gen` cannot hold in the scaled `L`). -/
def g0Reads {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C] [CharZero C]
    [Algebra C L']
    (inp : G0Input) (r : G0Result inp) (v : L') : Prop :=
  (∃ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v) ∧
  ∀ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : OrigRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v → r.Holds R

/-- **T7 (v4).** A Sub `integral` answer read in `L'`, as `g0Reads`. -/
def subReads {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C] [CharZero C]
    [Algebra C L']
    (inp : Sub.SubInput) (r : Sub.SubResult inp) (v : L') : Prop :=
  (∃ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : Sub.SubRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v) ∧
  ∀ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : Sub.SubRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v → r.Holds R

/-- **T7 (v4).** The `true` reading of a routed answer on `e_t` in `L'` at `t'`: ADR 0014's base
`g0`/`sub` `integral` answers through `g0Reads`/`subReads` (subfields); every other case through
ADR 0017's `Routed2.Holds` (whose `hyp`, `g0k`, `hypB`, `hypK`, `sq` readings already use
subfields, and whose `direct` reading is ADR 0008's). -/
def trueReads {et : Expr} {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L'] (S' : ExpLog L') (t' : L') : Routed2 et → Prop
  | .base (.g0 p h₁ h₂ s r) =>
      match r with
      | .answer c hc hs (.integral a b) =>
          g0Reads C (p.toG0 s) (.answer c hc hs (.integral a b)) (et.eval S' t')
      | r' => Routed2.Holds C S' t' (.base (.g0 p h₁ h₂ s r'))
  | .base (.sub p k h₁ h₂ s r) =>
      match r with
      | .answer c hc hs (.integral a b) =>
          subReads C (p.toSub k s) (.answer c hc hs (.integral a b)) (et.eval S' t')
      | r' => Routed2.Holds C S' t' (.base (.sub p k h₁ h₂ s r'))
  | r₂ => Routed2.Holds C S' t' r₂

/-- **T7. What an answer means** in `S` at `X`, constants through `σ` (review H-1; lead,
2026-11-12; v4: re-review N-H1):
- `true`: **the routed answer's own meaning**, read in the scaled structure `Scaled L w`
  (`w = (t′)⁻¹`, `S.scale w`, at `t`) by `trueReads`: the entry points' certificate-reading
  meanings, per realization in `D`-stable subfields (`g0Reads`/`subReads` for ADR 0014's base
  routes, `Routed2.Holds` otherwise); ADR 0008's meaning of `e_t`'s own answer for `direct`.
- `false`: the `L`-level claim (ADR 0017's decision 7), no elementary integral over `L`. -/
def TrigRouted.Holds {e : ExprK QI} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (σ : QI →+* L) (S : ExpLog L) (X : L) : TrigRouted e → Prop
  | .noRoute => True
  | .routed p _ r₂ =>
      (r₂.verdict = some true →
        trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q))) r₂) ∧
      (r₂.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

end Risch.Trig
