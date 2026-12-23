import Risch.Const.RunK

/-!
# ADR 0039 D6c (M1): the log stage over `K₀`

`logStageK` (signature signed off in ADR 0039 Part 2, D6c; body M1's): Hermite, the residue exit,
the log part with the factor producer `fp`, and the IPP entry, over a level `K` whose constants
contain `K₀` through `ι : K₀ →+* K`. It is today's `logStageBH` (ADR 0005 P10c status 7 and P11.13
item 4, signed off) with `ℚ ↦ K₀`, written **beside** it (stop trigger 4: signed-off bodies are not
edited): the (b′) producer by dynamic evaluation (`unitTestK`, `dynRemK`, `dynGcdK`, `rootSumsBK`,
`logPartBK`) and the fast path (`rootSumFK`, `logPartFK`), each with today's `ℚ` reads replaced by
the producer's fields:

* `readMonic ↦ fp.read` (on the resultant and inside the unit test),
* `sqfreeQ ↦ fp.sqfree`, `Poly.fastRationalRoots ↦ fp.roots`, the factor source `Rs ↦ fp.factors`,
* `toK K ↦ mapRingHom ι`, rational coefficients `(c : K) ↦ ι c`.

The stage's checks are the run's own (`checkOkK`: `rootOkC` on every root sum, the remainder a
polynomial), so an `ok` is never trusted (H-1). The resultant is `rtResultantM` (no
`FastResultant` instance is assumed; today's `rtResultantF` equals it, `rtResultantF_eq`).
`logStageK_ofQ` (proved below) shows the `ℚ` instance with `FactorProducer.ofQ` is today's
`logStage`.
-/

namespace Risch.S2

open Risch Risch.Run Polynomial CompPoly Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

section Producer

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The result of a unit test over `K₀` (`UnitTest` with `ℚ ↦ K₀`). -/
inductive UnitTestC (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | unit (inv : Poly K)
  | split (G H : Poly K₀)
  | fail

/-- **The unit test over `K₀`** (`unitTest` with `ℚ ↦ K₀`, `readMonic ↦ fp.read`). -/
def unitTestK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) (c : Poly K) :
    UnitTestC K₀ K :=
  let RK := CPolynomial.mapRingHom ι R
  let x := xgcdUFuel (c.val.size + RK.val.size + 1) c RK 1 0 0 1
  if x.1 = 0 then .fail else
  if x.1.natDegree = 0 then
    let inv := eRed RK (CPolynomial.C (x.1.coeff 0)⁻¹ * x.2.1)
    if eRed RK (c * inv) = 1 then .unit inv else .fail
  else
    let gm := CPolynomial.C x.1.leadingCoeff⁻¹ * x.1
    match fp.read gm with
    | none => .fail
    | some G =>
      let H := CPolynomial.divR R G
      if G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R then
        .split G H
      else .fail

/-- A dynamic-evaluation step's result over `K₀` (`DynGcd` with `ℚ ↦ K₀`). -/
inductive DynGcdC (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | gcd (S : List (Poly K))
  | split (G H : Poly K₀)
  | fail

/-- `dynRem` over `K₀`. -/
def dynRemK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) :
    ℕ → List (Poly K) → List (Poly K) → DynGcdC K₀ K
  | 0, _, _ => .fail
  | fuel + 1, p, q =>
    let p := tTrim p
    let q := tTrim q
    if p.length < q.length then .gcd p else
    match q.getLast? with
    | none => .fail
    | some lq =>
      match unitTestK ι fp R lq with
      | .unit li =>
        let c := eRed (CPolynomial.mapRingHom ι R) (p.getLastD 0 * li)
        dynRemK ι fp R fuel
          (tSubShift (CPolynomial.mapRingHom ι R) p q c (p.length - q.length)).dropLast q
      | .split G H => .split G H
      | .fail => .fail

/-- `dynGcd` over `K₀`: Euclid in `(K[z]/(R))[t]` with unit-tested leading coefficients. -/
def dynGcdK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) :
    ℕ → List (Poly K) → List (Poly K) → DynGcdC K₀ K
  | 0, _, _ => .fail
  | fuel + 1, p, q =>
    let q := tTrim q
    if q = [] then
      let p := tTrim p
      match p.getLast? with
      | none => .fail
      | some lp =>
        match unitTestK ι fp R lp with
        | .unit li => .gcd (p.map fun x => eRed (CPolynomial.mapRingHom ι R) (x * li))
        | .split G H => .split G H
        | .fail => .fail
    else
      match dynRemK ι fp R (p.length + 1) p q with
      | .gcd r => dynGcdK ι fp R fuel q r
      | .split G H => .split G H
      | .fail => .fail

/-- `R` made monic over `K₀` (`monicQ`). -/
def monicK (R : Poly K₀) : Poly K₀ := CPolynomial.C R.leadingCoeff⁻¹ * R

/-- `factorWitnessOk` over `K₀`. -/
def factorWitnessOkK (rest : Poly K₀) (Rs : List (Poly K₀)) : Bool :=
  decide (Rs ≠ []) && Rs.all (fun Ri => decide (1 ≤ Ri.natDegree)) &&
    decide ((Rs.map monicK).prod = rest)

/-- `factorsOf` over `K₀`. -/
def factorsOfK (rest : Poly K₀) (Rs : List (Poly K₀)) : List (Poly K₀) :=
  if factorWitnessOkK rest Rs then Rs.map monicK else [rest]

/-- `linQ` over `K₀`. -/
def linK (rts : List K₀) : Poly K₀ :=
  rts.foldr (fun c acc => acc * (CPolynomial.X - CPolynomial.C c)) 1

/-- The log for an explicit root `c ∈ K₀` (`logPartB`'s `logs` with `(c : K) ↦ ι c`). -/
def logOfRootK (ι : K₀ →+* K) (a B d : Poly K) (c : K₀) : K₀ × Frac K :=
  (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (ι c) * B))))

variable [Differential K]

/-- `rootSumOfS` over `K₀`: D5's evidence for a gcd `S` over `K[z]/(R)`. -/
def rootSumOfSK (ι : K₀ →+* K) (η₀ : K) (R : Poly K₀) (S : List (Poly K)) :
    Option (RootSumC K₀ (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let SF := tToZ S R.natDegree
  let RF := CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) R
  let x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1
  let y := xgcdUFuel (R.val.size + R.val.size + 1) R (CPolynomial.derivative R) 1 0 0 1
  if x.1 = 0 ∨ x.1.natDegree ≠ 0 ∨ y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
  let P := CPolynomial.X * dz SF * x.2.1
  some ⟨R, SF, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
    x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF, CPolynomial.divR P RF⟩

/-- `rootSumsB` over `K₀`: dynamic evaluation on `R`, recursing on both factors of a split. -/
def rootSumsBK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) :
    ℕ → Poly K₀ → Option (List (RootSumC K₀ (Frac K)))
  | 0, _ => none
  | fuel + 1, R =>
    match dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT (CPolynomial.mapRingHom ι R) a B) with
    | .gcd S => (rootSumOfSK ι η₀ R S).map fun rs => [rs]
    | .split G H =>
      match rootSumsBK ι fp η₀ a B d fuel G, rootSumsBK ι fp η₀ a B d fuel H with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
    | .fail => none

/-- `logPartBK` after the read: explicit roots from `fp.roots`, then `rootSumsBK` on each checked
factor (`fp.factors`) of the rest. -/
def logPartBodyBK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) (Rm : Poly K₀) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  let Rq := fp.sqfree Rm
  let rts := fp.roots Rq
  let logs := rts.map (logOfRootK ι a B d)
  let rest := CPolynomial.divR Rq (linK rts)
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOfK rest (fp.factors rest)).mapM fun Ri => rootSumsBK ι fp η₀ a B d Ri.natDegree Ri).map
    fun rss => (logs, rss.flatten)

/-- **`logPartB` over `K₀`**: the resultant read by `fp.read`, then `logPartBodyBK`. -/
def logPartBK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  (fp.read R).bind (logPartBodyBK ι fp η₀ a B d)

/-- `rootSumF` over `K₀` (the fast path's root sum for one factor; unverified; its evidence is `fastEvid`'s,
ADR 0039 amendment F). -/
def rootSumFK (ι : K₀ →+* K) (η₀ : K) (a B d R : Poly K) (Ri : Poly K₀) :
    Option (RootSumC K₀ (Frac K)) :=
  let RK := CPolynomial.mapRingHom ι Ri
  let m := multIn R RK
  let qT : List (Poly K) := (List.range (max a.natDegree B.natDegree + 1)).map fun i =>
    CPolynomial.C (a.coeff i) - CPolynomial.X * CPolynomial.C (B.coeff i)
  let prs := subresPRS (tConst d) qT
  match prs.find? (fun r => r.length == m + 1) with
  | none => none
  | some G =>
    let Gr := G.map (eRed RK)
    match eInv RK (tLc Gr) with
    | none => none
    | some li =>
      let y := xgcdUFuel (Ri.val.size + Ri.val.size + 1) Ri (CPolynomial.derivative Ri) 1 0 0 1
      if y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
      (fastEvid (CPolynomial.C η₀) RK (CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) Ri) Ri.natDegree d
          (Gr.map fun e => eRed RK (e * li))).map fun w =>
        ⟨Ri, w.S, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
          w.A, w.B, w.Q, 1, w.g, w.H⟩

/-- `logPartFK` after the read (the fast log part; unverified). -/
def logPartBodyFK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K)
    (Rm : Poly K₀) : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  let Rq := fp.sqfree Rm
  let rts := fp.roots Rq
  let logs := rts.map (logOfRootK ι a B d)
  let rest := CPolynomial.divR Rq (linK rts)
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOfK rest (fp.factors rest)).mapM fun Ri => rootSumFK ι η₀ a B d R Ri).map
    fun rss => (logs, rss)

/-- `logPartF` over `K₀`: the resultant read by `fp.read`, then `logPartBodyFK`. -/
def logPartFK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  (fp.read R).bind (logPartBodyFK ι fp η₀ a B d R)

end Producer

section Stage

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- The stage's data `(a, B, d, R)` from one Hermite run (`logInputsH` with the resultant
`rtResultantM`). -/
def logInputsK (η₀ : K) (ghr : RatFn K × RatFn K × RatFn K) : Poly K × Poly K × Poly K × Poly K :=
  let η : Poly K := CPolynomial.C η₀
  let qad := residueInputsX ghr.2.1
  let B := Poly.polyDM η qad.2.2
  (qad.2.1, B, qad.2.2, rtResultantM qad.2.1 B qad.2.2)

/-- The tail (`logStageTailH` over `K₀`): `logPartBK`, then the run's check. -/
def logStageTailK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K)
    (I : Poly K × Poly K × Poly K × Poly K) (v₀ : Frac K) : LogResC K₀ K :=
  match logPartBK ι fp η₀ I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => .err
  | some (logs, roots) =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => .err
    | some _ => .ok v₀ logs roots

/-- The fast path (`logStageFastH` over `K₀`): used only as an `ok` that passed the run's check. -/
def logStageFastK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K)
    (I : Poly K × Poly K × Poly K × Poly K) (v₀ : Frac K) : Option (LogResC K₀ K) :=
  match logPartFK ι fp η₀ I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => none
  | some (logs, roots) =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => none
    | some _ => some (.ok v₀ logs roots)

/-- **D6c (v2, M-2; body M1): the log stage over `K₀`** (`logStageBH` with `ℚ ↦ K₀`): Hermite,
the residue exit, the fast path, and on its `none` the tail. `ι` embeds the constants; the factor
producer `fp` supplies every read, squarefree part, explicit root and factorization. -/
def logStageK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) : LogResC K₀ K :=
  let ghr := RatFn.hermiteReduceM (CPolynomial.C η₀) f.1
  let I := logInputsK η₀ ghr
  let v₀ := Frac.mk ghr.1
  if 0 < I.2.2.1.natDegree ∧ monicConstB I.2.2.2 = false then .no else
  match logStageFastK ι fp η₀ f I v₀ with
  | some r => r
  | none => logStageTailK ι fp η₀ f I v₀

end Stage

/-! ## The `ℚ` instance is today's stage (`logStageK_ofQ`) -/

section OfQ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

/-- Today's unit-test answer as one over `K₀ = ℚ`. -/
def _root_.Risch.Run.UnitTest.toC : UnitTest K → UnitTestC ℚ K
  | .unit inv => .unit inv
  | .split G H => .split G H
  | .fail => .fail

/-- Today's dynamic-evaluation answer as one over `K₀ = ℚ`. -/
def _root_.Risch.Run.DynGcd.toC : DynGcd K → DynGcdC ℚ K
  | .gcd S => .gcd S
  | .split G H => .split G H
  | .fail => .fail

theorem unitTestK_ofQ (R : Poly ℚ) (c : Poly K) :
    unitTestK (Rat.castHom K) (FactorProducer.ofQ K) R c = (unitTest R c).toC := by
  unfold unitTestK unitTest
  simp only [FactorProducer.ofQ, toK]
  split_ifs <;> (try contradiction)
  all_goals simp only [*, ↓reduceIte, UnitTest.toC]
  split
  · rename_i heq
    simp only [heq]
  · rename_i G heq
    simp only [heq]
    split_ifs <;> rfl

theorem dynRemK_ofQ (R : Poly ℚ) : ∀ (fuel : ℕ) (p q : List (Poly K)),
    dynRemK (Rat.castHom K) (FactorProducer.ofQ K) R fuel p q = (dynRem R fuel p q).toC
  | 0, _, _ => rfl
  | fuel + 1, p, q => by
    unfold dynRemK dynRem
    simp only [toK]
    split_ifs
    · rfl
    all_goals simp only [*, DynGcd.toC]
    split
    · rename_i heq
      simp only [heq]
    · rename_i lq heq
      simp only [heq, unitTestK_ofQ]
      cases unitTest R lq with
      | unit li => exact dynRemK_ofQ R fuel _ _
      | split G H => rfl
      | fail => rfl

theorem dynGcdK_ofQ (R : Poly ℚ) : ∀ (fuel : ℕ) (p q : List (Poly K)),
    dynGcdK (Rat.castHom K) (FactorProducer.ofQ K) R fuel p q = (dynGcd R fuel p q).toC
  | 0, _, _ => rfl
  | fuel + 1, p, q => by
    unfold dynGcdK dynGcd
    simp only [toK]
    split_ifs
    all_goals simp only [*, DynGcd.toC]
    · split
      · rename_i heq
        simp only [heq]
      · rename_i lp heq
        simp only [heq, unitTestK_ofQ]
        cases unitTest R lp <;> rfl
    · rw [dynRemK_ofQ]
      cases dynRem R (p.length + 1) p (tTrim q) with
      | gcd r => exact dynGcdK_ofQ R fuel _ _
      | split G H => rfl
      | fail => rfl

variable [Differential K]

theorem fracC_comp_castHom : (Frac.C : K →+* Frac K).comp (Rat.castHom K) = Rat.castHom (Frac K) :=
  Subsingleton.elim _ _

theorem rootSumOfSK_ofQ (η₀ : K) (R : Poly ℚ) (S : List (Poly K)) :
    rootSumOfSK (Rat.castHom K) η₀ R S = (rootSumOfS η₀ R S).map RootSumC.ofQ := by
  unfold rootSumOfSK rootSumOfS
  simp only [fracC_comp_castHom, toK]
  split_ifs <;> (try contradiction)
  all_goals simp only [*, ↓reduceIte, Option.map_none, Option.map_some]
  all_goals rfl

/-- `mapM` commutes with a map on the results. -/
theorem mapM_map_ofQ {α β γ : Type} (φ : β → γ) (f : α → Option β) (g : α → Option γ)
    (h : ∀ x, g x = (f x).map φ) : ∀ l : List α, l.mapM g = (l.mapM f).map (List.map φ)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons, h x, mapM_map_ofQ φ f g h l]
    cases f x <;> cases l.mapM f <;> rfl

theorem rootSumsBK_ofQ (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ),
    rootSumsBK (Rat.castHom K) (FactorProducer.ofQ K) η₀ a B d fuel R =
      (rootSumsB η₀ a B d fuel R).map (List.map RootSumC.ofQ)
  | 0, _ => rfl
  | fuel + 1, R => by
    unfold rootSumsBK rootSumsB
    simp only [toK] at *
    rw [dynGcdK_ofQ]
    cases dynGcd R (d.natDegree + 2) (tConst d) (tRT (CPolynomial.mapRingHom (Rat.castHom K) R) a B) with
    | gcd S =>
      simp only [DynGcd.toC, rootSumOfSK_ofQ]
      cases rootSumOfS η₀ R S <;> rfl
    | split G H =>
      simp only [DynGcd.toC, rootSumsBK_ofQ η₀ a B d fuel G, rootSumsBK_ofQ η₀ a B d fuel H]
      cases rootSumsB η₀ a B d fuel G <;> cases rootSumsB η₀ a B d fuel H <;>
        simp [List.map_append]
    | fail => rfl

@[simp] theorem FactorProducer.ofQ_read : (FactorProducer.ofQ K).read = readMonic := rfl
@[simp] theorem FactorProducer.ofQ_sqfree : (FactorProducer.ofQ K).sqfree = sqfreeQ := rfl
@[simp] theorem FactorProducer.ofQ_roots : (FactorProducer.ofQ K).roots = Poly.fastRationalRoots := rfl
@[simp] theorem FactorProducer.ofQ_factors : (FactorProducer.ofQ K).factors = fun rest => [rest] := rfl

theorem logOfRootK_ofQ (a B d : Poly K) :
    logOfRootK (Rat.castHom K) a B d = fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B)))) := rfl

theorem factorsOfK_ofQ (rest : Poly ℚ) (Rs : List (Poly ℚ)) : factorsOfK rest Rs = factorsOf rest Rs :=
  rfl

theorem linK_ofQ (rts : List ℚ) : linK rts = linQ rts := rfl

/-- Today's `logPartB` after the read (a proof helper: `logPartB`'s body). -/
def logPartBodyBQ (η₀ : K) (a B d : Poly K) (Rm : Poly ℚ) :
    Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) :=
  let Rq := sqfreeQ Rm
  let rts := Poly.fastRationalRoots Rq
  let logs : List (ℚ × Frac K) := rts.map fun (c : ℚ) =>
    (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B))))
  let rest := restQ Rq
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOf rest [rest]).mapM fun Ri => rootSumsB η₀ a B d Ri.natDegree Ri).map
    fun rss => (logs, rss.flatten)

theorem logPartB_eq_bind (η₀ : K) (a B d R : Poly K) :
    logPartB η₀ (fun R => [R]) a B d R = (readMonic R).bind (logPartBodyBQ η₀ a B d) := by
  unfold logPartB
  cases readMonic R with
  | none => rfl
  | some Rm => rfl

theorem logPartBodyBK_ofQ (η₀ : K) (a B d : Poly K) (Rm : Poly ℚ) :
    logPartBodyBK (Rat.castHom K) (FactorProducer.ofQ K) η₀ a B d Rm =
      (logPartBodyBQ η₀ a B d Rm).map fun lr => (lr.1, lr.2.map RootSumC.ofQ) := by
  unfold logPartBodyBK logPartBodyBQ
  simp only [FactorProducer.ofQ_sqfree, FactorProducer.ofQ_roots, FactorProducer.ofQ_factors,
    restQ, logOfRootK_ofQ, linK_ofQ, factorsOfK_ofQ]
  split_ifs with hc
  · simp only [hc, ↓reduceIte, Option.map_some, List.map_nil]
  · simp only [hc, ↓reduceIte]
    rw [mapM_map_ofQ (List.map RootSumC.ofQ) _ _ (fun Ri => rootSumsBK_ofQ η₀ a B d _ Ri)]
    simp only [Option.map_map]
    congr 1
    funext rss
    simp only [Function.comp_apply, List.map_flatten]

theorem logPartBK_ofQ (η₀ : K) (a B d R : Poly K) :
    logPartBK (Rat.castHom K) (FactorProducer.ofQ K) η₀ a B d R =
      (logPartB η₀ (fun R => [R]) a B d R).map fun lr => (lr.1, lr.2.map RootSumC.ofQ) := by
  rw [logPartB_eq_bind, Option.map_bind]
  show (readMonic R).bind _ = _
  congr 1
  funext Rm
  exact logPartBodyBK_ofQ η₀ a B d Rm

theorem rootSumFK_ofQ (η₀ : K) (a B d R : Poly K) (Ri : Poly ℚ) :
    rootSumFK (Rat.castHom K) η₀ a B d R Ri = (rootSumF η₀ a B d R Ri).map RootSumC.ofQ := by
  unfold rootSumFK rootSumF
  simp only [toK]
  split
  · rename_i heq
    simp only [heq, Option.map_none]
  · rename_i G heq
    simp only [heq]
    split
    · rename_i heq2
      simp only [heq2, Option.map_none]
    · rename_i li heq2
      simp only [heq2, fracC_comp_castHom]
      split_ifs
      · rfl
      · simp only [Option.map_map]
        rfl

/-- Today's `logPartF` after the read (a proof helper: `logPartF`'s body). -/
def logPartBodyFQ (η₀ : K) (a B d R : Poly K) (Rm : Poly ℚ) :
    Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) :=
  let Rq := sqfreeQ Rm
  let rts := Poly.fastRationalRoots Rq
  let logs : List (ℚ × Frac K) := rts.map fun (c : ℚ) =>
    (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B))))
  let rest := restQ Rq
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOf rest [rest]).mapM fun Ri => rootSumF η₀ a B d R Ri).map fun rss => (logs, rss)

theorem logPartF_eq_bind (η₀ : K) (a B d R : Poly K) :
    logPartF η₀ (fun R => [R]) a B d R = (readMonic R).bind (logPartBodyFQ η₀ a B d R) := by
  unfold logPartF
  cases readMonic R with
  | none => rfl
  | some Rm => rfl

theorem logPartBodyFK_ofQ (η₀ : K) (a B d R : Poly K) (Rm : Poly ℚ) :
    logPartBodyFK (Rat.castHom K) (FactorProducer.ofQ K) η₀ a B d R Rm =
      (logPartBodyFQ η₀ a B d R Rm).map fun lr => (lr.1, lr.2.map RootSumC.ofQ) := by
  unfold logPartBodyFK logPartBodyFQ
  simp only [FactorProducer.ofQ_sqfree, FactorProducer.ofQ_roots, FactorProducer.ofQ_factors,
    restQ, logOfRootK_ofQ, linK_ofQ, factorsOfK_ofQ]
  split_ifs with hc
  · simp only [hc, ↓reduceIte, Option.map_some, List.map_nil]
  · simp only [hc, ↓reduceIte]
    rw [mapM_map_ofQ RootSumC.ofQ _ _ (fun Ri => rootSumFK_ofQ η₀ a B d R Ri)]
    simp only [Option.map_map]
    rfl

theorem logPartFK_ofQ (η₀ : K) (a B d R : Poly K) :
    logPartFK (Rat.castHom K) (FactorProducer.ofQ K) η₀ a B d R =
      (logPartF η₀ (fun R => [R]) a B d R).map fun lr => (lr.1, lr.2.map RootSumC.ofQ) := by
  rw [logPartF_eq_bind, Option.map_bind]
  show (readMonic R).bind _ = _
  congr 1
  funext Rm
  exact logPartBodyFK_ofQ η₀ a B d R Rm

end OfQ

section StageOfQ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

theorem logInputsK_eq (η₀ : K) (ghr : RatFn K × RatFn K × RatFn K) :
    logInputsK η₀ ghr = logInputsH η₀ ghr := by
  unfold logInputsK logInputsH
  simp only [rtResultantF_eq]

theorem logStageTailK_ofQ (η₀ : K) (f : Frac K) (I : Poly K × Poly K × Poly K × Poly K)
    (v₀ : Frac K) :
    logStageTailK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f I v₀ =
      (logStageTailH η₀ (fun R => [R]) f I v₀).toC := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  unfold logStageTailK logStageTailH
  rw [logPartBK_ofQ]
  cases logPartB η₀ (fun R => [R]) I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => rfl
  | some lr =>
    obtain ⟨logs, roots⟩ := lr
    simp only [Option.map_some]
    rw [checkOkK_ofQ]
    by_cases hr : roots.all rootOkG = true
    · simp only [hr, ↓reduceIte]
      cases ippEntryX (logRemH η₀ f v₀ logs roots).1 <;> rfl
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, ↓reduceIte]
      rfl

theorem logStageFastK_ofQ (η₀ : K) (f : Frac K) (I : Poly K × Poly K × Poly K × Poly K)
    (v₀ : Frac K) :
    logStageFastK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f I v₀ =
      (logStageFastH η₀ (fun R => [R]) f I v₀).map LogRes.toC := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  unfold logStageFastK logStageFastH
  rw [logPartFK_ofQ]
  cases logPartF η₀ (fun R => [R]) I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => rfl
  | some lr =>
    obtain ⟨logs, roots⟩ := lr
    simp only [Option.map_some]
    rw [checkOkK_ofQ]
    by_cases hr : roots.all rootOkG = true
    · simp only [hr, ↓reduceIte]
      cases ippEntryX (logRemH η₀ f v₀ logs roots).1 <;> rfl
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, ↓reduceIte]
      rfl

/-- **(proved, M1; v2 M-2) The stage with today's producer is today's stage** (M-5's
conservativity): `logStageK` at `ℚ` with `FactorProducer.ofQ` is `logStage`, its remainder dropped
(the run recomputes it, `checkOkK_ofQ`). Both of today's paths are covered, in today's order: the
residue exit, then the fast path (`logPartF`), then on its `none` the tail (`logPartB`) (ADR 0039
§14.10, re-review L-3). Cited by the failure-site row "the factor producer at `ℚ` is not today's
path"; it is false under the mutant XP2 (`FactorProducer.ofQ` proposing no roots). -/
theorem logStageK_ofQ (η₀ : K) (f : Frac K) :
    logStageK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f = (logStage η₀ f).toC := by
  show _ = (logStageBH η₀ (fun R => [R]) f (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1)).toC
  unfold logStageK logStageBH
  simp only [logInputsK_eq]
  split_ifs with hc
  · rfl
  · rw [logStageFastK_ofQ]
    cases logStageFastH η₀ (fun R => [R]) f (logInputsH η₀ (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1))
        (Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1) with
    | some r => rfl
    | none => exact logStageTailK_ofQ η₀ f _ _

end StageOfQ

section Params
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6d (v2, M-2). The parameters from a factor producer per level** and a limited integration:
`logStageK` at every level (`ι := LvlK.cst n`; at the base `ι := id`, `Dx = 1`). -/
def RunParamsK.ofFP (fp0 : FactorProducer K₀ K₀) (fp : (n : ℕ) → FactorProducer K₀ (LvlK K₀ n))
    (LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n)) :
    RunParamsK K₀ where
  stage0 f := letI : Differential K₀ := ⟨0⟩; logStageK (RingHom.id K₀) fp0 1 f
  stage T u f := letI : Differential (LvlK K₀ _) := ⟨T.D⟩; logStageK (LvlK.cst _) (fp _) (T.D u / u) f
  LI := LI

/-- **(proved from `logStageK_ofQ`; v2 M-2)** today's parameters are `ofFP` with today's producer:
the factor producer is connected to the stage, and `RunParamsK.ofQ` goes through it. -/
theorem RunParamsK.ofFP_ofQ :
    RunParamsK.ofFP (FactorProducer.ofQ ℚ) (fun n => FactorProducer.ofQ (Lvl n))
      (fun T lc w => limitedIntegrateX T lc w) = RunParamsK.ofQ := by
  unfold RunParamsK.ofFP RunParamsK.ofQ
  congr 1
  · funext f
    let _ : Differential ℚ := ⟨0⟩
    rw [show RingHom.id ℚ = Rat.castHom ℚ from Subsingleton.elim _ _]
    exact logStageK_ofQ (1 : ℚ) f
  · funext n T u f
    let _ : Differential (Lvl n) := ⟨T.D⟩
    show logStageK (LvlK.cst n) (FactorProducer.ofQ (Lvl n)) (T.D u / u) f = _
    rw [cst_eq_castHom']
    exact logStageK_ofQ (T.D u / u) f

end Params

end Risch.S2
