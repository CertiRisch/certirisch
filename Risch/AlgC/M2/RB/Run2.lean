import Risch.AlgC.M2.RB.RemDefs
import Risch.AlgC.M2.RB.LogDefs
import Risch.AlgC.M2.RB.PrimeRBS
import Risch.AlgC.M2.RB.SupportNKDefs
import Risch.AlgC.M2.RB.OrdK
import Risch.AlgC.M2.RB.PsiOf
import Risch.NatFindImpl
import Risch.AlgC.M2.RB.PrinKFast
import Risch.AlgC.M2.RB.RemFast

/-!
# ADR 0058 part B, B4: the run — M2-D2b `resBranch2` (body S5's, for sign-off) and M2-D2 `integrateM2`

**`resBranch2 inp J h`** (`J = red inp` at the call site):

* **Rational residues of the upper part** (every irreducible factor of `resPoly (upper J)` linear):
  where `ratCert J` answers, part A's `resBranchA` verbatim (through `toR2`; so M2-S13 by
  construction); otherwise (`g₀`'s residues irrational, e.g. `iB`) `resBranchA`'s body up to its
  `ratCert` tail, then `ratPart2`'s tail (`ratTail2`): the one block `(z, [(a, u)])` of the log, the
  remainder by `remBlocks` (M2-S18; its common factor cancelled, `bReduce`), `solveRest2` with `ratPart2`'s blocks (review 2's L-3).
* **Irrational residues (R-B):** `psiOf`; per nonlinear factor `Rᵢ` (its field `Kᵢ` checked by
  `checkIrrZ`): `resDivNFC` (`m`, the support, the coordinates' divisors `Δₖ`), the R-B prime past
  `0` (§11j: `primeOKRBS` with a base point, `primeOKRBAS` at `x0A` without, each with `checkNF`; least by
  `Nat.find`), and
  per coordinate `k` the scale `gₖ = gcd(Δₖ)` (`1` when `Δₖ = 0`; §11i), `ordRedK` on `Δₖ/gₖ`;
  `N` the lcm of the orders; `prinOfK` on `N·Δₖ/gₖ` over one `supportNK`, rebuilt at the largest `precNK` over the
  coordinates (`precPK_supportNK_ge`; T11 at B4, fix 2). A missing order
  refuses (`outOfScope`, as milestone 1), a missing generator answers `notElementary`. Then
  `logBlocks`, the remainder `remBlocks J (logBlocks …)`, and `solveRest2` with `ratPart2`'s blocks
  and the log blocks.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.NumField

abbrev F2 : FactorDeliverable := Risch.AlgC.F2.factorSystemNF

/-! ## The rational-residue path -/

/-- **`ratCert`'s `none` tail** (`g₀`'s residues irrational): the log term's one block, the remainder
over `ℚ` (`remBlocks`), `solveRest2` with `ratPart2`'s blocks. -/
def ratTail2 (inp J : AlgInput) (s' : WSupp) (pc : PCert) (a : ℚ) : AlgResult2 inp :=
  let bs : List (PQ × List (PQ × AElt)) :=
    [(pX, [(pC a, bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
  solveRest2 inp (remIn J (bReduce (remBlocks J bs))) ((ratPart2 J).2 ++ bs)

/-- Milestone 1's `resBranch` (base point) with `ratTail2` in place of its `ratCert` tail. -/
def ratBranchB2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=
  match hT : superF J.C, hA : basePt J.C with
  | some T, some (x₀, y₀) =>
    let rd := resDivOf F2 J
    let B := max (witBound rd.2.1) (sepBound rd.2.1 T)
    let p := primeRun J.C T x₀ y₀ B (primeOfB_exists h hT hA B)
    haveI : Fact p.Prime :=
      ⟨prime_of_goodRed5 (primeRun_spec h hT hA B (primeOfB_exists h hT hA B)).2.1⟩
    match ordRed p J.C rd.2.1 rd.2.2 (ordFuel p J.C.n T.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N rd.2.2
      let s' := supportN F2 J.C rd.2.1 (precN J.C.n mN)
      match prinOf J.C s' mN with
      | none => .notElementary
      | some pc => ratTail2 inp J s' pc (1 / ((rd.1 : ℚ) * N))
  | _, _ => .refused .outOfScope

/-- Part A's route (a) (`resBranchRA`) with `ratTail2` in place of its `ratCert` tail. -/
def ratBranchA2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=
  match hT : superF J.C with
  | some T =>
    let x₀ := x0A J.C T (exists_nonWeierA J.C h T hT)
    let rd := resDivOf F2 J
    let B := max (witBound rd.2.1) (sepBound rd.2.1 T)
    let hex := primeOfA_exists h hT x₀ (nonWeierA_x0A h hT) B
    let p := primeRunA J.C T x₀ B hex
    haveI : Fact p.Prime :=
      ⟨prime_of_goodRed5 (primeRunA_spec h hT x₀ (nonWeierA_x0A h hT) B hex).2.1⟩
    match ordRed p J.C rd.2.1 rd.2.2 (ordFuel p J.C.n T.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N rd.2.2
      let s' := supportN F2 J.C rd.2.1 (precN J.C.n mN)
      match prinOf J.C s' mN with
      | none => .notElementary
      | some pc => ratTail2 inp J s' pc (1 / ((rd.1 : ℚ) * N))
  | none => .refused .outOfScope

/-- **The rational-residue path**: part A's `resBranchA` where `ratCert` answers; otherwise its body
with `ratTail2`. -/
def ratBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=
  match ratCert J with
  | some _ => toR2 (resBranchA inp J h)
  | none =>
    match basePt J.C with
    | some _ => ratBranchB2 inp J h
    | none => ratBranchA2 inp J h

/-! ## The R-B path -/

/-- An element of `NF P` as a polynomial in `z` (its power-basis coordinates). -/
def nfToPQ {P : CompPoly.Extension.ExtensionParams ℚ} (a : NF P) : PQ :=
  ((List.range P.d).map fun t => pC (if h : t < P.d then a.coord ⟨t, h⟩ else 0) * pX ^ t).sum

/-- A polynomial in `x` over `NF P` as an `AElt` row. -/
def nfRow {P : CompPoly.Extension.ExtensionParams ℚ} (c : Poly (NF P)) : List PQ :=
  (List.range (c.natDegree + 1)).map fun j => nfToPQ (c.coeff j)

/-- `δ⁻¹ Σ uₖ yᵏ` over `NF P` as an `AElt`. -/
def aeltOfK {P : CompPoly.Extension.ExtensionParams ℚ} (u : List (Poly (NF P))) (δ : Poly (NF P)) :
    AElt :=
  ⟨u.map nfRow, nfRow δ⟩

/-- The gcd of a divisor's multiplicities (`0` for the zero divisor). -/
def gcdMults (m : Mults) : ℕ := (m.fin.flatten ++ m.inf).foldl (fun g a => Nat.gcd g a.natAbs) 0

/-- **§11i's scale:** the gcd, `1` for the zero divisor. -/
def scaleOf (m : Mults) : ℕ := if gcdMults m = 0 then 1 else gcdMults m

/-- Exact division of the multiplicities by `g`. -/
def divMults (g : ℕ) (m : Mults) : Mults := ⟨m.fin.map (·.map (· / (g : ℤ))), m.inf.map (· / (g : ℤ))⟩

/-- `Kᵢ`'s modulus is irreducible, from `checkIrrZ` (as `psiBlock`). -/
lemma factResField (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    (hc : checkIrrZ ((resFactors inp).getD i 0) (zcertOf ((resFactors inp).getD i 0)) = true) :
    Fact (Irreducible (resField inp i).poly) := by
  have hr : resField inp i = nfParams ((resFactors inp).getD i 0) h2 := by
    unfold resField; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; exact fact_irreducible_of_checkIrrZ _ h2 _ hc

/-- **The R-B prime search, one pass** (T11 at B4, fix 1): the least `p > B` passing `ok`, by `Nat.find`
over the offset `p − (B + 1)`. -/
def primeRunRB (ok : ℕ → Bool) (B : ℕ) (hex : ∃ i, ok (B + 1 + i) = true) : ℕ :=
  B + 1 + Nat.find hex

/-- `primeOfRB` with fuel `i + 1` answers `B + 1 + i` when that is the first passing candidate. -/
lemma primeOfRB_first (ok : ℕ → Bool) (B i : ℕ) (hmin : ∀ j < i, ok (B + 1 + j) = false)
    (hi : ok (B + 1 + i) = true) : primeOfRB ok B (i + 1) = some (B + 1 + i) := by
  unfold primeOfRB
  rw [List.range_succ, List.map_append, List.find?_append]
  have hnone : ((List.range i).map fun j => B + 1 + j).find? ok = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    simp [hmin j (List.mem_range.1 hj)]
  rw [hnone]
  simp [hi]

/-- **The one-pass prime is `primeOfRB`'s answer** at fuel `Nat.find hex + 1` (so M2-S22b applies). -/
lemma primeOfRB_primeRunRB (ok : ℕ → Bool) (B : ℕ) (hex : ∃ i, ok (B + 1 + i) = true) :
    primeOfRB ok B (Nat.find hex + 1) = some (primeRunRB ok B hex) :=
  primeOfRB_first ok B _ (fun j hj => by simpa using Nat.find_min hex hj) (Nat.find_spec hex)

lemma exists_offset {ok : ℕ → Bool} {B p : ℕ} (hBp : B < p) (hp : ok p = true) :
    ∃ i, ok (B + 1 + i) = true :=
  ⟨p - B - 1, by rwa [show B + 1 + (p - B - 1) = p by omega]⟩

/-- **M2-D2c (§11j; S5's body, for sign-off with B4/B5). The R-B prime**: the least `p ≥ 1` (search
from `B₀ = 0`) passing the checked test (M2-D15d with a base point, M2-D15e at `x0A` without). -/
def primeRBS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve)
    (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) : ℕ :=
  match hA : basePt C with
  | some (x₀, y₀) =>
    primeRunRB (primeOKRBS P s fK C.n f (gwOf f) x₀ y₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeOKRBS P s fK C h f hf (gwOf f) (gwOf_bezout h hf) x₀ y₀ hA 0
      exact exists_offset hBp hp)
  | none =>
    let x₀ := x0A C f (exists_nonWeierA C h f hf)
    primeRunRB (primeOKRBAS P s fK C.n f (gwOf f) x₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeOKRBAS P s fK C h f hf (gwOf f) (gwOf_bezout h hf) x₀
        (nonWeierA_x0A h hf) 0
      exact exists_offset hBp hp)

/-- One nonlinear factor's outcome. -/
inductive RBOut where
  | ok (m N : ℕ) (gs : List ℕ) (us : List AElt)
  | noOrder
  | notPrin
deriving Inhabited

/-- **One nonlinear factor** `Rᵢ` (`Kᵢ = NF (resField inp i)`): `resDivNFC`, the R-B prime, per
coordinate the scale, `ordRedK`, then `N` (lcm) and `prinOfK` on `N·Δₖ/gₖ` over one `supportNK` at the
largest `precNK` over the coordinates (`precPK_supportNK_ge`). -/
def rbFactor (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resField inp i
  let r := resDivNFC F2 inp i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS P r.2.1 fK inp.C h f hf
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK Rp CK r.2.1 gd.2 (ordFuel p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK F2 P CK r.2.1 prec
    let us := ds.map fun gd =>
      let mN := Mults.smul (N : ℤ) gd.2
      (prinOfK CK s' mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- **C7a speed-up (b)** (compiled code only; ADR 0065 §29.19): `rbFactor` with each place's `y`-powers
(`supPre CK s'`) expanded once per factor and shared by every divisor's `prinOfK` (`prinOfKP`; `prinOfKF` expands them
once per call). The support `s'` and the curve `CK` are the same for every divisor of the factor. -/
def rbFactorS (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resField inp i
  let r := resDivNFC F2 inp i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS P r.2.1 fK inp.C h f hf
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK Rp CK r.2.1 gd.2 (ordFuel p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK F2 P CK r.2.1 prec
    let pre := supPre CK s'
    -- c3: divisors with equal multiplicities `N·m` share one `prinOfKP` result (equal inputs, equal outputs)
    let us := memoMapM (fun gd : ℕ × Mults => Mults.smul (N : ℤ) gd.2)
      (fun mN => (prinOfKP CK s' pre mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)) ds
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- **`rbFactor = rbFactorS`** (compiled code only). Stated here, before `rbAt`, so that the `@[csimp]` applies to
`rbAt`'s compiled code in this file (and to everything compiled after it). -/
@[csimp] theorem rbFactor_eq_S : @rbFactor = @rbFactorS := by
  funext inp i _ h f hf
  simp only [rbFactor, rbFactorS, prinOfK_eq_F, memoMapM_eq]
  rfl

/-- Factor `i`'s outcome (`.ok 1 1 [] []` for a linear factor; `noOrder`, i.e. a refusal, if the
field check fails). -/
def rbAt (inp : AlgInput) (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) (i : ℕ) :
    RBOut :=
  if hc : 2 ≤ ((resFactors inp).getD i 0).natDegree ∧
      checkIrrZ ((resFactors inp).getD i 0) (zcertOf ((resFactors inp).getD i 0)) = true then
    haveI := factResField inp i hc.1 hc.2
    rbFactor inp i h f hf
  else if ((resFactors inp).getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

def RBOut.mOf : RBOut → ℕ | .ok m _ _ _ => m | _ => 1
def RBOut.NOf : RBOut → ℕ | .ok _ N _ _ => N | _ => 1
def RBOut.gsOf : RBOut → List ℕ | .ok _ _ gs _ => gs | _ => []
def RBOut.usOf : RBOut → List AElt | .ok _ _ _ us => us | _ => []
def RBOut.isNoOrder : RBOut → Bool | .noOrder => true | _ => false
def RBOut.isNotPrin : RBOut → Bool | .notPrin => true | _ => false

/-- **The R-B path.** Every R-B piece reads `J` (`= red inp` at the call site): the factors, `ψ`, the
per-factor runs and the log blocks, so the residue divisors are those of `J`'s upper part (the
remainder's). Reading `inp` there was a soundness bug on unreduced inputs (`inp.num.length > inp.C.n`:
`gOf inp` keeps a `y⁰` term from reducing `y^{≥n}`; found at B5's M2-S1 assembly, guard
`Test/Adr58BB5Unreduced.lean`; the lead, 2026-12-01). -/
def rbBranch2 (inp : AlgInput) (J : AlgInput) : AlgResult2 inp :=
  if h : superM1 J.C = true then
    match hf : superF J.C with
    | none => .refused .outOfScope
    | some f =>
      match psiOf F2 (resFactors J) with
      | none => .refused .outOfScope
      | some cs =>
        let outs := (List.range (resFactors J).length).map (rbAt J h f hf)
        if outs.any RBOut.isNoOrder then .refused .outOfScope
        else if outs.any RBOut.isNotPrin then .notElementary
        else
          let lb := logBlocks J cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
            (outs.map RBOut.usOf)
          solveRest2 inp (remIn J (bReduce (remBlocks J lb))) ((ratPart2 J).2 ++ lb)
  else .refused .outOfScope

/-- **M2-D2b (new; S5's body, for sign-off with B4).** The residue branch on `S₂` with residues:
rational residues of the upper part → `ratBranch2` (part A's `resBranchA` where `ratCert` answers,
its `ratPart2` tail otherwise); irrational → R-B (`rbBranch2`). -/
def resBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) :
    AlgResult2 inp :=
  if (factorQ (resPoly (upper J))).all (fun fe => fe.1.natDegree == 1) then ratBranch2 inp J h
  else rbBranch2 inp J

/-- **M2-D2 (new; v2). Milestone 2's run**: part A's `integrateA` with the `resRational = false`
refusal removed: residue-free upper parts go to `solveRest2` (H-1), the rest to `resBranch2`. -/
def integrateM2 (inp : AlgInput) : AlgResult2 inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []
    else resBranch2 inp (red inp) h
  else .refused .outOfScope

end Risch.AlgC.M2
