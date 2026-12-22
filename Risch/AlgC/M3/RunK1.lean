import Risch.AlgC.M3.PrimeQ3
import Risch.AlgC.M3.PrecS3
import Risch.AlgC.M3.GCertG1
import Risch.AlgC.M3.LenInf3Split
import Risch.AlgC.M3.InfPrec3
import Risch.AlgC.M3.PrinOfInf3
import Risch.AlgC.M3.PrinK3Fast
import Risch.AlgC.M3.JoinDefs3
import Risch.AlgC.M3.Scope
import Risch.AlgC.M2.RB.Run2

/-!
# ADR 0060 S6a: `integrateK1` (M3-D9's body) and milestone 3's run `integrateM3`

BodyV2 (ADR 0060 §11at), signed off by the lead 2026-12-06: the rational branch's gcd scaling, the cached
`resDivNFC3`, and M3-D13 v3 (`gcertOf3S`, the certificate read at `precS3`). BodyV3 (§11az, signed off 2026-12-07)
routes on the upper part's residues only (`upZero3`, `upRational3`). The signed body is `integrateK1V2`. The run,
`integrateK1`, computes the residue data once (`R`, `R∞` and the joined factor list; §11au) and passes it down;
`integrateK1_eq_V2` proves it equal to the signed body.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

/-! ## The certificate at the searched precision (M3-D13 v3, proposed; §11as decision 3) -/

/-- **M3-D13 v3 (BodyV2, signed off 2026-12-06).** `gcertL3` with `dInf` read at `precS3` (from `max (infN3, 1)`, doubling, until every
reading at infinity is present; at most `P₁`) in place of `P₁ = precR`. `dInf_precS3` gives the same `mD`. -/
def gcertL3S (inp : AlgInput) : GCert :=
  let P₀ := precS3 inp
  match dInf inp.C (gcert0At inp P₀) with
  | some mD =>
    let P := max P₀ (precD inp.C mD)
    { gcert0At inp P with lc := lcG1 inp.C (fibreInfAt3 inp.C P) mD }
  | none => gcert0At inp P₀

/-- **M3-D13 v3 (BodyV2, signed off 2026-12-06).** -/
def gcertOf3S (inp : AlgInput) : GCert := { gcertL3S inp with lin := linOf inp.C.n (gcertL3S inp) }

/-! ## The residue-free branch: `solveRest2` without its `ratCert` branch, on `gcertOf3S` -/

/-- **M3-D40 (BodyV2). K1's residue-free branch:** M2-D2c's `ratCert = none` branch with `gcertOf3S` (M3-D13 v3) in place of
`gcertOf`: the `y^{≥1}` part by the linear system of `L(D∞)`, the rational part by `ratPart2` (`baseInt`). -/
def solveRest3 (inp : AlgInput) (J : AlgInput) (extra : List (PQ × List (PQ × AElt))) : AlgResult2 inp :=
  match (gcertOf3S J).lin with
  | .sol cs => .integral ⟨addAnti (gcertOf3S J).B.num.length (antiNs (gcertOf3S J) cs)
      (antiDd (gcertOf3S J)) (ratPart2 J).1.1 (ratPart2 J).1.2, (ratPart2 J).2 ++ extra⟩
  | .incons _ => .notElementary

/-! ## The rational-residue path: always the `ratTail` route -/

/-- **M3-D41 (BodyV2).** `ratTail2` with `solveRest3`. -/
def ratTail3 (inp J : AlgInput) (s' : WSupp) (pc : PCert) (a : ℚ) : AlgResult2 inp :=
  let bs : List (PQ × List (PQ × AElt)) :=
    [(pX, [(pC a, bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
  solveRest3 inp (remIn J (bReduce (remBlocks J bs))) ((ratPart2 J).2 ++ bs)

/-- **M3-D43 (BodyV2). The rational path's prime:** the least `p ≥ 1` passing `primeOKQB3` at `basePt3`'s point, or
`primeOKQA3` at `x0A3` without one (M2-D2c's one-pass search). The support's fibre at infinity is `fibreInfOf3`'s, so
`lenInf3` holds (`lenInf3_fibreInfOf3`). -/
def primeQ3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (fins : List FibreW) : ℕ :=
  let s : WSupp := ⟨fins, fibreInfOf3 C⟩
  match hA : basePt3 C with
  | some (x₀, y₀) =>
    primeRunRB (primeOKQB3 C.n s f (gwOf f) x₀ y₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeQB3 C h f hf s x₀ y₀ hA (lenInf3_fibreInfOf3 h hf fins) 0
      exact exists_offset hBp hp)
  | none =>
    let x₀ := x0A3 C f (exists_nonWeierA3 C h f hf)
    primeRunRB (primeOKQA3 C.n s f (gwOf f) x₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeQA3 C h f hf s x₀ (Nat.find_spec (exists_nonWeierA3 C h f hf))
        (lenInf3_fibreInfOf3 h hf fins) 0
      exact exists_offset hBp hp)

/-- **M3-D44 (BodyV2). The rational-residue path on K1** (M2's `ratBranchB2`/`ratBranchA2` after their `ratCert`
test, merged): `resDivOf3`'s divisor (finite places and the places at infinity) divided by its multiplicities' gcd `g`
(`scaleOf`/`divMults`, as the R-B path; §11as: 1.2.2.4:282's `±143` at infinity), the prime, `ordRedK3` at ℚ, the
support at `precNK3`, `prinOf3`, then `ratTail3` with `a = g/(m·N)`. -/
def ratBranch3 (inp : AlgInput) (J : AlgInput) (h : kumSqf J.C = true) : AlgResult2 inp :=
  match hf : superF J.C with
  | none => .refused .outOfScope
  | some f =>
    let rd := resDivOf3 F2 J
    let g := scaleOf rd.2.2
    let m₁ := divMults g rd.2.2
    let p := primeQ3 J.C h f hf rd.2.1.fins
    match ordRedK3 (Risch.K0.G5C.Rp p) J.C (Risch.GC.K.WSupp.toK rd.2.1) m₁ (ordFuel3 p J.C.n f.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N m₁
      let s' : WSupp := ⟨(supportN F2 J.C rd.2.1 (precNK3 J.C.n J.C.infExp mN)).fins,
        fibreInfAt3 J.C (precNK3 J.C.n J.C.infExp mN)⟩
      match prinOf3 J.C s' mN with
      | none => .notElementary
      | some pc => ratTail3 inp J s' pc ((g : ℚ) / ((rd.1 : ℚ) * N))

/-! ## The R-B path -/

/-- **M3-D45 (BodyV2). The R-B prime on K1** (M2-D2c with M3-D25b's tests). -/
def primeRBS3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : kumSqf C = true) (f : PQ)
    (hf : superF C = some f) (hlen : lenInf3 C.n s fK = true) : ℕ :=
  match hA : basePt3 C with
  | some (x₀, y₀) =>
    primeRunRB (primeOKRBS3 P s fK C.n f (gwOf f) x₀ y₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeOKRBS3 P s fK C h f hf (gwOf f) (gwOf_bezout3 h hf) x₀ y₀ hA hlen 0
      exact exists_offset hBp hp)
  | none =>
    let x₀ := x0A3 C f (exists_nonWeierA3 C h f hf)
    primeRunRB (primeOKRBAS3 P s fK C.n f (gwOf f) x₀) 0 (by
      obtain ⟨p, hBp, hp⟩ := exists_primeOKRBAS3 P s fK C h f hf (gwOf f) (gwOf_bezout3 h hf) x₀
        (Nat.find_spec (exists_nonWeierA3 C h f hf)) hlen 0
      exact exists_offset hBp hp)

/-- **M3-D46 (BodyV2). One factor of the joined list** (M2's `rbFactor` over `resField3`, with `resDivNFC3` (the cached `resDivNFU3'`),
`primeRBS3`, `ordRedK3`/`ordFuel3`, `supportNK3` at the largest `precNK3` over the coordinates, `prinOfK3`).
`hlen` is call-site item (a). -/
def rbFactor3 (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]
    (h : kumSqf inp.C = true) (f : PQ) (hf : superF inp.C = some f)
    (hlen : lenInf3 inp.C.n (resDivNFU3' F2 inp i).2.1 (mapP f) = true) : RBOut :=
  let P := resField3 inp i
  let r := resDivNFC3 F2 inp i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS3 P r.2.1 fK inp.C h f hf (by simpa only [r, resDivNFC3_eq] using hlen)
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK3 Rp CK r.2.1 gd.2 (ordFuel3 p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK3 CK.n CK.infExp (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK3 F2 P CK r.2.1 prec
    let us := ds.map fun gd =>
      let mN := Mults.smul (N : ℤ) gd.2
      (prinOfK3 CK s' mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

lemma factResField3 (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors3 inp).getD i 0).natDegree)
    (hc : checkIrrZ ((resFactors3 inp).getD i 0) (zcertOf ((resFactors3 inp).getD i 0)) = true) :
    Fact (Irreducible (resField3 inp i).poly) := by
  have hr : resField3 inp i = nfParams ((resFactors3 inp).getD i 0) h2 := by
    unfold resField3; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; exact fact_irreducible_of_checkIrrZ _ h2 _ hc

/-- Factor `i`'s outcome (M2's `rbAt` over the joined list). -/
def rbAt3 (inp : AlgInput) (h : kumSqf inp.C = true) (f : PQ) (hf : superF inp.C = some f) (i : ℕ) : RBOut :=
  if hc : 2 ≤ ((resFactors3 inp).getD i 0).natDegree ∧
      checkIrrZ ((resFactors3 inp).getD i 0) (zcertOf ((resFactors3 inp).getD i 0)) = true then
    haveI := factResField3 inp i hc.1 hc.2
    rbFactor3 inp i h f hf (lenInf3_resDivNFU3 F2 inp i h hf)
  else if ((resFactors3 inp).getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

/-- **M3-D47 (BodyV2). The R-B path on K1** (M2's `rbBranch2` over the joined list, every piece reading `J`). -/
def rbBranch3 (inp : AlgInput) (J : AlgInput) : AlgResult2 inp :=
  if h : kumSqf J.C = true then
    match hf : superF J.C with
    | none => .refused .outOfScope
    | some f =>
      match psiOf F2 (resFactors3 J) with
      | none => .refused .outOfScope
      | some cs =>
        let outs := (List.range (resFactors3 J).length).map (rbAt3 J h f hf)
        if outs.any RBOut.isNoOrder then .refused .outOfScope
        else if outs.any RBOut.isNotPrin then .notElementary
        else
          let lb := logBlocks3 J cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
            (outs.map RBOut.usOf)
          solveRest3 inp (remIn J (bReduce (remBlocks J lb))) ((ratPart2 J).2 ++ lb)
  else .refused .outOfScope

/-! ## The run -/

/-- **M3-D7c (BodyV3, §11az, signed off 2026-12-07). The upper part is residue-free:** `resPoly` of the upper part
and `R∞` are monomials. The `y`-free part's residues (`resPolyQ`) do not route: `ratPart2` carries them on every
path, as in milestone 2. -/
def upZero3 (inp : AlgInput) : Bool := isMonoZ (resPoly (upper (red inp))) && isMonoZ (rInf (upper (red inp)))

/-- **M3-D7d (BodyV3, §11az, signed off 2026-12-07). The upper part's residues are rational:** every factor of
`resPoly` of the upper part and of `R∞` linear. -/
def upRational3 (inp : AlgInput) : Bool :=
  (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) &&
    (factorQ (rInf (upper (red inp)))).all fun fe => fe.1.natDegree == 1

/-- **M3-D9 as signed (BodyV3, §11az; the lead 2026-12-07), the reference form.** BodyV2 (§11at) with the routing on
the upper part's residues only (`resPoly` of the upper part and `R∞`), as milestone 2 routes: upper part residue-free
(`upZero3`) → `solveRest3`; upper residues rational (`upRational3`) → `ratBranch3`; otherwise the R-B path. The
`y`-free part always goes to `ratPart2` (inside `solveRest3`). BodyV2 routed on `resZero3`/`resRational3`, which also
read `resPolyQ`, and answered `notElementary` on an elementary input (§11az's `inpE`). No `ratCert` shortcut. -/
def integrateK1V2 (J : AlgInput) : AlgResult2 J :=
  if h : kumSqf J.C = true then
    if J.den = 0 then .refused .zeroDenominator
    else if upZero3 (red J) then solveRest3 J (red J) []
    else if upRational3 (red J) then ratBranch3 J (red J) h
    else rbBranch3 J (red J)
  else .refused .outOfScope


/-! ## The residue data computed once (§11au, the lead 2026-12-06) -/

/-- `resField3` on a given factor list. `resField3 inp i = resFieldL (resFactors3 inp) i` by `rfl`. -/
def resFieldL (fs : List PQ) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ (fs.getD i 0).natDegree then nfParams (fs.getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one

theorem resField3_eq_L (inp : AlgInput) (i : ℕ) : resField3 inp i = resFieldL (resFactors3 inp) i := rfl

/-- `resDivNFC3` reading the factor list `fs` (the run passes `resFactors3 inp`). -/
def resDivNFL (F : FactorDeliverable) (inp : AlgInput) (fs : List PQ) (i : ℕ)
    [Fact (Irreducible (resFieldL fs i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resFieldL fs i)) Unit × List Mults :=
  let P := resFieldL fs i
  let rd := resDivOf3 F inp
  let s' := Risch.GC.K.WSupp.toK rd.2.1
  let m0 := rd.2.2
  let Fs := (F P).cached (mapP s'.inf.π :: (s'.fins.map fun fw => mapP fw.π) ++
    (s'.fins ++ [s'.inf]).flatMap fun fw => fw.places.map fun w => mapP w.μ)
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let dR := (fs.getD i 0).natDegree
  let hw := hermOf inp.C (gOf inp)
  let mc : MaxCert (NF P) := MaxCert.bc (mcPow inp.C)
  let mci : MaxCert (NF P) := MaxCert.bc (mcInf inp.C)
  let fins := (b2_G S Fs (sepFK Fs n mc) (s'.fins.zip m0.fin)).map Prod.fst
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let sinf : Risch.GC.K.FibreWK (NF P) Unit :=
    ⟨πI, (b2_H S Fs (s'.inf, m0.inf) πI).map Prod.fst, sepFK Fs n mci (s'.inf, m0.inf) πI⟩
  let s : Risch.GC.K.WSuppK (NF P) Unit := ⟨fins, sinf⟩
  let avg : List (List (NF P)) := (s'.fins.zip m0.fin).flatMap fun z =>
    (b2_facs Fs (mapP z.1.π)).map fun πj => avgK Fs n hw z πj
  let avgI : List (NF P) := avgInfK Fs s'.inf (infResPolys3 inp) πI
  let m := denLcmL (((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

theorem resDivNFL_eq (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)] :
    @resDivNFL F inp (resFactors3 inp) i ‹_› = resDivNFC3 F inp i := rfl

/-- `logBlocks3` on a given factor list. -/
def logBlocksL (fs : List PQ) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  (List.range fs.length).filterMap fun i =>
    if 2 ≤ (fs.getD i 0).natDegree then
      some (fs.getD i 0, logEntries (fs.getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i []))
    else none

theorem logBlocks3_eq_L (inp : AlgInput) : logBlocks3 inp = logBlocksL (resFactors3 inp) := rfl

/-- `rbFactor3` reading the factor list `fs = resFactors3 inp`. -/
def rbFactorL (inp : AlgInput) (fs : List PQ) (hfs : fs = resFactors3 inp) (i : ℕ)
    [Fact (Irreducible (resFieldL fs i).poly)]
    (h : kumSqf inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resFieldL fs i
  let r := resDivNFL F2 inp fs i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS3 P r.2.1 fK inp.C h f hf (by subst hfs; exact @lenInf3_resDivNFC3 F2 inp i (by assumption) h f hf)
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK3 Rp CK r.2.1 gd.2 (ordFuel3 p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK3 CK.n CK.infExp (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK3 F2 P CK r.2.1 prec
    let us := ds.map fun gd =>
      let mN := Mults.smul (N : ℤ) gd.2
      (prinOfK3 CK s' mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- **C7a speed-up (b)** (compiled code only; ADR 0065 §29.19): `rbFactorL` with each place's `y`-powers
(`M2.supPre CK s'`) expanded once per factor and shared by every divisor's `prinOfK3` (`prinOfK3P`). -/
def rbFactorLS (inp : AlgInput) (fs : List PQ) (hfs : fs = resFactors3 inp) (i : ℕ)
    [Fact (Irreducible (resFieldL fs i).poly)]
    (h : kumSqf inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resFieldL fs i
  let r := resDivNFL F2 inp fs i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS3 P r.2.1 fK inp.C h f hf (by subst hfs; exact @lenInf3_resDivNFC3 F2 inp i (by assumption) h f hf)
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK3 Rp CK r.2.1 gd.2 (ordFuel3 p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK3 CK.n CK.infExp (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK3 F2 P CK r.2.1 prec
    let pre := M2.supPre CK s'
    -- c3: divisors with equal multiplicities `N·m` share one `prinOfK3P` result (equal inputs, equal outputs)
    let us := memoMapM (fun gd : ℕ × Mults => Mults.smul (N : ℤ) gd.2)
      (fun mN => (prinOfK3P CK s' pre mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)) ds
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- **`rbFactorL = rbFactorLS`** (compiled code only). Stated here, before `rbAtL`, so that the `@[csimp]` applies to
`rbAtL`'s compiled code in this file. -/
@[csimp] theorem rbFactorL_eq_S : @rbFactorL = @rbFactorLS := by
  funext inp fs hfs i _ h f hf
  simp only [rbFactorL, rbFactorLS, prinOfK3_eq_F, M2.memoMapM_eq]
  rfl

lemma factResFieldL (fs : List PQ) (i : ℕ) (h2 : 2 ≤ (fs.getD i 0).natDegree)
    (hc : checkIrrZ (fs.getD i 0) (zcertOf (fs.getD i 0)) = true) :
    Fact (Irreducible (resFieldL fs i).poly) := by
  have hr : resFieldL fs i = nfParams (fs.getD i 0) h2 := by
    unfold resFieldL; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; exact fact_irreducible_of_checkIrrZ _ h2 _ hc

def rbAtL (inp : AlgInput) (fs : List PQ) (hfs : fs = resFactors3 inp) (h : kumSqf inp.C = true) (f : PQ)
    (hf : superF inp.C = some f) (i : ℕ) : RBOut :=
  if hc : 2 ≤ (fs.getD i 0).natDegree ∧ checkIrrZ (fs.getD i 0) (zcertOf (fs.getD i 0)) = true then
    haveI := factResFieldL fs i hc.1 hc.2
    rbFactorL inp fs hfs i h f hf
  else if (fs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

def rbBranchL (inp : AlgInput) (J : AlgInput) (fs : List PQ) (hfs : fs = resFactors3 J) : AlgResult2 inp :=
  if h : kumSqf J.C = true then
    match hf : superF J.C with
    | none => .refused .outOfScope
    | some f =>
      match psiOf F2 fs with
      | none => .refused .outOfScope
      | some cs =>
        let outs := (List.range fs.length).map (rbAtL J fs hfs h f hf)
        if outs.any RBOut.isNoOrder then .refused .outOfScope
        else if outs.any RBOut.isNotPrin then .notElementary
        else
          let lb := logBlocksL fs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
            (outs.map RBOut.usOf)
          solveRest3 inp (remIn J (bReduce (remBlocks J lb))) ((ratPart2 J).2 ++ lb)
  else .refused .outOfScope

theorem rbAtL_eq (inp : AlgInput) (h : kumSqf inp.C = true) (f : PQ) (hf : superF inp.C = some f) (i : ℕ) :
    rbAtL inp (resFactors3 inp) rfl h f hf i = rbAt3 inp h f hf i := rfl

theorem rbBranchL_eq (inp J : AlgInput) : rbBranchL inp J (resFactors3 J) rfl = rbBranch3 inp J := rfl

/-- **M3-D9 (body, S6a; §11au, the lead 2026-12-06). The run:** BodyV2's `integrateK1` with the residue data computed once: `R_Q`, `R`, `R∞` of
`red J` bound once, the tests read from them, and the joined factor list passed down the R-B path. -/
def integrateK1 (J : AlgInput) : AlgResult2 J :=
  if h : kumSqf J.C = true then
    if J.den = 0 then .refused .zeroDenominator
    else
      let K := red J
      let r := resPoly (upper (red K))
      let ri := rInf (upper (red K))
      if isMonoZ r && isMonoZ ri then solveRest3 J K []
      else if (factorQ r).all (fun fe => fe.1.natDegree == 1) &&
          (factorQ ri).all (fun fe => fe.1.natDegree == 1) then ratBranch3 J K h
      else rbBranchL J K ((factorQ (r * ri)).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1) rfl
  else .refused .outOfScope

/-- The run is the signed body (BodyV3): `integrateK1 = integrateK1V2`. -/
theorem integrateK1_eq_V2 (J : AlgInput) : integrateK1 J = integrateK1V2 J := by
  unfold integrateK1 integrateK1V2
  simp only [upZero3, upRational3, resFactors3, resPoly3, ← rbBranchL_eq]
  rfl


/-- **M3-D9b. Milestone 3's run** (signed, Appendix A part 1, verbatim). -/
def integrateM3 (inp : AlgInput) : AlgResult2 inp :=
  if superM1 inp.C = true then integrateM2 inp
  else if kumIn inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else match normC inp.C with
      | some (_, Q) => mapAns inp Q (integrateK1 (normIn inp))
      | none => .refused .outOfScope
  else .refused .outOfScope

end Risch.AlgC.M3
