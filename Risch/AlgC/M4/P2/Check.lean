import Risch.AlgC.M4.P2.Base

/-!
# ADR 0062 P2: T1's checker (§2.22; P2-D1, P2-D2 signed off by the lead, 2026-12-09)

**P2-D1 `PKCertK`**, the class P non-torsion certificate: every field is a witness (rule 9c). **P2-D2 `checkPK`**: every
sub-problem is computed from `inp.C` and the witnesses (the base point from the support witness at `A`, the fibre at
`x_A`, `F_n`, `F_{n−1}`, the norms of `E`, the Taylor matrix). Its soundness, `checkPK_sound`, is in `Sound.lean`.
The helpers (`csC`, `topK`, `subTopK`, `fibK`, `evalK`, `normXK`, `normYK`, `checkIK`, `taylorPK`, …) are untrusted:
their meaning is fixed by I1–I10.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

open Risch.GC.K Risch.G5.K CompPoly
open Risch.GC (Curve Mults pXK pCK PCert)
open Risch.AlgC (IrrCertSystem)

/-- **P2-D1 (top-level).** The class P non-torsion certificate. `p` is a witness: the check reads the service at `p`
(`atPrime p 1`), so a `p` that is not a service prime is refused. -/
structure PKCertK (K : Type) [Zero K] (W : Type) where
  /-- the service prime -/
  p : ℕ
  /-- the multiple: `m·D ~ E − d·A` -/
  m : ℕ
  /-- the support extension -/
  ext : List (FibreWK K W)
  /-- the support representation -/
  rep : SRepK K W
  /-- the base point, an index into the extended support -/
  A : ℕ × ℕ
  /-- `E`'s multiplicities on the extended support -/
  E : Mults
  /-- the principal certificate for `m·D ~ E − d·A` -/
  pc : PCert K
  /-- H2: Bézout cofactors for `F_n(1, Y)` and its derivative -/
  sq : Poly K × Poly K
  /-- H4, affine: `a, b, c` with `a·F + b·F_x + c·F_y = 1` -/
  aff : List (Poly K) × List (Poly K) × List (Poly K)
  /-- H4, at infinity: `u, v, w` with `u·F_n + v·F_n′ + w·F_{n−1} = 1` -/
  inf : Poly K × Poly K × Poly K
  /-- H6: Bézout cofactors for `F(x_A, Y)` and its derivative -/
  sep : Poly K × Poly K
  /-- H9: the left inverse -/
  L : List (List K)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- The base point's witness is listed, rational and unramified. -/
def basePK (s : WSuppK K W) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < (s.fins.getD A.1 default).places.length &&
  (wAt s A.1 A.2).μ.natDegree == 1 && (wAt s A.1 A.2).e == 1

/-- **P2-D2 (top-level). The class P non-torsion check.** -/
def checkPK (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W) (c : PKCertK K W) : Bool :=
  match D.atPrime c.p 1 with
  | none => false
  | some R =>
    let C := inp.C
    let s' := extSK (repS inp.s c.rep) c.ext
    let w := wAt s' c.A.1 c.A.2
    let xA := (ratPtK w).1
    let yA := (ratPtK w).2
    let d := degEK s' c.E
    checkRepOldK S C inp.B inp.Bi inp.s c.rep && 1 ≤ c.m &&
    -- H1 (shape, integrality), H2, H3
    shapeK C && curveIntK R C && bezK (topK C) c.sq && R.p != 2 &&
    -- H4
    affK C c.aff && listIntK R c.aff.1 && listIntK R c.aff.2.1 && listIntK R c.aff.2.2 &&
    infK C c.inf && polyIntK R c.inf.1 && polyIntK R c.inf.2.1 && polyIntK R c.inf.2.2 &&
    -- the base point; H5, H10, `A ∈ C`, H6
    basePK s' c.A && pIntK R xA && pIntK R yA && evalK (csC C) xA yA == 0 &&
    pUnitK R (evalK (csD (csC C)) xA yA) && bezK (fibK C xA) c.sep &&
    -- `E` and `d`; H7
    checkMults s' c.E && c.E.fin.all (·.all (0 ≤ ·)) && c.E.inf.all (· == 0) && 1 ≤ d &&
    -- check (i), H8
    checkIK R (normXK s' c.E) xA d.toNat && checkIK R (normYK s' c.E) yA d.toNat &&
    (normXK s' c.E != (pXK - pCK xA) ^ d.toNat || normYK s' c.E != (pXK - pCK yA) ^ d.toNat) &&
    -- the principal relation `m·D ~ E − d·A`
    checkPrinK S C inp.B inp.mc inp.Bi inp.mci s' (Risch.G5.scaleM c.m (extDK inp.D c.ext))
      (Risch.G5.xMults c.E c.A d) c.pc &&
    -- H9
    leftInvPK R c.L (taylorPK C xA yA d.toNat) d.toNat

end Risch.AlgC.M4.P2
