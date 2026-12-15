import Risch.GC.R2Decide
import Risch.GC.R2Accept
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# ADR 0065 C5a: good reduction of the normalization at `p` (D1–D4, signed off 2026-12-14, ADR §17.9)

Verbatim from the signed-off draft (`~/scratch/adr65/c5/draft-v1-frozen/Draft.lean`, sha256 `2b2c475b…`), namespace
changed.
* **C5a-D1** `redRat`, `redP`, …, `redMC`: coefficient-wise reduction at `p` (`none` if not `p`-integral);
* **C5a-D2 `goodRedC`**: C1's acceptance certificate, reduced, passes `checkAccept` over `ZMod p` (HC2 + HC4);
* **C5a-D3 `badBound`**; **C5a-D4 `primeSearchC`** (with `searchFrom`).
-/

open CompPoly Risch Risch.GC

namespace Risch.GC.C5

/-! ## C5a-D1: reduction of a `ℚ` certificate at `p` (`none` if not `p`-integral) -/

section Red

variable (q : ℕ) [Fact q.Prime]

def redRat (r : ℚ) : Option (ZMod q) :=
  if (r.den : ZMod q) = 0 then none else some ((r.num : ZMod q) * (r.den : ZMod q)⁻¹)

def redP (a : Poly ℚ) : Option (Poly (ZMod q)) := do
  let cs ← ((List.range (a.natDegree + 1)).map a.coeff).mapM (redRat q)
  pure ((List.range cs.length).map fun i => CPolynomial.C (cs.getD i 0) * CPolynomial.X ^ i).sum

def redL (l : List (Poly ℚ)) : Option (List (Poly (ZMod q))) := l.mapM (redP q)
def redM (m : List (List (Poly ℚ))) : Option (List (List (Poly (ZMod q)))) := m.mapM (redL q)
def redM3 (m : List (List (List (Poly ℚ)))) : Option (List (List (List (Poly (ZMod q))))) := m.mapM (redM q)
def redC (C : Curve ℚ) : Option (Curve (ZMod q)) := do pure ⟨C.n, ← redL q C.low⟩
def redB (B : OrderBasis ℚ) : Option (OrderBasis (ZMod q)) := do pure ⟨← redM q B.num, ← redL q B.den⟩
def redMC (c : MaxCert ℚ) : Option (MaxCert (ZMod q)) := do
  pure ⟨← redL q c.one, ← redM3 q c.m, ← redP q c.p, c.e, ← redP q c.a, ← redP q c.a₂, ← redP q c.w, ← redP q c.al',
    ← redP q c.be', ← redP q c.s, ← redP q c.t, ← redM q c.U, ← redM q c.V, ← redM q c.Vi, ← redL q c.d, ← redL q c.g,
    ← redL q c.h, ← redL q c.al, ← redL q c.be, c.k, ← redM3 q c.ch, ← c.chW.mapM (redM3 q), ← redM3 q c.Cw,
    ← redM q c.Psi, ← redM q c.R⟩

/-- **C5a-D2 (HC2 + HC4): good reduction of the normalization at `p`.** C1's acceptance certificate is `p`-integral and its
reduction passes `checkAccept` over `𝔽_p` (both certificates, the δ conditions, `Bi = z^δ·B`). -/
def goodRedC (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ) (δ : List ℤ) :
    Bool :=
  match redC q C, redB q B, redMC q mc, redB q Bi, redMC q mci with
  | some C', some B', some mc', some Bi', some mci' => Risch.GC.AC.checkAccept C' B' mc' Bi' mci' δ
  | _, _, _, _, _ => false

end Red

/-! ## C5a-D3: the bound outside which reduction is good, and the prime search -/

/-- All coefficients of a list of polynomials. -/
def coeffsL (l : List (Poly ℚ)) : List ℚ := l.flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff
def coeffsMC (c : MaxCert ℚ) : List ℚ :=
  coeffsL (c.one ++ c.m.flatten.flatten ++ [c.p, c.a, c.a₂, c.w, c.al', c.be', c.s, c.t] ++ c.U.flatten ++
    c.V.flatten ++ c.Vi.flatten ++ c.d ++ c.g ++ c.h ++ c.al ++ c.be ++ c.ch.flatten.flatten ++
    c.chW.flatten.flatten.flatten ++ c.Cw.flatten.flatten ++ c.Psi.flatten ++ c.R.flatten)

/-- The polynomials `checkMax` needs to stay nonzero (§10.7 (c), G1's list): `den_j`, `det(num)`, `lc(c.p)`, `w`. -/
def nonvanish (n : ℕ) (B : OrderBasis ℚ) (c : MaxCert ℚ) : List ℚ :=
  (B.den.map fun d => d.leadingCoeff) ++
    [(mdet ((List.range n).map fun j => (List.range n).map fun i => lget (B.num.getD j []) i) n).leadingCoeff,
      c.p.leadingCoeff, c.w.leadingCoeff]

/-- **C5a-D3 `badBound`** (v2, ADR §17.10): `2 ×` every denominator of the curve and both certificates `×` the
numerators of the nonvanishing list's leading coefficients and of the nonzero `low_i`'s leading coefficients (which fix
`C.infExp`, hence the curve at infinity). -/
def badBound (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ) : ℕ :=
  let qs := coeffsL C.low ++ coeffsL B.num.flatten ++ coeffsL B.den ++ coeffsMC mc ++ coeffsL Bi.num.flatten ++
    coeffsL Bi.den ++ coeffsMC mci
  2 * (qs.map (·.den)).prod * ((nonvanish C.n B mc ++ nonvanish C.n Bi mci ++
    (C.low.filter (· != 0)).map (·.leadingCoeff)).map (·.num.natAbs)).prod

/-- The first `p ≥ p₀` with `g p`, trying at most `fuel` candidates (no list is built). -/
def searchFrom (g : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, p => if g p then some p else searchFrom g fuel (p + 1)

/-- **C5a-D4 `primeSearchC`**: the least odd prime `p < badBound + 3` with `goodRedC p` (`badBound + 1` has an odd prime
factor not dividing `badBound`, so the search succeeds: S3). -/
def primeSearchC (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ) (δ : List ℤ) :
    Option ℕ :=
  searchFrom (fun p => if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; p ≠ 2 && goodRedC p C B mc Bi mci δ)
    else false) (badBound C B mc Bi mci + 3) 0

end Risch.GC.C5
