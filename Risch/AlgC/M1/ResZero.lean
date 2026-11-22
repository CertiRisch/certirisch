import Risch.AlgC.M1.ResPolyComp
import Risch.Rational.IntegrateSound
import Risch.Fac.Defs

/-!
# ADR 0054 stage P5 (M1⁰): the residue clauses (M1-D14, D14b, D15; amendment A item 4)

`resPolyQ`: Rothstein–Trager for `g₀ = num₀/den` after Hermite (`decompose`, `rtResultant`).
`resPoly`: `R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G))` for the Hermite remainder `G/D` of the
`y^{≥1}` part (`hermOf`, `rPoly`). No factor at infinity: on `upper (red inp)` the remainder's
`yᵏ` terms (`k ≥ 1`) have no residue at any place over `∞` (`res_inf_y`) and its `y⁰` term is a
derivative. The clauses work on `red inp` (amendment A item 4).
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5

/-- `g₀ = num₀/den` as an executable rational function. -/
def g0Fn (inp : AlgInput) (h : inp.den ≠ 0) : Risch.RatFn ℚ := ⟨inp.num.getD 0 0, inp.den, h⟩

/-- **M1-D14b. The rational part's residue polynomial** (Rothstein–Trager for `g₀ = num₀/den`
after Hermite: `res_x(D, N − Z·D′)`), computed (`1` when the log part is empty or `den = 0`). -/
def resPolyQ (inp : AlgInput) : PQ :=
  if h : inp.den = 0 then 1 else
    let d := Risch.decompose (g0Fn inp h)
    if d.2.2.2.natDegree = 0 then 1 else Risch.Poly.rtResultant d.2.2.1 d.2.2.2

/-- **M1-D14. The residue polynomial** `R(Z)` of the `y^{≥1}` part (Trager pp. 56–58:
`R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G))` for its Hermite remainder `G/D`), computed; applied to
`upper (red inp)`. -/
def resPoly (inp : AlgInput) : PQ :=
  match superF inp.C with
  | some T => rPoly inp.C.n T (hermOf inp.C (gOf inp)).r.d (hermOf inp.C (gOf inp)).r.c
  | none => 1

def isMonoZ (P : PQ) : Bool := P != 0 && (List.range P.natDegree).all fun i => P.coeff i == 0

/-- **M1-D15 (amendment A item 4). The residue clauses, decided** on `red inp`: rational iff every
irreducible factor (F1's `factorQ`) of both residue polynomials is linear; residue-free iff both
are monomials in `Z`. -/
def resRational (inp : AlgInput) : Bool :=
  (factorQ (resPolyQ (red inp))).all (fun fe => fe.1.natDegree == 1) &&
  (factorQ (resPoly (upper (red inp)))).all fun fe => fe.1.natDegree == 1

def resZero (inp : AlgInput) : Bool :=
  isMonoZ (resPolyQ (red inp)) && isMonoZ (resPoly (upper (red inp)))

lemma isMonoZ_iff (P : PQ) : isMonoZ P = true ↔ IsMono (CPolynomial.toPoly P) := by
  simp only [isMonoZ, IsMono, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, ← CPolynomial.natDegree_toPoly, CPolynomial.coeff_toPoly]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun h => h0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm)), h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun h => h0 (by rw [h, CPolynomial.toPoly_zero]), h1⟩

end Risch.AlgC.M1
