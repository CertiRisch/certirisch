import Risch.GC.C6a.BCSupp
import Risch.GC.C2.SupportC2

/-!
# ADR 0065 C6a-3: probes (checklist items 2–3, rule 9b; signed off with draft v2, probes `19216c0e…`, §27.9)

The C6a-3 section of the signed-off `Probes.lean`, on the proved modules (`BCBridge`, `B2Gen`, `BCSupp`):
- (1) the bridges `mapC`/`mapB`/`mapMC` at `Rat.castHom K` are definitional;
- (2)–(5) `bcSupp` of `supportC2`'s ℚ-support over `ℚ(i)`: a node with conjugate tangents (one place over `x = 0`
  becomes two), a node with rational tangents, a cusp (`e = 2`), a smooth curve; both supports pass `checkSuppK`;
- (6) forgery: a ℚ-support missing a fibre still passes `checkSuppK` over ℚ and over `ℚ(i)` (coverage is
  `listed_bcSupp`'s `hcov`, not `SuppFacts`);
- (7) forgery: a base-changed place with `μₖ ∤ μ_w` is rejected by `checkPlaceK`.

Every `run` is `none` unless `supportC2` succeeds, so no guard passes vacuously (each compares with `some …`).
-/

set_option autoImplicit false

namespace C6a3Probes
open CompPoly Polynomial Risch Risch.GC Risch.GC.K Risch.NumField Risch.GC.C6a Risch.AlgC.M2

def Pi : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[1, 0], 0⟩
lemma poly_Pi : Pi.poly = X ^ 2 - Polynomial.C (-1) := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, Pi]
  erw [Fin.sum_univ_two]
  simp
instance factPi : Fact (Irreducible Pi.poly) := ⟨by
  rw [poly_Pi]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
  rw [hb] at this; norm_num at this⟩

abbrev SQ := Risch.GC.K.irrQZ
abbrev FN := Risch.AlgC.F2.factorSystemNF

-- (1) the bridges are definitional.
example (C : Curve) : CM.mapC (Rat.castHom (NF Pi)) C = C.baseChange (NF Pi) := rfl
example (B : OrderBasis) : CM.mapB (Rat.castHom (NF Pi)) B = OrderBasis.bc (K := NF Pi) B := rfl
example (mc : MaxCert) : CM.mapMC (Rat.castHom (NF Pi)) mc = MaxCert.bc (K := NF Pi) mc := rfl

/-- The number of places over `x = 0` in a support (over `K`), and their `e`s. -/
def atZero {K W : Type} [Field K] [DecidableEq K] (s : Risch.GC.K.WSuppK K W) (π : Poly K) : List ℕ :=
  (s.fins.filter (fun f => f.π == π)).flatMap fun f => f.places.map (·.e)

def run (C : Curve) : Option (List ℕ × List ℕ × Bool × Bool) :=
  match Risch.GC.C2.supportC2 FN SQ C with
  | some (B, mc, Bi, mci, s) =>
    let sK := bcSupp FN Pi C mc mci s
    some (atZero s CPolynomial.X, atZero sK CPolynomial.X,
      Risch.GC.K.checkSuppK SQ C B mc Bi mci s,
      Risch.GC.K.checkSuppK (FN Pi).toIrrCert (C.baseChange (NF Pi)) (OrderBasis.bc B) (MaxCert.bc mc)
        (OrderBasis.bc Bi) (MaxCert.bc mci) sK)
  | none => none

-- (2) a node with conjugate tangents, `y² + x²(1 + x) = 0` (tangents `y = ±i·x`): over ℚ one place over `x = 0`
-- (residue degree 2), over ℚ(i) two places, each `e = 1`; both supports pass `checkSuppK`.
def Cn : Curve := ⟨2, [CPolynomial.X ^ 2 + CPolynomial.X ^ 3, 0]⟩
#guard (run Cn).map (fun r => (r.1, r.2.1)) == some ([1], [1, 1])
#guard (run Cn).map (fun r => r.2.2.1 && r.2.2.2) == some true
-- (3) a node with rational tangents, `y² = x²(1 + x)`: two places over ℚ already, still two over ℚ(i).
def Cr : Curve := ⟨2, [-(CPolynomial.X ^ 2 + CPolynomial.X ^ 3), 0]⟩
#guard (run Cr).map (fun r => (r.1, r.2.1)) == some ([1, 1], [1, 1])
#guard (run Cr).map (fun r => r.2.2.1 && r.2.2.2) == some true
-- (4) a cusp, `y² = x³`: one place over `x = 0` with `e = 2`, over ℚ and over ℚ(i).
def Cc : Curve := ⟨2, [-(CPolynomial.X ^ 3), 0]⟩
#guard (run Cc).map (fun r => (r.1, r.2.1)) == some ([2], [2])
#guard (run Cc).map (fun r => r.2.2.1 && r.2.2.2) == some true
-- (5) a smooth fibre that stays irreducible: `y² + x² + 2 = 0` has no ℚ(i)-split at the disc's factors
-- `x² + 2`; the infinite fibre is checked too (`checkSuppK` covers it).
def Cs : Curve := ⟨2, [CPolynomial.X ^ 2 + 2, 0]⟩
#guard (run Cs).map (fun r => r.2.2.1 && r.2.2.2) == some true

-- (6) forgery (rule 9b): a ℚ-support missing a whole fibre passes `checkSuppK` over ℚ (so it has `SuppFacts`, which is
-- `checkSuppK`'s content, `checkSupp_facts`) and its base change passes over ℚ(i). Which fibres are listed is therefore
-- not in `SuppFacts`: it is `listed_bcSupp`'s `hcov` (over ℚ: C4's `listed_of_mem`).
def runDrop (C : Curve) : Option (Bool × Bool × ℕ) :=
  match Risch.GC.C2.supportC2 FN SQ C with
  | some (B, mc, Bi, mci, s) =>
    let s' : Risch.GC.K.WSuppK ℚ _ := ⟨s.fins.drop 1, s.inf⟩
    let sK := bcSupp FN Pi C mc mci s'
    some (Risch.GC.K.checkSuppK SQ C B mc Bi mci s',
      Risch.GC.K.checkSuppK (FN Pi).toIrrCert (C.baseChange (NF Pi)) (OrderBasis.bc B) (MaxCert.bc mc)
        (OrderBasis.bc Bi) (MaxCert.bc mci) sK, s.fins.length)
  | none => none
#guard (runDrop Cn).map (fun r => r.1 && r.2.1 && 2 ≤ r.2.2) == some true

-- (7) forgery: a base-changed place with `μₖ` not dividing `μ_w` is rejected by `checkPlaceK`.
def runBadMu (C : Curve) : Option Bool :=
  match Risch.GC.C2.supportC2 FN SQ C with
  | some (B, _, _, _, s) =>
    match (s.fins.filter (fun f => f.π == CPolynomial.X)).head? with
    | some f => match f.places.head? with
      | some w => some (Risch.GC.K.checkPlaceK (FN Pi).toIrrCert (C.baseChange (NF Pi)) (OrderBasis.bc B)
          (mapP CPolynomial.X) (PlaceWK.bcAt (FN Pi).toIrrCert w (CPolynomial.X - CPolynomial.C 1) (mapP CPolynomial.X)))
      | none => none
    | none => none
  | none => none
#guard runBadMu Cn == some false

/-! ## (A78) Retroactive item 8 (ADR 0065 §28.27): separators at infinity are built on the basis at infinity

`y⁴ + x⁴ + x² = 0` is singular at the origin, so C1's finite basis (and its table `mc`) differs from the one at infinity
(`mci`). Its ℚ-place at infinity (residue field `ℚ(θ)`, `θ⁴ = −1`) splits over `ℚ(i)` into two places of degree 2
(`θ² = ±i`), whose separator `μₖ(resgen)` needs a product of basis elements. `bcSupp` passes `checkSuppK`; the same
support with that separator computed on the finite table `mc` fails it (rule 9b: a forgery changing only the
separators at infinity). -/

def Cf3 : Curve := ⟨4, [CPolynomial.X ^ 4 + CPolynomial.X ^ 2, 0, 0, 0]⟩
def runSepInf (C : Curve) : Option (Bool × Bool × ℕ × List ℕ) :=
  match Risch.GC.C2.supportC2 FN SQ C with
  | some (B, mc, Bi, mci, s) =>
    let sK := bcSupp FN Pi C mc mci s
    let m0 := Risch.AlgC.M2.zeroOnK s
    let sK' : Risch.GC.K.WSuppK (NF Pi) Unit :=
      ⟨sK.fins, { sK.inf with sep := sepFK (FN Pi) C.n (MaxCert.bc mc) (s.inf, m0.inf) sK.inf.π }⟩
    let chk := Risch.GC.K.checkSuppK (FN Pi).toIrrCert (C.baseChange (NF Pi)) (OrderBasis.bc B) (MaxCert.bc mc)
        (OrderBasis.bc Bi) (MaxCert.bc mci)
    some (chk sK, chk sK', s.inf.places.length, sK.inf.places.map (·.μ.natDegree))
  | none => none
#guard runSepInf Cf3 == some (true, false, 1, [2, 2])

end C6a3Probes
