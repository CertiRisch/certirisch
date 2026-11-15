import Risch.GC.Defs

/-!
# General number fields: the irreducibility certificate (ADR 0033, N1: D1–D6)

ADR 0033 (signed off 2026-11-15; `notes/decisions/0033-number-fields.md`), Appendix A, verbatim:
the definitions D1–D6 of `checkIrrZ`, the Zassenhaus-style certificate that a monic `m ∈ ℚ[z]` is
irreducible: degree patterns from several primes (ADR 0025's `rabinCheck`), and recombination at
one lifted prime under the Mignotte bound. All of `ZCert` is witnesses (rule 9c). The soundness
statement S1 and its stage lemmas S1a–S1g are in `Risch/NumField/Irreducible.lean`.
-/

namespace Risch.NumField

open CompPoly Risch.GC

/-- **D1.** An integer list read as a polynomial over `ZMod N`. -/
def polyZ (N : ℕ) [Fact (1 < N)] (cs : List ℤ) : Poly (ZMod N) :=
  ((List.range cs.length).map fun i =>
    CPolynomial.C ((cs.getD i 0 : ℤ) : ZMod N) * CPolynomial.X ^ i).sum

/-- **D1.** `fᵢ = mᵢ·D^(n−i)`, `i ≤ n = deg m` (the coefficients of `scaleRoots m D`). -/
def scaled (m : PQ) (D : ℕ) : List ℚ :=
  (List.range (m.natDegree + 1)).map fun i => m.coeff i * (D : ℚ) ^ (m.natDegree - i)

/-- **D1.** The symmetric representative in `(−N/2, N/2]` of a residue mod `N`. -/
def symRep (N : ℕ) (a : ZMod N) : ℤ :=
  let v := a.val
  if 2 * v ≤ N then (v : ℤ) else (v : ℤ) - N

/-- **D1.** Remainder of `f` by a monic `g` (ascending integer lists, `g`'s last entry `1`). -/
def remMonic (f g : List ℤ) : List ℤ :=
  let dg := g.length - 1
  let r := (List.range (f.length - dg)).foldl (fun r _ =>
      let d := r.length - 1
      let c := r.getD d 0
      let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
      (List.range d).map fun i => r.getD i 0 - sh.getD i 0) f
  (List.range dg).map fun i => r.getD i 0

/-- **D1.** Sub-sums of a list of degrees. -/
def subSums (ds : List ℕ) : List ℕ :=
  ds.foldl (fun s d => (s ++ s.map (· + d)).dedup) [0]

/-- **D1.** Pairwise distinctness (Boolean). -/
def allDistinct {α} [BEq α] (xs : List α) : Bool :=
  (List.range xs.length).all fun i => (List.range xs.length).all fun j =>
    i == j || !(xs[i]? == xs[j]?)

/-- **D2.** A certified factorization of `f mod p` into monic irreducibles: the factors (integer
lists, read mod `p`) and, per factor, its Rabin witnesses (as in ADR 0025's `IrrCert.rabin`). -/
structure ModFac where
  p : ℕ
  facs : List (List ℤ)
  rabin : List (List (List ℤ × List ℤ))
deriving Inhabited, Repr

/-- **D2.** The certificate: a scale `D`, pattern primes (the head is lifted when lifting is
needed), a precision `k` and the lifts. All witnesses (rule 9c). -/
structure ZCert where
  D : ℕ
  pats : List ModFac
  k : ℕ
  lifts : List (List ℤ)
deriving Inhabited, Repr

/-- **D3.** The degree pattern of a checked factorization of `f mod p`, or `none`. -/
def checkModFac (fz : List ℤ) (c : ModFac) : Option (List ℕ) :=
  if h : Nat.Prime c.p then
    haveI : Fact c.p.Prime := ⟨h⟩
    haveI : Fact (1 < c.p) := ⟨h.one_lt⟩
    let gs := c.facs.map (polyZ c.p)
    if gs.all (fun g => g.leadingCoeff == 1 && 1 ≤ g.natDegree) &&
        gs.prod == polyZ c.p fz &&
        allDistinct gs &&
        gs.length == c.rabin.length &&
        (gs.zip c.rabin).all (fun (g, w) => rabinCheck c.p g g.natDegree w)
    then some (gs.map (·.natDegree)) else none
  else none

/-- **D4.** The candidate `G_S`: the symmetric representative of `Π_{j∈S} lⱼ mod N`. -/
def candidate (N : ℕ) [Fact (1 < N)] (lifts : List (Poly (ZMod N))) (S : List ℕ) : List ℤ :=
  let G := (S.map fun j => lifts.getD j 0).prod
  (List.range (G.natDegree + 1)).map fun i => symRep N (G.coeff i)

/-- **D5.** The recombination check at the lifted prime. -/
def checkLift (fz : List ℤ) (n : ℕ) (allowed : List ℕ) (pc : ModFac) (k : ℕ)
    (lifts : List (List ℤ)) : Bool :=
  let p := pc.p
  let N := p ^ k
  if hN : 1 < N ∧ 1 < p then
    haveI : Fact (1 < N) := ⟨hN.1⟩
    haveI : Fact (1 < p) := ⟨hN.2⟩
    let ls := lifts.map (polyZ N)
    let degs := ls.map (·.natDegree)
    let c := Nat.choose (n / 2) (n / 4)
    let normSq : ℕ := (fz.map fun a => a.natAbs ^ 2).sum
    1 ≤ k &&
    lifts.length == pc.facs.length &&
    ls.all (fun g => g.leadingCoeff == 1) &&
    (lifts.zip pc.facs).all (fun (l, g) => polyZ p l == polyZ p g) &&
    ls.prod == polyZ N fz &&
    4 * c ^ 2 * normSq < N ^ 2 &&
    ((List.range lifts.length).sublists.all fun S =>
      let d := (S.map fun j => degs.getD j 0).sum
      !(allowed.contains d && 2 * d ≤ n) ||
        (remMonic fz (candidate N ls S)).any (· != 0))
  else false

/-- **D6.** `m ∈ ℚ[z]` monic is certified irreducible. -/
def checkIrrZ (m : PQ) (c : ZCert) : Bool :=
  let n := m.natDegree
  m.leadingCoeff == 1 && 1 ≤ n &&
  (n == 1 ||
    (1 ≤ c.D && (scaled m c.D).all (·.den == 1) &&
      let fz := (scaled m c.D).map (·.num)
      match c.pats.mapM (checkModFac fz) with
      | none => false
      | some [] => false
      | some (d0 :: ds) =>
        let allowed := (List.range n).filter fun d =>
          0 < d && (d0 :: ds).all fun pat => (subSums pat).contains d
        allowed.isEmpty ||
          match c.pats with
          | pc :: _ => checkLift fz n allowed pc c.k c.lifts
          | [] => false))

end Risch.NumField
