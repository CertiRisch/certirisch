import Risch.AlgC.Interfaces
import Risch.NumField.Irreducible
import Risch.Rational.Squarefree

/-!
# ADR 0052 C: F1's definitions F-D1–F-D7 (computable factorization over `ℚ`)

Verbatim from ADR 0052 Appendix A (draft v3; signed off 2026-11-21): the `ZCert` producer
`zcertOf` (Berlekamp mod `p` with Rabin witnesses, multi-factor Hensel lifting, the Mignotte
precision) and `factorQ` (Yun, Zassenhaus recombination, unscaling). The completeness statements
F-S1–F-S6 are proved in `Risch.Fac.*`.
-/

namespace Risch.AlgC

open CompPoly Risch.GC Risch.NumField

/-! ## C. Milestone F1: computable factorization over `ℚ` with completeness -/

section IntPoly

/-- Integer polynomials as ascending coefficient lists (trailing zeros trimmed by `ztrim`). -/
def ztrim (f : List ℤ) : List ℤ := (f.reverse.dropWhile (· == 0)).reverse
def zadd (f g : List ℤ) : List ℤ :=
  ztrim ((List.range (max f.length g.length)).map fun i => f.getD i 0 + g.getD i 0)
def zneg (f : List ℤ) : List ℤ := f.map (- ·)
def zsub (f g : List ℤ) : List ℤ := zadd f (zneg g)
def zmul (f g : List ℤ) : List ℤ :=
  if f.isEmpty || g.isEmpty then [] else
  ztrim ((List.range (f.length + g.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => f.getD i 0 * g.getD (k - i) 0).sum)
def zscale (c : ℤ) (f : List ℤ) : List ℤ := ztrim (f.map (c * ·))
/-- Exact division of the coefficients by `N` (used where they are divisible). -/
def zdivN (N : ℤ) (f : List ℤ) : List ℤ := ztrim (f.map (· / N))
/-- Quotient by a monic `g` (long division over `ℤ`). -/
def zquotMonic (f g : List ℤ) : List ℤ :=
  let dg := g.length - 1
  let steps := f.length - dg
  let (q, _) := (List.range steps).foldl (fun (qr : List ℤ × List ℤ) _ =>
      let (q, r) := qr
      let d := r.length - 1
      if d < dg then (q, r) else
      let c := r.getD d 0
      let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
      (zadd q (List.replicate (d - dg) 0 ++ [c]),
       ztrim ((List.range d).map fun i => r.getD i 0 - sh.getD i 0))) ([], f)
  q

end IntPoly

section ModP

variable (p : ℕ) [Fact p.Prime]

instance : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩

/-- `f mod p`. -/
def toFp (f : List ℤ) : Poly (ZMod p) := polyZ p f
/-- Coefficients `0 … p−1` of a polynomial over `𝔽_p`, as integers. -/
def ofFp (g : Poly (ZMod p)) : List ℤ :=
  ztrim ((List.range (g.natDegree + 1)).map fun i => ((g.coeff i).val : ℤ))
/-- The monic associate. -/
def fmonic (g : Poly (ZMod p)) : Poly (ZMod p) := CPolynomial.C (g.leadingCoeff)⁻¹ * g
/-- The monic gcd (CompPoly's normalized extended gcd). -/
def fgcd (a b : Poly (ZMod p)) : Poly (ZMod p) := (CPolynomial.normXgcd a b).1

/-- **F-D1.** Reduced row echelon form over `𝔽_p`, returning the pivot columns. -/
def rref (A : List (List (ZMod p))) (ncols : ℕ) : List (List (ZMod p)) × List ℕ :=
  (List.range ncols).foldl (fun (st : List (List (ZMod p)) × List ℕ) c =>
    let (M, piv) := st
    let r := piv.length
    match ((List.range M.length).filter (r ≤ ·)).find? (fun i => (M.getD i []).getD c 0 != 0) with
    | none => (M, piv)
    | some i =>
      let rowI := M.getD i []
      let inv := (rowI.getD c 0)⁻¹
      let rowN := rowI.map (inv * ·)
      let M1 := (M.set i (M.getD r [])).set r rowN
      let M2 := (List.range M1.length).map fun j =>
        if j = r then rowN else
          let rj := M1.getD j []
          let f := rj.getD c 0
          (List.range ncols).map fun k => rj.getD k 0 - f * rowN.getD k 0
      (M2, piv ++ [c])) (A, [])

/-- **F-D1.** A basis of the null space `{v : A v = 0}` (`A` with `ncols` columns). -/
def nullspace (A : List (List (ZMod p))) (ncols : ℕ) : List (List (ZMod p)) :=
  let (M, piv) := rref p A ncols
  ((List.range ncols).filter (fun j => !piv.contains j)).map fun j =>
    (List.range ncols).map fun k =>
      if k = j then 1 else
      match piv.idxOf? k with
      | some i => -((M.getD i []).getD j 0)
      | none => 0

/-- **F-D1.** Berlekamp's matrix `Q − I` transposed: column `i` holds `X^{ip} mod f − Xⁱ`. -/
def berlekampAt (f : Poly (ZMod p)) : List (List (ZMod p)) :=
  let n := f.natDegree
  let xp := powMod p f CPolynomial.X p
  let rows := (List.range n).map fun i =>
    let q := (List.range i).foldl (fun acc _ => (acc * xp) % f) (1 % f)
    (List.range n).map fun j => q.coeff j - (if i = j then 1 else 0)
  (List.range n).map fun j => (List.range n).map fun i => (rows.getD i []).getD j 0

/-- **F-D1. Berlekamp's factorization** of a monic squarefree `f` over `𝔽_p` into monic
irreducibles: split by `gcd(g, v − s)` over the null-space basis `v` and `s ∈ 𝔽_p`, until the
number of factors is the null space's dimension. Deterministic. -/
def berlekamp (f : Poly (ZMod p)) : List (Poly (ZMod p)) :=
  let n := f.natDegree
  if n ≤ 1 then [fmonic p f] else
  let basis := (nullspace p (berlekampAt p f) n).map fun v =>
    ((List.range n).map fun i => CPolynomial.C (v.getD i 0) * CPolynomial.X ^ i).sum
  let r := basis.length
  basis.foldl (fun facs v =>
    (List.range p).foldl (fun facs s =>
      if r ≤ facs.length then facs else
      facs.flatMap fun g =>
        if g.natDegree ≤ 1 then [g] else
        let h := fgcd p g (v - CPolynomial.C (s : ZMod p))
        if 0 < h.natDegree && h.natDegree < g.natDegree then [h, fmonic p (g / h)] else [g])
      facs) [fmonic p f]

/-- **F-D2. Rabin witnesses** for a monic irreducible `g` of degree `d` over `𝔽_p`: for each prime
`r ∣ d` (deduplicated, in `primeFactorsList` order), the Bézout pair of
`X^(p^(d/r)) − X mod g` and `g`, as integer lists (ADR 0025's `IrrCert.rabin` format). -/
def rabinWit (g : Poly (ZMod p)) : List (List ℤ × List ℤ) :=
  let d := g.natDegree
  d.primeFactorsList.dedup.map fun r =>
    let w := frob p g (d / r) - CPolynomial.X % g
    let (_, s, t) := CPolynomial.normXgcd w g
    (ofFp p s, ofFp p t)

/-- **F-D2.** The certified factorization of `f mod p` (ADR 0033's `ModFac`). -/
def modFacOf (f : List ℤ) : ModFac :=
  let gs := berlekamp p (toFp p f)
  ⟨p, gs.map (ofFp p), gs.map (rabinWit p)⟩

/-- **F-D3.** One linear Hensel step `p^j → p^(j+1)` for `f ≡ g·h` (all monic over `ℤ`), with
`s·h + t·g ≡ 1 (mod p)`. -/
def henselStep (j : ℕ) (f g h : List ℤ) (s t : Poly (ZMod p)) : List ℤ × List ℤ :=
  let pj : ℤ := (p : ℤ) ^ j
  let e := toFp p (zdivN pj (zsub f (zmul g h)))
  let gb := toFp p g
  let hb := toFp p h
  let es := e * s
  let σ := es % gb
  let q := es / gb
  let τ := e * t + q * hb
  (zadd g (zscale pj (ofFp p σ)), zadd h (zscale pj (ofFp p τ)))

/-- **F-D3.** Two-factor lift to `p^k`. -/
def hensel2 (k : ℕ) (f : List ℤ) (g h : Poly (ZMod p)) : List ℤ × List ℤ :=
  let (_, s, t) := CPolynomial.normXgcd h g
  (List.range k).foldl (fun gh j => if j = 0 then gh else henselStep p j f gh.1 gh.2 s t)
    (ofFp p g, ofFp p h)

/-- **F-D3. Multi-factor Hensel lifting** of a factorization of `f mod p` into pairwise coprime
monic factors, to `p^k` (balanced splitting; `fuel` = the number of factors). -/
def henselAll (k : ℕ) : ℕ → List ℤ → List (Poly (ZMod p)) → List (List ℤ)
  | 0, _, _ => []
  | _, _, [] => []
  | _, f, [_] => [f]
  | fuel + 1, f, gs =>
    let m := gs.length / 2
    let (F1, F2) := hensel2 p k f (gs.take m).prod (gs.drop m).prod
    henselAll k fuel F1 (gs.take m) ++ henselAll k fuel F2 (gs.drop m)

end ModP

/-- **F-D4.** The least `n ≥ start` with `P n` among the next `fuel` naturals (lazy: stops at the
first hit; `List.range` would build the whole range). -/
def findNat (P : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, n => if P n then some n else findNat P fuel (n + 1)

/-- **F-D4.** The precision: the least `k ≥ 1` with `4 c² ‖f‖² < p^(2k)`, `c = C(n/2, n/4)`:
ADR 0033's `checkLift` bound (Mignotte's bound through the Mahler measure,
`Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`; GCL p. 237 refers to Mignotte for it). -/
def precision (p n : ℕ) (fz : List ℤ) : ℕ :=
  let c := Nat.choose (n / 2) (n / 4)
  let normSq : ℕ := (fz.map fun a => a.natAbs ^ 2).sum
  (findNat (fun k => 4 * c ^ 2 * normSq < (p ^ k) ^ 2) (4 * c ^ 2 * normSq + 2) 1).getD 1

/-- **F-D4.** A good prime: the least prime `p` with `f mod p` squarefree (degree kept: `f` is
monic), searched up to `2·|Res(f, f′)| + 3` (Bertrand: a prime above `|Res|` exists there). -/
def goodPrime (fz : List ℤ) : ℕ :=
  let fq : PQ := ((List.range fz.length).map fun i =>
    CPolynomial.C ((fz.getD i 0 : ℤ) : ℚ) * CPolynomial.X ^ i).sum
  let B := (Risch.Poly.resultant fq (CPolynomial.derivative fq)).num.natAbs
  (findNat (fun q =>
    if h : q.Prime then
      haveI : Fact q.Prime := ⟨h⟩
      let fb := toFp q fz
      fb.natDegree == fz.length - 1 && (fgcd q fb (CPolynomial.derivative fb)).natDegree == 0
    else false) (2 * B + 4) 0).getD 2

/-- **F-D4.** The scale `D`: the lcm of the coefficients' denominators (so `scaled m D` is
integral: `mᵢ·D^(n−i)` with `n − i ≥ 1` for `i < n`, and `mₙ = 1`). -/
def scaleD (m : PQ) : ℕ :=
  (List.range (m.natDegree + 1)).foldl (fun a i => Nat.lcm a (m.coeff i).den) 1

/-- **F-D5.** The certificate at a given prime `p`. The pattern factorization lists the Hensel
lifts themselves as its factors (they reduce to Berlekamp's factors mod `p`, so the Rabin
witnesses stand), as ADR 0033's `checkLift_of` expects (review L-3). -/
def zcertAt (m : PQ) (p : ℕ) [Fact p.Prime] : ZCert :=
  let fz := (scaled m (scaleD m)).map (·.num)
  let mf := modFacOf p fz
  let k := precision p m.natDegree fz
  let gs := mf.facs.map (toFp p)
  let ls := henselAll p k gs.length fz gs
  ⟨scaleD m, [⟨p, ls, mf.rabin⟩], k, ls⟩

/-- **F-D5. The `ZCert` producer** (computable): scale, a good prime, Berlekamp with Rabin
witnesses, the Mignotte precision, multi-factor Hensel lifts. -/
def zcertOf (m : PQ) : ZCert :=
  if h : (goodPrime ((scaled m (scaleD m)).map (·.num))).Prime then
    haveI := Fact.mk h
    zcertAt m (goodPrime ((scaled m (scaleD m)).map (·.num)))
  else ⟨scaleD m, [], 1, []⟩

/-- **F-D6. Zassenhaus recombination** over `ℤ` for a monic squarefree `fz`: from the lifts at
`N = p^k`, the subsets `S` of the remaining lifts with `deg ≤ deg(f_cur)/2`, smallest first; a
candidate that divides is a true factor. -/
def recombine (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) : List (List ℤ) :=
  let ls := lifts.map (polyZ N)
  let idx := List.range lifts.length
  let step (st : List ℤ × List ℕ × List (List ℤ)) : List ℤ × List ℕ × List (List ℤ) :=
    let (f, rem, out) := st
    let df := f.length - 1
    let cands := (rem.sublists.filter fun S => !S.isEmpty && S.length < rem.length).filter fun S =>
      2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ df
    let sorted := cands.mergeSort fun a b => a.length ≤ b.length
    match sorted.find? (fun S => (remMonic f (candidate N ls S)).all (· == 0)) with
    | none => (f, rem, out)
    | some S =>
      let G := candidate N ls S
      (zquotMonic f G, rem.filter (fun j => !S.contains j), out ++ [G])
  let (f, _, out) := (List.range lifts.length).foldl (fun st _ => step st) (fz, idx, [])
  out ++ [f]

/-! ### F-D6 lazily (ADR 0060 §11as, signed off 2026-12-06; proofs in `Risch.Fac.RecombineLazy`) -/

/-- The sublists of `l` with `lo ≤ length ≤ hi`, in `List.sublists` order. -/
def subsBetween (lo hi : ℕ) : List ℕ → List (List ℕ)
  | [] => if lo = 0 then [[]] else []
  | a :: l => (subsBetween (lo - 1) hi l).flatMap fun x =>
      (if lo ≤ x.length ∧ x.length ≤ hi then [x] else []) ++
      (if lo ≤ x.length + 1 ∧ x.length + 1 ≤ hi then [a :: x] else [])

/-- **The pre-test** (cheap: one product of constants mod `N`): when every lift of `S` is monic, the candidate's
constant term `symRep N (Π L_j(0))` must divide `f(0)`. -/
def preOK (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) (f : List ℤ) (S : List ℕ) : Bool :=
  !(S.all fun j => (ls.getD j 0).leadingCoeff == 1) ||
    decide (symRep N ((S.map fun j => (ls.getD j 0).coeff 0).prod) ∣ f.getD 0 0)

/-- **`recombine`'s step, lazily**: the candidates size by size in `sublists` order (`subsBetween s s`), the size
and degree filters, the pre-test, then the divisibility test; the first hit. Equal to `rstep` (`rstepL_eq`). -/
def rstepL (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N)))
    (st : List ℤ × List ℕ × List (List ℤ)) : List ℤ × List ℕ × List (List ℤ) :=
  let (f, rem, out) := st
  let df := f.length - 1
  let ok (S : List ℕ) : Bool := (!S.isEmpty && S.length < rem.length) &&
    decide (2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ df)
  match (List.range rem.length).findSome? (fun s => (subsBetween s s rem).find? fun S =>
      ok S && preOK N ls f S && (remMonic f (candidate N ls S)).all (· == 0)) with
  | none => (f, rem, out)
  | some S =>
    let G := candidate N ls S
    (zquotMonic f G, rem.filter (fun j => !S.contains j), out ++ [G])

/-- The state after `k` steps, stopping early at a fixed point (a step that finds nothing). -/
def goL (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) :
    ℕ → List ℤ × List ℕ × List (List ℤ) → List ℤ × List ℕ × List (List ℤ)
  | 0, st => st
  | k + 1, st => let st' := rstepL N ls st; if st' = st then st else goL N ls k st'

/-- **F-D6, lazily** (§11as): `recombine` with `rstepL` and the early stop. -/
def recombineL (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) : List (List ℤ) :=
  let st := goL N (lifts.map (polyZ N)) lifts.length (fz, List.range lifts.length, [])
  st.2.2 ++ [st.1]

/-- **F-D6.** Unscale an integer factor: `G(Dz)/D^(deg G)`. -/
def unscale (D : ℕ) (G : List ℤ) : PQ :=
  let d := G.length - 1
  ((List.range (d + 1)).map fun i =>
    CPolynomial.C (((G.getD i 0 : ℤ) : ℚ) * (D : ℚ) ^ i / (D : ℚ) ^ d) * CPolynomial.X ^ i).sum

/-- **F-D6.** The factors at a given prime `p` and precision `k` (`1 < p^k`). Runs `recombineL`, proved equal to
`recombine` (`recombineL_eq`; ADR 0060 §11as). -/
def factorAt (m : PQ) (p : ℕ) [Fact p.Prime] (k : ℕ) [Fact (1 < p ^ k)] : List PQ :=
  let fz := (scaled m (scaleD m)).map (·.num)
  let gs := berlekamp p (toFp p fz)
  (recombineL (p ^ k) fz (henselAll p k gs.length fz gs)).map (unscale (scaleD m))

/-- **F-D6.** The monic irreducible factors over `ℚ` of a monic squarefree `m` (scaled to `ℤ`,
recombined, unscaled). -/
def factorSqf (m : PQ) : List PQ :=
  if m.natDegree ≤ 1 then [m] else
  let fz := (scaled m (scaleD m)).map (·.num)
  if h : (goodPrime fz).Prime then
    haveI := Fact.mk h
    if hN : 1 < goodPrime fz ^ precision (goodPrime fz) m.natDegree fz then
      haveI := Fact.mk hN
      factorAt m (goodPrime fz) (precision (goodPrime fz) m.natDegree fz)
    else [m]
  else [m]

/-- **F-D7. Factorization over `ℚ`:** `g ≠ 0` ↦ the monic irreducible factors with their
multiplicities (Yun, then `factorSqf` on each squarefree part); `[]` for `g = 0`. -/
def factorQ (g : PQ) : List (PQ × ℕ) :=
  if g = 0 then [] else
  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>
    if ae.1.natDegree = 0 then [] else (factorSqf ae.1).map fun q => (q, ae.2)

/-- `lc · Π qᵉ`. -/
def expandF (c : ℚ) (l : List (PQ × ℕ)) : PQ := CPolynomial.C c * (l.map fun qe => qe.1 ^ qe.2).prod

end Risch.AlgC
