import Risch.Rational.RationalRoots

/-!
# A fast rational-root finder (task 8b, cheap version)

`Poly.fastRationalRoots R` lists rational roots of `R ∈ ℚ[z]` by a `p`-adic
method:
1. `F` = the primitive integer polynomial of the squarefree part of `R`
   (`sqfPart`, `contentScale`);
2. a small prime `p` not dividing `lc(F)` at which every root of `F` mod `p`
   is simple, and those roots by brute force;
3. Newton (Hensel) lifting of each root to a modulus `m > 2·N·Dₙ`
   (`N` = the largest coefficient of `F`, `Dₙ = |lc F|`), and rational
   reconstruction `a/b` with `|a| ≤ N`, `0 < b ≤ Dₙ`;
4. only candidates with `R(a/b) = 0` (exact evaluation) are kept,
   without duplicates.

The method is **unverified**: nothing is proved about which roots it finds.
Only two facts are proved and used: every listed number is a root
(`mem_fastRationalRoots`), and there are no duplicates
(`nodup_fastRationalRoots`). The integrator uses the result only to deflate
`R`; when a nonconstant factor remains, it falls back to the proved-complete
search `rationalRoots` on that factor (`integrateRational`), and every
`integral` answer is still checked by `checkIntegral`.

Every rational root `a/b` (lowest terms) of the primitive `F` has `a ∣ F₀`,
`b ∣ lc(F)`, so the reconstruction bounds hold, and a simple root mod `p`
lifts uniquely; this is why the method finds all rational roots when a
suitable prime exists, but that argument is not formalized.
-/

namespace Risch.Poly

open CompPoly CPolynomial

/-- `F(x) mod m` by Horner's rule; `F` lists coefficients from degree 0. -/
def evalModZ (F : List ℤ) (x m : ℤ) : ℤ :=
  F.foldr (fun c acc => (c + x * acc) % m) 0

/-- The coefficients of `F′`. -/
def derivZ (F : List ℤ) : List ℤ :=
  (F.drop 1).zipIdx.map fun (c, i) => ((i : ℤ) + 1) * c

/-- An inverse of `a` modulo `m` (meaningful when `gcd(a, m) = 1`). -/
def invModZ (a m : ℤ) : ℤ := Int.gcdA a m % m

/-- Newton lifting of a simple root `r` of `F` mod `m` until the modulus
exceeds `bound` (at most `fuel` squarings). -/
def henselLift (F F' : List ℤ) (bound : ℤ) : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, r, m => (r, m)
  | fuel + 1, r, m =>
    if bound < m then (r, m)
    else
      let m2 := m * m
      let r' := (r - evalModZ F r m2 * invModZ (evalModZ F' r m2) m2) % m2
      henselLift F F' bound fuel r' m2

/-- Rational reconstruction: `a/b` with `a ≡ b·r (mod m)`, `|a| ≤ N`, by the
half-extended Euclidean algorithm. -/
def ratRecon (N : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℚ
  | 0, _, _, _, _ => 0
  | fuel + 1, r0, r1, s0, s1 =>
    if r1.natAbs ≤ N.natAbs then (r1 : ℚ) / s1
    else
      let q := r0 / r1
      ratRecon N fuel r1 (r0 - q * r1) s1 (s0 - q * s1)

/-- The primes below `n` (trial division; `n` is small). -/
def smallPrimes (n : ℕ) : List ℕ :=
  (List.range n).filter fun k => 2 ≤ k && (List.range k).all fun d => d < 2 || k % d != 0

/-- The primitive integer coefficients of the squarefree part of `R`. -/
def primIntCoeffs (R : Poly ℚ) : List ℤ :=
  let S := sqfPart R
  let c := contentScale S
  (List.range (S.natDegree + 1)).map fun i => (c * S.coeff i).num

/-- Candidate rational roots of the integer polynomial `F` from one prime:
`none` if the prime is unsuitable (divides `lc F`, or a root mod `p` is not
simple). -/
def candidatesModP (F : List ℤ) (p : ℕ) : Option (List ℚ) :=
  let F' := derivZ F
  let lc := F.getLastD 0
  if lc % p == 0 then none
  else
    let roots := (List.range p).filter fun x => evalModZ F x p == 0
    if roots.any (fun x => evalModZ F' x p == 0) then none
    else
      let N := F.foldl (fun acc c => max acc c.natAbs) 0
      let bound : ℤ := 2 * N * lc.natAbs
      some <| roots.map fun x =>
        let (r, m) := henselLift F F' bound 64 x p
        let r := r % m
        let q := ratRecon N (2 * (Nat.log 2 m.natAbs + 2)) m r 0 1
        q

/-- **Fast rational roots** (unverified search, verified output): rational
roots of `R`, each checked by exact evaluation, without duplicates. -/
def fastRationalRoots (R : Poly ℚ) : List ℚ :=
  let F := primIntCoeffs R
  if F.length ≤ 1 then []
  else
    let cands := ((smallPrimes 2000).findSome? (candidatesModP F)).getD []
    (cands.filter fun r => R.eval r == 0).dedup

/-- Every listed number is a root of `R`. -/
lemma mem_fastRationalRoots {R : Poly ℚ} {r : ℚ} (h : r ∈ fastRationalRoots R) :
    (toPoly R).eval r = 0 := by
  unfold fastRationalRoots at h
  dsimp only at h
  split_ifs at h with hF
  · simp at h
  · rw [List.mem_dedup, List.mem_filter, beq_iff_eq, eval_toPoly] at h
    exact h.2

/-- No duplicates. -/
lemma nodup_fastRationalRoots (R : Poly ℚ) : (fastRationalRoots R).Nodup := by
  unfold fastRationalRoots
  dsimp only
  split_ifs
  · exact List.nodup_nil
  · exact List.nodup_dedup _

end Risch.Poly
