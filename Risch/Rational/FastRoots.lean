import Risch.Rational.RationalRoots

/-!
# Fast rational roots: the complete method (ADR 0007, option 2)

`Poly.fastRationalRoots R` is `O2.roots R` (signed off 2026-11-08; `v1.1`). It lists the rational
roots of `R ∈ ℚ[z]`:
1. `F` = the primitive integer polynomial of the squarefree part of `R` (`primIntCoeffs`); the
   root `0` is split off (`stripZ`), leaving `F₁` with `F₁(0) ≠ 0`;
2. the monic transform `G(y) = ℓ^(d−1)·F₁(y/ℓ)`, `ℓ = lc F₁` (`monicT`), whose rational roots
   are integers;
3. an integer Bézout witness `u·G + v·G′ = D`, checked by multiplication (`bezoutZ`), and a prime
   `p ∤ D` (`goodPrime`), so every root of `G` mod `p` is simple;
4. Newton (Hensel) lifting of each root mod `p` past `2·|G(0)|` (`henselLift`), and the
   symmetric residue (`symRes`), divided by `ℓ`;
5. only candidates with `R(r) = 0` (exact evaluation) are kept, without duplicates.

If the Bézout check fails, the body falls back to the complete divisor search `rationalRoots`.

**Proved:** every listed number is a root (`mem_fastRationalRoots`), there are no duplicates
(`nodup_fastRationalRoots`), and the list is **complete**: every rational root of a nonzero `R`
is listed (`mem_fastRationalRoots_of_eval_eq_zero`, `Risch/Rational/HenselRoots.lean`).

The earlier `p`-adic finder's helpers (`candidatesModP`, `ratRecon`; task 8b, cheap version)
are kept, with their tests in `Test/FastRoots.lean`, but `fastRationalRoots` no longer uses them.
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

/-! ## The complete method (ADR 0007, option 2; signed off 2026-11-08) -/

namespace O2

open CompPoly CPolynomial

/-- `F(x)` over `ℤ` by Horner's rule (coefficients from degree 0). -/
def evalZ (F : List ℤ) (x : ℤ) : ℤ := F.foldr (fun c acc => c + x * acc) 0

/-- Remove the factor `z`: drop the zero coefficients of lowest degree. -/
def stripZ (F : List ℤ) : List ℤ := F.dropWhile (· == 0)

/-- Monic transform: `G(y) = ℓ^(d−1)·F(y/ℓ)`, coefficients `f_i·ℓ^(d−1−i)` (`i < d`) and `1`. -/
def monicT (F : List ℤ) : List ℤ :=
  let d := F.length - 1
  let ℓ := F.getLastD 0
  F.zipIdx.map fun (c, i) => if i = d then 1 else c * ℓ ^ (d - 1 - i)

/-- An integer coefficient list as a polynomial over `ℚ`. -/
def ofIntList (F : List ℤ) : Poly ℚ :=
  (F.zipIdx.map fun (c, i) => C (c : ℚ) * X ^ i).sum

/-- The least common multiple of the denominators of the coefficients. -/
def denLcm (P : Poly ℚ) : ℕ :=
  ((List.range (P.natDegree + 1)).map fun i => (P.coeff i).den).foldl Nat.lcm 1

/-- `L·P` as an integer coefficient list, for `L` a common denominator. -/
def scaleInt (L : ℕ) (P : Poly ℚ) : List ℤ :=
  (List.range (P.natDegree + 1)).map fun i => ((L : ℚ) * P.coeff i).num

/-- **Integer Bézout witness** for `G`, `G′`: `(u, v, D)` with `u·G + v·G′ = D`, checked by
multiplication over `ℚ` (the result is `none` when the check fails or `D = 0`). -/
def bezoutZ (G : List ℤ) : Option (List ℤ × List ℤ × ℕ) :=
  let Gq := ofIntList G
  let ab := bezout Gq (derivative Gq)
  let L := Nat.lcm (denLcm ab.1) (denLcm ab.2)
  let u := scaleInt L ab.1
  let v := scaleInt L ab.2
  if L ≠ 0 ∧ ofIntList u * Gq + ofIntList v * derivative Gq == C (L : ℚ) then some (u, v, L)
  else none

/-- Trial-division primality (for the small primes the search visits). -/
def isPrimeTD (k : ℕ) : Bool := 2 ≤ k && (List.range k).all fun d => d < 2 || k % d != 0

/-- The first prime `p ≥ k` with `p ∤ D`, trying at most `fuel` numbers; fallback
`minFac (D + 1)`, a prime not dividing `D` (for `D ≥ 1`). -/
def goodPrime (D : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => Nat.minFac (D + 1)
  | fuel + 1, k => if isPrimeTD k && D % k != 0 then k else goodPrime D fuel (k + 1)

/-- The symmetric residue of `r` mod `m`: the `y ≡ r (mod m)` with `−m/2 < y ≤ m/2`. -/
def symRes (r m : ℤ) : ℤ := let s := r % m; if m < 2 * s then s - m else s

/-- The candidates from the lifting, for `F₁` with `F₁(0) ≠ 0` and `deg F₁ ≥ 1`. -/
def liftCands (F₁ : List ℤ) : Option (List ℚ) :=
  let G := monicT F₁
  let ℓ := F₁.getLastD 0
  match bezoutZ G with
  | none => none
  | some (_, _, D) =>
    let p := goodPrime D 10000 2
    let G' := derivZ G
    let B := (evalZ G 0).natAbs
    let bound : ℤ := 2 * B
    let fuel := Nat.log 2 (2 * B) + 2
    some <| ((List.range p).filter fun x => evalModZ G x p == 0).map fun x =>
      let (r, m) := henselLift G G' bound fuel x p
      ((symRes r m : ℤ) : ℚ) / ℓ

/-- **The proposed body of `fastRationalRoots`** (`O2-D`). -/
def roots (R : Poly ℚ) : List ℚ :=
  let F := primIntCoeffs R
  if F.length ≤ 1 then []
  else
    let F₁ := stripZ F
    let zero : List ℚ := if F₁.length < F.length then [0] else []
    let rest : List ℚ :=
      if F₁.length ≤ 1 then []
      else (liftCands F₁).getD (rationalRoots (ofIntList F₁))
    ((zero ++ rest).filter fun r => R.eval r == 0).dedup

end O2

/-- **Fast rational roots**: the rational roots of `R`, each checked by exact evaluation, without
duplicates; complete for `R ≠ 0` (`mem_fastRationalRoots_of_eval_eq_zero`). -/
def fastRationalRoots (R : Poly ℚ) : List ℚ :=
  O2.roots R

/-- Every listed number is a root of `R`. -/
lemma mem_fastRationalRoots {R : Poly ℚ} {r : ℚ} (h : r ∈ fastRationalRoots R) :
    (toPoly R).eval r = 0 := by
  unfold fastRationalRoots O2.roots at h
  dsimp only at h
  split at h
  · simp at h
  · rw [List.mem_dedup, List.mem_filter, beq_iff_eq, eval_toPoly] at h
    exact h.2

/-- No duplicates. -/
lemma nodup_fastRationalRoots (R : Poly ℚ) : (fastRationalRoots R).Nodup := by
  unfold fastRationalRoots O2.roots
  dsimp only
  split
  · exact List.nodup_nil
  · exact List.nodup_dedup _

end Risch.Poly
