import Risch.FF.Field
import Risch.NatFindImpl

/-!
# ADR 0051 route A (A2): definitions A2-D1–D6

The certificate language and its checker, the acceptance `okCanon`, the untrusted fast path, the
enumerations and the search `findFirst`. Signed off with `Risch/FF/Canon.lean` (the lead,
2026-12-08, Q6); moved here unchanged so the proofs can sit between the definitions and the
statements.
-/

set_option autoImplicit false

namespace Risch.FF

open SP MvPolynomial

/-! ## A2-D1–D2: the coprimality certificate and its checker -/

/-- **A2-D1.** A certificate that a list of polynomials is coprime (every common divisor is a
unit).
* `unit i`: `L[i]` is `1` or `-1`.
* `ints`: every element is an integer constant, and their integer gcd is `1`.
* `lvl v s sub`: the combination `r = Σ sᵢ·Lᵢ` is nonzero and free of `x_v`, and `sub` certifies
  the list `coeffsV v L` (each `Lᵢ` of level `v` replaced by its coefficients in `x_v`, the others
  kept whole). A common divisor divides `r`, so is free of `x_v`, so divides every coefficient.
  (No bound on the `Lᵢ`'s levels: an element of another level is kept whole; the lead, Q4.) -/
inductive CopCert where
  | unit (i : ℕ)
  | ints
  | lvl (v : ℕ) (s : List SP) (sub : CopCert)
  deriving Inhabited

namespace CopCert

/-- Each element of level `v` replaced by its coefficients in `x_v`; the others kept. -/
def coeffsV (v : ℕ) (L : List SP) : List SP :=
  L.flatMap fun x => if x.lvl = (v : ℤ) then (terms v x).map (·.2) else [x]

/-- `x` is the constant `1` or `-1`. -/
def isUnitSP : SP → Bool
  | c 1 => true
  | c (-1) => true
  | _ => false

/-- The integer of a constant (`0` for a non-constant; only read after the level check). -/
def intOf : SP → ℤ
  | c a => a
  | p _ _ => 0

/-- `Σ sᵢ·Lᵢ` (`SP.mul`, `SP.add`; lists of equal length are checked by the caller). -/
def comb (s L : List SP) : SP := (List.zipWith mul s L).foldl add (c 0)

/-- **A2-D2. The checker**, with the variable bound `b` (`k + 1` for `FQ k`). Structural in the
certificate. The cofactors must be well-formed and bounded, so `comb s L` is well-formed
(P-S5) and its zero test is complete (P-S6). -/
def check (b : ℕ) : CopCert → List SP → Bool
  | unit i, L => match L[i]? with
    | some x => isUnitSP x
    | none => false
  | ints, L =>
    L.all (fun x => decide (x.lvl < 0)) &&
      (L.foldl (fun g x => Nat.gcd g (intOf x).natAbs) 0 == 1)
  | lvl v s sub, L =>
    s.length == L.length &&
      s.all (fun y => wfB y && bdB b y) &&
      (let r := comb s L; !r.isZero && decide (r.lvl < (v : ℤ))) &&
      check b sub (coeffsV v L)

end CopCert

/-! ## A2-D4: the acceptance -/

/-- **A2-D4. `okCanon x n d cert`:** `n / d` is the reduced form of `x`'s class, decided.
* `n`, `d` pass `accept`'s checks (`wfB`, `bdB (k + 1)`);
* `d ≠ 0` and its leading integer coefficient is positive (`lint`, the sign normalization);
* `n · x.d − x.n · d` is zero (the same class; complete by P-S6);
* `cert` certifies `[n, d]` coprime. -/
def okCanon {k : ℕ} (x : FQpair k) (n d : SP) (cert : CopCert) : Bool :=
  wfB n && bdB (k + 1) n && wfB d && bdB (k + 1) d && !d.isZero && decide (0 < lint d) &&
    (sub (mul n x.d.val) (mul x.n.val d)).isZero && CopCert.check (k + 1) cert [n, d]

theorem okCanon_parts {k : ℕ} {x : FQpair k} {n d : SP} {cert : CopCert}
    (h : okCanon x n d cert = true) :
    wfB n = true ∧ bdB (k + 1) n = true ∧ wfB d = true ∧ bdB (k + 1) d = true ∧
      d.isZero = false ∧ 0 < lint d ∧ (sub (mul n x.d.val) (mul x.n.val d)).isZero = true ∧
      CopCert.check (k + 1) cert [n, d] = true := by
  simp only [okCanon, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The pair an accepted `(n, d)` stands for. -/
def ofOk {k : ℕ} (x : FQpair k) (n d : SP) (cert : CopCert) (h : okCanon x n d cert = true) :
    FQpair k :=
  have hp := okCanon_parts h
  ⟨⟨n, wfB_sound hp.1, bdB_sound hp.2.1⟩, ⟨d, wfB_sound hp.2.2.1, bdB_sound hp.2.2.2.1⟩,
    hp.2.2.2.2.1⟩

/-! ## A2-D5: the fast path (untrusted) -/

namespace CanonFast

mutual
/-- The number of nodes (for the fuel). -/
def size : SP → ℕ
  | c _ => 1
  | p _ ts => sizeT ts + 1
def sizeT : List (ℕ × SP) → ℕ
  | [] => 0
  | (_, a) :: ts => size a + sizeT ts + 1
end

mutual
/-- The integer content (gcd of the integer coefficients). -/
def icont : SP → ℕ
  | c a => a.natAbs
  | p _ ts => icontT ts
def icontT : List (ℕ × SP) → ℕ
  | [] => 0
  | (_, a) :: ts => Nat.gcd (icont a) (icontT ts)
end

/-- The producer's fuel, from the input's size (not the fixed `SP.fuel` alone). -/
def fuelFor (n d : SP) : ℕ := max SP.fuel (4 * (size n + size d))

/-- Pseudo-division in `x_v`: `(m, q, r)` with `m·a = q·b + r`. -/
def pdiv (f v : ℕ) (a b : SP) : SP × SP × SP :=
  let db := deg v b
  let lb := lc v b
  let rec go : ℕ → SP → SP → SP → SP × SP × SP
    | 0, m, q, r => (m, q, r)
    | g + 1, m, q, r =>
      if r.isZero || decide (r.lvl < (v : ℤ)) then (m, q, r)
      else
        let dr := deg v r
        if dr < db then (m, q, r)
        else
          let t := monoMul v (dr - db) (lc v r)
          go g (mul lb m) (add (mul lb q) t) (sub (mul lb r) (mul t b))
  go (min f (deg v a + 2)) one (c 0) a

/-- `x` is nonzero, of level `v` and of positive degree in `x_v`. -/
def degPos (v : ℕ) (x : SP) : Bool := !x.isZero && x.lvl == (v : ℤ) && decide (0 < deg v x)

/-- Divide a combination and its cofactors by their common integer content (exact). -/
def shrink (f : ℕ) (x : SP × List SP) : SP × List SP :=
  let g := x.2.foldl (fun g y => Nat.gcd g (icont y)) (icont x.1)
  if g ≤ 1 then x
  else
    let dv := fun (y : SP) => (divExact f y (c g)).getD y
    (dv x.1, x.2.map dv)

/-- Extended pseudo-remainder sequence on two combinations `(value, cofactors)`: a combination
free of `x_v` (nonzero) if one is reached. -/
def extPair (f v : ℕ) : ℕ → (SP × List SP) → (SP × List SP) → (SP × List SP)
  | 0, a, _ => a
  | g + 1, a, b =>
    if b.1.isZero then a
    else if a.1.isZero then b
    else if !degPos v b.1 then b
    else if !degPos v a.1 then a
    else
      let (a, b) := if deg v a.1 < deg v b.1 then (b, a) else (a, b)
      let (m, q, r) := pdiv f v a.1 b.1
      let rc := List.zipWith (fun x y => sub (mul m x) (mul q y)) a.2 b.2
      extPair f v g b (shrink f (r, rc))

/-- The `i`-th unit vector of length `n`. -/
def unitVec (n i : ℕ) : List SP := (List.range n).map fun j => if j = i then one else c 0

/-- The certificate producer: recursive in the top level. -/
def produce (f : ℕ) : ℕ → List SP → Option CopCert
  | 0, _ => none
  | g + 1, L =>
    match L.findIdx? CopCert.isUnitSP with
    | some i => some (.unit i)
    | none =>
      if L.all (fun x => decide (x.lvl < 0)) then some .ints
      else
        let v := (L.foldl (fun (m : ℤ) (x : SP) => max m x.lvl) (-1)).toNat
        let n := L.length
        let acc := (List.range n).foldl (fun acc i =>
            if !acc.1.isZero && decide (acc.1.lvl < (v : ℤ)) then acc
            else extPair f v f acc (L.getD i (c 0), unitVec n i))
          ((c 0 : SP), unitVec n 0)
        if !acc.1.isZero && decide (acc.1.lvl < (v : ℤ)) then do
          let sub ← produce f g (CopCert.coeffsV v L)
          some (.lvl v acc.2 sub)
        else none

end CanonFast

open CanonFast in
/-- The fast path with explicit fuels: `gf` for the gcd, `f` for exact division and the producer
(the degenerate row "gcd fuel exhausted" runs it with `gf = 0`). -/
def canonFastF {k : ℕ} (gf f : ℕ) (x : FQpair k) : Option (SP × SP × CopCert) := do
  let g := gcd gf x.n.val x.d.val
  let n' ← divExact f x.n.val g
  let d' ← divExact f x.d.val g
  let (n', d') := if lint d' < 0 then (neg n', neg d') else (n', d')
  let cert ← produce f (k + 3) [n', d']
  pure (n', d', cert)

open CanonFast in
/-- **A2-D5. The fast path (untrusted):** divide by the untrusted gcd (exact division), make the
denominator's leading integer coefficient positive, produce a coprimality certificate; the fuel
from the input's size (`fuelFor`). Any failure gives `none`; any wrong answer is rejected by
`okCanon`. -/
def canonFast {k : ℕ} (x : FQpair k) : Option (SP × SP × CopCert) :=
  let f := fuelFor x.n.val x.d.val
  canonFastF f f x

/-! ## A2-D6: the enumerations (the fallback's candidates) -/

namespace Enum

/-- `ℕ → ℤ`, zigzag: `0, -1, 1, -2, 2, …`. -/
def decInt (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) - 1

mutual
/-- `decF f n`: the `n`-th `SP` (fuel `f > n` suffices). Even codes are constants; odd codes
`p v ts` through `Nat.unpair`. -/
def decF : ℕ → ℕ → SP
  | 0, _ => c 0
  | f + 1, n =>
    if n % 2 = 0 then c (decInt (n / 2))
    else
      let q := Nat.unpair (n / 2)
      p q.1 (decTF f q.2)
/-- The `m`-th term list: `0` is `[]`, `m + 1` is `unpair m = (⟨e, a⟩, rest)`. -/
def decTF : ℕ → ℕ → List (ℕ × SP)
  | 0, _ => []
  | f + 1, m =>
    if m = 0 then []
    else
      let q := Nat.unpair (m - 1)
      let r := Nat.unpair q.1
      (r.1, decF f r.2) :: decTF f q.2
end

/-- **A2-D6.** The `n`-th `SP`. -/
def decSP (n : ℕ) : SP := decF (n + 1) n

/-- The `m`-th list of `SP`s. -/
def decListF : ℕ → ℕ → List SP
  | 0, _ => []
  | f + 1, m =>
    if m = 0 then []
    else
      let q := Nat.unpair (m - 1)
      decSP q.1 :: decListF f q.2

/-- `decCertF f n`: the `n`-th certificate; `n % 3` chooses `unit`, `ints`, `lvl`. -/
def decCertF : ℕ → ℕ → CopCert
  | 0, _ => .ints
  | f + 1, n =>
    if n % 3 = 0 then .unit (n / 3)
    else if n % 3 = 1 then .ints
    else
      let q := Nat.unpair (n / 3)
      let r := Nat.unpair q.2
      .lvl q.1 (decListF (r.1 + 1) r.1) (decCertF f r.2)

/-- **A2-D6.** The `n`-th certificate. -/
def decCert (n : ℕ) : CopCert := decCertF (n + 1) n

/-- **A2-D6.** The `i`-th candidate `(n, d, cert)`. -/
def cand (i : ℕ) : SP × SP × CopCert :=
  let q := Nat.unpair i
  let r := Nat.unpair q.2
  (decSP q.1, decSP r.1, decCert r.2)

/-- **A2-D7's search:** the least `i` with `P i`. The definition is `Nat.find`; the proofs use
`Nat.find`'s lemmas. Its compiled code is `findFirstImpl` (`@[csimp]`, `findFirst_eq_impl`). -/
def findFirst {P : ℕ → Prop} [DecidablePred P] (h : ∃ i, P i) : ℕ := Nat.find h

/-- The first `i ≥ j` with `P i`, as a tail-recursive loop (constant stack), with its minimality.
Why not `Nat.find`'s own code: `Nat.findX` recursed 871,356 frames deep in the interpreter on an
endless search and aborted the process (mutation M22, 2026-12-08). -/
def findFrom {P : ℕ → Prop} [DecidablePred P] (h : ∃ i, P i) (j : ℕ) (hj : ∀ i < j, ¬ P i) :
    {i // P i ∧ ∀ i' < i, ¬ P i'} :=
  if hp : P j then ⟨j, hp, hj⟩
  else findFrom h (j + 1) (fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hj i hi
    · exact hp)
termination_by Nat.find h - j
decreasing_by
  have : j < Nat.find h := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with hl | he
    · exact hj _ hl (Nat.find_spec h)
    · exact hp (he ▸ Nat.find_spec h)
  omega

/-- `findFirst`'s compiled implementation. -/
def findFirstImpl {P : ℕ → Prop} [DecidablePred P] (h : ∃ i, P i) : ℕ :=
  (findFrom h 0 (fun _ hi => absurd hi (Nat.not_lt_zero _))).1

/-- The loop computes `Nat.find`: so the compiler may run `findFirstImpl` for `findFirst`. -/
@[csimp] theorem findFirst_eq_impl : @findFirst = @findFirstImpl := by
  funext P _ h
  show Nat.find h = (findFrom h 0 _).1
  have r := (findFrom h 0 (fun _ hi => absurd hi (Nat.not_lt_zero _))).2
  exact (Nat.find_eq_iff h).2 ⟨r.1, r.2⟩

/-! ## Encoders: right inverses of the enumerations (A2-S3a) -/

/-- The zigzag code of an integer. -/
def encInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z - 1).toNat + 1

theorem decInt_encInt (z : ℤ) : decInt (encInt z) = z := by
  unfold decInt encInt
  split_ifs with h1 h2 h2 <;> omega

mutual
def encSP : SP → ℕ
  | c a => 2 * encInt a
  | p v ts => 2 * Nat.pair v (encT ts) + 1
def encT : List (ℕ × SP) → ℕ
  | [] => 0
  | (e, a) :: ts => Nat.pair (Nat.pair e (encSP a)) (encT ts) + 1
end

mutual
theorem decF_encSP : ∀ (x : SP) (f : ℕ), encSP x < f → decF f (encSP x) = x
  | c a, f + 1, _ => by
    simp only [decF, encSP, Nat.mul_mod_right, ite_true]
    rw [Nat.mul_div_cancel_left _ (by norm_num), decInt_encInt]
  | p v ts, f + 1, h => by
    simp only [encSP] at h ⊢
    have hm : (2 * Nat.pair v (encT ts) + 1) % 2 = 1 := by omega
    have hd : (2 * Nat.pair v (encT ts) + 1) / 2 = Nat.pair v (encT ts) := by omega
    simp only [decF, hm, hd, Nat.unpair_pair, one_ne_zero, ite_false]
    rw [decTF_encT ts f (by have := Nat.right_le_pair v (encT ts); omega)]
theorem decTF_encT : ∀ (ts : List (ℕ × SP)) (f : ℕ), encT ts < f → decTF f (encT ts) = ts
  | [], f + 1, _ => by simp [decTF, encT]
  | (e, a) :: ts, f + 1, h => by
    simp only [encT] at h ⊢
    have h1 := Nat.left_le_pair (Nat.pair e (encSP a)) (encT ts)
    have h2 := Nat.right_le_pair (Nat.pair e (encSP a)) (encT ts)
    have h3 := Nat.right_le_pair e (encSP a)
    simp only [decTF, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.unpair_pair]
    rw [decF_encSP a f (by omega), decTF_encT ts f (by omega)]
end

theorem decSP_encSP (x : SP) : decSP (encSP x) = x := decF_encSP x _ (Nat.lt_succ_self _)

/-- The code of a list of `SP`s. -/
def encL : List SP → ℕ
  | [] => 0
  | x :: xs => Nat.pair (encSP x) (encL xs) + 1

theorem decListF_encL : ∀ (xs : List SP) (f : ℕ), encL xs < f → decListF f (encL xs) = xs
  | [], f + 1, _ => by simp [decListF, encL]
  | x :: xs, f + 1, h => by
    simp only [encL] at h ⊢
    have h2 := Nat.right_le_pair (encSP x) (encL xs)
    simp only [decListF, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.unpair_pair,
      decSP_encSP]
    rw [decListF_encL xs f (by omega)]

/-- The code of a certificate. -/
def encCert : CopCert → ℕ
  | .unit i => 3 * i
  | .ints => 1
  | .lvl v s sub => 3 * Nat.pair v (Nat.pair (encL s) (encCert sub)) + 2

theorem decCertF_encCert : ∀ (c : CopCert) (f : ℕ), encCert c < f → decCertF f (encCert c) = c
  | .unit i, f + 1, _ => by
    simp only [decCertF, encCert, Nat.mul_mod_right, ite_true]
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
  | .ints, f + 1, _ => by simp [decCertF, encCert]
  | .lvl v s sub, f + 1, h => by
    simp only [encCert] at h ⊢
    have hm : (3 * Nat.pair v (Nat.pair (encL s) (encCert sub)) + 2) % 3 = 2 := by omega
    have hd : (3 * Nat.pair v (Nat.pair (encL s) (encCert sub)) + 2) / 3 =
        Nat.pair v (Nat.pair (encL s) (encCert sub)) := by omega
    have h2 := Nat.right_le_pair v (Nat.pair (encL s) (encCert sub))
    have h3 := Nat.right_le_pair (encL s) (encCert sub)
    simp only [decCertF, hm, hd, Nat.unpair_pair, (by norm_num : (2 : ℕ) ≠ 0),
      (by norm_num : (2 : ℕ) ≠ 1), ite_false]
    rw [decListF_encL s _ (Nat.lt_succ_self _), decCertF_encCert sub f (by omega)]

theorem decCert_encCert (c : CopCert) : decCert (encCert c) = c :=
  decCertF_encCert c _ (Nat.lt_succ_self _)

/-- **A2-S3a.** Every candidate is enumerated. -/
theorem cand_surjective : Function.Surjective cand := by
  rintro ⟨n, d, c⟩
  refine ⟨Nat.pair (encSP n) (Nat.pair (encSP d) (encCert c)), ?_⟩
  simp [cand, Nat.unpair_pair, decSP_encSP, decCert_encCert]

end Enum

end Risch.FF
