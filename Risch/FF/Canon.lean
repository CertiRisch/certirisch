import Risch.FF.Field

/-!
# ADR 0051 route A (A2): a computable lawful representative of `FQ k`

**DRAFT for sign-off of the text (A2-D1–D8, A2-S1–S7); statements marked `sorry` are unproved.**

`canon x` is the reduced pair of `x`'s class: numerator and denominator coprime (certified), the
denominator's leading integer coefficient positive. It is the same for every pair of the class
(A2-S4–S6), so `repCanon := Quotient.lift canon canon_respects` is a computable representative
with `FQ.mk (repCanon x) = x` (A2-S7), without `implemented_by`.

* A2-D1–D2: the coprimality certificate `CopCert` and its checker `CopCert.check` (trusted).
* A2-D3: the sign normalization is `SP.lint` (P-D, `Risch/FF/Poly.lean`), reused.
* A2-D4: `okCanon`, the decidable acceptance (trusted).
* A2-D5: `canonFast`, the fast path (untrusted: gcd, exact division, sign, an extended
  pseudo-remainder sequence for the certificate). Nothing about it is proved or needed.
* A2-D6: the enumerations `decSP`, `decCert`, `cand` (the fallback's candidates).
* A2-D7: `canonWith fast`: `fast`'s answer if `okCanon` accepts it, else the first accepted
  candidate (`Nat.find`, compiled as a
  tail-recursive loop: `findFirst`). By A2-S6 the result does not depend on `fast`.
* A2-D8: `canon := canonWith canonFast`, `repCanon`.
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

/-- **A2-S3a (unproved).** Every candidate is enumerated. -/
theorem cand_surjective : Function.Surjective cand := by
  sorry

end Enum

open Enum

/-! ## Statements A2-S1–S4 -/

/-- **A2-S1 (unproved). Canonicity of `SP`:** well-formed bounded polynomials with the same meaning
are equal. -/
theorem SP.eq_of_denK_eq {k : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow (k + 1) x)
    (by' : varsBelow (k + 1) y) (h : denK k x = denK k y) : x = y := by
  sorry

/-- **A2-S2 (unproved). The checker is sound:** a certified list of well-formed bounded
polynomials has only units as common divisors. -/
theorem CopCert.check_sound {k : ℕ} (cert : CopCert) (L : List SP)
    (hc : CopCert.check (k + 1) cert L = true) (hL : ∀ l ∈ L, WF l ∧ varsBelow (k + 1) l)
    (g : MvPolynomial (Fin (k + 1)) ℤ) (hg : ∀ l ∈ L, g ∣ denK k l) : IsUnit g := by
  sorry

/-- **A2-S3 (unproved). Existence:** every pair has an accepted candidate. -/
theorem exists_okCanon {k : ℕ} (x : FQpair k) :
    ∃ i, okCanon x (cand i).1 (cand i).2.1 (cand i).2.2 = true := by
  sorry

/-- **A2-S4 (unproved). Uniqueness:** two accepted pairs for the same `x` are equal. -/
theorem okCanon_unique {k : ℕ} {x : FQpair k} {n d n' d' : SP} {cert cert' : CopCert}
    (h : okCanon x n d cert = true) (h' : okCanon x n' d' cert' = true) : n = n' ∧ d = d' := by
  sorry

/-! ## A2-D7–D8: `canonWith`, `canon`, `repCanon` -/

/-- The fallback search: the first accepted candidate (`Nat.find`, through `findFirst`). -/
def fallback {k : ℕ} (x : FQpair k) : FQpair k :=
  have h : okCanon x (cand (findFirst (exists_okCanon x))).1
      (cand (findFirst (exists_okCanon x))).2.1 (cand (findFirst (exists_okCanon x))).2.2 = true :=
    Nat.find_spec (exists_okCanon x)
  ofOk x _ _ _ h

/-- **A2-D7.** `fast`'s answer if `okCanon` accepts it, else the fallback search. -/
def canonWith {k : ℕ} (fast : FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) : FQpair k :=
  match fast x with
  | some t => if h : okCanon x t.1 t.2.1 t.2.2 = true then ofOk x _ _ _ h else fallback x
  | none => fallback x

/-- **A2-D8.** -/
def canon {k : ℕ} (x : FQpair k) : FQpair k := canonWith canonFast x

/-! ## Statements A2-S5–S7 -/

/-- The class check, in meaning (P-S5, P-S6). -/
theorem cls_iff {k : ℕ} (x : FQpair k) {n d : SP} (hn : WF n) (bn : varsBelow (k + 1) n)
    (hd : WF d) (bd : varsBelow (k + 1) d) :
    (sub (mul n x.d.val) (mul x.n.val d)).isZero = true ↔
      denK k n * denK k x.d.val = denK k x.n.val * denK k d := by
  have h1 := wf_mul hn x.d.wf bn x.d.bd
  have h2 := wf_mul x.n.wf hd x.n.bd bd
  have h3 := wf_neg h2.1 h2.2
  have h4 := wf_add h1.1 h3.1 h1.2 h3.2
  rw [show sub (mul n x.d.val) (mul x.n.val d) = add (mul n x.d.val) (neg (mul x.n.val d)) from rfl,
    ← denK_eq_zero_iff h4.1 h4.2, denK_add, denK_neg, denK_mul, denK_mul, ← sub_eq_add_neg,
    sub_eq_zero]

theorem okCanon_congr_imp {k : ℕ} {x y : FQpair k} (h : (FQpair.setoid k).r x y) {n d : SP}
    {cert : CopCert} (hx : okCanon x n d cert = true) : okCanon y n d cert = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := okCanon_parts hx
  have hc : (sub (mul n y.d.val) (mul y.n.val d)).isZero = true := by
    rw [cls_iff y (wfB_sound h1) (bdB_sound h2) (wfB_sound h3) (bdB_sound h4)]
    rw [cls_iff x (wfB_sound h1) (bdB_sound h2) (wfB_sound h3) (bdB_sound h4)] at h7
    have hxd := x.d.denK_ne_zero x.hd
    change denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val at h
    apply mul_right_cancel₀ hxd
    calc denK k n * denK k y.d.val * denK k x.d.val
        = (denK k n * denK k x.d.val) * denK k y.d.val := by ring
      _ = (denK k x.n.val * denK k d) * denK k y.d.val := by rw [h7]
      _ = (denK k x.n.val * denK k y.d.val) * denK k d := by ring
      _ = (denK k y.n.val * denK k x.d.val) * denK k d := by rw [h]
      _ = denK k y.n.val * denK k d * denK k x.d.val := by ring
  simp only [okCanon, h1, h2, h3, h4, h5, h6, hc, h8, decide_true, Bool.not_false, Bool.and_self]

/-- **A2-S5. Class invariance** of the acceptance. -/
theorem okCanon_congr {k : ℕ} {x y : FQpair k} (h : (FQpair.setoid k).r x y) (n d : SP)
    (cert : CopCert) : okCanon x n d cert = okCanon y n d cert := by
  rw [Bool.eq_iff_iff]
  exact ⟨okCanon_congr_imp h, okCanon_congr_imp ((FQpair.setoid k).symm h)⟩

/-- `ofOk`'s pair depends only on `n` and `d`. -/
theorem ofOk_eq {k : ℕ} {x y : FQpair k} {n d n' d' : SP} {c c' : CopCert}
    {h : okCanon x n d c = true} {h' : okCanon y n' d' c' = true} (hn : n = n') (hd : d = d') :
    ofOk x n d c h = ofOk y n' d' c' h' := by
  subst hn hd; rfl

theorem fallback_spec {k : ℕ} (x : FQpair k) :
    ∃ n d c, ∃ h : okCanon x n d c = true, fallback x = ofOk x n d c h :=
  ⟨_, _, _, (Nat.find_spec (exists_okCanon x) : okCanon x (cand (findFirst (exists_okCanon x))).1
      (cand (findFirst (exists_okCanon x))).2.1 (cand (findFirst (exists_okCanon x))).2.2 = true),
    rfl⟩

/-- `canonWith`'s answer is an accepted pair. -/
theorem canonWith_spec {k : ℕ} (f : FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) :
    ∃ n d c, ∃ h : okCanon x n d c = true, canonWith f x = ofOk x n d c h := by
  unfold canonWith
  split
  · split
    · exact ⟨_, _, _, ‹_›, rfl⟩
    · exact fallback_spec x
  · exact fallback_spec x

/-- **A2-S6.** The result does not depend on the fast producer. -/
theorem canonWith_eq {k : ℕ} (f g : FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) :
    canonWith f x = canonWith g x := by
  obtain ⟨n, d, c, h, hf⟩ := canonWith_spec f x
  obtain ⟨n', d', c', h', hg⟩ := canonWith_spec g x
  obtain ⟨hn, hd⟩ := okCanon_unique h h'
  rw [hf, hg]; exact ofOk_eq hn hd

/-- **A2-S6.** `canon` is constant on classes. -/
theorem canon_respects {k : ℕ} {x y : FQpair k} (h : (FQpair.setoid k).r x y) :
    canon x = canon y := by
  obtain ⟨n, d, c, hx, ex⟩ := canonWith_spec canonFast x
  obtain ⟨n', d', c', hy, ey⟩ := canonWith_spec canonFast y
  obtain ⟨hn, hd⟩ := okCanon_unique (okCanon_congr_imp h hx) hy
  unfold canon; rw [ex, ey]; exact ofOk_eq hn hd

/-- An accepted pair is in `x`'s class. -/
theorem ofOk_equiv {k : ℕ} (x : FQpair k) {n d : SP} {c : CopCert} (h : okCanon x n d c = true) :
    (FQpair.setoid k).r (ofOk x n d c h) x := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, -⟩ := okCanon_parts h
  exact (cls_iff x (wfB_sound h1) (bdB_sound h2) (wfB_sound h3) (bdB_sound h4)).1 h7

/-- **A2-S6.** `canon x` is in `x`'s class. -/
theorem canon_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (canon x) x := by
  obtain ⟨n, d, c, h, e⟩ := canonWith_spec canonFast x
  unfold canon; rw [e]; exact ofOk_equiv x h

/-- **A2-D8. The representative** (the type is `Risch.TB.FQRep`'s). -/
def repCanon : ∀ {k : ℕ}, FQ k → FQpair k :=
  fun {k} => Quotient.lift (canon (k := k)) (fun _ _ h => canon_respects h)

/-- **A2-S7.** `repCanon` is lawful. -/
theorem repCanon_lawful {k : ℕ} (x : FQ k) : FQ.mk (repCanon x) = x := by
  induction x using Quotient.ind with
  | _ a => exact Quotient.sound (canon_equiv a)

end Risch.FF
