import Risch

/-!
# ADR 0047 draft, part P: sparse recursive polynomials over `ℤ` with their meaning

`SP` is the spike's representation, total: an integer, or a polynomial `Σ cᵥ^e · aₑ` in a variable
`v` whose coefficients use only lower variables. P-D1–P-D4: the type, the normalizer `mkP`, the
operations (`neg`, `scale`, `add`, `mul`; structural or well-founded recursion, no `partial`, no
`implemented_by`), the zero test. P-D5: the meaning `den` in `MvPolynomial ℕ ℤ`. P-S1–P-S4: every
operation is a homomorphism for `den`.
-/

set_option autoImplicit false

namespace Risch.FF

/-- **P-D1.** Sparse recursive polynomials over `ℤ`. -/
inductive SP where
  | c : ℤ → SP
  | p : ℕ → List (ℕ × SP) → SP

namespace SP

/-- **P-D2.** The zero test (complete on well-formed polynomials: P-S6). -/
def isZero : SP → Bool
  | c 0 => true
  | _ => false

/-- **P-D2.** Normalize a term list in variable `v`: drop zero coefficients; a lone constant term is
its coefficient; no term is `0`. -/
def mkP (v : ℕ) (ts : List (ℕ × SP)) : SP :=
  match ts.filter (fun t => !t.2.isZero) with
  | [] => c 0
  | [(0, a)] => a
  | ts => p v ts

mutual
/-- **P-D3.** -/
def neg : SP → SP
  | c a => c (-a)
  | p v ts => p v (negT ts)
def negT : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, neg a) :: negT ts
end

mutual
/-- **P-D3.** -/
def scale (k : ℤ) : SP → SP
  | c a => c (k * a)
  | p v ts => if k == 0 then c 0 else p v (scaleT k ts)
def scaleT (k : ℤ) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, scale k a) :: scaleT k ts
end

mutual
/-- **P-D3.** `x + y`, by the top variables. -/
def add : SP → SP → SP
  | c a, c b => c (a + b)
  | p v ts, c b => mkP v (add0 ts (c b))
  | c a, p w us => mkP w (add0 us (c a))
  | p v ts, p w us =>
    if v = w then mkP v (addT ts us)
    else if w < v then mkP v (add0 ts (p w us))
    else mkP w (add0 us (p v ts))
termination_by x y => sizeOf x + sizeOf y
/-- Add `y` into the exponent-0 coefficient of a term list. -/
def add0 : List (ℕ × SP) → SP → List (ℕ × SP)
  | [], y => [(0, y)]
  | (d, a) :: ts, y => if d = 0 then (0, add a y) :: ts else (d, a) :: add0 ts y
termination_by ts y => sizeOf ts + sizeOf y
/-- Merge two term lists of the same variable (sorted by decreasing exponent). -/
def addT : List (ℕ × SP) → List (ℕ × SP) → List (ℕ × SP)
  | [], us => us
  | ts, [] => ts
  | (d, a) :: ts, (e, b) :: us =>
    if d > e then (d, a) :: addT ts ((e, b) :: us)
    else if d < e then (e, b) :: addT ((d, a) :: ts) us
    else (d, add a b) :: addT ts us
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
/-- **P-D3.** -/
def mul : SP → SP → SP
  | c a, y => scale a y
  | x, c b => scale b x
  | p v ts, p w us =>
    if w < v then mkP v (mulL ts (p w us))
    else if v < w then mkP w (mulL us (p v ts))
    else mkP v (mulTT ts us)
termination_by x y => sizeOf x + sizeOf y
def mulL : List (ℕ × SP) → SP → List (ℕ × SP)
  | [], _ => []
  | (d, a) :: ts, y => (d, mul a y) :: mulL ts y
termination_by ts y => sizeOf ts + sizeOf y
def mulTT : List (ℕ × SP) → List (ℕ × SP) → List (ℕ × SP)
  | [], _ => []
  | (d, a) :: ts, us => addT (mulTerm d a us) (mulTT ts us)
termination_by ts us => sizeOf ts + sizeOf us
def mulTerm (d : ℕ) (a : SP) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, b) :: us => (d + e, mul a b) :: mulTerm d a us
termination_by us => sizeOf a + sizeOf us
end

open MvPolynomial

/-- **P-D5. The meaning:** `c a ↦ a`, `p v ts ↦ Σ X_v^e · ⟦a⟧`. -/
noncomputable def den : SP → MvPolynomial ℕ ℤ
  | c a => C a
  | p v ts => denT v ts
where denT (v : ℕ) : List (ℕ × SP) → MvPolynomial ℕ ℤ
  | [] => 0
  | (e, a) :: ts => X v ^ e * den a + denT v ts

theorem den_isZero {x : SP} (h : x.isZero = true) : den x = 0 := by
  match x, h with
  | c 0, _ => simp [den]

theorem denT_filter (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (ts.filter fun t => !t.2.isZero) = den.denT v ts
  | [] => rfl
  | (e, a) :: ts => by
    by_cases h : a.isZero = true
    · simp [List.filter, h, den.denT, den_isZero h, denT_filter v ts]
    · simp [List.filter, h, den.denT, denT_filter v ts]

/-- **P-S1.** `mkP` keeps the meaning. -/
theorem den_mkP (v : ℕ) (ts : List (ℕ × SP)) : den (mkP v ts) = den.denT v ts := by
  rw [← denT_filter v ts]
  unfold mkP
  split
  · rename_i h; rw [h]; simp [den, den.denT]
  · rename_i a h; rw [h]; simp [den.denT]
  · rename_i l _ _; simp [den]

mutual
/-- **P-S2.** -/
theorem den_neg : ∀ x : SP, den (neg x) = - den x
  | c a => by simp [neg, den]
  | p v ts => by simp only [neg, den]; exact denT_negT v ts
theorem denT_negT (v : ℕ) : ∀ ts : List (ℕ × SP), den.denT v (negT ts) = - den.denT v ts
  | [] => by simp [negT, den.denT]
  | (e, a) :: ts => by simp only [negT, den.denT, den_neg a, denT_negT v ts]; ring
end

mutual
/-- **P-S2.** -/
theorem den_scale (k : ℤ) : ∀ x : SP, den (scale k x) = C k * den x
  | c a => by simp [scale, den]
  | p v ts => by
    by_cases hk : k = 0
    · subst hk; simp [scale, den]
    · simp only [scale, den, beq_iff_eq, hk, ite_false]; exact denT_scaleT k v ts
theorem denT_scaleT (k : ℤ) (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (scaleT k ts) = C k * den.denT v ts
  | [] => by simp [scaleT, den.denT]
  | (e, a) :: ts => by simp only [scaleT, den.denT, den_scale k a, denT_scaleT k v ts]; ring
end

mutual
/-- **P-S3.** -/
theorem den_add : ∀ x y : SP, den (add x y) = den x + den y
  | c a, c b => by simp [add, den]
  | p v ts, c b => by
    rw [add, den_mkP, denT_add0]; simp [den]
  | c a, p w us => by
    rw [add, den_mkP, denT_add0]; simp [den]; ring
  | p v ts, p w us => by
    unfold add
    split_ifs with h1 h2
    · subst h1; rw [den_mkP, denT_addT]; simp [den]
    · rw [den_mkP, denT_add0]; simp [den]
    · rw [den_mkP, denT_add0]; simp [den]; ring
termination_by x y => sizeOf x + sizeOf y
theorem denT_add0 (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (add0 ts y) = den.denT v ts + den y
  | [], y => by simp [add0, den.denT]
  | (d, a) :: ts, y => by
    unfold add0
    split_ifs with h
    · subst h; simp only [den.denT, den_add a y, pow_zero, one_mul]; ring
    · simp only [den.denT, denT_add0 v ts y]; ring
termination_by ts y => sizeOf ts + sizeOf y
theorem denT_addT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (addT ts us) = den.denT v ts + den.denT v us
  | [], us => by simp [addT, den.denT]
  | (d, a) :: ts, [] => by simp [addT, den.denT]
  | (d, a) :: ts, (e, b) :: us => by
    unfold addT
    split_ifs with h1 h2
    · simp only [den.denT, denT_addT v ts ((e, b) :: us)]; ring
    · simp only [den.denT, denT_addT v ((d, a) :: ts) us]; ring
    · have : d = e := by omega
      subst this
      simp only [den.denT, den_add a b, denT_addT v ts us]; ring
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
/-- **P-S4.** -/
theorem den_mul : ∀ x y : SP, den (mul x y) = den x * den y
  | c a, y => by rw [mul, den_scale]; simp [den]
  | p v ts, c b => by simp only [mul, den_scale]; simp [den]; ring
  | p v ts, p w us => by
    unfold mul
    split_ifs with h1 h2
    · rw [den_mkP, denT_mulL]; simp [den]
    · rw [den_mkP, denT_mulL]; simp [den]; ring
    · have : v = w := by omega
      subst this
      rw [den_mkP, denT_mulTT]; simp [den]
termination_by x y => sizeOf x + sizeOf y
theorem denT_mulL (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (mulL ts y) = den.denT v ts * den y
  | [], y => by simp [mulL, den.denT]
  | (d, a) :: ts, y => by
    simp only [mulL, den.denT, den_mul a y, denT_mulL v ts y]; ring
termination_by ts y => sizeOf ts + sizeOf y
theorem denT_mulTT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (mulTT ts us) = den.denT v ts * den.denT v us
  | [], us => by simp [mulTT, den.denT]
  | (d, a) :: ts, us => by
    simp only [mulTT, denT_addT, denT_mulTerm v d a us, denT_mulTT v ts us, den.denT]; ring
termination_by ts us => sizeOf ts + sizeOf us
theorem denT_mulTerm (v d : ℕ) (a : SP) : ∀ us : List (ℕ × SP),
    den.denT v (mulTerm d a us) = X v ^ d * den a * den.denT v us
  | [] => by simp [mulTerm, den.denT]
  | (e, b) :: us => by
    simp only [mulTerm, den.denT, den_mul a b, denT_mulTerm v d a us, pow_add]; ring
termination_by us => sizeOf a + sizeOf us
end


/-! ## P-D6–P-D7: well-formedness, and the variables a polynomial uses -/

/-- **P-D6.** `x` uses only variables `< b`. -/
def varsBelow (b : ℕ) : SP → Prop
  | c _ => True
  | p v _ => v < b

mutual
/-- **P-D7. Well-formed:** in `p v ts`, the exponents strictly decrease, the leading one is
positive, every coefficient is nonzero, well-formed and uses only variables `< v`. -/
def WF : SP → Prop
  | c _ => True
  | p v ts => WFT v ts ∧ ∃ e a ts', ts = (e, a) :: ts' ∧ 0 < e
def WFT (v : ℕ) : List (ℕ × SP) → Prop
  | [] => True
  | (e, a) :: ts => a.isZero = false ∧ WF a ∧ varsBelow v a ∧ (∀ t ∈ ts, t.1 < e) ∧ WFT v ts
end

/-! ## P-D9: the decidable well-formedness check (for the untrusted simplifier's outputs) -/

/-- **P-D9.** `x` uses only variables `< b`, decided. -/
def bdB (b : ℕ) : SP → Bool
  | c _ => true
  | p v _ => decide (v < b)

mutual
/-- **P-D9.** Well-formedness, decided. -/
def wfB : SP → Bool
  | c _ => true
  | p v ts => wfTB v ts && (match ts with | (e, _) :: _ => decide (0 < e) | [] => false)
def wfTB (v : ℕ) : List (ℕ × SP) → Bool
  | [] => true
  | (e, a) :: ts => !a.isZero && wfB a && bdB v a && ts.all (fun t => decide (t.1 < e)) && wfTB v ts
end

/-! ## Statements of part P -/

/-- **P-S5 (stated; plan: induction along each operation's recursion, `mkP` restoring the leading
exponent and dropping zero coefficients, `addT` and `mulTerm` keeping the exponents sorted).** The
operations keep well-formedness and the variable bound. -/
theorem wf_add {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (add x y) ∧ varsBelow b (add x y) := by
  sorry

theorem wf_mul {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (mul x y) ∧ varsBelow b (mul x y) := by
  sorry

theorem wf_neg {b : ℕ} {x : SP} (hx : WF x) (bx : varsBelow b x) : WF (neg x) ∧ varsBelow b (neg x) := by
  sorry

/-- **P-S7 (stated; plan: structural induction along `wfB`/`wfTB`).** The checks are sound. -/
theorem bdB_sound {b : ℕ} {x : SP} (h : bdB b x = true) : varsBelow b x := by
  cases x <;> simp_all [bdB, varsBelow]

theorem wfB_sound {x : SP} (h : wfB x = true) : WF x := by
  sorry

/-- **P-S6. Zero-test completeness** (the hardest part; plan: a well-formed `p v ts` has a
nonzero coefficient at `m₀ + single v e₀`, where `e₀ > 0` is the leading exponent and `m₀` is in the
support of the leading coefficient's meaning; the other terms contribute nothing there, since their
coefficients use only variables `< v` (`coeff_X_pow_mul'`) and their exponents are `< e₀`). -/
theorem den_eq_zero_iff {x : SP} (hx : WF x) : den x = 0 ↔ x.isZero = true := by
  sorry

/-! ## P-D8: the untrusted simplifier's arithmetic (outputs checked by multiplying back)

Exact division and the gcd, with fuel (no `partial`): an exhausted run returns `none` or `1`, which
the checks turn into "no simplification". Nothing about them is proved or needed. -/

def lvl : SP → ℤ
  | c _ => -1
  | p v _ => v
def terms (v : ℕ) (x : SP) : List (ℕ × SP) :=
  match x with
  | p w ts => if w = v then ts else if x.isZero then [] else [(0, x)]
  | _ => if x.isZero then [] else [(0, x)]
def deg (v : ℕ) (x : SP) : ℕ := match terms v x with | [] => 0 | (d, _) :: _ => d
def lc (v : ℕ) (x : SP) : SP := match terms v x with | [] => c 0 | (_, a) :: _ => a
def monoMul (v d : ℕ) (a : SP) : SP :=
  if d = 0 then a else mkP v ((terms v a).map fun (e, b) => (e + d, b))
def sub (x y : SP) : SP := add x (neg y)
def one : SP := c 1
def isOne : SP → Bool
  | c 1 => true
  | _ => false
def lint : SP → ℤ
  | c a => a
  | p _ [] => 0
  | p _ ((_, a) :: _) => lint a
def normSign (x : SP) : SP := if lint x < 0 then neg x else x

def divExact : ℕ → SP → SP → Option SP
  | 0, _, _ => none
  | f + 1, x, y =>
    if y.isZero then none
    else if x.isZero then some (c 0)
    else match x, y with
    | c a, c b => if a % b = 0 then some (c (a / b)) else none
    | x, y =>
      if x.lvl < y.lvl then none
      else if y.lvl < x.lvl then do
        let v := x.lvl.toNat
        let qs ← (terms v x).mapM fun (d, a) => do pure (d, ← divExact f a y)
        pure (mkP v qs)
      else
        let v := x.lvl.toNat
        let dy := deg v y
        let ly := lc v y
        let rec go : ℕ → SP → List (ℕ × SP) → Option SP
          | 0, _, _ => none
          | g + 1, r, q =>
            if r.isZero then some (mkP v q.reverse)
            else if r.lvl < (v : ℤ) then none
            else
              let dr := deg v r
              if dr < dy then none
              else do
                let qc ← divExact f (lc v r) ly
                let t := monoMul v (dr - dy) qc
                go g (sub r (mul t y)) ((dr - dy, qc) :: q)
        go (deg v x + 2) x []

def prem (v : ℕ) (a b : SP) : SP :=
  let db := deg v b
  let lb := lc v b
  let rec go : ℕ → SP → SP
    | 0, r => r
    | g + 1, r =>
      if r.isZero || r.lvl < (v : ℤ) then r
      else
        let dr := deg v r
        if dr < db then r
        else go g (sub (mul lb r) (mul (monoMul v (dr - db) (lc v r)) b))
  go (deg v a + 2) a

mutual
def content : ℕ → SP → SP
  | 0, _ => one
  | _ + 1, c a => c a.natAbs
  | f + 1, p _ ts => ts.foldl (fun g t => if g.isOne then g else gcd f g t.2) (c 0)
def gcd : ℕ → SP → SP → SP
  | 0, _, _ => one
  | f + 1, x, y =>
    if x.isZero then normSign y
    else if y.isZero then normSign x
    else match x, y with
    | c a, c b => c (Int.gcd a b)
    | c a, y => if a.natAbs = 1 then one else gcd f (c a) (content f y)
    | x, c b => if b.natAbs = 1 then one else gcd f (content f x) (c b)
    | x, y =>
      if x.lvl < y.lvl then gcd f x (content f y)
      else if y.lvl < x.lvl then gcd f (content f x) y
      else
        let v := x.lvl.toNat
        let cx := content f x
        let cy := content f y
        let g0 := gcd f cx cy
        let px := (divExact (f + 64) x cx).getD x
        let py := (divExact (f + 64) y cy).getD y
        mul g0 (prs f v px py)
def prs : ℕ → ℕ → SP → SP → SP
  | 0, _, _, _ => one
  | f + 1, v, a, b =>
    let (a, b) := if deg v a < deg v b then (b, a) else (a, b)
    let r := prem v a b
    if r.isZero then normSign b
    else if r.lvl < (v : ℤ) || deg v r = 0 then one
    else prs f v b ((divExact (f + 64) r (content f r)).getD r)
end

/-- The fuel for one gcd. -/
def fuel : ℕ := 4096

end SP

/-! ## Part F: the field `FQ k` -/

open SP MvPolynomial

/-- **F-D0.** The meaning in `k + 1` variables (variables `> k` read as `0`; P-S6 and the bound make
this the meaning on `FQ k`'s polynomials). -/
noncomputable def denK (k : ℕ) (x : SP) : MvPolynomial (Fin (k + 1)) ℤ :=
  aeval (fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0) (den x)

/-- A well-formed polynomial in variables `≤ k`. -/
structure PolyK (k : ℕ) where
  val : SP
  wf : WF val
  bd : varsBelow (k + 1) val

/-- **F-D1.** A pair `n / d` with `d ≠ 0`. -/
structure FQpair (k : ℕ) where
  n : PolyK k
  d : PolyK k
  hd : d.val.isZero = false

/-- **F-S0 (stated; plan: reflexivity and symmetry are immediate; transitivity cancels `denK k d₂`,
nonzero by P-S6 and the bound).** Cross-multiplication is an equivalence. -/
theorem FQpair.setoid_iseqv (k : ℕ) :
    Equivalence (fun x y : FQpair k =>
      denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val) := by
  sorry

/-- **F-D2.** Equal fractions: `n₁ · d₂ = n₂ · d₁` in meaning. -/
def FQpair.setoid (k : ℕ) : Setoid (FQpair k) where
  r x y := denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val
  iseqv := FQpair.setoid_iseqv k

/-- **F-D2.** The field: fractions up to cross-multiplication. -/
def FQ (k : ℕ) : Type := Quotient (FQpair.setoid k)

namespace FQpair
variable {k : ℕ}

def mkK (x : SP) (hx : WF x) (bx : varsBelow (k + 1) x) : PolyK k := ⟨x, hx, bx⟩

/-- **F-D3.** Products and sums of well-formed polynomials stay well-formed (P-S5). -/
def pmul (a b : PolyK k) : PolyK k :=
  ⟨mul a.val b.val, (wf_mul a.wf b.wf a.bd b.bd).1, (wf_mul a.wf b.wf a.bd b.bd).2⟩
def padd (a b : PolyK k) : PolyK k :=
  ⟨add a.val b.val, (wf_add a.wf b.wf a.bd b.bd).1, (wf_add a.wf b.wf a.bd b.bd).2⟩
def pneg (a : PolyK k) : PolyK k :=
  ⟨neg a.val, (wf_neg a.wf a.bd).1, (wf_neg a.wf a.bd).2⟩
def pone : PolyK k := ⟨c 1, trivial, trivial⟩
def pzero : PolyK k := ⟨c 0, trivial, trivial⟩

/-- **F-D4.** Accept an untrusted polynomial as an element of `PolyK k`, if it passes the
decidable checks. -/
def accept (q : SP) : Option (PolyK k) :=
  if h : wfB q = true ∧ bdB (k + 1) q = true then some ⟨q, wfB_sound h.1, bdB_sound h.2⟩ else none

/-- **F-D4. Multiplying back:** `g · q − a` is zero. -/
def checkCandidate (a g q : PolyK k) : Bool := (sub (mul g.val q.val) a.val).isZero

/-- **F-D4. The checked division:** the untrusted quotient of `a` by `g` (`divExact`), accepted only
if it passes the checks and `g · q − a` is zero (multiplying back). -/
def checkedDiv (a g : PolyK k) : Option (PolyK k) := do
  let q ← divExact fuel a.val g.val
  let q ← accept q
  if checkCandidate a g q then some q else none

/-- **F-D4.** The untrusted gcd, accepted as a polynomial if it passes the checks (whether it
divides is checked by `checkedDiv` where it is used). -/
def gcdK (a b : PolyK k) : Option (PolyK k) := accept (gcd fuel a.val b.val)

/-- A pair from a numerator and a denominator, if the denominator is nonzero (decided). -/
def mkPair (n d : PolyK k) : Option (FQpair k) :=
  if h : d.val.isZero = false then some ⟨n, d, h⟩ else none

def zero : FQpair k := ⟨pzero, pone, rfl⟩
def one : FQpair k := ⟨pone, pone, rfl⟩

/-- **F-D4. The untrusted simplifier:** divide numerator and denominator by a checked gcd; any
failed check leaves the pair unchanged. -/
def simp (x : FQpair k) : FQpair k :=
  (do
    let g ← gcdK x.n x.d
    let n' ← checkedDiv x.n g
    let d' ← checkedDiv x.d g
    mkPair n' d').getD x

/-- **F-D3.** The plain product, then the simplifier (its denominator `d₁·d₂` is nonzero, decided;
the `zero` branch is unreachable by P-S4 and P-S6). -/
def mulPlain (x y : FQpair k) : FQpair k :=
  match mkPair (pmul x.n y.n) (pmul x.d y.d) with
  | some z => simp z
  | none => zero

/-- **F-D3.** Henrici's product: cancel `gcd(n₁, d₂)` and `gcd(n₂, d₁)` first (checked); any
failed check falls back to `mulPlain`. -/
def mul (x y : FQpair k) : FQpair k :=
  if x.n.val.isZero || y.n.val.isZero then zero else
  (do
    let g1 ← gcdK x.n y.d
    let g2 ← gcdK y.n x.d
    let a ← checkedDiv x.n g1
    let b ← checkedDiv y.d g1
    let c ← checkedDiv y.n g2
    let d ← checkedDiv x.d g2
    mkPair (pmul a c) (pmul d b)).getD (mulPlain x y)

/-- **F-D3.** The plain sum, then the simplifier. -/
def addPlain (x y : FQpair k) : FQpair k :=
  match mkPair (padd (pmul x.n y.d) (pmul y.n x.d)) (pmul x.d y.d) with
  | some z => simp z
  | none => zero

/-- **F-D3.** Henrici's sum: with `g = gcd(d₁, d₂)` (checked), `n = n₁·(d₂/g) + n₂·(d₁/g)`, then
cancel `gcd(n, g)` (checked); any failed check falls back to `addPlain`. -/
def add (x y : FQpair k) : FQpair k :=
  if x.n.val.isZero then y else if y.n.val.isZero then x else
  (do
    let g ← gcdK x.d y.d
    let xd ← checkedDiv x.d g
    let yd ← checkedDiv y.d g
    let n := padd (pmul x.n yd) (pmul y.n xd)
    let g2 ← gcdK n g
    let n' ← checkedDiv n g2
    let xd' ← checkedDiv x.d g2
    mkPair n' (pmul xd' yd)).getD (addPlain x y)

def neg (x : FQpair k) : FQpair k := ⟨pneg x.n, x.d, x.hd⟩
def inv (x : FQpair k) : FQpair k :=
  if h : x.n.val.isZero = false then ⟨x.d, x.n, h⟩ else zero

end FQpair

/-! ## F-D5: the quotient's operations -/

namespace FQpair
variable {k : ℕ}

/-- The cross-multiplication relation, decided by the zero test (complete by P-S6). -/
def relB (x y : FQpair k) : Bool :=
  (sub (SP.mul x.n.val y.d.val) (SP.mul y.n.val x.d.val)).isZero

/-- **F-S0′ (stated; plan: P-S3, P-S4, P-S2 for the meaning of `n₁d₂ − n₂d₁`, P-S5 for its
well-formedness, then P-S6 and the injectivity of `denK` on polynomials in variables `≤ k`).** -/
theorem relB_iff (x y : FQpair k) : relB x y = true ↔ (FQpair.setoid k).r x y := by
  sorry

def ofInt (z : ℤ) : FQpair k := ⟨⟨c z, trivial, trivial⟩, pone, rfl⟩
def ofRat (q : ℚ) : FQpair k :=
  ⟨⟨c q.num, trivial, trivial⟩, ⟨c q.den, trivial, trivial⟩, by
    have h : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    show SP.isZero (c (q.den : ℤ)) = false
    unfold SP.isZero; split
    · rename_i h'; injection h' with h''; exact absurd h'' h
    · rfl⟩
def npow : ℕ → FQpair k → FQpair k
  | 0, _ => one
  | m + 1, x => mul x (npow m x)

/-- **F-S1a (stated; plan: P-S2–P-S4 and F-S2, then cross-multiplication).** Each operation
respects the relation. -/
theorem add_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (add x y) (add x' y') := by
  sorry
theorem mul_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (mul x y) (mul x' y') := by
  sorry
theorem neg_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (neg x) (neg x') := by
  sorry
theorem inv_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (inv x) (inv x') := by
  sorry

end FQpair

namespace FQ
variable {k : ℕ}

instance : DecidableEq (FQ k) :=
  @Quotient.decidableEq _ (FQpair.setoid k)
    (fun x y => decidable_of_iff _ (FQpair.relB_iff x y))

def mk (x : FQpair k) : FQ k := Quotient.mk (FQpair.setoid k) x

instance : Zero (FQ k) := ⟨mk FQpair.zero⟩
instance : One (FQ k) := ⟨mk FQpair.one⟩
instance : Add (FQ k) :=
  ⟨Quotient.map₂ FQpair.add (fun _ _ hx _ _ hy => FQpair.add_resp hx hy)⟩
instance : Mul (FQ k) :=
  ⟨Quotient.map₂ FQpair.mul (fun _ _ hx _ _ hy => FQpair.mul_resp hx hy)⟩
instance : Neg (FQ k) := ⟨Quotient.map FQpair.neg (fun _ _ hx => FQpair.neg_resp hx)⟩
instance : Inv (FQ k) := ⟨Quotient.map FQpair.inv (fun _ _ hx => FQpair.inv_resp hx)⟩
instance : Sub (FQ k) := ⟨fun x y => x + -y⟩
instance : Div (FQ k) := ⟨fun x y => x * y⁻¹⟩
instance : NatCast (FQ k) := ⟨fun n => mk (FQpair.ofInt n)⟩
instance : IntCast (FQ k) := ⟨fun z => mk (FQpair.ofInt z)⟩
instance : RatCast (FQ k) := ⟨fun q => mk (FQpair.ofRat q)⟩
instance : NNRatCast (FQ k) := ⟨fun q => mk (FQpair.ofRat q)⟩
instance : SMul ℕ (FQ k) := ⟨fun n x => (n : FQ k) * x⟩
instance : SMul ℤ (FQ k) := ⟨fun z x => (z : FQ k) * x⟩
instance : SMul ℚ (FQ k) := ⟨fun q x => (q : FQ k) * x⟩
instance : SMul ℚ≥0 (FQ k) := ⟨fun q x => (q : FQ k) * x⟩
instance : Pow (FQ k) ℕ :=
  ⟨fun x m => Quotient.map (FQpair.npow m) (fun a b h => by
    induction m with
    | zero => exact (FQpair.setoid k).iseqv.refl _
    | succ m ih => exact FQpair.mul_resp h ih) x⟩
instance : Pow (FQ k) ℤ := ⟨fun x z => if 0 ≤ z then x ^ z.toNat else (x ^ z.natAbs)⁻¹⟩

/-- **F-D6. The map to the fraction field** (proofs only), on representatives. -/
noncomputable def toFracR (x : FQpair k) : FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  algebraMap _ (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) (denK k x.n.val) /
    algebraMap _ (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) (denK k x.d.val)

/-- **F-S1a (stated; plan: `relB_iff` gives `denK n₁ · denK d₂ = denK n₂ · denK d₁`, and both
denominators map to nonzero elements (`mkPair`'s zero test, P-S6, `denK` injective on `PolyK k`),
so `div_eq_div_iff`).** `toFrac` is well defined. -/
theorem toFrac_wd (x y : FQpair k) (h : (FQpair.setoid k).r x y) : toFracR x = toFracR y := by
  sorry

/-- **F-D6.** -/
noncomputable def toFrac : FQ k → FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  Quotient.lift toFracR toFrac_wd

/-- **F-S1 (stated; plan: injectivity from cross-multiplication and `IsFractionRing`; each
equation from P-S2–P-S4 and F-S2, the casts from `den (c z) = C z`).** -/
theorem toFrac_injective : Function.Injective (toFrac (k := k)) := by sorry
theorem toFrac_zero : toFrac (0 : FQ k) = 0 := by sorry
theorem toFrac_one : toFrac (1 : FQ k) = 1 := by sorry
theorem toFrac_add (x y : FQ k) : toFrac (x + y) = toFrac x + toFrac y := by sorry
theorem toFrac_mul (x y : FQ k) : toFrac (x * y) = toFrac x * toFrac y := by sorry
theorem toFrac_neg (x : FQ k) : toFrac (-x) = -toFrac x := by sorry
theorem toFrac_sub (x y : FQ k) : toFrac (x - y) = toFrac x - toFrac y := by sorry
theorem toFrac_inv (x : FQ k) : toFrac x⁻¹ = (toFrac x)⁻¹ := by sorry
theorem toFrac_div (x y : FQ k) : toFrac (x / y) = toFrac x / toFrac y := by sorry
theorem toFrac_nsmul (n : ℕ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by sorry
theorem toFrac_zsmul (n : ℤ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by sorry
theorem toFrac_nnqsmul (q : ℚ≥0) (x : FQ k) : toFrac (q • x) = q • toFrac x := by sorry
theorem toFrac_qsmul (q : ℚ) (x : FQ k) : toFrac (q • x) = q • toFrac x := by sorry
theorem toFrac_npow (x : FQ k) (n : ℕ) : toFrac (x ^ n) = toFrac x ^ n := by sorry
theorem toFrac_zpow (x : FQ k) (n : ℤ) : toFrac (x ^ n) = toFrac x ^ n := by sorry
theorem toFrac_natCast (n : ℕ) : toFrac (n : FQ k) = n := by sorry
theorem toFrac_intCast (n : ℤ) : toFrac (n : FQ k) = n := by sorry
theorem toFrac_nnratCast (q : ℚ≥0) : toFrac (q : FQ k) = q := by sorry
theorem toFrac_ratCast (q : ℚ) : toFrac (q : FQ k) = q := by sorry

/-- The field laws, transported along `toFrac` (`Function.Injective.field`; noncomputable, used only
for the laws below). -/
@[instance_reducible] noncomputable def fieldAux : Field (FQ k) :=
  toFrac_injective.field _ toFrac_zero toFrac_one toFrac_add toFrac_mul toFrac_neg toFrac_sub
    toFrac_inv toFrac_div toFrac_nsmul toFrac_zsmul toFrac_nnqsmul toFrac_qsmul toFrac_npow
    toFrac_zpow toFrac_natCast toFrac_intCast toFrac_nnratCast toFrac_ratCast

/-- **F-D6. The field:** every operation is `FQ`'s own, computable one; only the laws come from
`fieldAux` (proofs, erased by the compiler). -/
instance instField : Field (FQ k) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  sub := Sub.sub
  inv := Inv.inv
  div := (· / ·)
  nsmul := fun n x => n • x
  zsmul := fun n x => n • x
  nnqsmul := fun q x => q • x
  qsmul := fun q x => q • x
  npow := fun n x => x ^ n
  zpow := fun n x => x ^ n
  natCast := fun n => (n : FQ k)
  intCast := fun n => (n : FQ k)
  nnratCast := fun q => (q : FQ k)
  ratCast := fun q => (q : FQ k)
  add_assoc := (fieldAux (k := k)).add_assoc
  add_comm := (fieldAux (k := k)).add_comm
  add_zero := (fieldAux (k := k)).add_zero
  exists_pair_ne := (fieldAux (k := k)).exists_pair_ne
  inv_zero := (fieldAux (k := k)).inv_zero
  left_distrib := (fieldAux (k := k)).left_distrib
  mul_assoc := (fieldAux (k := k)).mul_assoc
  mul_comm := (fieldAux (k := k)).mul_comm
  mul_inv_cancel := (fieldAux (k := k)).mul_inv_cancel
  mul_one := (fieldAux (k := k)).mul_one
  mul_zero := (fieldAux (k := k)).mul_zero
  natCast_succ := (fieldAux (k := k)).natCast_succ
  neg_add_cancel := (fieldAux (k := k)).neg_add_cancel
  nnratCast_def := (fieldAux (k := k)).nnratCast_def
  npow_succ := (fieldAux (k := k)).npow_succ
  npow_zero := (fieldAux (k := k)).npow_zero
  nsmul_succ := (fieldAux (k := k)).nsmul_succ
  nsmul_zero := (fieldAux (k := k)).nsmul_zero
  one_mul := (fieldAux (k := k)).one_mul
  ratCast_def := (fieldAux (k := k)).ratCast_def
  right_distrib := (fieldAux (k := k)).right_distrib
  zero_add := (fieldAux (k := k)).zero_add
  zero_mul := (fieldAux (k := k)).zero_mul
  zpow_succ' := (fieldAux (k := k)).zpow_succ'
  zpow_zero' := (fieldAux (k := k)).zpow_zero'
  zsmul_neg' := (fieldAux (k := k)).zsmul_neg'
  zsmul_succ' := (fieldAux (k := k)).zsmul_succ'
  zsmul_zero' := (fieldAux (k := k)).zsmul_zero'

/-- **F-S4 (stated; plan: `toFrac` is an injective ring map into a field of characteristic 0).** -/
theorem charZero : CharZero (FQ k) := by sorry
instance : CharZero (FQ k) := charZero

/-- **F-D8.** The parameter `cᵢ`. -/
def fvar (k : ℕ) (i : Fin (k + 1)) : FQ k :=
  mk ⟨⟨p i [(1, c 1)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩, ⟨1, c 1, [], rfl, by omega⟩⟩, i.isLt⟩,
    FQpair.pone, rfl⟩

end FQ

/-! ## F-D7: `ConstSpan (FQ k)` (decision 1 (a): a basis by independence tests, coordinates on
cleared numerators by `Linear.solveArr`) -/

namespace SP

mutual
/-- The monomials of `x` (variable–exponent lists, outermost first) with their coefficients. -/
def monos : SP → List (List (ℕ × ℕ) × ℤ)
  | c a => if a = 0 then [] else [([], a)]
  | p v ts => monosT v ts
def monosT (v : ℕ) : List (ℕ × SP) → List (List (ℕ × ℕ) × ℤ)
  | [] => []
  | (d, a) :: ts => (monos a).map (fun mk => (if d = 0 then mk.1 else (v, d) :: mk.1, mk.2)) ++ monosT v ts
end

end SP

namespace FQ
variable {k : ℕ}

/-- Each numerator times the product of the other denominators (ring operations only). -/
def cleared (rs : List (FQpair k)) : List SP :=
  (List.range rs.length).map fun i =>
    (List.range rs.length).foldl (fun acc j =>
      if j = i then acc else SP.mul acc ((rs.getD j FQpair.one).d.val)) ((rs.getD i FQpair.one).n.val)

/-- The coefficient rows of a list of polynomials, over the union of their monomials. -/
def coeffRows (ps : List SP) : Array (Array ℚ) :=
  let ms := ps.foldl (fun acc q => (SP.monos q).foldl (fun acc mk =>
    if acc.contains mk.1 then acc else acc.push mk.1) acc) (#[] : Array (List (ℕ × ℕ)))
  ms.map fun m => (ps.map fun q =>
    (((((SP.monos q).find? (fun (mk : List (ℕ × ℕ) × ℤ) => mk.1 == m)).map (·.2)).getD 0 : ℤ) : ℚ)).toArray

/-- Is the last column in the span of the first `n` columns? (`Linear.solveArr`) -/
def solveLast (A : Array (Array ℚ)) (n : ℕ) : Option (Array ℚ) :=
  let rows := A.size
  let M := A.map fun row => (row.extract 0 n)
  let b := A.map fun row => row.getD n 0
  match Risch.Linear.solveArr rows n M b with
  | .inl x => some x
  | .inr _ => none

/-- The greedy basis: indices `i` (in order) whose cleared numerator is not in the span of the
previous basis members. -/
def basisIdx (ps : List SP) : List ℕ :=
  (List.range ps.length).foldl (fun B i =>
    let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD i (c 0)])
    match solveLast A B.length with
    | some _ => B
    | none => B ++ [i]) []

/-- **F-D7.** On representatives: the family `rs` (last entry: `a`), the width and the frame. -/
def widthR (rs : List (FQpair k)) : ℕ := (basisIdx (cleared rs)).length
def frameR (rs : List (FQpair k)) (a : FQpair k) : List ℚ :=
  let ps := cleared (rs ++ [a])
  let B := basisIdx (cleared rs)
  let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)])
  match solveLast A B.length with
  | some x => x.toList.take B.length
  | none => List.replicate B.length 0

/-- **F-S3a (stated; plan: the basis is decided by independence over `ℚ`, which depends only on
the classes; coordinates relative to an independent family are unique).** The width and frame do
not depend on the representatives. -/
theorem widthR_resp (rs rs' : List (FQpair k)) (h : List.Forall₂ (FQpair.setoid k).r rs rs') :
    widthR rs = widthR rs' := by sorry
theorem frameR_resp (rs rs' : List (FQpair k)) (a a' : FQpair k)
    (h : List.Forall₂ (FQpair.setoid k).r rs rs') (ha : (FQpair.setoid k).r a a') :
    frameR rs a = frameR rs' a' := by sorry

/-- Representatives of a list of classes (`Quotient.finChoice`), as a class of lists. -/
def repsOf (F : List (FQ k)) : Quotient (@piSetoid (Fin F.length) (fun _ => FQpair k)
    (fun _ => FQpair.setoid k)) :=
  Quotient.finChoice (fun i => F.get i)

/-- Pointwise-related representatives give related lists (proved). -/
theorem forall₂_ofFn {n : ℕ} (f g : Fin n → FQpair k) (h : ∀ i, (FQpair.setoid k).r (f i) (g i)) :
    List.Forall₂ (FQpair.setoid k).r (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i => h i.succ)

/-- **F-D7 on classes.** The width and the frame, lifted by F-S3a. -/
def widthQ (F : List (FQ k)) : ℕ :=
  Quotient.lift (fun f : (i : Fin F.length) → FQpair k => widthR (List.ofFn f))
    (fun a b h => widthR_resp _ _ (forall₂_ofFn a b h)) (repsOf F)
def frameQ (F : List (FQ k)) (a : FQ k) : List ℚ :=
  Quotient.lift₂ (fun (f : (i : Fin F.length) → FQpair k) (x : FQpair k) => frameR (List.ofFn f) x)
    (fun a₁ _ a₂ _ h1 h2 => frameR_resp _ _ _ _ (forall₂_ofFn a₁ a₂ h1) h2) (repsOf F) a
def frameF (F : List (FQ k)) (a : FQ k) : Fin (widthQ F) → ℚ := fun i => (frameQ F a).getD i.val 0

/-- **F-S3b (stated; plan: P-S coefficient extraction (`monos` is `den`'s coefficients), the solver's
specification (`solveArr_eq`), uniqueness).** `ConstSpan`'s `frame_lin` for `widthQ`/`frameF`. -/
theorem frame_lin' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = ∑ i, c i • frameF F (F.get i) := by
  sorry
/-- **F-S3c (stated; plan: as F-S3b, with the basis spanning `F` over `ℚ`).** `ConstSpan`'s
`frame_inj` for `widthQ`/`frameF`. -/
theorem frame_inj' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = 0 → ∑ i, (c i : FQ k) * F.get i = 0 := by
  sorry

instance instConstSpan : Risch.S2.ConstSpan (FQ k) where
  width := widthQ
  frame := frameF
  frame_lin := frame_lin'
  frame_inj := frame_inj'

end FQ

/-! ## F-S5: the `FQ` version of ADR 0039's S7 -/

/-- **F-S5 (stated; plan: `MvPolynomial.aeval γ` is injective (algebraic independence over `ℚ`,
hence over `ℤ`), so `IsFractionRing.lift` gives a field map out of `FractionRing`, composed with
`toFrac` (a ring map by F-S1)).** -/
theorem evalFQ_exists (k : ℕ) {C : Type*} [Field C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, ∀ i, κ (FQ.fvar k i) = γ i := by
  sorry

/-- **F-S2.** The simplifier preserves the class, for any candidate it accepts. -/
theorem simp_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (FQpair.simp x) x := by
  sorry

end Risch.FF
