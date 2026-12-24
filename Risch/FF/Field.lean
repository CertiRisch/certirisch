import Risch.FF.Poly
import Risch.Const.Span

/-!
# ADR 0047 part F: the field `FQ k` = `ℚ(c₀, …, c_k)` (signed off 2026-11-21, draft v2)

An element is a pair `n / d` of well-formed polynomials in variables `≤ k` (`d ≠ 0`, decided),
up to cross-multiplication (`n₁·d₂ = n₂·d₁` in meaning, decided by the zero test: `relB_iff`).
The operations are Henrici's, with an untrusted gcd whose every candidate is checked by multiplying
back (rule 9c inside the arithmetic). The `Field` instance is computable: its data fields are
`FQ`'s own operations, and only its laws come from `fieldAux` (`Function.Injective.field` along the
injective `toFrac` into `FractionRing (MvPolynomial (Fin (k+1)) ℤ)`). F-S0–F-S2, F-S4, F-S5 proved.
-/

set_option autoImplicit false

namespace Risch.FF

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

/-! ### Build: the meaning `denK` on `PolyK k` -/

section denK
variable {k : ℕ}

theorem denK_mul (x y : SP) : denK k (SP.mul x y) = denK k x * denK k y := by
  simp [denK, den_mul]
theorem denK_add (x y : SP) : denK k (SP.add x y) = denK k x + denK k y := by
  simp [denK, den_add]
theorem denK_neg (x : SP) : denK k (SP.neg x) = - denK k x := by
  simp [denK, den_neg]
theorem denK_c (z : ℤ) : denK k (c z) = C z := by
  simp [denK, den]

/-- On polynomials in variables `≤ k`, `denK` loses nothing: renaming back gives `den`. -/
theorem rename_denK {x : SP} (hx : WF x) (bx : varsBelow (k + 1) x) :
    rename (fun i : Fin (k + 1) => (i : ℕ)) (denK k x) = den x := by
  have key : ∀ i ∈ (den x).vars, i < k + 1 := by
    intro i hi
    rw [MvPolynomial.mem_vars_iff_mem_support] at hi
    obtain ⟨d, hd, hid⟩ := hi
    by_contra hlt
    have := den_vars x hx i (varsBelow_mono (by omega) bx) d (mem_support_iff.mp hd)
    exact (Finsupp.mem_support_iff.mp hid) this
  have := MvPolynomial.hom_congr_vars
    (f₁ := ((rename (fun i : Fin (k + 1) => (i : ℕ))).comp
      (aeval (fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0))).toRingHom)
    (f₂ := RingHom.id _) (p₁ := den x) (p₂ := den x) (RingHom.ext_int _ _)
    (fun i hi _ => by have : i ≤ k := by have := key i hi; omega
                      simp [this]) rfl
  simpa [denK] using this

theorem denK_eq_zero_iff {x : SP} (hx : WF x) (bx : varsBelow (k + 1) x) :
    denK k x = 0 ↔ x.isZero = true := by
  rw [← den_eq_zero_iff hx]
  constructor
  · intro h; rw [← rename_denK hx bx, h, map_zero]
  · intro h; simp [denK, h]

theorem PolyK.denK_ne_zero (a : PolyK k) (h : a.val.isZero = false) : denK k a.val ≠ 0 := by
  rw [Ne, denK_eq_zero_iff a.wf a.bd, h]; simp

theorem PolyK.denK_eq_zero (a : PolyK k) (h : a.val.isZero = true) : denK k a.val = 0 :=
  (denK_eq_zero_iff a.wf a.bd).mpr h

end denK

/-- **F-S0 (proved; plan: reflexivity and symmetry are immediate; transitivity cancels `denK k d₂`,
nonzero by P-S6 and the bound).** Cross-multiplication is an equivalence. -/
theorem FQpair.setoid_iseqv (k : ℕ) :
    Equivalence (fun x y : FQpair k =>
      denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val) := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun {x y z} h1 h2 => ?_⟩
  have hy := y.d.denK_ne_zero y.hd
  apply mul_right_cancel₀ hy
  calc denK k x.n.val * denK k z.d.val * denK k y.d.val
      = (denK k x.n.val * denK k y.d.val) * denK k z.d.val := by ring
    _ = (denK k y.n.val * denK k x.d.val) * denK k z.d.val := by rw [h1]
    _ = (denK k y.n.val * denK k z.d.val) * denK k x.d.val := by ring
    _ = (denK k z.n.val * denK k y.d.val) * denK k x.d.val := by rw [h2]
    _ = denK k z.n.val * denK k x.d.val * denK k y.d.val := by ring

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

/-- **F-S0′ (proved; plan: P-S3, P-S4, P-S2 for the meaning of `n₁d₂ − n₂d₁`, P-S5 for its
well-formedness, then P-S6 and the injectivity of `denK` on polynomials in variables `≤ k`).** -/
theorem relB_iff (x y : FQpair k) : relB x y = true ↔ (FQpair.setoid k).r x y := by
  have e := denK_eq_zero_iff (padd (pmul x.n y.d) (pneg (pmul y.n x.d))).wf
    (padd (pmul x.n y.d) (pneg (pmul y.n x.d))).bd
  simp only [padd, pmul, pneg, denK_add, denK_neg, denK_mul] at e
  show (SP.add _ (SP.neg _)).isZero = true ↔ _
  rw [← e, ← sub_eq_add_neg, sub_eq_zero]
  rfl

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

/-! ### Build: the value of a pair in the fraction field, and each operation's value -/

/-- The fraction field. -/
abbrev Fk (k : ℕ) := FractionRing (MvPolynomial (Fin (k + 1)) ℤ)

/-- A polynomial's image in the fraction field. -/
noncomputable def ι (a : PolyK k) : Fk k := algebraMap _ (Fk k) (denK k a.val)

/-- The value of a pair (`FQ.toFracR` on representatives). -/
noncomputable def value (x : FQpair k) : Fk k := ι x.n / ι x.d

theorem ι_eq_zero_iff (a : PolyK k) : ι a = 0 ↔ a.val.isZero = true := by
  rw [ι, map_eq_zero_iff _ (IsFractionRing.injective _ _), denK_eq_zero_iff a.wf a.bd]

theorem ι_ne_zero {a : PolyK k} (h : a.val.isZero = false) : ι a ≠ 0 := by
  rw [Ne, ι_eq_zero_iff, h]; simp

theorem ι_pmul (a b : PolyK k) : ι (pmul a b) = ι a * ι b := by
  simp [ι, pmul, denK_mul]
theorem ι_padd (a b : PolyK k) : ι (padd a b) = ι a + ι b := by
  simp [ι, padd, denK_add]
theorem ι_pneg (a : PolyK k) : ι (pneg a) = - ι a := by
  simp [ι, pneg, denK_neg]
theorem ι_c (z : ℤ) (h1 : WF (c z)) (h2 : varsBelow (k + 1) (c z)) :
    ι (⟨c z, h1, h2⟩ : PolyK k) = (z : Fk k) := by
  simp [ι, denK_c, eq_intCast]

theorem r_iff (x y : FQpair k) : (FQpair.setoid k).r x y ↔ value x = value y := by
  rw [value, value, div_eq_div_iff (ι_ne_zero x.hd) (ι_ne_zero y.hd), ι, ι, ι, ι, ← map_mul,
    ← map_mul, (IsFractionRing.injective _ _).eq_iff]
  rfl

theorem checkCandidate_spec {a g q : PolyK k} (h : checkCandidate a g q = true) :
    ι g * ι q = ι a := by
  have e := (ι_eq_zero_iff (padd (pmul g q) (pneg a))).mpr h
  rw [ι_padd, ι_pmul, ι_pneg, ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

theorem checkedDiv_spec {a g q : PolyK k} (h : checkedDiv a g = some q) : ι g * ι q = ι a := by
  unfold checkedDiv at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, q1, _, h3⟩ := h
  split_ifs at h3 with hc
  cases h3
  exact checkCandidate_spec hc

theorem mkPair_spec {n d : PolyK k} {z : FQpair k} (h : mkPair n d = some z) :
    z.n = n ∧ z.d = d := by
  unfold mkPair at h
  split_ifs at h with hd
  cases h
  exact ⟨rfl, rfl⟩

theorem mkPair_some {n d : PolyK k} (hd : d.val.isZero = false) : ∃ z, mkPair n d = some z := by
  unfold mkPair; rw [dif_pos hd]; exact ⟨_, rfl⟩

theorem value_mkPair {n d : PolyK k} {z : FQpair k} (h : mkPair n d = some z) :
    value z = ι n / ι d := by
  obtain ⟨h1, h2⟩ := mkPair_spec h; rw [value, h1, h2]

theorem getD_value {o : Option (FQpair k)} {d : FQpair k} {v : Fk k}
    (h1 : ∀ z, o = some z → value z = v) (h2 : value d = v) : value (o.getD d) = v := by
  cases o with
  | none => exact h2
  | some z => exact h1 z rfl

/-- A checked divisor of a nonzero polynomial is nonzero. -/
theorem ι_ne_zero_of_div {a g q : PolyK k} (h : checkedDiv a g = some q) (ha : ι a ≠ 0) : ι g ≠ 0 := by
  intro hg; apply ha; rw [← checkedDiv_spec h, hg, zero_mul]

theorem value_of_zero {x : FQpair k} (h : x.n.val.isZero = true) : value x = 0 := by
  rw [value, (ι_eq_zero_iff x.n).mpr h, zero_div]

theorem value_zero : value (zero : FQpair k) = 0 := value_of_zero rfl

theorem value_one : value (one : FQpair k) = 1 := by
  apply div_self; exact ι_ne_zero rfl

/-- **F-S2 (the core).** The simplifier keeps the value, for any candidate it accepts. -/
theorem simp_value (x : FQpair k) : value (simp x) = value x := by
  unfold simp
  apply getD_value _ rfl
  intro z hz
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
  obtain ⟨g, _, n', hn, d', hd, hz⟩ := hz
  have en := checkedDiv_spec hn
  have ed := checkedDiv_spec hd
  have hg := ι_ne_zero_of_div hd (ι_ne_zero x.hd)
  rw [value_mkPair hz, value, ← en, ← ed, mul_div_mul_left _ _ hg]

theorem mulPlain_value (x y : FQpair k) : value (mulPlain x y) = value x * value y := by
  have hd : (pmul x.d y.d).val.isZero = false := by
    rw [← Bool.not_eq_true, ← ι_eq_zero_iff, ι_pmul]
    exact mul_ne_zero (ι_ne_zero x.hd) (ι_ne_zero y.hd)
  obtain ⟨z, hz⟩ := mkPair_some (n := pmul x.n y.n) hd
  unfold mulPlain
  rw [hz]
  simp only
  rw [simp_value, value_mkPair hz, ι_pmul, ι_pmul, value, value, div_mul_div_comm]

/-- **The product's value** (Henrici's, for any checked candidates; or the plain product). -/
theorem mul_value (x y : FQpair k) : value (mul x y) = value x * value y := by
  unfold mul
  split_ifs with h0
  · rw [value_zero]
    rcases Bool.or_eq_true_iff.mp h0 with h | h
    · rw [value_of_zero h, zero_mul]
    · rw [value_of_zero h, mul_zero]
  · apply getD_value _ (mulPlain_value x y)
    intro z hz
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
    obtain ⟨g1, _, g2, _, a, ha, b, hb, c', hc, d, hd, hz⟩ := hz
    have ea := checkedDiv_spec ha
    have eb := checkedDiv_spec hb
    have ec := checkedDiv_spec hc
    have ed := checkedDiv_spec hd
    have h1 := ι_ne_zero_of_div hb (ι_ne_zero y.hd)
    have h2 := ι_ne_zero_of_div hd (ι_ne_zero x.hd)
    have hb0 : ι b ≠ 0 := fun h => ι_ne_zero y.hd (by rw [← eb, h, mul_zero])
    have hd0 : ι d ≠ 0 := fun h => ι_ne_zero x.hd (by rw [← ed, h, mul_zero])
    rw [value_mkPair hz, ι_pmul, ι_pmul, value, value, ← ea, ← eb, ← ec, ← ed]
    field_simp

theorem addPlain_value (x y : FQpair k) : value (addPlain x y) = value x + value y := by
  have hd : (pmul x.d y.d).val.isZero = false := by
    rw [← Bool.not_eq_true, ← ι_eq_zero_iff, ι_pmul]
    exact mul_ne_zero (ι_ne_zero x.hd) (ι_ne_zero y.hd)
  obtain ⟨z, hz⟩ := mkPair_some (n := padd (pmul x.n y.d) (pmul y.n x.d)) hd
  unfold addPlain
  rw [hz]
  simp only
  rw [simp_value, value_mkPair hz, ι_padd, ι_pmul, ι_pmul, ι_pmul, value, value,
    div_add_div _ _ (ι_ne_zero x.hd) (ι_ne_zero y.hd)]
  ring

/-- **The sum's value** (Henrici's, for any checked candidates; or the plain sum). -/
theorem add_value (x y : FQpair k) : value (add x y) = value x + value y := by
  unfold add
  split_ifs with hx hy
  · rw [value_of_zero hx, zero_add]
  · rw [value_of_zero hy, add_zero]
  · apply getD_value _ (addPlain_value x y)
    intro z hz
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
    obtain ⟨g, _, xd, hxd, yd, hyd, g2, _, n', hn', xd', hxd', hz⟩ := hz
    have e1 := checkedDiv_spec hxd
    have e2 := checkedDiv_spec hyd
    have e3 := checkedDiv_spec hn'
    have e4 := checkedDiv_spec hxd'
    have hg := ι_ne_zero_of_div hxd (ι_ne_zero x.hd)
    have hg2 := ι_ne_zero_of_div hxd' (ι_ne_zero x.hd)
    have hxd0 : ι xd ≠ 0 := fun h => ι_ne_zero x.hd (by rw [← e1, h, mul_zero])
    have hyd0 : ι yd ≠ 0 := fun h => ι_ne_zero y.hd (by rw [← e2, h, mul_zero])
    have hxd'0 : ι xd' ≠ 0 := fun h => ι_ne_zero x.hd (by rw [← e4, h, mul_zero])
    rw [ι_padd, ι_pmul, ι_pmul] at e3
    rw [← e1] at e4
    -- x.d = g·xd = g2·xd', y.d = g·yd, g2·n' = x.n·yd + y.n·xd
    have ex : ι x.d = ι g * ι xd := e1.symm
    rw [value_mkPair hz, ι_pmul, value, value, ex, ← e2,
      div_add_div _ _ (mul_ne_zero hg hxd0) (mul_ne_zero hg hyd0),
      div_eq_div_iff (mul_ne_zero hxd'0 hyd0) (mul_ne_zero (mul_ne_zero hg hxd0) (mul_ne_zero hg hyd0))]
    apply mul_left_cancel₀ hg2
    linear_combination (ι g) ^ 2 * ι xd * ι yd * e3 -
      ι g * (ι x.n * ι yd + ι y.n * ι xd) * ι yd * e4

theorem neg_value (x : FQpair k) : value (neg x) = - value x := by
  simp [value, neg, ι_pneg, neg_div]

theorem inv_value (x : FQpair k) : value (inv x) = (value x)⁻¹ := by
  unfold inv
  split_ifs with h
  · simp [value, inv_div]
  · rw [value_zero, value_of_zero (by simpa using h), inv_zero]

/-- **F-S1a (proved; plan: P-S2–P-S4 and F-S2, then cross-multiplication).** Each operation
respects the relation. -/
theorem add_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (add x y) (add x' y') := by
  rw [r_iff] at *; rw [add_value, add_value, hx, hy]
theorem mul_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (mul x y) (mul x' y') := by
  rw [r_iff] at *; rw [mul_value, mul_value, hx, hy]
theorem neg_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (neg x) (neg x') := by
  rw [r_iff] at *; rw [neg_value, neg_value, hx]
theorem inv_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (inv x) (inv x') := by
  rw [r_iff] at *; rw [inv_value, inv_value, hx]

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

/-- **F-S1a (proved; plan: `relB_iff` gives `denK n₁ · denK d₂ = denK n₂ · denK d₁`, and both
denominators map to nonzero elements (`mkPair`'s zero test, P-S6, `denK` injective on `PolyK k`),
so `div_eq_div_iff`).** `toFrac` is well defined. -/
theorem toFrac_wd (x y : FQpair k) (h : (FQpair.setoid k).r x y) : toFracR x = toFracR y :=
  (FQpair.r_iff x y).mp h

/-- **F-D6.** -/
noncomputable def toFrac : FQ k → FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  Quotient.lift toFracR toFrac_wd

/-- **F-S1 (proved; plan: injectivity from cross-multiplication and `IsFractionRing`; each
equation from P-S2–P-S4 and F-S2, the casts from `den (c z) = C z`).** -/
theorem toFrac_mk (x : FQpair k) : toFrac (mk x) = FQpair.value x := rfl

theorem toFrac_injective : Function.Injective (toFrac (k := k)) := by
  intro a b h
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound ((FQpair.r_iff _ _).mpr h)
theorem toFrac_zero : toFrac (0 : FQ k) = 0 := FQpair.value_zero
theorem toFrac_one : toFrac (1 : FQ k) = 1 := FQpair.value_one
theorem toFrac_add (x y : FQ k) : toFrac (x + y) = toFrac x + toFrac y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact FQpair.add_value _ _
theorem toFrac_mul (x y : FQ k) : toFrac (x * y) = toFrac x * toFrac y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact FQpair.mul_value _ _
theorem toFrac_neg (x : FQ k) : toFrac (-x) = -toFrac x := by
  induction x using Quotient.ind
  exact FQpair.neg_value _
theorem toFrac_sub (x y : FQ k) : toFrac (x - y) = toFrac x - toFrac y := by
  show toFrac (x + -y) = _
  rw [toFrac_add, toFrac_neg, sub_eq_add_neg]
theorem toFrac_inv (x : FQ k) : toFrac x⁻¹ = (toFrac x)⁻¹ := by
  induction x using Quotient.ind
  exact FQpair.inv_value _
theorem toFrac_div (x y : FQ k) : toFrac (x / y) = toFrac x / toFrac y := by
  show toFrac (x * y⁻¹) = _
  rw [toFrac_mul, toFrac_inv, div_eq_mul_inv]
theorem toFrac_intCast (n : ℤ) : toFrac (n : FQ k) = n := by
  show FQpair.value (FQpair.ofInt n) = _
  simp [FQpair.value, FQpair.ofInt, FQpair.ι, FQpair.pone, denK_c, eq_intCast]
theorem toFrac_natCast (n : ℕ) : toFrac (n : FQ k) = n := by
  have := toFrac_intCast (k := k) (n : ℤ)
  rw [Int.cast_natCast] at this
  exact this
theorem toFrac_ratCast (q : ℚ) : toFrac (q : FQ k) = q := by
  show FQpair.value (FQpair.ofRat q) = _
  simp [FQpair.value, FQpair.ofRat, FQpair.ι, denK_c, eq_intCast, Rat.cast_def]
theorem toFrac_nnratCast (q : ℚ≥0) : toFrac (q : FQ k) = q := by
  rw [← Rat.cast_nnratCast]
  exact toFrac_ratCast (q : ℚ)
theorem toFrac_nsmul (n : ℕ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by
  show toFrac ((n : FQ k) * x) = _
  rw [toFrac_mul, toFrac_natCast, nsmul_eq_mul]
theorem toFrac_zsmul (n : ℤ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by
  show toFrac ((n : FQ k) * x) = _
  rw [toFrac_mul, toFrac_intCast, zsmul_eq_mul]
theorem toFrac_nnqsmul (q : ℚ≥0) (x : FQ k) : toFrac (q • x) = q • toFrac x := by
  show toFrac ((q : FQ k) * x) = _
  rw [toFrac_mul, toFrac_nnratCast, NNRat.smul_def]
theorem toFrac_qsmul (q : ℚ) (x : FQ k) : toFrac (q • x) = q • toFrac x := by
  show toFrac ((q : FQ k) * x) = _
  rw [toFrac_mul, toFrac_ratCast, Rat.smul_def]
theorem toFrac_npow (x : FQ k) (n : ℕ) : toFrac (x ^ n) = toFrac x ^ n := by
  induction x using Quotient.ind
  rename_i a
  show FQpair.value (FQpair.npow n a) = FQpair.value a ^ n
  induction n with
  | zero => exact FQpair.value_one
  | succ m ih => rw [FQpair.npow, FQpair.mul_value, ih, pow_succ, mul_comm]
theorem toFrac_zpow (x : FQ k) (n : ℤ) : toFrac (x ^ n) = toFrac x ^ n := by
  show toFrac (if 0 ≤ n then x ^ n.toNat else (x ^ n.natAbs)⁻¹) = _
  split_ifs with h
  · rw [toFrac_npow, ← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [toFrac_inv, toFrac_npow, ← zpow_natCast, Int.ofNat_natAbs_of_nonpos (by omega), zpow_neg,
      inv_inv]

end FQ

/-! ### Compiled fast power (fastpow F1; the lead, 2026-12-22)

`@[csimp]` lemmas, each a proved equality, so compiled code raises by repeated squaring with `FQpair.mul` (Henrici's
product): `O(log m)` products, each with its own checked gcds, instead of `m`. Exponents `0` and `1` run `npow` itself.
The `Pow` instances above are unchanged and are what proofs see (ADR 0047's pins, `Test/Adr47Statements.lean`);
`instPowIntSq` is the `ℤ` instance's body again, compiled after the `ℕ` `@[csimp]` so that it calls the fast power.
These come before `instField`, whose `npow` and `zpow` fields are compiled against them. -/

namespace FQpair
variable {k : ℕ}

/-- `xᵐ` by repeated squaring with `mul`. -/
def npowSq (m : ℕ) (x : FQpair k) : FQpair k :=
  if h : m ≤ 1 then npow m x else
    let y := npowSq (m / 2) x
    if m % 2 = 0 then mul y y else mul x (mul y y)
termination_by m
decreasing_by omega

theorem npow_value (m : ℕ) (x : FQpair k) : value (npow m x) = value x ^ m :=
  FQ.toFrac_npow (FQ.mk x) m

theorem npowSq_value (m : ℕ) (x : FQpair k) : value (npowSq m x) = value x ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [npowSq]
    split_ifs with h1 h2
    · exact npow_value m x
    · rw [mul_value, ih (m / 2) (by omega), ← pow_add]; congr 1; omega
    · rw [mul_value, mul_value, ih (m / 2) (by omega), ← pow_add, ← pow_succ']; congr 1; omega

theorem npowSq_resp {x x' : FQpair k} (m : ℕ) (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (npowSq m x) (npowSq m x') := by
  rw [r_iff] at *; rw [npowSq_value, npowSq_value, hx]

end FQpair

namespace FQ
variable {k : ℕ}

/-- `Pow ℕ` through `npowSq`. -/
@[instance_reducible] def instPowSq : Pow (FQ k) ℕ :=
  ⟨fun x m => Quotient.map (FQpair.npowSq m) (fun _ _ h => FQpair.npowSq_resp m h) x⟩

@[csimp] theorem instPowNat_eq_instPowSq : @FQ.instPowNat = @FQ.instPowSq := by
  funext k; show Pow.mk _ = Pow.mk _; congr; funext x m
  apply toFrac_injective
  induction x using Quotient.ind
  rename_i a
  exact (toFrac_npow (mk a) m).trans (FQpair.npowSq_value m a).symm

/-- The `ℤ` instance's body again, compiled after `instPowNat_eq_instPowSq` (so it calls `npowSq`). -/
@[instance_reducible] def instPowIntSq : Pow (FQ k) ℤ :=
  ⟨fun x z => if 0 ≤ z then x ^ z.toNat else (x ^ z.natAbs)⁻¹⟩

@[csimp] theorem instPowInt_eq_instPowIntSq : @FQ.instPowInt = @FQ.instPowIntSq := rfl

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

/-- **F-S4 (proved; plan: `toFrac` is an injective ring map into a field of characteristic 0).** -/
theorem charZero : CharZero (FQ k) := ⟨fun m n h => by
  have := congrArg toFrac h
  rw [toFrac_natCast, toFrac_natCast] at this
  exact_mod_cast this⟩
instance : CharZero (FQ k) := charZero

/-- **F-D8.** The parameter `cᵢ`. -/
def fvar (k : ℕ) (i : Fin (k + 1)) : FQ k :=
  mk ⟨⟨p i [(1, c 1)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩, ⟨1, c 1, [], rfl, by omega⟩⟩, i.isLt⟩,
    FQpair.pone, rfl⟩

end FQ

/-! ## F-S5: the `FQ` version of ADR 0039's S7 -/

/-- **F-S5 (proved; plan: `MvPolynomial.aeval γ` is injective (algebraic independence over `ℚ`,
hence over `ℤ`), so `IsFractionRing.lift` gives a field map out of `FractionRing`, composed with
`toFrac` (a ring map by F-S1)).** -/
theorem evalFQ_exists (k : ℕ) {C : Type*} [Field C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, ∀ i, κ (FQ.fvar k i) = γ i := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := ℤ) γ) := by
    intro p q h
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    apply hγ
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
    exact h
  let L := IsFractionRing.lift (K := FQpair.Fk k) (g := (MvPolynomial.aeval (R := ℤ) γ).toRingHom) hinj
  let T : FQ k →+* FQpair.Fk k :=
    { toFun := FQ.toFrac, map_one' := FQ.toFrac_one, map_mul' := FQ.toFrac_mul,
      map_zero' := FQ.toFrac_zero, map_add' := FQ.toFrac_add }
  refine ⟨L.comp T, fun i => ?_⟩
  show L (FQ.toFrac (FQ.fvar k i)) = γ i
  rw [FQ.fvar, FQ.toFrac_mk, FQpair.value, FQpair.ι, FQpair.ι, map_div₀,
    IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
  simp [denK, SP.den, SP.den.denT, FQpair.pone, hi]

/-- **F-S2.** The simplifier preserves the class, for any candidate it accepts. -/
theorem simp_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (FQpair.simp x) x :=
  (FQpair.r_iff _ _).mpr (FQpair.simp_value x)


end Risch.FF
