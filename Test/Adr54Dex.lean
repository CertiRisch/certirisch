import Risch.AlgC.M1.PrinThm
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054 amendment D: M1-S11's permanent controls, and `prinOf` on `fibreOfN` supports

**Permanent negative controls** (amendment D items 1–2), the theorems of amendment C's targeted
review (`~/scratch/review-adr54C/ProbeS11.lean`, verbatim except the namespace): M1-S11 as first
signed off is false.
- `checkPrinP_nil_false`: with `mE = ⟨[], []⟩` (the first text's zero divisor) `checkPrinP` fails on
  every support passing `checkSuppP`; `prinOf_spec_false`: so the first text's two conjuncts
  contradict each other at `D = 0`. Amendment D uses `Mults.zeroOn s`.
- `fib3_no_pcert`: on the precision-3 witness at infinity no certificate passes for `D = E = 0`; so
  M1-S11 needs a precision hypothesis (`precP`).

**Guards** (rule R2; amendment D's sanity cases (B)–(C) with the run's `fibreOfN` in place of the
review's hand-extended witnesses): `y² = x³ + 1` over `x = 2` (`y = ±3`).
- (B) `a = (x − 2)⁻³`, (C) `a = (x − 2)³`: `precPFin` and `prinOf` fail at precision 2–3 and pass at
  4–5, and every answer passes `checkPrinP` (the self-check, M1-S11's first conjunct).
- `3P₊ − 3P₋` is principal, `prinOf` answers; `P₊ − P₋` is not (honest `none` with `precP` true,
  M1-S11's second conjunct read backwards); `D = 0` answers.
-/

namespace Risch.AlgC.M1.T54D
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.F2

/-! ## The review's controls (amendment C's targeted review, verbatim) -/

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
abbrev C3 : Curve := sup 2 (q [1, 0, 0, 1])
/-- The run's own support on `y² = x³ + 1`. -/
def s3 : WSupp := ⟨[], fibreInfOf C3⟩

/-- The zero multiplicities of `s`'s shape. -/
def zeroM (s : WSupp) : Mults := ⟨s.fins.map fun f => f.places.map fun _ => 0, s.inf.places.map fun _ => 0⟩

-- the support passes; `⟨[], []⟩` is not a multiplicity vector of its shape, `zeroM` is
#guard checkSuppP C3 s3
#guard (fibreInfOf C3).places.length == 1
#guard !checkMults s3 ⟨[], []⟩
#guard checkMults s3 (zeroM s3)
-- the honest certificate of `a = 1` (`D = E = 0`): passes with `mE = zeroM s`, fails with S11's `⟨[], []⟩`
#guard checkPrinP C3 s3 (zeroM s3) (zeroM s3) ⟨[1, 0], [], [1, 0], []⟩
#guard !checkPrinP C3 s3 (zeroM s3) ⟨[], []⟩ ⟨[1, 0], [], [1, 0], []⟩

/-- `checkPrinP C s mD ⟨[], []⟩ pc` is false on **every** support passing `checkSuppP` (the fibre at
infinity has a place, and `checkMults s ⟨[], []⟩` asks for none). -/
theorem checkPrinP_nil_false (C : Curve) (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults)
    (pc : PCert) : checkPrinP C s mD ⟨[], []⟩ pc = false := by
  have hsup : superM1 C = true := by
    simp only [checkSuppP, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1.1
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hsup
  have hf : checkFibre C.atInf (biInf C) s.inf = true := by
    simp only [checkSuppP, Bool.and_eq_true] at hs; exact hs.1.1.2
  have hne : s.inf.places ≠ [] := by
    intro h0
    dsimp only [checkFibre] at hf
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
    have h5 := hf.1.1.2
    rw [h0, List.map_nil, List.sum_nil, beq_iff_eq] at h5
    have h' : C.atInf.n = C.n := rfl
    omega
  have hm : checkMults s ⟨[], []⟩ = false := by
    have h6 : (([] : List ℤ).length == s.inf.places.length) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hne (List.eq_nil_of_length_eq_zero h.symm)
    unfold checkMults; dsimp only; rw [h6, Bool.and_false]
  simp [checkPrinP, hm]

lemma mem_zero (fs : List FibreW) (wk : PlaceW × ℤ)
    (h : wk ∈ (fs.zip (fs.map fun f => f.places.map fun _ => (0 : ℤ))).flatMap fun fm => fm.1.places.zip fm.2) :
    wk.2 = 0 := by
  induction fs with
  | nil => simp at h
  | cons f fs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · rw [List.zip_map_right, List.mem_map] at h; obtain ⟨_, -, rfl⟩ := h; rfl
    · exact ih h

/-- **M1-S11 as signed off is false**, for any body of `prinOf`: at every support passing
`checkSuppP`, with the zero multiplicities (`D = 0`, principal with `a = 1`), its two conjuncts
contradict each other. -/
theorem prinOf_spec_false (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp)
    (hs : checkSuppP C s = true) (o : Option PCert) :
    ¬ ((∀ pc, o = some pc → checkPrinP C s (zeroM s) ⟨[], []⟩ pc = true) ∧
      ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s (zeroM s) ∧ PrincipalRel C E 0 a) →
        o.isSome)) := by
  rintro ⟨h1, h2⟩
  have hw : wdivFun C s (zeroM s) = 0 := by
    funext p
    cases p with
    | inl v =>
      simp only [wdivFun, zeroM, Pi.zero_apply]
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨wk, hwk, rfl⟩ := hx
      rw [mem_zero s.fins wk hwk]
      simp
    | inr w =>
      simp only [wdivFun, zeroM, Pi.zero_apply, List.zip_map_right, List.map_map]
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨w', -, rfl⟩ := hx
      simp
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 (h2 ⟨0, 1, by rw [hw]; rfl,
    one_ne_zero, fun p => by cases p <;> simp [Place.val]⟩)
  have := h1 pc hpc
  rw [checkPrinP_nil_false C s hs] at this
  exact Bool.false_ne_true this

/-! ## With `mE` fixed to `zeroM s`: the precision flaw (amendment A M-1's, at `checkPrinP`) -/

/-- The precision-3 witness at infinity (amendment A item 3), as in `Test/Adr54.lean`. -/
def fib3 : FibreW := ⟨pX, [infWOf { infData C3 with E := 0 }], []⟩
#guard checkSuppP C3 ⟨[], fib3⟩
#guard checkMults ⟨[], fib3⟩ ⟨[], [0]⟩
-- the honest certificate of `a = 1` fails on it, and passes on the run's support (above)
#guard !checkPrinP C3 ⟨[], fib3⟩ ⟨[], [0]⟩ ⟨[], [0]⟩ ⟨[1, 0], [], [1, 0], []⟩

/-- **No certificate at all** passes `checkPrinP` for `D = E = 0` on the precision-3 support:
`ordInf` returns `k − e·S` with `k < N = 3`, `e = 2` and `S ≥ E·(n − 1) = 2`, never `0`. So M1-S11
with `mE` corrected is still false at supports passing `checkSuppP` (it needs amendment A's
precision hypothesis). -/
theorem fib3_no_pcert (pc : PCert) :
    checkPrinP C3 ⟨[], fib3⟩ ⟨[], [0]⟩ ⟨[], [0]⟩ pc = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  set w := infWOf { infData C3 with E := 0 }
  have hpl : fib3.places = [w] := rfl
  set δ := piPow [] pc.aexp
  have hord : ordInf C3 (powB C3.n) δ w pc.u = some 0 := by
    simp only [checkPrinP, Bool.and_eq_true] at h
    have h2 := h.2
    simp only [show (fib3).places = [w] from rfl, List.zip_cons_cons, List.zip_nil_left,
      List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at h2
    simpa using h2
  have h1 : C3.infExp = 2 := by decide +kernel
  have h2 : w.e = 2 := by decide +kernel
  have h3 : w.ys.length = 3 := by decide +kernel
  have h4 : C3.n = 2 := rfl
  set S := (infCoords C3 (powB C3.n) (pc.u.map fun c => [c]) δ [0]).1
  have hS : (C3.infExp : ℤ) * ((C3.n : ℤ) - 1) ≤ S := by
    have hδ : δ = 1 := rfl
    have hQ : (δ * denExcept (powB C3.n) C3.n C3.n).natDegree = 0 := by
      rw [hδ, denExcept_powB, one_mul, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_one,
        Polynomial.natDegree_one]
    simp only [S, infCoords, hQ]
    have hj : (0 : ℕ) < C3.n := by rw [h4]; norm_num
    refine le_trans ?_ (le_foldl_max_getD _ C3.n 0 hj)
    beta_reduce
    simp only [List.map_map, getD_map_range _ _ hj, Function.comp, Nat.cast_zero, sub_zero]
    have hK := (le_foldl_max' (List.range C3.n) (fun i => (lget (numPolyL (powB C3.n) C3.n
      (colN (pc.u.map fun c => [c]) C3.n 0)) i).natDegree + C3.infExp * i) 0).2 (C3.n - 1)
      (List.mem_range.2 (by rw [h4]; norm_num))
    rw [h1, h4] at hK ⊢
    simp only [List.getD_cons_zero]
    push_cast
    omega
  simp only [ordInf] at hord
  split_ifs at hord with hk
  simp only [Option.some.injEq] at hord
  rw [h1, h4] at hS
  simp only [h2, h3] at hord hk
  change (_ : ℤ) - 2 * S = 0 at hord
  omega


#print axioms checkPrinP_nil_false
#print axioms prinOf_spec_false
#print axioms fib3_no_pcert

/-! ## `prinOf` on the run's `fibreOfN` supports -/

def sN (N : ℕ) : WSupp := ⟨[fibreOfN factorSystemNF C3 (q [-2, 1]) N], fibreInfOf C3⟩

/-- `prinOf`'s answer passes the self-check, or is `none`. -/
def answers (s : WSupp) (mD : Mults) : Option Bool :=
  (prinOf C3 s mD).map fun pc => checkPrinP C3 s mD (Mults.zeroOn s) pc

#guard (List.range 4).all fun i => checkSuppP C3 (sN (i + 2))
-- (B) `a = (x − 2)⁻³`: `D = −3P₋ − 3P₊ + 6∞`
#guard [2, 3, 4, 5].map (fun N => precP C3 (sN N) ⟨[[-3, -3]], [6]⟩) == [false, false, true, true]
#guard [2, 3, 4, 5].map (fun N => answers (sN N) ⟨[[-3, -3]], [6]⟩) == [none, none, some true, some true]
-- (C) `a = (x − 2)³`: `D = 3P₋ + 3P₊ − 6∞`
#guard [2, 3, 4, 5].map (fun N => precP C3 (sN N) ⟨[[3, 3]], [-6]⟩) == [false, false, true, true]
#guard [2, 3, 4, 5].map (fun N => answers (sN N) ⟨[[3, 3]], [-6]⟩) == [none, none, some true, some true]
-- principal and not: `3P₊ − 3P₋` (order 3 in the Jacobian), `P₊ − P₋`, and `D = 0`
#guard precP C3 (sN 8) ⟨[[3, -3]], [0]⟩ && answers (sN 8) ⟨[[3, -3]], [0]⟩ == some true
#guard precP C3 (sN 8) ⟨[[1, -1]], [0]⟩ && answers (sN 8) ⟨[[1, -1]], [0]⟩ == none
#guard answers (sN 2) ⟨[[0, 0]], [0]⟩ == some true
-- the certificates' clearing exponents (`δ = (x − 2)^A`)
#guard ((prinOf C3 (sN 4) ⟨[[-3, -3]], [6]⟩).map fun pc => (pc.aexp, pc.aexp')) == some ([3], [0])
#guard ((prinOf C3 (sN 4) ⟨[[3, 3]], [-6]⟩).map fun pc => (pc.aexp, pc.aexp')) == some ([0], [3])

end Risch.AlgC.M1.T54D
