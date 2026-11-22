import Risch.Fac.Instances

/-!
# ADR 0052's tests (Appendix B of the signed-off draft v3, verbatim)

The specification's sanity tests (the scopes and runs that are not decoration; re-review H-1's
regression test; the `implemented_by` record), the interfaces' shapes, and F1's guards: `factorQ`,
`zcertOf`, Berlekamp, Rabin, Hensel, through `FactorSystem ℚ` and `IrrCertSystem ℚ ZCert` too, with
negative controls.
-/


namespace Risch.AlgC.T52
open CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

/-! ## A. The specification: sanity (the scope `S` and the run are not vacuous decoration) -/

-- refusal meanings depend on the scope (re-review H-1): `.outOfScope` claims `¬ S inp`
example (S : AlgInput → Prop) (inp : AlgInput) :
    (AlgRefuse.invalidCurve.Meaning S inp = (inp.C.Valid = false)) ∧
    (AlgRefuse.reducible.Meaning S inp = ¬ Irreducible inp.C.toPolyK) ∧
    (AlgRefuse.zeroDenominator.Meaning S inp = (inp.den = 0)) ∧
    (AlgRefuse.outOfScope.Meaning S inp = ¬ S inp) := ⟨rfl, rfl, rfl, rfl⟩

-- the run that refuses everything with `.outOfScope` is refuted on the full scope: there
-- `.outOfScope` is never true, so the final run must give true validity reasons
example : (default : AlgInput).C.Valid = false := by decide
example : ¬ CompleteOn (fun _ => True) (fun _ => .refused .outOfScope) := fun h =>
  h.refused_meaning default .outOfScope rfl trivial

/-- The computable refuse-everything run (re-review H-1's fix probe): true reasons where it can
tell without deciding irreducibility, `.outOfScope` otherwise. -/
def refuseComp (inp : AlgInput) : AlgResult inp :=
  if inp.C.Valid = false then .refused .invalidCurve
  else if inp.den = 0 then .refused .zeroDenominator
  else .refused .outOfScope
#guard match refuseComp default with | .refused .invalidCurve => true | _ => false

-- under v3's meanings it is complete on the empty scope with no irreducibility decision (under
-- v2's it was refuted there, on `y² = 0`): the empty scope is excluded by rule R1, not by meanings
example : CompleteOn (fun _ => False) refuseComp where
  sound := fun inp _ _ _ _ _ _ _ _ _ _ => by unfold refuseComp; split_ifs <;> trivial
  total := fun _ _ hs => hs.elim
  refused_of_invalid := fun inp _ => by unfold refuseComp; split_ifs <;> exact ⟨_, rfl⟩
  refused_meaning := fun inp why h => by
    unfold refuseComp at h
    split_ifs at h <;> cases h <;> simp_all [AlgRefuse.Meaning]

-- a scope disjoint from `Valid` (re-review L-2) obeys R1 and is the empty scope in disguise:
-- the same run is "complete" on it. R1 requires valid in-scope inputs the run answers
example : CompleteOn (fun inp => inp.den = 0) refuseComp where
  sound := fun inp _ _ _ _ _ _ _ _ _ _ => by unfold refuseComp; split_ifs <;> trivial
  total := fun _ hv hs => absurd hs hv.2.2
  refused_of_invalid := fun inp _ => by unfold refuseComp; split_ifs <;> exact ⟨_, rfl⟩
  refused_meaning := fun inp why h => by
    unfold refuseComp at h
    split_ifs at h <;> cases h <;> simp_all [AlgRefuse.Meaning]

/-- Does the answer say "reducible"? -/
def saysReducible {inp : AlgInput} : AlgResult inp → Bool
  | .refused .reducible => true
  | _ => false

/-- **Regression test for re-review H-1.** Within its scope, a complete run decides
irreducibility of `f` over `ℚ(x)` on inputs with a valid curve shape and a nonzero denominator
(as the later-obligations row says: a milestone decides `Valid` on its scope). Under v2 this held
without `S inp`, for every `S`. -/
theorem completeOn_decides_irreducible (S : AlgInput → Prop)
    (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run) (inp : AlgInput)
    (hs : S inp) (hc : inp.C.Valid = true) (hd : inp.den ≠ 0) :
    saysReducible (run inp) = true ↔ ¬ Irreducible inp.C.toPolyK := by
  constructor
  · intro hr
    have hr : run inp = .refused .reducible := by
      revert hr; generalize run inp = r; intro hr
      match r, hr with
      | .refused .reducible, _ => rfl
    exact h.refused_meaning inp _ hr
  · intro hn
    have hinv : ¬ inp.Valid := fun hv => hn hv.2.1
    obtain ⟨why, hw⟩ := h.refused_of_invalid inp hinv
    have hm := h.refused_meaning inp why hw
    rw [hw]
    cases why with
    | invalidCurve => simp [AlgRefuse.Meaning, hc] at hm
    | reducible => rfl
    | zeroDenominator => exact absurd hm hd
    | outOfScope => exact absurd hs hm

-- outside the scope nothing is decided: `y² = 0` (a valid curve shape, reducible over `ℚ(x)`)
-- gets `.outOfScope` from `refuseComp`, complete on the empty scope (the regression's other side)
def ySq : AlgInput := ⟨⟨2, [0, 0]⟩, [1], 1⟩
theorem ySq_reducible : ¬ Irreducible ySq.C.toPolyK := by
  have h : ySq.C.toPolyK = Polynomial.X * Polynomial.X := by
    simp [ySq, Curve.toPolyK, Curve.toPoly, Finset.sum_range_succ, pow_two]
  rw [h]
  exact fun hi => (hi.isUnit_or_isUnit rfl).elim Polynomial.not_isUnit_X Polynomial.not_isUnit_X
example : ySq.C.Valid = true ∧ ySq.den ≠ 0 ∧ saysReducible (refuseComp ySq) = false ∧
    ¬ Irreducible ySq.C.toPolyK := ⟨by decide, by decide, by decide, ySq_reducible⟩

open Classical in
/-- A run that refuses everything, each time with a true reason (classical, hence noncomputable). -/
noncomputable def refuseAll (inp : AlgInput) : AlgResult inp :=
  if inp.C.Valid = false then .refused .invalidCurve
  else if ¬ Irreducible inp.C.toPolyK then .refused .reducible
  else if inp.den = 0 then .refused .zeroDenominator
  else .refused .outOfScope

-- noncomputable: `#guard`/`#eval` on it are refused (rule R2; `N3.lean`, `N4.lean`)
theorem refuseAll_meaning (inp : AlgInput) (why : AlgRefuse) (h : refuseAll inp = .refused why) :
    why.Meaning (fun _ => False) inp := by
  unfold refuseAll at h
  split_ifs at h <;> cases h <;> simp_all [AlgRefuse.Meaning]
example : CompleteOn (fun _ => False) refuseAll where
  sound := fun inp _ _ _ _ _ _ _ _ _ _ => by
    unfold refuseAll; split_ifs <;> trivial
  total := fun _ _ hs => hs.elim
  refused_of_invalid := fun inp _ => by
    unfold refuseAll; split_ifs <;> exact ⟨_, rfl⟩
  refused_meaning := refuseAll_meaning

-- the run-defined scope (review M-2): from the empty scope, every sound run that refuses invalid
-- input with true reasons is "complete on its own success set". Rule R1 forbids such scopes
example (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn (fun _ => False) run) :
    CompleteOn (fun inp => ∀ why, run inp ≠ .refused why) run :=
  { h with
    total := fun _ _ hs => hs
    refused_meaning := fun inp why hr => by
      cases why with
      | outOfScope => exact fun hs => hs _ hr
      | _ => exact h.refused_meaning inp _ hr }

-- the permanent record of re-review M-1: `@[implemented_by]` makes `#guard` test other code than
-- the theorems are about (the guard sees `fakeImpl`, the kernel sees the classical body). Rule R2
-- forbids both attributes in `Risch/` (`scripts/check_no_implemented_by.py`, whose self-test
-- `scripts/test_preflight.sh` case 10 is this run)
noncomputable def choiceBody (inp : AlgInput) : AlgResult inp := refuseAll inp
def fakeImpl (inp : AlgInput) : AlgResult inp := .notElementary
@[implemented_by fakeImpl] def runIB (inp : AlgInput) : AlgResult inp := choiceBody inp
#guard match runIB default with | .notElementary => true | _ => false
example : runIB default = .refused .invalidCurve := by
  have : (default : AlgInput).C.Valid = false := by decide
  unfold runIB choiceBody refuseAll; simp [this]

-- an explicit constant field (review M-1, semantic since v3: re-review L-1): `μ = 0` (every `ρ` a
-- root) is not irreducible, so an `integral` answer with `μ = 0` never holds
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (v : AElt)
    (logs : List (PQ × AElt)) : ¬ (AlgResult.integral ⟨0, v, logs⟩ : AlgResult inp).Holds R :=
  fun h => (not_irreducible_zero (M := Polynomial ℚ))
    (by have := h.2.1; rwa [CPolynomial.toPoly_zero] at this)

-- refusals hold vacuously in a realization (their meaning is `CompleteOn.refused_meaning`)
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (AlgResult.refused .outOfScope : AlgResult inp).Holds R := trivial

-- the meaning, pinned (a change to A-D3, A-D5 or A-D6 stops these compiling: the proofs-on mutants)
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (AlgResult.notElementary : AlgResult inp).Holds R =
      ¬ Risch.HasElementaryIntegralAnyConstants L R.gVal := rfl
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider) :
    (AlgResult.integral a : AlgResult inp).Holds R =
      ((CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) ∧
        ∃ ρ : Ck, cval ρ a.μ = 0 ∧ R.kx ρ a.v.den ≠ 0 ∧
        (∀ cu ∈ a.logs, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
        R.gVal = (R.eval ρ a.v)′ + (a.logs.map fun cu =>
          algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum) := rfl
example (inp : AlgInput) : inp.Valid = (inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0) := rfl
example (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run)
    (inp : AlgInput) (hv : inp.Valid) (hs : S inp) (why : AlgRefuse) : run inp ≠ .refused why :=
  h.total inp hv hs why
example (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run)
    (inp : AlgInput) (hv : ¬ inp.Valid) : ∃ why, run inp = .refused why :=
  h.refused_of_invalid inp hv
example (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run)
    (inp : AlgInput) (why : AlgRefuse) (hr : run inp = .refused why) : why.Meaning S inp :=
  h.refused_meaning inp why hr

/-! ## B. The systems' shapes, pinned -/

-- the producer's witness decides irreducibility of a monic `g` (review M-4)
example {K W : Type} [Field K] [BEq K] [LawfulBEq K] (S : IrrCertSystem K W) (g : Poly K)
    (hg : g.leadingCoeff = 1) :
    S.check g (S.produce g) = true ↔ Irreducible (CPolynomial.toPoly g) :=
  ⟨S.sound g _, S.complete g hg⟩

-- the structures alone do not make a service computable (re-review M-2): a classical instance
-- exists for every field. Rule R2 covers instances: `#guard` through this one is refused
-- (`N5.lean`), so it cannot pass a statement check
open Classical in
noncomputable def classicalIrr (K : Type) [Field K] [BEq K] [LawfulBEq K] :
    IrrCertSystem K Unit where
  check g _ := decide (Irreducible (CPolynomial.toPoly g))
  produce _ := ()
  sound _ _ h := of_decide_eq_true h
  complete _ _ h := decide_eq_true h

-- F2's obligation is a family over number fields (B-D3), and its irreducibility half follows
example (F : FactorDeliverable) : IrrCertDeliverable (fun _ => Unit) := fun P _ => (F P).toIrrCert

-- F1's implementations are instances of the interfaces (decision 5), and run through them
example : irrCertSystemQ.check = checkIrrZ ∧ irrCertSystemQ.produce = zcertOf := ⟨rfl, rfl⟩
example : factorSystemQ.factor = factorQ := rfl

/-! ## C. F1: factorization over `ℚ` -/

def x : PQ := pX
def q (cs : List ℚ) : PQ := ofList cs

-- through the interfaces (decision 5): F1 run as `FactorSystem ℚ` and `IrrCertSystem ℚ ZCert`
#guard (factorSystemQ.factor (q [6, 0, -5, 0, 1])).length == 2
#guard irrCertSystemQ.check (q [1, 0, 0, 0, 1]) (irrCertSystemQ.produce (q [1, 0, 0, 0, 1]))
#guard !irrCertSystemQ.check (q [4, 0, 0, 0, 1]) (irrCertSystemQ.produce (q [4, 0, 0, 0, 1]))
-- B-S3 on ℚ: irreducibility from the factorization service (x⁴ + 1 passes; x⁴ + 4, 0, a
-- square do not)
#guard factorSystemQ.toIrrCert.check (q [1, 0, 0, 0, 1]) ()
#guard !factorSystemQ.toIrrCert.check (q [4, 0, 0, 0, 1]) ()
#guard !factorSystemQ.toIrrCert.check 0 () && !factorSystemQ.toIrrCert.check (q [1, 0, 2, 0, 1]) ()

-- count, product and certificates
def checkF (g : PQ) (nfac : ℕ) : Bool :=
  let fs := factorQ g
  fs.length == nfac && expandF g.leadingCoeff fs == g &&
  fs.all (fun qe => qe.1.leadingCoeff == 1 && checkIrrZ qe.1 (zcertOf qe.1))

#guard checkF (q [-2, 0, 1]) 1                                   -- x² − 2
#guard checkF (q [1, 0, 0, 0, 1]) 1                              -- x⁴ + 1: splits mod every p
#guard checkF (q [1, 0, -10, 0, 1]) 1                            -- x⁴ − 10x² + 1 (Swinnerton-Dyer)
#guard checkF (q [6, 0, -5, 0, 1]) 2                             -- (x² − 2)(x² − 3)
#guard checkF (q [-1, 0, 0, 0, 0, 0, 1]) 4                       -- x⁶ − 1
#guard checkF (q [-2, 0, 0, 0, 0, 0, 0, 0, 1]) 1                 -- x⁸ − 2 (Eisenstein)
#guard checkF (q [1, -1, 0, 1, -1, 1, 0, -1, 1]) 1               -- Φ₁₅
#guard checkF (q [-1/2, 0, 2]) 2                                 -- 2x² − 1/2 = 2(x − 1/2)(x + 1/2)
#guard checkF (q [2, -3, 0, 1]) 2                                -- (x − 1)²(x + 2)
#guard (factorQ (q [2, -3, 0, 1])).map (·.2) == [1, 2]          -- multiplicities from Yun
#guard checkF (q [1, 0, 2, 0, 1]) 1                              -- (x² + 1)²: one factor, e = 2
#guard (factorQ (q [1, 0, 2, 0, 1])).map (·.2) == [2]
#guard checkF (q [-6, 11, -6, 1]) 3                              -- (x − 1)(x − 2)(x − 3)
#guard checkF (q [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) 2           -- x¹⁰ + 1 = (x² + 1)·Φ₂₀
#guard factorQ 0 == [] && factorQ (q [5]) == []                  -- zero; a constant
#guard checkF (q [1, 0, 0, 1, 0, 0, 1]) 1                        -- Φ₉: degree 6 = 2·3

-- the producer's certificate passes on irreducibles (F-S4) ...
#guard checkIrrZ (q [1, 0, 0, 0, 1]) (zcertOf (q [1, 0, 0, 0, 1]))
#guard checkIrrZ (q [1, 0, -10, 0, 1]) (zcertOf (q [1, 0, -10, 0, 1]))
#guard checkIrrZ (q [1/4, 0, 0, 1]) (zcertOf (q [1/4, 0, 0, 1]))   -- x³ + 1/4 (scale D = 4)
#guard checkIrrZ (q [-2, 0, 1]) (zcertOf (q [-2, 0, 1]))           -- an answer's μ = z² − 2 (M-1)
-- the pattern factorization's factors are the lifts (review L-3)
#guard let c := zcertOf (q [1, 0, -10, 0, 1]); c.pats.map (·.facs) == [c.lifts] && 2 ≤ c.lifts.length
-- ... and fails on reducibles (negative controls: the producer cannot certify a false claim)
#guard !checkIrrZ (q [-1, 0, 1]) (zcertOf (q [-1, 0, 1]))
#guard !checkIrrZ (q [6, 0, -5, 0, 1]) (zcertOf (q [6, 0, -5, 0, 1]))
#guard !checkIrrZ (q [4, 0, 0, 0, 1]) (zcertOf (q [4, 0, 0, 0, 1]))   -- x⁴ + 4 = (x²+2x+2)(x²−2x+2)

-- Berlekamp mod 5 and 7, and its Rabin witnesses (F-S1, F-S2)
section
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])).length == 2            -- x⁴ + 1 ≡ (x² + 2)(x² + 3)
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])).prod == toFp 5 [1, 0, 0, 0, 1]
#guard (berlekamp 7 (toFp 7 [1, 0, 0, 0, 1])).length == 2
#guard (berlekamp 7 (toFp 7 [-1, 0, 0, 0, 0, 0, 1])).length == 6      -- x⁶ − 1 splits over 𝔽₇
#guard (berlekamp 5 (toFp 5 [2, 0, 1])).length == 1                  -- x² + 2 irreducible mod 5
-- F-S1's degenerate case `f = 1` (review H-1): excluded by `1 ≤ natDegree`, since `1` is no product
-- of irreducibles in the statement's sense
#guard berlekamp 5 1 == [1]
-- Rabin witnesses for a degree with two prime factors (Φ₉ is irreducible mod 5, degree 6)
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 1, 0, 0, 1])).length == 1
#guard rabinCheck 5 (toFp 5 [1, 0, 0, 1, 0, 0, 1]) 6 (rabinWit 5 (toFp 5 [1, 0, 0, 1, 0, 0, 1]))
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])).all fun g => rabinCheck 5 g g.natDegree (rabinWit 5 g)
-- `fmonic` makes monic (a direct test: its call sites only see monic input, so mutant M15 is
-- invisible to the factorization guards); Berlekamp on a non-monic input returns monic factors
#guard (fmonic 5 (toFp 5 [1, 2])).leadingCoeff == 1 && fmonic 5 (toFp 5 [1, 2]) == toFp 5 [3, 1]
#guard (berlekamp 5 (toFp 5 [2, 0, 0, 0, 2])).all fun g => g.leadingCoeff == 1
-- control: a reducible polynomial has no passing Rabin witness from `rabinWit`
#guard !rabinCheck 5 (toFp 5 [1, 0, 0, 0, 1]) 4 (rabinWit 5 (toFp 5 [1, 0, 0, 0, 1]))
-- Hensel to 5³: lifts reduce to the factors and multiply to f mod 125 (F-S3)
instance : Fact (1 < 5 ^ 3) := ⟨by norm_num⟩
#guard let gs := berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])
  let ls := henselAll 5 3 gs.length [1, 0, 0, 0, 1] gs
  (ls.map (polyZ (5 ^ 3))).prod == polyZ (5 ^ 3) [1, 0, 0, 0, 1] &&
    (ls.zip gs).all fun lg => polyZ 5 lg.1 == lg.2
end

end Risch.AlgC.T52
