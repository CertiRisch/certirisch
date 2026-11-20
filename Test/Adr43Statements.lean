import Risch

/-!
# ADR 0043's signed-off statements, machine-checked against the repository

The statements of ADR 0043 (GI5b; signed off by the lead as draft v2, 2026-11-20), Appendix A:
GI5b-S1, S2, S2b, S3, S3b, S4, S5, S6, S7, S8, S9 (all of them), and the body of
GI5b-D4's `GResult5b.logPartVal` (S9's conclusion), pinned by `rfl`. Each statement copy is the signed-off text,
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0035's check; the statements over `Ck`, `L` are
universe-polymorphic, so `type_of%` compares both at universe `0`). If a repository statement
drifts from its signed-off text, this file stops compiling. Negative control:
`scripts/test_adr43_statements.py`. Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"


namespace Adr43Check

open Risch Risch.GC Risch.GCInt CompPoly
open scoped Differential

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

-- GReal.ldZ_eval (GI5b-S1): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem GReal.ldZ_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true)
    {α : Ck} (hα : α ∈ rootsZ Ck rt.R) :
    R.uValZ c.B c.s rt α ≠ 0 ∧
      R.eValZ c.B (ldZ inp.C.n c rt) α = Differential.logDeriv (R.uValZ c.B c.s rt α) := by
  exact _root_.Risch.GCInt.GReal.ldZ_eval (R := R) (c := c) (hc := hc) (hd := hd) (rt := rt) (hp := hp) (α := α) (hα := hα)

example : type_of% @GReal.ldZ_eval.{0} = type_of% @_root_.Risch.GCInt.GReal.ldZ_eval.{0} := rfl
#same_binders GReal.ldZ_eval _root_.Risch.GCInt.GReal.ldZ_eval

-- GReal.ldTrace_eval (GI5b-S2): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem GReal.ldTrace_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true) :
    R.eVal c.B (ldTrace inp.C.n c rt) = R.rootPart c rt := by
  exact _root_.Risch.GCInt.GReal.ldTrace_eval (R := R) (c := c) (hc := hc) (hd := hd) (rt := rt) (hp := hp)

example : type_of% @GReal.ldTrace_eval.{0} = type_of% @_root_.Risch.GCInt.GReal.ldTrace_eval.{0} := rfl
#same_binders GReal.ldTrace_eval _root_.Risch.GCInt.GReal.ldTrace_eval

-- GReal.eVal_remGB (GI5b-S2b): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem GReal.eVal_remGB (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (ts : List LogTerm) (rts : List RootTerm)
    (hinv : (ts.all fun t => checkInv inp.C c t.pc) = true)
    (hroot : (rts.all fun rt => checkRoot inp.C c rt) = true) :
    (∀ t ∈ ts, R.uVal c.B c.s t.pc ≠ 0) ∧
      (∀ rt ∈ rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B c.s rt α ≠ 0) ∧
      R.eVal c.B (remGB inp.C.n c ts rts) =
        R.gVal - R.logPart c (ts.map LogTerm.out) - (rts.map (R.rootPart c)).sum := by
  exact _root_.Risch.GCInt.GReal.eVal_remGB (R := R) (c := c) (hc := hc) (hs := hs) (hh := hh) (ts := ts) (rts := rts) (hinv := hinv) (hroot := hroot)

example : type_of% @GReal.eVal_remGB.{0} = type_of% @_root_.Risch.GCInt.GReal.eVal_remGB.{0} := rfl
#same_binders GReal.eVal_remGB _root_.Risch.GCInt.GReal.eVal_remGB

-- rischGC5b_sound (GI5b-S3): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_sound (prod : GInput → GCert5b) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC5b prod inp).Holds R := by
  exact _root_.Risch.GCInt.rischGC5b_sound (prod := prod) (inp := inp) (R := R)

example : type_of% @rischGC5b_sound.{0} = type_of% @_root_.Risch.GCInt.rischGC5b_sound.{0} := rfl
#same_binders rischGC5b_sound _root_.Risch.GCInt.rischGC5b_sound

-- GResult5b.Holds.elementary (GI5b-S3b): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem GResult5b.Holds.elementary (R : GReal inp Ck L) {c : GCert} {ts : List (ℚ × PCert)}
    {rts : List RootTerm} (h : (GResult5b.integral (inp := inp) c ts rts).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  exact _root_.Risch.GCInt.GResult5b.Holds.elementary (R := R) (c := c) (ts := ts) (rts := rts) (h := h)

example : type_of% @GResult5b.Holds.elementary.{0} = type_of% @_root_.Risch.GCInt.GResult5b.Holds.elementary.{0} := rfl
#same_binders GResult5b.Holds.elementary _root_.Risch.GCInt.GResult5b.Holds.elementary

-- rischGC5b_conservative (GI5b-S4): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_conservative (prod : GInput → GCert5b) (inp : GInput)
    (h : ∀ A, rischGC5 (fun i => (prod i).c5) inp ≠ .refused (.residuesIrrational A)) :
    rischGC5b prod inp = .gi5a (rischGC5 (fun i => (prod i).c5) inp) := by
  exact _root_.Risch.GCInt.rischGC5b_conservative (prod := prod) (inp := inp) (h := h)

example : type_of% @rischGC5b_conservative = type_of% @_root_.Risch.GCInt.rischGC5b_conservative := rfl
#same_binders rischGC5b_conservative _root_.Risch.GCInt.rischGC5b_conservative

-- rischGC5b_iff (GI5b-S5): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_iff (prod : GInput → GCert5b) (inp : GInput) :
    let cb := prod inp
    let c := cb.c5.base
    let g₁ := remGB inp.C.n c cb.c5.logs cb.rts
    let c₁ := c.withRem g₁ cb.rem
    let ok := (cb.c5.logs.all fun t => checkInv inp.C c t.pc) &&
      (cb.rts.all fun rt => checkRoot inp.C c rt)
    let run := rischGC (fun _ => c₁) (toInput inp.C c.B g₁)
    (∀ r, rischGC5b prod inp = .gi5a r ↔ rischGC5 (fun _ => cb.c5) inp = r ∧
        ∀ A, r = .refused (.residuesIrrational A) → readRes inp.C c cb.c5.rw = none) ∧
    (∀ c' ts rts, rischGC5b prod inp = .integral c' ts rts ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .integral c' ∧
        ts = cb.c5.logs.map LogTerm.out ∧ rts = cb.rts) ∧
    (∀ c' ts rts, rischGC5b prod inp = .notElementary c' ts rts ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .notElementary c' ∧
        ts = cb.c5.logs.map LogTerm.out ∧ rts = cb.rts) ∧
    (∀ r, rischGC5b prod inp = .refused (.remainder r) ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .refused r ∧
        remZero inp.C c₁ cb.rw2 = true) ∧
    (∀ A v, rischGC5b prod inp = .refused (.logPartUnproved A v) ↔
        rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
        readRes inp.C c cb.c5.rw = some v ∧
        (ok = false ∨ ∃ r, run = .refused r ∧ remZero inp.C c₁ cb.rw2 = false)) := by
  exact _root_.Risch.GCInt.rischGC5b_iff (prod := prod) (inp := inp)

example : type_of% @rischGC5b_iff = type_of% @_root_.Risch.GCInt.rischGC5b_iff := rfl
#same_binders rischGC5b_iff _root_.Risch.GCInt.rischGC5b_iff

-- rischGC5b_unproved (GI5b-S6): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_unproved (prod : GInput → GCert5b) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (A : Bool × ℕ × ℕ) (v : RVals PQ)
    (h : rischGC5b prod inp = .refused (.logPartUnproved A v)) (R : GReal inp Ck L) :
    let c := (prod inp).c5.base
    let s := c.s
    readRes inp.C c (prod inp).c5.rw = some v ∧ A ∈ s.idx ∧
      isRat (s.placeAt A).μ (v.at A) = false ∧
      (∀ A' ∈ s.idx, ∀ (θ : Ck)
        (hθ : (CPolynomial.toPoly (s.placeAt A').μ).eval₂ (algebraMap ℚ Ck) θ = 0)
        (p : DPlace Ck L), R.ThroughAt s A' θ hθ p →
          p.res R.gVal = (CPolynomial.toPoly (v.at A')).eval₂ (algebraMap ℚ Ck) θ) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s := by
  exact _root_.Risch.GCInt.rischGC5b_unproved (prod := prod) (inp := inp) (A := A) (v := v) (h := h) (R := R)

example : type_of% @rischGC5b_unproved.{0} = type_of% @_root_.Risch.GCInt.rischGC5b_unproved.{0} := rfl
#same_binders rischGC5b_unproved _root_.Risch.GCInt.rischGC5b_unproved

-- rischGC5b_remainder (GI5b-S7): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_remainder (prod : GInput → GCert5b) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (r : GRefuse)
    (h : rischGC5b prod inp = .refused (.remainder r)) (R : GReal inp Ck L) :
    let cb := prod inp
    let c := cb.c5.base
    let s := c.s
    let g₁ := remGB inp.C.n c cb.c5.logs cb.rts
    (∀ t ∈ cb.c5.logs, R.uVal c.B s t.pc ≠ 0) ∧
      (∀ rt ∈ cb.rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B s rt α ≠ 0) ∧
      R.eVal c.B g₁ = R.gVal - R.logPart c (cb.c5.logs.map LogTerm.out) -
        (cb.rts.map (R.rootPart c)).sum ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p → p.res (R.eVal c.B g₁) = 0) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res (R.eVal c.B g₁) = 0) ∧
      R.ListedEmb s := by
  exact _root_.Risch.GCInt.rischGC5b_remainder (prod := prod) (inp := inp) (r := r) (h := h) (R := R)

example : type_of% @rischGC5b_remainder.{0} = type_of% @_root_.Risch.GCInt.rischGC5b_remainder.{0} := rfl
#same_binders rischGC5b_remainder _root_.Risch.GCInt.rischGC5b_remainder

-- rischGC5b_consistent (GI5b-S8): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_consistent (p₁ p₂ : GInput → GCert5b) (inp : GInput)
    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsNotElementary) : False := by
  exact _root_.Risch.GCInt.rischGC5b_consistent (p₁ := p₁) (p₂ := p₂) (inp := inp) (h₁ := h₁) (h₂ := h₂)

example : type_of% @rischGC5b_consistent = type_of% @_root_.Risch.GCInt.rischGC5b_consistent := rfl
#same_binders rischGC5b_consistent _root_.Risch.GCInt.rischGC5b_consistent

-- rischGC5b_logPart_residues (GI5b-S9): text of ADR 0043 Appendix A (signed off 2026-11-20, draft v2)
theorem rischGC5b_logPart_residues (p₁ p₂ : GInput → GCert5b) (inp : GInput)
    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral)
    (R : GReal inp Ck L) (p : DPlace Ck L) :
    p.res ((rischGC5b p₁ inp).logPartVal R) = p.res ((rischGC5b p₂ inp).logPartVal R) := by
  exact _root_.Risch.GCInt.rischGC5b_logPart_residues (p₁ := p₁) (p₂ := p₂) (inp := inp) (h₁ := h₁) (h₂ := h₂) (R := R) (p := p)

example : type_of% @rischGC5b_logPart_residues.{0} = type_of% @_root_.Risch.GCInt.rischGC5b_logPart_residues.{0} := rfl
#same_binders rischGC5b_logPart_residues _root_.Risch.GCInt.rischGC5b_logPart_residues

-- GResult5b.logPartVal (GI5b-D4, which GI5b-S9 states its conclusion with): body of ADR 0043
-- Appendix A (signed off 2026-11-20, draft v2), pinned by `rfl` against the library's (the lead,
-- 2026-11-20, at the statement check's sign-off)
noncomputable def GResult5b.logPartVal (R : GReal inp Ck L) : GResult5b inp → L
  | .gi5a (.integral c ts) => R.logPart c ts
  | .integral c ts rts => R.logPart c ts + (rts.map (R.rootPart c)).sum
  | _ => 0

example (R : GReal inp Ck L) :
    GResult5b.logPartVal R = _root_.Risch.GCInt.GResult5b.logPartVal R := rfl

end Adr43Check
