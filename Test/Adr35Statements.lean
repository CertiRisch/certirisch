import Risch.Analytic.Branch
import Risch.GCInt5.Char
import Risch.JacK.UnramLift

/-!
# ADR 0035's signed-off statements, machine-checked against the repository

The statements of ADR 0035 (GI5a; signed off by the lead as draft v4, 2026-11-16), Appendix A:
GI5-S1a, S1b, S2, S3, S3b, S4, S5, S6, S7, S7b, S7c, S8, S9a, S9b (all of them). Each copy is the
signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0032's check; the
statements over `Ck`, `L` are universe-polymorphic, so `type_of%` compares both at universe `0`).
If a repository statement drifts from its signed-off text, this file stops compiling. Negative
control: `scripts/test_adr35_statements.py`. Docstrings are not compared.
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


namespace Adr35Check

open Risch Risch.GC Risch.GCInt CompPoly
open scoped Differential

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

-- GReal.res_fin_read (GI5-S1a): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem GReal.res_fin_read (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {r : BElt} (hd : r.d ≠ 0) {π : PQ}
    {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck inp.C B π w)
    {ε : FF inp.C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resFinAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε) :
    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by
  exact _root_.Risch.GCInt.GReal.res_fin_read (R := R) (hmax := hmax) (hd := hd) (pc := pc) (hε := hε) (hq := hq) (θ := θ) (hθ := hθ) (p := p) (hp := hp)

example : type_of% @GReal.res_fin_read.{0} = type_of% @_root_.Risch.GCInt.GReal.res_fin_read.{0} := rfl
#same_binders GReal.res_fin_read _root_.Risch.GCInt.GReal.res_fin_read

-- GReal.res_inf_read (GI5-S1b): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem GReal.res_inf_read (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) (hn : 0 < inp.C.n) {Bi : OrderBasis}
    {r : BElt} (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (pc : PlaceCheck inp.C.atInf Bi pX w)
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resInfAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by
  exact _root_.Risch.GCInt.GReal.res_inf_read (R := R) (hmax := hmax) (hn := hn) (hd := hd) (pc := pc) (hε := hε) (hq := hq) (θ := θ) (hθ := hθ) (p := p) (hp := hp)

example : type_of% @GReal.res_inf_read.{0} = type_of% @_root_.Risch.GCInt.GReal.res_inf_read.{0} := rfl
#same_binders GReal.res_inf_read _root_.Risch.GCInt.GReal.res_inf_read

-- GReal.ldElt_eval (GI5-S2): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem GReal.ldElt_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {pc : PCert}
    (hp : checkInv inp.C c pc = true) :
    R.uVal c.B c.s pc ≠ 0 ∧
      R.eVal c.B (ldElt inp.C.n c pc) = Differential.logDeriv (R.uVal c.B c.s pc) := by
  exact _root_.Risch.GCInt.GReal.ldElt_eval (R := R) (c := c) (hc := hc) (hd := hd) (hp := hp)

example : type_of% @GReal.ldElt_eval.{0} = type_of% @_root_.Risch.GCInt.GReal.ldElt_eval.{0} := rfl
#same_binders GReal.ldElt_eval _root_.Risch.GCInt.GReal.ldElt_eval

-- rischGC5_sound (GI5-S3): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_sound (prod : GInput → GCert5) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC5 prod inp).Holds R := by
  exact _root_.Risch.GCInt.rischGC5_sound (prod := prod) (inp := inp) (R := R)

example : type_of% @rischGC5_sound.{0} = type_of% @_root_.Risch.GCInt.rischGC5_sound.{0} := rfl
#same_binders rischGC5_sound _root_.Risch.GCInt.rischGC5_sound

-- GResult5.Holds.elementary (GI5-S3b): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem GResult5.Holds.elementary (R : GReal inp Ck L) {c : GCert} {ts : List (ℚ × PCert)}
    (h : (GResult5.integral (inp := inp) c ts).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  exact _root_.Risch.GCInt.GResult5.Holds.elementary (R := R) (h := h)

example : type_of% @GResult5.Holds.elementary.{0} = type_of% @_root_.Risch.GCInt.GResult5.Holds.elementary.{0} := rfl
#same_binders GResult5.Holds.elementary _root_.Risch.GCInt.GResult5.Holds.elementary

-- rischGC5_conservative (GI5-S4): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_conservative (prod : GInput → GCert5) (inp : GInput) (c : GCert) :
    (rischGC (fun i => (prod i).base) inp = .integral c → rischGC5 prod inp = .integral c []) ∧
    (rischGC (fun i => (prod i).base) inp = .notElementary c →
      rischGC5 prod inp = .notElementary c []) := by
  exact _root_.Risch.GCInt.rischGC5_conservative (prod := prod) (inp := inp) (c := c)

example : type_of% @rischGC5_conservative = type_of% @_root_.Risch.GCInt.rischGC5_conservative := rfl
#same_binders rischGC5_conservative _root_.Risch.GCInt.rischGC5_conservative

-- rischGC5_iff (GI5-S5): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_iff (prod : GInput → GCert5) (inp : GInput) :
    let c5 := prod inp
    let c := c5.base
    let base := rischGC (fun _ => c) inp
    let resid := base = .refused .residueFinite ∨ base = .refused .residueAtInfinity
    let inv := c5.logs.all fun t => checkInv inp.C c t.pc
    let g₁ := remG inp.C.n c c5.logs
    let run₁ := rischGC (fun _ => c.withRem g₁ c5.rem) (toInput inp.C c.B g₁)
    let ok := fun v => readRes inp.C c c5.rw = some v ∧ firstIrr c.s v = none
    (∀ r, rischGC5 prod inp = .refused (.base r) ↔
      base = .refused r ∧ r ≠ .residueFinite ∧ r ≠ .residueAtInfinity) ∧
    (rischGC5 prod inp = .refused .residueCheckFailed ↔ resid ∧ readRes inp.C c c5.rw = none) ∧
    (∀ A, rischGC5 prod inp = .refused (.residuesIrrational A) ↔
      resid ∧ ∃ v, readRes inp.C c c5.rw = some v ∧ firstIrr c.s v = some A) ∧
    (∀ D, rischGC5 prod inp = .refused (.logPartUnproved D) ↔
      resid ∧ ∃ v, ok v ∧ D = scaleD (denLcm (ratRes c.s v)) (ratRes c.s v) ∧
        (inv = false ∨ ((∃ r', run₁ = .refused r') ∧ charLog inp.C c (ratRes c.s v) c5.logs = false))) ∧
    (∀ r, rischGC5 prod inp = .refused (.remainder r) ↔
      resid ∧ ∃ v, ok v ∧ inv = true ∧ run₁ = .refused r ∧
        charLog inp.C c (ratRes c.s v) c5.logs = true) ∧
    (∀ c' ts, rischGC5 prod inp = .integral c' ts ↔
      (ts = [] ∧ base = .integral c') ∨
      (ts = c5.logs.map LogTerm.out ∧ resid ∧ (∃ v, ok v) ∧ inv = true ∧ run₁ = .integral c')) ∧
    (∀ c' ts, rischGC5 prod inp = .notElementary c' ts ↔
      (ts = [] ∧ base = .notElementary c') ∨
      (ts = c5.logs.map LogTerm.out ∧ resid ∧ (∃ v, ok v) ∧ inv = true ∧ run₁ = .notElementary c')) := by
  exact _root_.Risch.GCInt.rischGC5_iff (prod := prod) (inp := inp)

example : type_of% @rischGC5_iff = type_of% @_root_.Risch.GCInt.rischGC5_iff := rfl
#same_binders rischGC5_iff _root_.Risch.GCInt.rischGC5_iff

-- rischGC5_irrational (GI5-S6): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_irrational (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (A : Bool × ℕ × ℕ)
    (h : rischGC5 prod inp = .refused (.residuesIrrational A)) (R : GReal inp Ck L) :
    let s := (prod inp).base.s
    ∃ vs v, readRes inp.C (prod inp).base (prod inp).rw = some vs ∧ v = vs.at A ∧
      A ∈ s.idx ∧ isRat (s.placeAt A).μ v = false ∧
      (∀ (θ : Ck) (hθ : (CPolynomial.toPoly (s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0)
        (p : DPlace Ck L), R.ThroughAt s A θ hθ p →
          p.res R.gVal = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ) ∧
      ∃ p : DPlace Ck L, p.res R.gVal ∉ Set.range (algebraMap ℚ Ck) := by
  exact _root_.Risch.GCInt.rischGC5_irrational (prod := prod) (inp := inp) (A := A) (h := h) (R := R)

example : type_of% @rischGC5_irrational.{0} = type_of% @_root_.Risch.GCInt.rischGC5_irrational.{0} := rfl
#same_binders rischGC5_irrational _root_.Risch.GCInt.rischGC5_irrational

-- GReal.listedEmb (GI5-S7c): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem GReal.listedEmb (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) : R.ListedEmb c.s := by
  exact _root_.Risch.GCInt.GReal.listedEmb (R := R) (c := c) (hc := hc)

example : type_of% @GReal.listedEmb.{0} = type_of% @_root_.Risch.GCInt.GReal.listedEmb.{0} := rfl
#same_binders GReal.listedEmb _root_.Risch.GCInt.GReal.listedEmb

-- rischGC5_unproved (GI5-S7): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_unproved (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (D : Mults)
    (h : rischGC5 prod inp = .refused (.logPartUnproved D)) (R : GReal inp Ck L) :
    let s := (prod inp).base.s
    ∃ N : ℕ, 0 < N ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        ((D.at A : ℤ) : Ck) = (N : Ck) * p.res R.gVal) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) := by
  exact _root_.Risch.GCInt.rischGC5_unproved (prod := prod) (inp := inp) (D := D) (h := h) (R := R)

example : type_of% @rischGC5_unproved.{0} = type_of% @_root_.Risch.GCInt.rischGC5_unproved.{0} := rfl
#same_binders rischGC5_unproved _root_.Risch.GCInt.rischGC5_unproved

-- rischGC5_remainder (GI5-S7b): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_remainder (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (r : GRefuse)
    (h : rischGC5 prod inp = .refused (.remainder r)) (R : GReal inp Ck L) :
    let c := (prod inp).base
    let s := c.s
    let ts := (prod inp).logs
    (∀ t ∈ ts, R.uVal c.B s t.pc ≠ 0) ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        p.res R.gVal = (ts.map fun t => (t.a : Ck) * ((p.φ (R.uVal c.B s t.pc)).order : Ck)).sum) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s := by
  exact _root_.Risch.GCInt.rischGC5_remainder (prod := prod) (inp := inp) (r := r) (h := h) (R := R)

example : type_of% @rischGC5_remainder.{0} = type_of% @_root_.Risch.GCInt.rischGC5_remainder.{0} := rfl
#same_binders rischGC5_remainder _root_.Risch.GCInt.rischGC5_remainder

-- rischGC5_consistent (GI5-S8): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_consistent (p₁ p₂ : GInput → GCert5) (inp : GInput) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .integral c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) : False := by
  exact _root_.Risch.GCInt.rischGC5_consistent (p₁ := p₁) (p₂ := p₂) (inp := inp) (c₁ := c₁) (c₂ := c₂) (t₁ := t₁) (t₂ := t₂) (h₁ := h₁) (h₂ := h₂)

example : type_of% @rischGC5_consistent = type_of% @_root_.Risch.GCInt.rischGC5_consistent := rfl
#same_binders rischGC5_consistent _root_.Risch.GCInt.rischGC5_consistent

-- rischGC5_logPart_canonical_int (GI5-S9a): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_logPart_canonical_int (p₁ p₂ : GInput → GCert5) (inp : GInput) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .integral c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .integral c₂ t₂) (R : GReal inp Ck L) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  exact _root_.Risch.GCInt.rischGC5_logPart_canonical_int (p₁ := p₁) (p₂ := p₂) (inp := inp) (c₁ := c₁) (c₂ := c₂) (t₁ := t₁) (t₂ := t₂) (h₁ := h₁) (h₂ := h₂) (R := R)

example : type_of% @rischGC5_logPart_canonical_int.{0} = type_of% @_root_.Risch.GCInt.rischGC5_logPart_canonical_int.{0} := rfl
#same_binders rischGC5_logPart_canonical_int _root_.Risch.GCInt.rischGC5_logPart_canonical_int

-- rischGC5_logPart_canonical_ne (GI5-S9b): text of ADR 0035 Appendix A (signed off 2026-11-16, draft v4)
theorem rischGC5_logPart_canonical_ne (p₁ p₂ : GInput → GCert5) (inp : GInput)
    (hb : (p₁ inp).base.s.inf.places = (p₂ inp).base.s.inf.places) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .notElementary c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) (R : GReal inp Ck L) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  exact _root_.Risch.GCInt.rischGC5_logPart_canonical_ne (p₁ := p₁) (p₂ := p₂) (inp := inp) (hb := hb) (c₁ := c₁) (c₂ := c₂) (t₁ := t₁) (t₂ := t₂) (h₁ := h₁) (h₂ := h₂) (R := R)

example : type_of% @rischGC5_logPart_canonical_ne.{0} = type_of% @_root_.Risch.GCInt.rischGC5_logPart_canonical_ne.{0} := rfl
#same_binders rischGC5_logPart_canonical_ne _root_.Risch.GCInt.rischGC5_logPart_canonical_ne

end Adr35Check
