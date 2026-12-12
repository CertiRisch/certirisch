import Risch.S2b.CompleteOn
import Risch.S2b.Kummer
import Risch.S2b.HypIndep

/-!
# ADR 0064 N1 (draft, for sign-off at the statements checkpoint): radical constants

The lead's decisions (2026-12-11): N1 first; on `sfIn` first; **the whole radical-constants case
at once**, i.e. the constant field extended by all certified multiplicative relations among the ledger's
constants (iterated relations and composite exponents together, Kummer theory over `FQ`), with ADR
0051's single prime step as a special case; changes to `integrateE`'s signed body allowed.

**The structure.** A ledger in symbol order (ADR 0063 4.3: entry `i`'s data lie in `SymF i`) is a
tower: each symbol is either *free* (transcendental over the earlier ones, under the independence
hypothesis) or *radical*: an exp entry `θ = σ_j = E(a_j)` with `n·a_j = Σ nᵢ·aᵢ` over the free
entries, so `θⁿ = w := Π bᵢ^{nᵢ}` (C-S4's identity). Taking the dependent entries' exponents modulo
the free ones' lattice in Smith form, every radical constant is a product of **cyclic generators**
`θ_g` with `θ_g^{n_g} = w_g ∈ F`, `F = ι(K₀)(free symbols)`. The run decomposes the top
`f = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g` with every part `f_e` free of the dependent symbols
(`e ∈ Π [0, n_g)`), and runs the parts over `FQ (k + J)` with the free symbols generic.

**Meaning (N1-D5).** The answer reads the certificate through an evaluation `ψ` of
`R_D = F[σ_D]` (the free part read by a field hom `κ'`, each dependent symbol sent to its radical)
and asks that the radical monomials be linearly independent over `κ'(F)`, i.e. the radicals have the
full degree `Π n_g` (decision N1-a: in the hypothesis, recommended; or certified by the run).

Every definition below is a draft text. `sorry`s are the statements' proofs (to be built).
-/

namespace Risch.S2b.N1Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

section Defs

variable {m : ℕ}

/-- **N1-D1. A cyclic radical generator** (a witness): the dependent exp entry `j` (its symbol
`θ = σ_j`), its order `n ≥ 2`, and integers `ns`, one per ledger entry, with
`n·a_j = Σ nᵢ·aᵢ` over the **free** entries (`ns` is `0` on dependent entries). Single prime steps
(ADR 0051's `RelCert`) are the case of one generator of prime order. -/
structure RadGen where
  j : ℕ
  n : ℕ
  ns : List ℤ

/-- **N1-D1. The generator's radicand, computed by the run:** `w = Π bᵢ^{nᵢ}` (`b` the entry's
value side: a log entry's `b`, an exp entry's symbol). -/
def RadGen.w (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.ns).foldr (fun en acc => (en.1.b σ) ^ en.2 * acc) 1

/-- **N1-D2. A radical certificate** (a witness): the cyclic generators. The dependent symbols are
`gens.map (·.j)`; every other entry is free. -/
structure RadCert where
  gens : List RadGen

/-- The dependent entries' indices. -/
def RadCert.dep (rc : RadCert) : List ℕ := rc.gens.map (·.j)

/-- `x` mentions none of the dependent symbols. -/
def depFree (rep : FQRep) (k : ℕ) (dep : List ℕ) (x : FQ m) : Bool :=
  dep.all fun j => freeOfVar rep (symVar k j) x

/-- `x`'s denominator mentions none of the dependent symbols (so `x ∈ R_D`). -/
def depDenFree (rep : FQRep) (k : ℕ) (dep : List ℕ) (x : FQ m) : Bool :=
  dep.all fun j => denFreeOfVar rep (symVar k j) x

/-- **N1-D2. The run's check of a generator** (C-D9 generalized): `n ≥ 2`; one coefficient per
entry; zero on dependent entries and on absolute log entries; `j` an exp entry with the exponent
identity `n·a_j = Σ nᵢ·aᵢ`; the radicand free of the dependent symbols. -/
def RadGen.check (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (g : RadGen) : Bool :=
  2 ≤ g.n && g.ns.length == Lg.length &&
  (Lg.zip g.ns).all (fun en => en.2 == 0 ||
    (!dep.contains en.1.idx && match en.1 with | .logK _ _ _ true => false | _ => true)) &&
  (match Lg.find? (fun e => e.idx == g.j) with
    | some (.expK _ aj) =>
      decide ((g.n : FQ m) * aj = (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)
    | _ => false) &&
  depFree rep k dep (g.w σ Lg)

/-- **N1-D2. The run's check of a radical certificate:** the generators' symbols distinct, each
generator checked, and every ledger datum in `R_D` (its denominator free of the dependent symbols),
so that `ψ` reads the whole ledger. -/
def RadCert.check (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) : Bool :=
  rc.dep.Nodup && rc.gens.all (RadGen.check rep k rc.dep σ Lg) &&
  Lg.all fun ent => depDenFree rep k rc.dep (ent.a σ) && depDenFree rep k rc.dep (ent.b σ)

/-- The exponent vectors `e ∈ Π_g [0, n_g)`, in lexicographic order. -/
def boxIdx : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun e => (boxIdx ns).map (e :: ·)

/-- **N1-D3. A split certificate** (a witness):
`f = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g`, the parts `f_e` free of the dependent symbols, the
`h_g`'s denominators free of them (so `ψ` is defined on them). -/
structure SplitCertR (m n : ℕ) where
  fs : List (LvlK (FQ m) n)
  hs : List (LvlK (FQ m) n)

/-- **N1-D3. The run's check of a split** (`top`, the `θ_g` and the `w_g` computed by the run). -/
def SplitCertR.check (rep : FQRep) (k : ℕ) {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertR m n) : Bool :=
  let θ := fun (g : RadGen) => LvlK.cst n (σ.getD g.j 0)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  let box := boxIdx (rc.gens.map (·.n))
  sc.fs.length == box.length && sc.hs.length == rc.gens.length &&
  sc.fs.all (fun fi => (coeffsF n fi).all (depFree rep k rc.dep)) &&
  sc.hs.all (fun hi => (denCoeffs n hi).all (depFree rep k rc.dep) &&
    (coeffsF n hi).all (depDenFree rep k rc.dep)) &&
  decide (top = ((box.zip sc.fs).map fun ef => mono ef.1 * ef.2).sum +
    ((rc.gens.zip sc.hs).map fun gh =>
      (θ gh.1 ^ gh.1.n - LvlK.cst n (gh.1.w σ Lg)) * gh.2).sum)

/-- **N1-D4 (C-D12 amended). The radical proposer** (untrusted): candidates, each re-checked. -/
abbrev RadProp := ∀ {m n : ℕ}, List (FQ m) → List (LedgerE (FQ m)) → LvlK (FQ m) n →
  List (RadCert × SplitCertR m n)

end Defs

/-! ## N1-D5: the run's radical route (C-D3's `relRoute`, replaced) and the answer's meaning -/

section Route

variable (P : (m : ℕ) → RunParamsE (FQ m))

/-- **N1-D5 (C-D3 amended: replaces `relRoute`).** On a checked certificate without a descent and
without a witness generator: the first candidate whose radical certificate and split pass, whose tower
is free of the dependent symbols, and whose free entries (the ledger without the dependent ones) pass
`freeE`. Its parts are run; the answer is `ranRel` with the radical certificate. (In the build
`ResultE.ranRel` carries `RadCert` and `SplitCertR` instead of `RelCert` and `SplitCert`; here the
route returns the parts.) -/
def radRoute (rad : RadProp) (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀))) :
    Option (RadCert × SplitCertR (k + nEL e₀) o.n ×
      List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)) :=
  let cf := cfFQ rep k (nEL e₀)
  let ok := fun (cand : RadCert × SplitCertR (k + nEL e₀) o.n) =>
    cand.1.check rep k cf.σ o.ledger && cand.2.check rep k cf.σ o.ledger cand.1 o.top &&
      cand.1.dep.all (fun j => towerFreeOfVar rep (symVar k j) o.T) &&
      freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => !cand.1.dep.contains ent.idx)
  match (rad cf.σ o.ledger o.top).find? ok with
  | none => none
  | some (rc, sc) => some (rc, sc, sc.fs.map fun fi => ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)

end Route

section Meaning

variable {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]

/-- The free part `F = ι(K₀)(free symbols)` as a subfield of `FQ (k + J)`. -/
def freeField (rep : FQRep) (k J : ℕ) (dep : List ℕ) : Subfield (FQ (k + J)) :=
  Subfield.closure (Set.range (cfFQ rep k J).ι ∪
    {y | ∃ i < J, ¬ i ∈ dep ∧ y = (cfFQ rep k J).σ.getD i 0})

/-- `R_D = F[σ_D]`, the domain of the reading `ψ`. -/
def radRing (rep : FQRep) (k J : ℕ) (dep : List ℕ) : Subring (FQ (k + J)) :=
  Subring.closure ((freeField rep k J dep : Set (FQ (k + J))) ∪
    {y | ∃ j ∈ dep, y = (cfFQ rep k J).σ.getD j 0})

/-- **N1-D6 (C-D4's `ranRel` clause, amended). The hypothesis of a radical answer**: a reading `κ'`
of `FQ (k + J)` extending `κ`, radicals `θ_g`, and the evaluation `ψ` of `R_D` agreeing with `κ'` on
`F` and sending each dependent symbol to its radical, under which every ledger entry is consistent
(its exponent in `A`, `E(a) = b`), the certificate's shifts and scales are read into `A`
(`CertInAκ`-style through `ψ`), and **the radical monomials `Π θ_g^{e_g}`, `e ∈ Π [0, n_g)`, are
linearly independent over `κ'(F)`** (the full degree `Π n_g`; decision N1-a). -/
def HypRad (rep : FQRep) (k J : ℕ) (κ : FQ k →+* C) (S : ExpLog L) (Lg : List (LedgerE (FQ (k + J))))
    (rc : RadCert) (sh : List (FQ (k + J))) (vs : List (ℕ × AnnC (FQ (k + J)))) : Prop :=
  ∃ (κ' : FQ (k + J) →+* C) (θ : List C) (ψ : radRing rep k J rc.dep →+* C),
    (∀ c₀, κ' ((cfFQ rep k J).ι c₀) = κ c₀) ∧
    (∀ y (hy : y ∈ radRing rep k J rc.dep), y ∈ freeField rep k J rc.dep → ψ ⟨y, hy⟩ = κ' y) ∧
    (∀ gi < rc.gens.length, ∀ hy : (cfFQ rep k J).σ.getD (rc.gens.getD gi ⟨0, 0, []⟩).j 0 ∈
        radRing rep k J rc.dep, ψ ⟨_, hy⟩ = θ.getD gi 0) ∧
    (∀ ent ∈ Lg, ∃ (ha : ent.a (cfFQ rep k J).σ ∈ radRing rep k J rc.dep)
        (hb : ent.b (cfFQ rep k J).σ ∈ radRing rep k J rc.dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)) ∧
    (∀ y ∈ sh, ∃ hy : y ∈ radRing rep k J rc.dep, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A) ∧
    -- (N1.1, for sign-off) `CertInA`'s division clause: the ψ-walk needs it for rescaled exp generators
    (∀ pa ∈ vs, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A) ∧
    LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange
      (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>
        (((θ.zip e.1).map fun te => te.1 ^ te.2).prod : C))

end Meaning

/-! ## N1's statements -/

section Statements

open Polynomial

/-- **N1-S1 (C-S4 for generators).** A checked generator exponentiates to `θⁿ = w` under any
reading consistent with the ledger (C-S4's argument, per generator). -/
theorem radGen_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (dep : List ℕ) (g : RadGen) (hc : g.check rep k dep σ Lg = true)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (hσ : σ.getD g.j 0 ∈ R) (hw : g.w σ Lg ∈ R) :
    ψ ⟨_, hσ⟩ ^ g.n = ψ ⟨_, hw⟩ := by
  sorry

/-- **N1-S2 (C-S5 for a tower of radicals; the core).** Over a differential field `F₀` with
constants `θ_g ∈ F`, `θ_g^{n_g} = w_g ∈ F₀`, whose monomials `θ^e` (`e ∈ Π [0, n_g)`) are linearly
independent over `F₀` and span `F`: `f = Σ_e θ^e·f_e` has an elementary integral (new constants
allowed) iff every `f_e` does. Proof plan: the prime factorizations of the `n_g` give a tower of prime
steps `X^p − β` over intermediate fields, each irreducible by the degree count; C-S5
(`kummer_elem_iff`) at each step, by induction. -/
theorem kummer_tower_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀]
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (ns : List ℕ) (hns : ∀ n ∈ ns, 2 ≤ n) (θ : Fin ns.length → F)
    (w : Fin ns.length → F₀) (hθ : ∀ g, θ g ^ ns.get g = algebraMap F₀ F (w g))
    (hθ' : ∀ g, (θ g)′ = 0)
    (hli : LinearIndependent F₀ (fun e : {e // e ∈ boxIdx ns} =>
      ((List.finRange ns.length).map fun g => θ g ^ e.1.getD g 0).prod))
    (fs : List ℕ → F₀) :
    HasElementaryIntegralAnyConstants F ((boxIdx ns).map (fun e =>
        ((List.finRange ns.length).map fun g => θ g ^ e.getD g 0).prod * algebraMap F₀ F (fs e))).sum ↔
      ∀ e ∈ boxIdx ns, HasElementaryIntegralAnyConstants F₀ (fs e) := by
  sorry

/-- **N1-S3 (C-S7's `ranRel` branch, amended). The radical route is sound for any proposer**: in
every structure where `e₀` is defined, under `HypRad`, the answer is `integral` only if `e₀`'s
integrand has an elementary integral, and `notElementary` (some part not elementary) only if it has
none, new constants allowed. -/
theorem radRoute_sound (rad : RadProp) (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (P : (m : ℕ) → RunParamsE (FQ m)) (hP : ∀ m, (P m).SoundE checkTowerS)  -- N1.1: `SoundE`
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (hW : c.hasW = false)
    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
    (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
    (hr : radRoute P rad pp rep e₀ o = some (rc, sc, parts))
    (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit) :
    (parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true →
      HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)) ∧
    (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
      ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)) := by
  sorry

/-- **N1-D7 (C-D14‴). N1's scope**: `S2bIn` inputs (`sfIn`, in class) whose pass 1 pushes no
witness generator (witness certificates are N2–N3's). Unlike `S2bInR`, an exp's argument may mention
a log (`e^{½·log 2}`). -/
def S2bInN1 (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀

/-- **N1-S4 (C-S2 amended in place: `S2bInW₂ rep` → `S2bInW₂ rep ∨ S2bInN1 rep`).** The headline:
`runE` with the radical proposer `radDyn` (C-D13's body, untrusted) is complete on the widened
scope, for every lawful representative. Its proof obligations on `S2bInN1`: the builder builds (TB-S8
on `sfIn`); the certificate has no witness generator (S4-S4); a descent gives `ranAbs`; a free ledger
gives `ranGen`; otherwise `radDyn` proposes a certificate that passes (the relations by `spanQS`, the
generators by the Smith form, the split by reduction, the free entries free (`freeE_complete`)), and
the parts are decided (`rischK₀E` on a symbol-free tower). Draft form: stated over the current
`runE` (the build amends `runE` to use `radRoute` with `radDyn`). -/
theorem integrateE_completeOn_N1 (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀) (runE (towerBuilderFQ k) rep) := by
  sorry

/-- **N1-S5 (non-vacuity's core; Mordell 1953, real radicals).** Over a subfield `F` of `ℝ`, positive
reals `θ_g` with `θ_g^{n_g} = w_g ∈ F` such that for every prime `p`, no nontrivial product
`Π w_g^{f_g}` (`f_g < p`, `f_g = 0` unless `p ∣ n_g`) is a `p`-th power in `F`: the monomials
`θ^e`, `e ∈ Π [0, n_g)`, are linearly independent over `F`. (Not in Mathlib, which has the
one-radical criteria `X_pow_sub_C_irreducible_of_prime` and cyclic Kummer theory. With N1-S2 it gives
`HypRad`'s degree clause at real parameter values, where every radical constant is a positive real.) -/
theorem real_radicals_linIndep (F : Subfield ℝ) (ns : List ℕ) (hns : ∀ n ∈ ns, 2 ≤ n)
    (θ : Fin ns.length → ℝ) (hpos : ∀ g, 0 < θ g) (w : Fin ns.length → F)
    (hθ : ∀ g, θ g ^ ns.get g = (w g : ℝ))
    (hind : ∀ p : ℕ, p.Prime → ∀ f : Fin ns.length → ℕ, (∀ g, f g < p) →
      (∀ g, f g ≠ 0 → p ∣ ns.get g) → (∃ y : F, y ^ p = ∏ g, w g ^ f g) → f = 0) :
    LinearIndependent F (fun e : {e // e ∈ boxIdx ns} =>
      ((List.finRange ns.length).map fun g => θ g ^ e.1.getD g 0).prod) := by
  sorry

/-- **N1-S5′ (non-vacuity, checklist item 10; the single-generator instance first).** For
`√2·e^{x²}` (`C-TD_eS`), at a real `κ` with the free symbol's value `log 2` independent over
`κ(FQ 0)`, the answer's hypothesis holds (the degree clause: `√2 ∉ κ(FQ 0)(log 2)`, a purely
transcendental extension of `ℚ(κ c₀)` with `κ c₀` transcendental). Stated in the build over the
computed certificate. -/
theorem sqrt2_not_mem (t s : ℝ) (ht : Transcendental ℚ t)
    (hs : AlgebraicIndependent ℚ ![t, s]) :
    Real.sqrt 2 ∉ (IntermediateField.adjoin ℚ ({t, s} : Set ℝ)) := by
  sorry

end Statements

/-! ## Sanity (degenerate rows; `#guard`ed in the build) -/

example : boxIdx [2, 3] = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]] := by decide
example : boxIdx [] = [[]] := by decide
example : (boxIdx [4]).length = 4 := by decide

end Risch.S2b.N1Draft
