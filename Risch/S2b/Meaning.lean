import Risch.S2b.Rad

/-!
# ADR 0051 S2b-C1: the answers and their meaning (C-D1, C-D2, C-D4)

Moved verbatim from the signed draft `notes/decisions/0051-draft/v3.4/Draft.lean` (as amended on
`s2b-c`, the lead 2026-12-03: C-D4 `ResultE.Hyp` carries `κ'` for every `ranGen`/`ranGenW`/`ranRel`
answer): C-D1 `RefuseE`, C-D2 `ResultE` and section `Meaning` (C-D4: `LedgerInAψ`, `LedgerInA`,
`InSpec`, `WitExt`, `ResultE.Holds`, `isIntegral`, `ResultE.Hyp`). C-D3 (`integrateE`) stays in the
draft: it reads `freeE`, whose point check (`outSpanAt`) is ADR 0055 amendment S′'s, not yet on
`main`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe v

variable {k : ℕ}

/-- **C-D1 (v2). Why S2b's run claims nothing.** v2 (route (a)): a witness certificate is run
(`ranAbsW`, `ranGenW`); `notFree` remains only where no relation certificate passes, and in the
fallback run (`kummer := false`) for a radical relation. -/
inductive RefuseE where
  | builder (w : RefuseC)
  | unchecked (m : String)
  | notFree
  | undecided

/-- **C-D2 (v2). S2b's answer.** -/
inductive ResultE (rep : FQRep) (e₀ : ExprK (FQ k)) where
  | viaP (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (r : RischResultK o.T o.top)
  | ranAbs (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  | ranGen (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v2, H-3, route (a))** a witness certificate with a descent, run; realized in an extension -/
  | ranAbsW (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- **(v2, H-3, route (a))** a witness certificate without a descent, run -/
  | ranGenW (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v2, H-3, route (a), the spike's W-2; re-typed, ADR 0064 N1, signed off 2026-12-11)** a
  non-free ledger with a checked radical certificate (cyclic generators `θ_g^{n_g} = w_g`) and split
  `top = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g`: each part run (N1-S1, N1-S2) -/
  | ranRel (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
      (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
  | refused (why : RefuseE)

/-! ## C-D4 (v2): meaning, hypotheses (C-S1's fix), decided -/

section Meaning

variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]

-- C-D4 `SubR`: moved verbatim to `Risch/S2b/Rel.lean` (S2b-R).

/-- **C-D4a (v2, C-S1's fix). The ledger, read through a specialization `ψ` of `ι(K₀)[σ]`** (a
polynomial evaluation: it exists for any values `s`, unlike TB-D7's `κ'` on the whole field). -/
def LedgerInAψ {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) (ψ : SubR ι σ →+* C) : Prop :=
    (∀ c₀ (h : ι c₀ ∈ SubR ι σ), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ SubR ι σ, ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    ∀ ent ∈ Lg, ∃ (ha : ent.a σ ∈ SubR ι σ) (hb : ent.b σ ∈ SubR ι σ),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true =>
            S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)

/-- **C-D4a.** Some specialization `ψ` reads the ledger (`LedgerInAψ`; v3 names `ψ`, so that
`ranRel`'s `InSpec` uses the same one, re-review N-4). -/
def LedgerInA {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : SubR ι σ →+* C, LedgerInAψ ι σ Lg κ s S ψ

/-- **C-D4b (v2, H-3).** An element specializes under `ψ`: a multiple by an element of the subring
with nonzero image lies in the subring (so `ψ` extends to it). -/
def InSpec {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) (ψ : SubR ι σ →+* C) (x : K) : Prop :=
  ∃ (y : K) (hy : y ∈ SubR ι σ) (_ : y * x ∈ SubR ι σ), ψ ⟨y, hy⟩ ≠ 0

/-- **ADR 0064 N1-D6.** The free part `F = ι(K₀)(free symbols)` as a subfield of `FQ (k + J)`. -/
def freeField (rep : FQRep) (k J : ℕ) (dep : List ℕ) : Subfield (FQ (k + J)) :=
  Subfield.closure (Set.range (cfFQ rep k J).ι ∪
    {y | ∃ i < J, ¬ i ∈ dep ∧ y = (cfFQ rep k J).σ.getD i 0})

/-- **ADR 0064 N1-D6.** `R_D = F[σ_D]`, the domain of the reading `ψ`. -/
def radRing (rep : FQRep) (k J : ℕ) (dep : List ℕ) : Subring (FQ (k + J)) :=
  Subring.closure ((freeField rep k J dep : Set (FQ (k + J))) ∪
    {y | ∃ j ∈ dep, y = (cfFQ rep k J).σ.getD j 0})

/-- **ADR 0064 N1-D6 (C-D4's `ranRel` clause, amended; signed off 2026-12-11, with `CertInA`'s
division clause added at N1.1; amended at §10 and A1, 2026-12-12). The hypothesis of a radical
answer**: a reading `κ'` of `FQ (k + J)` extending `κ` and an evaluation `ψ` of `R_D` agreeing with
`κ'` on `F`, under which every ledger entry is consistent (its exponent in `A`, `E(a) = b`), the
certificate's shifts are read into `A` and `A` is closed under its scales (`CertInA`'s clauses
through `ψ`), and **the radical monomials `Π ψ(θ_g)^{e_g}`, `e ∈ Π [0, n_g)`, are linearly
independent over `κ'(F)`** (the full degree `Π n_g`; decision N1-a), each generator's value read as
`ψ` of its monomial `θ_g = Π_e b_e^{us_e}`. -/
def HypRad (rep : FQRep) (k J : ℕ) (κ : FQ k →+* C) (S : ExpLog L)
    (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert) (sh : List (FQ (k + J)))
    (vs : List (ℕ × AnnC (FQ (k + J)))) : Prop :=
  ∃ (κ' : FQ (k + J) →+* C) (ψ : radRing rep k J rc.dep →+* C),
    (∀ c₀, κ' ((cfFQ rep k J).ι c₀) = κ c₀) ∧
    (∀ y (hy : y ∈ radRing rep k J rc.dep), y ∈ freeField rep k J rc.dep → ψ ⟨y, hy⟩ = κ' y) ∧
    (∀ ent ∈ Lg, ∃ (ha : ent.a (cfFQ rep k J).σ ∈ radRing rep k J rc.dep)
        (hb : ent.b (cfFQ rep k J).σ ∈ radRing rep k J rc.dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)) ∧
    (∀ y ∈ sh, ∃ hy : y ∈ radRing rep k J rc.dep, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A) ∧
    (∀ pa ∈ vs, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A) ∧
    ∃ hθ : ∀ g ∈ rc.gens, g.mono (cfFQ rep k J).σ Lg ∈ radRing rep k J rc.dep,
      LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange
        (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>
          (((rc.gens.attach.zip e.1).map fun ge =>
            ψ ⟨ge.1.1.mono (cfFQ rep k J).σ Lg, hθ ge.1.1 ge.1.2⟩ ^ ge.2).prod : C))

/-- **C-D4c (v2, H-3, route (a)). A log-closed extension of the structure** in which a hypothesis
`hyp` holds (the witness generators' logs are realized there; the review of ADR 0055 v2's H3
route). -/
def WitExt (S : ExpLog L) (hyp : (L' : Type v) → [Field L'] → [Differential L'] → [Algebra L L'] →
    ExpLog L' → Prop) : Prop :=
  ∃ (L' : Type v) (_ : Field L') (_ : Differential L') (_ : Algebra L L') (S' : ExpLog L'),
    (∀ y : L, (algebraMap L L' y)′ = algebraMap L L' y′) ∧
    (∀ a ∈ S.A, algebraMap L L' a ∈ S'.A ∧ S'.E (algebraMap L L' a) = algebraMap L L' (S.E a)) ∧
    hyp L' S'

/-- **C-D4 (v2). What an answer means** (claims about `L`; for `ranRel`, integral iff every part
is, not elementary if some part is not). -/
def ResultE.Holds {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) (X : L) :
    ResultE rep e₀ → Prop
  | .viaP _ o _ r | .ranGen _ o _ _ r | .ranGenW _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .ranAbs _ _ _ T₀ _ _ r | .ranAbsW _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranRel _ _ _ _ _ _ parts =>
    (parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true →
      HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)) ∧
    (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
      ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X))
  | .refused _ => True

/-- An answer's `integral`-ness. -/
def isIntegral {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → Bool
  | .integral .. => true
  | _ => false

/-- **C-D4 (v2; C-S1's fix, the lead's decision on the spike). The hypotheses an answer needs.**
- `viaP`, `ranAbs`: as v1 (`viaP` none: ADR 0044's `repOfS_sound` realizes any checked tower,
  exp steps included, L-4; `ranAbs` TB-D7's).
- `ranGen`: **every answer needs TB-D7's `κ'` on the whole field `FQ(k+J)`**: the symbols' values
  algebraically independent over `κ(FQ k)` (the Schanuel boundary; narrowing it to the zero set of
  the polynomial that witnessed non-elementarity is a later ADR's). **(S2b-C, the lead 2026-12-03)**
  v2 made `integral` unconditional (only the subring specialization `CertInA`/`LedgerInA`); that was
  unjustified: the parts' certificates need not lie in the specialization's domain (the spike's
  `1/((x − σ₀)(x − c₀))`, `σ₀ = log 2`, at `κ c₀ = log 2`: the residues `±1/(σ₀ − c₀)` are not
  read). `integral` answers carry `κ'` too, conditional on independence like `notElementary`; a
  generic-to-special transfer making them unconditional is a follow-up ADR's.
- `ranAbsW`, `ranGenW`: the same, in a log-closed extension `L' ⊇ L` (`WitExt`).
- **(ADR 0063 E3, option (i), signed off 2026-12-11)** `ranGen` and `ranGenW` read the certificate
  through `κ'` (`CertInAκ`) instead of `CertInA`'s subring specialization: `CertInA` asked the
  ledger's exponents to lie in `ι(K₀)[σ]`, false for `x·exp(1/log 2)` (exponent `1/σ₀`).
- `ranRel` (v3, re-review N-4: one reading throughout): values `s` and **one** specialization `ψ`
  that reads the certificate (`CertInA … s`), the ledger (`LedgerInAψ … s … ψ`) and the split's
  data (`InSpec … ψ`); also (for a `notElementary` since v3, **for every answer since S2b-C**, the
  lead 2026-12-03, as `ranGen`) `κ'` on `FQ(k+J)` consistent with the ledger without `σ_j`'s entry
  **and equal to `s` on every other symbol** (so `κ'` cannot read another branch, e.g.
  `σ₀ = log 2 + 2πi`, than the one `e₀.eval` uses). -/
def ResultE.Hyp {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) :
    ResultE rep e₀ → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S
  | .ranGen c o _ _ _ =>
      ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧
        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S
  | .ranAbsW c o _ _ _ _ _ => WitExt S fun L' _ _ _ S' =>
      letI : Algebra C L' := ((algebraMap L L').comp (algebraMap C L)).toAlgebra
      LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S' ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S' s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S'
  | .ranGenW c o _ _ _ => WitExt S fun L' _ _ _ S' =>
      letI : Algebra C L' := ((algebraMap L L').comp (algebraMap C L)).toAlgebra
      ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S' ∧
        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S'
  | .ranRel c o _ _ rc _ _ => HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit
  | _ => True

end Meaning

end Risch.S2b
