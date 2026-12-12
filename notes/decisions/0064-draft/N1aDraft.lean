import Risch.S2b.RanRad

/-!
# ADR 0064 N1, option (a) (draft, for sign-off): monomial generators and derived symbols

The lead's decision (2026-12-12): related radicals by option (a), before N1.2's completeness proof;
`directSum`'s Smith form produces the generators, a basis of the group the dependent exponents
generate modulo the free lattice.

**The structure.** `B` the free entries, `D` the dependent ones, `r_j ∈ ℚ^B` dependent `j`'s
coordinates (`a_j = Σ_i r_{j,i}·a_i`). `G = (ℤ^B + Σ_j ℤ·r_j)/ℤ^B ≅ ℤ^D/Rel`,
`Rel = {u | Σ_j u_j·r_j ∈ ℤ^B}`. The Smith form of `Rel` gives a basis `v_g` of `ℤ^D` with
`Rel = ⊕ d_g·v_g`; the classes of `v_g` with `d_g ≥ 2` are a basis of `G` of orders `n_g = d_g`.
* **Generators** (N1-D1, amended): `θ_g = Π_j σ_j^{u_{g,j}}`, a monomial in the dependent symbols
  (`u ≥ 0`: a coefficient shifted by `r_j`'s order changes `θ_g` by a free factor). Its exponent is
  `Σ_j u_{g,j}·a_j`; the order `n_g` makes it integral: `n_g·Σ_j u_{g,j}·a_j = Σ_i ns_{g,i}·a_i`, so
  `θ_g^{n_g} = w_g = Π_i b_i^{ns_{g,i}}` (N1-S1, amended).
* **Derived symbols** (N1-D1′, new): `σ_j = Π_g θ_g^{c_{j,g}} · Π_i b_i^{ms_{j,i}}` (`c ≥ 0`), checked
  by `a_j = Σ_g c_{j,g}·Σ_{j'} u_{g,j'}·a_{j'} + Σ_i ms_{j,i}·a_i` (an integer relation: N1-S1′ with
  `n = 1`).
* `F(σ_D) = F(θ)`, of degree `Π n_g` exactly when `HypRad`'s clause holds for the `θ`'s.
* ADR 0051's single prime step, and N1.1's one generator per symbol, are the cases `θ_g = σ_{j_g}`,
  `σ_{j_g} = θ_g`.
-/

namespace Risch.S2b.N1aDraft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

section Defs

variable {m : ℕ}

/-- **N1-D1 (amended). A cyclic generator** (a witness): its monomial `θ = Π_j σ_j^{us_j}` (`us`, one
per ledger entry, zero off the dependent entries), its order `n ≥ 2`, and integers `ns`, one per
ledger entry, zero on the dependent entries, with `n·Σ_j us_j·a_j = Σ_i ns_i·a_i`. -/
structure RadGen where
  us : List ℕ
  n : ℕ
  ns : List ℤ
  deriving DecidableEq

/-- **N1-D1′ (new). A derived dependent symbol** (a witness): the entry `j`, its exponents `cs` on the
generators, and integers `ms`, one per ledger entry, zero on the dependent entries, with
`a_j = Σ_g cs_g·(Σ_{j'} us_{g,j'}·a_{j'}) + Σ_i ms_i·a_i`. -/
structure RadDer where
  j : ℕ
  cs : List ℕ
  ms : List ℤ
  deriving DecidableEq

/-- **N1-D2 (amended). A radical certificate**: the generators and the derived symbols; the
dependent entries are the derived ones. -/
structure RadCert where
  gens : List RadGen
  ders : List RadDer
  deriving DecidableEq

def RadCert.dep (rc : RadCert) : List ℕ := rc.ders.map (·.j)

/-- A generator's monomial `θ = Π_j σ_j^{us_j}` (computed by the run). -/
def RadGen.mono (σ : List (FQ m)) (g : RadGen) : FQ m :=
  (g.us.zipIdx.map fun ui => σ.getD ui.2 0 ^ ui.1).prod

/-- A generator's exponent `Σ_j us_j·a_j` (computed by the run). -/
def RadGen.expo (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (g.us.zipIdx.map fun ui => (ui.1 : FQ m) * (Lg.getD ui.2 (.expK 0 0)).a σ).sum

/-- `Π_i b_i^{z_i}` over the ledger (the radicand of a generator, the free factor of a derived
symbol; computed by the run). -/
def freeMono (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (zs : List ℤ) : FQ m :=
  (Lg.zip zs).foldr (fun en acc => (en.1.b σ) ^ en.2 * acc) 1

/-- The coefficient list is zero on the dependent entries and on absolute log entries. -/
def coeffsOK (dep : List ℕ) (Lg : List (LedgerE (FQ m))) (zs : List ℤ) : Bool :=
  zs.length == Lg.length && (Lg.zip zs).all (fun en => en.2 == 0 ||
    (!dep.contains en.1.idx && match en.1 with | .logK _ _ _ true => false | _ => true))

/-- **N1-D2 (amended). The run's check of a generator**: `n ≥ 2`; `us` zero off the dependent entries
(one per entry); `ns` as `coeffsOK`; the exponent identity `n·expo = Σ ns_i·a_i`; the radicand free of
the dependent symbols. -/
def RadGen.check (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (g : RadGen) : Bool :=
  2 ≤ g.n && g.us.length == Lg.length &&
  g.us.zipIdx.all (fun ui => ui.1 == 0 || dep.contains ui.2) && coeffsOK dep Lg g.ns &&
  decide ((g.n : FQ m) * g.expo σ Lg =
    (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0) &&
  depFree rep k dep (freeMono σ Lg g.ns)

/-- **N1-D2 (new). The run's check of a derived symbol**: `j` an exp entry; one exponent per
generator; `ms` as `coeffsOK`; the exponent identity; the free factor free of the dependent symbols. -/
def RadDer.check (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (gens : List RadGen) (d : RadDer) : Bool :=
  d.cs.length == gens.length && coeffsOK dep Lg d.ms &&
  (match Lg.find? (fun e => e.idx == d.j) with
    | some (.expK _ aj) =>
      decide (aj = ((gens.zip d.cs).map fun gc => (gc.2 : FQ m) * gc.1.expo σ Lg).sum +
        (Lg.zip d.ms).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)
    | _ => false) &&
  depFree rep k dep (freeMono σ Lg d.ms)

/-- **N1-D2 (amended). The run's check of a radical certificate**: the derived symbols distinct, every
generator and derived symbol checked, every ledger datum in `R_D`. -/
def RadCert.check (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) : Bool :=
  rc.dep.Nodup && rc.gens.all (RadGen.check rep k rc.dep σ Lg) &&
  rc.ders.all (RadDer.check rep k rc.dep σ Lg rc.gens) &&
  Lg.all fun ent => depDenFree rep k rc.dep (ent.a σ) && depDenFree rep k rc.dep (ent.b σ)

/-- **N1-D3 (amended). A split certificate**:
`f = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g + Σ_j (σ_j − Π_g θ_g^{cs_{j,g}}·w′_j)·k_j`. -/
structure SplitCertR (m n : ℕ) where
  fs : List (LvlK (FQ m) n)
  hs : List (LvlK (FQ m) n)
  ks : List (LvlK (FQ m) n)

/-- **N1-D3 (amended). The run's check of a split.** -/
def SplitCertR.check (rep : FQRep) (k : ℕ) {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertR m n) : Bool :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  let box := boxIdx (rc.gens.map (·.n))
  let side := fun (x : LvlK (FQ m) n) => (denCoeffs n x).all (depFree rep k rc.dep) &&
    (coeffsF n x).all (depDenFree rep k rc.dep)
  sc.fs.length == box.length && sc.hs.length == rc.gens.length && sc.ks.length == rc.ders.length &&
  sc.fs.all (fun fi => (coeffsF n fi).all (depFree rep k rc.dep)) &&
  sc.hs.all side && sc.ks.all side &&
  decide (top = ((box.zip sc.fs).map fun ef => mono ef.1 * ef.2).sum +
    ((rc.gens.zip sc.hs).map fun gh =>
      (θ gh.1 ^ gh.1.n - LvlK.cst n (freeMono σ Lg gh.1.ns)) * gh.2).sum +
    ((rc.ders.zip sc.ks).map fun dk =>
      (LvlK.cst n (σ.getD dk.1.j 0) - mono dk.1.cs * LvlK.cst n (freeMono σ Lg dk.1.ms)) * dk.2).sum)

end Defs

section Meaning

variable {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **N1-D6 (amended).** As N1.1's `HypRad`, with the radicals' values read from the dependent
symbols' values: `θ_g = Π_j ψ(σ_j)^{us_{g,j}}`. -/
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
    ∃ hθ : ∀ g ∈ rc.gens, g.mono (cfFQ rep k J).σ ∈ radRing rep k J rc.dep,
      LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange
        (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>
          (((rc.gens.attach.zip e.1).map fun ge =>
            ψ ⟨ge.1.1.mono (cfFQ rep k J).σ, hθ ge.1.1 ge.1.2⟩ ^ ge.2).prod : C))

end Meaning

/-! ## The producer's revised steps (untrusted; for sign-off with the body) -/

section Producer

variable {m : ℕ}

/-- **`gensOf`/`directSum` (revised, the Smith-form step).** From `splitLedger`'s dependents
`(j, r_j)`: the relation lattice `Rel ⊆ ℤ^D` of the classes `r_j` modulo `ℤ^B`, its Smith form
`Rel = ⊕ d_g·v_g` in a basis `v_g` of `ℤ^D`, the generators `θ_g = Π_j σ_j^{v_{g,j} mod ord(r_j)}` for
`d_g ≥ 2` (`n_g = d_g`, `ns_g = n_g·Σ_j u_{g,j}·r_j`), and each derived symbol's exponents
`cs_j = (V⁻¹)_{j,·} mod d`, with `ms_j = r_j − Σ_g cs_{j,g}·q_g` (integral). `none` if the Smith form
fails. (Body at N1.2: a Smith-form routine over `ℤ` with its transforms.) -/
def gensOf (Lg : List (LedgerE (FQ m))) (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ))) :
    Option (List RadGen × List RadDer) := sorry

end Producer

/-! ## Sanity: the single-symbol case is N1.1's -/

/-- `θ = σ_j`, `σ_j = θ`: one generator per symbol, as N1.1. -/
example : (⟨[0, 1], 2, [1, 0]⟩ : RadGen).us = [0, 1] := rfl


/-! ## Proposed amendment A1 (2026-12-12, for sign-off; §11): read a generator through the entries

The signed `RadGen.mono` reads `σ` by list position and `RadGen.expo` reads `Lg` by list position,
while `dep` (and `RadDer.check`'s `find?`) is keyed on the entries' indices. Nothing makes a ledger's
positions equal its indices, so the monomial and its exponent can come from different entries
(§11's forgery). A1 reads both through the entries, as `freeMono` already does. -/

section A1

variable {m : ℕ}

/-- **N1-D1 (A1).** `θ = Π_e b_e^{us_e}`, over the entries in order. -/
def RadGen.monoA (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.us).foldr (fun eu acc => eu.1.b σ ^ eu.2 * acc) 1

/-- **N1-D1 (A1).** `Σ_e us_e·a_e`, over the entries in order. -/
def RadGen.expoA (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.us).foldr (fun eu acc => (eu.2 : FQ m) * eu.1.a σ + acc) 0

/-- **N1-D2 (A1).** As signed, with `us` nonzero only on **exp entries whose index is dependent**
(so `b_e = σ_{idx e} ∈ R_D` and `E(a_e) = b_e`). -/
def RadGen.checkA (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (g : RadGen) : Bool :=
  2 ≤ g.n && g.us.length == Lg.length &&
  (Lg.zip g.us).all (fun eu => eu.2 == 0 ||
    (dep.contains eu.1.idx && match eu.1 with | .expK .. => true | _ => false)) &&
  coeffsOK dep Lg g.ns &&
  decide ((g.n : FQ m) * g.expoA σ Lg =
    (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0) &&
  depFree rep k dep (freeMono σ Lg g.ns)

end A1

end Risch.S2b.N1aDraft
