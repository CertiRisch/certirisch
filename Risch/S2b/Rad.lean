import Risch.S2b.Rel

/-!
# ADR 0064 N1-D1–D4: radical certificates (signed off 2026-12-11; amended at §10 and A1, 2026-12-12)

The constant field extended by all certified multiplicative relations among the ledger's constants
(the lead's decision (3)+(4)): **cyclic radical generators**, monomials
`θ_g = Π_e b_e^{us_e}` in the dependent symbols with `n_g·Σ us_e·a_e = Σ nᵢ·aᵢ` over the free entries,
so `θ_g^{n_g} = w_g := Π bᵢ^{nᵢ}` (N1-S1); every dependent symbol **derived** from them,
`σ_j = Π θ_g^{cs_g}·Π bᵢ^{msᵢ}` (N1-S1′); and a split
`f = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g + Σ_j (σ_j − Π θ^{cs}·w′_j)·k_j` with the parts free of
the dependent symbols. ADR 0051's single prime step (C-D9–C-D11, kept) is the case of one generator
of prime order, `θ = σ_j`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

section Rad

variable {m : ℕ}

/-- **N1-D1 (amended, ADR 0064 §10, A1; signed off 2026-12-12). A cyclic generator** (a witness):
its monomial `θ = Π_e b_e^{us_e}` over the ledger's entries (`us` nonzero only on exp entries with a
dependent index, so `b_e = σ_{idx e}`), its order `n ≥ 2`, and integers `ns`, one per ledger entry,
zero on the dependent entries, with `n·Σ_e us_e·a_e = Σ_i ns_i·a_i`. -/
structure RadGen where
  us : List ℕ
  n : ℕ
  ns : List ℤ
  deriving DecidableEq

/-- **N1-D1′ (new, ADR 0064 §10; signed off 2026-12-12). A derived dependent symbol** (a witness):
the entry `j`, its exponents `cs` on the generators, and integers `ms`, one per ledger entry, zero on
the dependent entries, with `a_j = Σ_g cs_g·(Σ_e us_{g,e}·a_e) + Σ_i ms_i·a_i`. -/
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

/-- The dependent entries' indices. -/
def RadCert.dep (rc : RadCert) : List ℕ := rc.ders.map (·.j)

/-- **N1-D1 (A1).** A generator's monomial `θ = Π_e b_e^{us_e}`, over the entries in order (computed
by the run). -/
def RadGen.mono (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.us).foldr (fun eu acc => eu.1.b σ ^ eu.2 * acc) 1

/-- **N1-D1 (A1).** A generator's exponent `Σ_e us_e·a_e`, over the entries in order (computed by the
run). -/
def RadGen.expo (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.us).foldr (fun eu acc => (eu.2 : FQ m) * eu.1.a σ + acc) 0

/-- `Π_i b_i^{z_i}` over the ledger (a generator's radicand, a derived symbol's free factor; computed
by the run). -/
def freeMono (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (zs : List ℤ) : FQ m :=
  (Lg.zip zs).foldr (fun en acc => (en.1.b σ) ^ en.2 * acc) 1

/-- `x` mentions none of the dependent symbols. -/
def depFree (rep : FQRep) (k : ℕ) (dep : List ℕ) (x : FQ m) : Bool :=
  dep.all fun j => freeOfVar rep (symVar k j) x

/-- `x`'s denominator mentions none of the dependent symbols (so `x ∈ R_D`). -/
def depDenFree (rep : FQRep) (k : ℕ) (dep : List ℕ) (x : FQ m) : Bool :=
  dep.all fun j => denFreeOfVar rep (symVar k j) x

/-- The coefficient list is one per entry, zero on the dependent entries and on absolute log
entries. -/
def coeffsOK (dep : List ℕ) (Lg : List (LedgerE (FQ m))) (zs : List ℤ) : Bool :=
  zs.length == Lg.length && (Lg.zip zs).all (fun en => en.2 == 0 ||
    (!dep.contains en.1.idx && match en.1 with | .logK _ _ _ true => false | _ => true))

/-- **N1-D2 (amended, A1). The run's check of a generator**: `n ≥ 2`; one monomial exponent per
entry, nonzero only on exp entries with a dependent index; `ns` as `coeffsOK`; the exponent identity
`n·expo = Σ ns_i·a_i`; the radicand free of the dependent symbols. -/
def RadGen.check (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (g : RadGen) : Bool :=
  2 ≤ g.n && g.us.length == Lg.length &&
  (Lg.zip g.us).all (fun eu => eu.2 == 0 ||
    (dep.contains eu.1.idx && match eu.1 with | .expK .. => true | _ => false)) &&
  coeffsOK dep Lg g.ns &&
  decide ((g.n : FQ m) * g.expo σ Lg =
    (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0) &&
  depFree rep k dep (freeMono σ Lg g.ns)

/-- **N1-D2 (new). The run's check of a derived symbol**: `j` an exp entry; one exponent per
generator; `ms` as `coeffsOK`; the exponent identity; the free factor free of the dependent
symbols. -/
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

/-- The exponent vectors `e ∈ Π_g [0, n_g)`, in lexicographic order. -/
def boxIdx : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun e => (boxIdx ns).map (e :: ·)

/-- **N1-D3 (amended, F4; signed off 2026-12-12). A split certificate** (witnesses only): the parts'
numerators `fs`, the relation cofactors `hs`, `ks`, the multiplier `d` and its relation cofactors
`hs'`, `ks'`. -/
structure SplitCertR (m n : ℕ) where
  fs : List (LvlK (FQ m) n)
  hs : List (LvlK (FQ m) n)
  ks : List (LvlK (FQ m) n)
  d : LvlK (FQ m) n
  hs' : List (LvlK (FQ m) n)
  ks' : List (LvlK (FQ m) n)

/-- **N1-D3 (F4). The relation combination** `Σ_g (θ_g^{n_g} − w_g)·h_g + Σ_j (σ_j − Π θ^{cs}·w′_j)·k_j`,
with `θ_g`, `w_g`, `w′_j` computed by the run from the certificate `rc` and the ledger. -/
def rels {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (hs ks : List (LvlK (FQ m) n)) : LvlK (FQ m) n :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  ((rc.gens.zip hs).map fun gh =>
      (θ gh.1 ^ gh.1.n - LvlK.cst n (freeMono σ Lg gh.1.ns)) * gh.2).sum +
    ((rc.ders.zip ks).map fun dk =>
      (LvlK.cst n (σ.getD dk.1.j 0) - mono dk.1.cs * LvlK.cst n (freeMono σ Lg dk.1.ms)) * dk.2).sum

/-- **N1-D3 (F4). `N₀`, computed by the run**: the multiplier without its relation terms. -/
def SplitCertR.n0 {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (sc : SplitCertR m n) : LvlK (FQ m) n :=
  sc.d - rels σ Lg rc sc.hs' sc.ks'

/-- **N1-D3 (F4). The parts the run decides**: `f_e / N₀`. -/
def SplitCertR.parts {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (sc : SplitCertR m n) : List (LvlK (FQ m) n) :=
  sc.fs.map (· / sc.n0 σ Lg rc)

/-- **N1-D3 (amended, A1 and F4). The run's check of a split** (`top`, the `θ_g`, the `w_g`, the
`w′_j` and `N₀` computed by the run). -/
def SplitCertR.check (rep : FQRep) (k : ℕ) {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertR m n) : Bool :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  let box := boxIdx (rc.gens.map (·.n))
  let side := fun (x : LvlK (FQ m) n) => (denCoeffs n x).all (depFree rep k rc.dep) &&
    (coeffsF n x).all (depDenFree rep k rc.dep)
  let n0 := sc.n0 σ Lg rc
  sc.fs.length == box.length && sc.hs.length == rc.gens.length && sc.ks.length == rc.ders.length &&
  sc.hs'.length == rc.gens.length && sc.ks'.length == rc.ders.length &&
  sc.fs.all (fun fi => (coeffsF n fi).all (depFree rep k rc.dep)) &&
  sc.hs.all side && sc.ks.all side && side sc.d && sc.hs'.all side && sc.ks'.all side &&
  (coeffsF n n0).all (depFree rep k rc.dep) && decide (n0 ≠ 0) &&
  decide (sc.d * top = ((box.zip sc.fs).map fun ef => mono ef.1 * ef.2).sum +
    rels σ Lg rc sc.hs sc.ks)

/-- **C-D12 (amended, ADR 0064 N1-D4: the radical proposer)** (untrusted): candidates, each
re-checked by N1-D2 and N1-D3; the run takes the first that passes. -/
abbrev RelProp := ∀ {m n : ℕ}, List (FQ m) → List (LedgerE (FQ m)) → LvlK (FQ m) n →
  List (RadCert × SplitCertR m n)

end Rad

end Risch.S2b
