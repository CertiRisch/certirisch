import Risch.S2b.Rel

/-!
# ADR 0064 N1-D1–D4: radical certificates (signed off 2026-12-11)

The constant field extended by all certified multiplicative relations among the ledger's constants
(the lead's decision (3)+(4)): **cyclic radical generators** `θ_g = σ_{j_g}` with
`n_g·a_{j_g} = Σ nᵢ·aᵢ` over the free entries, so `θ_g^{n_g} = w_g := Π bᵢ^{nᵢ}` (N1-S1), and a
split `f = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g` with every part free of the dependent symbols.
ADR 0051's single prime step (C-D9–C-D11, kept) is the case of one generator of prime order.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

section Rad

variable {m : ℕ}

/-- **N1-D1. A cyclic radical generator** (a witness): the dependent exp entry `j` (its symbol
`θ = σ_j`), its order `n ≥ 2`, and integers `ns`, one per ledger entry, with
`n·a_j = Σ nᵢ·aᵢ` over the **free** entries (`ns` is `0` on dependent entries). -/
structure RadGen where
  j : ℕ
  n : ℕ
  ns : List ℤ
  deriving DecidableEq

/-- **N1-D1. The generator's radicand, computed by the run:** `w = Π bᵢ^{nᵢ}` (`b` the entry's
value side: a log entry's `b`, an exp entry's symbol). -/
def RadGen.w (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.ns).foldr (fun en acc => (en.1.b σ) ^ en.2 * acc) 1

/-- **N1-D2. A radical certificate** (a witness): the cyclic generators. The dependent symbols are
`gens.map (·.j)`; every other entry is free. -/
structure RadCert where
  gens : List RadGen
  deriving DecidableEq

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

/-- **C-D12 (amended, ADR 0064 N1-D4: the radical proposer)** (untrusted): candidates, each
re-checked by N1-D2 and N1-D3; the run takes the first that passes. -/
abbrev RelProp := ∀ {m n : ℕ}, List (FQ m) → List (LedgerE (FQ m)) → LvlK (FQ m) n →
  List (RadCert × SplitCertR m n)

end Rad

end Risch.S2b
