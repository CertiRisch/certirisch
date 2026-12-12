import Risch.S2b.RanRad
import Risch.FF.Canon

/-!
# ADR 0064 N1.2 (draft, for sign-off): C-D13's body, the radical proposer `radDyn`

Untrusted and computable (rule 9c: every candidate is re-checked by the run, N1-D2/D3 and
`radRoute`'s other checks). `RelProp` gives the proposer `σ`, the ledger and `top` only, so it reads
`k = m − σ.length` and computes with the canonical representative `repCanon` (lawful, A2-S7).

**The body** (C-D13, signed text after sign-off): one candidate, built in three steps.
1. `splitLedger`: the ledger in order, log entries free; an exp entry whose exponent is a rational
   combination of the free entries' exponents (`spanQS`, the run's own span routine) is dependent,
   with its coordinates; otherwise free.
2. `gensOf` and the **Smith-form step** `directSum`: each dependent entry is a generator of order
   `n_j = lcm` of its coordinates' denominators, `ns = n_j · coordinates` (zero off the free entries).
   Under N1-D2 as signed every dependent entry is a generator, so the certificate's degree clause can
   hold only if the dependents' classes in `ℚ^B/ℤ^B` (`B` the free entries) form a direct sum of
   cyclic groups of orders `n_j`; `directSum` decides it by the Smith form of the integer matrix of
   the classes (`|G| = Π n_j`). If not, no candidate (§9: the related-radicals gap).
3. `reduceTop`: the split, by reducing `top` modulo `θ_g^{n_g} − w_g`, one generator at a time,
   rationalizing denominators that mention a radical by its norm (the product of the conjugates,
   computed as a resultant in `θ_g`).
-/

namespace Risch.S2b.N12Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

variable {m n : ℕ}

/-- The entries' exponents. -/
def expsOf (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) : List (FQ m) := Lg.map (·.a σ)

/-- **Step 1 (untrusted).** The free entries' indices, and each dependent exp entry with its
coordinates on the free entries' exponents, in ledger order (log entries free; an exp entry free
unless `spanQS` finds coordinates). -/
def splitLedger (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) :
    List ℕ × List (ℕ × List (ℕ × ℚ)) :=
  Lg.zipIdx.foldl (fun (acc : List ℕ × List (ℕ × List (ℕ × ℚ))) ei =>
    let (free, deps) := acc
    match ei.1 with
    | .logK .. => (free ++ [ei.2], deps)
    | .expK _ a =>
      let fa := free.map fun i => (Lg.getD i (.expK 0 0)).a σ
      match spanQS (k := 0) (fun i : Fin fa.length => LvlK.cst 0 (fa.get i)) (LvlK.cst 0 a) with
      | some r => (free, deps ++ [(ei.2, (List.finRange fa.length).map fun i => (free.getD i.1 0, r i))])
      | none => (free ++ [ei.2], deps)) ([], [])

/-- **Step 2 (untrusted).** One generator per dependent entry: order `n = lcm` of the coordinates'
denominators, `ns = n · coordinates` (zero elsewhere). -/
def gensOf (len : ℕ) (deps : List (ℕ × List (ℕ × ℚ))) : List RadGen :=
  deps.map fun d =>
    let nOrd := d.2.foldl (fun acc ir => Nat.lcm acc ir.2.den) 1
    ⟨d.1, nOrd, (List.range len).map fun l =>
      ((d.2.find? (·.1 = l)).map fun ir => (ir.2 * (nOrd : ℚ)).num).getD 0⟩

/-- **Step 2, the Smith-form step (untrusted).** The dependents' classes in `ℚ^B/ℤ^B` form a direct
sum of cyclic groups of orders `n_j`: the Smith form of the integer matrix `[n·r_j]` over the free
coordinates, with the lattice `n·ℤ^B`, has the product of its elementary divisors' cofactors equal to
`Π n_j`. (Body: a Smith-form routine over `ℤ`, to be written at N1.2.) -/
def directSum (gens : List RadGen) (free : List ℕ) : Bool := sorry

/-- **Step 3 (untrusted).** The split: `top` reduced modulo `θ_g^{n_g} − w_g`, one generator at a
time, denominators mentioning `θ_g` rationalized by the norm (a resultant in `θ_g`); `none` when the
reduction fails. (Body: to be written at N1.2.) -/
def reduceTop (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (top : LvlK (FQ m) n) : Option (SplitCertR m n) := sorry

/-- **C-D13's body (N1.2; for sign-off). The radical proposer.** -/
def radDyn : RelProp := fun {m n} σ Lg top =>
  let k := m - σ.length
  let (free, deps) := splitLedger σ Lg
  if deps = [] then [] else
  let gens := gensOf Lg.length deps
  if !directSum gens free then [] else
  let rc : RadCert := ⟨gens⟩
  match reduceTop k σ Lg rc top with
  | some sc => [(rc, sc)]
  | none => []

end Risch.S2b.N12Draft
