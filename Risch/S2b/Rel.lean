import Risch.TB.Instance

/-!
# ADR 0051 S2b-R: the relation route's definitions (C-D9–C-D12, C-D16)

Moved verbatim from the signed draft `notes/decisions/0051-draft/v3.4/Draft.lean` (v3.4, the lead
2026-12-01): section `Rel` (C-D9–C-D12, C-D16), C-D3's `symVar` and C-D4's `SubR`, which C-S4's
statement reads. The proofs are in `Risch/S2b/RelSound.lean` (C-S4, C-D16's lemma) and
`Risch/S2b/Kummer.lean` (C-S5).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

/-! ## C-D9–C-D12 (v2, H-3): the `notFree` route — the ledger relation, the split, irreducibility -/

section Rel

mutual
/-- `x` mentions the variable `v` (sparse polynomial). -/
def spMentions (v : ℕ) : SP → Bool
  | .c _ => false
  | .p w ts => w = v || spMentionsTs v ts
def spMentionsTs (v : ℕ) : List (ℕ × SP) → Bool
  | [] => false
  | (_, a) :: ts => spMentions v a || spMentionsTs v ts
end

/-- `x ∈ FQ m` is free of the variable `v` (a checked representative). -/
def freeOfVar (rep : FQRep) {m : ℕ} (v : ℕ) (x : FQ m) : Bool :=
  match FQOps.rep? rep x with
  | some r => !spMentions v r.n.val && !spMentions v r.d.val
  | none => false

/-- `x`'s denominator is free of `v` (its numerator may mention it). -/
def denFreeOfVar (rep : FQRep) {m : ℕ} (v : ℕ) (x : FQ m) : Bool :=
  match FQOps.rep? rep x with
  | some r => !spMentions v r.d.val
  | none => false

/-- **C-D16 (v3, re-review N-1). The tower is free of the variable `v`:** every step's datum (a
log's argument, an exp's argument) has coefficients free of `v`. The derivation of `FQ m` is zero
(the symbols are constants), so the generators' derivatives are then free of `v` too, and the parts
of a split run over a differential subfield not containing `σ_j` (C-S5's `DifferentialAlgebra F₀ F`;
the review's `eC = exp((σ² − 2)·x)/x` violates it). -/
def towerFreeOfVar (rep : FQRep) {m : ℕ} (v : ℕ) : {n : ℕ} → TowerK (FQ m) n → Bool
  | 0, .base => true
  | n + 1, .snoc T (.log u _) => towerFreeOfVar rep v T && (coeffsF n u).all (freeOfVar rep v)
  | n + 1, .snoc T (.exp b) => towerFreeOfVar rep v T && (coeffsF n b).all (freeOfVar rep v)

/-- **C-D9 (v2, H-3). A relation certificate** (a witness): the exp entry at ledger position `j`
(its symbol `σ_j = E(a_j)`), a prime `p`, and integers `ns` on the other entries with
`p·a_j = Σ nᵢ·aᵢ` (`aᵢ` the entries' exponents: `c·σᵢ` for a log entry, `a` for an exp entry). -/
structure RelCert where
  j : ℕ
  p : ℕ
  ns : List ℤ

/-- **C-D9. The relation's value side, computed by the run:** `β = Π bᵢ^{nᵢ}` over the other
entries (`b` the entry's value side: the log entry's `b`, the exp entry's symbol). -/
def RelCert.beta {K : Type} [Field K] (σ : List K) (Lg : List (LedgerE K)) (rc : RelCert) : K :=
  ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
    (fun en acc => (en.1.b σ) ^ en.2 * acc) 1

/-- **C-D9. The run's check of a relation:** `p` prime, `j` an exp entry, the exponent identity
`p·a_j = Σ nᵢ·aᵢ` (`nⱼ` unused), and `β` free of `σ_j` (its variable `v`). Exponentiated in any
structure consistent with the ledger it gives `σ_j^p = β` (C-S4). -/
def RelCert.check (rep : FQRep) {m : ℕ} (v : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) : Bool :=
  decide rc.p.Prime && rc.ns.length == Lg.length &&
  -- an absolute log entry (`E(2a) = b²`) takes no part in a relation (v2: excluded, not squared)
  (Lg.zip rc.ns).all (fun en => en.2 == 0 || match en.1 with | .logK _ _ _ true => false | _ => true) &&
  (match Lg.find? (fun e => e.idx == rc.j) with
    | some (.expK _ aj) =>
      decide ((rc.p : FQ m) * aj = ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
        (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)
    | _ => false) &&
  freeOfVar rep v (rc.beta σ Lg)

/-- **C-D10 (v2, H-3). A split certificate** (a witness): `f = Σ_{i<p} σ_j^i·fᵢ + (σ_j^p − β)·g`,
the `fᵢ` free of `σ_j`, `g`'s denominators free of `σ_j` (so the specialization `σ_j ↦ s_j` is
defined on it). -/
structure SplitCert {m : ℕ} (n : ℕ) where
  fs : List (LvlK (FQ m) n)
  g : LvlK (FQ m) n

/-- The coefficients of a level element's denominators, through the levels (`coeffsF`'s denominator
half). -/
def denCoeffs {K : Type} [Field K] [DecidableEq K] [CharZero K] : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n) ++
      ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff).flatMap (denCoeffs n)

/-- **C-D10. The run's check of a split** (`top` and `β` computed by the run). -/
def SplitCert.check (rep : FQRep) {m n : ℕ} (v p : ℕ) (σj β : FQ m) (top : LvlK (FQ m) n)
    (sc : SplitCert (m := m) n) : Bool :=
  sc.fs.length == p &&
  sc.fs.all (fun fi => (coeffsF n fi).all (freeOfVar rep (m := m) v)) &&
  (denCoeffs n sc.g).all (freeOfVar rep (m := m) v) &&
  (coeffsF n sc.g).all (denFreeOfVar rep (m := m) v) &&
  decide (top = (sc.fs.zipIdx.map fun fi => LvlK.cst n σj ^ fi.2 * fi.1).sum +
    (LvlK.cst n σj ^ p - LvlK.cst n β) * sc.g)

/-- A natural `p`-th root, if exact (binary search). -/
def natRootExact (a p : ℕ) : Bool :=
  let rec go : ℕ → ℕ → ℕ → Bool
    | 0, _, _ => false
    | fuel + 1, lo, hi =>
      if lo > hi then false else
      let mid := (lo + hi) / 2
      let v := mid ^ p
      if v = a then true else if v < a then go fuel (mid + 1) hi else go fuel lo (mid - 1)
  go (Nat.log 2 a + 2) 0 a

/-- `q ∈ ℚ` is a `p`-th power in `ℚ` (numerator up to sign, and denominator, are exact powers; a
negative numerator needs `p` odd). -/
def isPowQ (q : ℚ) (p : ℕ) : Bool :=
  (q.num ≥ 0 || p % 2 = 1) && natRootExact q.num.natAbs p && natRootExact q.den p

/-- **C-D11 (v2, H-3). The irreducibility certificate** (a witness): a rational point where `β`'s
value is defined, nonzero, and not a `p`-th power in `ℚ`. Then `β` is no `p`-th power in `FQ m`
(evaluate a root `b = n/d`: `dᵖ ∼ den β` is nonzero there), so `X^p − C β` is irreducible
(`X_pow_sub_C_irreducible_of_prime`, C-S5). -/
def irrCheck (rep : FQRep) {m : ℕ} (pt : ℕ → ℚ) (p : ℕ) (β : FQ m) : Bool :=
  match FQOps.evalAt rep pt β with
  | some q => q ≠ 0 && !isPowQ q p
  | none => false

/-- **C-D12. The relation proposer** (untrusted): candidates, each checked by C-D9–C-D11; the run
takes the first that passes. -/
abbrev RelProp := ∀ {m n : ℕ}, List (FQ m) → List (LedgerE (FQ m)) → LvlK (FQ m) n →
  List (RelCert × SplitCert (m := m) n × (ℕ → ℚ))

end Rel

/-- The symbol `σ_j`'s variable in `FQ (k + J)` (`symsFQ`). -/
def symVar (k j : ℕ) : ℕ := k + 1 + j

/-- The subring `ι(K₀)[σ]` (ADR 0055's `CertInA` domain). -/
abbrev SubR {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) : Subring K :=
  Subring.closure (Set.range ι ∪ {y | y ∈ σ})

end Risch.S2b
