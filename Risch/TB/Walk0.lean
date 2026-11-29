import Risch.TB.Exact
import Risch.TB.Real

/-!
# ADR 0055 stage 2b-i: the specialization before the first witness generator

Before any witness generator, every generator's value and every ledger entry's constant are fixed
by the input's actual values and the earlier symbols' values. The **shadow** computes them along the
run's annotations: a log generator reads `Lg` of its argument; an exp generator reads
`(b̂ − q̂ + Σ cⱼθ̂ⱼ)/d`; a new exp entry's constant is `(b̂ − Σ kⱼθ̂ⱼ)/d`; a new log entry's constant is
`b̂ᴺ / (Π ρ̂ⱼ^{kⱼ} · Π B̂ₗ^{mₗ})`. The symbols' values are read from it in creation order
(`E(â)` for an exp entry, `Lg(κ̂)` for a log entry), and the walk shows the specialization agrees.
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

/-! ## The shadow -/

section Shadow

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- The shadow's accumulator: the generators' values `θ̂ⱼ` and radicals' values `ρ̂ⱼ`, and each
ledger entry's values `(â, b̂)` (entry `l`'s `a` and `b` read by the specialization). -/
structure Sh (L : Type u) where
  th : List L
  rd : List L
  ent : List (L × L)

variable (κ'' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) (Lg : List (LedgerE K))
  (s : List L) (epos : List ℕ)

/-- The actual value of the child of the exp or log node at `p`. -/
def chAct (p : ℕ) : L :=
  match e₀.subterms.getD p .x with
  | .exp b | .log b => b.eval κ'' S X
  | _ => 0

/-- `Σ zₗ vₗ` over a list. -/
def zsum (z : List ℤ) (v : List L) : L := (z.zip v).foldr (fun zv acc => (zv.1 : L) * zv.2 + acc) 0

/-- `Π vₗ^{zₗ}` over a list. -/
def zprd (z : List ℤ) (v : List L) : L := (z.zip v).foldr (fun zv acc => zv.2 ^ zv.1 * acc) 1

/-- **One shadow step.** -/
def shStep (acc : Sh L) (pa : ℕ × AnnC K) : Sh L :=
  let p := pa.1
  let cnt := acc.ent.length
  let created := epos.getD cnt (p + 1) = p
  match pa.2 with
  | .genL _ => ⟨acc.th ++ [S.Lg (chAct κ'' S X e₀ p)], acc.rd ++ [chAct κ'' S X e₀ p], acc.ent⟩
  | .genE d c _ m =>
    let qv := zsum m (acc.ent.map (·.1))
    let t := (chAct κ'' S X e₀ p - qv + zsum c acc.th) / (d : L)
    ⟨acc.th ++ [t], acc.rd ++ [S.E t], acc.ent⟩
  | .rwE k m =>
    if created then
      ⟨acc.th, acc.rd, acc.ent ++
        [((chAct κ'' S X e₀ p - zsum k acc.th) / ((m.getD cnt 1 : ℤ) : L), s.getD cnt 0)]⟩
    else acc
  | .rwL N k m =>
    if created then
      ⟨acc.th, acc.rd, acc.ent ++
        [(s.getD cnt 0, chAct κ'' S X e₀ p ^ N / (zprd k acc.rd * zprd m (acc.ent.map (·.2))))]⟩
    else acc
  | _ => acc

/-- **The shadow** of a run's annotations. -/
def shadow (anns : List (ℕ × AnnC K)) : Sh L :=
  anns.foldl (shStep κ'' S X e₀ s epos) ⟨[], [], []⟩

/-- The value a new entry gives its symbol: `E(â)` for an exp entry, `Lg(b̂)` for a log entry. -/
def symVal (ent : LedgerE K) (v : L × L) : L :=
  match ent with
  | .expK .. => S.E v.1
  | .logK .. => S.Lg v.2

end Shadow

end Risch.TB.W0
