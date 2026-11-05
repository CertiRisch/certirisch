import Risch
import Risch.P11b.Exec

/-!
# P11b: the cited questions are the run's own (statements v3 review M-2)

Under an oracle that leaves every question undecided, each question `paramExpX0` cites at the
exp top is `askAt T' b0 α s B` with `α` and `B` the **named computations** of statement S5a:
`ExpND.alphaSD`/`ExpND.n0` at `.pSpecialDenom` (p.221), `ExpBD.alphaDB`/`ExpBD.nD0` at
`.pDegreeBound` (p.229), with `F = expND f g` and `nS` from `sdStage`. P9b's question at an exp
level is `askAt T' b0 α₀ .logDeriv 0` with `α₀ = ldAlpha0 α` (S8c).

Negative control (rule 9/9b): the review's fake, `paramExpX0` with one extra question citing a
chosen `α⋆` (a true question the oracle leaves undecided), is rejected by the same check.
-/

open Risch Risch.Exp Risch.Run Risch.P11b

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x

/-- Leaves every question undecided. -/
def undOrc : ElemOracleFam := fun _ _ _ => .undecided

/-- A top question's `α`, as an element of `Lvl 0`. -/
def topα (q : PLDQ Texp) : Option (Lvl 0) :=
  if h : q.j = 0 then some (h ▸ q.α) else none

def isSD : Site → Bool | .pSpecialDenom => true | _ => false
def isDB : Site → Bool | .pDegreeBound => true | _ => false
def isLD : Site → Bool | .logDeriv => true | _ => false

/-- S5a's provenance, checked: every question is one of the two computed ones. -/
def provOk {m : ℕ} (f : Lvl 1) (g : Fin m → Lvl 1) (qs : List (PLDQ Texp)) : Bool :=
  match expND T0 x f g with
  | none => false
  | some F =>
    let nS := match sdStage undOrc T0 x F with | some (nS, _) => nS | none => 0
    let E := expBD T0 x F nS
    qs.all fun q =>
      (isSD q.site && topα q == F.alphaSD && q.bound == F.n0) ||
      (isDB q.site && topα q == E.alphaDB && q.bound == E.nD0)

/-- The honest front end's questions on `(f, g)`, and whether they pass. -/
def honest {m : ℕ} (f : Lvl 1) (g : Fin m → Lvl 1) : Option (ℕ × Bool) :=
  (paramExpX0 undOrc T0 x belowBase f g).map fun (_, qs) => (qs.length, provOk f g qs)

-- special denominator (p.221): `Dy + y = 1/θ`, `α = −1`
#guard honest (m := 1) 1 ![1 / θ] = some (1, true)
-- `Dy − y = θ`: both the p.221 question (`ord b = 0`, `α = 1`) and the p.229 one (`α = 1`)
#guard honest (m := 1) (-1) ![θ] = some (2, true)
-- both sites at once
#guard (honest (m := 2) 1 ![1 / θ, θ]).map (·.2) = some true
#guard ((honest (m := 2) 1 ![1 / θ, θ]).map (·.1)).getD 0 ≥ 1
-- the computed `α`s are the expected ones
#guard ((expND T0 x (m := 1) 1 ![1 / θ]).bind ExpND.alphaSD) = some (-1)

/-- **The review's fake** (M-2): the honest front end plus a question citing a chosen `α⋆`. -/
def fake {m : ℕ} (αs : Lvl 0) (f : Lvl 1) (g : Fin m → Lvl 1) : Option (ℕ × Bool) :=
  (paramExpX0 undOrc T0 x belowBase f g).map fun (_, qs) =>
    let qs' := qs ++ [askAt T0 x αs .pSpecialDenom 0]
    (qs'.length, provOk f g qs')

-- rejected, for a chosen `α⋆ = x` and for `α⋆ = 0` at a bound the run never computes
#guard (fake (m := 1) x (-1) ![θ]).map (·.2) = some false
#guard (fake (m := 1) x 1 ![1 / θ]).map (·.2) = some false

/-- P9b at the exp level (S8c): the question cites `ldAlpha0 α`. -/
def ldProv (α : Lvl 1) : Option Bool :=
  (logDeriv3 undOrc Texp α).map fun (_, qs) =>
    !qs.isEmpty && qs.all fun q => isLD q.site && topα q == ldAlpha0 T0 x α && q.bound == 0

#guard ldProv X = some true                      -- `α₀ = x`
#guard ldAlpha0 T0 x X = some x
#guard ldProv (X + 1 / (θ + 1)) = some true -- with a normal part: the question cites the remainder's `α₀`
/-- A question citing a chosen `α₀ = 0`. -/
def ld0q : PLDQ Texp := askAt T0 x 0 .logDeriv 0

-- negative control: a question citing a different `α₀` is rejected by the same check
#guard ((logDeriv3 undOrc Texp X).map fun (_, qs) =>
  (qs ++ [ld0q]).all fun q =>
    isLD q.site && topα q == ldAlpha0 T0 x X && q.bound == 0) = some false

