import Mathlib

/-!
# ADR 0047 pilot (scratch): proving the spike's sparse recursive polynomials correct

`RP` as a total inductive (the spike's are `partial def`s), its denotation into Mathlib's
`MvPolynomial ℕ ℤ`, and the correctness of `neg` and `add` (the merge of sorted term lists).
Measured: lines and time, to estimate decision 4 (b).
-/

namespace Pilot

inductive RP where
  | c : ℤ → RP
  | p : ℕ → List (ℕ × RP) → RP

open MvPolynomial

/-- The denotation: `c a ↦ a`, `p v ts ↦ Σ X_v^e · ⟦a⟧`. -/
noncomputable def den : RP → MvPolynomial ℕ ℤ
  | .c a => C a
  | .p v ts => denT v ts
where denT (v : ℕ) : List (ℕ × RP) → MvPolynomial ℕ ℤ
  | [] => 0
  | (e, a) :: ts => X v ^ e * den a + denT v ts

def neg : RP → RP
  | .c a => .c (-a)
  | .p v ts => .p v (negT ts)
where negT : List (ℕ × RP) → List (ℕ × RP)
  | [] => []
  | (e, a) :: ts => (e, neg a) :: negT ts

mutual
theorem den_neg : ∀ x : RP, den (neg x) = - den x
  | .c a => by simp [neg, den]
  | .p v ts => by simp only [neg, den]; exact denT_negT v ts
theorem denT_negT (v : ℕ) : ∀ ts : List (ℕ × RP), den.denT v (neg.negT ts) = - den.denT v ts
  | [] => by simp [neg.negT, den.denT]
  | (e, a) :: ts => by
    simp only [neg.negT, den.denT, den_neg a, denT_negT v ts]; ring
end

/-- Adding two term lists of the same variable (sorted by decreasing exponent), with a given adder
for coefficients. -/
def addT (f : RP → RP → RP) : List (ℕ × RP) → List (ℕ × RP) → List (ℕ × RP)
  | [], us => us
  | ts, [] => ts
  | (d, a) :: ts, (e, b) :: us =>
    if d > e then (d, a) :: addT f ts ((e, b) :: us)
    else if d < e then (e, b) :: addT f ((d, a) :: ts) us
    else (d, f a b) :: addT f ts us
termination_by ts us => ts.length + us.length

theorem denT_addT (v : ℕ) (f : RP → RP → RP) (hf : ∀ a b, den (f a b) = den a + den b) :
    ∀ ts us, den.denT v (addT f ts us) = den.denT v ts + den.denT v us
  | [], us => by simp [addT, den.denT]
  | (d, a) :: ts, [] => by simp [addT, den.denT]
  | (d, a) :: ts, (e, b) :: us => by
    unfold addT
    split_ifs with h1 h2
    · simp only [den.denT, denT_addT v f hf ts ((e, b) :: us)]; ring
    · simp only [den.denT, denT_addT v f hf ((d, a) :: ts) us]; ring
    · have : d = e := by omega
      subst this
      simp only [den.denT, hf, denT_addT v f hf ts us]; ring
termination_by ts us => ts.length + us.length

end Pilot
