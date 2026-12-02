import Risch.Roots.Interface
import Risch.FF.Span
import Risch.Rational.YunComplete
import Risch.TB.Interface
import CompPoly.Multivariate.MvPolyEquiv.Instances
import CompPoly.Multivariate.Restrict

/-!
# ADR 0059 Part F: the code of `FQ k`'s root finder (R-D7–R-D14b′, R-D16)

Truncated arithmetic in CompPoly's computable `CMvPolynomial (k + 1) ℚ` (`MQ k`); the
representation (`toMQ`, `ofMQ`), the truncation and shifts, quadratic Newton (`newton`), the
specialization and lucky points (`specQ`, `luckyB`, `pt`, `GoodB`), clearing denominators
(`clearQ`, `repsOf`), the lifting at a point (`liftAt`), and the fast path with its input-derived
bound (`fastBound`, `gridPt`, `fastPoint`; M-3). Untrusted in soundness: every candidate is
verified (`Risch.Roots.FQ.Roots`). The lawful representative (R-D16) and its existence (R-S7).
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

section FQ
variable {k : ℕ}

open CPoly

/-- Truncated arithmetic lives in `ℚ[u₀, …, u_k]` (CompPoly's computable `CMvPolynomial`, with
`polyRingEquiv` to Mathlib's `MvPolynomial (Fin (k + 1)) ℚ`). -/
abbrev MQ (k : ℕ) := CMvPolynomial (k + 1) ℚ

/-- `cᵥ` in `MQ k` (`0` for `v > k`: `denK`'s convention). -/
def varQ (k : ℕ) (v : ℕ) : MQ k :=
  if h : v < k + 1 then CMvPolynomial.X ⟨v, h⟩ else 0

/-- **R-D7. `SP` into `MQ k`:** `denK k`'s meaning, computably (`c a ↦ a`, `p v ts ↦ Σ cᵥᵉ·⟦a⟧`). -/
def toMQ (k : ℕ) : SP → MQ k
  | .c a => CMvPolynomial.C (a : ℚ)
  | .p v ts => toMQT v ts
where toMQT (v : ℕ) : List (ℕ × SP) → MQ k
  | [] => 0
  | (e, a) :: ts => varQ k v ^ e * toMQ k a + toMQT v ts

/-- The polynomial `cᵢ` as a `PolyK k`. -/
def pvar (i : Fin (k + 1)) : PolyK k :=
  ⟨SP.p i [(1, SP.c 1)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩, ⟨1, SP.c 1, [], rfl, by omega⟩⟩,
    i.isLt⟩

def pconst (z : ℤ) : PolyK k := ⟨SP.c z, trivial, trivial⟩

def ppow (a : PolyK k) : ℕ → PolyK k
  | 0 => FQpair.pone
  | n + 1 => FQpair.pmul a (ppow a n)

/-- **R-D8. `MQ k` back into `PolyK k`,** if every coefficient is an integer (else `none`). -/
def ofMQ (p : MQ k) : Option (PolyK k) :=
  p.monomials.foldlM (fun acc m =>
    let q := p.coeff m
    if q.den = 1 then
      some (FQpair.padd acc (FQpair.pmul (pconst q.num)
        ((List.finRange (k + 1)).foldl (fun t i => FQpair.pmul t (ppow (pvar i) (m.get i)))
          FQpair.pone)))
    else none) FQpair.pzero

/-- Keep the monomials of total degree `< n` (`I^n = (u)^n` with `u = c − a`). -/
def tr (n : ℕ) (p : MQ k) : MQ k :=
  if n = 0 then 0 else CMvPolynomial.restrictTotalDegreeOf (n - 1) p

/-- `p(u + a)` and `p(c − a)`: the shift to the point `a` and back. -/
def shiftTo (a : Fin (k + 1) → ℤ) (p : MQ k) : MQ k :=
  CMvPolynomial.eval₂ CMvPolynomial.CHom (fun i => CMvPolynomial.X i + CMvPolynomial.C (a i : ℚ)) p
def shiftBack (a : Fin (k + 1) → ℤ) (p : MQ k) : MQ k :=
  CMvPolynomial.eval₂ CMvPolynomial.CHom (fun i => CMvPolynomial.X i - CMvPolynomial.C (a i : ℚ)) p

/-- `Σ Sᵢ ρⁱ` truncated at `n` (Horner, truncating each step). -/
def evalZ (n : ℕ) (S : List (MQ k)) (ρ : MQ k) : MQ k :=
  S.foldr (fun s acc => tr n (acc * ρ + s)) 0

/-- The coefficients of `dS/dz`. -/
def derivZ (S : List (MQ k)) : List (MQ k) :=
  (S.drop 1).mapIdx fun i s => ((i + 1 : ℕ) : ℚ) • s

/-- **R-D9. The lifting: quadratic Newton modulo `(u)^N`** (the spike's `lift_M`): from the simple
root `ρ₀` of the specialization, the root and the inverse of `S′(root)` each double their
precision. `Su` is `S̃` shifted to the point. Untrusted in soundness (every candidate is verified);
its correctness is R-S9. -/
def newton (N : ℕ) (Su : List (MQ k)) (ρ₀ inv₀ : ℚ) : MQ k :=
  let dSu := derivZ Su
  let rec go : ℕ → ℕ → MQ k → MQ k → MQ k
    | 0, _, ρ, _ => ρ
    | fuel + 1, prec, ρ, inv =>
      if N ≤ prec then ρ else
      let prec' := min (2 * prec) N
      let ρ' := tr prec' (ρ - tr prec' (evalZ prec' Su ρ) * inv)
      let d := tr prec' (evalZ prec' dSu ρ')
      let inv' := tr prec' (inv * (2 - tr prec' (d * inv)))
      go fuel prec' ρ' inv'
  go (N + 1) 1 (CMvPolynomial.C ρ₀) (CMvPolynomial.C inv₀)

/-- The specialization at an integer point, as a polynomial over `ℚ`. -/
def specQ (S : List (MQ k)) (a : Fin (k + 1) → ℤ) : Poly ℚ :=
  CPolynomial.ofArray (S.map fun s => CMvPolynomial.eval (fun i => (a i : ℚ)) s).toArray

/-- **R-D10. A lucky point** for `S̃`: its leading coefficient does not vanish there and the
specialization is squarefree (`gcd(S̃ₐ, S̃ₐ′) = 1`). -/
def luckyB (S : List (MQ k)) (a : Fin (k + 1) → ℤ) : Bool :=
  let Sa := specQ S a
  Sa.natDegree + 1 == S.length && Sa.leadingCoeff != 0 &&
    CPolynomial.gcdMonic Sa (CPolynomial.derivative Sa) == 1

/-- `ℕ → ℤ`, onto (`0, −1, 1, −2, 2, …`). -/
def zig (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

/-- **R-D11. An enumeration of `ℤ^{m}`** by `Nat.unpair` (onto: R-S5a). -/
def pt : (m : ℕ) → ℕ → (Fin m → ℤ)
  | 0, _ => Fin.elim0
  | m + 1, j => Fin.cons (zig (Nat.unpair j).1) (pt m (Nat.unpair j).2)

/-- **R-D12. The cleared polynomial:** from checked representatives `nᵢ/dᵢ` of `S`'s
coefficients, `S̃ᵢ = nᵢ · Π_{j≠i} dⱼ ∈ ℤ[c]` (no content removal: the degree bound does not need a
primitive `S̃`). -/
def clearQ (ps : List (FQpair k)) : List (MQ k) :=
  ps.mapIdx fun i p =>
    toMQ k p.n.val * ((ps.mapIdx fun j q => if i = j then 1 else toMQ k q.d.val).prod)

/-- Checked representatives of the coefficients (`rep?`, ADR 0055 TB-D8: every use checked). -/
def repsOf (rep : Risch.TB.FQRep) (S : Poly (FQ k)) : Option (List (FQpair k)) :=
  (List.range (S.natDegree + 1)).mapM fun i => Risch.TB.FQOps.rep? rep (S.coeff i)

/-- `ps` represent `S`'s coefficients (what `repsOf` checks). -/
def repsOfSpec (S : Poly (FQ k)) (ps : List (FQpair k)) : Prop :=
  ps.length = S.natDegree + 1 ∧ ∀ i < ps.length, FQ.mk (ps.getD i FQpair.zero) = S.coeff i

/-- **R-D13. When a lucky point is known to exist** (decidable): `S ≠ 0` squarefree over `FQ k`
(`gcd(S, S′) = 1`), and `ps` represent its coefficients. R-S5 proves existence from it. -/
def GoodB (S : Poly (FQ k)) (ps : List (FQpair k)) : Prop :=
  S ≠ 0 ∧ CPolynomial.gcdMonic S (CPolynomial.derivative S) = 1 ∧
    ps.length = S.natDegree + 1 ∧ ∀ i < ps.length, FQ.mk (ps.getD i FQpair.zero) = S.coeff i

instance (S : Poly (FQ k)) (ps : List (FQpair k)) : Decidable (GoodB S ps) := by
  unfold GoodB; exact inferInstance

/-- **R-D14a. The lifting at a lucky point `a`:** the rational roots of the specialization, each
lifted to precision `N = D + 1` with `D = totdeg(lc S̃) + totdeg(first nonzero coefficient of S̃)`,
reconstructed as `P = tr_N(lc·ρ_N)` shifted back, kept if its coefficients are integers; the
candidate `P / lc`. Untrusted: the caller verifies every candidate. -/
def liftAt (St : List (MQ k)) (a : Fin (k + 1) → ℤ) : List (FQ k) :=
  let lcS := St.getLastD 0
  let low := (St.find? fun s => s != 0).getD 0
  let N := CMvPolynomial.totalDegree lcS + CMvPolynomial.totalDegree low + 1
  let Su := St.map (shiftTo a)
  let lcu := shiftTo a lcS
  let Sa := specQ St a
  let dSa := CPolynomial.derivative Sa
  (Poly.fastRationalRoots Sa).filterMap fun ρ₀ =>
    let ρN := newton N Su ρ₀ (1 / dSa.eval ρ₀)
    let P := shiftBack a (tr N (lcu * ρN))
    match ofMQ P, ofMQ lcS with
    | some Pk, some lk => (FQpair.mkPair Pk lk).map FQ.mk
    | _, _ => none

/-- The first `j < fuel` from `j₀` with `p j` (a bounded search; no list is built). -/
def searchFrom (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, j => if p j then some j else searchFrom p fuel (j + 1)

/-- **R-D14b′. The fast path's bound** (the lead, M-3): `D = totdeg(lc S̃) + (2n − 1)·e`, where
`n = deg_z S̃` and `e` bounds the total degrees of `S̃`'s coefficients. It bounds the total degree of
`lc(S̃)·Res(S̃, S̃′)` (a Sylvester determinant of size `2n − 1`), which is nonzero when `g` is
squarefree and nonzero at every unlucky point. -/
def fastBound (St : List (MQ k)) : ℕ :=
  CMvPolynomial.totalDegree (St.getLastD 0) +
    (2 * (St.length - 1) - 1) * (St.map CMvPolynomial.totalDegree).foldr max 0

/-- The grid `{zig 0, …, zig (B − 1)}^{k+1}` (`B` distinct integers per coordinate, small ones
first), the `j`-th point by base-`B` digits. -/
def gridPt (k B j : ℕ) : Fin (k + 1) → ℤ := fun i => zig (j / B ^ (i : ℕ) % B)

/-- **R-D14b. The fast path:** the first lucky point for `g̃` itself in the grid of side
`B = D + 1` (R-D14b′). By Schwartz–Zippel, a nonzero polynomial of total degree `≤ D` does not
vanish on the whole grid, so a squarefree `g` always has a lucky point there (R-S19), and the slow
path (Yun over `FQ k`) runs only on non-squarefree `g`. Completeness at whatever point it returns is
R-S13′. -/
def fastPoint (St : List (MQ k)) : Option (Fin (k + 1) → ℤ) :=
  let B := fastBound St + 1
  (searchFrom (fun j => luckyB St (gridPt k B j)) (B ^ (k + 1)) 0).map (gridPt k B)

/-- **R-D16. A lawful representative** (ADR 0051 v3.10 R-3's, for C-S2). -/
def RepLawful (rep : Risch.TB.FQRep) : Prop := ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x

/-- **R-S7 (proved). Non-vacuity:** a lawful representative exists (`Quotient.out`). -/
theorem exists_repLawful : ∃ rep : Risch.TB.FQRep, RepLawful rep :=
  ⟨fun x => Quotient.out x, fun x => Quotient.out_eq x⟩

end FQ

end Risch.Roots
