import Risch.Exp.PolyStages

/-!
# ADR 0051 (S2b): B-D10's `ℚ`-side definitions and the weak normalizer over `K₀` (low module)

Moved from `Risch/S2b/Ops.lean` (text unchanged; stage S2b-E) so that the exp path's generic bodies
in `Risch/P11b/Exec.lean` can take `ops : ExpOps K₀ K` (v3.10 item 6, the B-D10 amendment): this
module imports only `Risch.Exp.PolyStages`. Here: `ExpOps` (B-D10, with the amendment's
`posIntRoots`), `posIntRootsQ`, `ExpOps.ofQ`, `ExpOps.PosIntRootsLawful`, `WeakNormEvXG` and its
check with the pin B-S5c; and the re-typed weak normalizer (`weakNormEvForGK`, `weakNormWitGK`,
`weakNormWitK`; S2b-E). `ExpOps.span` and `posIntRootsK` (Part A's readers) stay in `Ops.lean`; the
weak normalizer's pins are in `WeakNormK.lean`, the lawfulness proofs in `PosIntRoots.lean`.
-/

namespace Risch.S2b

open Risch Risch.Run
open scoped Differential

section Ops

/-- **B-D10. The constant operations** a re-typed exp-path body takes. -/
structure ExpOps (K₀ K : Type) [Field K₀] [Field K] where
  /-- rational reader (integer tests: `intOfG`, `intLimFrom`, `stripG`'s residues) -/
  toRat? : K → Option ℚ
  /-- the monic resultant's coefficients read into `K₀` (`logPartT`, the weak normalizer) -/
  readMonic : Poly K → Option (Poly K₀)
  /-- "nonzero, no positive integer root" over `K₀` (the weak normalizer's check) -/
  posInt : Poly K₀ → Bool
  /-- `K₀[z] → K[z]` -/
  liftP : Poly K₀ → Poly K
  /-- the positive integer roots of a polynomial over `K₀` (the weak normalizer's exponents;
  B-D10 amendment, the lead 2026-12-01; lawful: `ExpOps.PosIntRootsLawful`) -/
  posIntRoots : Poly K₀ → List ℚ

/-- **B-D10 (amendment). Today's positive integer roots** of `r₀ ∈ ℚ[z]` (`weakNormWitG`'s text:
the fast finder, then the complete `rationalRoots` on the deflated rest, filtered to positive
integers). -/
def posIntRootsQ (r₀ : Poly ℚ) : List ℚ :=
  let fast := Poly.fastRationalRoots r₀
  let p₁ := Poly.deflateRoots r₀ fast
  let slow := if p₁.natDegree = 0 ∨ (Poly.noRootPrime p₁).isSome then [] else Poly.rationalRoots p₁
  (fast ++ slow).dedup.filter fun (n : ℚ) => decide (0 < n ∧ n.den = 1)

/-- **B-D10. Today's readers** (`ℚ`). -/
def ExpOps.ofQ (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    ExpOps ℚ K :=
  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K, posIntRootsQ⟩

/-- **B-D10 (amendment). `posIntRoots` is lawful:** it lists only positive integer roots, and every
positive integer root of a polynomial with a nonzero constant term (the precondition of today's
completeness proof, `mem_nsOf`; the weak normalizer's `r₀` has it). Assumed where the weak
normalizer's completeness is used; proved for both instances (`ExpOps.ofQ_lawful`,
`ExpOps.span_lawful`). -/
structure ExpOps.PosIntRootsLawful {K₀ K : Type} [Field K₀] [DecidableEq K₀] [Field K]
    (ops : ExpOps K₀ K) : Prop where
  sound : ∀ (g : Poly K₀) (q : ℚ), q ∈ ops.posIntRoots g →
    0 < q ∧ q.den = 1 ∧ (CompPoly.CPolynomial.toPoly g).eval (q : K₀) = 0
  complete : ∀ (g : Poly K₀), (CompPoly.CPolynomial.toPoly g).eval 0 ≠ 0 →
    ∀ n : ℕ, 0 < n → (CompPoly.CPolynomial.toPoly g).eval (n : K₀) = 0 →
      (n : ℚ) ∈ ops.posIntRoots g

/-- **B-D10 (re-types `WeakNormEvX`, `r₀ : Poly ℚ ↦ Poly K₀`).** -/
structure WeakNormEvXG (K₀ K : Type) [Field K₀] [Field K] where
  sp : SplitEvX K
  g1 : GcdEvX K
  g2 : GcdEvX K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdEvX K
  r₀ : Poly K₀
  A : Poly K
  B : Poly K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **B-D10 (re-types `WeakNormEvX.check` with the operations).** -/
def WeakNormEvXG.check {K₀ : Type} [Field K₀] [FastResultant K] (ops : ExpOps K₀ K) (η : Poly K)
    (f : Frac K) (e : WeakNormEvXG K₀ K) : Bool :=
  e.sp.check η f.1.den && e.g1.check e.sp.dn (Poly.polyDM η e.sp.dn) &&
    e.g2.check e.g1.qa e.g1.g && decide (f.1.den = e.g2.qa * e.c) &&
    decide (f.1.num = e.a * e.c + e.b * e.g2.qa) &&
    e.rs.check (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)
      (CompPoly.CPolynomial.derivative (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)) &&
    decide (ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa) && ops.posInt e.r₀

/-- **B-S5c (proved, `rfl`; v2, H-2: a pin).** At `ℚ` with today's readers the re-typed check is
today's `WeakNormEvX.check`. -/
theorem WeakNormEvXG.check_ofQ [Risch.Run.ToRat K] [FastResultant K] (η : Poly K) (f : Frac K)
    (e : Risch.Exp.WeakNormEvX K) :
    WeakNormEvXG.check (ExpOps.ofQ K) η f ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ =
      e.check η f :=
  rfl

end Ops

section WeakNorm

open Risch.Exp

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **The weak-normality witness over `K₀`** (`weakNormEvForG` with `readMonic ↦ ops.readMonic`,
`r₀ : Poly ℚ ↦ Poly K₀`; an unverified producer, `WeakNormEvXG.check ops` decides), for `Dt = tp`
and a splitting producer. -/
def weakNormEvForGK [FastResultant K] (ops : ExpOps K₀ K) (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) : WeakNormEvXG K₀ K :=
  let sp := split f.1.den
  let g1 := gcdWit sp.dn (Poly.polyDM tp sp.dn)
  let g2 := gcdWit g1.qa g1.g
  let d₁ := g2.qa
  let c := CompPoly.CPolynomial.divR f.1.den d₁
  let bz := gcdWit c d₁
  let a := CompPoly.CPolynomial.modU (bz.s * f.1.num) d₁
  let b := CompPoly.CPolynomial.divR (f.1.num - a * c) d₁
  let r := rtResultantF a (Poly.polyDM tp d₁) d₁
  let rs := gcdWit r (CompPoly.CPolynomial.derivative r)
  let gk := gcdWit rs.qa (dz rs.qa)
  let r₀ := (ops.readMonic gk.g).getD 1
  ⟨sp, g1, g2, c, a, b, rs, r₀, gk.s, gk.t⟩

/-- **Weak normalization over `K₀`** (`weakNormWitG` with `ops`; Thm 6.1.1, an unverified producer):
`q` and the witness for `f − Dq/q`, with `q = ∏ gcd(a − n·Dd₁, d₁)ⁿ` over the positive integer roots
`n` of `r₀ ∈ K₀[z]`, listed by `ops.posIntRoots` (the B-D10 amendment). -/
def weakNormWitGK [FastResultant K] (ops : ExpOps K₀ K) (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) : Poly K × WeakNormEvXG K₀ K :=
  let e := weakNormEvForGK ops tp split f
  let ns : List ℚ := ops.posIntRoots e.r₀
  if ns.isEmpty then (1, e) else
  let d₁ := e.g2.qa
  let q := ns.foldl (fun (acc : Poly K) (n : ℚ) => acc * CompPoly.CPolynomial.gcdU
    (e.a - CompPoly.CPolynomial.C (n : K) * Poly.polyDM tp d₁) d₁ ^ n.num.toNat) 1
  let f' := f - Run.ofP (Poly.polyDM tp q) / Run.ofP q
  (q, weakNormEvForGK ops tp split f')

/-- Weak normalization at an exp level over `K₀` (`weakNormWit` with `ops`). -/
def weakNormWitK [FastResultant K] (ops : ExpOps K₀ K) (η₀ : K) (f : Frac K) :
    Poly K × WeakNormEvXG K₀ K :=
  weakNormWitGK ops (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (splitWitExp η₀) f

end WeakNorm

end Risch.S2b
