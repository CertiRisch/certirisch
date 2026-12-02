import Risch.FF.Span
import Risch.Rational.HenselRoots
import Risch.Rational.YunComplete
import Risch.AlgC.F2.Deliver
import Risch.Const.TotalK
import Risch.TB.Interface
import CompPoly.Multivariate.MvPolyEquiv.Instances
import CompPoly.Multivariate.Restrict

/-!
# ADR 0059 draft v2: a root finder over the constant field `K₀`

v2 (2026-12-02) folds in the review's findings, as the lead signed off: M-1 (`mem_liftAt`, R-S13′,
completeness at any lucky point; R-S8 without `GoodB`; R-S5b removed), M-2 (R-S17, R-S17b, R-S18:
lawful representatives give the same root set; `rest` does not depend on the order), M-3 (the fast
path's input-derived bound, R-D14b′, and its liveness R-S19), L-3 (R-S10 without `Monic`), L-4 (the
empty finder is not complete, R-S20).

Part R: the interface (R-D1–R-D3). Part Q: the `ℚ` instance (R-D4, proved). Part N: from a
factorization system, so `NF P` from F2 (R-D5, R-D6). Part F: `FQ k`, by multivariate truncation
(the lead's decision, 2026-12-01: option M), R-D7–R-D16. Part P: the producer's amendment
(ADR 0039 D6c/Q4), R-D17–R-D18. Statements R-S1–R-S16. `sorry` marks a statement to prove at build.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

/-! ## Part R: the interface -/

/-- **R-D1. A root finder over `K`:** a list of roots of `g` in `K`, each a root (`sound`, for
every `g`, including `0`), without duplicates. The run's producer takes a finder: soundness is all
a run's soundness needs. -/
structure RootFinder (K : Type) [Field K] [DecidableEq K] where
  roots : Poly K → List K
  sound : ∀ g r, r ∈ roots g → (CPolynomial.toPoly g).eval r = 0
  nodup : ∀ g, (roots g).Nodup

/-- **R-D2. Completeness:** every root in `K` of a nonzero `g` is listed. -/
def RootFinder.Complete {K : Type} [Field K] [DecidableEq K] (F : RootFinder K) : Prop :=
  ∀ g r, g ≠ 0 → (CPolynomial.toPoly g).eval r = 0 → r ∈ F.roots g

/-- **R-D3. A root system over `K`:** a complete root finder (an interface, as ADR 0052's
decision 5: Risch code depends on this contract; implementations are instances). -/
structure RootSystem (K : Type) [Field K] [DecidableEq K] extends RootFinder K where
  complete : toRootFinder.Complete

/-- The finder proposing nothing (`dyn`'s roots today, ADR 0039 Q4). Sound; complete only on
polynomials without roots in `K`. -/
def RootFinder.empty (K : Type) [Field K] [DecidableEq K] : RootFinder K :=
  ⟨fun _ => [], fun _ _ h => absurd h List.not_mem_nil, fun _ => List.nodup_nil⟩

/-- **R-S20 (proved; the sanity test for R-D2, L-4).** `Complete` is not trivial: the empty finder
is not complete over `ℚ` (`z` has the root `0`). -/
theorem RootFinder.empty_not_complete : ¬ (RootFinder.empty ℚ).Complete := fun h =>
  absurd (h CPolynomial.X 0 (fun hX => by
      have := congrArg CPolynomial.toPoly hX
      rw [CPolynomial.X_toPoly, CPolynomial.toPoly_zero] at this
      exact Polynomial.X_ne_zero this)
    (by rw [CPolynomial.X_toPoly, Polynomial.eval_X])) List.not_mem_nil

theorem toPoly_ne_zero' {K : Type} [Field K] [DecidableEq K] {g : Poly K} (hg : g ≠ 0) :
    CPolynomial.toPoly g ≠ 0 := fun h =>
  hg (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))

/-! ## Part Q: `ℚ` -/

/-- **R-D4. `ℚ`'s finder: today's** `fastRationalRoots` (the root `0` included; ADR 0007 O2). -/
def rootFinderQ : RootFinder ℚ :=
  ⟨Poly.fastRationalRoots, fun _ _ h => Poly.mem_fastRationalRoots h, Poly.nodup_fastRationalRoots⟩

/-- **R-S1 (proved). `ℚ`'s finder is complete** (`mem_fastRationalRoots_of_eval_eq_zero`). -/
theorem rootFinderQ_complete : rootFinderQ.Complete := fun _ _ hg hr =>
  Poly.mem_fastRationalRoots_of_eval_eq_zero (toPoly_ne_zero' hg) hr

/-- **R-D4. `ℚ`'s root system.** -/
def rootSystemQ : RootSystem ℚ := ⟨rootFinderQ, rootFinderQ_complete⟩

/-! ## Part N: from a factorization system (number fields from F2) -/

section OfFactor
variable {K : Type} [Field K] [DecidableEq K]

/-- **R-D5. The roots read off a factorization:** the roots `−q₀` of its monic linear factors
`z + q₀`, each re-checked by evaluation (so soundness holds for every `g` and every factorization
system), without duplicates; none for `g = 0`. -/
def _root_.Risch.AlgC.FactorSystem.linRoots (F : Risch.AlgC.FactorSystem K) (g : Poly K) : List K :=
  if g = 0 then [] else
  (((F.factor g).filterMap fun qe =>
      if qe.1.natDegree = 1 then some (-(qe.1.coeff 0)) else none).filter
    fun r => decide (g.eval r = 0)).dedup

/-- **R-S2 (proved).** Every listed number is a root. -/
theorem _root_.Risch.AlgC.FactorSystem.linRoots_sound (F : Risch.AlgC.FactorSystem K) (g : Poly K) (r : K)
    (h : r ∈ F.linRoots g) : (CPolynomial.toPoly g).eval r = 0 := by
  unfold Risch.AlgC.FactorSystem.linRoots at h
  split at h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff, CPolynomial.eval_toPoly] at h
    exact h.2

/-- **R-D5. The finder of a factorization system.** -/
def _root_.Risch.AlgC.FactorSystem.toRootFinder (F : Risch.AlgC.FactorSystem K) : RootFinder K :=
  ⟨F.linRoots, F.linRoots_sound, fun g => by
    unfold Risch.AlgC.FactorSystem.linRoots; split
    · exact List.nodup_nil
    · exact List.nodup_dedup _⟩

/-- **R-S3 (completeness from unique factorization; plan: `r` a root of `g ≠ 0` gives the monic
irreducible `X − C r ∣ g = lc · Π qᵉ`; an irreducible dividing a product of monic irreducibles is
associated to one of them (`Irreducible.dvd_prod`-style, `Prime` in the UFD `K[X]`), and two monic
associates are equal, so some factor `q = X − C r`, of degree 1, with `−q₀ = r`; it passes the
evaluation check). -/
theorem _root_.Risch.AlgC.FactorSystem.toRootFinder_complete (F : Risch.AlgC.FactorSystem K) :
    F.toRootFinder.Complete := by
  sorry

/-- **R-D5. The root system of a factorization system.** -/
def _root_.Risch.AlgC.FactorSystem.toRootSystem (F : Risch.AlgC.FactorSystem K) : RootSystem K :=
  ⟨F.toRootFinder, F.toRootFinder_complete⟩

end OfFactor

/-- **R-D6. Number fields: from F2's deliverable** (ADR 0056 F2-D7). -/
def rootSystemNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] :
    RootSystem (Risch.NumField.NF P) :=
  (Risch.AlgC.F2.factorSystemNF P).toRootSystem

/-! ## Part F: `FQ k = ℚ(c₀, …, c_k)` by multivariate truncation (option M) -/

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

/-- **R-S5 (existence of a lucky point; plan: `S` squarefree, so separable (characteristic 0,
`PerfectField.separable_iff_squarefree`), so `U·S + V·S′ = 1` over `FQ k ≅ Frac(ℤ[c])` (`toFracHom`,
`Polynomial.separable_def`); clearing denominators (`IsLocalization.integerNormalization_spec`) gives
`Ũ·S̃ + Ṽ·S̃′ = b ∈ ℤ[c]`, `b ≠ 0`; at a point with `b·lc(S̃) ≠ 0` (one exists:
`MvPolynomial.funext` over the infinite domain `ℤ`), the specializations satisfy the same identity
with a nonzero constant, so `S̃ₐ` is squarefree of full degree; `pt` is onto (R-S5a)).** -/
theorem exists_lucky (S : Poly (FQ k)) (ps : List (FQpair k)) (h : GoodB S ps) :
    ∃ j, luckyB (clearQ ps) (pt (k + 1) j) = true := by
  sorry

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

/-- **R-D14. The roots of one squarefree `S`** (the slow path): clear, a lucky point by `Nat.find`
over R-S5's existence, then `liftAt`. -/
def rootsSq (rep : Risch.TB.FQRep) (S : Poly (FQ k)) : List (FQ k) :=
  match repsOf rep S with
  | none => []
  | some ps =>
    if h : GoodB S ps then liftAt (clearQ ps) (pt (k + 1) (Nat.find (exists_lucky S ps h))) else []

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

/-- **R-D15. `FQ k`'s roots:** the fast path's candidates if it finds a lucky point for `g`;
otherwise, over the squarefree factorization of `g` (`squarefreeFactor`, validated Yun, complete over
a field of characteristic 0), each factor's candidates. Kept only if `g(r) = 0` (decided in `FQ k`),
without duplicates. -/
def rootsFQ (rep : Risch.TB.FQRep) (g : Poly (FQ k)) : List (FQ k) :=
  if g = 0 then [] else
  let cands : List (FQ k) :=
    match (repsOf rep g).bind fun ps => (fastPoint (clearQ ps)).map fun a => liftAt (clearQ ps) a with
    | some l => l
    | none =>
      match Poly.squarefreeFactor g with
      | none => []
      | some l => l.flatMap (rootsSq rep)
  (cands.filter fun r => decide (g.eval r = 0)).dedup

/-- **R-S6 (proved). Soundness, for every representative:** every candidate is verified. -/
theorem rootsFQ_sound (rep : Risch.TB.FQRep) (g : Poly (FQ k)) (r : FQ k)
    (h : r ∈ rootsFQ rep g) : (CPolynomial.toPoly g).eval r = 0 := by
  unfold rootsFQ at h
  split at h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff, CPolynomial.eval_toPoly] at h
    exact h.2

/-- **R-D15. `FQ k`'s finder, for any representative** (sound: R-S6). -/
def rootFinderFQ (rep : Risch.TB.FQRep) : RootFinder (FQ k) :=
  ⟨rootsFQ rep, rootsFQ_sound rep, fun g => by
    unfold rootsFQ; split
    · exact List.nodup_nil
    · exact List.nodup_dedup _⟩

/-- **R-D16. A lawful representative** (ADR 0051 v3.10 R-3's, for C-S2). -/
def RepLawful (rep : Risch.TB.FQRep) : Prop := ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x

/-- **R-S7 (proved). Non-vacuity:** a lawful representative exists (`Quotient.out`). -/
theorem exists_repLawful : ∃ rep : Risch.TB.FQRep, RepLawful rep :=
  ⟨fun x => Quotient.out x, fun x => Quotient.out_eq x⟩

/-! ### The completeness chain (R-S8–R-S13), for one squarefree `S` and a root `ρ` of it -/

/-- The meaning of `clearQ` over `ℤ[c]` (noncomputable; for statements). -/
noncomputable def clearZ (ps : List (FQpair k)) : List (MvPolynomial (Fin (k + 1)) ℤ) :=
  ps.mapIdx fun i p =>
    denK k p.n.val * ((ps.mapIdx fun j q => if i = j then 1 else denK k q.d.val).prod)
noncomputable def lcZ (ps : List (FQpair k)) : MvPolynomial (Fin (k + 1)) ℤ := (clearZ ps).getLastD 0
noncomputable def lowZ (ps : List (FQpair k)) : MvPolynomial (Fin (k + 1)) ℤ := by
  classical exact ((clearZ ps).find? fun s => decide (s ≠ 0)).getD 0

/-- **R-S8 (the degree bound; plan: `ρ` is a root of `S̃` in `Frac(ℤ[c])`, so, in lowest terms
over the UFD `ℤ[c]` (`IsFractionRing.num`/`den`), `den ∣ lc(S̃)` (`den_dvd_of_is_root`) and
`num ∣ S̃ⱼ`, the first nonzero coefficient (`num_dvd_of_is_root` on `S̃ / zʲ`); so
`P := lc·ρ = num · (lc/den) ∈ ℤ[c]`, of total degree `≤ totdeg lc + totdeg S̃ⱼ`
(`totalDegree_mul_of_isDomain`, `totalDegree_le_of_dvd_of_isDomain`).** -/
theorem lcRoot_poly (ps : List (FQpair k)) (S : Poly (FQ k)) (hps : repsOfSpec S ps) (hS : S ≠ 0)
    (ρ : FQ k)
    (hρ : (CPolynomial.toPoly S).eval ρ = 0) :
    ∃ P : MvPolynomial (Fin (k + 1)) ℤ,
      algebraMap _ (FQpair.Fk k) P = toFracHom ρ * algebraMap _ (FQpair.Fk k) (lcZ ps) ∧
      P.totalDegree ≤ (lcZ ps).totalDegree + (lowZ ps).totalDegree := by
  sorry

/-- **R-S9 (Newton's correctness; plan: with `ord_{≥m} x :⇔ tr m x = 0`, multiplicative in `m`
(`MvPolynomial.coeff_mul` over the antidiagonal: total degrees add), and Taylor's
`S(ρ + h) = S(ρ) + S′(ρ)·h + h²·Q` (`Polynomial.binomExpansion`): if `ord_{≥m} S(ρ)` and
`ord_{≥m}(S′(ρ)·inv − 1)` then `ρ' = ρ − S(ρ)·inv` has `ord_{≥2m} S(ρ')`, and the inverse's update
likewise; induction over `go`).** From a simple root `ρ₀` of the specialization (`S̃ₐ(ρ₀) = 0`,
`S̃ₐ′(ρ₀) ≠ 0`), `newton` returns `ρ_N` with `tr N (S̃ᵤ(ρ_N)) = 0` and constant term `ρ₀`. -/
theorem newton_spec (N : ℕ) (Su : List (MQ k)) (ρ₀ : ℚ)
    (h0 : CMvPolynomial.coeff 0 (evalZ 1 Su (CMvPolynomial.C ρ₀)) = 0)
    (h1 : CMvPolynomial.coeff 0 (evalZ 1 (derivZ Su) (CMvPolynomial.C ρ₀)) ≠ 0) :
    tr N (evalZ N Su (newton N Su ρ₀ (1 / CMvPolynomial.coeff 0
      (evalZ 1 (derivZ Su) (CMvPolynomial.C ρ₀))))) = 0 ∧
      CMvPolynomial.coeff 0 (newton N Su ρ₀ (1 / CMvPolynomial.coeff 0
        (evalZ 1 (derivZ Su) (CMvPolynomial.C ρ₀)))) = ρ₀ := by
  sorry

/-- **R-S10 (Hensel uniqueness modulo `(u)^N`; the spike's 500–900 lines with R-S11; plan: with
`M(Z) = lc^{n−1}·S̃(Z/lc)`, `δ := P − Q`: `M(P) − M(Q) = δ·W` with `W`'s constant term
`M′(P(0)) ≠ 0`; if `tr m δ = 0` and `m < N`, the degree-`m` homogeneous component of `δ·W` is
`W(0)·δₘ` (`IsHomogeneous.mul`), which is `0`, so `tr (m+1) δ = 0`; induction).** Two
approximate roots of `M` modulo `(u)^N` with the same simple constant term agree modulo
`(u)^N`. Stated on Mathlib's `MvPolynomial` (through `polyRingEquiv`). -/
theorem hensel_unique (N : ℕ) (M : _root_.Polynomial (_root_.MvPolynomial (Fin (k + 1)) ℚ))
    (P Q : _root_.MvPolynomial (Fin (k + 1)) ℚ) (hPQ : P.coeff 0 = Q.coeff 0)
    (hs : (M.derivative.eval P).coeff 0 ≠ 0)
    (hP : ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → (M.eval P).coeff d = 0)
    (hQ : ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → (M.eval Q).coeff d = 0) :
    ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → P.coeff d = Q.coeff d := by
  sorry

/-- **R-S11 (truncation determines a bounded polynomial; plan: `tr N p = p` when
`totalDegree p < N` (`coeff_restrictTotalDegreeOf`), and the shift is a ring automorphism
preserving total degree (`shiftBack ∘ shiftTo = id`, both `eval₂` along `X ± C a`)).** -/
theorem tr_shift_eq (N : ℕ) (a : Fin (k + 1) → ℤ) (p : MQ k)
    (hp : CMvPolynomial.totalDegree p < N) : shiftBack a (tr N (shiftTo a p)) = p := by
  sorry

/-- **R-S12 (the representation round trip; plan: `toMQ` is `denK k` cast to `ℚ` through
`polyRingEquiv` (induction on `SP`, as `den`), and `ofMQ` inverts it on integer polynomials).** -/
theorem ofMQ_toMQ (x : PolyK k) : ∃ y, ofMQ (toMQ k x.val) = some y ∧ denK k y.val = denK k x.val := by
  sorry

/-- **R-S13′ (completeness at any lucky point; M-1).** For checked representatives `ps` of a
nonzero `S` and any point `a` lucky for `S̃` (`luckyB`), every root of `S` in `FQ k` is among
`liftAt`'s candidates. Plan: R-S8 gives `P = lc·ρ ∈ ℤ[c]` with `totdeg P ≤ D < N`; luckiness makes
`S̃ₐ` of full degree and squarefree, so `ρ(a) = P(a)/lc(a)` is a simple root, listed
(`mem_fastRationalRoots_of_eval_eq_zero`); R-S9 lifts it; `M(lc·ρ_N) = lc^{n−1}·S̃(ρ_N) ≡ 0`, so
R-S10 gives `tr N (lcᵤ·ρ_N) = Pᵤ`, and R-S11 `P` itself; R-S12 the pair `P / lc`, whose class is
`ρ`. Squarefreeness of `S` is not assumed: luckiness at `a` is all the lifting needs. -/
theorem mem_liftAt (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) (hS : S ≠ 0)
    (a : Fin (k + 1) → ℤ) (ha : luckyB (clearQ ps) a = true) (ρ : FQ k)
    (hρ : (CPolynomial.toPoly S).eval ρ = 0) : ρ ∈ liftAt (clearQ ps) a := by
  sorry

/-- **R-S13 (one factor's completeness; plan, after M-1: `Nat.find`'s point is lucky
(`Nat.find_spec`), and R-S13′. Formerly the whole chain below: plan: R-S8 gives `P = lc·ρ ∈ ℤ[c]` with
`totdeg P ≤ D < N`; at the lucky point `ρ(a) = P(a)/lc(a)` is a root of the squarefree `S̃ₐ`, so
listed (`mem_fastRationalRoots_of_eval_eq_zero`) and simple; R-S9 lifts it; `M(lc·ρ_N) =
lc^{n−1}·S̃(ρ_N) ≡ 0`, so R-S10 gives `tr N (lcᵤ·ρ_N) = Pᵤ`, and R-S11 `P` itself; R-S12 the pair
`P / lc`, whose class is `ρ`).** -/
theorem mem_rootsSq (rep : Risch.TB.FQRep) (hrep : RepLawful rep) (S : Poly (FQ k)) (hS : S ≠ 0)
    (hsq : CPolynomial.gcdMonic S (CPolynomial.derivative S) = 1) (ρ : FQ k)
    (hρ : (CPolynomial.toPoly S).eval ρ = 0) : ρ ∈ rootsSq rep S := by
  sorry

/-- **R-S14 (completeness, for a lawful representative; plan: `squarefreeFactor g = some (yun g)`
(`squarefreeFactor_eq_some`); a root of `g` is a root of some factor (`squarefreeFactor_spec`:
`g = lc · Π aᵢ^{i+1}`), each factor squarefree, so `gcd(a, a′) = 1`; R-S13; the filter keeps it.
On the fast path, R-S13′ at `fastPoint`'s point, for `g` itself).** -/
theorem rootFinderFQ_complete (rep : Risch.TB.FQRep) (hrep : RepLawful rep) :
    (rootFinderFQ (k := k) rep).Complete := by
  sorry

/-- **R-D15′. `FQ k`'s root system, for a lawful representative.** -/
def rootSystemFQ (rep : Risch.TB.FQRep) (hrep : RepLawful rep) : RootSystem (FQ k) :=
  ⟨rootFinderFQ rep, rootFinderFQ_complete rep hrep⟩

/-- **R-S19 (the fast path's liveness; M-3).** For checked representatives of a nonzero
squarefree `g`, the fast path finds a lucky point, so the slow path (Yun) runs only on
non-squarefree `g`. Plan: `S̃ = Δ·g` (`Δ = Π dⱼ ≠ 0`) is squarefree over `Frac(ℤ[c])`, so
`r := Res(S̃, S̃′) ≠ 0` (`Polynomial.resultant_ne_zero`, coprime by separability); its total degree
is `≤ (2n − 1)·e` (Sylvester's determinant, `Polynomial.sylvester`); by
`MvPolynomial.schwartz_zippel_totalDegree` on the grid of side `D + 1 > totdeg(lc·r)`, some grid
point has `lc(a)·r(a) ≠ 0`; there the degree is kept and `Res(S̃ₐ, S̃ₐ′) = r(a) ≠ 0`
(`resultant_map_map`), so `gcd(S̃ₐ, S̃ₐ′) = 1` (`resultant_eq_zero_iff`). Liveness only: no
soundness or completeness statement depends on it. -/
theorem fastPoint_isSome (g : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec g ps)
    (hg : g ≠ 0) (hsq : Squarefree (CPolynomial.toPoly g)) : (fastPoint (clearQ ps)).isSome := by
  sorry

/-- **R-S17 (proved; M-2). Two complete finders give the same roots, up to order** (from `sound`,
`complete` and `nodup`). -/
theorem RootFinder.perm_of_complete {K : Type} [Field K] [DecidableEq K] (F G : RootFinder K)
    (hF : F.Complete) (hG : G.Complete) (g : Poly K) (hg : g ≠ 0) :
    (F.roots g).Perm (G.roots g) :=
  (List.perm_ext_iff_of_nodup (F.nodup g) (G.nodup g)).2 fun r =>
    ⟨fun h => hG g r hg (F.sound g r h), fun h => hF g r hg (G.sound g r h)⟩

/-- **R-S17b (M-2; from R-S14 and R-S17). Lawful representatives give the same root set:** the
order of the list may depend on the representative (machine-checked: the review's `Ord.lean`), the
set does not. -/
theorem rootsFQ_perm (rep₁ rep₂ : Risch.TB.FQRep) (h₁ : RepLawful rep₁) (h₂ : RepLawful rep₂)
    (g : Poly (FQ k)) (hg : g ≠ 0) : (rootsFQ rep₁ g).Perm (rootsFQ rep₂ g) :=
  RootFinder.perm_of_complete (rootFinderFQ rep₁) (rootFinderFQ rep₂)
    (rootFinderFQ_complete rep₁ h₁) (rootFinderFQ_complete rep₂ h₂) g hg

end FQ

/-! ## Part P: the producer's amendment (ADR 0039 D6c/Q4) -/

section Producer
open Risch.S2 Risch.Run Risch.Const
open scoped Differential

/-- **R-D17. `dyn` with a root finder:** `dyn`'s reader, squarefree part and factors (unchanged),
and the finder's nonzero roots of the read squarefree part (the root `0` would give a log with
coefficient `0`; `R(0) = res(a, d) ≠ 0` for the Rothstein–Trager resultant, so none is lost). -/
def FactorProducer.dynR (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] (F : RootFinder K₀) : FactorProducer K₀ K :=
  { FactorProducer.dyn K₀ K with roots := fun R => (F.roots R).filter (· ≠ 0) }

/-- **R-S15 (proved). Conservativity:** with the empty finder, `dynR` is `dyn`; `ofQ` is untouched. -/
theorem dynR_empty (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] :
    FactorProducer.dynR K₀ K (RootFinder.empty K₀) = FactorProducer.dyn K₀ K := rfl

/-- `linK` is the product of the linear factors (any order). -/
theorem linK_eq_prod {K₀ : Type} [Field K₀] [DecidableEq K₀] (l : List K₀) :
    linK l = (l.map fun c => CPolynomial.X - CPolynomial.C c).prod := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [linK, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢; rw [ih, mul_comm]

/-- **R-S18 (proved; M-2). The squarefree part's remainder does not depend on the roots' order:**
`rest = divR Rq (linK rts)` is the same for permuted lists (`linK` is a product in the canonical
`CPolynomial`). With R-S17b, `rest`, and so every sub-problem the log part splits or cites, is the
same for every lawful representative; only the order of the explicit logs varies. -/
theorem divR_linK_perm {K₀ : Type} [Field K₀] [DecidableEq K₀] (Rq : Poly K₀) {l l' : List K₀}
    (h : l.Perm l') : CPolynomial.divR Rq (linK l) = CPolynomial.divR Rq (linK l') := by
  rw [linK_eq_prod, linK_eq_prod, (h.map _).prod_eq]

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **R-D18. What totality uses of a producer, with explicit roots:** `DynLike` with `roots = []`
replaced by sound, duplicate-free, nonzero roots. -/
structure DynLikeR (ι : K₀ →+* K) (fp : FactorProducer K₀ K) : Prop where
  sound : ReadSound ι fp
  readQ : ∀ Gq : Poly K₀, (fp.read (CompPoly.CPolynomial.mapRingHom ι Gq)).isSome
  roots_sound : ∀ p r, r ∈ fp.roots p → (CPolynomial.toPoly p).eval r = 0
  roots_nodup : ∀ p, (fp.roots p).Nodup
  roots_ne : ∀ p r, r ∈ fp.roots p → r ≠ 0
  sqfree : ∀ R, fp.sqfree R = CompPoly.CPolynomial.divR R
    (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R))

omit [CharZero K₀] [CharZero K] in
/-- **R-S16a (proved).** `dyn`-like producers are `DynLikeR`. -/
theorem DynLike.toR {ι : K₀ →+* K} {fp : FactorProducer K₀ K} (h : DynLike ι fp) : DynLikeR ι fp :=
  ⟨h.sound, h.readQ, fun p r hr => by rw [h.roots p] at hr; exact absurd hr List.not_mem_nil,
    fun p => by rw [h.roots p]; exact List.nodup_nil,
    fun p r hr => by rw [h.roots p] at hr; exact absurd hr List.not_mem_nil, h.sqfree⟩

/-- **R-S16b (plan: as `dynLike_dyn`; the roots' facts from `F.sound`, `F.nodup` and the filter).** -/
theorem dynLikeR_dynR [ToConst K₀ K] {ι : K₀ →+* K} (hl : ToConstLawful K₀ K ι)
    (F : RootFinder K₀) : DynLikeR ι (FactorProducer.dynR K₀ K F) := by
  sorry

/-- **R-S16 (totality with explicit roots; plan: `logStageK_ok_gen`'s proof, with
`logPartBK_isSomeK`, `logPartBK_roots_okK` and `remK_mem_range_gen` generalized from `rts = []` to
sound nodup roots: `rest = Rq / Π (z − r)` is exact, each explicit root's log term is the
Rothstein–Trager term of a linear factor, and its argument `gcd(a − r·Dd, d) ≠ 0`).** As
`logStageK_ok_gen`, with `DynLikeR` and the logs' coefficients and arguments nonzero in place of
`logs = []`. -/
theorem logStageK_ok_genR {ι : K₀ →+* K} {fp : FactorProducer K₀ K} [Differential K]
    (h : DynLikeR ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]
    (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (hιc : ∀ c, (φ (ι c))′ = 0) (η₀ : K) (hnc : ModelNoNewConstants (Polynomial.C (φ η₀)))
    (f : Frac K) :
    logStageK ι fp η₀ f = .no ∨
      ∃ v₀ logs roots p, logStageK ι fp η₀ f = .ok v₀ logs roots ∧
        checkOkK ι η₀ f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  sorry

end Producer

end Risch.Roots


/-!
# ADR 0059 draft v2: tests (appended to `Draft.lean` by `assemble.sh`)

The `FQ k` finder runs `Nat.find` over the existence lemma R-S5 (a `sorry` in the draft; the proof
is erased, so `#guard` evaluates it). The representative is the compiled `Quot.unquot` (ADR 0055's
`repT`, outside `Risch/`).
-/

namespace Risch.Roots.T59
open CompPoly Risch Risch.GC Risch.FF Risch.Roots Risch.NumField Risch.AlgC Risch.AlgC.F2

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => repTO x

/-- The same elements, as sets (both lists duplicate-free). -/
def sameSet {K : Type} [DecidableEq K] (l m : List K) : Bool :=
  l.length == m.length && l.all (· ∈ m) && m.all (· ∈ l)

/-! ## `FQ 0 = ℚ(c₀)` -/

abbrev F0 := FQ 0
def c0 : F0 := FQ.fvar 0 0
def Z0 : Poly F0 := CPolynomial.X
def C0 (a : F0) : Poly F0 := CPolynomial.C a
def R0 (g : Poly F0) : List F0 := (rootFinderFQ repT).roots g

-- honest inputs: two roots, one with a denominator
-- two roots
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
-- the spike's distractor: `z² − c₀ − 2` has no root in `ℚ(c₀)`
-- distractor
#guard sameSet (R0 ((Z0 * Z0 - C0 (c0 + 2)) * (Z0 - C0 (c0 * c0)))) [c0 * c0]
-- a distractor whose lift passes the integer check: `√(1 + 4c₀) = 1 + 2c₀ − 2c₀² + …`, truncated at
-- `N = 2`, gives the candidate `±(1 + 2c₀)`, which only verification rejects (spike finding, §5.4)
#guard ((repsOf repT ((Z0 * Z0 - C0 (1 + 4 * c0)) * (Z0 - 7))).bind fun ps =>
  (fastPoint (clearQ ps)).map fun a => (liftAt (clearQ ps) a).length) == some 3
#guard sameSet (R0 ((Z0 * Z0 - C0 (1 + 4 * c0)) * (Z0 - 7))) [7]
-- degree-2 numerator over a linear denominator
-- rational function root
#guard sameSet (R0 (Z0 - C0 ((c0 * c0 + 3 * c0 - 1) / (c0 - 5)))) [(c0 * c0 + 3 * c0 - 1) / (c0 - 5)]
-- no root in `ℚ(c₀)`; and its honest twin `z² − c₀²`
-- no roots
#guard R0 (Z0 * Z0 - C0 c0) == []
-- ±c₀
#guard sameSet (R0 (Z0 * Z0 - C0 (c0 * c0))) [c0, -c0]

/-! ## Degenerate settings (checklist item 2) -/

-- the zero polynomial and a nonzero constant: no roots
-- g = 0
#guard R0 0 == []
-- constant
#guard R0 (C0 5) == []
-- the root `0` (a factor `z`): found, once
-- root 0
#guard sameSet (R0 (Z0 * (Z0 - C0 c0))) [0, c0]
-- z³
#guard sameSet (R0 (Z0 * Z0 * Z0)) [0]
-- repeated factors: each root once (Yun first)
-- repeated root
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 c0) * (Z0 + 1))) [c0, -1]
-- a square factor has no lucky point anywhere (the fast path declines after its whole grid, so Yun's
-- slow path ran above)
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 - C0 c0) * (Z0 + 1))).bind fun ps => fastPoint (clearQ ps)).isNone
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 + 1))).bind fun ps => fastPoint (clearQ ps)).isSome
-- the leading coefficient vanishes at the first enumerated point (`c₀ = 0`)
-- lc(0) = 0
#guard sameSet (R0 ((C0 c0 * Z0 - 1) * (Z0 - 2))) [1 / c0, 2]
-- the discriminant vanishes at small points: roots `c₀` and `c₀²` collide at `c₀ ∈ {0, 1}`
-- collisions at 0, 1
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (c0 * c0)))) [c0, c0 * c0]
-- constants only from `ℚ`
-- rational roots
#guard sameSet (R0 ((Z0 - C0 (1 / 2)) * (Z0 + 3))) [1 / 2, -3]
-- a non-monic input with a scaled leading coefficient
-- non-monic
#guard sameSet (R0 (C0 (c0 + 7) * (Z0 - C0 c0))) [c0]
-- a high-degree root (the bound `D` near its worst case: `lc` and the constant term both of degree 4)
-- degree bound
#guard sameSet (R0 (C0 (c0 ^ 4 + 1) * Z0 - C0 (c0 ^ 4 - c0))) [(c0 ^ 4 - c0) / (c0 ^ 4 + 1)]

/-! ### Degenerate witnesses: the representative -/

/-- An unlawful representative (every element read as `0`): every `rep?` check fails. -/
def repBad : Risch.TB.FQRep := fun _ => FQpair.zero
-- sound (nothing listed), and incomplete: `RepLawful` is needed for completeness (R-S14)
-- unlawful rep: nothing
#guard (rootFinderFQ repBad).roots (Z0 - C0 c0) == []
/-- A lawful representative with unreduced pairs (`2n / 2d`). -/
def rep2 : Risch.TB.FQRep := fun x =>
  let r := repTO x
  let n := FQpair.pmul (pconst 2) r.n
  let d := FQpair.pmul (pconst 2) r.d
  if h : d.val.isZero = false then ⟨n, d, h⟩ else r
-- unreduced pairs: same roots
#guard sameSet ((rootFinderFQ rep2).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1)))))
  [c0, 1 / (c0 + 1)]

/-! ## `FQ 1 = ℚ(c₀, c₁)` (the spike's `k = 2`) -/

abbrev F1 := FQ 1
def d0 : F1 := FQ.fvar 1 0
def d1 : F1 := FQ.fvar 1 1
def Z1 : Poly F1 := CPolynomial.X
def C1 (a : F1) : Poly F1 := CPolynomial.C a
def R1 (g : Poly F1) : List F1 := (rootFinderFQ repT).roots g

-- two variables
#guard sameSet (R1 ((Z1 - C1 (d0 * d1)) * (C1 d1 * Z1 - C1 (d0 + 1)))) [d0 * d1, (d0 + 1) / d1]
-- two variables, distractor
#guard sameSet (R1 ((Z1 * Z1 - C1 (d0 + 2)) * (Z1 - C1 (d0 - d1)) * (Z1 - C1 (1 / (d0 + d1)))))
  [d0 - d1, 1 / (d0 + d1)]
-- two variables, degree-2 roots
#guard sameSet (R1 ((Z1 - C1 (d0 * d0 - d1)) * (Z1 - C1 (d1 * d1 + d0)))) [d0 * d0 - d1, d1 * d1 + d0]

/-! ## `ℚ` and a number field (through the interface) -/

#guard sameSet (rootSystemQ.roots (CPolynomial.X * (CPolynomial.X - CPolynomial.C (1 / 3)) *
  (CPolynomial.X * CPolynomial.X + 1))) [0, 1 / 3]

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)
def r2 : NF P2 := NF.gen
def ZN : Poly (NF P2) := CPolynomial.X
def CN (a : NF P2) : Poly (NF P2) := CPolynomial.C a
-- `z² − 2` splits over `ℚ(√2)`; `z² − 3` has no root there
-- √2
#guard sameSet ((rootSystemNF P2).roots (ZN * ZN - CN 2)) [r2, -r2]
-- an asymmetric pair (a sign slip in `linRoots` would give `{−√2, −1}`, both rejected)
#guard sameSet ((rootSystemNF P2).roots ((ZN - CN r2) * (ZN - 1))) [r2, 1]
-- √3 ∉ ℚ(√2)
#guard (rootSystemNF P2).roots (ZN * ZN - CN 3) == []
-- NF: g = 0
#guard (rootSystemNF P2).roots 0 == []

/-! ## The producer (Part P) -/

-- `dynR`'s roots: the finder's, without `0`
-- dynR drops 0
#guard sameSet ((@FactorProducer.dynR F0 _ _ F0 _ _ (Risch.S2.selfConst F0) (rootFinderFQ repT)).roots
  (Z0 * (Z0 - C0 c0))) [c0]

/-! ## The review's rows, made permanent (L-4; `~/scratch/review-adr59/`) -/

-- A. structural zero coefficients: root 0 together with a high-degree root (low must skip zeros)
#guard sameSet (R0 (Z0 * (Z0 - C0 (c0 ^ 3 + 2)))) [0, c0 ^ 3 + 2]
#guard sameSet (R0 (Z0 * Z0 * (C0 (c0 ^ 2 + 1) * Z0 - C0 (c0 ^ 5 - 3)))) [0, (c0 ^ 5 - 3) / (c0 ^ 2 + 1)]
-- B. a factor lacking roots: irreducible quadratic and cubic with distractor roots
#guard sameSet (R0 ((Z0 * Z0 * Z0 - C0 c0) * (Z0 - C0 (c0 ^ 2)))) [c0 ^ 2]
#guard sameSet (R0 ((Z0 * Z0 + 1) * (Z0 * Z0 - C0 (c0 * c0 + 1)) * (Z0 - C0 (1 / c0)))) [1 / c0]
-- C. repeated roots, slow path, including a repeated factor with no roots
#guard sameSet (R0 ((Z0 - C0 c0) ^ 2 * (Z0 - C0 (1 / c0)) ^ 3)) [c0, 1 / c0]
#guard sameSet (R0 ((Z0 * Z0 - C0 c0) ^ 2 * (Z0 - 1))) [1]
#guard sameSet (R0 ((Z0 * Z0 - C0 c0) ^ 2)) []
#guard sameSet (R0 (C0 (c0 + 3) * (Z0 - C0 (c0 / (c0 - 1))) ^ 2 * (Z0 + C0 c0))) [c0 / (c0 - 1), -c0]
-- D. roots on the bad locus of the first points: lc and discriminant vanishing at 0, ±1, ±2, ±3
def bad : F0 := c0 * (c0 - 1) * (c0 + 1) * (c0 - 2) * (c0 + 2) * (c0 - 3) * (c0 + 3)
#guard sameSet (R0 ((C0 bad * Z0 - 1) * (Z0 - C0 (c0 + bad)))) [1 / bad, c0 + bad]
-- two roots that coincide at every one of c0 ∈ {0, ±1, ±2, ±3}
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (c0 + bad)))) [c0, c0 + bad]
-- ... and found on the fast path: the bound counts the discriminant's degree, not only `lc`'s (M-3)
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 - C0 (c0 + bad)))).bind fun ps => fastPoint (clearQ ps)).isSome
-- E. two variables: repeated, bad locus, distractors
#guard sameSet (R1 ((Z1 - C1 d0) ^ 2 * (Z1 - C1 (d1 / d0)))) [d0, d1 / d0]
#guard sameSet (R1 ((C1 (d0 * d1 - 1) * Z1 - C1 (d0 + d1)) * (Z1 * Z1 - C1 (d0 * d1)))) [(d0 + d1) / (d0 * d1 - 1)]
#guard sameSet (R1 ((Z1 - C1 (d0 ^ 2 * d1)) * (Z1 - C1 (d1 ^ 2 * d0)) * (Z1 - C1 (d0 * d1)))) [d0 ^ 2 * d1, d1 ^ 2 * d0, d0 * d1]
-- F. the degree bound tight in two variables: P = num·(lc/den) with both of full degree
#guard sameSet (R1 (C1 (d0 ^ 2 + d1 ^ 2 + 1) * Z1 - C1 (d0 ^ 3 * d1 - 5))) [(d0 ^ 3 * d1 - 5) / (d0 ^ 2 + d1 ^ 2 + 1)]
-- G. leading coefficient a non-reduced multiple: lc shares a factor with the root's denominator
#guard sameSet (R0 (C0 (c0 * (c0 + 1)) * (Z0 - C0 (1 / c0)) * (Z0 - C0 (c0 ^ 2 / (c0 + 1))))) [1 / c0, c0 ^ 2 / (c0 + 1)]
-- H. a lawful rep that is lawful only on non-polynomials (partly unlawful): still sound
def repHalf : Risch.TB.FQRep := fun {n} x => if (repTO x).d.val.isZero then FQpair.zero else
  if decide (FQ.mk (repTO x) = (0 : FQ n)) then FQpair.zero else repTO x
#guard ((rootFinderFQ repHalf).roots ((Z0 - C0 c0) * (Z0 + 1))).all fun r => decide (((Z0 - C0 c0) * (Z0 + 1)).eval r = 0)
/-- Lawful, unreduced, with a multiplier `c₀(c₀ − 1)` that vanishes at the first enumerated points. -/
def repZ : Risch.TB.FQRep := fun {n} x =>
  let r := repTO x
  let h : PolyK n := FQpair.pmul (pvar 0) (FQpair.padd (pvar 0) (pconst (-1)))
  let nn := FQpair.pmul h r.n
  let dd := FQpair.pmul h r.d
  if hd : dd.val.isZero = false then ⟨nn, dd, hd⟩ else r
/-- Lawful, with multiplier `−1`. -/
def repNeg : Risch.TB.FQRep := fun {n} x =>
  let r := repTO x
  let nn := FQpair.pmul (pconst (-1)) r.n
  let dd := FQpair.pmul (pconst (-1)) r.d
  if hd : dd.val.isZero = false then ⟨nn, dd, hd⟩ else r
-- zero multipliers: same roots
#guard sameSet ((rootFinderFQ repZ).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
#guard sameSet ((rootFinderFQ repZ).roots ((Z1 - C1 (d0 * d1)) * (C1 d1 * Z1 - C1 (d0 + 1)))) [d0 * d1, (d0 + 1) / d1]
#guard sameSet ((rootFinderFQ repZ).roots ((Z0 - C0 c0) ^ 2 * (Z0 + 1))) [c0, -1]
#guard sameSet ((rootFinderFQ repNeg).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
-- reparametrization: c₀ ↦ c₀ + 5, c₀ ↦ 1/c₀, and d₀ ↔ d₁
def e5 : F0 := c0 + 5
#guard sameSet (R0 ((Z0 - C0 e5) * (Z0 - C0 (1 / (e5 + 1))))) [e5, 1 / (e5 + 1)]
def ei : F0 := 1 / c0
#guard sameSet (R0 ((Z0 - C0 ei) * (Z0 - C0 (1 / (ei + 1))))) [ei, 1 / (ei + 1)]
#guard sameSet (R1 ((Z1 - C1 (d1 * d0)) * (C1 d0 * Z1 - C1 (d1 + 1)))) [d1 * d0, (d1 + 1) / d0]

/-! ### Order versus set (M-2): two lawful representatives, the same set -/

def gO : Poly F0 := (Z0 - C0 (c0 + 1)) * (Z0 + C0 (3 * c0)) * (Z0 + 2)
#guard sameSet ((rootFinderFQ repT).roots gO) ((rootFinderFQ repZ).roots gO)
#guard sameSet ((rootFinderFQ repT).roots gO) [c0 + 1, -3 * c0, -2]

/-! ### The fast path's input-derived bound (M-3) -/

-- the review's `k = 0` row: `lc` vanishes at `c₀ ∈ {−4, …, 4}`, every one of v1's 64 points for
-- `k = 0` among the first nine; the grid of side `D + 1` reaches past them
def L0 : F0 := ((List.range 9).map fun i => c0 - ((i : ℤ) - 4 : ℤ)).prod
def gS : Poly F0 := (C0 L0 * Z0 - 1) * (Z0 - C0 c0)
#guard ((repsOf repT gS).bind fun ps => fastPoint (clearQ ps)).isSome
#guard sameSet (R0 gS) [1 / L0, c0]
-- the review's stalling `k = 1` row (v1: the fast path declined, Yun did not finish in 600 s):
-- now a timing guard; the fast path finds a lucky point and Yun does not run
def L1 : F1 := ((List.range 9).map fun i => d0 - ((i : ℤ) - 4 : ℤ)).prod
def gS1 : Poly F1 := (C1 L1 * Z1 - C1 d1) * (Z1 - C1 (d0 * d1)) * (Z1 * Z1 - C1 (d0 + 2))
#guard ((repsOf repT gS1).bind fun ps => fastPoint (clearQ ps)).isSome
#guard sameSet (R1 gS1) [d1 / L1, d0 * d1]
-- `lc = d₀ − d₁` vanishes on the grid's diagonal: the fast path must use every coordinate's digit
-- (catches M20)
def gDiag : Poly F1 := (C1 (d0 - d1) * Z1 - 1) * (Z1 - C1 d0)
#guard ((repsOf repT gDiag).bind fun ps => fastPoint (clearQ ps)).isSome
#guard sameSet (R1 gDiag) [1 / (d0 - d1), d0]

/-! ### The interface's sanity test (L-4) -/

-- `Complete` is not trivial: `RootFinder.empty_not_complete` (R-S20, proved in the draft); and the
-- empty finder misses a root the complete one lists
#guard (RootFinder.empty ℚ).roots CPolynomial.X == [] && rootSystemQ.roots CPolynomial.X == [0]

end Risch.Roots.T59
