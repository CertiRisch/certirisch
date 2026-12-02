import Risch.FF.Span
import Risch.Rational.HenselRoots
import Risch.Rational.YunComplete
import Risch.AlgC.F2.Deliver
import Risch.Const.TotalK
import Risch.TB.Interface
import CompPoly.Multivariate.MvPolyEquiv.Instances
import CompPoly.Multivariate.Restrict

/-!
# ADR 0059 draft v1: a root finder over the constant field `K₀`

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

/-- **R-S5b (a lucky specialization proves squarefreeness; plan: if `h² ∣ g` with `deg h ≥ 1`
then `h̃ₐ² ∣ g̃ₐ` with `deg h̃ₐ = deg h` since `lc(g̃)(a) ≠ 0`, contradicting `gcd(g̃ₐ, g̃ₐ′) = 1`;
`squarefree` over `FQ k` from `Squarefree` of `toPoly`).** -/
theorem squarefree_of_lucky (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps)
    (a : Fin (k + 1) → ℤ) (ha : luckyB (clearQ ps) a = true) : Squarefree (CPolynomial.toPoly S) := by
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

/-- **R-D14b. The fast path:** the first lucky point among the first `64` of `pt`, for `g` itself.
A lucky point for `S̃ = g̃` proves `g` squarefree (a square factor `h²` of `g` would specialize to a
square factor of full degree: R-S5b), so Yun over `FQ k` (slow: Henrici's arithmetic) is skipped. -/
def fastPoint (St : List (MQ k)) : Option (Fin (k + 1) → ℤ) :=
  ((List.range 64).find? fun j => luckyB St (pt (k + 1) j)).map (pt (k + 1))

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
theorem lcRoot_poly (ps : List (FQpair k)) (S : Poly (FQ k)) (hS : GoodB S ps) (ρ : FQ k)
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
`M(Z) = lc^{n−1}·S̃(Z/lc)`, monic, `δ := P − Q`: `M(P) − M(Q) = δ·W` with `W`'s constant term
`M′(P(0)) ≠ 0`; if `tr m δ = 0` and `m < N`, the degree-`m` homogeneous component of `δ·W` is
`W(0)·δₘ` (`IsHomogeneous.mul`), which is `0`, so `tr (m+1) δ = 0`; induction).** Two
approximate roots of a monic `M` modulo `(u)^N` with the same simple constant term agree modulo
`(u)^N`. Stated on Mathlib's `MvPolynomial` (through `polyRingEquiv`). -/
theorem hensel_unique (N : ℕ) (M : _root_.Polynomial (_root_.MvPolynomial (Fin (k + 1)) ℚ))
    (hM : M.Monic) (P Q : _root_.MvPolynomial (Fin (k + 1)) ℚ) (hPQ : P.coeff 0 = Q.coeff 0)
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

/-- **R-S13 (one factor's completeness; plan: R-S8 gives `P = lc·ρ ∈ ℤ[c]` with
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
`g = lc · Π aᵢ^{i+1}`), each factor squarefree, so `gcd(a, a′) = 1`; R-S13; the filter keeps it).** -/
theorem rootFinderFQ_complete (rep : Risch.TB.FQRep) (hrep : RepLawful rep) :
    (rootFinderFQ (k := k) rep).Complete := by
  sorry

/-- **R-D15′. `FQ k`'s root system, for a lawful representative.** -/
def rootSystemFQ (rep : Risch.TB.FQRep) (hrep : RepLawful rep) : RootSystem (FQ k) :=
  ⟨rootFinderFQ rep, rootFinderFQ_complete rep hrep⟩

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
