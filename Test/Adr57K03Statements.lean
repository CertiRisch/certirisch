import Risch.G5.K.Run
import Risch.G5.K.GoodPrime
import Risch.G5.K.ServiceQ
import Risch.G5.K.DiscRoots
import Risch.G5.K.LiftDiv
import Risch.G5.K.Sound
import Risch.G5.K.RiemReduced

/-!
# ADR 0057 amendment D (K0-3): Appendix D's texts ported so far, machine-checked

The texts of Appendix D (amendment D, signed off 2026-11-25) that K0-3's build steps 1–4 ported,
as signed. Pinning them keeps the ported declarations from drifting away from the signed texts
(the lead, 2026-11-25, before gating steps 1–4).
- **D.1, the service (K0-R1, K0-R2, D-R5):** `DegOnePrime`, `DegOnePrime.Realizes`,
  `DegOnePrimeSystem` (their constructors' types, so every field), `DegOnePrimeSystem.atPrime` (body).
- **K0-R3, ℚ's service:** `ratRes`, `findPrime`, `degOnePrimeQ.find` (bodies), `exists_prime_gt_mod`.
- **D.4, statements:** K0-G1 `kprime5K`, K0-G2 `checkK5_discRankK`, K0-G3 `checkK5_soundK`, K0-G4
  `checkTor5_soundK`, K0-G5 `checkK5_checkTor5K`, K0-G6 `rischG5_soundK`, K0-G7 `rischG5_srcK`, K0-G9
  `exists_good_prime5K`, K0-E2 `exists_reducedK` (step 5 added G1, G3, G5, G6, E2).
- **D.5, homs:** K0-H4 `lift_eq_of_res_eqK` (class A, its K-agreement hypothesis), K0-H7 `lift_ev2K`,
  the definitions `InRK`, `evKσ`, `OverPlσ` (bodies).
- **D.5 v3 (HomsV2):** K0-H11 `evK_algHomK`, K0-H12 `overPl_conj_iffK`, K0-H16 `liftDiv_ratKK`,
  K0-H17 `liftDiv_algK`, and `ptsKσ`, `liftDivK` (bodies).

Each statement copy is proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr57Statements.lean`).
Names are qualified where the repository's namespaces need it (spelling only). Docstrings are not
compared. Negative control: `scripts/test_adr57k03_statements.py`.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Adr57K03Check

universe u v

open Risch.GC Risch.GC.K CompPoly
open Risch (Poly)
open Risch.AlgC (IrrCertSystem)

/-! ## D.1: the service -/

-- K0-R1: `DegOnePrime`
example : type_of% @Risch.GC.K.DegOnePrime.mk =
    ∀ {K : Type} (p : ℕ), (K → Bool) → (K → ZMod p) → Risch.GC.K.DegOnePrime K := rfl

-- K0-R1: `DegOnePrime.Realizes`, its two fields
example : type_of% @Risch.GC.K.DegOnePrime.Realizes.mk =
    ∀ {K : Type} [inst : Field K] {R : Risch.GC.K.DegOnePrime K} [inst_1 : Fact R.p.Prime]
      {σ : K →+* ℚ_[R.p]},
      (∀ a, R.isInt a = true ↔ ‖σ a‖ ≤ 1) →
      (∀ a (h : ‖σ a‖ ≤ 1), PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[R.p]) = R.res a) →
      R.Realizes σ := rfl

-- K0-R2: `DegOnePrimeSystem`, its six fields (`least`: D-R4)
example : type_of% @Risch.GC.K.DegOnePrimeSystem.mk =
    ∀ {K : Type} [inst : Field K] (find : ℕ → ℕ → Risch.GC.K.DegOnePrime K)
      (prime : ∀ B n, (find B n).p.Prime),
      (∀ B n, B < (find B n).p) →
      (∀ B n, 0 < n → (find B n).p % n = 1 % n) →
      (∀ B n, letI : Fact (find B n).p.Prime := ⟨prime B n⟩
        ∃ σ : K →+* ℚ_[(find B n).p], (find B n).Realizes σ) →
      (∀ n (a : K), a ≠ 0 → ∃ B₀, ∀ B, B₀ ≤ B →
        (find B n).isInt a = true ∧ (find B n).res a ≠ 0) →
      (∀ B n p, B < p → p < (find B n).p → (find p n).p = (find B n).p) →
      Risch.GC.K.DegOnePrimeSystem K := rfl

-- D-R5: `atPrime`
example {K : Type} [Field K] (D : Risch.GC.K.DegOnePrimeSystem K) (p n : ℕ) :
    D.atPrime p n = (let R := D.find (p - 1) n; if R.p == p then some R else none) := rfl

/-! ## K0-R3: ℚ's service -/

example (p : ℕ) (a : ℚ) : Risch.GC.K.ratRes p a = (a.num : ZMod p) * ((a.den : ZMod p))⁻¹ := rfl

example (B n : ℕ) : Risch.GC.K.findPrime B n = Nat.find (Risch.GC.K.exists_prime_gt_mod B n) := rfl

example (B n : ℕ) : Risch.GC.K.degOnePrimeQ.find B n =
    ⟨Risch.GC.K.findPrime B n, fun a => a.den % Risch.GC.K.findPrime B n != 0,
      Risch.GC.K.ratRes (Risch.GC.K.findPrime B n)⟩ := rfl

theorem exists_prime_gt_mod (B n : ℕ) :
    ∃ p, B < p ∧ p.Prime ∧ p % max n 1 = 1 % max n 1 := by
  exact _root_.Risch.GC.K.exists_prime_gt_mod B n

example : type_of% @exists_prime_gt_mod = type_of% @_root_.Risch.GC.K.exists_prime_gt_mod := rfl
#same_binders exists_prime_gt_mod _root_.Risch.GC.K.exists_prime_gt_mod

/-! ## D.4: statements -/

section Statements

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)
variable (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]

-- K0-G1 (G5-S1, Theorem K′)
theorem kprime5K (c : KCert5K K W) (h : discRank5K S D inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
        (Risch.G5.xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.K.PrincipalRel inp.C Y 0 a := by
  exact _root_.Risch.G5.K.kprime5K S D inp c h N hN

example : type_of% @kprime5K = type_of% @_root_.Risch.G5.K.kprime5K := rfl
#same_binders kprime5K _root_.Risch.G5.K.kprime5K

-- K0-G2 (G5-S2)
theorem checkK5_discRankK (c : KCert5K K W) (h : checkK5K S D inp c = true) :
    discRank5K S D inp c = true := by
  exact _root_.Risch.G5.K.checkK5_discRankK S D inp c h

example : type_of% @checkK5_discRankK = type_of% @_root_.Risch.G5.K.checkK5_discRankK := rfl
#same_binders checkK5_discRankK _root_.Risch.G5.K.checkK5_discRankK

-- K0-G4 (G5-S4)
theorem checkTor5_soundK (c : TCert5K K W) (h : checkTor5K S inp c = true) :
    ∃ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P) ∧
        Risch.GC.K.PrincipalRel inp.C E 0 a := by
  exact _root_.Risch.G5.K.checkTor5_soundK S inp c h

example : type_of% @checkTor5_soundK = type_of% @_root_.Risch.G5.K.checkTor5_soundK := rfl
#same_binders checkTor5_soundK _root_.Risch.G5.K.checkTor5_soundK

-- K0-G3 (G5-S3)
theorem checkK5_soundK (c : KCert5K K W) (h : checkK5K S D inp c = true) :
    PessTorsionK inp.C inp.s inp.D := by
  exact _root_.Risch.G5.K.checkK5_soundK S D inp c h

example : type_of% @checkK5_soundK = type_of% @_root_.Risch.G5.K.checkK5_soundK := rfl
#same_binders checkK5_soundK _root_.Risch.G5.K.checkK5_soundK

-- K0-G5 (G5-S5)
theorem checkK5_checkTor5K (c : KCert5K K W) (t : TCert5K K W) :
    ¬ (checkK5K S D inp c = true ∧ checkTor5K S inp t = true) := by
  exact _root_.Risch.G5.K.checkK5_checkTor5K S D inp c t

example : type_of% @checkK5_checkTor5K = type_of% @_root_.Risch.G5.K.checkK5_checkTor5K := rfl
#same_binders checkK5_checkTor5K _root_.Risch.G5.K.checkK5_checkTor5K

-- K0-G6 (G5-S6)
theorem rischG5_soundK (prod : Prod5K K W) (b : Risch.G5.Bounds5) :
    (rischG5K S D prod inp b).Holds inp := by
  exact _root_.Risch.G5.K.rischG5_soundK S D inp prod b

example : type_of% @rischG5_soundK = type_of% @_root_.Risch.G5.K.rischG5_soundK := rfl
#same_binders rischG5_soundK _root_.Risch.G5.K.rischG5_soundK

-- K0-G7 (G5-S7)
theorem rischG5_srcK (prod : Prod5K K W) (b : Risch.G5.Bounds5) :
    (∀ c, rischG5K S D prod inp b = .nonTorsion c →
      inScope5K inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5K S D inp c = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧
    (∀ t, rischG5K S D prod inp b = .torsion t →
      inScope5K inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5K S inp t = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧
    (rischG5K S D prod inp b = .refused .outOfScope ↔ inScope5K inp.C = false) ∧
    (rischG5K S D prod inp b = .refused (.noCertificate b) ↔
      inScope5K inp.C = true ∧ ∀ p ≤ b.maxP, stepG5K S D prod inp p = none) := by
  exact _root_.Risch.G5.K.rischG5_srcK S D inp prod b

example : type_of% @rischG5_srcK = type_of% @_root_.Risch.G5.K.rischG5_srcK := rfl
#same_binders rischG5_srcK _root_.Risch.G5.K.rischG5_srcK

end Statements

section Completeness

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

-- K0-G9 (G5-S10 over K): the prime is a service prime
theorem exists_good_prime5K (C : Curve K) (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (hs : inScope5K C = true) (xA yA : K) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5K C.n f xA yA = true) (B : ℕ) :
    ∃ p R, B < p ∧ D.atPrime p C.n = some R ∧ goodRed5K R C.n f gw = true ∧
      pIntK R xA = true ∧ pUnitK R yA = true ∧
      ∀ d, 1 ≤ d → d ≤ Risch.G5.supGenus C.n f.natDegree →
        ∃ L, leftInvPK R L (taylorMK C.n f xA yA d) d = true := by
  exact _root_.Risch.G5.K.exists_good_prime5K D C f hf hs xA yA hA hy gw hgw hW B

example : type_of% @exists_good_prime5K = type_of% @_root_.Risch.G5.K.exists_good_prime5K := rfl
#same_binders exists_good_prime5K _root_.Risch.G5.K.exists_good_prime5K

-- K0-E2 (E-S2 over K)
theorem exists_reducedK (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (s t : Poly K) (hgw : s * f + t * CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Risch.GC.K.Place C) (Dv : Risch.GC.K.Divisor C) :
    ∃ (E : Risch.GC.K.Divisor C) (r : ℤ) (a : FF C),
      Risch.GC.K.IsReducedAlong C A E ∧
        Risch.GC.K.PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  exact _root_.Risch.G5.K.exists_reducedK hK C f hf s t hgw hgcd A Dv

example : type_of% @exists_reducedK = type_of% @_root_.Risch.G5.K.exists_reducedK := rfl
#same_binders exists_reducedK _root_.Risch.G5.K.exists_reducedK

end Completeness

/-! ## D.5: homs -/

section Homs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable {S : IrrCertSystem K W}

-- K0-H4 (G5 `lift_eq_of_res_eq`, class A): agreement on K is a hypothesis
theorem lift_eq_of_res_eqK {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {π : Poly K} {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : BasisFacts C B mc)
    (pc : PlaceCheck (S := S) C B π w) (hys : 0 < w.ys.length) {L : Type*} [Field L] [CharZero L]
    (σ σ' : Risch.GC.K.Kμ w.μ →+* L)
    (hK : ∀ a : K, σ (algebraMap K (Risch.GC.K.Kμ w.μ) a) = σ' (algebraMap K (Risch.GC.K.Kμ w.μ) a))
    (hα : σ (Risch.GC.K.ev w.μ w.α) = σ' (Risch.GC.K.ev w.μ w.α))
    (hy : σ (Risch.GC.K.ev w.μ (lget w.ys 0)) = σ' (Risch.GC.K.ev w.μ (lget w.ys 0))) : σ = σ' := by
  exact _root_.Risch.G5.K.lift_eq_of_res_eqK hε f hf gw hgw hmax pc hys σ σ' hK hα hy

-- universes explicit: `Type*` makes one level parameter
example : type_of% @lift_eq_of_res_eqK.{u} = type_of% @_root_.Risch.G5.K.lift_eq_of_res_eqK.{u} := rfl
#same_binders lift_eq_of_res_eqK _root_.Risch.G5.K.lift_eq_of_res_eqK

-- K0-H7 (G5 `lift_ev2`, class B)
theorem lift_ev2K {w : PlaceWK K W} {L : Type*} [Field L] (σ : Risch.GC.K.Kμ w.μ →+* L)
    (a : Polynomial K) :
    σ (Risch.GC.K.ev2 w a) =
      a.eval₂ (σ.comp (algebraMap K (Risch.GC.K.Kμ w.μ))) (σ (Risch.GC.K.ev w.μ w.α)) := by
  exact _root_.Risch.G5.K.lift_ev2K σ a

-- universes explicit: `Type*` makes one level parameter
example : type_of% @lift_ev2K.{u} = type_of% @_root_.Risch.G5.K.lift_ev2K.{u} := rfl
#same_binders lift_ev2K _root_.Risch.G5.K.lift_ev2K

-- `InRK`, `evKσ`, `OverPlσ`: their bodies
example (C : Curve K) (z : FF C) (b : Fin C.n → Polynomial K) :
    Risch.G5.K.InRK C z b ↔
      z = ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (b k)) *
        yF C ^ (k : ℕ) := Iff.rfl

example {T : Type*} [Field T] (σ : K →+* T) {n : ℕ} (b : Fin n → Polynomial K) (ξ η : T) :
    Risch.G5.K.evKσ σ b ξ η = ∑ k : Fin n, (b k).eval₂ σ ξ * η ^ (k : ℕ) := rfl

example {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ξ η : T) :
    Risch.G5.K.OverPlσ σ C f (.inl v) (some (ξ, η)) ↔
      (η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ ∧
        ∀ (z : FF C) (b : Fin C.n → Polynomial K), Risch.G5.K.InRK C z b →
          Risch.GC.K.Place.val C (.inl v) z < 1 → Risch.G5.K.evKσ σ b ξ η = 0) := Iff.rfl

example {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : IsDedekindDomain.HeightOneSpectrum (OC C)) :
    Risch.G5.K.OverPlσ σ C f (.inl v) none ↔ False := Iff.rfl

example {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.InfPlace C) (P : T × T) :
    Risch.G5.K.OverPlσ σ C f (.inr v) (some P) ↔ False := Iff.rfl

example {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.InfPlace C) :
    Risch.G5.K.OverPlσ σ C f (.inr v) none ↔ True := Iff.rfl

end Homs

/-! ## D.5 v3 (HomsV2) -/

section HomsV2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

-- K0-H11 (G5 `evK_algHom`, class A): `τ` is a map over `σp`
theorem evK_algHomK {T A : Type*} [Field T] [Field A] [Algebra K A] (σp : K →+* T) (τ : A →+* T)
    (hτ : τ.comp (algebraMap K A) = σp) {n : ℕ} (b : Fin n → Polynomial K) (x y : A) :
    Risch.G5.K.evKσ σp b (τ x) (τ y) =
      τ (∑ k : Fin n, ((b k).map (algebraMap K A)).eval x * y ^ (k : ℕ)) := by
  exact _root_.Risch.G5.K.evK_algHomK σp τ hτ b x y

-- universes explicit: `Type*` makes two level parameters
example : type_of% @evK_algHomK.{u, v} = type_of% @_root_.Risch.G5.K.evK_algHomK.{u, v} := rfl
#same_binders evK_algHomK _root_.Risch.G5.K.evK_algHomK

-- K0-H12 (G5 `overPl_conj_iff`, class A): embeddings over `σp(K)`
theorem overPl_conj_iffK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (v : Risch.GC.K.Place C) (ξ η : T)
    (σ' : IntermediateField.adjoin σp.fieldRange ({ξ, η} : Set T) →ₐ[σp.fieldRange] T) :
    Risch.G5.K.OverPlσ σp C f v (some (σ' ⟨ξ, IntermediateField.subset_adjoin _ _ (by simp)⟩,
        σ' ⟨η, IntermediateField.subset_adjoin _ _ (by simp)⟩)) ↔
      Risch.G5.K.OverPlσ σp C f v (some (ξ, η)) := by
  exact _root_.Risch.G5.K.overPl_conj_iffK σp C f v ξ η σ'

-- universes explicit: `Type*` makes one level parameter
example : type_of% @overPl_conj_iffK.{u} = type_of% @_root_.Risch.G5.K.overPl_conj_iffK.{u} := rfl
#same_binders overPl_conj_iffK _root_.Risch.G5.K.overPl_conj_iffK

open Classical in
-- `ptsKσ`: its body
example {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.Place C) : Risch.G5.K.ptsKσ σp C f v =
      if h : {P | Risch.G5.K.OverPlσ σp C f v P}.Finite then
        ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0 := rfl

-- `liftDivK`: its body
example {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (D : Risch.GC.K.Divisor C) :
    Risch.G5.K.liftDivK σp C f D = D.sum fun v m => m • Risch.G5.K.ptsKσ σp C f v := rfl

-- K0-H16 (G5 `liftDiv_ratK`, class A): defined over `σp(K)`
theorem liftDiv_ratKK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (D : Risch.GC.K.Divisor C) :
    Risch.G5.RatK σp.fieldRange (Risch.G5.K.liftDivK σp C f D) := by
  exact _root_.Risch.G5.K.liftDiv_ratKK σp C hf gw hgw D

-- universes explicit: `Type*` makes one level parameter
example : type_of% @liftDiv_ratKK.{u} = type_of% @_root_.Risch.G5.K.liftDiv_ratKK.{u} := rfl
#same_binders liftDiv_ratKK _root_.Risch.G5.K.liftDiv_ratKK

-- K0-H17 (G5 `liftDiv_alg`): integral over `σp(K)`
theorem liftDiv_algK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (D : Risch.GC.K.Divisor C) (ξ η : T)
    (h : Risch.G5.K.liftDivK σp C f D (some (ξ, η)) ≠ 0) :
    IsIntegral σp.fieldRange ξ ∧ IsIntegral σp.fieldRange η := by
  exact _root_.Risch.G5.K.liftDiv_algK σp C hf gw hgw D ξ η h

-- universes explicit: `Type*` makes one level parameter
example : type_of% @liftDiv_algK.{u} = type_of% @_root_.Risch.G5.K.liftDiv_algK.{u} := rfl
#same_binders liftDiv_algK _root_.Risch.G5.K.liftDiv_algK

end HomsV2

end Adr57K03Check
