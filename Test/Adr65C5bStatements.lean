import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c5b_statements.py`. Docstrings are not compared.
-/

universe u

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


namespace Adr65Check

open Risch.GC CompPoly Risch.GC.R2

/-! ## ADR 0065 C5b (Theorem CK′), pinned before C5b-3's gate

C5b-T1 as signed off (§18.8, D-C5b-1), verbatim from the frozen draft (`draft-v1-frozen/Draft.lean`, sha256
`90e89ad6…`); and the bodies of D1–D7, which T1's text names (a drift in a body changes T1's meaning without changing its
type), each checked by `rfl` against the draft's text. -/

section C5b
open Risch Risch.GC.C5b CompPoly Polynomial IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK leftInvPK)
open Risch.AlgC.M4 (CheckI normCoord xOC resPoly)

local notation "tp" => CPolynomial.toPoly

-- C5b-T1 (Theorem CK′ over ℚ)
theorem ckPrime (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by
  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO
    hθO η hsep hix hiθ hDA L hL N hN

example : type_of% @ckPrime = type_of% @_root_.Risch.GC.C5b.ckPrime := rfl
#same_binders ckPrime _root_.Risch.GC.C5b.ckPrime

-- C5b-D1 `discB`
example : @discB = fun (n : ℕ) (mc : MaxCert ℚ) => mdet (Risch.GC.C5.trM mc n) n := rfl

-- C5b-D2 `checkPtA`
example : @checkPtA = fun (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) =>
    a.length == n && a.getD 0 0 == 1 &&
    (List.range n).all fun i => (List.range n).all fun j =>
      a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum := rfl

-- C5b-D3 `IsPlaceA`
example : @IsPlaceA = fun (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B : OrderBasis ℚ)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (xA : ℚ) (a : List ℚ) =>
    algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
      ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) →
        z ∈ v.asIdeal := rfl

-- C5b-D4 `checkTube` (with `fibMul`, `fibE`)
example : @fibMul = fun (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (u v : List (ZMod R.p)) =>
    (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
      u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum := rfl
example : @fibE = fun (R : DegOnePrime ℚ) (n : ℕ) (i : ℕ) =>
    ((List.range n).map fun k => if k = i then 1 else 0 : List (ZMod R.p)) := rfl
example : @checkTube = fun (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (ε : List (ZMod R.p)) =>
    ε.length == n && ε.any (· != 0) && fibMul R n mc xA ε ε == ε &&
    (List.range n).all fun i => fibMul R n mc xA (fibE R n i) ε == ε.map (R.res (a.getD i 0) * ·) := rfl

-- C5b-D5 `checkSep` (with `thetaA`)
example : @thetaA = fun (n : ℕ) (xA : ℚ) (θ : List (Poly ℚ)) (a : List ℚ) =>
    ((List.range n).map fun i => (lget θ i).eval xA * a.getD i 0).sum := rfl
example : @checkSep = fun (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (ε : List (ZMod R.p))
    (θ : List (Poly ℚ)) (η : List (ZMod R.p)) =>
    θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&
    fibMul R n mc xA ((List.range n).map fun i => R.res ((lget θ i).eval xA) -
      if i = 0 then R.res (thetaA n xA θ a) else 0) η ==
      (List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0 := rfl

-- C5b-D6 `holoIdxC`
example : @holoIdxC = fun (n : ℕ) (δ : List ℤ) =>
    (List.range n).flatMap fun i => if i = 0 then [] else (List.range (δ.getD i 0 - 1).toNat).map fun a => (i, a) := rfl

-- C5b-D7 `taylorC` (with `atA`, `branchC`)
example : @atA = fun (xA : ℚ) (c : Polynomial ℚ) =>
    c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X) := rfl
open Classical in
example : @branchC = fun (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) =>
    if h : ∃ W : Fin n → PowerSeries ℚ, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
        (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
        ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atA xA (tp (m3 mc i j k)) * W k then h.choose else 0 := rfl
example : @taylorC = fun (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) (d : ℕ) =>
    (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
      PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
        (∑ j : Fin n, if h : ia.1 < n then atA xA ((Risch.GC.K.toMat (Risch.GC.C5.trM mc n) n).adjugate ⟨ia.1, h⟩ j) *
          branchC n mc xA a j else 0) * (atA xA (tp (discB n mc)))⁻¹) := rfl

end C5b

/-! ## C5c-1 (ADR 0065 §19, D-C5c-1 to D-C5c-3; for the lead's sign-off)

L0 and the reduced curve's instances, as statements; the C5c definitions named in `torsion_iff_red_C`'s draft text
(§19.7), as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17). -/

section C5c1

open Risch Risch.GC Risch.GC.C5 Risch.GC.C5c CompPoly IsDedekindDomain

-- L0 (§19.3): a passing `checkMax` gives separability, in any characteristic
theorem isSeparable_of_checkMax {K : Type} [Field K] [DecidableEq K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (c : MaxCert K) (h : checkMax C B c = true) : Algebra.IsSeparable (RatFunc K) (FF C) := by
  exact _root_.Risch.GC.K.isSeparable_of_checkMax C B c h

example : type_of% @isSeparable_of_checkMax = type_of% @_root_.Risch.GC.K.isSeparable_of_checkMax := rfl
#same_binders isSeparable_of_checkMax _root_.Risch.GC.K.isSeparable_of_checkMax

-- the reduced curve's instances from `goodRedC` (§19.5)
theorem fact_redCurve (p : ℕ) [Fact p.Prime] (C : Curve ℚ) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : goodRedC p C B mc Bi mci δ = true) : Irreducible (redCurve p C).toPolyK := by
  exact _root_.Risch.GC.C5c.fact_redCurve p C h

example : type_of% @fact_redCurve = type_of% @_root_.Risch.GC.C5c.fact_redCurve := rfl
#same_binders fact_redCurve _root_.Risch.GC.C5c.fact_redCurve

theorem sep_redCurve (p : ℕ) [Fact p.Prime] (C : Curve ℚ) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : goodRedC p C B mc Bi mci δ = true) [Fact (Irreducible (redCurve p C).toPolyK)] :
    Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C)) := by
  exact _root_.Risch.GC.C5c.sep_redCurve p C h

example : type_of% @sep_redCurve = type_of% @_root_.Risch.GC.C5c.sep_redCurve := rfl
#same_binders sep_redCurve _root_.Risch.GC.C5c.sep_redCurve

-- C5c-D1 `Kbar`, `redCurve`, `redBasis`
example : @Kbar = fun (p : ℕ) (_ : Fact p.Prime) => AlgebraicClosure (ZMod p) := rfl
example : @instDecEqKbar = fun (p : ℕ) (_ : Fact p.Prime) => (Classical.decEq (AlgebraicClosure (ZMod p))) := rfl
example : @redCurve = fun (p : ℕ) (_ : Fact p.Prime) (C : Curve ℚ) =>
    match C5.redC p C with
    | some C' => CM.mapC (algebraMap (ZMod p) (Kbar p)) C'
    | none => default := rfl
example : @redBasis = fun (p : ℕ) (_ : Fact p.Prime) (B : OrderBasis ℚ) =>
    match C5.redB p B with
    | some B' => CM.mapB (algebraMap (ZMod p) (Kbar p)) B'
    | none => default := rfl

-- C5c-D2 `placeDeg`, `Divisor.deg`
example {F : Type} [Field F] [DecidableEq F] (C : Curve F) [Fact (Irreducible C.toPolyK)] (P : K.Place C) :
    placeDeg C P = match P with
      | .inl v => Module.finrank F (K.OC C ⧸ v.asIdeal)
      | .inr w => Module.finrank F (K.OC C.atInf ⧸ w.1.asIdeal) := by
  rcases P with v | w <;> rfl
example {F : Type} [Field F] [DecidableEq F] (C : Curve F) [Fact (Irreducible C.toPolyK)] (D : K.Divisor C) :
    Divisor.deg C D = D.sum fun P m => m * (placeDeg C P : ℤ) := rfl

-- C5c-D3 `genusC`
example : @genusC = fun (δ : List ℤ) => ((δ.drop 1).map fun d => (d - 1).toNat).sum := rfl

-- C5c-D4 `redDiv` (with `factorsFin`, `factorsInf`, the lattices, `redIdeal`, `redIdealInf`, `redPlace`)
open Classical in
example {T : Type} [Field T] [DecidableEq T] (D : Curve T) [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D)) :
    factorsFin D J = ((UniqueFactorizationMonoid.normalizedFactors J).map fun Q =>
      if h : Q.IsPrime ∧ Q ≠ ⊥ then Finsupp.single (Sum.inl (⟨Q, h.1, h.2⟩ : HeightOneSpectrum (K.OC D))) (1 : ℤ)
      else 0).sum := rfl
open Classical in
example {T : Type} [Field T] [DecidableEq T] (D : Curve T) [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D.atInf)) :
    factorsInf D J = ((UniqueFactorizationMonoid.normalizedFactors J).map fun Q =>
      if h : Q.IsPrime ∧ Q ≠ ⊥ ∧ algebraMap (Polynomial T) (K.OC D.atInf) Polynomial.X ∈ Q then
        Finsupp.single (Sum.inr (⟨⟨Q, h.1, h.2.1⟩, h.2.2⟩ : K.InfPlace D)) (1 : ℤ)
      else 0).sum := rfl

section Red
variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
  [Fact (Irreducible (redCurve p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C))]

example (c : Fin C.n → Polynomial ℤ) : latQ C B c =
    ∑ i, algebraMap (Polynomial ℚ) (FF C) (Polynomial.mapRingHom (Int.castRingHom ℚ) (c i)) * B.elemR C i := rfl
example (c : Fin C.n → Polynomial ℤ) : latK p C B c =
    ∑ i : Fin C.n, if h : (i : ℕ) < (redCurve p C).n then
      algebraMap (Polynomial (Kbar p)) (FF (redCurve p C)) (Polynomial.mapRingHom (Int.castRingHom (Kbar p)) (c i)) *
        (redBasis p B).elemR (redCurve p C) ⟨i, h⟩ else 0 := rfl
example (c : Fin C.atInf.n → Polynomial ℤ) : latQi C Bi c =
    ∑ i, algebraMap (Polynomial ℚ) (FF C.atInf) (Polynomial.mapRingHom (Int.castRingHom ℚ) (c i)) *
      Bi.elemR C.atInf i := rfl
example (c : Fin C.atInf.n → Polynomial ℤ) : latKi p C Bi c =
    ∑ i : Fin C.atInf.n, if h : (i : ℕ) < (redCurve p C).atInf.n then
      algebraMap (Polynomial (Kbar p)) (FF (redCurve p C).atInf)
        (Polynomial.mapRingHom (Int.castRingHom (Kbar p)) (c i)) *
        (redBasis p Bi).elemR (redCurve p C).atInf ⟨i, h⟩ else 0 := rfl
example (P : K.Place C) : redIdeal p C B P =
    Ideal.span {u : K.OC (redCurve p C) | ∃ c, K.Place.val C P (latQ C B c) < 1 ∧
      (u : FF (redCurve p C)) = latK p C B c} := rfl
example (P : K.Place C) : redIdealInf p C Bi P =
    Ideal.span {u : K.OC (redCurve p C).atInf | ∃ c, K.Place.val C P ((K.phiInf C).symm (latQi C Bi c)) < 1 ∧
      (u : FF (redCurve p C).atInf) = latKi p C Bi c} := rfl
open Classical in
example (v : HeightOneSpectrum (K.OC C)) : redPlace p C B Bi (.inl v) =
    factorsFin (redCurve p C) (redIdeal p C B (.inl v)) +
      if algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∈ v.asIdeal then 0
      else factorsInf (redCurve p C) (redIdealInf p C Bi (.inl v)) := rfl
example (w : K.InfPlace C) : redPlace p C B Bi (.inr w) = factorsInf (redCurve p C) (redIdealInf p C Bi (.inr w)) := rfl
example (E : K.Divisor C) : redDiv p C B Bi E = E.sum fun P m => m • redPlace p C B Bi P := rfl
end Red

end C5c1

/-! ## C5c-4 (ADR 0065 §19.26–§19.28): the headline, built

`torsion_iff_red_C` as frozen at C5c-1 (sha256 `77974a1d…`), checked against the library's proved statement. -/

section C5c4

open Risch CompPoly Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.C5c IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

theorem torsion_iff_red_C (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : goodRedC R.p C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurve R.p C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurve R.p C),
      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep
    Lg hLg D hdeg N hN hred

example : type_of% @torsion_iff_red_C = type_of% @_root_.Risch.GC.C5c.torsion_iff_red_C := rfl
#same_binders torsion_iff_red_C _root_.Risch.GC.C5c.torsion_iff_red_C

end C5c4

/-! ## ADR 0065 C6-7b (§23.4, §23.7–§23.9): C5b over `K`, built

C6-7b-T1 `ckPrime_K` and the pins C6b-P1 (`descent_nsmul`, `descent_nsmul_deg`) and C6b-P2 (`ckPrime_ofK`) as signed
off (§23.7; final at §23.8), verbatim from the frozen draft (`~/scratch/adr65/c67b/draft-v1-frozen/Draft.lean`,
sha256 `c0b1f577…`); and the bodies of the `K`-definitions T1 names, each checked by `rfl` against the draft's text
(`holoIdxC` is C5b's, pinned above). -/

section C6b
open Risch CompPoly Risch.GC Risch.GC.K Risch.AlgC.M4 Polynomial IsDedekindDomain Risch.GC.C5b.OverK
open Risch.GC.C5b (holoIdxC)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

-- C6-7b-T1 (Theorem CK′ over `K`)
theorem ckPrime_K [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by
  exact _root_.Risch.GC.C5b.OverK.ckPrime_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d
    hd θ θO hθO η hsep hix hiθ hDA L hL N hN

example : type_of% @ckPrime_K = type_of% @_root_.Risch.GC.C5b.OverK.ckPrime_K := rfl
#same_binders ckPrime_K _root_.Risch.GC.C5b.OverK.ckPrime_K

-- C6-7b's definitions (C5b-D1–D7 over `K`, with C5's `trM` and C5b's `InB`)
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (trMK (K := K)) = fun (c : MaxCert K) (n : ℕ) =>
    ((List.map (fun i => List.map (fun j => (List.map (fun k => m3 c i j k *
        lget (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) k)
          (List.range n)).sum) (List.range n)) (List.range n)) : Mat K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (discBK (K := K)) = fun (n : ℕ) (mc : MaxCert K) =>
    ((mdet (trMK mc n) n) : Poly K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (checkPtAK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
    ((a.length == n && a.getD 0 0 == 1 &&
      (List.range n).all fun i => (List.range n).all fun j =>
        a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum) : Bool) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (IsPlaceAK (K := K)) = fun (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (xA : K) (a : List K) =>
    ((algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
        ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap K (FF C) (a.getD i 0) → z ∈ v.asIdeal) : Prop) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (fibMulK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (u v : List (ZMod R.p)) =>
    (((List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
        u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum) : List (ZMod R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (fibEK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (i : ℕ) =>
    (((List.range n).map fun k => if k = i then 1 else 0) : List (ZMod R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (checkTubeK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ε : List (ZMod R.p)) =>
    ((ε.length == n && ε.any (· != 0) && fibMulK R n mc xA ε ε == ε &&
      (List.range n).all fun i => fibMulK R n mc xA (fibEK R n i) ε == ε.map (R.res (a.getD i 0) * ·)) : Bool) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (thetaAK (K := K)) = fun (n : ℕ) (xA : K) (θ : List (Poly K)) (a : List K) =>
    ((((List.range n).map fun i => (lget θ i).eval xA * a.getD i 0).sum) : K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (checkSepK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p)) =>
    ((θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&
      fibMulK R n mc xA ((List.range n).map fun i => R.res ((lget θ i).eval xA) - if i = 0 then R.res (thetaAK n xA θ a) else 0)
        η == (List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0) : Bool) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (atAK (K := K)) = fun (xA : K) (c : Polynomial K) =>
    ((c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) : PowerSeries K) := rfl
open Classical in
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (branchCK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
    ((if h : ∃ W : Fin n → PowerSeries K, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
          (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
          ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atAK xA (tp (m3 mc i j k)) * W k then h.choose else 0) : Fin n → PowerSeries K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (taylorCK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) =>
    (((holoIdxC n δ).map fun ia => (List.range d).map fun k =>
        PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
          (∑ j : Fin n, if h : ia.1 < n then atAK xA ((Risch.GC.K.toMat (trMK mc n) n).adjugate ⟨ia.1, h⟩ j) *
            branchCK n mc xA a j else 0) * (atAK xA (tp (discBK n mc)))⁻¹)) : List (List K)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (InBK (K := K)) = fun (C : Curve K) (B : OrderBasis K) (z : FF C) (b : Fin C.n → Polynomial K) =>
    ((z = ∑ i : Fin C.n, b i • B.elemR C i) : Prop) := rfl

-- C6b-P2: `ckPrime_ofK` has `ckPrime`'s text (§23.3): its type is the pinned copy's (section `C5b` above)
example : type_of% @_root_.Risch.GC.C5b.OverK.ckPrime_ofK = type_of% @ckPrime := rfl
#same_binders _root_.Risch.GC.C5b.OverK.ckPrime_ofK ckPrime

-- C6b-P1: descent of `n·D` along `K ⊆ K′` (the stronger form), and the lead's `[K′:K]·n·D` form
theorem descent_nsmul {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (n : ℕ)
    (h : ∃ a, Risch.GC.K.PrincipalRel C' (n • Risch.AlgC.M2.divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C (n • D) 0 a := by
  exact _root_.Risch.GC.C6.descent_nsmul hK ι C C' hC D n h

example : type_of% @descent_nsmul = type_of% @_root_.Risch.GC.C6.descent_nsmul := rfl
#same_binders descent_nsmul _root_.Risch.GC.C6.descent_nsmul

/-- The lead's literal form: `[K′:K]·n·D` principal over `K`. -/
theorem descent_nsmul_deg {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι)) (D : Risch.GC.K.Divisor C) (n : ℕ)
    (h : ∃ a, Risch.GC.K.PrincipalRel C' (n • Risch.AlgC.M2.divBCK ι C C' D) 0 a) :
    letI : Algebra K K' := ι.toAlgebra
    ∃ a, Risch.GC.K.PrincipalRel C ((Module.finrank K K' * n) • D) 0 a := by
  exact _root_.Risch.GC.C6.descent_nsmul_deg hK ι C C' hC D n h

example : type_of% @descent_nsmul_deg = type_of% @_root_.Risch.GC.C6.descent_nsmul_deg := rfl
#same_binders descent_nsmul_deg _root_.Risch.GC.C6.descent_nsmul_deg

end C6b

section C6c
open Risch CompPoly Risch.GC Risch.GC.K Polynomial IsDedekindDomain Risch.GC.C5c Risch.GC.C5b.OverK Risch.GC.C5c.OverK

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

-- C6-7c-T1 (the torsion theorem for class C over `K`; the signed draft's text, §24.3)
theorem torsion_iff_red_C_K [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (Lg : List (List K)) (hLg : leftInvPK R Lg (taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R C),
      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO
    hθO η hsep Lg hLg D hdeg N hN hred

example : type_of% @torsion_iff_red_C_K = type_of% @_root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K := rfl
#same_binders torsion_iff_red_C_K _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K

-- C6-7c's definitions (§24.2; body pins)
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redCurveK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) =>
    ((match Risch.GC.C6.redCK R C with
      | some C' => CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C'
      | none => default) : Curve (Kbar R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redBasisK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (B : OrderBasis K) =>
    ((match Risch.GC.C6.redBK R B with
      | some B' => CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) B'
      | none => default) : OrderBasis (Kbar R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (resKbar (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (r : K[X]) =>
    ((∑ i ∈ Finset.range (r.natDegree + 1),
      Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res (r.coeff i))) * X ^ i) : (Kbar R.p)[X]) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (IntK (K := K)) =
    fun (R : DegOnePrime K) {n : ℕ} (c : Fin n → K[X]) =>
    ((∀ i k, R.isInt ((c i).coeff k) = true) : Prop) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latQK (K := K)) =
    fun (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (c : Fin C.n → K[X]) =>
    ((∑ i, algebraMap K[X] (FF C) (c i) * B.elemR C i) : FF C) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latKK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (c : Fin C.n → K[X]) =>
    ((∑ i : Fin C.n, if h : (i : ℕ) < (redCurveK R C).n then
      algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (resKbar R (c i)) *
        (redBasisK R B).elemR (redCurveK R C) ⟨i, h⟩ else 0) : FF (redCurveK R C)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latQKi (K := K)) =
    fun (C : Curve K) [Fact (Irreducible C.toPolyK)] (Bi : OrderBasis K) (c : Fin C.atInf.n → K[X]) =>
    ((∑ i, algebraMap K[X] (FF C.atInf) (c i) * Bi.elemR C.atInf i) : FF C.atInf) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latKKi (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (c : Fin C.atInf.n → K[X]) =>
    ((∑ i : Fin C.atInf.n, if h : (i : ℕ) < (redCurveK R C).atInf.n then
      algebraMap (Kbar R.p)[X] (FF (redCurveK R C).atInf) (resKbar R (c i)) *
        (redBasisK R Bi).elemR (redCurveK R C).atInf ⟨i, h⟩ else 0) : FF (redCurveK R C).atInf) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redIdealK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (P : Risch.GC.K.Place C) =>
    ((Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P (latQK C B c) < 1 ∧
      (u : FF (redCurveK R C)) = latKK R C B c}) : Ideal (Risch.GC.K.OC (redCurveK R C))) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redIdealInfK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (P : Risch.GC.K.Place C) =>
    ((Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P ((Risch.GC.K.phiInf C).symm (latQKi C Bi c)) < 1 ∧
      (u : FF (redCurveK R C).atInf) = latKKi R C Bi c}) : Ideal (Risch.GC.K.OC (redCurveK R C).atInf)) := rfl
open Classical in
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redPlaceK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
      (P : Risch.GC.K.Place C) =>
    ((match P with
      | .inl v => factorsFin (redCurveK R C) (redIdealK R C B (.inl v)) +
          if algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X ∈ v.asIdeal then 0
          else factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inl v))
      | .inr w => factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inr w))) : Risch.GC.K.Divisor (redCurveK R C)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redDivK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
      (E : Risch.GC.K.Divisor C) =>
    ((E.sum fun P m => m • redPlaceK R C B Bi P) : Risch.GC.K.Divisor (redCurveK R C)) := rfl

-- C6b-P3: `torsion_iff_red_C_ofK` has `torsion_iff_red_C`'s text (§23.3): its type is the pinned copy's (section C5c)
example : type_of% @_root_.Risch.GC.C5c.torsion_iff_red_C_ofK = type_of% @torsion_iff_red_C := rfl
#same_binders _root_.Risch.GC.C5c.torsion_iff_red_C_ofK torsion_iff_red_C

end C6c

end Adr65Check
