import Risch.AlgC.M2.RunA

/-!
# ADR 0058 part A S3: the signed statements, machine-checked

Every statement and definition of ADR 0058 part A's Appendix A (signed off 2026-11-28, with amendments A1
`hK`, A2 `SuppFacts`, A3 `superM1` in B3, §9g–§9i), as signed. Each theorem copy is proved by the repository
lemma of the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as
`Test/Adr58AS2Statements.lean`); each definition copy (bodies verbatim, the provenance bodies
`integrateA`, `divBC` as built, signed with S3) is `rfl`-equal to the repository's. Docstrings are not
compared. Negative control: `scripts/test_adr58as3_statements.py`.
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

namespace Adr58AS3Statements

open Polynomial Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
open scoped Differential

theorem completeOn_A  : CompleteOn S1 integrateA :=
  _root_.Risch.AlgC.M2.completeOn_A 
example : type_of% @Adr58AS3Statements.completeOn_A = type_of% @_root_.Risch.AlgC.M2.completeOn_A := rfl
#same_binders Adr58AS3Statements.completeOn_A Risch.AlgC.M2.completeOn_A

theorem integrateA_eq (inp : AlgInput) (h : (basePt inp.C).isSome = true) : integrateA inp = integrateM1 inp :=
  _root_.Risch.AlgC.M2.integrateA_eq inp h
example : type_of% @Adr58AS3Statements.integrateA_eq = type_of% @_root_.Risch.AlgC.M2.integrateA_eq := rfl
#same_binders Adr58AS3Statements.integrateA_eq Risch.AlgC.M2.integrateA_eq

def c_zOrder (k : ℕ) : ℤ :=
  if k % 2 = 1 then (((k + 1) / 2 : ℕ) : ℤ) else -((k / 2 : ℕ) : ℤ)
example : @c_zOrder = @Risch.AlgC.M2.zOrder := rfl

def c_nonWeierA (n : ℕ) (f : PQ) (x₀ : ℤ) : Bool :=
  f.eval (x₀ : ℚ) != 0 && detQ (taylorM n f x₀ 1 (supGenus n f.natDegree)) != 0
example : @c_nonWeierA = @Risch.AlgC.M2.nonWeierA := rfl

theorem exists_nonWeierA (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) : ∃ k, nonWeierA C.n f (zOrder k) = true :=
  _root_.Risch.AlgC.M2.exists_nonWeierA C h f hf
example : type_of% @Adr58AS3Statements.exists_nonWeierA = type_of% @_root_.Risch.AlgC.M2.exists_nonWeierA := rfl
#same_binders Adr58AS3Statements.exists_nonWeierA Risch.AlgC.M2.exists_nonWeierA

def c_x0A (C : Curve) (f : PQ) (hex : ∃ k, nonWeierA C.n f (zOrder k) = true) : ℤ :=
  zOrder (Nat.find hex)
example : @c_x0A = @Risch.AlgC.M2.x0A := rfl

def c_taylorExp (n d : ℕ) : ℕ :=
  ((holoIdx n d).map Prod.snd).sum
example : @c_taylorExp = @Risch.AlgC.M2.taylorExp := rfl

theorem detQ_taylorM_scale (n : ℕ) (f : PQ) (x₀ yA : ℚ) (K : ℕ) : detQ (taylorM n f x₀ yA K) = yA⁻¹ ^ taylorExp n f.natDegree * detQ (taylorM n f x₀ 1 K) :=
  _root_.Risch.AlgC.M2.detQ_taylorM_scale n f x₀ yA K
example : type_of% @Adr58AS3Statements.detQ_taylorM_scale = type_of% @_root_.Risch.AlgC.M2.detQ_taylorM_scale := rfl
#same_binders Adr58AS3Statements.detQ_taylorM_scale Risch.AlgC.M2.detQ_taylorM_scale

def c_powResMod (p n : ℕ) (a : ℚ) : Bool :=
  (List.range p).any fun y => decide (((y : ZMod p) ^ n * (a.den : ZMod p)) = (a.num : ZMod p))
example : @c_powResMod = @Risch.AlgC.M2.powResMod := rfl

def c_primeOKA (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pUnit p (f.eval (x₀ : ℚ)) && powResMod p n (f.eval (x₀ : ℚ)) &&
  (List.range (supGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv n f x₀ 1).take (d' + 1)) (taylorM n f x₀ 1 (d' + 1)) (d' + 1)
example : @c_primeOKA = @Risch.AlgC.M2.primeOKA := rfl

def c_primeOfA (C : Curve) (f : PQ) (gw : GoodW) (x₀ : ℤ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKA C.n f gw x₀)
example : @c_primeOfA = @Risch.AlgC.M2.primeOfA := rfl

theorem exists_goodRed5_a (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (hx : nonWeierA C.n f x₀ = true) (B : ℕ) : ∃ p, B < p ∧ primeOKA C.n f gw x₀ p = true :=
  _root_.Risch.AlgC.M2.exists_goodRed5_a C h f hf gw hgw x₀ hx B
example : type_of% @Adr58AS3Statements.exists_goodRed5_a = type_of% @_root_.Risch.AlgC.M2.exists_goodRed5_a := rfl
#same_binders Adr58AS3Statements.exists_goodRed5_a Risch.AlgC.M2.exists_goodRed5_a

theorem primeOfA_spec (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (hx : nonWeierA C.n f x₀ = true) (B : ℕ) : (∃ fuel p, primeOfA C f gw x₀ B fuel = some p) ∧ ∀ fuel p, primeOfA C f gw x₀ B fuel = some p → B < p ∧ goodRed5 p C.n f gw = true ∧ pUnit p (f.eval (x₀ : ℚ)) = true ∧ (∃ y : ZMod p, y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p)) ∧ ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree → ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true :=
  _root_.Risch.AlgC.M2.primeOfA_spec C h f hf gw hgw x₀ hx B
example : type_of% @Adr58AS3Statements.primeOfA_spec = type_of% @_root_.Risch.AlgC.M2.primeOfA_spec := rfl
#same_binders Adr58AS3Statements.primeOfA_spec Risch.AlgC.M2.primeOfA_spec

theorem torsion_iff_red_a (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (p : ℕ) [Fact p.Prime] (hp5 : goodRed5 p C.n f gw = true) (ha : pUnit p (f.eval (x₀ : ℚ)) = true) (hroot : ∃ y : ZMod p, y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p)) (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree → ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true) (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true) (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N) (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) : (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a :=
  _root_.Risch.AlgC.M2.torsion_iff_red_a C h f hf gw hgw x₀ p hp5 ha hroot hL s hs m hm hdeg D hD N hN hred
example : type_of% @Adr58AS3Statements.torsion_iff_red_a = type_of% @_root_.Risch.AlgC.M2.torsion_iff_red_a := rfl
#same_binders Adr58AS3Statements.torsion_iff_red_a Risch.AlgC.M2.torsion_iff_red_a

theorem exists_place_over (K : Type) [Field K] [DecidableEq K] [CharZero K] (hK : Algebra.IsAlgebraic ℚ K) (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K)) (hy : ι (yF C) = yF (C.baseChange K)) (Q : Risch.GC.K.Place (C.baseChange K)) : ∃ (P : Place C) (e : ℕ), 1 ≤ e ∧ ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e :=
  _root_.Risch.AlgC.M2.exists_place_over K hK C ι hx hy Q
example : type_of% @Adr58AS3Statements.exists_place_over = type_of% @_root_.Risch.AlgC.M2.exists_place_over := rfl
#same_binders Adr58AS3Statements.exists_place_over Risch.AlgC.M2.exists_place_over

theorem divBC_spec (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K)) (hy : ι (yF C) = yF (C.baseChange K)) (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K)) (P : Place C) (e : ℕ) (he : 1 ≤ e) (hQ : ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e) : divBC K C D Q = (e : ℤ) * D P :=
  _root_.Risch.AlgC.M2.divBC_spec K C ι hx hy D Q P e he hQ
example : type_of% @Adr58AS3Statements.divBC_spec = type_of% @_root_.Risch.AlgC.M2.divBC_spec := rfl
#same_binders Adr58AS3Statements.divBC_spec Risch.AlgC.M2.divBC_spec

theorem principal_of_baseChange (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (D : Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel (C.baseChange (Risch.NumField.NF P)) (divBC (Risch.NumField.NF P) C D) 0 a) : ∃ a, PrincipalRel C D 0 a :=
  _root_.Risch.AlgC.M2.principal_of_baseChange P C D h
example : type_of% @Adr58AS3Statements.principal_of_baseChange = type_of% @_root_.Risch.AlgC.M2.principal_of_baseChange := rfl
#same_binders Adr58AS3Statements.principal_of_baseChange Risch.AlgC.M2.principal_of_baseChange

section S_wronskianD
variable {L : Type} [Field L] [CharZero L] [Differential L]
def c_wronskianD {g : ℕ} (h : Fin g → L) : L :=
  (Matrix.of fun i j : Fin g => (fun z : L => z′)^[(j : ℕ)] (h i)).det
example : @c_wronskianD = @Risch.AlgC.M2.wronskianD := rfl
end S_wronskianD

section S_wronskianD_ne_zero
variable {L : Type} [Field L] [CharZero L] [Differential L]
theorem wronskianD_ne_zero {k : Type} [Field k] [Algebra k L] (hk : ∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) (hkc : ∀ c : k, (algebraMap k L c)′ = 0) {g : ℕ} (h : Fin g → L) (hl : LinearIndependent k h) : wronskianD h ≠ 0 :=
  _root_.Risch.AlgC.M2.wronskianD_ne_zero hk hkc h hl
example : type_of% @Adr58AS3Statements.wronskianD_ne_zero = type_of% @_root_.Risch.AlgC.M2.wronskianD_ne_zero := rfl
#same_binders Adr58AS3Statements.wronskianD_ne_zero Risch.AlgC.M2.wronskianD_ne_zero
end S_wronskianD_ne_zero

section S_taylorPS
variable {L : Type} [Field L] [CharZero L] [Differential L]
noncomputable def c_taylorPS (a : L) : PowerSeries L :=
  PowerSeries.mk fun k => ((k.factorial : L))⁻¹ * (fun z : L => z′)^[k] a
example : @c_taylorPS = @Risch.AlgC.M2.taylorPS := rfl
end S_taylorPS

section S_det_taylorPS
variable {L : Type} [Field L] [CharZero L] [Differential L]
theorem det_taylorPS {g : ℕ} (h : Fin g → L) : (Matrix.of fun i k : Fin g => PowerSeries.coeff (k : ℕ) (taylorPS (h i))).det = (∏ k : Fin g, (((k : ℕ).factorial : L))⁻¹) * wronskianD h :=
  _root_.Risch.AlgC.M2.det_taylorPS h
example : type_of% @Adr58AS3Statements.det_taylorPS = type_of% @_root_.Risch.AlgC.M2.det_taylorPS := rfl
#same_binders Adr58AS3Statements.det_taylorPS Risch.AlgC.M2.det_taylorPS
end S_det_taylorPS

section S_holoFn
variable {L : Type} [Field L] [CharZero L] [Differential L]
def c_holoFn (n : ℕ) (f : PQ) (x y : L) : Fin (holoIdx n f.natDegree).length → L :=
  fun r => x ^ ((holoIdx n f.natDegree)[r]).1 * (y ^ ((holoIdx n f.natDegree)[r]).2)⁻¹
example : @c_holoFn = @Risch.AlgC.M2.holoFn := rfl
end S_holoFn

section S_holoFn_linIndep
variable {L : Type} [Field L] [CharZero L] [Differential L]
theorem holoFn_linIndep {k : Type} [Field k] [Algebra k L] (n : ℕ) (f : PQ) (x y : L) (hy0 : y ≠ 0) (hirr : ∀ c : Fin n → Polynomial k, (∑ j, Polynomial.aeval x (c j) * y ^ (j : ℕ)) = 0 → c = 0) : LinearIndependent k (holoFn n f x y) :=
  _root_.Risch.AlgC.M2.holoFn_linIndep n f x y hy0 hirr
example : type_of% @Adr58AS3Statements.holoFn_linIndep = type_of% @_root_.Risch.AlgC.M2.holoFn_linIndep := rfl
#same_binders Adr58AS3Statements.holoFn_linIndep Risch.AlgC.M2.holoFn_linIndep
end S_holoFn_linIndep

open Classical in
noncomputable def c_taylorDetR (n : ℕ) (f : PQ) : RatFunc ℚ :=
  Risch.GC.K.detK (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f)
    RatFunc.X 1 (supGenus n f.natDegree))
example : @c_taylorDetR = @Risch.AlgC.M2.taylorDetR := rfl

theorem taylorDetR_eval (n : ℕ) (f : PQ) (x₀ : ℚ) (h : f.eval x₀ ≠ 0) : (taylorDetR n f).denom.eval x₀ ≠ 0 ∧ RatFunc.eval (RingHom.id ℚ) x₀ (taylorDetR n f) = detQ (taylorM n f x₀ 1 (supGenus n f.natDegree)) :=
  _root_.Risch.AlgC.M2.taylorDetR_eval n f x₀ h
example : type_of% @Adr58AS3Statements.taylorDetR_eval = type_of% @_root_.Risch.AlgC.M2.taylorDetR_eval := rfl
#same_binders Adr58AS3Statements.taylorDetR_eval Risch.AlgC.M2.taylorDetR_eval

theorem taylorDetR_normal {L : Type} [Field L] [CharZero L] [Differential L] [Algebra ℚ L] (n : ℕ) (f : PQ) (hgcd : Nat.gcd n f.natDegree = 1) (x y : L) (hx : x′ = 1) (hxt : Transcendental ℚ x) (hy : y ^ n = Polynomial.aeval x (CPolynomial.toPoly f)) (hy0 : y ≠ 0) : RatFunc.eval (algebraMap ℚ L) x (taylorDetR n f) = y ^ taylorExp n f.natDegree * (Matrix.of fun r k : Fin (holoIdx n f.natDegree).length => PowerSeries.coeff (k : ℕ) (taylorPS (holoFn n f x y r))).det :=
  _root_.Risch.AlgC.M2.taylorDetR_normal n f hgcd x y hx hxt hy hy0
example : type_of% @Adr58AS3Statements.taylorDetR_normal = type_of% @_root_.Risch.AlgC.M2.taylorDetR_normal := rfl
#same_binders Adr58AS3Statements.taylorDetR_normal Risch.AlgC.M2.taylorDetR_normal

theorem taylorDetR_ne_zero (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) : taylorDetR C.n f ≠ 0 :=
  _root_.Risch.AlgC.M2.taylorDetR_ne_zero C h f hf
example : type_of% @Adr58AS3Statements.taylorDetR_ne_zero = type_of% @_root_.Risch.AlgC.M2.taylorDetR_ne_zero := rfl
#same_binders Adr58AS3Statements.taylorDetR_ne_zero Risch.AlgC.M2.taylorDetR_ne_zero

section S_taylorRowK_scale
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem taylorRowK_scale (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (ij : ℕ × ℕ) : Risch.GC.K.taylorRowK n f xA yA N ij = (Risch.GC.K.taylorRowK n f xA 1 N ij).map (yA⁻¹ ^ ij.2 * ·) :=
  _root_.Risch.AlgC.M2.taylorRowK_scale n f xA yA N ij
example : type_of% @Adr58AS3Statements.taylorRowK_scale = type_of% @_root_.Risch.AlgC.M2.taylorRowK_scale := rfl
#same_binders Adr58AS3Statements.taylorRowK_scale Risch.AlgC.M2.taylorRowK_scale
end S_taylorRowK_scale

section S_detK_taylorMK_scale
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem detK_taylorMK_scale (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) : Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA yA N) = yA⁻¹ ^ taylorExp n f.natDegree * Risch.GC.K.detK (Risch.GC.K.taylorMK n f xA 1 N) :=
  _root_.Risch.AlgC.M2.detK_taylorMK_scale n f xA yA N
example : type_of% @Adr58AS3Statements.detK_taylorMK_scale = type_of% @_root_.Risch.AlgC.M2.detK_taylorMK_scale := rfl
#same_binders Adr58AS3Statements.detK_taylorMK_scale Risch.AlgC.M2.detK_taylorMK_scale
end S_detK_taylorMK_scale

section S_taylorMK_baseChange
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem taylorMK_baseChange (n : ℕ) (f : PQ) (x₀ : ℚ) (N : ℕ) : Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) (x₀ : K) 1 N = (taylorM n f x₀ 1 N).map (·.map (Rat.castHom K)) :=
  _root_.Risch.AlgC.M2.taylorMK_baseChange n f x₀ N
example : type_of% @Adr58AS3Statements.taylorMK_baseChange = type_of% @_root_.Risch.AlgC.M2.taylorMK_baseChange := rfl
#same_binders Adr58AS3Statements.taylorMK_baseChange Risch.AlgC.M2.taylorMK_baseChange
end S_taylorMK_baseChange

section S_leftInvPK_of_leftInvP
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem leftInvPK_of_leftInvP (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (L M : List (List ℚ)) (N : ℕ) (h : leftInvP R.p L M N = true) : Risch.GC.K.leftInvPK R (L.map (·.map (Rat.castHom K))) (M.map (·.map (Rat.castHom K))) N = true :=
  _root_.Risch.AlgC.M2.leftInvPK_of_leftInvP R σ hR L M N h
example : type_of% @Adr58AS3Statements.leftInvPK_of_leftInvP = type_of% @_root_.Risch.AlgC.M2.leftInvPK_of_leftInvP := rfl
#same_binders Adr58AS3Statements.leftInvPK_of_leftInvP Risch.AlgC.M2.leftInvPK_of_leftInvP
end S_leftInvPK_of_leftInvP

section S_scaleInvL
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def c_scaleInvL (n d : ℕ) (yA : K) (L : List (List K)) : List (List K) :=
  L.map fun row => List.zipWith (fun c ij => c * yA ^ ij.2) row (holoIdx n d)
example : @c_scaleInvL = @Risch.AlgC.M2.scaleInvL := rfl
end S_scaleInvL

section S_leftInvPK_scale
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem leftInvPK_scale (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (L : List (List K)) (hu : Risch.GC.K.pUnitK R yA = true) (h : Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK n f xA 1 N) N = true) : Risch.GC.K.leftInvPK R (scaleInvL n f.natDegree yA L) (Risch.GC.K.taylorMK n f xA yA N) N = true :=
  _root_.Risch.AlgC.M2.leftInvPK_scale R σ hR n f xA yA N L hu h
example : type_of% @Adr58AS3Statements.leftInvPK_scale = type_of% @_root_.Risch.AlgC.M2.leftInvPK_scale := rfl
#same_binders Adr58AS3Statements.leftInvPK_scale Risch.AlgC.M2.leftInvPK_scale
end S_leftInvPK_scale

section S_leftInvPK_route_a
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem leftInvPK_route_a (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (n : ℕ) (f : PQ) (x₀ : ℤ) (α : K) (hu : Risch.GC.K.pUnitK R α = true) (d : ℕ) (hL : ∃ L, leftInvP R.p L (taylorM n f x₀ 1 d) d = true) : ∃ L, Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) ((x₀ : ℚ) : K) α d) d = true :=
  _root_.Risch.AlgC.M2.leftInvPK_route_a R σ hR n f x₀ α hu d hL
example : type_of% @Adr58AS3Statements.leftInvPK_route_a = type_of% @_root_.Risch.AlgC.M2.leftInvPK_route_a := rfl
#same_binders Adr58AS3Statements.leftInvPK_route_a Risch.AlgC.M2.leftInvPK_route_a
end S_leftInvPK_route_a

theorem exists_hensel_factor (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (hpn : ¬ p ∣ n) (a : ℚ) (ha : pUnit p a = true) (y : ZMod p) (hy : y ^ n * (a.den : ZMod p) = (a.num : ZMod p)) : ∃ F : Polynomial ℚ, F.Monic ∧ Irreducible F ∧ F ∣ (Polynomial.X ^ n - Polynomial.C a) ∧ ∃ β : ℤ_[p], PadicInt.toZMod β = y ∧ Polynomial.aeval (β : ℚ_[p]) F = 0 :=
  _root_.Risch.AlgC.M2.exists_hensel_factor p n hn hpn a ha y hy
example : type_of% @Adr58AS3Statements.exists_hensel_factor = type_of% @_root_.Risch.AlgC.M2.exists_hensel_factor := rfl
#same_binders Adr58AS3Statements.exists_hensel_factor Risch.AlgC.M2.exists_hensel_factor

section S_degWK
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
def c_degWK (s : Risch.GC.K.WSuppK K W) (D : Mults) : ℤ :=
  Risch.GC.K.degEK s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum
example : @c_degWK = @Risch.AlgC.M2.degWK := rfl
end S_degWK

section S_torsion_iff_red_bK
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
theorem torsion_iff_red_bK (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (hg : 1 ≤ supGenus C.n f.natDegree) (gw : Risch.GC.K.GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (xA yA : K) (hA : yA ^ C.n = f.eval xA) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hx : Risch.GC.K.pIntK R xA = true) (hy : Risch.GC.K.pUnitK R yA = true) (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree → ∃ L, Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK C.n f xA yA d) d = true) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ) (hN : 1 ≤ N) (hred : LinEqK C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f)) (N • Risch.G5.K.redDivσ σ C f D) 0) : (∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a :=
  _root_.Risch.AlgC.M2.torsion_iff_red_bK hK S C f hf hgcd hg gw hgw xA yA hA R σ hR hp5 hx hy hL B mc Bi mci s hs m hm hdeg D hD N hN hred
example : type_of% @Adr58AS3Statements.torsion_iff_red_bK = type_of% @_root_.Risch.AlgC.M2.torsion_iff_red_bK := rfl
#same_binders Adr58AS3Statements.torsion_iff_red_bK Risch.AlgC.M2.torsion_iff_red_bK
end S_torsion_iff_red_bK

section S_goodRed5K_of_goodRed5
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
theorem goodRed5K_of_goodRed5 (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (n : ℕ) (f : PQ) (gw : GoodW) (h : goodRed5 R.p n f gw = true) : Risch.GC.K.goodRed5K R n (CPolynomial.mapRingHom (Rat.castHom K) f) ⟨CPolynomial.mapRingHom (Rat.castHom K) gw.s, CPolynomial.mapRingHom (Rat.castHom K) gw.t⟩ = true :=
  _root_.Risch.AlgC.M2.goodRed5K_of_goodRed5 R σ hR n f gw h
example : type_of% @Adr58AS3Statements.goodRed5K_of_goodRed5 = type_of% @_root_.Risch.AlgC.M2.goodRed5K_of_goodRed5 := rfl
#same_binders Adr58AS3Statements.goodRed5K_of_goodRed5 Risch.AlgC.M2.goodRed5K_of_goodRed5
end S_goodRed5K_of_goodRed5

theorem exists_checkedK_divBC {W : Type} [Inhabited W] (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (S : IrrCertSystem (Risch.NumField.NF P) W) (Fs : FactorSystem (Risch.NumField.NF P)) (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true) (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) : ∃ (B : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mc : Risch.GC.MaxCert (Risch.NumField.NF P)) (Bi : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mci : Risch.GC.MaxCert (Risch.NumField.NF P)) (sK : Risch.GC.K.WSuppK (Risch.NumField.NF P) W) (mK : Mults), Risch.GC.K.SuppFacts S (C.baseChange (Risch.NumField.NF P)) B mc Bi mci sK ∧ Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧ ⇑(divBC (Risch.NumField.NF P) C D) = Risch.GC.K.wdivFun (C.baseChange (Risch.NumField.NF P)) sK mK :=
  _root_.Risch.AlgC.M2.exists_checkedK_divBC P S Fs C s hs m hm hdeg D hD
example : type_of% @Adr58AS3Statements.exists_checkedK_divBC = type_of% @_root_.Risch.AlgC.M2.exists_checkedK_divBC := rfl
#same_binders Adr58AS3Statements.exists_checkedK_divBC Risch.AlgC.M2.exists_checkedK_divBC

theorem redEq_baseChange (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ) (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : Risch.NumField.NF P →+* ℚ_[p]) (D : Divisor C) (N : ℕ) (hred : LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) : LinEqK (C.baseChange (Risch.NumField.NF P)).n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f))) (N • Risch.G5.K.redDivσ σ (C.baseChange (Risch.NumField.NF P)) (CPolynomial.mapRingHom (Rat.castHom _) f) (divBC (Risch.NumField.NF P) C D)) 0 :=
  _root_.Risch.AlgC.M2.redEq_baseChange P C h f hf σ D N hred
example : type_of% @Adr58AS3Statements.redEq_baseChange = type_of% @_root_.Risch.AlgC.M2.redEq_baseChange := rfl
#same_binders Adr58AS3Statements.redEq_baseChange Risch.AlgC.M2.redEq_baseChange


/-! ### The provenance bodies (signed with S3) and the definitions they read, as built -/

section
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
noncomputable def c_ratBC : RatFunc ℚ →+* RatFunc K :=
  RatFunc.liftRingHom ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (Rat.castHom K)))
    (mapRingHom_nonZeroDivisors_le K)
example : @c_ratBC = @Risch.AlgC.M2.ratBC := rfl


end

section
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
noncomputable def c_bcMap : FF C →+* FF (C.baseChange K) :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (FF (C.baseChange K))).comp (ratBC K))
    (yF (C.baseChange K)) (eval₂_bc_root K C)
example : @c_bcMap = @Risch.AlgC.M2.bcMap := rfl


end

section
variable (C : Curve) [Fact (Irreducible C.toPolyK)]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (C.baseChange K).toPolyK)]
def c_LiesOver (Q : Risch.GC.K.Place (C.baseChange K)) (P : Place C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (bcMap K C z) = Place.val C P z ^ e
example : @c_LiesOver = @Risch.AlgC.M2.LiesOver := rfl


end

section
variable (C : Curve) [Fact (Irreducible C.toPolyK)]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (C.baseChange K).toPolyK)]
noncomputable def c_bcSupp (D : Divisor C) : Finset (Risch.GC.K.Place (C.baseChange K)) :=
  (Set.Finite.biUnion (s := (D.support : Set (Place C))) D.support.finite_toSet
    fun P _ => finite_liesOver C K P).toFinset
example : @c_bcSupp = @Risch.AlgC.M2.bcSupp := rfl


end

section
variable (C : Curve) [Fact (Irreducible C.toPolyK)]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (C.baseChange K).toPolyK)]
open Classical in
noncomputable def c_divBCFun (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K)) : ℤ :=
  if h : ∃ P e, LiesOver C K Q P e then (h.choose_spec.choose : ℤ) * D h.choose else 0
example : @c_divBCFun = @Risch.AlgC.M2.divBCFun := rfl


end

def c_primeRunA (C : Curve) (T : PQ) (x₀ : ℤ) (B : ℕ)
    (hex : ∃ fuel, (primeOfA C T (gwOf T) x₀ B fuel).isSome = true) : ℕ :=
  (primeOfA C T (gwOf T) x₀ B (Nat.find hex)).get (Nat.find_spec hex)
example : @c_primeRunA = @Risch.AlgC.M2.primeRunA := rfl


def c_resBranchRA (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult inp :=
  match hT : superF J.C with
  | some T =>
    let x₀ := x0A J.C T (exists_nonWeierA J.C h T hT)
    let rd := resDivOf Risch.AlgC.F2.factorSystemNF J
    let B := max (witBound rd.2.1) (sepBound rd.2.1 T)
    let hex := primeOfA_exists h hT x₀ (nonWeierA_x0A h hT) B
    let p := primeRunA J.C T x₀ B hex
    haveI : Fact p.Prime :=
      ⟨prime_of_goodRed5 (primeRunA_spec h hT x₀ (nonWeierA_x0A h hT) B hex).2.1⟩
    match ordRed p J.C rd.2.1 rd.2.2 (ordFuel p J.C.n T.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N rd.2.2
      let s' := supportN Risch.AlgC.F2.factorSystemNF J.C rd.2.1 (precN J.C.n mN)
      match prinOf J.C s' mN with
      | none => .notElementary
      | some pc =>
        match ratCert J with
        | none => .refused .outOfScope
        | some rc =>
          let a : ℚ := 1 / ((rd.1 : ℚ) * N)
          solveRest inp (remIn J (remB2 J s' pc a rc.logs))
            (ratLogs rc ++ [(pC a, bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])
  | none => .refused .outOfScope
example : @c_resBranchRA = @Risch.AlgC.M2.resBranchRA := rfl


def c_resBranchA (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult inp :=
  match basePt J.C with
  | some _ => resBranch inp J h
  | none => resBranchRA inp J h
example : @c_resBranchA = @Risch.AlgC.M2.resBranchA := rfl


def c_integrateA (inp : AlgInput) : AlgResult inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if resRational inp = false then .refused .outOfScope
    else if isMonoZ (resPoly (upper (red inp))) then solveRest inp (red inp) []
    else resBranchA inp (red inp) h
  else .refused .outOfScope
example : @c_integrateA = @Risch.AlgC.M2.integrateA := rfl


noncomputable def c_divBC (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (D : Divisor C) : Risch.GC.K.Divisor (C.baseChange K) :=
  Finsupp.onFinset (bcSupp C K D) (divBCFun C K D) (divBCFun_mem C K D)
example : @c_divBC = @Risch.AlgC.M2.divBC := rfl


end Adr58AS3Statements
