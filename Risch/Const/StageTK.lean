import Risch.Const.StageK

/-!
# The log-part producers with a general derivation `tp` (moved from `Risch/S2b/ExpStageK.lean`)

ADR 0051 (S2b-E)'s `tp`-variants of ADR 0039's producers (`rootSumOfSTK`, `rootSumsBTK`,
`rootSumFTK`, `logPartBodyBTK`, `logPartBTK`, `logPartBodyFTK`, `logPartFTK`), moved here unchanged
(E1b-T1) so that ADR 0039's `K₀` totality chain (`Const/DynSpecK`, `Const/TotalK`,
`Roots/TotalR`) can be stated over `tp` in place. ADR 0039's `η₀` producers are the instances at
`tp = C η₀` (`rootSumOfSK_eq_T`, `rootSumsBK_eq_T`, `logPartBK_eq_T`, `logPartFK_eq_T`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Polynomial CompPoly Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

section Producer

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- `rootSumOfSK` with the derivation `Dθ = tp` (`rootSumOfST` over `K₀`). -/
def rootSumOfSTK (ι : K₀ →+* K) (tp : Poly K) (R : Poly K₀) (S : List (Poly K)) :
    Option (RootSumC K₀ (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  let SF := tToZ S R.natDegree
  let RF := CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) R
  let x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1
  let y := xgcdUFuel (R.val.size + R.val.size + 1) R (CPolynomial.derivative R) 1 0 0 1
  if x.1 = 0 ∨ x.1.natDegree ≠ 0 ∨ y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
  let P := CPolynomial.X * dz SF * x.2.1
  some ⟨R, SF, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
    x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF, CPolynomial.divR P RF⟩

/-- `rootSumsBK` with the derivation `tp` (`rootSumsBT` over `K₀`). -/
def rootSumsBTK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (tp : Poly K) (a B d : Poly K) :
    ℕ → Poly K₀ → Option (List (RootSumC K₀ (Frac K)))
  | 0, _ => none
  | fuel + 1, R =>
    match dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT (CPolynomial.mapRingHom ι R) a B) with
    | .gcd S => (rootSumOfSTK ι tp R S).map fun rs => [rs]
    | .split G H =>
      match rootSumsBTK ι fp tp a B d fuel G, rootSumsBTK ι fp tp a B d fuel H with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
    | .fail => none

/-- `rootSumFK` with the derivation `tp` (`rootSumFT` over `K₀`; unverified; its evidence is `fastEvid`'s, ADR 0039
amendment F). -/
def rootSumFTK (ι : K₀ →+* K) (tp : Poly K) (a B d R : Poly K) (Ri : Poly K₀) :
    Option (RootSumC K₀ (Frac K)) :=
  let RK := CPolynomial.mapRingHom ι Ri
  let m := multIn R RK
  let qT : List (Poly K) := (List.range (max a.natDegree B.natDegree + 1)).map fun i =>
    CPolynomial.C (a.coeff i) - CPolynomial.X * CPolynomial.C (B.coeff i)
  let prs := subresPRS (tConst d) qT
  match prs.find? (fun r => r.length == m + 1) with
  | none => none
  | some G =>
    let Gr := G.map (eRed RK)
    match eInv RK (tLc Gr) with
    | none => none
    | some li =>
      let y := xgcdUFuel (Ri.val.size + Ri.val.size + 1) Ri (CPolynomial.derivative Ri) 1 0 0 1
      if y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
      (fastEvid tp RK (CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) Ri) Ri.natDegree d
          (Gr.map fun e => eRed RK (e * li))).map fun w =>
        ⟨Ri, w.S, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
          w.A, w.B, w.Q, 1, w.g, w.H⟩

/-- `logPartT false` over `K₀`, after the read. -/
def logPartBodyBTK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (tp : Poly K) (a B d : Poly K)
    (Rm : Poly K₀) : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  let Rq := fp.sqfree Rm
  let rts := fp.roots Rq
  let logs := rts.map (logOfRootK ι a B d)
  let rest := CPolynomial.divR Rq (linK rts)
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOfK rest (fp.factors rest)).mapM fun Ri => rootSumsBTK ι fp tp a B d Ri.natDegree Ri).map
    fun rss => (logs, rss.flatten)

/-- **`logPartT false` over `K₀`** (dynamic evaluation): the resultant read by `fp.read`. -/
def logPartBTK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (tp : Poly K) (a B d R : Poly K) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  (fp.read R).bind (logPartBodyBTK ι fp tp a B d)

/-- `logPartT true` over `K₀`, after the read (the fast path; unverified). -/
def logPartBodyFTK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (tp : Poly K) (a B d R : Poly K)
    (Rm : Poly K₀) : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  let Rq := fp.sqfree Rm
  let rts := fp.roots Rq
  let logs := rts.map (logOfRootK ι a B d)
  let rest := CPolynomial.divR Rq (linK rts)
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOfK rest (fp.factors rest)).mapM fun Ri => rootSumFTK ι tp a B d R Ri).map
    fun rss => (logs, rss)

/-- **`logPartT true` over `K₀`** (the fast path): the resultant read by `fp.read`. -/
def logPartFTK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (tp : Poly K) (a B d R : Poly K) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  (fp.read R).bind (logPartBodyFTK ι fp tp a B d R)

end Producer

/-! ## ADR 0039's producers are the instances at `tp = C η₀` -/

section Bridge

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [Differential K]

theorem rootSumOfSK_eq_T (ι : K₀ →+* K) (η₀ : K) (R : Poly K₀) (S : List (Poly K)) :
    rootSumOfSK ι η₀ R S = rootSumOfSTK ι (CPolynomial.C η₀) R S := rfl

theorem rootSumsBK_eq_T (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) :
    ∀ (fuel : ℕ) (R : Poly K₀),
      rootSumsBK ι fp η₀ a B d fuel R = rootSumsBTK ι fp (CPolynomial.C η₀) a B d fuel R
  | 0, _ => rfl
  | fuel + 1, R => by
    unfold rootSumsBK rootSumsBTK
    cases dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT (CPolynomial.mapRingHom ι R) a B) with
    | gcd S => rfl
    | split G H =>
      simp only [rootSumsBK_eq_T ι fp η₀ a B d fuel]
      cases rootSumsBTK ι fp (CPolynomial.C η₀) a B d fuel G <;>
        cases rootSumsBTK ι fp (CPolynomial.C η₀) a B d fuel H <;> rfl
    | fail => rfl

theorem rootSumsBK_eq_T' (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) :
    rootSumsBK ι fp η₀ a B d = rootSumsBTK ι fp (CPolynomial.C η₀) a B d :=
  funext fun fuel => funext fun R => rootSumsBK_eq_T ι fp η₀ a B d fuel R

theorem logPartBodyBK_eq_T (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K)
    (Rm : Poly K₀) :
    logPartBodyBK ι fp η₀ a B d Rm = logPartBodyBTK ι fp (CPolynomial.C η₀) a B d Rm := by
  unfold logPartBodyBK logPartBodyBTK
  rw [rootSumsBK_eq_T']

theorem logPartBK_eq_T (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K) :
    logPartBK ι fp η₀ a B d R = logPartBTK ι fp (CPolynomial.C η₀) a B d R := by
  unfold logPartBK logPartBTK
  simp only [logPartBodyBK_eq_T]

theorem logPartFK_eq_T (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K) :
    logPartFK ι fp η₀ a B d R = logPartFTK ι fp (CPolynomial.C η₀) a B d R := rfl

end Bridge

end Risch.S2b
