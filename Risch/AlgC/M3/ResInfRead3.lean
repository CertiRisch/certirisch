import Risch.AlgC.M3.ResDivDefs3
import Risch.AlgC.M3.CharpolyU3
import Risch.AlgC.M1.ResDivEval
import Risch.GCInt5.Char

/-!
# ADR 0060 stage S3: the reading `resInfQ3` (M3-D14) is `β(θ)` when that value is rational

For a monic irreducible `q` and a root `θ` of `q` in `Ck`, the constant coefficient of `β(Y) mod q`
is `β(θ)` whenever `β(θ)` is rational (`resInfQ3_read`; `isRat`/`rat_val` as milestone 1's finite
readings). Cyclic-specific only through `betaInf3`'s shape (`betaInf3_eq`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `betaInf3`'s list on a K1 input. -/
lemma betaInf3_eq {inp : AlgInput} {T : PQ} (hT : superF inp.C = some T) :
    betaInf3 inp = (List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
      infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
        (upper (red inp)).den m := by
  simp only [betaInf3, hT]

/-- `evalU` on a list of length `g` is the value of `ofList`. -/
lemma evalU_eq_cval (g : ℕ) (l : List ℚ) (hl : l.length = g) (θ : Ck) :
    evalU g l θ = cval θ (ofList l) := by
  rw [cval_ofList, hl, evalU]
  rfl

/-- **The reading at a root.** -/
lemma resInfQ3_read {q : PQ} (hqm : (tp q).Monic) (hqirr : Irreducible (tp q)) {θ : Ck}
    (hθ : (tp q).eval₂ (algebraMap ℚ Ck) θ = 0) (l : List ℚ)
    (hrat : cval θ (ofList l) ∈ Set.range (algebraMap ℚ Ck)) :
    algebraMap ℚ Ck ((evK q pX (ofList l)).coeff 0) = cval θ (ofList l) := by
  set V := ((List.range ((ofList l).natDegree + 1)).map fun i => pC ((ofList l).coeff i) * pX ^ i).sum
    with hV
  have hev : evK q pX (ofList l) = nred q V := rfl
  have hVθ : (tp V).eval₂ (algebraMap ℚ Ck) θ = cval θ (ofList l) := by
    have h1 := eval_evK hqm hθ pX (ofList l)
    rw [hev, eval_nred hqm hθ] at h1
    change (tp V).eval₂ (algebraMap ℚ Ck) θ = _ at h1
    rw [h1]
    simp only [evθ, toPoly_pX, eval₂_X, eval_map, cval]
  have hisRat : isRat q V = true := by
    by_contra hno
    exact eval_not_rat hqirr hqm (by simpa using hno) θ hθ (hVθ ▸ hrat)
  rw [hev, ← rat_val hqm hisRat θ hθ, hVθ]

end Risch.AlgC.M3
