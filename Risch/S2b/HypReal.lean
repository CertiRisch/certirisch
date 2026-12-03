import Risch.S2b.IntegrateE
import Risch.TB.Absorbed

/-!
# ADR 0051 S2b-C2: C-S1, the hypotheses at real parameter values

* `Origin`: what every answer of `integrateE` carries about its certificate (no witness
  generator on `ranAbs`, `ranGen`, `ranRel`; no `ranAbsW`/`ranGenW` at all, the lead's decision (1)),
  `integrateE_origin` (proved for any parameters, proposers, `kummer` and builder).
* **C-S1 `hyp_real`** (the signed text as restated at S2b-C2, decision (2), moved verbatim from the
  draft and proved): `viaP` and `refused` need nothing; `ranAbs` by TB-S7 (`absorbed_nonvacuous`);
  `ranAbsW` is never given.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

/-- What an answer of `integrateE` carries about its certificate (untrusted helper). -/
def Origin {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Prop
  | .ranAbs c .. | .ranGen c .. | .ranRel c .. => c.hasW = false
  | .ranAbsW .. | .ranGenW .. => False
  | _ => True

section Origin

variable (P : (m : ℕ) → RunParamsE (FQ m))

theorem origin_relRoute (rel : RelProp) (pp : PtProp) (kummer : Bool) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) :
    Origin (integrateE.relRoute P rel pp kummer rep e₀ c o h hd) := by
  cases hW : c.hasW with
  | true => rw [relRoute_hasW P rel pp kummer rep e₀ c o h hd hW]; trivial
  | false =>
    unfold integrateE.relRoute
    simp only [hW, Bool.or_false]
    split
    · trivial
    · split
      · trivial
      · exact hW

theorem origin_runCert (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (onNotFree : o.descent = none → ResultE rep e₀) (hnf : ∀ hd, Origin (onNotFree hd)) :
    Origin (integrateE.runCert P pp rep e₀ c o h onNotFree) := by
  cases hW : c.hasW with
  | true => rw [runCert_hasW P pp rep e₀ c o h onNotFree hW]; trivial
  | false =>
    unfold integrateE.runCert
    simp only [hW, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hW
    · next hd =>
      split
      · exact hW
      · exact hnf hd

/-- **Every answer's origin** (any parameters, proposers, `kummer`, builder, representative). -/
theorem integrateE_origin (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) :
    Origin (integrateE P rel zr pp kummer B rep e₀) := by
  have hfb : Origin (integrateE.fromBuilder P rel zr pp kummer B rep e₀) := by
    unfold integrateE.fromBuilder
    dsimp only
    cases B.build rep e₀ with
    | error w => trivial
    | ok c =>
      dsimp only
      split
      · trivial
      · next o h =>
        refine origin_runCert P pp rep e₀ c o h _ fun hd => ?_
        split
        · split
          · next _ c' _ _ o' h' =>
            split
            · exact origin_runCert P pp rep e₀ c' o' h' _ fun hd' =>
                origin_relRoute P rel pp kummer rep e₀ c' o' h' hd'
            · exact origin_relRoute P rel pp kummer rep e₀ c o h hd
          · exact origin_relRoute P rel pp kummer rep e₀ c o h hd
        · exact origin_relRoute P rel pp kummer rep e₀ c o h hd
  unfold integrateE
  split
  · split
    · trivial
    · exact hfb
  · exact hfb

end Origin

open Risch.Analytic in
/-- **C-S1 (goal; v2, the fix; S2b-C, the lead 2026-12-03).** At real parameter values the
hypotheses of every `viaP`, `ranAbs` and `ranAbsW` answer hold on in-scope inputs. (Every
`ranGen`/`ranGenW`/`ranRel` answer needs the symbols' values independent: the Schanuel boundary,
stated in `Hyp`; v1's C-S1 was false there, the spike W-3: `x·log 2` at `κ(c₀) = log 2`. v2 also
claimed every `integral` answer's hypothesis at real values; S2b-C's spike found that unjustified
(`1/((x − σ₀)(x − c₀))`, `σ₀ = log 2`, at `κ c₀ = log 2`), so `integral` answers carry `κ'` too, and
C-S1 no longer covers them; a follow-up ADR's transfer theorem would restore it.) **(S2b-C2, the lead
2026-12-03, decision (2))** Restated for any run parameters `P`, proposers `rel`, `zr`, `pp` and
builder (with `kummer := true`), strictly stronger than v3's statement over `runE` (whose `relDyn`,
`zrDyn` are S2b-W's and `ptDyn` S2b-P's): the hypotheses it claims depend only on the certificate. **(v3)** M19/M20
(the witness certificates rerouted to `ranAbs`/`ranGen`) are listed against this statement: a
rerouted witness certificate's `CertInA` in `L` itself is false (multi-piece splits are unrealizable
in `L`, ADR 0055 v2 H3). -/
theorem hyp_real (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k)
    (pp : PtProp) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hcase : match integrateE P rel zr pp true B rep e₀ with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen .. | .ranGenW .. | .ranRel .. => False
      | .refused _ => True) :
    (integrateE P rel zr pp true B rep e₀).Hyp κ (cS r) := by
  have ho := integrateE_origin P rel zr pp true B rep e₀
  revert hcase ho
  generalize integrateE P rel zr pp true B rep e₀ = res
  intro hcase ho
  cases res with
  | viaP => trivial
  | ranAbs c o h T₀ top₀ hd _ =>
    exact absorbed_nonvacuous rep k e₀ κ r hκ hdef c ho o h T₀ top₀ hd
  | ranAbsW => exact ho.elim
  | ranGen => exact hcase.elim
  | ranGenW => exact hcase.elim
  | ranRel => exact hcase.elim
  | refused => trivial

end Risch.S2b
