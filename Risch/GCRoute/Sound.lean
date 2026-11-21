import Risch.GCRoute.Bridge
import Risch.GCInt5b.Canon

/-!
# ADR 0045 (R1): GC-S7, soundness of `routeExpr6`

`base`: `routeExpr5_sound`. `gc`: GC-S4 (the checks, the run on the producer's certificate),
GC-S6 (a realization in `K ⊆ L` whose integrand is `e`'s value, and `Elem L → Elem K`), and
GI5b-S3 (`rischGC5b_sound`, every producer) in every realization on every such `K`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCRoute

open Risch Risch.Build Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route Risch.GC Risch.GCInt

/-- A `base` answer of `routeExpr6` is `routeExpr5`'s. -/
lemma routeExpr6_base_eq (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) {r : Routed5 e} (h : routeExpr6 pr pr2 prF prG e = .base r) :
    r = routeExpr5 pr pr2 prF e := by
  unfold routeExpr6 at h
  dsimp only at h
  split at h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · split at h
          · cases h
          · cases h; rfl
        · cases h; rfl
  · cases h; rfl

/-- **GC-S7. Soundness:** every answer of the extended run holds, for all producers (the router's
hypotheses, as `routeExpr5_sound`). -/
theorem routeExpr6_sound {L : Type u} [Field L] [Differential L] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (pr : Producers) (pr2 : Producers2)
    (prF : ProducerF) (prG : ProducerGC) (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr6 pr pr2 prF prG e).Holds C S X := by
  generalize hr : routeExpr6 pr pr2 prF prG e = r
  cases r with
  | base r =>
    rw [routeExpr6_base_eq pr pr2 prF prG e hr]
    exact routeExpr5_sound pr pr2 prF e hconst hC S X hX hgen hdef
  | gc p hp st r =>
    obtain ⟨-, -, c, -, hs, hd, rfl, -⟩ := routeExpr6_gc pr pr2 prF prG e p hp st _ hr
    obtain ⟨K, hK, R₀, hval, hdown⟩ := gc_bridge C hconst hC S X hX e hgen hdef p hp st hs hd
    have hreads : gcReads C (inpOf p st) (rischGC5b (fun _ => c) (inpOf p st)) (e.eval S X) :=
      ⟨⟨K, hK, R₀, hval⟩, fun K' hK' R _ => by
        let _ : Differential K' := restrictDifferential K' hK'
        exact rischGC5b_sound (fun _ => c) (inpOf p st) R⟩
    have hneg : ∀ h : (rischGC5b (fun _ => c) (inpOf p st)).IsNotElementary,
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := fun hn hE => by
      let _ : Differential K := restrictDifferential K hK
      have hs5 := rischGC5b_sound (fun _ => c) (inpOf p st) R₀
      exact GResult5b.not_elementary_of_holds R₀ hn hs5 (hdown hE)
    simp only [Routed6.Holds]
    split
    · exact hreads
    · exact hreads
    · exact hneg (by rename_i h; rw [h]; trivial)
    · exact hneg (by rename_i h; rw [h]; trivial)
    · trivial

end Risch.GCRoute
