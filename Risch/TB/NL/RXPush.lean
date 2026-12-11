import Risch.TB.NL.RX

/-!
# ADR 0063 step 2: pushing a generator keeps the exact realization (`genL`, `genE`)
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

theorem ActX.up {e : ExprK K₀} {n : ℕ} {φ₀ : LvlK K₀ n →+* M z₀} {ψ : LvlK K₀ (n + 1) →+* M z₀}
    (hψ : ∀ a, ψ (LvlK.up a) = φ₀ a) {v : LvlK K n} (h : ActX φ κ'' S e φ₀ v) :
    ActX φ κ'' S e ψ (LvlK.up v) := by
  obtain ⟨v₀, rfl, he⟩ := h
  exact ⟨LvlK.up v₀, (mapRH_up φ n v₀).symm, by rw [he, hψ]⟩

theorem theta_snoc_cs {F : Type} [Field F] [DecidableEq F] [CharZero F] {n : ℕ} (T : TowerK F n)
    (st : StepK F n) (j : Fin n) : (T.snoc st).theta j.castSucc = LvlK.up (T.theta j) := by
  cases st <;> simp only [TowerK.theta, Fin.lastCases_castSucc]

theorem rad_snoc_cs' {F : Type} [Field F] [DecidableEq F] [CharZero F] {n : ℕ} (T : TowerK F n)
    (st : StepK F n) (j : Fin n) : (T.snoc st).rad j.castSucc = LvlK.up (T.rad j) := by
  cases st <;> simp only [TowerK.rad, Fin.lastCases_castSucc]

/-- **The push of a step with a new position's value.** -/
def RX.ofPush {s : StC K} (I : RX φ κ'' S e₀ s) {st₀ : StepK K₀ s.n} {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hlift : TLift φ (I.T₀.snoc st₀) (s.T.snoc st))
    (hθ : (s.T.snoc st).theta (Fin.last s.n) =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).theta (Fin.last s.n)))
    (hr : (s.T.snoc st).rad (Fin.last s.n) =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).rad (Fin.last s.n)))
    (ψ : LvlK K₀ (s.n + 1) →+* M z₀) (hD : ∀ a, ψ ((I.T₀.snoc st₀).D a) = (ψ a)′)
    (hup : ∀ a, ψ (LvlK.up a) = I.φ₀ a)
    (hnew : ActX φ κ'' S (e₀.subterms.getD p .x) ψ (f (LvlK.t s.n)))
    (hlast : ψ ((I.T₀.snoc st₀).rad (Fin.last s.n)) ∈ Fv κ'' S e₀ (s.push st p hh f))
    (hthr : ψ ((I.T₀.snoc st₀).theta (Fin.last s.n)) ∈ S.A ∧
      ψ ((I.T₀.snoc st₀).rad (Fin.last s.n)) ∈ S.P ∧
      S.E (ψ ((I.T₀.snoc st₀).theta (Fin.last s.n))) = ψ ((I.T₀.snoc st₀).rad (Fin.last s.n))) :
    RX φ κ'' S e₀ (s.push st p hh f) where
  T₀ := I.T₀.snoc st₀
  φ₀ := ψ
  lift := hlift
  hθl := fun j => by
    refine Fin.lastCases hθ (fun i => ?_) j
    show (s.T.snoc st).theta i.castSucc =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).theta i.castSucc)
    rw [theta_snoc_cs, theta_snoc_cs, I.hθl, mapRH_up]
  hrl := fun j => by
    refine Fin.lastCases hr (fun i => ?_) j
    show (s.T.snoc st).rad i.castSucc = LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).rad i.castSucc)
    rw [rad_snoc_cs', rad_snoc_cs', I.hrl, mapRH_up]
  hD := hD
  hx := by show ψ (LvlK.up (LvlK.x s.n)) = _; rw [hup, I.hx]
  hc := fun c => by show ψ (LvlK.cst (s.n + 1) c) = _; rw [← LvlK.up_cst, hup, I.hc]
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
      exact (I.hval pv' hpv').up hup
    · cases hpv with
      | head => exact hnew
      | tail _ h => cases h
  hrad := fun j => by
    refine Fin.lastCases hlast (fun i => ?_) j
    erw [rad_snoc_cs', hup]
    exact Fv_push s st p hh f (I.hrad i)
  hthr := fun j => by
    refine Fin.lastCases hthr (fun i => ?_) j
    erw [theta_snoc_cs, rad_snoc_cs', hup, hup]
    exact I.hthr i

/-- **A new log generator keeps the exact invariant** (`genL` with shift `0`, as in pass 1). -/
theorem RX.visit_genL (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {p : ℕ}
    {b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some (.log b₀)) (hdP : b₀.eval κ'' S (X z₀) ∈ S.P)
    {vb : LvlK K s.n} (hv : vb ≠ 0)
    (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb)
    (hreg : IsRegularTowerK (s.T.snoc (.log vb hv))) :
    Nonempty (RX φ κ'' S e₀ (s.push (.log vb hv) p 0 (fun t => t - LvlK.cst (s.n + 1) 0))) := by
  obtain ⟨⟨v₀, rfl, he⟩, hF⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
  have hv₀0 : v₀ ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
  have hlift := TLift.log hv₀0 hv 1 I.lift (by rw [map_one, one_mul])
  set y := S.Lg (b₀.eval κ'' S (X z₀))
  have hlaw : StepLawK I.T₀ I.φ₀ (.log v₀ hv₀0) y := by
    show _ = I.φ₀ (I.T₀.D v₀) / I.φ₀ v₀
    rw [S.deriv_Lg hdP, I.hD, he]
  obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK I.T₀ _ (hlift.regular hreg) I.φ₀ I.hD y hlaw
  have hr0 : (I.T₀.snoc (.log v₀ hv₀0)).rad (Fin.last s.n) = LvlK.up v₀ := by
    simp only [TowerK.rad, Fin.lastCases_last]
  have hθ0 : (I.T₀.snoc (.log v₀ hv₀0)).theta (Fin.last s.n) = LvlK.t s.n := by
    simp only [TowerK.theta, Fin.lastCases_last]
  refine ⟨I.ofPush hlift ?_ ?_ ψ hD hup ?_ ?_ ?_⟩
  · rw [hθ0, mapRH_t]; simp only [TowerK.theta, Fin.lastCases_last]
  · rw [hr0, mapRH_up]; simp only [TowerK.rad, Fin.lastCases_last]
  · rw [getD_of_getElem?K hn₀]
    exact ⟨LvlK.t s.n, by rw [mapRH_t, map_zero, sub_zero], by rw [ht]; rfl⟩
  · rw [hr0, hup, ← he]
    exact Fv_push s _ p 0 _ hF
  · rw [hθ0, hr0, ht, hup, ← he]
    exact ⟨S.Lg_mem _ hdP, hdP, S.E_Lg _ hdP⟩

/-- **A new exp generator keeps the exact invariant** (`genE` with `d = 1`, no log combination, no
dropped constant, the ledger factor `1`: pass 1 of an empty-ledger run). -/
theorem RX.visit_genE (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {p : ℕ}
    {b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some (.exp b₀)) (hdA : b₀.eval κ'' S (X z₀) ∈ S.A)
    {vb : LvlK K s.n} {c : List ℤ} (hc : ∀ z ∈ c, z = 0)
    (hb : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some vb)
    (hreg : IsRegularTowerK (s.T.snoc
      (.exp ((vb - LvlK.cst s.n 0 + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n))))) :
    Nonempty (RX φ κ'' S e₀ (s.push
      (.exp ((vb - LvlK.cst s.n 0 + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n))) p 0
      (fun t => npowB t 1 * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad *
        LvlK.cst s.n 1)))) := by
  obtain ⟨⟨v₀, rfl, he⟩, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
  have hz : vecOf c s.n = 0 := vecOf_zero hc s.n
  have harg : (LvlK.mapRH φ s.n v₀ - LvlK.cst s.n 0 + combZ (vecOf c s.n) s.T.theta) /
      ((1 : ℕ) : LvlK K s.n) = LvlK.mapRH φ s.n v₀ + LvlK.cst s.n 0 := by
    rw [hz, combZ_zero]; simp
  have hlift := TLift.exp 0 I.lift harg
  set y := S.E (b₀.eval κ'' S (X z₀))
  have hy0 : y ≠ 0 := S.P_ne_zero _ (S.E_mem _ hdA)
  have hlaw : StepLawK I.T₀ I.φ₀ (.exp v₀) y := by
    refine ⟨hy0, ?_⟩
    show (S.E (b₀.eval κ'' S (X z₀)))′ = I.φ₀ (I.T₀.D v₀) * S.E (b₀.eval κ'' S (X z₀))
    rw [S.deriv_E _ hdA, I.hD, he]
  obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK I.T₀ _ (hlift.regular hreg) I.φ₀ I.hD y hlaw
  have hr0 : (I.T₀.snoc (.exp v₀)).rad (Fin.last s.n) = LvlK.t s.n := by
    simp only [TowerK.rad, Fin.lastCases_last]
  have hθ0 : (I.T₀.snoc (.exp v₀)).theta (Fin.last s.n) = LvlK.up v₀ := by
    simp only [TowerK.theta, Fin.lastCases_last]
  have hnode : (e₀.subterms.getD p .x).eval κ'' S (X z₀) = y := by rw [getD_of_getElem?K hn₀]; rfl
  refine ⟨I.ofPush hlift ?_ ?_ ψ hD hup ?_ ?_ ?_⟩
  · rw [hθ0, mapRH_up]; simp only [TowerK.theta, Fin.lastCases_last]
    rw [harg]; simp
  · rw [hr0, mapRH_t]; simp only [TowerK.rad, Fin.lastCases_last]
  · refine ⟨LvlK.t s.n, ?_, by rw [hnode, ht]⟩
    rw [hz, radProdK_zero, npowB_eq, pow_one, mapRH_t]; simp
  · rw [hr0, ht, ← hnode]
    exact mem_Fv (push_mem s _ p 0 _)
  · rw [hθ0, hr0, ht, hup, ← he]
    exact ⟨hdA, S.E_mem _ hdA, rfl⟩

end Risch.TB.NL
