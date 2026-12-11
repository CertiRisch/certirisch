import Risch.TB.NL.Complete

/-!
# ADR 0063 step 2: exact lifts along an empty-ledger witness-free pass (no realization)

The algebraic part of `RX`: the tower and every visited value are exact lifts from `K₀` (`LX`). Every
visit of an empty-ledger witness-free pass keeps it (`LX.visit`), so the final state of pass 1 has a
symbol-free tower (S2-S2, S2-S5a).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {e₀ : ExprK K₀}

/-- **Exact lifts**: the tower (its `θ` and radicals) and every visited value lift from `K₀`. -/
structure LX (φ : K₀ →+* K) (s : StC K) where
  T₀ : TowerK K₀ s.n
  lift : TLift φ T₀ s.T
  hθl : ∀ j, s.T.theta j = LvlK.mapRH φ s.n (T₀.theta j)
  hrl : ∀ j, s.T.rad j = LvlK.mapRH φ s.n (T₀.rad j)
  hval : ∀ pv ∈ s.val, ∃ v₀, pv.2 = LvlK.mapRH φ s.n v₀

theorem LX.get {s : StC K} (I : LX φ s) {q : ℕ} {v : LvlK K s.n} (hg : s.get q = some v) :
    ∃ v₀, v = LvlK.mapRH φ s.n v₀ := I.hval _ (StC.mem_val_of_get hg)

def LX.set {s : StC K} (I : LX φ s) (p : ℕ) (v : LvlK K s.n) (hv : ∃ v₀, v = LvlK.mapRH φ s.n v₀) :
    LX φ (s.set p v) where
  T₀ := I.T₀
  lift := I.lift
  hθl := I.hθl
  hrl := I.hrl
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hval pv hpv
    · cases hpv with
      | head => exact hv
      | tail _ h => cases h

/-- A pushed step with exact lifts. -/
def LX.ofPush {s : StC K} (I : LX φ s) {st₀ : StepK K₀ s.n} {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hlift : TLift φ (I.T₀.snoc st₀) (s.T.snoc st))
    (hθ : (s.T.snoc st).theta (Fin.last s.n) =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).theta (Fin.last s.n)))
    (hr : (s.T.snoc st).rad (Fin.last s.n) =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).rad (Fin.last s.n)))
    (hnew : ∃ v₀, f (LvlK.t s.n) = LvlK.mapRH φ (s.n + 1) v₀) :
    LX φ (s.push st p hh f) where
  T₀ := I.T₀.snoc st₀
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
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
      obtain ⟨v₀, hv⟩ := I.hval pv' hpv'
      exact ⟨LvlK.up v₀, by
        show LvlK.up pv'.2 = LvlK.mapRH φ (s.n + 1) (LvlK.up v₀); rw [hv, mapRH_up]⟩
    · cases hpv with
      | head => exact hnew
      | tail _ h => cases h

theorem LX.combQK_lift {s : StC K} (I : LX φ s) (r : Fin s.n → ℚ) :
    combQK r s.T.theta = LvlK.mapRH φ s.n (combQK r I.T₀.theta) := by
  unfold combQK; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_ratCast, I.hθl]

theorem LX.radProdK_lift {s : StC K} (I : LX φ s) (k : Fin s.n → ℤ) :
    radProdK k s.T.rad = LvlK.mapRH φ s.n (radProdK k I.T₀.rad) := by
  unfold radProdK; rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, I.hrl]

/-- **One visit keeps the exact lifts and the zero shifts.** -/
theorem LX.visit (hι : Function.Injective φ) {σ : List K} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (I : LX φ s) (hsh : ∀ h ∈ s.sh, h = 0)
    (hv : visitC σ [] (e₀.mapC φ).subterms s p a = .ok s')
    (hgenE : ∀ d c q m, a = .genE d c q m → d = 1 ∧ ∀ z ∈ c, z = 0)
    (hgenL : ∀ h, a = .genL h → h = 0)
    (hW : ∀ u hh, a ≠ .genW u hh) : Nonempty (LX φ s') ∧ ∀ h ∈ s'.sh, h = 0 := by
  have hpush : ∀ {st : StepK K s.n} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} {h : K}, h = 0 →
      ∀ x ∈ (s.push st p h f).sh, x = 0 := by
    intro st f h h0 x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsh x hx
    · rw [List.mem_singleton.mp hx, h0]
  obtain ⟨-, hV⟩ := visitC_ok hW hv
  cases hV with
  | x hn => exact ⟨⟨I.set p _ ⟨LvlK.x s.n, (mapRH_x s.n).symm⟩⟩, hsh⟩
  | cst c hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i c₀
    subst he
    exact ⟨⟨I.set p _ ⟨LvlK.cst s.n c₀, (mapRH_cst φ s.n c₀).symm⟩⟩, hsh⟩
  | add b c vb vc hn hb hc =>
    obtain ⟨u₀, rfl⟩ := I.get hb; obtain ⟨w₀, rfl⟩ := I.get hc
    exact ⟨⟨I.set p _ ⟨u₀ + w₀, by rw [map_add]⟩⟩, hsh⟩
  | mul b c vb vc hn hb hc =>
    obtain ⟨u₀, rfl⟩ := I.get hb; obtain ⟨w₀, rfl⟩ := I.get hc
    exact ⟨⟨I.set p _ ⟨u₀ * w₀, by rw [map_mul]⟩⟩, hsh⟩
  | neg b vb hn hb =>
    obtain ⟨u₀, rfl⟩ := I.get hb
    exact ⟨⟨I.set p _ ⟨-u₀, by rw [map_neg]⟩⟩, hsh⟩
  | inv b vb hn hb _ =>
    obtain ⟨u₀, rfl⟩ := I.get hb
    exact ⟨⟨I.set p _ ⟨u₀⁻¹, by rw [map_inv₀]⟩⟩, hsh⟩
  | zpow b z vb hn hb _ =>
    obtain ⟨u₀, rfl⟩ := I.get hb
    exact ⟨⟨I.set p _ ⟨u₀ ^ z, by rw [map_zpow₀]⟩⟩, hsh⟩
  | genL b vb hv0 hh hn hb =>
    have hh0 := hgenL hh rfl
    subst hh0
    obtain ⟨v₀, hv₀⟩ := I.get hb
    subst hv₀
    have hv₀0 : v₀ ≠ 0 := fun h0 => hv0 (by rw [h0, map_zero])
    have hlift := TLift.log hv₀0 hv0 1 I.lift (by rw [map_one, one_mul])
    refine ⟨⟨I.ofPush hlift ?_ ?_ ⟨LvlK.t s.n, by rw [mapRH_t, map_zero, sub_zero]⟩⟩, hpush rfl⟩
    · simp only [TowerK.theta, Fin.lastCases_last]; rw [mapRH_t]
    · simp only [TowerK.rad, Fin.lastCases_last]; rw [mapRH_up]
  | genE b vb d c q m hn hb hd _ hq =>
    obtain ⟨rfl, hc⟩ := hgenE d c q m rfl
    have hq0 : q = 0 := by rw [combA_nil, shK_zero_k s hc, sub_zero] at hq; exact hq
    subst hq0
    obtain ⟨v₀, hv₀⟩ := I.get hb
    subst hv₀
    have hz : vecOf c s.n = 0 := vecOf_zero hc s.n
    have harg : (LvlK.mapRH φ s.n v₀ - LvlK.cst s.n 0 + combZ (vecOf c s.n) s.T.theta) /
        ((1 : ℕ) : LvlK K s.n) = LvlK.mapRH φ s.n v₀ + LvlK.cst s.n 0 := by
      rw [hz, combZ_zero]; simp
    have hlift := TLift.exp 0 I.lift harg
    refine ⟨⟨I.ofPush hlift ?_ ?_ ⟨LvlK.t s.n, ?_⟩⟩, hpush rfl⟩
    · simp only [TowerK.theta, Fin.lastCases_last]; rw [mapRH_up, harg]; simp
    · simp only [TowerK.rad, Fin.lastCases_last]; rw [mapRH_t]
    · rw [combB_nil, hz, radProdK_zero, npowB_eq, pow_one, mapRH_t]; simp
  | rwE b vb k m q hn hb _ hvb hq =>
    have hq0 : q = 0 := by rw [combA_nil, shK_zero_sh hsh, add_zero] at hq; exact hq
    subst hq0
    exact ⟨⟨I.set p _ ⟨radProdK (vecOf k s.n) I.T₀.rad, by rw [combB_nil, ← I.radProdK_lift]; simp⟩⟩,
      hsh⟩
  | rwL b vb N k m hn hb hv0 hN _ hpow =>
    refine ⟨⟨I.set p _ ⟨combQK (fun j => (vecOf k s.n j : ℚ) / N) I.T₀.theta, ?_⟩⟩, hsh⟩
    rw [combA_nil, shK_zero_sh hsh, sub_zero, zero_div, ← I.combQK_lift]; simp

end Risch.TB.NL
