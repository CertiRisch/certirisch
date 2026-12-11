import Risch.TB.NL.RXVisit
import Risch.TB.CrossPass
import Risch.StructureK.CCBridgeK

/-!
# ADR 0063 step 4.3: one checker visit keeps the exact realization on a realized ledger

Step 2's `RX.visit` assumes an empty ledger. On a ledger run, the realization is taken over `K`
itself (`φ = id`), with `κ''` reading the symbols (`κ'`, ADR 0063 S4-D1): when every entry is
realized (`LReal`: `E(κ''a) = κ''b`, as `LedgerConsistent` gives for pass 1's `ab = false`
entries), every ledger combination is realized (`LReal.comb`), and the visits that read the ledger
stay exact: an exp generator that drops a ledger constant (`RX.visit_genEq`), an exp rewrite and a
log rewrite with ledger vectors (`RX.act_rwEq`, `RX.act_rwLq`). `RX.visitL` is the visit.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {z₀ : ℂ} {κ'' : K →+* M z₀}
  {S : ExpLog (M z₀)} {e₀ : ExprK K}

theorem mapRH_id_apply (n : ℕ) (v : LvlK K n) : LvlK.mapRH (RingHom.id K) n v = v := by
  rw [LvlK.mapRH_coe]; exact LvlK.mapF_id' n v

theorem id_injective : Function.Injective (RingHom.id K) := fun _ _ h => h

/-- **The ledger is realized** by `κ''`: every entry's exponent lies in `A` and `E(a) = b`. -/
def LReal (κ'' : K →+* M z₀) (S : ExpLog (M z₀)) (σ : List K) (L : List (LedgerE K)) : Prop :=
  ∀ ent ∈ L, κ'' (ent.a σ) ∈ S.A ∧ S.E (κ'' (ent.a σ)) = κ'' (ent.b σ)

theorem LReal.nil (σ : List K) : LReal κ'' S σ [] := fun _ h => absurd h List.not_mem_nil

theorem LReal.prefix {σ : List K} {L L' : List (LedgerE K)} (h : LReal κ'' S σ L') (hp : L <+: L') :
    LReal κ'' S σ L := fun ent he => h ent (hp.subset he)

/-- **Every ledger combination is realized.** -/
theorem LReal.comb {σ : List K} : ∀ {L : List (LedgerE K)}, LReal κ'' S σ L → ∀ m : List ℤ,
    κ'' (combA σ L m) ∈ S.A ∧ S.E (κ'' (combA σ L m)) = κ'' (combB σ L m)
  | [], _, m => by
    rw [combA_nil, combB_nil, map_zero, map_one]; exact ⟨S.A.zero_mem, S.E_zero⟩
  | _ :: _, _, [] => by
    simp only [combA, combB, List.zip_nil_right, List.foldr_nil, map_zero, map_one]
    exact ⟨S.A.zero_mem, S.E_zero⟩
  | ent :: L, h, z :: m => by
    obtain ⟨ih1, ih2⟩ := LReal.comb (L := L) (fun e he => h e (List.mem_cons_of_mem _ he)) m
    obtain ⟨h1, h2⟩ := h ent (List.mem_cons_self ..)
    have eA : combA σ (ent :: L) (z :: m) = (z : K) * ent.a σ + combA σ L m := rfl
    have eB : combB σ (ent :: L) (z :: m) = zpowB (ent.b σ) z * combB σ L m := rfl
    have hz : κ'' ((z : K) * ent.a σ) = z • κ'' (ent.a σ) := by
      rw [map_mul, map_intCast, zsmul_eq_mul]
    rw [eA, eB, map_add, hz, map_mul, zpowB_eq, map_zpow₀]
    refine ⟨S.A.add_mem (S.A.zsmul_mem h1 z) ih1, ?_⟩
    rw [S.E_add _ (S.A.zsmul_mem h1 z) _ ih1, E_zsmul S h1, h2, ih2]

/-- `κ''` reads constants of `ℂ`. -/
def KC (κ'' : K →+* M z₀) : Prop := ∀ c, ∃ γ : ℂ, κ'' c = algebraMap ℂ (M z₀) γ

theorem KC.deriv (hC : KC κ'') (c : K) : (κ'' c)′ = 0 := by
  obtain ⟨γ, hγ⟩ := hC c; rw [hγ]; exact const_deriv z₀ γ

theorem KC.mem_Fv (hC : KC κ'') (c : K) (s : StC K) : κ'' c ∈ Fv κ'' S e₀ s := by
  obtain ⟨γ, hγ⟩ := hC c; rw [hγ]; exact IntermediateField.algebraMap_mem _ γ

/-- **A new exp generator dropping a ledger constant keeps the exact invariant** (`genE` with
`d = 1`, no log combination; `q = combA m`). -/
theorem RX.visit_genEq (hC : KC κ'') {σ : List K} {L : List (LedgerE K)} (hLR : LReal κ'' S σ L)
    {s : StC K} (I : RX (RingHom.id K) κ'' S e₀ s) {p : ℕ}
    {b₀ : ExprK K} (hn₀ : e₀.subterms[p]? = some (.exp b₀)) (hdA : b₀.eval κ'' S (X z₀) ∈ S.A)
    {vb : LvlK K s.n} {c : List ℤ} (hc : ∀ z ∈ c, z = 0) {q : K} {m : List ℤ}
    (hq : q = combA σ L m)
    (hb : s.get (posOf (e₀.mapC (RingHom.id K)).subterms (b₀.mapC (RingHom.id K))) = some vb)
    (hreg : IsRegularTowerK (s.T.snoc
      (.exp ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n))))) :
    Nonempty (RX (RingHom.id K) κ'' S e₀ (s.push
      (.exp ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((1 : ℕ) : LvlK K s.n))) p 0
      (fun t => npowB t 1 * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad *
        LvlK.cst s.n (combB σ L m))))) := by
  obtain ⟨⟨v₀, rfl, he⟩, -⟩ := I.child id_injective hn₀ (by simp [ExprK.children]) hb
  have hz : vecOf c s.n = 0 := vecOf_zero hc s.n
  set w₀ : LvlK K s.n := v₀ - LvlK.cst s.n q with hw₀
  have harg : (LvlK.mapRH (RingHom.id K) s.n v₀ - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) /
      ((1 : ℕ) : LvlK K s.n) = LvlK.mapRH (RingHom.id K) s.n w₀ + LvlK.cst s.n 0 := by
    rw [hz, combZ_zero, mapRH_id_apply, mapRH_id_apply]; simp [hw₀]
  have hlift := TLift.exp 0 I.lift harg
  obtain ⟨hqA, hqE⟩ := hLR.comb m
  rw [← hq] at hqA hqE
  set a := b₀.eval κ'' S (X z₀) - κ'' q with ha
  have haA : a ∈ S.A := S.A.sub_mem hdA hqA
  set y := S.E a
  have hy0 : y ≠ 0 := S.P_ne_zero _ (S.E_mem _ haA)
  have hφw : I.φ₀ w₀ = a := by rw [hw₀, map_sub, I.hc, ← he]
  have hlaw : StepLawK I.T₀ I.φ₀ (.exp w₀) y := by
    refine ⟨hy0, ?_⟩
    show (S.E a)′ = I.φ₀ (I.T₀.D w₀) * S.E a
    rw [S.deriv_E _ haA, I.hD, hφw]
  obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK I.T₀ _ (hlift.regular hreg) I.φ₀ I.hD y hlaw
  have hr0 : (I.T₀.snoc (.exp w₀)).rad (Fin.last s.n) = LvlK.t s.n := by
    simp only [TowerK.rad, Fin.lastCases_last]
  have hθ0 : (I.T₀.snoc (.exp w₀)).theta (Fin.last s.n) = LvlK.up w₀ := by
    simp only [TowerK.theta, Fin.lastCases_last]
  have hnode : (e₀.subterms.getD p .x).eval κ'' S (X z₀) = S.E (b₀.eval κ'' S (X z₀)) := by
    rw [getD_of_getElem?K hn₀]; rfl
  have hsplit : S.E (b₀.eval κ'' S (X z₀)) = y * κ'' (combB σ L m) := by
    rw [← hqE, ← S.E_add _ haA _ hqA, ha, sub_add_cancel]
  have hB0 : κ'' (combB σ L m) ≠ 0 := by rw [← hqE]; exact S.P_ne_zero _ (S.E_mem _ hqA)
  have hval : ψ (npowB (LvlK.t s.n) 1 * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad *
      LvlK.cst s.n (combB σ L m))) = y * κ'' (combB σ L m) := by
    rw [hz, radProdK_zero, npowB_eq, pow_one, one_mul, map_mul, ht, LvlK.up_cst, ← LvlK.up_cst, hup,
      I.hc]
  refine ⟨I.ofPush hlift ?_ ?_ ψ hD hup ?_ ?_ ?_⟩
  · rw [hθ0, mapRH_up]; simp only [TowerK.theta, Fin.lastCases_last]
    rw [harg]; simp
  · rw [hr0, mapRH_t]; simp only [TowerK.rad, Fin.lastCases_last]
  · refine ⟨_, (mapRH_id_apply _ _).symm, ?_⟩
    rw [hnode, hval, hsplit]
  · rw [hr0, ht]
    have hy : y = (e₀.subterms.getD p .x).eval κ'' S (X z₀) * (κ'' (combB σ L m))⁻¹ := by
      rw [hnode, hsplit, mul_inv_cancel_right₀ hB0]
    rw [hy]
    exact mul_mem (mem_Fv (push_mem s _ p 0 _)) (inv_mem (hC.mem_Fv _ _))
  · rw [hθ0, hr0, ht, hup, hφw]
    exact ⟨haA, S.E_mem _ haA, rfl⟩

/-- **An exp rewrite with a ledger vector is exact.** -/
theorem RX.act_rwEq {σ : List K} {L : List (LedgerE K)} (hLR : LReal κ'' S σ L) {s : StC K}
    (I : RX (RingHom.id K) κ'' S e₀ s) {b₀ : ExprK K}
    {vb : LvlK K s.n} (h₁ : ActX (RingHom.id K) κ'' S b₀ I.φ₀ vb)
    {k m : List ℤ} {q : K} (hq : q = combA σ L m)
    (hvb : vb = combZ (vecOf k s.n) s.T.theta + LvlK.cst s.n q) :
    ActX (RingHom.id K) κ'' S (.exp b₀) I.φ₀
      (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)) := by
  obtain ⟨v₀, rfl, he⟩ := h₁
  obtain ⟨hqA, hqE⟩ := hLR.comb m
  rw [← hq] at hqA hqE
  have hv₀ : v₀ = combQK (fun j => (vecOf k s.n j : ℚ)) I.T₀.theta + LvlK.cst s.n q := by
    apply (LvlK.mapRH (RingHom.id K) s.n).injective
    rw [hvb, map_add, ← I.combQK_lift, mapRH_cst]; simp [combZ]
  refine ⟨radProdK (vecOf k s.n) I.T₀.rad * LvlK.cst s.n (combB σ L m),
    by rw [map_mul, I.radProdK_lift, mapRH_cst]; rfl, ?_⟩
  show S.E (b₀.eval κ'' S (X z₀)) = _
  have hsA : ∑ j, ((vecOf k s.n j : ℤ) • I.φ₀ (I.T₀.theta j)) ∈ S.A :=
    S.A.sum_mem fun j _ => S.A.zsmul_mem (I.hthr j).1 _
  rw [he, hv₀, map_add, I.φ₀_combQK, I.hc, map_mul, I.φ₀_radProdK, I.hc, ← hqE,
    ← E_zsum S Finset.univ _ _ (fun j _ => (I.hthr j).1)]
  have e1 : ∑ j, ((vecOf k s.n j : ℚ) : M z₀) * I.φ₀ (I.T₀.theta j) =
      ∑ j, (vecOf k s.n j) • I.φ₀ (I.T₀.theta j) :=
    Finset.sum_congr rfl fun j _ => by rw [zsmul_eq_mul]; push_cast; ring
  rw [e1, S.E_add _ hsA _ hqA]

/-- **A log rewrite with a ledger vector is exact.** -/
theorem RX.act_rwLq {σ : List K} {L : List (LedgerE K)} (hLR : LReal κ'' S σ L) {s : StC K}
    (I : RX (RingHom.id K) κ'' S e₀ s) {b₀ : ExprK K}
    (hdP : b₀.eval κ'' S (X z₀) ∈ S.P) {vb : LvlK K s.n} (h₁ : ActX (RingHom.id K) κ'' S b₀ I.φ₀ vb)
    {N : ℕ} (hN : N ≠ 0) {k m : List ℤ}
    (hpow : vb ^ N = LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad) :
    ActX (RingHom.id K) κ'' S (.log b₀) I.φ₀
      (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n (combA σ L m / (N : K))) := by
  obtain ⟨v₀, rfl, he⟩ := h₁
  obtain ⟨hqA, hqE⟩ := hLR.comb m
  have hp₀ : v₀ ^ N = LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) I.T₀.rad := by
    apply (LvlK.mapRH (RingHom.id K) s.n).injective
    rw [map_pow, hpow, map_mul, I.radProdK_lift, mapRH_cst]; rfl
  refine ⟨combQK (fun j => (vecOf k s.n j : ℚ) / N) I.T₀.theta + LvlK.cst s.n (combA σ L m / (N : K)),
    by rw [map_add, I.combQK_lift, mapRH_cst]; rfl, ?_⟩
  show S.Lg (b₀.eval κ'' S (X z₀)) = _
  have hNL : ((N : ℤ) : M z₀) ≠ 0 := by exact_mod_cast hN
  have hsA : ∑ j, ((vecOf k s.n j : ℤ) • I.φ₀ (I.T₀.theta j)) ∈ S.A :=
    S.A.sum_mem fun j _ => S.A.zsmul_mem (I.hthr j).1 _
  have h1 := Lg_pow S hdP N
  rw [he, ← map_pow, hp₀, map_mul, I.hc, I.φ₀_radProdK, ← hqE,
    ← E_zsum S Finset.univ _ _ (fun j _ => (I.hthr j).1), ← S.E_add _ hqA _ hsA,
    S.Lg_E _ (S.A.add_mem hqA hsA)] at h1
  rw [he, map_add, I.φ₀_combQK, I.hc]
  apply mul_left_cancel₀ hNL
  rw [← zsmul_eq_mul, ← h1, mul_add, Finset.mul_sum, map_div₀, map_natCast]
  have hN' : (N : M z₀) ≠ 0 := by exact_mod_cast hN
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul]; push_cast
    field_simp
  · push_cast; field_simp

/-- **One visit on a realized ledger keeps the exact realization and the zero shifts** (pass 1's
annotations: `genE` with `d = 1` and no log combination, `genL` with shift `0`, no witness). -/
theorem RX.visitL (hC : KC κ'') (hdef : e₀.Defined κ'' S (X z₀))
    {σ : List K} {L : List (LedgerE K)} (hLR : LReal κ'' S σ L) {s s' : StC K} {p : ℕ} {a : AnnC K}
    (I : RX (RingHom.id K) κ'' S e₀ s) (hsh : ∀ h ∈ s.sh, h = 0)
    (hv : visitC σ L (e₀.mapC (RingHom.id K)).subterms s p a = .ok s')
    (hgenE : ∀ d c q m, a = .genE d c q m → d = 1 ∧ ∀ z ∈ c, z = 0)
    (hgenL : ∀ h, a = .genL h → h = 0)
    (hW : ∀ u hh, a ≠ .genW u hh)
    (hreg : IsRegularTowerK s'.T) :
    Nonempty (RX (RingHom.id K) κ'' S e₀ s') ∧ ∀ h ∈ s'.sh, h = 0 := by
  have hι : Function.Injective (RingHom.id K) := id_injective
  have hdn : ∀ {node₀ : ExprK K}, e₀.subterms[p]? = some node₀ → node₀.Defined κ'' S (X z₀) :=
    fun hn₀ => defined_of_mem hdef (List.mem_of_getElem? hn₀)
  have hpush : ∀ {st : StepK K s.n} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} {h : K}, h = 0 →
      ∀ x ∈ (s.push st p h f).sh, x = 0 := by
    intro st f h h0 x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsh x hx
    · rw [List.mem_singleton.mp hx, h0]
  obtain ⟨-, hV⟩ := visitC_ok hW hv
  cases hV with
  | x hn => exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.x hn), hsh⟩
  | cst c hn => exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.cst c hn), hsh⟩
  | add b c vb vc hn hb hc =>
    exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.add b c vb vc hn hb hc), hsh⟩
  | mul b c vb vc hn hb hc =>
    exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.mul b c vb vc hn hb hc), hsh⟩
  | neg b vb hn hb => exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.neg b vb hn hb), hsh⟩
  | inv b vb hn hb h0 => exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.inv b vb hn hb h0), hsh⟩
  | zpow b z vb hn hb h0 =>
    exact ⟨I.visit_plain (σ := σ) (L := L) hι hdef (.zpow b z vb hn hb h0), hsh⟩
  | genL b vb hv0 hh hn hb =>
    have hh0 := hgenL hh rfl
    subst hh0
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    exact ⟨I.visit_genL hι hn₀ (hdn hn₀).2 hv0 hb hreg, hpush rfl⟩
  | genE b vb d c q m hn hb hd _ hq =>
    obtain ⟨rfl, hc⟩ := hgenE d c q m rfl
    have hq' : q = combA σ L m := by rw [shK_zero_k s hc, sub_zero] at hq; exact hq
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    exact ⟨I.visit_genEq hC hLR hn₀ (hdn hn₀).2 hc hq' hb hreg, hpush rfl⟩
  | rwE b vb k m q hn hb _ hvb hq =>
    have hq' : q = combA σ L m := by rw [shK_zero_sh hsh, add_zero] at hq; exact hq
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    exact ⟨⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact I.act_rwEq hLR h₁ hq' hvb)⟩, hsh⟩
  | rwL b vb N k m hn hb hv0 hN _ hpow =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h₁, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    rw [shK_zero_sh hsh, sub_zero]
    exact ⟨⟨I.set p _ (by rw [getD_of_getElem?K hn₀]; exact I.act_rwLq hLR (hdn hn₀).2 h₁ hN hpow)⟩,
      hsh⟩

end Risch.TB.NL
