import Risch.S2b.RadHyp

/-!
# ADR 0064 N1-S4: the radical route's realization without a split

`rad_setup0` is `rad_setup`'s first half (no split certificate, no generation hypothesis): the free
tower `T₀`, its differential realization `ρ₀`, and the walk's reading `F I.P`, which reads the free
tower through `ρ₀` and `R_D`'s constants through `ψ`. The split's success (N1-S4's (R1)) is argued
through it.
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

set_option maxHeartbeats 1600000 in
/-- **The radical route's realization, without a split** (`rad_setup`'s first half, for completeness):
the free tower `T₀`, its realization `ρ₀`, and the walk's reading `F I.P`, which reads the free tower
through `ρ₀` and `R_D`'s constants through `ψ`. -/
theorem rad_setup0 (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false) (dep : List ℕ)
    (htf : ∀ j ∈ dep, towerFreeOfVar canonRep (symVar k j) o.T = true)
    {C L : Type} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hreg : IsRegularTowerK o.T)
    (κ' : FQ (k + nEL e₀) →+* C) (ψ : radRing rep k (nEL e₀) dep →+* C)
    (hκ'ι : ∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀)
    (hψF : ∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), y ∈ freeField rep k (nEL e₀) dep → ψ ⟨y, hy⟩ = κ' y)
    (hψL : ∀ ent ∈ o.ledger, ∃ (ha : ent.a (cfFQ rep k (nEL e₀)).σ ∈ radRing rep k (nEL e₀) dep)
        (hb : ent.b (cfFQ rep k (nEL e₀)).σ ∈ radRing rep k (nEL e₀) dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (hψsh : ∀ y ∈ o.sh, ∃ hy : y ∈ radRing rep k (nEL e₀) dep, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A)
    (hdiv : ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A) :
    ∃ (P0 : Const.LocalSpec (0 : Derivation ℤ (FQ (k + nEL e₀)) (FQ (k + nEL e₀))) L)
      (I : SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩)
      (T₀ : TowerK (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))) o.n)
      (ρ₀ : LvlK (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))) o.n →+* L),
      TowerK.mapF (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype T₀ = o.T ∧
      IsRegularTowerK T₀ ∧ (∀ a, ρ₀ (T₀.D a) = (ρ₀ a)′) ∧
      (∀ c, ρ₀ (LvlK.cst o.n c) = algebraMap C L (κ' c)) ∧
      (∀ a, LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype o.n a ∈ I.P.A ∧
        F I.P (LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype o.n a) = ρ₀ a) ∧
      (∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), LvlK.cst o.n y ∈ I.P.A ∧
        F I.P (LvlK.cst o.n y) = algebraMap C L (ψ ⟨y, hy⟩)) := by
  classical
  set σ := (cfFQ rep k (nEL e₀)).σ with hσ
  set ι := (cfFQ rep k (nEL e₀)).ι with hιdef
  set Dv := dep.map (symVar k) with hDv
  set K' := FQ.otherSubD (k + (nEL e₀)) Dv with hK'
  set ιK := K'.subtype
  have hιR : ∀ c₀, ι c₀ ∈ radRing rep k (nEL e₀) dep := fun c₀ =>
    freeField_le_radRing rep k (nEL e₀) dep (ι_mem_freeField rep k (nEL e₀) dep c₀)
  have hψι : ∀ c₀, ψ ⟨ι c₀, hιR c₀⟩ = κ c₀ := fun c₀ => by
    rw [hψF _ _ (ι_mem_freeField rep k (nEL e₀) dep c₀), hκ'ι]
  obtain ⟨P0, hP0, I, -, -, -⟩ := walk_topR ι (nEL e₀) σ e₀ c o h hW κ hconst S X hX
    (radRing rep k (nEL e₀) dep) ψ hιR hψι (fun ent hent => by
      obtain ⟨ha, hb, hA, hE⟩ := hψL ent hent
      refine ⟨ha, hb, hA, ?_⟩
      rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE) hψsh hdiv hdef
  have htfD : ∀ v ∈ Dv, towerFreeOfVar canonRep v o.T = true := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact htf j hj
  obtain ⟨T₀, hT₀, -, -⟩ := towerFreeOfVar_subOtherD canonRep Dv o.T htfD
  have hreg₀ : IsRegularTowerK T₀ := isRegular_descendTo K' T₀ o.T hT₀ hreg
  have hKF : K' ≤ freeField rep k (nEL e₀) dep := otherSubD_le_freeField rep k (nEL e₀) dep
  have hread : ∀ c ∈ K', c ∈ P0.A ∧ F P0 c = algebraMap C L (κ' c) := by
    refine otherSubD_read P0 κ' fun w hw => ?_
    have hwF : FQ.fvar (k + (nEL e₀)) w ∈ freeField rep k (nEL e₀) dep :=
      hKF (Subfield.subset_closure ⟨w, hw, rfl⟩)
    obtain ⟨h1, h2⟩ := hP0 _ (freeField_le_radRing rep k (nEL e₀) dep hwF)
    exact ⟨h1, by rw [h2, hψF _ _ hwF]⟩
  have hk : stepKinds (TowerK.mapF ιK T₀) = stepKinds o.T := by rw [hT₀]
  have hwq : ∀ i, (TowerK.mapF ιK T₀).w i = o.T.w i := by intro i; rw [hT₀]
  obtain ⟨ρ₀, hDρ, -, hcρ, hag⟩ := descend ιK (Ttop := o.T) I.P
    ((algebraMap C L).comp (κ'.comp ιK)) (fun c => hconst _) X hX I.hx
    (fun c₀ => by
      obtain ⟨h1, h2⟩ := hread _ c₀.2
      obtain ⟨h3, h4⟩ := I.hc _ h1
      exact ⟨h3, h4.trans h2⟩)
    T₀ o.T (RingHom.id _) hk hwq hreg₀ (fun a => rfl) rfl (fun c => rfl)
    (fun i => ⟨(I.hθ i).1, (I.hθ i).2.1, I.rad_ne_zero i⟩)
  simp only [RingHom.id_apply] at hag
  refine ⟨P0, I, T₀, ρ₀, hT₀, hreg₀, hDρ, fun c => ?_, fun a => ?_, fun y hy => ?_⟩
  · rw [hcρ]; rfl
  · rw [LvlK.mapRH_coe]; exact hag a
  · obtain ⟨h1, h2⟩ := hP0 _ hy
    obtain ⟨h3, h4⟩ := I.hc _ h1
    exact ⟨h3, h4.trans h2⟩

end Risch.S2b
