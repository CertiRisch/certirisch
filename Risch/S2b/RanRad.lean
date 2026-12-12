import Risch.S2b.RadFree
import Risch.S2b.RadWalk
import Risch.S2b.RadKummer
import Risch.S2b.RadSound
import Risch.S2b.ExtendMap
import Risch.S2b.RanRelInt
import Risch.S2b.IntegrateE

/-!
# ADR 0064 N1-S3: the radical route's answers mean what they say

`rad_setup` (the chain shared by both halves, given a regular tower): the ψ-walk over
`R_D = F[σ_D]` (`walk_topR`), C-D16's sibling for the dependent symbols (`towerFreeOfVar_subOtherD`),
the free part read at `κ'` (`otherSubD_read`), TB's `descend` to `ρ₀ : LvlK K' n → L`, each generator
`θ_gⁿ = κ'(w_g)` (N1-S1), and the split identity read by the walk:
`e₀ = Σ_e θ^e·ρ₀(f_e⁰)`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

section ListF

variable {Fd : Type} [Field Fd] {D : Derivation ℤ Fd Fd} {L : Type} [Field L] [Differential L]
  {P : Const.LocalSpec D L}

theorem list_sum_memF : ∀ (l : List Fd), (∀ x ∈ l, x ∈ P.A) →
    l.sum ∈ P.A ∧ F P l.sum = (l.map (F P)).sum
  | [], _ => ⟨P.A.zero_mem, by simp [F_zero]⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := list_sum_memF l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.sum_cons, List.map_cons]
    exact ⟨P.A.add_mem ha h1, by rw [F_add ha h1, h2]⟩

theorem list_prod_memF : ∀ (l : List Fd), (∀ x ∈ l, x ∈ P.A) →
    l.prod ∈ P.A ∧ F P l.prod = (l.map (F P)).prod
  | [], _ => ⟨P.A.one_mem, by simp [F_one]⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := list_prod_memF l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.prod_cons, List.map_cons]
    exact ⟨P.A.mul_mem ha h1, by rw [F_mul ha h1, h2]⟩

end ListF

section Mem

variable (rep : FQRep) (k J : ℕ) (dep : List ℕ)

theorem ι_mem_freeField (c₀ : FQ k) : (cfFQ rep k J).ι c₀ ∈ freeField rep k J dep :=
  Subfield.subset_closure (Or.inl ⟨c₀, rfl⟩)

theorem freeField_le_radRing {y : FQ (k + J)} (hy : y ∈ freeField rep k J dep) :
    y ∈ radRing rep k J dep :=
  Subring.subset_closure (Or.inl hy)

theorem σ_mem_radRing {j : ℕ} (hj : j ∈ dep) : (cfFQ rep k J).σ.getD j 0 ∈ radRing rep k J dep :=
  Subring.subset_closure (Or.inr ⟨j, hj, rfl⟩)

/-- The variables outside the dependent symbols' generate a subfield of the free part. -/
theorem otherSubD_le_freeField :
    FQ.otherSubD (k + J) (dep.map (symVar k)) ≤ freeField rep k J dep := by
  rw [FQ.otherSubD, Subfield.closure_le]
  rintro _ ⟨w, hw, rfl⟩
  by_cases hwk : (w : ℕ) ≤ k
  · have hw' : FQ.fvar (k + J) w = (cfFQ rep k J).ι (FQ.fvar k ⟨w, by omega⟩) :=
      (liftFn_fvar k J ⟨w, by omega⟩).symm
    rw [hw']; exact ι_mem_freeField rep k J dep _
  · obtain ⟨i, hi⟩ : ∃ i, (w : ℕ) = k + 1 + i := ⟨w - (k + 1), by omega⟩
    have hiJ : i < J := by have := w.isLt; omega
    have hid : i ∉ dep := fun hd => hw (List.mem_map.mpr ⟨i, hd, by simp [symVar, hi]⟩)
    have hw' : FQ.fvar (k + J) w = (cfFQ rep k J).σ.getD i 0 := by
      have := symsFQ_getD k J i hiJ
      refine Eq.trans ?_ this.symm
      congr 1; exact Fin.ext hi
    rw [hw']
    exact Subfield.subset_closure (Or.inr ⟨i, hiJ, hid, rfl⟩)

end Mem

section Setup

theorem getD_attach_map {α β : Type*} (l : List α) (f : {x // x ∈ l} → β) (d : β) {i : ℕ}
    (hi : i < l.length) : (l.attach.map f).getD i d = f ⟨l[i], List.getElem_mem hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp


set_option maxHeartbeats 3200000 in
/-- **The radical route's shared chain** (given a regular tower). -/
theorem rad_setup (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false)
    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
    (hrc : rc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (hsc : sc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger rc o.top = true)
    (htf : ∀ j ∈ rc.dep, towerFreeOfVar rep (symVar k j) o.T = true)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit) (hreg : IsRegularTowerK o.T) :
    ∃ (T₀ : TowerK (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))) o.n)
      (ρ₀ : LvlK (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))) o.n →+* L)
      (κ' : FQ (k + nEL e₀) →+* C) (θ : List C)
      (fs₀ : List (LvlK (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))) o.n))
      (w₀ : List (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k)))),
      TowerK.mapF (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))).subtype T₀ = o.T ∧
      IsRegularTowerK T₀ ∧ (∀ a, ρ₀ (T₀.D a) = (ρ₀ a)′) ∧ ρ₀ (LvlK.x o.n) = X ∧
      (∀ c, ρ₀ (LvlK.cst o.n c) = algebraMap C L (κ' c)) ∧
      IntermediateField.adjoin C (Set.range ρ₀) = ⊤ ∧
      sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc =
        fs₀.map (LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))).subtype o.n) ∧
      θ.length = rc.gens.length ∧ w₀.length = rc.gens.length ∧
      (∀ gi < rc.gens.length,
        θ.getD gi 0 ^ (rc.gens.getD gi ⟨[], 0, []⟩).n = κ' (w₀.getD gi 0)) ∧
      LinearIndependent (κ'.comp (freeField rep k (nEL e₀) rc.dep).subtype).fieldRange
        (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>
          (((θ.zip e.1).map fun te => te.1 ^ te.2).prod : C)) ∧
      e₀.eval ((algebraMap C L).comp κ) S X =
        (((boxIdx (rc.gens.map (·.n))).zip fs₀).map fun ef =>
          algebraMap C L (((θ.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2).sum := by
  classical
  set σ := (cfFQ rep k (nEL e₀)).σ with hσ
  set ι := (cfFQ rep k (nEL e₀)).ι with hιdef
  set dep := rc.dep with hdep
  set Dv := dep.map (symVar k) with hDv
  set K' := FQ.otherSubD (k + (nEL e₀)) Dv with hK'
  set ιK := K'.subtype
  obtain ⟨κ', ψ, hκ'ι, hψF, hψL, hψsh, hdiv, hθm, hli⟩ := hyp
  -- N6: the ψ-walk over `R_D`
  have hιR : ∀ c₀, ι c₀ ∈ radRing rep k (nEL e₀) dep := fun c₀ =>
    freeField_le_radRing rep k (nEL e₀) dep (ι_mem_freeField rep k (nEL e₀) dep c₀)
  have hψι : ∀ c₀, ψ ⟨ι c₀, hιR c₀⟩ = κ c₀ := fun c₀ => by
    rw [hψF _ _ (ι_mem_freeField rep k (nEL e₀) dep c₀), hκ'ι]
  obtain ⟨P0, hP0, I, htopA, htopF, hsub⟩ := walk_topR ι (nEL e₀) σ e₀ c o h hW κ hconst S X hX
    (radRing rep k (nEL e₀) dep) ψ hιR hψι (fun ent hent => by
      obtain ⟨ha, hb, hA, hE⟩ := hψL ent hent
      refine ⟨ha, hb, hA, ?_⟩
      rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE) hψsh hdiv hdef
  -- N2′: C-D16's sibling for the dependent symbols
  have htfD : ∀ v ∈ Dv, towerFreeOfVar rep v o.T = true := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact htf j hj
  obtain ⟨T₀, hT₀, -, hcoef⟩ := towerFreeOfVar_subOtherD rep Dv o.T htfD
  have hreg₀ : IsRegularTowerK T₀ := isRegular_descendTo K' T₀ o.T hT₀ hreg
  have hKF : K' ≤ freeField rep k (nEL e₀) dep := otherSubD_le_freeField rep k (nEL e₀) dep
  -- N7: the free part, read at `κ'`
  have hread : ∀ c ∈ K', c ∈ P0.A ∧ F P0 c = algebraMap C L (κ' c) := by
    refine otherSubD_read P0 κ' fun w hw => ?_
    have hwF : FQ.fvar (k + (nEL e₀)) w ∈ freeField rep k (nEL e₀) dep :=
      hKF (Subfield.subset_closure ⟨w, hw, rfl⟩)
    obtain ⟨h1, h2⟩ := hP0 _ (freeField_le_radRing rep k (nEL e₀) dep hwF)
    exact ⟨h1, by rw [h2, hψF _ _ hwF]⟩
  -- N8: TB's `descend`
  have hk : stepKinds (TowerK.mapF ιK T₀) = stepKinds o.T := by rw [hT₀]
  have hwq : ∀ i, (TowerK.mapF ιK T₀).w i = o.T.w i := by intro i; rw [hT₀]
  obtain ⟨ρ₀, hDρ, hxρ, hcρ, hag⟩ := descend ιK (Ttop := o.T) I.P
    ((algebraMap C L).comp (κ'.comp ιK)) (fun c => hconst _) X hX I.hx
    (fun c₀ => by
      obtain ⟨h1, h2⟩ := hread _ c₀.2
      obtain ⟨h3, h4⟩ := I.hc _ h1
      exact ⟨h3, h4.trans h2⟩)
    T₀ o.T (RingHom.id _) hk hwq hreg₀ (fun a => rfl) rfl (fun c => rfl)
    (fun i => ⟨(I.hθ i).1, (I.hθ i).2.1, I.rad_ne_zero i⟩)
  simp only [RingHom.id_apply] at hag
  have hagR : ∀ a, LvlK.mapRH ιK o.n a ∈ I.P.A ∧ F I.P (LvlK.mapRH ιK o.n a) = ρ₀ a := by
    intro a; rw [LvlK.mapRH_coe]; exact hag a
  -- N12: `L` is generated over `C` by `ρ₀`'s image
  have hgenρ : IntermediateField.adjoin C (Set.range ρ₀) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    have hfld : FldC (algebraMap C L).fieldRange X I.P ≤
        (IntermediateField.adjoin C (Set.range ρ₀)).toSubfield := by
      rw [FldC, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
      · exact IntermediateField.algebraMap_mem _ a
      · exact IntermediateField.subset_adjoin C _ ⟨LvlK.x o.n, hxρ⟩
      · refine IntermediateField.subset_adjoin C _ ⟨genTop T₀ i, ?_⟩
        rw [← (hag (genTop T₀ i)).2, genTop_mapF]
    rintro y (rfl | ⟨st, hst, rfl⟩)
    · exact IntermediateField.subset_adjoin C _ ⟨LvlK.x o.n, hxρ⟩
    · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hst
      obtain ⟨w, hw, hwF⟩ := hsub p hp
      rw [← List.getD_eq_getElem _ ExprK.x hp, hw]
      exact hfld hwF
  -- the radical certificate, unpacked
  have hrc' := hrc
  unfold RadCert.check at hrc'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrc'
  obtain ⟨⟨⟨hnodup, hgens⟩, hders⟩, hledR⟩ := hrc'
  choose ha hb hAE using hψL
  have hE' : ∀ ent (he : ent ∈ o.ledger), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)) := by
    intro ent he
    refine ⟨(hAE ent he).1, fun hna => ?_⟩
    have h2 := (hAE ent he).2
    rcases ent with ⟨i, c', b, _ | _⟩ | ⟨i, a⟩
    · exact h2
    · exact absurd rfl (hna i c' b)
    · exact h2
  -- a free factor lies in `K'`
  have hfreeK' : ∀ zs : List ℤ, depFree rep k dep (freeMono σ o.ledger zs) = true →
      freeMono σ o.ledger zs ∈ K' := by
    intro zs hfree
    unfold depFree at hfree
    rw [List.all_eq_true] at hfree
    refine freeOfVar_memOtherD rep Dv fun v hv => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact hfree j hj
  have hwK' : ∀ g ∈ rc.gens, freeMono σ o.ledger g.ns ∈ K' := by
    intro g hg
    have hc := hgens g hg
    unfold RadGen.check at hc
    simp only [Bool.and_eq_true] at hc
    exact hfreeK' _ hc.2
  have hw'K' : ∀ d ∈ rc.ders, freeMono σ o.ledger d.ms ∈ K' := by
    intro d hd
    have hc := hders d hd
    unfold RadDer.check at hc
    simp only [Bool.and_eq_true] at hc
    exact hfreeK' _ hc.2
  -- each generator: `ψ(θ_g)ⁿ = κ'(w_g)` (N1-S1)
  have hgen1 : ∀ g (hg : g ∈ rc.gens), ψ ⟨g.mono σ o.ledger, hθm g hg⟩ ^ g.n =
      κ' (freeMono σ o.ledger g.ns) := by
    intro g hg
    have hwF := hKF (hwK' g hg)
    rw [radGen_sound rep σ o.ledger dep g (hgens g hg) S (radRing rep k (nEL e₀) dep) ψ ha hb hE'
      (hθm g hg) (freeField_le_radRing rep k (nEL e₀) dep hwF), hψF _ _ hwF]
  -- each derived symbol (N1-S1′)
  have hder1 : ∀ d (hd : d ∈ rc.ders),
      ψ ⟨σ.getD d.j 0, σ_mem_radRing rep k (nEL e₀) dep (List.mem_map_of_mem hd)⟩ =
        ((rc.gens.attach.zip d.cs).map fun gc =>
          ψ ⟨gc.1.1.mono σ o.ledger, hθm gc.1.1 gc.1.2⟩ ^ gc.2).prod *
          κ' (freeMono σ o.ledger d.ms) := by
    intro d hd
    have hwF := hKF (hw'K' d hd)
    rw [radDer_sound rep σ o.ledger dep rc.gens d (hders d hd) hgens S (radRing rep k (nEL e₀) dep)
      ψ ha hb hE' hθm (σ_mem_radRing rep k (nEL e₀) dep (List.mem_map_of_mem hd))
      (freeField_le_radRing rep k (nEL e₀) dep hwF), hψF _ _ hwF]
  -- the radicals, aligned with the generators
  set θ' : List C := rc.gens.attach.map (fun g => ψ ⟨g.1.mono σ o.ledger, hθm g.1 g.2⟩) with hθ'def
  set w₀ : List K' := rc.gens.attach.map (fun g => ⟨freeMono σ o.ledger g.1.ns, hwK' g.1 g.2⟩)
    with hw₀def
  -- the readings of the constants of `R_D` and of `F₀`
  have hyread : ∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), LvlK.cst o.n y ∈ I.P.A ∧
      F I.P (LvlK.cst o.n y) = algebraMap C L (ψ ⟨y, hy⟩) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hP0 _ hy
    obtain ⟨h3, h4⟩ := I.hc _ h1
    exact ⟨h3, h4.trans h2⟩
  have hKread : ∀ y ∈ K', LvlK.cst o.n y ∈ I.P.A ∧
      F I.P (LvlK.cst o.n y) = algebraMap C L (κ' y) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hread _ hy
    obtain ⟨h3, h4⟩ := I.hc _ h1
    exact ⟨h3, h4.trans h2⟩
  -- the split, unpacked
  have hsc' := hsc
  unfold SplitCertR.check at hsc'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hsc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlfs, hlhs⟩, hlks⟩, hlhs'⟩, hlks'⟩, hfsfree⟩, hhs⟩, hks⟩, hdside⟩, hhs'⟩,
    hks'⟩, hn0free⟩, hn0ne⟩, hsplit⟩ := hsc'
  -- N10: each `h_g` and `k_j` is read
  have hsideA : ∀ hh : LvlK (FQ (k + nEL e₀)) o.n,
      (∀ c ∈ denCoeffs o.n hh, depFree rep k dep c = true) →
      (∀ c ∈ coeffsF o.n hh, depDenFree rep k dep c = true) → hh ∈ I.P.A := by
    intro hh hden1 hnum1
    have hR : hh ∈ lvlRingS ιK {y | ∃ j ∈ dep, y = σ.getD j 0} o.n := by
      refine lvl_mem_closureS ιK _ o.n hh (fun c hc => ?_) (fun c hc => ?_)
      · have hden := hnum1 c hc
        unfold depDenFree at hden
        rw [List.all_eq_true] at hden
        have h1 := denFreeOfVar_memOtherD rep Dv (m := k + nEL e₀) (x := c) fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
          exact hden j hj
        refine (Subring.closure_le.mpr ?_) h1
        rintro y (hy | ⟨w, rfl⟩)
        · exact Subring.subset_closure (Or.inl ⟨⟨y, hy⟩, rfl⟩)
        · by_cases hw : (w : ℕ) ∈ Dv
          · obtain ⟨j, hj, hjw⟩ := List.mem_map.mp hw
            have hjJ : j < nEL e₀ := by have := w.isLt; simp only [symVar] at hjw; omega
            refine Subring.subset_closure (Or.inr ⟨j, hj, ?_⟩)
            show _ = (symsFQ k (nEL e₀)).getD j 0
            rw [symsFQ_getD k (nEL e₀) j hjJ]
            congr 1; exact Fin.ext (by simp [← hjw, symVar])
          · exact Subring.subset_closure (Or.inl
              ⟨⟨FQ.fvar (k + nEL e₀) w, Subfield.subset_closure ⟨w, hw, rfl⟩⟩, rfl⟩)
      · have hfr := hden1 c hc
        unfold depFree at hfr
        rw [List.all_eq_true] at hfr
        exact ⟨⟨c, freeOfVar_memOtherD rep Dv fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
          exact hfr j hj⟩, rfl⟩
    refine (Subring.closure_le.mpr ?_) hR
    rintro y (⟨a, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · exact (hagR a).1
    · exact (hyread _ (σ_mem_radRing rep k (nEL e₀) dep hj)).1
  have hhA : ∀ hh ∈ sc.hs, hh ∈ I.P.A := fun hh hhm => hsideA hh (hhs hh hhm).1 (hhs hh hhm).2
  have hkA : ∀ hh ∈ sc.ks, hh ∈ I.P.A := fun hh hhm => hsideA hh (hks hh hhm).1 (hks hh hhm).2
  have hhA' : ∀ hh ∈ sc.hs', hh ∈ I.P.A := fun hh hhm => hsideA hh (hhs' hh hhm).1 (hhs' hh hhm).2
  have hkA' : ∀ hh ∈ sc.ks', hh ∈ I.P.A := fun hh hhm => hsideA hh (hks' hh hhm).1 (hks' hh hhm).2
  have hdA : sc.d ∈ I.P.A := hsideA _ hdside.1 hdside.2
  -- the parts, as elements of `F₀`
  have hfs : ∀ f ∈ sc.fs, ∃ f₀ : LvlK K' o.n, LvlK.mapRH ιK o.n f₀ = f := by
    intro f hf
    refine hcoef f fun c hc v hv => ?_
    have hfr := hfsfree f hf c hc
    unfold depFree at hfr
    rw [List.all_eq_true] at hfr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact hfr j hj
  choose f₀ hf₀ using hfs
  set fs₀ : List (LvlK K' o.n) := sc.fs.attach.map (fun f => f₀ f.1 f.2) with hfs₀def
  have hfseq : sc.fs = fs₀.map (LvlK.mapRH ιK o.n) := by
    rw [hfs₀def, List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val sc.fs]
    exact List.map_congr_left fun f _ => (hf₀ f.1 f.2).symm
  -- the monomials, read
  have hzipg : ∀ e : List ℕ, rc.gens.zip e = (rc.gens.attach.zip e).map (fun p => (p.1.1, p.2)) := by
    intro e
    conv_lhs => rw [← List.attach_map_subtype_val rc.gens]
    rw [List.zip_map_left]; rfl
  have hzipθ : ∀ e : List ℕ, θ'.zip e = (rc.gens.attach.zip e).map (fun p =>
      (ψ ⟨p.1.1.mono σ o.ledger, hθm p.1.1 p.1.2⟩, p.2)) := by
    intro e; rw [hθ'def, List.zip_map_left]; rfl
  have hmono : ∀ e : List ℕ,
      ((rc.gens.zip e).map fun ge => LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2).prod ∈ I.P.A ∧
      F I.P (((rc.gens.zip e).map fun ge => LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2).prod) =
        algebraMap C L (((θ'.zip e).map fun te => te.1 ^ te.2).prod) := by
    intro e
    rw [hzipg e, List.map_map]
    have hrd : ∀ x ∈ (rc.gens.attach.zip e).map ((fun ge : RadGen × ℕ =>
        LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2) ∘ fun p => (p.1.1, p.2)), x ∈ I.P.A := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (LocalSpecF.pow_mem (hyread _ (hθm p.1.1 p.1.2)).1 _).1
    obtain ⟨h1, h2⟩ := list_prod_memF _ hrd
    refine ⟨h1, ?_⟩
    rw [h2, hzipθ e, map_list_prod]
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [(LocalSpecF.pow_mem (hyread _ (hθm p.1.1 p.1.2)).1 _).2, (hyread _ (hθm p.1.1 p.1.2)).2,
      map_pow]
  -- the top value
  have hsum1 : ∀ ef ∈ (boxIdx (rc.gens.map (·.n))).zip sc.fs,
      ((rc.gens.zip ef.1).map fun ge => LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2).prod * ef.2 ∈
        I.P.A := by
    intro ef hef
    have hf : ef.2 ∈ sc.fs := (List.of_mem_zip hef).2
    rw [hfseq] at hf
    obtain ⟨f, -, hf'⟩ := List.mem_map.mp hf
    rw [← hf']
    exact I.P.A.mul_mem (hmono _).1 (hagR f).1
  -- every relation combination is read to 0 (N1-S1, N1-S1′)
  have hrels : ∀ hs ks : List (LvlK (FQ (k + nEL e₀)) o.n), (∀ hh ∈ hs, hh ∈ I.P.A) →
      (∀ hh ∈ ks, hh ∈ I.P.A) → rels σ o.ledger rc hs ks ∈ I.P.A ∧
        F I.P (rels σ o.ledger rc hs ks) = 0 := by
    intro hs ks hhA hkA
    have hsum2 : ∀ gh ∈ rc.gens.zip hs,
        (LvlK.cst o.n (gh.1.mono σ o.ledger) ^ gh.1.n - LvlK.cst o.n (freeMono σ o.ledger gh.1.ns)) *
          gh.2 ∈ I.P.A ∧
        F I.P ((LvlK.cst o.n (gh.1.mono σ o.ledger) ^ gh.1.n -
          LvlK.cst o.n (freeMono σ o.ledger gh.1.ns)) * gh.2) = 0 := by
      intro gh hgh
      have hg : gh.1 ∈ rc.gens := (List.of_mem_zip hgh).1
      have hh : gh.2 ∈ hs := (List.of_mem_zip hgh).2
      obtain ⟨hpA, hpF⟩ := LocalSpecF.pow_mem (hyread _ (hθm _ hg)).1 gh.1.n
      have hwr := hKread _ (hwK' _ hg)
      have hdA := I.P.A.sub_mem hpA hwr.1
      refine ⟨I.P.A.mul_mem hdA (hhA _ hh), ?_⟩
      rw [F_mul hdA (hhA _ hh), F_sub hpA hwr.1, hpF, (hyread _ (hθm _ hg)).2, hwr.2, ← map_pow,
        hgen1 gh.1 hg, sub_self, zero_mul]
    have hsum3 : ∀ dk ∈ rc.ders.zip ks,
        (LvlK.cst o.n (σ.getD dk.1.j 0) - ((rc.gens.zip dk.1.cs).map fun ge =>
          LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2).prod *
            LvlK.cst o.n (freeMono σ o.ledger dk.1.ms)) * dk.2 ∈ I.P.A ∧
        F I.P ((LvlK.cst o.n (σ.getD dk.1.j 0) - ((rc.gens.zip dk.1.cs).map fun ge =>
          LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2).prod *
            LvlK.cst o.n (freeMono σ o.ledger dk.1.ms)) * dk.2) = 0 := by
      intro dk hdk
      have hd : dk.1 ∈ rc.ders := (List.of_mem_zip hdk).1
      have hk' : dk.2 ∈ ks := (List.of_mem_zip hdk).2
      have hσr := hyread _ (σ_mem_radRing rep k (nEL e₀) dep (List.mem_map_of_mem hd))
      have hwr := hKread _ (hw'K' _ hd)
      have hmA := I.P.A.mul_mem (hmono dk.1.cs).1 hwr.1
      have hdA := I.P.A.sub_mem hσr.1 hmA
      refine ⟨I.P.A.mul_mem hdA (hkA _ hk'), ?_⟩
      rw [F_mul hdA (hkA _ hk'), F_sub hσr.1 hmA, F_mul (hmono dk.1.cs).1 hwr.1, (hmono dk.1.cs).2,
        hσr.2, hwr.2, hder1 dk.1 hd, hzipθ, map_mul, List.map_map]
      simp only [Function.comp_def, sub_self, zero_mul]
    obtain ⟨hA2, hF2⟩ := list_sum_memF _ (fun x hx => by
      obtain ⟨gh, hgh, rfl⟩ := List.mem_map.mp hx; exact (hsum2 gh hgh).1)
    obtain ⟨hA3, hF3⟩ := list_sum_memF _ (fun x hx => by
      obtain ⟨dk, hdk, rfl⟩ := List.mem_map.mp hx; exact (hsum3 dk hdk).1)
    refine ⟨I.P.A.add_mem hA2 hA3, ?_⟩
    simp only [rels]
    rw [F_add hA2 hA3, hF2, hF3, List.map_map, List.map_map]
    have hz2 := List.sum_eq_zero (l := (rc.gens.zip hs).map (F I.P ∘ fun gh =>
        (LvlK.cst o.n (gh.1.mono σ o.ledger) ^ gh.1.n -
          LvlK.cst o.n (freeMono σ o.ledger gh.1.ns)) * gh.2)) (fun x hx => by
      obtain ⟨gh, hgh, rfl⟩ := List.mem_map.mp hx
      exact (hsum2 gh hgh).2)
    have hz3 := List.sum_eq_zero (l := (rc.ders.zip ks).map (F I.P ∘ fun dk =>
        (LvlK.cst o.n (σ.getD dk.1.j 0) - ((rc.gens.zip dk.1.cs).map fun ge =>
          LvlK.cst o.n (ge.1.mono σ o.ledger) ^ ge.2).prod *
            LvlK.cst o.n (freeMono σ o.ledger dk.1.ms)) * dk.2)) (fun x hx => by
      obtain ⟨dk, hdk, rfl⟩ := List.mem_map.mp hx
      exact (hsum3 dk hdk).2)
    rw [hz2, hz3, add_zero]
  -- F4: `N₀`, read, and nonzero
  obtain ⟨hrA', hrF'⟩ := hrels sc.hs' sc.ks' hhA' hkA'
  have hn0A : sc.n0 σ o.ledger rc ∈ I.P.A := I.P.A.sub_mem hdA hrA'
  have hFd : F I.P sc.d = F I.P (sc.n0 σ o.ledger rc) := by
    have hd' : sc.d = sc.n0 σ o.ledger rc + rels σ o.ledger rc sc.hs' sc.ks' := by
      simp [SplitCertR.n0]
    conv_lhs => rw [hd']
    rw [F_add hn0A hrA', hrF', add_zero]
  obtain ⟨n0₀, hn0₀⟩ : ∃ f₀ : LvlK K' o.n, LvlK.mapRH ιK o.n f₀ = sc.n0 σ o.ledger rc := by
    refine hcoef _ fun c hc v hv => ?_
    have hfr := hn0free c hc
    unfold depFree at hfr
    rw [List.all_eq_true] at hfr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact hfr j hj
  have hρn0 : ρ₀ n0₀ ≠ 0 := by
    refine (map_ne_zero ρ₀).mpr fun h0 => hn0ne ?_
    rw [← hn0₀, h0, map_zero]
  have hFn0 : F I.P (sc.n0 σ o.ledger rc) = ρ₀ n0₀ := by rw [← hn0₀]; exact (hagR n0₀).2
  have htopv0 : ρ₀ n0₀ * e₀.eval ((algebraMap C L).comp κ) S X =
      (((boxIdx (rc.gens.map (·.n))).zip fs₀).map fun ef =>
        algebraMap C L (((θ'.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2).sum := by
    rw [← htopF, ← hFn0, ← hFd, ← F_mul hdA htopA, hsplit]
    obtain ⟨hA1, hF1⟩ := list_sum_memF _ (fun x hx => by
      obtain ⟨ef, hef, rfl⟩ := List.mem_map.mp hx; exact hsum1 ef hef)
    obtain ⟨hrA, hrF⟩ := hrels sc.hs sc.ks hhA hkA
    rw [F_add hA1 hrA, hF1, hrF, add_zero, List.map_map, hfseq, List.zip_map_right, List.map_map]
    congr 1
    refine List.map_congr_left fun ef hef => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [F_mul (hmono _).1 (hagR _).1, (hmono _).2, (hagR _).2]
  -- the parts `f_e / N₀`, as elements of `F₀`
  set ps₀ : List (LvlK K' o.n) := fs₀.map (· / n0₀) with hps₀def
  have hpseq : sc.parts σ o.ledger rc = ps₀.map (LvlK.mapRH ιK o.n) := by
    rw [SplitCertR.parts, hfseq, ← hn0₀, hps₀def]
    simp only [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, map_div₀]
  have htopv : e₀.eval ((algebraMap C L).comp κ) S X =
      (((boxIdx (rc.gens.map (·.n))).zip ps₀).map fun ef =>
        algebraMap C L (((θ'.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2).sum := by
    rw [hps₀def, List.zip_map_right, List.map_map]
    have hterm : ∀ ef : List ℕ × LvlK K' o.n,
        ((fun ef : List ℕ × LvlK K' o.n =>
          algebraMap C L (((θ'.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2) ∘
            Prod.map id (· / n0₀)) ef =
        algebraMap C L (((θ'.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2 * (ρ₀ n0₀)⁻¹ := by
      intro ef
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, div_eq_mul_inv, map_mul,
        map_inv₀, mul_assoc]
    rw [List.map_congr_left fun ef _ => hterm ef, List.sum_map_mul_right, ← htopv0,
      mul_comm (ρ₀ n0₀), mul_assoc, mul_inv_cancel₀ hρn0, mul_one]
  have hθlen : θ'.length = rc.gens.length := by simp [hθ'def]
  refine ⟨T₀, ρ₀, κ', θ', ps₀, w₀, hT₀, hreg₀, hDρ, hxρ, fun c => hcρ c, hgenρ, hpseq, hθlen,
    by simp [hw₀def], fun gi hgi => ?_, ?_, htopv⟩
  · have hgm : rc.gens[gi] ∈ rc.gens := List.getElem_mem hgi
    have := hgen1 _ hgm
    rw [hθ'def, hw₀def, getD_attach_map _ _ _ hgi, getD_attach_map _ _ _ hgi,
      List.getD_eq_getElem _ _ hgi]
    exact this
  · convert hli using 1
    funext e
    rw [hzipθ e.1, List.map_map]
    rfl

end Setup

section Halves

theorem anyConstants_list_sum {M : Type} [Field M] [CharZero M] [Differential M] :
    ∀ l : List M, (∀ x ∈ l, HasElementaryIntegralAnyConstants M x) →
      HasElementaryIntegralAnyConstants M l.sum
  | [], _ => by simpa using anyConstants_zero
  | a :: l, h => by
    rw [List.sum_cons]
    exact anyConstants_add (h a List.mem_cons_self)
      (anyConstants_list_sum l fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem boxIdx_ne_nil : ∀ ns : List ℕ, (∀ n ∈ ns, 0 < n) → boxIdx ns ≠ []
  | ns, h => List.ne_nil_of_mem (zeros_mem_boxIdx ns h)

/-- The parts are `Π n_g ≥ 1` many: a checked certificate has a part. -/
theorem split_parts_ne_nil (rep : FQRep) {k m n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertR m n)
    (hrc : rc.check rep k σ Lg = true) (hsc : sc.check rep k σ Lg rc top = true) :
    sc.parts σ Lg rc ≠ [] := by
  have hsc' := hsc
  unfold SplitCertR.check at hsc'
  simp only [Bool.and_eq_true, beq_iff_eq] at hsc'
  have hl := hsc'.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hrc' := hrc
  unfold RadCert.check at hrc'
  simp only [Bool.and_eq_true, List.all_eq_true] at hrc'
  intro h0
  rw [SplitCertR.parts, List.map_eq_nil_iff] at h0
  rw [h0, List.length_nil] at hl
  refine boxIdx_ne_nil (rc.gens.map (·.n)) (fun n hn => ?_) (List.length_eq_zero_iff.mp hl.symm)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
  have hc := hrc'.1.1.2 g hg
  unfold RadGen.check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have := hc.1.1.1.1.1
  omega

set_option maxHeartbeats 1600000 in
/-- **N1-S3, the `integral` half (C-S7's `ranRel` branch, amended).** -/
theorem radRel_integral_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false)
    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
    (hrc : rc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (hsc : sc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger rc o.top = true)
    (htf : ∀ j ∈ rc.dep, towerFreeOfVar rep (symVar k j) o.T = true)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit)
    (hall : ((sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc).map fun fi => (⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩ :
        Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)).all
      (fun pr => match pr.2 with | .integral .. => true | _ => false) = true) :
    HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X) := by
  classical
  have hint : ∀ f ∈ (sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc), ∃ (ct : TowerIntegralCertK o.T f)
      (hct : checkTowerIntegralK o.T f ct = true),
      rischK₀E (P (k + nEL e₀)) checkTowerS o.T f = .integral ct hct := by
    intro f hf
    have := List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    revert this
    cases rischK₀E (P (k + nEL e₀)) checkTowerS o.T f with
    | integral ct hct => intro _; exact ⟨ct, hct, rfl⟩
    | _ => simp
  have hreg : IsRegularTowerK o.T := by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (split_parts_ne_nil rep _ _ rc o.top sc hrc hsc)
    obtain ⟨ct, hct, hi⟩ := hint f hf
    exact regular_of_integral _ (hP _) _ _ hi
  obtain ⟨T₀, ρ₀, κ', θ, fs₀, w₀, hT₀, hreg₀, hDρ, hxρ, hcρ, -, hfseq, -, -, -, -, htopv⟩ :=
    rad_setup rep e₀ c o h hW rc sc hrc hsc htf κ hconst S X hX hgen hdef hyp hreg
  -- extend `ρ₀` to `o.T`'s level over `FQ(k+J)`, at `κ'`
  have hregM : IsRegularTowerK (TowerK.mapF (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))).subtype T₀) := by rw [hT₀]; exact hreg
  obtain ⟨ψE, hDψ, -, hcψ, hagψ⟩ := extend_mapF (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))).subtype ((algebraMap C L).comp κ')
    (fun c => hconst _) X hX T₀ hregM ρ₀ hDρ hxρ (fun c => hcρ c)
  have hDψ' : ∀ a, ψE (o.T.D a) = (ψE a)′ := by rw [← hT₀]; exact hDψ
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hparts : ∀ f₀ ∈ fs₀, HasElementaryIntegralAnyConstants L (ρ₀ f₀) := by
    intro f₀ hf₀
    have hf : LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (rc.dep.map (symVar k))).subtype o.n f₀ ∈
        (sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc) := by rw [hfseq]; exact List.mem_map_of_mem hf₀
    obtain ⟨ct, hct, -⟩ := hint _ hf
    have := hasElementaryIntegral_of_certK ct hct κ' ψE hDψ' (fun c => hcψ c) hconst
    rw [hagψ] at this
    exact this.anyConstants
  rw [hasElementaryIntegral_iff_anyConstants (constantsAlgClosed_of hconst hC), htopv]
  refine anyConstants_list_sum _ fun x hx => ?_
  obtain ⟨ef, hef, rfl⟩ := List.mem_map.mp hx
  exact anyConstants_const_mul (hconst _) (hparts _ (List.of_mem_zip hef).2)

end Halves

section NECore

theorem radMono_map {C L : Type*} [CommMonoid C] [CommMonoid L] (f : C →* L) (θ : List C)
    (e : List ℕ) : radMono (θ.map f) e = f (radMono θ e) := by
  simp only [radMono, List.zip_map_left, List.map_map, map_list_prod]
  congr 1
  refine List.map_congr_left fun te _ => ?_
  simp

theorem ofFn_getD_eq_map {C L : Type*} [Zero C] [Zero L] (f : C → L) (hf : f 0 = 0) (θ : List C) :
    List.ofFn (fun g : Fin θ.length => f (θ.getD g 0)) = θ.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem zip_eq_map_idxOf {α β : Type*} [BEq α] [LawfulBEq α] (l : List α) (m : List β) (d : β)
    (hnd : l.Nodup) (hlen : l.length = m.length) :
    l.zip m = l.map (fun a => (a, m.getD (l.idxOf a) d)) := by
  apply List.ext_getElem
  · simp [List.length_zip, hlen]
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map]
    have hi : i < l.length := by simpa using h2
    rw [hnd.idxOf_getElem i hi, List.getD_eq_getElem _ _ (by omega)]

set_option maxHeartbeats 3200000 in
/-- **N1-S3's `notElementary` core**, over any subfield `K'` of `FQ m`: the extension `F = F₀(θ)`
inside `L` (`F₀ = LvlK K' n` read by `ρ₀`), the radicals independent over `F₀` (Kolchin, from the
degree clause over `κ'(F)`), N1-S2, and the constant extension `F → L`. -/
theorem rad_ne_core {m n : ℕ} (Pm : RunParamsE (FQ m)) (hP : Pm.SoundE.{0} checkTowerS)
    (K' Fr : Subfield (FQ m)) (hKF : K' ≤ Fr) (T₀ : TowerK K' n) (T : TowerK (FQ m) n)
    (hT₀ : TowerK.mapF K'.subtype T₀ = T) (hreg₀ : IsRegularTowerK T₀)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (κ' : FQ m →+* C) (ρ₀ : LvlK K' n →+* L) (hDρ : ∀ a, ρ₀ (T₀.D a) = (ρ₀ a)′)
    (hcρ : ∀ c, ρ₀ (LvlK.cst n c) = algebraMap C L (κ' c))
    (hgenρ : IntermediateField.adjoin C (Set.range ρ₀) = ⊤)
    (ns : List ℕ) (hns : ∀ n ∈ ns, 2 ≤ n) (θ : List C) (hθl : θ.length = ns.length)
    (w₀ : List K') (hθw : ∀ gi < ns.length, θ.getD gi 0 ^ ns.getD gi 0 = κ' (w₀.getD gi 0))
    (hli : LinearIndependent (κ'.comp Fr.subtype).fieldRange
      (fun e : {e // e ∈ boxIdx ns} => (((θ.zip e.1).map fun te => te.1 ^ te.2).prod : C)))
    (fs₀ : List (LvlK K' n)) (hfl : fs₀.length = (boxIdx ns).length)
    (f₀ : LvlK K' n) (hf₀ : f₀ ∈ fs₀)
    (hno : rischK₀E Pm checkTowerS T (LvlK.mapRH K'.subtype n f₀) = .notElementary) :
    ¬ HasElementaryIntegralAnyConstants L
      (((boxIdx ns).zip fs₀).map fun ef =>
        algebraMap C L (((θ.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2).sum := by
  classical
  let _ : Differential (LvlK K' n) := ⟨T₀.D⟩
  let _ : Algebra (LvlK K' n) L := ρ₀.toAlgebra
  have hρalg : ∀ a, algebraMap (LvlK K' n) L a = ρ₀ a := fun _ => rfl
  have _ : DifferentialAlgebra (LvlK K' n) L := ⟨fun a => (hDρ a).symm⟩
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have _ : CharZero (LvlK K' n) := ⟨fun a b hab => by
    apply Nat.cast_injective (R := L)
    rw [← map_natCast ρ₀, ← map_natCast ρ₀, hab]⟩
  set len := ns.length with hlen
  set sv : Fin len → L := fun g => algebraMap C L (θ.getD g 0) with hsv
  -- the extension `F = F₀(θ)` inside `L`
  set Fe := IntermediateField.adjoin (LvlK K' n) (Set.range sv) with hFe
  have hint : ∀ x ∈ Set.range sv, IsIntegral (LvlK K' n) x := by
    rintro _ ⟨g, rfl⟩
    have hpos : 0 < ns.getD g 0 := by
      have := hns (ns.getD g 0) (by
        rw [List.getD_eq_getElem _ _ (by simpa [hlen] using g.isLt)]; exact List.getElem_mem _)
      omega
    refine ⟨Polynomial.X ^ ns.getD g 0 - Polynomial.C (LvlK.cst n (w₀.getD g 0)),
      Polynomial.monic_X_pow_sub_C _ hpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hsv]
    simp only
    rw [← map_pow, hθw g g.isLt, ← hcρ, ← hρalg, sub_self]
  haveI : Finite (Set.range sv) := Set.finite_range sv
  haveI : FiniteDimensional (LvlK K' n) Fe := IntermediateField.finiteDimensional_adjoin hint
  have hsvF : ∀ g, sv g ∈ Fe := fun g => IntermediateField.subset_adjoin _ _ ⟨g, rfl⟩
  set θF : Fin len → Fe := fun g => ⟨sv g, hsvF g⟩ with hθFdef
  have hθFL : ∀ g, algebraMap Fe L (θF g) = sv g := fun _ => rfl
  have hθF' : ∀ g, (θF g)′ = 0 := by
    intro g
    apply (algebraMap Fe L).injective
    rw [← DifferentialAlgebra.deriv_algebraMap, hθFL, map_zero, hsv]
    exact hconst _
  have hθFn : ∀ g, θF g ^ ns.get g = algebraMap (LvlK K' n) Fe (LvlK.cst n (w₀.getD g 0)) := by
    intro g
    apply (algebraMap Fe L).injective
    rw [map_pow, hθFL, ← IsScalarTower.algebraMap_apply, hρalg, hcρ, hsv, ← map_pow]
    congr 1
    rw [← hθw g g.isLt]
    congr 1
    exact (List.getD_eq_getElem _ _ g.isLt).symm
  -- the monomials, in `L`
  have hmonoL : ∀ e ∈ boxIdx ns,
      algebraMap Fe L (((List.finRange len).map fun g => θF g ^ e.getD g 0).prod) =
        algebraMap C L (((θ.zip e).map fun te => te.1 ^ te.2).prod) := by
    intro e he
    rw [map_list_prod, List.map_map]
    have hel : e.length = len := mem_boxIdx_length he
    have h1 : ((List.finRange len).map ((algebraMap Fe L) ∘ fun g => θF g ^ e.getD g 0)) =
        ((List.finRange len).map fun g => sv g ^ e.getD g 0) := by
      refine List.map_congr_left fun g _ => ?_
      simp only [Function.comp_apply, map_pow, hθFL]
    rw [h1, finRange_mono_eq e sv hel]
    have h2 : List.ofFn sv = θ.map (algebraMap C L) := by
      rw [hsv]
      have := ofFn_getD_eq_map (algebraMap C L) (map_zero _) θ
      rw [← hθl] at *
      convert this using 2
    rw [h2]
    exact radMono_map (algebraMap C L).toMonoidHom θ e
  -- the radicals are independent over `F₀` (Kolchin, from the degree clause)
  set M : Subfield L := ρ₀.fieldRange with hMdef
  have hM : ∀ x ∈ M, x′ ∈ M := by
    rintro _ ⟨a, rfl⟩; exact ⟨T₀.D a, hDρ a⟩
  set Kc : Subfield L := ((algebraMap C L).comp (κ'.comp Fr.subtype)).fieldRange with hKcdef
  have hKc : ∀ x ∈ M, x′ = 0 → x ∈ Kc := by
    rintro _ ⟨a, rfl⟩ h0
    have hD0 : T₀.D a = 0 := ρ₀.injective (by rw [hDρ, h0, map_zero])
    obtain ⟨c, rfl⟩ := hreg₀ a hD0
    exact ⟨⟨c, hKF c.2⟩, by rw [hcρ]; rfl⟩
  set yv : {e // e ∈ boxIdx ns} → L := fun e =>
    algebraMap C L (((θ.zip e.1).map fun te => te.1 ^ te.2).prod) with hyv
  have hy : ∀ e, (yv e)′ = 0 := fun e => hconst _
  have hliK : ∀ c : {e // e ∈ boxIdx ns} → L, (∀ i, c i ∈ Kc) → ∑ i, c i * yv i = 0 →
      ∀ i, c i = 0 := by
    intro c hc hs i
    choose d hd using hc
    have hz := Fintype.linearIndependent_iff.mp hli
      (fun e => (⟨κ' (d e : FQ m), ⟨d e, rfl⟩⟩ : (κ'.comp Fr.subtype).fieldRange)) (by
        apply (algebraMap C L).injective
        rw [map_zero, ← hs, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Subfield.smul_def, smul_eq_mul, map_mul, ← hd e]
        rfl) i
    rw [← hd i]
    have : κ' (d i : FQ m) = 0 := congrArg Subtype.val hz
    simp [this]
  have hkol := linIndep_const_sub M hM Kc hKc yv hy hliK
  have hliF : LinearIndependent (LvlK K' n) (fun e : {e // e ∈ boxIdx ns} =>
      ((List.finRange len).map fun g => θF g ^ e.1.getD g 0).prod) := by
    rw [Fintype.linearIndependent_iff]
    intro c hs i
    have hs' : ∑ e, ρ₀ (c e) * yv e = 0 := by
      have := congrArg (algebraMap Fe L) hs
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hρalg, hmonoL e.1 e.2]
    have := hkol (fun e => ρ₀ (c e)) (fun e => ⟨c e, rfl⟩) hs' i
    exact ρ₀.injective (by rw [this, map_zero])
  -- N1-S2
  set fs : List ℕ → LvlK K' n := fun e => fs₀.getD ((boxIdx ns).idxOf e) 0 with hfsdef
  have hkum := kummer_tower_elem_iff (F₀ := LvlK K' n) (F := Fe) ns hns θF
    (fun g => LvlK.cst n (w₀.getD g 0)) hθFn hθF' hliF fs
  -- the `notElementary` part
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf₀
  have hib : i < (boxIdx ns).length := by omega
  have hfsi : fs (boxIdx ns)[i] = fs₀[i] := by
    simp only [hfsdef]
    rw [(boxIdx_nodup ns).idxOf_getElem i hib, List.getD_eq_getElem _ _ hi]
  have hno₀ := notElem_sub Pm hP K' T₀ T hT₀ fs₀[i] hno
  have hnoF : ¬ HasElementaryIntegralAnyConstants Fe ((boxIdx ns).map (fun e =>
      ((List.finRange len).map fun g => θF g ^ e.getD g 0).prod *
        algebraMap (LvlK K' n) Fe (fs e))).sum := by
    intro hF
    apply hno₀
    rw [← hfsi]
    exact (hkum.mp hF) _ (List.getElem_mem hib)
  -- the constant extension `F → L`
  have hΦ : ∀ x, algebraMap Fe L x′ = (algebraMap Fe L x)′ :=
    fun x => (DifferentialAlgebra.deriv_algebraMap x).symm
  have hgenΦ : IntermediateField.adjoin C (Set.range (algebraMap Fe L)) = ⊤ := by
    rw [eq_top_iff, ← hgenρ]
    refine IntermediateField.adjoin.mono C _ _ ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap (LvlK K' n) Fe a, by rw [← IsScalarTower.algebraMap_apply, hρalg]⟩
  have hfin := not_anyConst_of_constExt hconst hC (algebraMap Fe L) hΦ hgenΦ hnoF
  have hval : (((boxIdx ns).zip fs₀).map fun ef =>
      algebraMap C L (((θ.zip ef.1).map fun te => te.1 ^ te.2).prod) * ρ₀ ef.2).sum =
      algebraMap Fe L ((boxIdx ns).map (fun e =>
        ((List.finRange len).map fun g => θF g ^ e.getD g 0).prod *
          algebraMap (LvlK K' n) Fe (fs e))).sum := by
    rw [map_list_sum, List.map_map, zip_eq_map_idxOf (boxIdx ns) fs₀ 0 (boxIdx_nodup ns) hfl.symm,
      List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply, map_mul]
    rw [hmonoL e he, ← IsScalarTower.algebraMap_apply, hρalg]
  rw [hval]
  exact hfin

end NECore

section NEHalf

set_option maxHeartbeats 1600000 in
/-- **N1-S3, the `notElementary` half (C-S7's `ranRel` branch, amended).** -/
theorem radRel_notElementary_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false)
    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
    (hrc : rc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (hsc : sc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger rc o.top = true)
    (htf : ∀ j ∈ rc.dep, towerFreeOfVar rep (symVar k j) o.T = true)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit)
    (hne : ((sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc).map fun fi => (⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩ :
        Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)).any
      (fun pr => match pr.2 with | .notElementary => true | _ => false) = true) :
    ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X) := by
  classical
  obtain ⟨f, hf, hfno⟩ : ∃ f ∈ (sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc),
      rischK₀E (P (k + nEL e₀)) checkTowerS o.T f = .notElementary := by
    obtain ⟨pr, hpr, hprn⟩ := List.any_eq_true.mp hne
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hpr
    refine ⟨f, hf, ?_⟩
    revert hprn
    cases rischK₀E (P (k + nEL e₀)) checkTowerS o.T f <;> simp
  have hreg : IsRegularTowerK o.T := regular_of_notElem _ (hP _) _ _ hfno
  obtain ⟨T₀, ρ₀, κ', θ, fs₀, w₀, hT₀, hreg₀, hDρ, hxρ, hcρ, hgenρ, hfseq, hθlen, hwlen, hθw, hli,
    htopv⟩ := rad_setup rep e₀ c o h hW rc sc hrc hsc htf κ hconst S X hX hgen hdef hyp hreg
  -- the parts' lengths and orders
  have hsc' := hsc
  unfold SplitCertR.check at hsc'
  simp only [Bool.and_eq_true, beq_iff_eq] at hsc'
  have hlfs : sc.fs.length = (boxIdx (rc.gens.map (·.n))).length := hsc'.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hlps : (sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc).length = (boxIdx (rc.gens.map (·.n))).length := by
    rw [SplitCertR.parts, List.length_map, hlfs]
  have hrc' := hrc
  unfold RadCert.check at hrc'
  simp only [Bool.and_eq_true, List.all_eq_true] at hrc'
  have hns : ∀ n ∈ rc.gens.map (·.n), 2 ≤ n := by
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
    have hc := hrc'.1.1.2 g hg
    unfold RadGen.check at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1
  rw [hfseq] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  rw [htopv]
  refine rad_ne_core (P (k + nEL e₀)) (hP _) _ (freeField rep k (nEL e₀) rc.dep)
    (otherSubD_le_freeField rep k (nEL e₀) rc.dep) T₀ o.T hT₀ hreg₀ hconst hC κ' ρ₀ hDρ hcρ hgenρ
    (rc.gens.map (·.n)) hns θ (by simpa using hθlen) w₀ (fun gi hgi => ?_) hli fs₀
    (by rw [← hlps, hfseq, List.length_map]) f₀ hf₀ hfno
  have hgi' : gi < rc.gens.length := by simpa using hgi
  rw [← hθw gi hgi']
  congr 1
  rw [List.getD_eq_getElem _ _ hgi, List.getElem_map, List.getD_eq_getElem _ _ hgi']

end NEHalf

section Signed

/-- The radical route's choice passes its checks, and its parts are run. -/
theorem radRoute_spec (P : (m : ℕ) → RunParamsE (FQ m)) (rad : RelProp) (pp : PtProp)
    (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k)) (o : RepOutC (FQ k) (FQ (k + nEL e₀))) (rc : RadCert)
    (sc : SplitCertR (k + nEL e₀) o.n)
    (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
    (hr : radRoute P rad pp rep e₀ o = some (rc, sc, parts)) :
    rc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger = true ∧
    sc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger rc o.top = true ∧
    (∀ j ∈ rc.dep, towerFreeOfVar rep (symVar k j) o.T = true) ∧
    parts = (sc.parts (cfFQ rep k (nEL e₀)).σ o.ledger rc).map fun fi =>
      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩ := by
  unfold radRoute at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next rc' sc' hfind =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    have hok := List.find?_some hfind
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, rfl⟩

/-- **N1-S3 (C-S7's `ranRel` branch, amended; signed off 2026-12-11, with `SoundE` for the run
parameters and `HypRad`'s visit argument, N1.1). The radical route is sound for any proposer**: in
every structure where `e₀` is defined, under `HypRad`, the answer is `integral` only if `e₀`'s
integrand has an elementary integral, and `notElementary` (some part not elementary) only if it has
none, new constants allowed. -/
theorem radRoute_sound (rad : RelProp) (pp : PtProp) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (P : (m : ℕ) → RunParamsE (FQ m)) (hP : ∀ m, (P m).SoundE.{0} checkTowerS)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (hW : c.hasW = false)
    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
    (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
    (hr : radRoute P rad pp rep e₀ o = some (rc, sc, parts))
    (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit) :
    (parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true →
      HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)) ∧
    (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
      ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)) := by
  obtain ⟨hrc, hsc, htf, rfl⟩ := radRoute_spec P rad pp rep e₀ o rc sc parts hr
  exact ⟨fun hall => radRel_integral_sound P hP rep e₀ c o h hW rc sc hrc hsc htf κ hconst hC S X
      hX hgen hdef hyp hall,
    fun hne => radRel_notElementary_sound P hP rep e₀ c o h hW rc sc hrc hsc htf κ hconst hC S X
      hX hgen hdef hyp hne⟩

end Signed

end Risch.S2b
