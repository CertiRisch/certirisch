import Risch.S2b.SplitSucc

/-!
# ADR 0064 N1-S4 (R1): the radical proposer's split succeeds and passes the check

`reduceTop_ok`: under `HypRad`'s data and a realization (`rad_setup0`), the mirror's pair for `top`
has a denominator read as nonzero ((F2), `mwalk_top_F`), the evaluation kills the relations
(`radGen_sound`, `radDer_sound`), reads `backW` (`backW_emb`, `F_evalW`) and is injective on
box-reduced polynomials ((F1), `F1_inj`), so `splitFrom_succeeds` applies and `splitFrom_check`
passes.
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b.RadDyn
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

set_option maxHeartbeats 3200000 in
/-- **(R1) The radical proposer's split succeeds and passes the run's check**, under `HypRad`'s data
and a realization. -/
theorem reduceTop_ok (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false) (rc : RadCert)
    (hrc : rc.check rep k (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (htf : ∀ j ∈ rc.dep, towerFreeOfVar canonRep (symVar k j) o.T = true) (hsh : ∀ x ∈ o.sh, x = 0)
    {C L : Type} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hreg : IsRegularTowerK o.T)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit) :
    ∃ sc, reduceTop (n := o.n) k (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms c.visit
      (cfFQ rep k (nEL e₀)).σ o.ledger rc = some sc ∧
      sc.check k (cfFQ rep k (nEL e₀)).σ o.ledger rc o.top = true := by
  classical
  obtain ⟨κ', ψ, hκ'ι, hψF, hψL0, hψsh, hdiv, hθm, hli⟩ := hyp
  obtain ⟨P0, I, T₀, ρ₀, hT₀, hreg₀, hDρ, hcρ, hagR, hyread⟩ := rad_setup0 rep e₀ c o h hW rc.dep htf κ
    hconst S X hX hdef hreg κ' ψ hκ'ι hψF
    (fun ent he => by obtain ⟨ha, hb, hA, hE⟩ := hψL0 ent he; exact ⟨ha, hb, hA, by rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE⟩) hψsh hdiv
  obtain ⟨A, B, hAB, hAw, hBw, hAz, hBz, hB0, htop, hFB⟩ := mwalk_top_F rep e₀ c o h hW rc.dep
    (fun v hv => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; exact htf j hj) hsh κ S X hdef κ' ψ hψF
    (fun ent he => by obtain ⟨ha, hb, hA, hE⟩ := hψL0 ent he; exact ⟨ha, hb, hA, by rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE⟩) P0 I ρ₀ hagR hyread rc.gens.length
  set c' := ρ₀.comp (LvlK.mapRH (eKD k (nEL e₀) rc.dep) o.n) with hc'
  set vals' : ℕ → L := fun i => F I.P (thVals k (nEL e₀) o.ledger rc o.n i) with hvals'
  have hthR : ∀ i, ∃ y, thVals k (nEL e₀) o.ledger rc o.n i = LvlK.cst o.n y ∧
      ∃ hy : y ∈ radRing rep k (nEL e₀) rc.dep, vals' i = algebraMap C L (ψ ⟨y, hy⟩) := by
    intro i
    have key : ∀ y (hy : y ∈ radRing rep k (nEL e₀) rc.dep), thVals k (nEL e₀) o.ledger rc o.n i = LvlK.cst o.n y →
        ∃ y, thVals k (nEL e₀) o.ledger rc o.n i = LvlK.cst o.n y ∧
          ∃ hy : y ∈ radRing rep k (nEL e₀) rc.dep, vals' i = algebraMap C L (ψ ⟨y, hy⟩) :=
      fun y hy he => ⟨y, he, hy, by rw [hvals']; dsimp only; rw [he, (hyread y hy).2]⟩
    by_cases hi : i < rc.dep.length
    · have he : thVals k (nEL e₀) o.ledger rc o.n i = LvlK.cst o.n (fv (symVar k (rc.dep.getD i 0))) := by
        simp only [thVals, hi, ↓reduceIte]
      refine key _ ?_ he
      have hmem : rc.dep.getD i 0 ∈ rc.dep := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      rw [← RadDyn.symsFQ_getD]
      exact σ_mem_radRing rep k (nEL e₀) rc.dep hmem
    · have he : thVals k (nEL e₀) o.ledger rc o.n i = LvlK.cst o.n
          ((rc.gens.getD (i - rc.dep.length) ⟨[], 0, []⟩).mono (symsFQ k (nEL e₀)) o.ledger) := by
        simp only [thVals, hi, ↓reduceIte]
      refine key _ ?_ he
      by_cases hg : i - rc.dep.length < rc.gens.length
      · rw [List.getD_eq_getElem _ _ hg]
        exact hθm _ (List.getElem_mem hg)
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [RadGen.mono, List.zip_nil_right, List.foldr_nil]; exact Subring.one_mem _
  have hv : ∀ i, thVals k (nEL e₀) o.ledger rc o.n i ∈ I.P.A ∧
      F I.P (thVals k (nEL e₀) o.ledger rc o.n i) = vals' i := by
    intro i
    obtain ⟨y, he, hy, -⟩ := hthR i
    exact ⟨by rw [he]; exact (hyread y hy).1, rfl⟩
  have hFe := F_evalW rep k (nEL e₀) o.ledger rc I.P ψ ρ₀ hagR vals' hv
  -- (F2), in the evaluation's form
  have hB0' : evalW c' vals' B ≠ 0 := by
    rw [← (hFe B).2, evalW_TZ _ (fun i hi => thVals_D k (nEL e₀) o.ledger rc o.n i hi) hBz]
    exact hFB
  -- the certificate's facts
  have hrc' := hrc
  simp only [RadCert.check, Bool.and_eq_true, List.all_eq_true] at hrc'
  obtain ⟨⟨⟨-, hgens⟩, hders⟩, -⟩ := hrc'
  have hus : ∀ g ∈ rc.gens, ∀ eu ∈ o.ledger.zip g.us,
      eu.2 = 0 ∨ (eu.1.idx ∈ rc.dep ∧ ∃ i a, eu.1 = .expK i a) := by
    intro g hgm eu heu
    have := hgens g hgm
    simp only [RadGen.check, Bool.and_eq_true, List.all_eq_true] at this
    rcases Bool.or_eq_true_iff.mp (this.1.1.1.2 eu heu) with h0 | h1
    · exact Or.inl (by simpa using h0)
    · right
      rw [Bool.and_eq_true] at h1
      refine ⟨List.contains_iff_mem.mp h1.1, ?_⟩
      revert h1; rcases eu.1 with ⟨i, c, b, ab⟩ | ⟨i, a⟩ <;> intro h1
      · simp at h1
      · exact ⟨i, a, rfl⟩
  -- the `backW` reading
  have hback : ∀ p : WP (k + nEL e₀) (rc.dep.map (symVar k)) o.n,
      WfV ((rc.dep.map (symVar k)).length + rc.gens.length) p →
      evalW c' vals' ((backW o.ledger rc rc.dep p).map fun t => (t.1 ++ List.replicate rc.gens.length 0, t.2)) =
        evalW c' vals' p := by
    intro p hp
    have hk := backW_keys o.ledger rc rc.dep (D := rc.dep.map (symVar k)) (by omega) hp
    have hz : TZ ((backW o.ledger rc rc.dep p).map fun t => (t.1 ++ List.replicate rc.gens.length 0, t.2) :
        WP (k + nEL e₀) (rc.dep.map (symVar k)) o.n) := by
      intro t ht j hj; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      show (u.1 ++ List.replicate rc.gens.length 0).getD j 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hk u hu]; exact hj)]
      simp only [List.getElem?_replicate]; split_ifs <;> rfl
    rw [← (hFe _).2, ← (hFe p).2]
    congr 1
    rw [evalW_TZ _ (fun i hi => thVals_D k (nEL e₀) o.ledger rc o.n i hi) hz,
      ← backW_emb k (nEL e₀) o.ledger rc hus hp]
    unfold wpEmb RDE.emb
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    rw [zip_append_of_length _ _ _ (hk t ht).symm]
  -- the relations vanish at the evaluation
  choose ha hb hAE using hψL0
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
  have hKw : ∀ zs : List ℤ, depFree rep k rc.dep (freeMono (symsFQ k (nEL e₀)) o.ledger zs) = true →
      freeMono (symsFQ k (nEL e₀)) o.ledger zs ∈ freeField rep k (nEL e₀) rc.dep := by
    intro zs hf
    refine otherSubD_le_freeField rep k (nEL e₀) rc.dep (freeOfVar_memOtherD canonRep _ fun v hv => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact List.all_eq_true.mp hf j hj
  have hc'cst : ∀ (zs : List ℤ) (hf : depFree rep k rc.dep (freeMono (symsFQ k (nEL e₀)) o.ledger zs) = true),
      c' (LvlK.cst o.n (kfv (fun {n} x => repCanon x) (rc.dep.map (symVar k))
        (freeMono (symsFQ k (nEL e₀)) o.ledger zs))) =
      algebraMap C L (ψ ⟨_, freeField_le_radRing rep k (nEL e₀) rc.dep (hKw zs hf)⟩) := by
    intro zs hf
    obtain ⟨cc, hcc⟩ := depFree_toKF hf
    rw [hc', RingHom.comp_apply, LvlK.mapRH_cst, hcρ, hψF _ _ (hKw zs hf)]
    congr 2
    exact kfv_of_toKF hcc
  have hvT : ∀ gi (hgi : gi < rc.gens.length), vals' ((rc.dep.map (symVar k)).length + gi) =
      algebraMap C L (ψ ⟨_, hθm _ (List.getElem_mem hgi)⟩) := by
    intro gi hgi
    have he : thVals k (nEL e₀) o.ledger rc o.n ((rc.dep.map (symVar k)).length + gi) =
        LvlK.cst o.n (rc.gens[gi].mono (symsFQ k (nEL e₀)) o.ledger) := by
      simp [thVals, List.getElem?_eq_getElem hgi]
    rw [hvals']; dsimp only; rw [he]; exact (hyread _ (hθm _ (List.getElem_mem hgi))).2
  have hmT : ∀ (g0 : ℕ) (l : List ℕ), g0 + l.length ≤ rc.gens.length →
      monE vals' ((rc.dep.map (symVar k)).length + g0) l =
        (((rc.gens.attach.drop g0).zip l).map fun gc =>
          algebraMap C L (ψ ⟨gc.1.1.mono (symsFQ k (nEL e₀)) o.ledger, hθm gc.1.1 gc.1.2⟩ ^ gc.2)).prod := by
    intro g0 l
    induction l generalizing g0 with
    | nil => intro _; simp [monE]
    | cons a l ih =>
      intro hl
      have hg : g0 < rc.gens.length := by simp at hl; omega
      rw [monE, show (rc.dep.map (symVar k)).length + g0 + 1 = (rc.dep.map (symVar k)).length + (g0 + 1) by omega,
        ih (g0 + 1) (by simp at hl ⊢; omega), hvT g0 hg,
        List.drop_eq_getElem_cons (l := rc.gens.attach) (i := g0) (by simpa using hg)]
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, List.getElem_attach, map_pow]
      rfl
  have hrels : ∀ (hs ks : List (WP (k + nEL e₀) (rc.dep.map (symVar k)) o.n)),
      ((rc.gens.zipIdx.zip hs).map fun gh => (vals' ((rc.dep.map (symVar k)).length + gh.1.2) ^ gh.1.1.n -
        c' (LvlK.cst o.n (kfv (fun {n} x => repCanon x) (rc.dep.map (symVar k))
          (freeMono (symsFQ k (nEL e₀)) o.ledger gh.1.1.ns)))) * evalW c' vals' gh.2).sum +
      ((rc.ders.zipIdx.zip ks).map fun dk => (vals' dk.1.2 -
        c' (LvlK.cst o.n (kfv (fun {n} x => repCanon x) (rc.dep.map (symVar k))
          (freeMono (symsFQ k (nEL e₀)) o.ledger dk.1.1.ms))) *
          monE vals' (rc.dep.map (symVar k)).length
            ((List.range rc.gens.length).map fun g => dk.1.1.cs.getD g 0)) * evalW c' vals' dk.2).sum = 0 := by
    intro hs ks
    rw [List.sum_eq_zero, List.sum_eq_zero, add_zero]
    · intro x hx
      obtain ⟨dk, hdk, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.of_mem_zip hdk).1
      rw [List.getElem_zipIdx] at hje
      rw [← hje]
      simp only [List.length_zipIdx] at hj
      simp only [Nat.zero_add]
      have hdm := List.getElem_mem hj
      have hdc := hders _ hdm
      simp only [RadDer.check, Bool.and_eq_true, beq_iff_eq] at hdc
      have hcsl := hdc.1.1.1
      have hrng : (List.range rc.gens.length).map (fun g => rc.ders[j].cs.getD g 0) = rc.ders[j].cs := by
        apply List.ext_getElem (by simp [hcsl])
        intro i h1 h2; simp [List.getElem?_eq_getElem h2]
      have hjD : j < rc.dep.length := by simp [RadCert.dep]; exact hj
      have hvj : vals' j = algebraMap C L (ψ ⟨_, σ_mem_radRing rep k (nEL e₀) rc.dep
          (show rc.ders[j].j ∈ rc.dep from List.mem_map_of_mem hdm)⟩) := by
        have he : thVals k (nEL e₀) o.ledger rc o.n j =
            LvlK.cst o.n ((cfFQ rep k (nEL e₀)).σ.getD rc.ders[j].j 0) := by
          simp only [thVals, hjD, ↓reduceIte]
          rw [show (cfFQ rep k (nEL e₀)).σ = symsFQ k (nEL e₀) from rfl, RadDyn.symsFQ_getD,
            List.getD_eq_getElem _ _ hjD]
          simp [RadCert.dep]
        rw [hvals']; dsimp only; rw [he]; exact (hyread _ _).2
      have hwR := freeField_le_radRing rep k (nEL e₀) rc.dep (hKw _ hdc.2)
      have hsd := radDer_sound rep (cfFQ rep k (nEL e₀)).σ o.ledger rc.dep rc.gens rc.ders[j] (hders _ hdm)
        hgens S (radRing rep k (nEL e₀) rc.dep) ψ ha hb hE' hθm
        (σ_mem_radRing rep k (nEL e₀) rc.dep (show rc.ders[j].j ∈ rc.dep from List.mem_map_of_mem hdm)) hwR
      rw [hvj, hc'cst _ hdc.2, hrng, show (rc.dep.map (symVar k)).length = (rc.dep.map (symVar k)).length + 0 by rfl,
        hmT 0 _ (by omega), List.drop_zero]
      have hprod : ((rc.gens.attach.zip rc.ders[j].cs).map fun gc =>
          algebraMap C L (ψ ⟨gc.1.1.mono (symsFQ k (nEL e₀)) o.ledger, hθm gc.1.1 gc.1.2⟩ ^ gc.2)).prod =
          algebraMap C L ((rc.gens.attach.zip rc.ders[j].cs).map fun gc =>
            ψ ⟨gc.1.1.mono (symsFQ k (nEL e₀)) o.ledger, hθm gc.1.1 gc.1.2⟩ ^ gc.2).prod := by
        rw [map_list_prod, List.map_map]; rfl
      rw [hprod, ← map_mul, ← map_sub]
      rw [show ψ ⟨_, σ_mem_radRing rep k (nEL e₀) rc.dep (show rc.ders[j].j ∈ rc.dep from List.mem_map_of_mem hdm)⟩ -
          ψ ⟨_, hwR⟩ * _ = 0 from by rw [hsd]; exact sub_eq_zero.mpr (mul_comm _ _)]
      simp
    · intro x hx
      obtain ⟨gh, hgh, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp (List.of_mem_zip hgh).1
      rw [List.getElem_zipIdx] at hie
      rw [← hie]
      simp only [List.length_zipIdx] at hi
      have hgm := List.getElem_mem hi
      have hgc := hgens _ hgm
      simp only [RadGen.check, Bool.and_eq_true] at hgc
      have hwR := freeField_le_radRing rep k (nEL e₀) rc.dep (hKw _ hgc.2)
      have hsg := radGen_sound rep (cfFQ rep k (nEL e₀)).σ o.ledger rc.dep rc.gens[i] (hgens _ hgm) S
        (radRing rep k (nEL e₀) rc.dep) ψ ha hb hE' (hθm _ hgm) hwR
      simp only [Nat.zero_add]
      rw [hvT i hi, hc'cst _ hgc.2, ← map_pow, ← map_sub]
      rw [show ψ ⟨_, hθm _ hgm⟩ ^ rc.gens[i].n - ψ ⟨_, hwR⟩ = 0 from by rw [hsg]; exact sub_self _]
      simp
  -- (F1), in index form
  have hbnd := nodup_boxIdx (rc.gens.map (·.n))
  have hmonoY : ∀ e ∈ boxIdx (rc.gens.map (·.n)), monE vals' (rc.dep.map (symVar k)).length e =
      algebraMap C L (((rc.gens.attach.zip e).map fun ge =>
        ψ ⟨ge.1.1.mono (cfFQ rep k (nEL e₀)).σ o.ledger, hθm ge.1.1 ge.1.2⟩ ^ ge.2).prod) := by
    intro e he
    have hl : e.length = rc.gens.length := by simpa using ((mem_boxIdx _ _).mp he).1
    rw [show (rc.dep.map (symVar k)).length = (rc.dep.map (symVar k)).length + 0 from rfl,
      hmT 0 e (by omega), List.drop_zero, map_list_prod, List.map_map]
    rfl
  have hF1 : ∀ x : List (LvlK ↥(subD (k + nEL e₀) (rc.dep.map (symVar k))) o.n),
      x.length = (boxIdx (rc.gens.map (·.n))).length →
      ∑ j ∈ Finset.range (boxIdx (rc.gens.map (·.n))).length, c' (x.getD j 0) *
        monE vals' (rc.dep.map (symVar k)).length ((boxIdx (rc.gens.map (·.n))).getD j []) = 0 →
      ∀ j < (boxIdx (rc.gens.map (·.n))).length, x.getD j 0 = 0 := by
    intro x _ hsum j hj
    set box := boxIdx (rc.gens.map (·.n)) with hbox
    have hinj := F1_inj (otherSubD_le_freeField rep k (nEL e₀) rc.dep) hconst T₀ hreg₀ ρ₀ hDρ κ' hcρ box _ hli
      (fun e => LvlK.mapRH (eKD k (nEL e₀) rc.dep) o.n (x.getD (box.idxOf e.1) 0)) (by
        rw [← (List.Nodup.getEquiv box hbnd).sum_comp, ← hsum, Finset.sum_range]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [List.Nodup.getEquiv_apply_coe, List.get_eq_getElem]
        rw [List.Nodup.idxOf_getElem hbnd, List.getD_eq_getElem _ _ i.2,
          hmonoY _ (List.getElem_mem i.2)]
        rfl)
      ⟨box[j], List.getElem_mem hj⟩
    simp only [List.Nodup.idxOf_getElem hbnd] at hinj
    exact (LvlK.mapRH (eKD k (nEL e₀) rc.dep) o.n).injective (by rw [hinj, map_zero])
  -- the split succeeds, and passes the check
  obtain ⟨sc, hsc⟩ := splitFrom_succeeds (J := nEL e₀) o.ledger rc (by simp [RadCert.dep])
    (fun g hg => by
      have := hgens g hg
      simp only [RadGen.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
      obtain ⟨⟨⟨⟨⟨h2, -⟩, -⟩, -⟩, -⟩, -⟩ := this; omega)
    (fun g hg => by
      have := hgens g hg; simp only [RadGen.check, Bool.and_eq_true] at this; exact depFree_toKF this.2)
    (fun d hd => by
      have := hders d hd; simp only [RadDer.check, Bool.and_eq_true] at this; exact depFree_toKF this.2)
    hAw hBw c' vals' hrels hback hF1 hB0'
  refine ⟨sc, ?_, splitFrom_check rep o.ledger rc hrc hAw hBw hAz hBz hB0 htop hsc⟩
  have hled : o.ledger = c.ledger := by
    obtain ⟨-, -, -, _, -, -, _, _, -, ho⟩ := repOfC_ok_walk h
    rw [ho]
  rw [← hled] at hAB
  unfold reduceTop
  simp only [Option.bind_eq_bind]
  erw [hAB]
  exact hsc

end Risch.S2b
