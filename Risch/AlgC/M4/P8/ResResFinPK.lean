import Risch.AlgC.M4.P8.ResAtBC

/-!
# ADR 0062 P8-S1 at finite `Kᵢ`-places

At a `DPlace` `p` over a finite `Kᵢ`-place `v` (via `τ`, index `e`):
- if `v` is listed in `supportPK`, by `bcAt w μₖ π`, the residue is `e·r_w(θ)` at a root `θ` of `τ(μₖ)` (`res_at_bc`),
  its average over `ℚ(τ ρ)` is `τ(e·avg(w, μₖ))` (`avg_step`), and the entry is `m·crd_k(avg(w, μₖ))`;
- otherwise `V(x₀) ≠ 0` (a root of `V` would make `v` lie on a listed `Kᵢ`-fibre, `mem_of_root_K`), so the residue
  and the multiplicity are `0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4 Risch.NumField

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

section Root

variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- **A root of `τ(q)` at the center puts `q(x)` in `v`.** -/
lemma mem_of_root_K (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ} (hpQ : DOverK K R τ p (.inl v) e)
    (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) (q : K[X]) (hq : q ≠ 0)
    (hroot : (q.map τ).eval ((p.φ R.x).coeff 0) = 0) :
    algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) q ∈ v.asIdeal := by
  by_contra hnot
  have hle := HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange K)) v
    (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) q)
  have hnlt := mt (v.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange K)) _).1 hnot
  have h1 : v.valuation (FF (inp.C.baseChange K)) (algebraMap (Risch.GC.K.OC (inp.C.baseChange K))
      (FF (inp.C.baseChange K)) (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) q)) = 1 :=
    le_antisymm hle (not_lt.1 hnlt)
  have hz0 : algebraMap K[X] (FF (inp.C.baseChange K)) q ≠ 0 :=
    (_root_.map_ne_zero_iff _ (Risch.GC.K.algebraMap_injective _)).2 hq
  have hord := hpQ.2 (algebraMap K[X] (FF (inp.C.baseChange K)) q) 0 hz0 (by
    rw [neg_zero, WithZero.exp_zero]
    show v.valuation (FF (inp.C.baseChange K)) _ = 1
    rw [IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (FF (inp.C.baseChange K))]
    exact h1)
  rw [embRK_poly, phi_poly, mul_zero] at hord
  have hc := (Risch.AlgC.M1.coeff_zero_eval₂ τ (p.φ R.x) hx q).2
  rw [eval_map] at hroot
  rw [hroot] at hc
  have hne : q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.x) ≠ 0 := by
    rw [← phi_poly (K := K) R τ p q, ← embRK_poly (K := K) R τ q]
    exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hz0)
  exact hne (HahnSeries.coeff_order_eq_zero.1 (by rw [hord]; exact hc))

end Root

section Main

variable (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (i N : ℕ)
  [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)]

/-- A `Kᵢ`-fibre of `supportPK` for each `Kᵢ`-factor of each ℚ-fibre. -/
lemma supportPK_fin_of {z : Risch.GC.K.FibreWK ℚ W₀} (hz : z ∈ (supportP F S₀ inp N).fins)
    {πj : Poly (NF (resFieldP inp i))} (hπj : πj ∈ b2_facs (F (resFieldP inp i)) (mapP z.π)) :
    ∃ fw ∈ (supportPK F (resFieldP inp i) S₀ inp N).fins, fw.π = πj := by
  rw [supportPK_fins]
  exact ⟨_, List.mem_map.2 ⟨(z, πj), List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨πj, hπj, rfl⟩⟩, rfl⟩, rfl⟩

/-- A `Kᵢ`-fibre whose `π` lies in `v` lists `v` (P7's `listed_P` over `Kᵢ`). -/
lemma listed_PK (hC : ClassP inp.C) {fw : Risch.GC.K.FibreWK (NF (resFieldP inp i)) Unit}
    (hfw : fw ∈ (supportPK F (resFieldP inp i) S₀ inp N).fins)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF (resFieldP inp i)))))
    (hv : algebraMap (NF (resFieldP inp i))[X] (Risch.GC.K.OC (inp.C.baseChange (NF (resFieldP inp i)))) (tp fw.π) ∈
      v.asIdeal) :
    ∃ x ∈ fw.places, Risch.GC.K.PlaceIs (inp.C.baseChange (NF (resFieldP inp i))) x v.asIdeal := by
  have hsK := suppFacts_supportPK F (resFieldP inp i) S₀ inp hC N
  have hn : 1 ≤ (inp.C.baseChange (NF (resFieldP inp i))).n := by have := hC.1.1; change 1 ≤ inp.C.n; omega
  have hf := hsK.fibs _ hfw
  obtain ⟨-, hπirr⟩ := pi_monic_irrK _ hn _ hsK _ hfw
  obtain ⟨P, -, hP, -, hall⟩ := Risch.GC.K.fibre_complete_of_basis _ _ hsK.fin _ hf
  have hmax : (Ideal.span {tp fw.π} : Ideal (NF (resFieldP inp i))[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπirr
  have hle : (Ideal.span {tp fw.π} : Ideal (NF (resFieldP inp i))[X]) ≤ v.asIdeal.under _ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hv
  have hne : v.asIdeal.under (NF (resFieldP inp i))[X] ≠ ⊤ := (Ideal.IsPrime.under _ v.asIdeal).ne_top
  obtain ⟨j, hj⟩ := hall v.asIdeal v.isPrime ⟨hmax.eq_of_le hne hle⟩
  obtain ⟨ε, hε, hval⟩ := hP j
  exact ⟨_, List.get_mem _ _, ε, hε, hj ▸ hval⟩

end Main

section Thm

variable (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (i N : ℕ)
  [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)]

/-- **P8-S1 at finite `Kᵢ`-places.** -/
theorem res_resDivPK_fin (hC : ClassP inp.C) (hd : inp.den ≠ 0) (k : ℕ)
    (hk : k < ((resFactorsP inp).getD i 0).natDegree) (R : AlgReal inp Ck L) (τ : NF (resFieldP inp i) →+* Ck)
    (p : DPlace Ck L) (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF (resFieldP inp i))))) (e : ℕ)
    (hpQ : DOverK (NF (resFieldP inp i)) R τ p (.inl v) e) :
    ∃ a : NF (resFieldP inp i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
      ((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) a k =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F S₀ inp i N).2.1
          ((resDivPK F S₀ inp i N).2.2.getD k default) (.inl v) : ℚ) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S₀ inp hCs hsq hsm N
  have hsK := suppFacts_supportPK F (resFieldP inp i) S₀ inp hC N
  have hmK := resDivPK_checkMults F S₀ inp i N k hk
  rw [resDivPK_s] at hmK ⊢
  have hVm : (tp (hermP inp.C (gP inp)).r.d).Monic := hermV_monic inp.C hC inp.den hd
  have hV0 : (hermP inp.C (gP inp)).r.d ≠ 0 := fun h => hVm.ne_zero (by rw [h, CPolynomial.toPoly_zero])
  -- each ℚ-fibre's `π` is a monic irreducible factor of `V`
  have hzπ : ∀ z ∈ (supportP F S₀ inp N).fins, z.π.leadingCoeff = 1 ∧ Irreducible (tp z.π) ∧
      tp z.π ∣ tp (hermP inp.C (gP inp)).r.d := by
    intro z hz
    obtain ⟨πe, hπe, rfl⟩ := List.mem_map.1 (show z ∈ (factorQ (hermP inp.C (gP inp)).r.d).map
      (fun πe => fibreP F S₀ inp.C πe.1 N) from hz)
    obtain ⟨hlc, hirr, -⟩ := (factorQ_spec _ hV0).2.2 πe hπe
    rw [fibreP_π]
    exact ⟨hlc, hirr, dvd_of_mem_factorQ hV0 (List.mem_map.2 ⟨πe, hπe, rfl⟩)⟩
  have hcastK : Rat.castHom (NF (resFieldP inp i)) = algebraMap ℚ (NF (resFieldP inp i)) := RingHom.ext_rat _ _
  by_cases hl : ∃ a, ∃ ha : a < (supportPK F (resFieldP inp i) S₀ inp N).fins.length, ∃ b,
      ∃ hb : b < ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).places.length,
      Risch.GC.K.PlaceIs (inp.C.baseChange (NF (resFieldP inp i)))
        ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).places[b] v.asIdeal
  · -- listed
    obtain ⟨a, ha, b, hb, hpl⟩ := hl
    rw [Risch.GC.K.wdivFun_inl_of _ hsK hmK a ha b hb v hpl]
    obtain ⟨z, hz, w, hw, μk, hμk, hπa, hpi, hX, hent⟩ := resDivPK_entry_fin F S₀ inp i N k hk a ha b hb
    have hfa := List.getElem_mem ha
    have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hsK.fibs _ hfa)).1 _ (List.getElem_mem hb))
    rw [hX] at pc hpl
    have hn : 1 ≤ (inp.C.baseChange (NF (resFieldP inp i))).n := by have := hCs.1; change 1 ≤ inp.C.n; omega
    obtain ⟨-, hπirr⟩ := pi_monic_irrK _ hn _ hsK _ hfa
    obtain ⟨hzlc, -, hzV⟩ := hzπ z hz
    have hπV : tp ((supportPK F (resFieldP inp i) S₀ inp N).fins[a]).π ∣
        (tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ (NF (resFieldP inp i))) := by
      refine (b2_facs_dvd _ (b2_mapP_ne_zero hzlc) hπa).trans ?_
      rw [ebc_toPoly_mapP, hcastK]; exact Polynomial.map_dvd _ hzV
    have pcQ := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hsF.fibs z hz)).1 w hw)
    have hwm : (tp w.μ).Monic := Risch.GC.K.monic_of_lc pcQ.μlc
    have hne := b2_mapP_ne_zero (K := NF (resFieldP inp i)) pcQ.μlc
    have hμ : tp μk ∣ (tp w.μ).map (algebraMap ℚ (NF (resFieldP inp i))) := by
      have := b2_facs_dvd _ hne hμk; rwa [ebc_toPoly_mapP, hcastK] at this
    obtain ⟨θ, hθ, hθw, hres⟩ := res_at_bc (NF (resFieldP inp i)) hC hd R τ p v hpQ _ _ _ hsK.fin _ hπirr hπV w hwm μk
      hμ pc hpl
    refine ⟨(e : NF (resFieldP inp i)) * avgFinP inp i w μk, ?_, ?_⟩
    · rw [hres]
      exact avg_step (resFieldP inp i) τ μk (b2_facs_lc _ hne hμk) (b2_facs_irr _ hne hμk) θ hθ ⟨_, hwm, hθw⟩ _ e
    · rw [hent, show ((e : ℕ) : NF (resFieldP inp i)) = ((e : ℚ) : NF (resFieldP inp i)) by push_cast; rfl,
        crdK_ratMul]
      ring
  · -- not listed: residue and multiplicity `0`
    push_neg at hl
    have hz : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (supportPK F (resFieldP inp i) S₀ inp N)
        ((resDivPK F S₀ inp i N).2.2.getD k default) (.inl v) = 0 := by
      refine Risch.GC.K.wdivFun_inl_zero _ v fun fw hfw x hx hPx => ?_
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
      exact hl a ha b hb hPx
    refine ⟨0, ?_, ?_⟩
    · obtain ⟨hx, -, -⟩ := center_over_fin_K _ R τ p v hpQ
      obtain ⟨mp, hmp1, hmpo, -⟩ := (res_root_P hC hd R p).1 hx
      rw [map_zero, res_g_fin R hC hd p hx hmp1 hmpo, if_neg, avgOver_zero']
      intro hVα
      obtain ⟨πq, hπq, hroot⟩ := root_factorQ _ hV0 _ hVα
      obtain ⟨πe, hπe, rfl⟩ := List.mem_map.1 hπq
      have hzm : fibreP F S₀ inp.C πe.1 N ∈ (supportP F S₀ inp N).fins :=
        List.mem_map.2 ⟨πe, hπe, rfl⟩
      obtain ⟨hzlc, hzirr, -⟩ := hzπ _ hzm
      rw [fibreP_π] at hzlc hzirr
      -- a `Kᵢ`-factor of `π` vanishes at `x₀`
      have hsqf : Squarefree (tp (mapP (K := NF (resFieldP inp i)) πe.1)) := by
        rw [ebc_toPoly_mapP]; exact (hzirr.separable.map).squarefree
      have hprod := b2_facs_prod (F (resFieldP inp i)) (b2_mapP_ne_zero hzlc) (b2_lc_mapP hzlc) hsqf
      have h0 : ((tp (mapP (K := NF (resFieldP inp i)) πe.1)).map τ).eval ((p.φ R.x).coeff 0) = 0 := by
        rw [ebc_toPoly_mapP, Polynomial.map_map, RingHom.ext_rat (τ.comp (Rat.castHom _)) (algebraMap ℚ Ck)]
        exact hroot
      rw [hprod, Polynomial.map_list_prod, Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.map_map,
        List.map_map] at h0
      obtain ⟨πj, hπj, h0⟩ := List.mem_map.1 h0
      obtain ⟨fw, hfw, hfwπ⟩ := supportPK_fin_of F S₀ i N (z := fibreP F S₀ inp.C πe.1 N) hzm
        (by rw [fibreP_π]; exact hπj)
      have hπjirr := b2_facs_irr _ (b2_mapP_ne_zero hzlc) hπj
      have hmem := mem_of_root_K _ R τ p v hpQ hx (tp πj) hπjirr.ne_zero h0
      rw [← hfwπ] at hmem
      obtain ⟨x, hx', hPx⟩ := listed_PK F S₀ i N hC hfw v hmem
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx'
      exact hl a ha b hb hPx
    · rw [hz, Int.cast_zero, mul_zero, show (0 : NF (resFieldP inp i)) = ((0 : ℚ) : NF (resFieldP inp i)) * 0 by simp,
        crdK_ratMul, zero_mul, mul_zero]

end Thm

end Risch.AlgC.M4.P8
