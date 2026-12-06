import Risch.GCInt.Coords

/-!
# ADR 0032 stage GI4: GI-S5, steps E–G — descent to ADR 0029's `L(D)` over `ℚ`

* `descent_coeff`: if `Σ_s γ_s ρ_θ(c_s) = 0` at every root `θ ∈ Ck` of `μ`, with the `γ_s`
  `ℚ`-linearly independent, then every `c_s = 0` (the power basis of `ℚ(θ)`, and a polynomial of
  degree `< deg μ` with `deg μ` roots).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

section Descent

variable {Ck : Type*} [Field Ck] [CharZero Ck]

/-- **Descent of a linear relation.** -/
lemma descent_coeff {μ : PQ} (hμ : (tp μ).Monic) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (rts : Finset Ck) (hrts : ∀ θ ∈ rts, (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (hcard : rts.card = (tp μ).natDegree) (c : ι → AdjoinRoot (tp μ))
    (h : ∀ θ (hθ : θ ∈ rts), ∑ s, γ s * AdjoinRoot.lift (algebraMap ℚ Ck) θ (hrts θ hθ) (c s) = 0) :
    ∀ s, c s = 0 := by
  classical
  set pb := AdjoinRoot.powerBasis' hμ
  set q : ι → Fin pb.dim → ℚ := fun s => pb.basis.repr (c s)
  have hc : ∀ s, c s = ∑ k, q s k • AdjoinRoot.root (tp μ) ^ (k : ℕ) := fun s => by
    conv_lhs => rw [← pb.basis.sum_repr (c s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  by_cases hd0 : pb.dim = 0
  · intro s
    rw [hc s]
    exact Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
  -- the polynomial `g = Σ_k (Σ_s γ_s q_sk) Xᵏ`
  set g : Ck[X] := ∑ k : Fin pb.dim, Polynomial.C (∑ s, γ s * (q s k : Ck)) * X ^ (k : ℕ)
  have hg : ∀ θ ∈ rts, g.eval θ = 0 := by
    intro θ hθ
    rw [← h θ hθ]
    simp only [g, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc s, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of]
    simp only [eq_ratCast]
    ring
  have hdeg : g.natDegree < Fintype.card rts := by
    rw [Fintype.card_coe, hcard, ← AdjoinRoot.powerBasis'_dim hμ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := pb.dim - 1) _ _ fun k _ => ?_) ?_
    · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt k.2)
    · show pb.dim - 1 < pb.dim
      omega
  have hg0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero g (f := fun θ : rts => (θ : Ck))
    Subtype.val_injective (fun θ => hg θ θ.2) hdeg
  -- read off the coefficients
  have hqk : ∀ k : Fin pb.dim, ∑ s, γ s * (q s k : Ck) = 0 := by
    intro k
    have := congrArg (Polynomial.coeff · k) hg0
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single k (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at this
    exact this
  have hq0 : ∀ s k, q s k = 0 := by
    intro s k
    have := Fintype.linearIndependent_iff.1 hγ (fun s => q s k) (by
      rw [← hqk k]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.smul_def, mul_comm])
    exact this s
  intro s
  rw [hc s]
  exact Finset.sum_eq_zero fun k _ => by rw [hq0, zero_smul]

/-- **Descent of an order bound.** If at every root `θ` the combination `Σ_s γ_s ρ_θ(f_s)` has no
coefficient below `b`, then no `f_s` has one. -/
lemma descent_order {μ : PQ} (hμ : (tp μ).Monic) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (rts : Finset Ck) (hrts : ∀ θ ∈ rts, (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (hcard : rts.card = (tp μ).natDegree) (f : ι → LaurentSeries (AdjoinRoot (tp μ))) (b : ℤ)
    (h : ∀ θ (hθ : θ ∈ rts) (n : ℤ), n < b →
      (∑ s, HahnSeries.C (γ s) * lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ (hrts θ hθ)) (f s)).coeff n = 0) :
    ∀ s (n : ℤ), n < b → (f s).coeff n = 0 := by
  intro s n hn
  refine descent_coeff hμ γ hγ rts hrts hcard (fun s => (f s).coeff n) (fun θ hθ => ?_) s
  have := h θ hθ n hn
  rw [HahnSeries.coeff_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, lmap_coeff]

end Descent

/-- A height-one prime containing a listed `π` is one of the fibre's places (S8's completeness). -/
lemma fin_listed {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts C B mc) {fw : FibreW} (hfw : checkFibre C B fw = true)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hπ : algebraMap (Polynomial ℚ) (OC C) (tp fw.π) ∈ v.asIdeal) :
    ∃ (i : ℕ) (hi : i < fw.places.length), PlaceIs C fw.places[i] v.asIdeal := by
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_basis B mc hmax fw hfw
  obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ (fibre_nonempty hmax hfw)
  have pc := placeCheck_of ((checkFibre_spec hfw).1 w0 hw0)
  have hirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
  haveI := v.isPrime
  have hlo : v.asIdeal.LiesOver (Ideal.span {tp fw.π}) := by
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le
      (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  obtain ⟨i, hi⟩ := hcomp _ v.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  exact ⟨i, i.2, ε, hε, hi ▸ hv⟩

lemma orderTop_ge_of_coeff {K : Type*} [Field K] {f : LaurentSeries K} {b : ℤ}
    (h : ∀ n : ℤ, n < b → f.coeff n = 0) : (b : WithTop ℤ) ≤ f.orderTop := by
  by_cases hf : f = 0
  · rw [hf, HahnSeries.orderTop_zero]; exact le_top
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  exact WithTop.coe_le_coe.2 (by
    by_contra hlt
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf (h _ (not_le.mp hlt)))

section AtPlace

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **Descent at one witnessed place.** -/
lemma GReal.descent_at_place {D : Curve} [Fact (Irreducible D.toPolyK)] {B' : OrderBasis} {π : PQ}
    {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck D B' π w)
    (ε : FF D →+* LaurentSeries (Kμ w.μ)) (Φ : FF inp.C →+* FF D)
    (P : ∀ θ : Ck, (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 → DPlace Ck L)
    (hP : ∀ θ hθ, (P θ hθ).φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp Φ)
    {ι : Type*} [Fintype ι] (γ : ι → Ck) (hγ : LinearIndependent ℚ γ) (z : ι → FF inp.C) (v : L)
    (hvz : v = ∑ s, algebraMap Ck L (γ s) * R.toFF (z s)) (b : ℤ)
    (hv : ∀ θ hθ (n : ℤ), n < b → ((P θ hθ).φ v).coeff n = 0) :
    ∀ s, (b : WithTop ℤ) ≤ (ε (Φ (z s))).orderTop := by
  classical
  have hμm := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨hnd, hcard⟩ := card_roots_irr (Ck := Ck) pc.μIrr
  set rts := ((tp w.μ).map (algebraMap ℚ Ck)).roots.toFinset
  have hrts : ∀ θ ∈ rts, (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 := fun θ hθ => by
    rw [Multiset.mem_toFinset, mem_roots ((hμm.map _).ne_zero), IsRoot, eval_map] at hθ
    exact hθ
  have hrc : rts.card = (tp w.μ).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard, CPolynomial.natDegree_toPoly]
  have hd := descent_order hμm γ hγ rts hrts hrc (fun s => ε (Φ (z s))) b (fun θ hθ n hn => by
    rw [← hv θ (hrts θ hθ) n hn, hvz, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, (P θ _).φ_C, ← RingHom.comp_apply (P θ _).φ, hP]
    rfl)
  exact fun s => orderTop_ge_of_coeff (hd s)

/-- `dInf`'s finite multiplicities are `0`. -/
lemma dInf_fin_zero {c : GCert} {mD : Mults} (hD : dInf inp.C c = some mD) (k i : ℕ) :
    (mD.fin.getD k []).getD i 0 = 0 := by
  unfold dInf at hD
  split_ifs at hD with hz
  · rw [← Option.some_inj.1 hD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (c.s.fins)[k]? <;> simp
  · dsimp only at hD
    split_ifs at hD
    rw [← Option.some_inj.1 hD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (c.s.fins)[k]? <;> simp

lemma prime_mem_of_list_prod {A : Type*} [CommRing A] {P : Ideal A} (hP : P.IsPrime) :
    ∀ l : List A, l.prod ∈ P → ∃ a ∈ l, a ∈ P := by
  intro l
  induction l with
  | nil => intro h; exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) hP.ne_top
  | cons a l ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hP.mem_or_mem h with ha | hl
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨b, hb, hbP⟩ := ih hl
      exact ⟨b, List.mem_cons_of_mem _ hb, hbP⟩

open IsDedekindDomain in
/-- **Each `z_s` lies in ADR 0029's `L(D∞)` over `ℚ`.** `v = Σ γ_s z_s` with `v′ = r` and
`z_s = num_s / Hπᴺ` (`num_s` integral): unlisted finite places by integrality, listed finite places and
the places over `∞` by descent from `v`'s bounds (steps A, B). -/
theorem GReal.z_mem_LSpace [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    {mD : Mults} (hD : dInf inp.C c = some mD) (hm : checkMults c.s mD = true)
    (Dv : Divisor inp.C) (hDf : ⇑Dv = wdivFun inp.C c.s mD)
    {v : L} (hv : v′ = R.eVal c.B c.hw.r) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (z : ι → FF inp.C) (hvz : v = ∑ s, algebraMap Ck L (γ s) * R.toFF (z s))
    (num : ι → OC inp.C) (N : ℕ)
    (hz : ∀ s, z s = (num s).1 / algebraMap (Polynomial ℚ) (FF inp.C) (Hπ c.s.fins ^ N)) :
    ∀ s, z s ∈ LSpace inp.C Dv := by
  classical
  have hs := checkCurveG_supp hc
  obtain ⟨hB, hBi, hfib, hfi, hπX, -⟩ := checkSupp_spec inp.C hs
  have hmax := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hc1 : ∀ {D : Curve} {B' : OrderBasis} {π : PQ} {w : PlaceW} [Fact (Irreducible (tp w.μ))],
      PlaceCheck D B' π w → ev w.μ w.c ≠ 0 := fun {D B' π w _} pc => by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred (monic_of_checkIrrQZ pc.μIrr), map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  intro s p
  rcases p with v' | w'
  · -- a finite place
    by_cases hl : ∃ fw ∈ c.s.fins, ∃ w ∈ fw.places, PlaceIs inp.C w v'.asIdeal
    · obtain ⟨fw, hfw, w, hw, ε, hε, hvε⟩ := hl
      have pc := placeCheck_of ((checkFibre_spec (hfib fw hfw)).1 w hw)
      have : Fact (Irreducible (tp w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
      -- `D(v) = 0`
      obtain ⟨k, hk, hkf⟩ := List.getElem_of_mem hfw
      obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem (show w ∈ c.s.fins[k].places by rw [hkf]; exact hw)
      have hD0 : Dv (.inl v') = 0 := by
        rw [hDf, wdivFun_inl inp.C hs hm k hk i hi v' (hiw ▸ ⟨ε, hε, hvε⟩), dInf_fin_zero hD]
      show v'.valuation (FF inp.C) (z s) ≤ WithZero.exp (Dv (.inl v'))
      rw [hD0, valuation_le_iff v' hvε (fun a => orderTop_nonneg hε a), neg_zero]
      -- descent from `v`'s pole-freeness at the places `(w, θ)`
      choose P hP using fun θ (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) =>
        R.exists_witnessedPlace ε hε (hc1 pc) pc.e_pos θ hθ
      refine R.descent_at_place pc ε (RingHom.id _) P (fun θ hθ => by rw [hP θ hθ]; rfl) γ hγ z v hvz 0
        (fun θ hθ n hn' => ?_) s
      have hx : NN ((P θ hθ).φ R.x) := by
        rw [← R.toFF_xF, ← RingHom.comp_apply, hP, RingHom.comp_apply, eps_xF_eq hε, map_add,
          lmap_algebraMap, lmap_single]
        refine NN_add (NN_algebraMap _) (Or.inr ?_)
        by_cases h0 : AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ (ev w.μ w.c) = 0
        · rw [h0, HahnSeries.single_eq_zero, HahnSeries.order_zero]
        · rw [HahnSeries.order_single h0]; positivity
      rcases R.NN_v_finite c hc hh hn hv (P θ hθ) hx with h0 | h0
      · rw [h0]; rfl
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · -- unlisted: integrality
      push Not at hl
      have hD0 : Dv (.inl v') = 0 := by
        rw [hDf]; exact wdivFun_inl_zero inp.C v' hl
      show v'.valuation (FF inp.C) (z s) ≤ WithZero.exp (Dv (.inl v'))
      rw [hD0, hz s]
      have hH : v'.intValuation (algebraMap (Polynomial ℚ) (OC inp.C) (Hπ c.s.fins ^ N)) = 1 := by
        rw [HeightOneSpectrum.intValuation_eq_one_iff]
        intro hmem
        rw [map_pow] at hmem
        have h1 := v'.isPrime.mem_of_pow_mem _ hmem
        rw [Hπ, map_list_prod, List.map_map] at h1
        obtain ⟨a, ha, haP⟩ := prime_mem_of_list_prod v'.isPrime _ h1
        obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 ha
        obtain ⟨i, hi, hPl⟩ := fin_listed hmax (hfib fw hfw) v' haP
        exact hl fw hfw _ (List.getElem_mem hi) hPl
      have hHF : algebraMap (Polynomial ℚ) (FF inp.C) (Hπ c.s.fins ^ N) =
          algebraMap (OC inp.C) (FF inp.C) (algebraMap (Polynomial ℚ) (OC inp.C) (Hπ c.s.fins ^ N)) :=
        IsScalarTower.algebraMap_apply _ _ _ _
      rw [map_div₀, hHF, HeightOneSpectrum.valuation_of_algebraMap, hH, div_one]
      exact HeightOneSpectrum.valuation_le_one v' (num s)
  · -- a place over `∞`
    obtain ⟨i, hi, ε, hε, hvε⟩ := inf_listed inp.C hs w'
    have pc : PlaceCheck inp.C.atInf c.Bi pX (c.s.inf.places.get ⟨i, hi⟩) := by
      have := placeCheck_of ((checkFibre_spec hfi).1 _ (List.get_mem _ ⟨i, hi⟩)); rwa [hπX] at this
    have : Fact (Irreducible (tp (c.s.inf.places.get ⟨i, hi⟩).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    have hD0 : Dv (.inr w') = mD.inf.getD i 0 := by
      rw [hDf, wdivFun_inr inp.C hs hm i hi w' ⟨ε, hε, hvε⟩]
    show w'.1.valuation (FF inp.C.atInf) (phiInf inp.C (z s)) ≤ WithZero.exp (Dv (.inr w'))
    rw [hD0, valuation_le_iff w'.1 hvε (fun a => orderTop_nonneg hε a)]
    choose P hP using fun θ (hθ : (tp (c.s.inf.places.get ⟨i, hi⟩).μ).eval₂ (algebraMap ℚ Ck) θ = 0) =>
      R.exists_witnessedPlaceInf ε hε (hc1 pc) pc.e_pos θ hθ
    refine R.descent_at_place pc ε (phiInf inp.C).toRingHom P hP γ hγ z v hvz _
      (fun θ hθ n hn' => ?_) s
    rcases R.v_bound_inf c (checkMaxAt_basis (checkCurveG_max hc)) (checkCurveG_n_pos hc) hh hD hv ⟨i, hi⟩ pc hε θ hθ (P θ hθ) (hP θ hθ) with h0 | h0
    · rw [h0]; rfl
    · have h0' : -(mD.inf.getD i 0) ≤ ((P θ hθ).φ v).order := h0
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

end AtPlace

end Risch.GCInt
