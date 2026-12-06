import Risch.AlgC.M3.ResDivNF3Res
import Risch.AlgC.M3.ResDivDeg3

/-!
# ADR 0060 stage S3: M3-K1 `degWK_resDivNFU3` and `resDivNF_spec3` (M2-S19K on K1 over the joined list)

The finite part is milestone 2's (`sigma_fibre_traces_of`). At infinity (cyclic-specific): the
`Kᵢ`-places over the place of `q` carry `Tr(r_q mod μₖ)`, whose sum over the factors `μₖ` maps to
`Σ_{q(θ) = 0} β(θ)` (`sum_trK_facs`), and `Σ_q Σ_{q(θ)=0} β(θ) = Σ_{θᵍ=ℓ} β(θ) = g·β₀ = 0`
(`sum_roots_infFactors3`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

namespace Risch.AlgC.M3

local notation "tp" => CPolynomial.toPoly

/-- **`Σ_q Σ_{q(θ) = 0} β(θ) = 0`** over `ℚ̄` (no rationality needed). -/
lemma sum_roots_infFactors3 {inp : AlgInput} (hk : kumSqf inp.C = true) :
    ((infFactors3 (infData3 inp.C)).map fun q => (((tp q).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.map
      fun θ => cval θ (ofList (betaInf3 inp))).sum).sum = 0 := by
  classical
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts hk
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hDg : (infData3 inp.C).g = Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDℓ : (infData3 inp.C).ℓ = T'.leadingCoeff := by rw [hD3]
  obtain ⟨hfac, -, hprod⟩ := infFactors3_facts hk
  have hg1 : 1 ≤ Nat.gcd inp.C.n T'.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  let Ck := AlgebraicClosure ℚ
  let f : Ck → Ck := fun θ => cval θ (ofList (betaInf3 inp))
  show ((infFactors3 (infData3 inp.C)).map fun q => (((tp q).map (algebraMap ℚ Ck)).roots.map f).sum).sum = 0
  -- the roots of `Π q = Yᵍ − ℓ`
  have hmap : ((infFactors3 (infData3 inp.C)).map fun q => (((tp q).map (algebraMap ℚ Ck)).roots.map f).sum) =
      (((infFactors3 (infData3 inp.C)).map tp).map (Polynomial.map (algebraMap ℚ Ck))).map
        fun p => (p.roots.map f).sum := by
    rw [List.map_map, List.map_map]; rfl
  rw [hmap, ← sum_roots_list_prod f _ (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      exact Polynomial.map_ne_zero (hfac q hq).2.1.ne_zero),
    ← Polynomial.map_list_prod, hprod, hDg, hDℓ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  -- `nthRoots g ℓ = {ζⁱ u₀}`
  haveI : NeZero ((Nat.gcd inp.C.n T'.natDegree : ℕ) : Ck) :=
    ⟨by exact_mod_cast (show Nat.gcd inp.C.n T'.natDegree ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd inp.C.n T'.natDegree)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Ck T'.leadingCoeff) (by omega : 0 < Nat.gcd inp.C.n T'.natDegree)
  have hroots := hζ.nthRoots_eq hu₀
  rw [nthRoots] at hroots
  rw [hroots, Multiset.map_map]
  have hlen : (betaInf3 inp).length = Nat.gcd inp.C.n T'.natDegree := by
    rw [betaInf3_eq hT', List.length_map, List.length_range]
  have hsum := sum_evalU (Ck := Ck) _ hg1 hζ u₀ (betaInf3 inp)
  have hβ0 : sget (betaInf3 inp) 0 = 0 := by
    rw [betaInf3_eq hT']
    simp [sget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg1]
  rw [hβ0, map_zero, mul_zero] at hsum
  rw [← hsum, Finset.sum_eq_multiset_sum, Finset.range_val]
  congr 1
  exact Multiset.map_congr rfl fun i _ => (evalU_eq_cval _ _ hlen _).symm

/-- **The traces at the places over the place of `q`.** -/
lemma infK_trace_factor {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {inp : AlgInput}
    (hk : kumSqf inp.C = true) (Fs : FactorSystem K) (σ : K →+* AlgebraicClosure ℚ) {q : PQ}
    (hq : q ∈ infFactors3 (infData3 inp.C)) :
    σ (((b2_facs Fs (mapP (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C)) q).μ)).map fun μk =>
        trK μk (nred μk (mapP (evK q pX (ofList (betaInf3 inp)))))).sum) =
      (((tp q).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.map
        fun θ => cval θ (ofList (betaInf3 inp))).sum := by
  classical
  obtain ⟨hn2, hDn, -, heg, -⟩ := inf3_ctx hk
  have hg1 : 0 < (infData3 inp.C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  obtain ⟨hqlc, hqirr, hqK⟩ := (infFactors3_facts hk).1 q hq
  have hqm : (tp q).Monic := monic_of_lc hqlc
  obtain ⟨μ, B, rg, heq, hμlc, hμirr, hμd, h0, hrg⟩ := infWq3_spec (C := inp.C) (infN3 (infData3 inp.C)) q hqlc hqirr hqK hDn hg1
  have hμeq : (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C)) q).μ = μ := by rw [heq]; rfl
  rw [hμeq, sum_trK_facs Fs σ hμlc hμirr]
  have hroot : ∀ θ ∈ ((tp q).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots,
      (tp (evK q pX (ofList (betaInf3 inp)))).eval₂ (algebraMap ℚ _) θ = cval θ (ofList (betaInf3 inp)) := by
    intro θ hθ
    have hθ' : (tp q).eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) θ = 0 := by
      rw [mem_roots', IsRoot, eval_map] at hθ; exact hθ.2
    have := eval_evK hqm hθ' pX (ofList (betaInf3 inp))
    simp only [evθ, M1.toPoly_pX, eval₂_X, eval_map] at this
    exact this
  rcases hrg with ⟨hμX, -⟩ | ⟨hev, -, -⟩
  · -- `μ = x`: one root `0`; `q = x − ρ`, `r` a constant
    have hq1 : q.natDegree = 1 := by rw [← hμd, hμX]; exact pX_natDegree
    have hq1' : (tp q).natDegree = 1 := by rw [← CPolynomial.natDegree_toPoly]; exact hq1
    obtain ⟨c, hc⟩ : ∃ c, c = (tp q).coeff 0 := ⟨_, rfl⟩
    have hqX : tp q = X - Polynomial.C (-c) := by
      rw [map_neg, sub_neg_eq_add, hc]
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1'.le]
      rw [show (tp q).coeff 1 = 1 by rw [← hq1']; exact hqm.leadingCoeff, Polynomial.C_1, one_mul]
    rw [hμX, M1.toPoly_pX, Polynomial.map_X, roots_X, hqX, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_singleton, Multiset.sum_singleton]
    have hr0 : (tp (evK q pX (ofList (betaInf3 inp)))).natDegree = 0 := by
      unfold M1.evK
      rw [toPoly_nred_monic hqlc]
      have := Polynomial.natDegree_modByMonic_lt (tp (((List.range ((ofList (betaInf3 inp)).natDegree + 1)).map
        fun i => pC ((ofList (betaInf3 inp)).coeff i) * pX ^ i).sum)) hqm (by
          intro h1; rw [h1, natDegree_one] at hq1'; omega)
      omega
    have hρ : algebraMap ℚ (AlgebraicClosure ℚ) (-c) ∈ ((tp q).map (algebraMap ℚ _)).roots := by
      rw [hqX, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, roots_X_sub_C]; exact Multiset.mem_singleton_self _
    rw [← hroot _ hρ, Polynomial.eq_C_of_natDegree_eq_zero hr0, eval₂_C, eval₂_C]
  · -- `μ = q`
    have hμq : tp μ = tp q := by
      have hdvd : tp μ ∣ tp q := by
        have h1 : Polynomial.aeval (AdjoinRoot.root (tp μ)) (tp q) = 0 := by
          rw [← h0, hev, ev_apply, M1.toPoly_pX, AdjoinRoot.mk_X]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h1
        exact h1
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_of_lc hμlc) hqm hdvd
        (by rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly, hμd])).symm
    rw [hμq]
    exact congrArg Multiset.sum (Multiset.map_congr rfl hroot)

/-- The degree of the `Kᵢ`-fibre at infinity, by ℚ-place (`inner_deg` at infinity). -/
lemma inner_deg_inf {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W W₀ : Type}
    [Inhabited W] (S : IrrCertSystem K W) (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ)
    (rs : List PQ) (hms : ms.length = z.places.length) (hrs : rs.length = z.places.length) (πj : Poly K)
    (g : K → ℤ) :
    ((((b2_H S Fs (z, ms) πj).map Prod.fst).zip ((avgInfK Fs z rs πj).map g)).map fun wk =>
        wk.2 * (wk.1.μ.natDegree : ℤ)).sum =
      ((z.places.zip rs).map fun p =>
        (((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.π p.1.α μk = πj)).map
          fun μk => g (trK μk (nred μk (mapP p.2)) / (μk.natDegree : K)) * (μk.natDegree : ℤ)).sum).sum := by
  set L := z.places.zip (ms.zip rs) with hL
  have h1 : z.places.zip ms = L.map fun x => (x.1, x.2.1) := by
    apply List.ext_getElem
    · simp [hL, hms, hrs]
    · intro n _ _; simp [hL]
  have h2 : z.places.zip rs = L.map fun x => (x.1, x.2.2) := by
    apply List.ext_getElem
    · simp [hL, hms, hrs]
    · intro n _ _; simp [hL]
  unfold b2_H avgInfK
  simp only []
  rw [h1, h2, List.flatMap_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  simp only [List.map_map]
  rw [zip_flatMap_map, List.map_flatMap, lsum_flatMap]
  simp only [List.map_map, Function.comp_def]
  rfl

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]

/-- The ℚ-fibre at infinity of `resDivOf3`, as `(place, r_q)` pairs. -/
lemma infZip3 : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.zip (infResPolys3 inp) =
    (infFactors3 (infData3 inp.C)).map fun q =>
      (Risch.GC.K.PlaceW.toK (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C)) q), evK q pX (ofList (betaInf3 inp))) := by
  show ((infFactors3 (infData3 inp.C)).map (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C))) |>.map Risch.GC.K.PlaceW.toK).zip
    ((infFactors3 (infData3 inp.C)).map fun q => evK q pX (ofList (betaInf3 inp))) = _
  rw [List.map_map, List.zip_map']
  rfl

/-- **`degWK` at infinity is `0`** (cyclic-specific: the traces sum to `g·β₀ = 0`). -/
theorem degInf_resDivNFU3' (hS : S2K inp) (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    (((resDivNFU3' F inp i).2.1.inf.places.zip ((resDivNFU3' F inp i).2.2.getD k default).inf).map fun wk =>
      wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0 := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true := by
    rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  have hlen : (resDivOf3 F inp).2.2.inf.length = (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length := by
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
  have hπ : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π = pX := hs.piInf
  have hrs : (infResPolys3 inp).length = (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length := by
    have := congrArg List.length (infZip3 F inp)
    rw [List.length_zip, List.length_map] at this
    unfold infResPolys3; rw [List.length_map]
    show (infFactors3 (infData3 inp.C)).length =
      ((infFactors3 (infData3 inp.C)).map (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C))) |>.map Risch.GC.K.PlaceW.toK).length
    rw [List.length_map, List.length_map]
  let σ : NF (resField3 inp i) →+* AlgebraicClosure ℚ :=
    (IsAlgClosed.lift (R := ℚ) (S := NF (resField3 inp i)) (M := AlgebraicClosure ℚ)).toRingHom
  rw [resDivNFU3'_inf, resDivNFU3'_inf_mults F inp i k hk]
  dsimp only
  rw [inner_deg_inf _ _ _ _ _ hlen hrs]
  -- every factor lies over `pXK`
  have hfilt : ∀ p ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.zip (infResPolys3 inp),
      ((b2_facs (F (resField3 inp i)) (mapP p.1.μ)).filter fun μk =>
        decide (b2_piOf (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π p.1.α μk = pXK)) =
        b2_facs (F (resField3 inp i)) (mapP p.1.μ) := by
    intro p hp
    refine List.filter_eq_self.2 fun μk hμk => ?_
    have hwc := (Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.of_mem_zip hp).1
    have h1 := (b2_piOf_facts (F (resField3 inp i)) hwc hμk).1
    rw [hπ, b2_facs_pX, List.mem_singleton] at h1
    rw [hπ]; simpa using h1
  -- the summands, in `ℚ`
  have hterm : ∀ p ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.zip (infResPolys3 inp),
      ∀ μk ∈ b2_facs (F (resField3 inp i)) (mapP p.1.μ),
      (((((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i)
        (trK μk (nred μk (mapP p.2)) / (μk.natDegree : NF (resField3 inp i))) k).num * (μk.natDegree : ℤ) : ℤ) : ℚ) =
      ((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) (trK μk (nred μk (mapP p.2))) k := by
    intro p hp μk hμk
    have hwc := (Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.of_mem_zip hp).1
    have pc := Risch.GC.K.placeCheck_of hwc
    have hne := b2_mapP_ne_zero (K := NF (resField3 inp i)) pc.μlc
    have hmem : trK μk (nred μk (mapP p.2)) / (μk.natDegree : NF (resField3 inp i)) ∈
        avgInfK (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf (infResPolys3 inp) pXK := by
      unfold avgInfK
      refine List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨μk, ?_, rfl⟩⟩
      rw [hfilt p hp]; exact hμk
    have hdvd := resDivNFU3'_den_dvd_inf F inp i hmem hk
    set q := crdK (resField3 inp i) (trK μk (nred μk (mapP p.2)) / (μk.natDegree : NF (resField3 inp i))) k with hq
    have hden : (((resDivNFU3' F inp i).1 : ℚ) * q).den = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num,
        show (c : ℚ) * (q.num : ℚ) = ((c * q.num : ℤ) : ℚ) by push_cast; ring]
      exact Rat.den_intCast _
    have hirr := b2_facs_irr (F (resField3 inp i)) hne hμk
    have hdeg : μk.natDegree ≠ 0 := by
      rw [CPolynomial.natDegree_toPoly]
      exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)).ne'
    have hd0 : ((μk.natDegree : ℚ) : NF (resField3 inp i)) ≠ 0 := by
      rw [Rat.cast_natCast]; exact Nat.cast_ne_zero.2 hdeg
    rw [Int.cast_mul, Rat.coe_int_num_of_den_eq_one hden, Int.cast_natCast, mul_assoc]
    congr 1
    rw [hq, mul_comm, ← crdK_ratMul, ← Rat.cast_natCast (α := NF (resField3 inp i)) μk.natDegree,
      mul_div_cancel₀ _ hd0]
  -- the traces sum to `0`
  have hT : (((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.zip (infResPolys3 inp)).map fun p =>
      ((b2_facs (F (resField3 inp i)) (mapP p.1.μ)).map fun μk => trK μk (nred μk (mapP p.2))).sum).sum = 0 := by
    apply σ.injective
    rw [map_zero, map_list_sum, List.map_map, infZip3, List.map_map]
    rw [← sum_roots_infFactors3 (inp := inp) hS.1]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    exact infK_trace_factor hS.1 (F (resField3 inp i)) σ hq
  rw [List.map_congr_left fun p hp => by rw [hfilt p hp]]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_list_sum, List.map_map]
  have key := congrArg (fun T => ((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) T k) hT
  simp only [crdK_zero, mul_zero] at key
  rw [← key, crdK_list_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply]
  rw [Int.cast_list_sum, crdK_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun μk hμk => ?_
  exact hterm p hp μk hμk


lemma degEK_resDivNFU3' (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    Risch.GC.K.degEK (resDivNFU3' F inp i).2.1 ((resDivNFU3' F inp i).2.2.getD k default) =
      (((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin).map fun z =>
        ((b2_facs (F (resField3 inp i)) (mapP z.1.π)).map fun πj =>
          ((z.1.places.zip z.2).map fun p =>
            (((b2_facs (F (resField3 inp i)) (mapP p.1.μ)).filter fun μk =>
                decide (b2_piOf (F (resField3 inp i)) z.1.π p.1.α μk = πj)).map
              fun μk => (((resDivNFU3' F inp i).1 : ℚ) *
                crdK (resField3 inp i) (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k).num *
                  (μk.natDegree : ℤ)).sum).sum).sum).sum := by
  have hl : k < (resDivNFU3' F inp i).2.2.length := by rw [resDivNFU3'_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivNFU3', List.getElem_map, List.getElem_range, b2_G]
  rw [flatMap_map_pair, flatMap_map_pair (h := fun z πj => avgK _ _ _ z πj), List.map_map, List.map_map]
  unfold Risch.GC.K.degEK
  rw [zip_map_same, List.flatMap_map, lsum_flatMap, List.map_flatMap, lsum_flatMap]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply]
  congr 1
  refine List.map_congr_left fun πj _ => ?_
  exact inner_deg _ _ _ _ z πj _

/-- **M2-S19K, degree `0`, on K1** (core). -/
theorem degWK_resDivNFU3' (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) :
    degWK (resDivNFU3' F inp i).2.1 ((resDivNFU3' F inp i).2.2.getD k default) = 0 := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  obtain ⟨T, s0, t0, hT, hbT, hn2, hd2⟩ := kumSqf_data hS.1
  obtain ⟨T', hT', hsq⟩ := squarefree_of_kumSqf hS.1
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hd1 : 1 ≤ T'.natDegree := by omega
  obtain ⟨L, _, _, _, _, ⟨R0⟩⟩ := exists_algRealK1 inp.C hS.1
  let R : AlgReal inp (AlgebraicClosure ℚ) L := AlgReal.recast (inp := ⟨inp.C, [], 1⟩) (inp' := inp) rfl R0
  have hirr : Irreducible R.fK := fK_irreducible3 R hS.1
  let σ : NF (resField3 inp i) →+* AlgebraicClosure ℚ :=
    (IsAlgClosed.lift (R := ℚ) (S := NF (resField3 inp i)) (M := AlgebraicClosure ℚ)).toRingHom
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  have hm' := hm
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
  unfold degWK
  rw [degEK_resDivNFU3' F inp i k hk, degInf_resDivNFU3' F inp i hS k hk, add_zero]
  -- merge the `Kᵢ`-fibres
  have hZ : ∀ z ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin,
      (b2_facs (F (resField3 inp i)) (mapP z.1.π)).Nodup ∧ ∀ p ∈ z.1.places.zip z.2,
        ∀ μk ∈ b2_facs (F (resField3 inp i)) (mapP p.1.μ),
          b2_piOf (F (resField3 inp i)) z.1.π p.1.α μk ∈ b2_facs (F (resField3 inp i)) (mapP z.1.π) := by
    intro z hz
    have hfw := hs.fibs _ (List.of_mem_zip hz).1
    refine ⟨b2_facs_nodup _ (b2_mapP_ne_zero (b2_fibre_pi hfw (by omega)).1), fun p hp μk hμk => ?_⟩
    exact (b2_piOf_facts _ ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.of_mem_zip hp).1) hμk).1
  have hre := sum_reorg_gen (F (resField3 inp i)) _ (fun p μk =>
    (((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i)
      (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k).num * (μk.natDegree : ℤ)) hZ
  rw [hre]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  have hzs := (List.of_mem_zip hz).1
  have hfw := hs.fibs _ hzs
  have hlenz : z.2.length = z.1.places.length := hm'.1.2 z hz
  obtain ⟨fw, hfw0, hz1⟩ : ∃ fw ∈ (resDivOf3 F inp).2.1.fins, Risch.GC.K.FibreW.toK fw = z.1 := by
    simpa [Risch.GC.K.WSupp.toK] using hzs
  rw [resDivOf3_s] at hfw0
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hfw0
  -- the summands, in `ℚ`
  have hterm : ∀ p ∈ z.1.places.zip z.2, ∀ μk ∈ b2_facs (F (resField3 inp i)) (mapP p.1.μ),
      (((((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i)
        (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k).num * (μk.natDegree : ℤ) : ℤ) : ℚ) =
      ((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i)
        (trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) p.1)))) k := by
    intro p hp μk hμk
    have hwc := (Risch.GC.K.checkFibre_spec hfw).1 _ (List.of_mem_zip hp).1
    have pc := Risch.GC.K.placeCheck_of hwc
    have hne := b2_mapP_ne_zero (K := NF (resField3 inp i)) pc.μlc
    have hpi := b2_piOf_facts (F (resField3 inp i)) hwc hμk
    have hmem : avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk ∈ avgK (F (resField3 inp i)) inp.C.n
        (hermOf inp.C (gOf inp)) z (b2_piOf (F (resField3 inp i)) z.1.π p.1.α μk) := by
      unfold avgK
      exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, by simp⟩, rfl⟩⟩
    have hdvd := resDivNFU3'_den_dvd_fin F inp i hz hpi.1 hmem hk
    set q := crdK (resField3 inp i) (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k with hq
    have hden : (((resDivNFU3' F inp i).1 : ℚ) * q).den = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num,
        show (c : ℚ) * (q.num : ℚ) = ((c * q.num : ℤ) : ℚ) by push_cast; ring]
      exact Rat.den_intCast _
    have hirr := b2_facs_irr (F (resField3 inp i)) hne hμk
    have hdeg : μk.natDegree ≠ 0 := by
      rw [CPolynomial.natDegree_toPoly]
      exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)).ne'
    have hd0 : ((μk.natDegree : ℚ) : NF (resField3 inp i)) ≠ 0 := by
      rw [Rat.cast_natCast]; exact Nat.cast_ne_zero.2 hdeg
    rw [Int.cast_mul, Rat.coe_int_num_of_den_eq_one hden, Int.cast_natCast, mul_assoc]
    congr 1
    rw [hq, mul_comm, ← crdK_ratMul, avgResK, ← Rat.cast_natCast (α := NF (resField3 inp i)) μk.natDegree,
      mul_div_cancel₀ _ hd0]
  -- the sum of the traces over the ℚ-fibre is `0`
  have hTr : ((z.1.places.zip z.2).map fun p => ((b2_facs (F (resField3 inp i)) (mapP p.1.μ)).map fun μk =>
      trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) p.1)))).sum).sum = 0 := by
    apply σ.injective
    rw [map_zero, map_list_sum, List.map_map]
    have hfst : (z.1.places.zip z.2).map Prod.fst = z.1.places := List.map_fst_zip (by omega)
    have e : (z.1.places.zip z.2).map (⇑σ ∘ fun p => ((b2_facs (F (resField3 inp i)) (mapP p.1.μ)).map
        fun μk => trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) p.1)))).sum) =
        z.1.places.map (fun w => σ (((b2_facs (F (resField3 inp i)) (mapP w.μ)).map
          fun μk => trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) w)))).sum)) := by
      conv_rhs => rw [← hfst]
      rw [List.map_map]; rfl
    rw [e, ← hz1]
    show ((fibreOf F inp.C pe.1).places.map Risch.GC.K.PlaceW.toK |>.map _).sum = 0
    rw [List.map_map]
    exact sigma_fibre_traces_of F hT' hsq hd1 hbT hS.2 hlen R hirr (F (resField3 inp i)) σ pe hpe
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_list_sum, List.map_map]
  have key := congrArg (fun T => ((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) T k) hTr
  simp only [crdK_zero, mul_zero] at key
  rw [← key, crdK_list_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply]
  rw [Int.cast_list_sum, crdK_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun μk hμk => ?_
  exact hterm p hp μk hμk


end Run

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open Risch.AlgC.M3
variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-degWK_resDivNFU (`degWK_resDivNFU`; source: M2-S19K, degree '0').** Generated K1 text (ADR 0060 part 2). -/
theorem degWK_resDivNFU3 (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree) :
    degWK (resDivNFU3 F inp i).2.1 ((resDivNFU3 F inp i).2.2.getD k default) = 0 := by
  rw [resDivNFU3_eq]
  exact degWK_resDivNFU3' F inp i hS hlen k hk
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open Risch.AlgC.M3
variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)]
/-- **M3-K1-resDivNF_spec (`resDivNF_spec`; source: M2-S19K [new; H-2, 'resDiv_spec' [M1-S19] over 'Kᵢ']).** Generated K1 text (ADR 0060 part 2). -/
theorem resDivNF_spec3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (Risch.AlgC.M3.resFactors3 inp).length)
    (h2 : 2 ≤ ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree)
    [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)]
    (S : IrrCertSystem (NF (Risch.AlgC.M3.resField3 inp i)) Unit) :
    ∃ (B : Risch.GC.OrderBasis (NF (Risch.AlgC.M3.resField3 inp i))) (mc : Risch.GC.MaxCert (NF (Risch.AlgC.M3.resField3 inp i)))
      (Bi : Risch.GC.OrderBasis (NF (Risch.AlgC.M3.resField3 inp i))) (mci : Risch.GC.MaxCert (NF (Risch.AlgC.M3.resField3 inp i))),
    1 ≤ (resDivNF3 F Unit inp i).1 ∧
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) B mc Bi mci
      (resDivNF3 F Unit inp i).2.1 ∧
    (resDivNF3 F Unit inp i).2.2.length = ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree ∧
    ∀ k < ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree,
      Risch.GC.K.checkMults (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default) = true ∧
      degWK (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default) = 0 ∧
      ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (Risch.AlgC.M3.resField3 inp i) →+* Ck)
        (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))) (e : ℕ),
        DOverK (NF (Risch.AlgC.M3.resField3 inp i)) R τ p Q e →
        ∃ a : NF (Risch.AlgC.M3.resField3 inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
          ((resDivNF3 F Unit inp i).1 : ℚ) *
              (if hk : k < (Risch.AlgC.M3.resField3 inp i).d then a.coord ⟨k, hk⟩ else 0) =
            (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))
              (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default) Q : ℚ) := by
  rw [resDivNF3_unit]
  refine ⟨_, _, _, _, denLcmL_pos _, suppFacts_resDivNFU3 F inp i hS S, resDivNFU3'_length F inp i,
    fun k hk => ⟨resDivNFU3'_checkMults F inp i hS.1 k hk, degWK_resDivNFU3' F inp i hS hlen k hk,
      fun Ck L _ _ _ _ _ _ _ R τ p Q e hpQ => res_resDivNFU3' F inp i hS hlen k hk Ck L R τ p Q e hpQ⟩⟩
end Risch.AlgC.M2
end
