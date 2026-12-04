import Risch.AlgC.M2.RB.ResDivKTrace
import Risch.AlgC.M2.RB.FibreVSum
import Risch.AlgC.M2.RB.ResDivKBasic

/-!
# ADR 0058 part B, B3: `resDivNF`'s multiplicities have degree 0 (M2-S19K, second part)

The degree of the `k`-th multiplicities is `Σ_{Kᵢ-places} (m·coord_k(a))·deg μₖ`, `a = Tr(r)/deg μₖ`.
Regrouped by ℚ-fibre and ℚ-place (`degEK_b2`, `sum_reorg_gen`), it is `m·coord_k(T)`,
`T = Σ_{ℚ-places w} Σ_{μₖ ∣ μ_w} Tr_{μₖ}(r_w)`; through an embedding `σ : Kᵢ → ℚ̄`,
`σ(T) = Σ_w Σ_{μ_w(θ)=0} V_w(θ)` (`sum_trK_facs`), which is `0` fibre by fibre (`fibre_V_sum`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

section Lists

lemma lsum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma zip_flatMap_map {α β γ δ : Type*} (L : List α) (M : α → List β) (F : α → β → γ) (G : α → β → δ) :
    (L.flatMap fun a => (M a).map (F a)).zip (L.flatMap fun a => (M a).map (G a)) =
      L.flatMap fun a => (M a).map fun b => (F a b, G a b) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.zip_append (by simp), ih, zip_map_same]

end Lists

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
variable (S : IrrCertSystem K W) (Fs : FactorSystem K)

/-- One `Kᵢ`-fibre's degree, by ℚ-place. -/
lemma inner_deg (n : ℕ) (hw : HermW) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) (g : K → ℤ) :
    ((((b2_H S Fs z πj).map Prod.fst).zip ((avgK Fs n hw z πj).map g)).map fun wk =>
        wk.2 * (wk.1.μ.natDegree : ℤ)).sum =
      ((z.1.places.zip z.2).map fun p =>
        (((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π p.1.α μk = πj)).map
          fun μk => g (avgResK n hw p.1 μk) * (μk.natDegree : ℤ)).sum).sum := by
  unfold b2_H avgK
  rw [List.map_flatMap, List.map_flatMap]
  simp only [List.map_map]
  rw [zip_flatMap_map, b2_sum_flatMap]
  simp only [List.map_map]
  rfl

/-- The `Kᵢ`-fibres' filters merge: summing over `πⱼ` then the factors assigned to it is summing over
all factors (part A's `b2_sum_reorg`, any summand). -/
lemma sum_reorg_gen (Z : List (Risch.GC.K.FibreWK ℚ W₀ × List ℤ))
    (φ : Risch.GC.K.PlaceWK ℚ W₀ × ℤ → Poly K → ℤ)
    (hZ : ∀ z ∈ Z, (b2_facs Fs (mapP z.1.π)).Nodup ∧ ∀ p ∈ z.1.places.zip z.2,
      ∀ μk ∈ b2_facs Fs (mapP p.1.μ), b2_piOf Fs z.1.π p.1.α μk ∈ b2_facs Fs (mapP z.1.π)) :
    (Z.map fun z => ((b2_facs Fs (mapP z.1.π)).map fun πj => ((z.1.places.zip z.2).map fun p =>
      (((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π p.1.α μk = πj)).map
        (φ p)).sum).sum).sum).sum =
    (Z.map fun z => ((z.1.places.zip z.2).map fun p => ((b2_facs Fs (mapP p.1.μ)).map (φ p)).sum).sum).sum := by
  congr 1
  refine List.map_congr_left fun z hz => ?_
  rw [b2_sum_comm]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact b2_sum_filter (b2_facs Fs (mapP z.1.π)) (hZ z hz).1 (b2_facs Fs (mapP p.1.μ))
    (fun μk => b2_piOf Fs z.1.π p.1.α μk) ((hZ z hz).2 p hp) (φ p)

end Generic

section Sigma

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K]

local notation "tp" => CPolynomial.toPoly

/-- `sigma_fibre_traces` from its inputs (generalized in place, ADR 0060 S3). -/
theorem sigma_fibre_traces_of (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T)) (hd1 : 1 ≤ T.natDegree)
    (hbT : s * T + t * CPolynomial.derivative T = 1) (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (hirr : Irreducible R.fK) (Fs : FactorSystem K) (σ : K →+* Ck)
    (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d) :
    ((fibreOf F inp.C pe.1).places.map fun w => σ (((b2_facs Fs (mapP w.μ)).map fun μk =>
      trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp))
        (Risch.GC.K.PlaceW.toK w))))).sum)).sum = 0 := by
  classical
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
  have hfw := checkFibre_fibreOf_of F hT hbT pe.1 hπm hπirr
  set FW := fibreOf F inp.C pe.1 with hFW
  have key := fibre_V_sum_of F hT hsq hd1 hbT hd hlen R hirr pe hpe
  rw [← hFW] at key
  rw [← key, ← Fin.sum_univ_fun_getElem FW.places]
  refine Finset.sum_congr rfl fun i _ => ?_
  have pc := placeCheck_get hfw i
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hμirr := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  have hμlc : (FW.places.get i).μ.leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff
  rw [Risch.GCInt.rootsμ]
  simp only [List.get_eq_getElem] at pc hμm hμirr hμlc ⊢
  rw [sum_trK_facs Fs σ hμlc hμirr, sum_toFinset_nodup (nodup_roots (hμirr.separable.map))]
  congr 1
  refine Multiset.map_congr rfl fun θ hθ => ?_
  have hθ' : ((tp FW.places[i].μ).map (algebraMap ℚ Ck)).eval θ = 0 :=
    (mem_roots (hμm.map _).ne_zero).1 hθ
  show _ = (tp (vPolyAt inp.C.n HW FW.places[i])).eval₂ (algebraMap ℚ Ck) θ
  rw [← eval_map, ← eval_map]
  exact eval_nred (algebraMap ℚ Ck) hμlc _ hθ'

/-- **The traces over one ℚ-fibre vanish** (through any `σ : K →+* Ck`). -/
theorem sigma_fibre_traces (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (Fs : FactorSystem K) (σ : K →+* Ck)
    (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d) :
    ((fibreOf F inp.C pe.1).places.map fun w => σ (((b2_facs Fs (mapP w.μ)).map fun μk =>
      trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp))
        (Risch.GC.K.PlaceW.toK w))))).sum)).sum = 0 := by
  obtain ⟨T, s, t, hT, hsq, hd1, hbez⟩ := superM1_in hS
  exact sigma_fibre_traces_of F hT hsq hd1 hbez hd hlen R (R.fK_irreducible hS) Fs σ pe hpe

end Sigma

section Crd

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

lemma crdK_add (x y : NF P) (k : ℕ) : crdK P (x + y) k = crdK P x k + crdK P y k := by
  unfold crdK; split_ifs with h
  · rw [NF.coord_add]; rfl
  · simp

lemma crdK_zero (k : ℕ) : crdK P 0 k = 0 := by
  unfold crdK; split_ifs with h
  · exact CompPoly.Extension.Ext.coeff_zero (P := P) _
  · rfl

lemma crdK_list_sum (l : List (NF P)) (k : ℕ) : crdK P l.sum k = (l.map fun x => crdK P x k).sum := by
  induction l with
  | nil => exact crdK_zero P k
  | cons a l ih => rw [List.sum_cons, crdK_add, ih, List.map_cons, List.sum_cons]

lemma crdK_ratMul (q : ℚ) (x : NF P) (k : ℕ) : crdK P ((q : NF P) * x) k = q * crdK P x k := by
  unfold crdK; split_ifs with h
  · exact congrFun (ConstCoords.coords_ratMul (K := NF P) q x) ⟨k, h⟩
  · simp

end Crd

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]

/-- `degEK` of the `k`-th multiplicities, by ℚ-fibre, `Kᵢ`-fibre and ℚ-place. -/
lemma degEK_resDivNFU (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) :
    Risch.GC.K.degEK (resDivNFU F inp i).2.1 ((resDivNFU F inp i).2.2.getD k default) =
      (((Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin).map fun z =>
        ((b2_facs (F (resField inp i)) (mapP z.1.π)).map fun πj =>
          ((z.1.places.zip z.2).map fun p =>
            (((b2_facs (F (resField inp i)) (mapP p.1.μ)).filter fun μk =>
                decide (b2_piOf (F (resField inp i)) z.1.π p.1.α μk = πj)).map
              fun μk => (((resDivNFU F inp i).1 : ℚ) *
                crdK (resField inp i) (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k).num *
                  (μk.natDegree : ℤ)).sum).sum).sum).sum := by
  have hl : k < (resDivNFU F inp i).2.2.length := by rw [resDivNFU_length]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  simp only [resDivNFU, List.getElem_map, List.getElem_range, b2_sK, b2_G]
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

/-- Every averaged residue's `k`-th coordinate has denominator dividing `m`. -/
lemma resDivNFU_den_dvd {z : Risch.GC.K.FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) × List ℤ}
    (hz : z ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin)
    {πj : Poly (NF (resField inp i))} (hπj : πj ∈ b2_facs (F (resField inp i)) (mapP z.1.π))
    {a : NF (resField inp i)}
    (ha : a ∈ avgK (F (resField inp i)) inp.C.n (hermOf inp.C (gOf inp)) z πj)
    {k : ℕ} (hk : k < ((resFactors inp).getD i 0).natDegree) :
    (crdK (resField inp i) a k).den ∣ (resDivNFU F inp i).1 := by
  unfold resDivNFU
  apply den_dvd_denLcmL
  simp only [List.mem_flatMap, List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨a, ⟨_, ⟨z, hz, πj, hπj, rfl⟩, ha⟩, k, hk, rfl⟩

/-- **M2-S19K, degree `0`.** -/
theorem degWK_resDivNFU (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) :
    degWK (resDivNFU F inp i).2.1 ((resDivNFU F inp i).2.2.getD k default) = 0 := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal hS.1
  let σ : NF (resField inp i) →+* AlgebraicClosure ℚ :=
    (IsAlgClosed.lift (R := ℚ) (S := NF (resField inp i)) (M := AlgebraicClosure ℚ)).toRingHom
  have hl : k < (resDivNFU F inp i).2.2.length := by rw [resDivNFU_length]; exact hk
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1) (resDivOf F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf F inp
  have hm' := hm
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
  obtain ⟨f, hf, -⟩ := M1.squarefree_of_superM1 hS.1
  have hn := two_le_n_of_superF hf
  -- the fibre at infinity contributes `0`
  have hinf : ((resDivNFU F inp i).2.2.getD k default).inf =
      (resDivNFU F inp i).2.1.inf.places.map fun _ => (0 : ℤ) := by
    rw [List.getD_eq_getElem _ _ hl]; simp only [resDivNFU, List.getElem_map]
  have hinf0 : (((resDivNFU F inp i).2.1.inf.places.zip
      ((resDivNFU F inp i).2.1.inf.places.map fun _ => (0 : ℤ))).map fun wk =>
        wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, hx⟩ := List.mem_map.1 hx
    obtain ⟨w, -, hw⟩ := List.mem_map.1 (List.of_mem_zip hwk).2
    rw [← hx, ← hw, zero_mul]
  unfold degWK
  rw [degEK_resDivNFU F inp i k hk, hinf, hinf0, add_zero]
  -- merge the `Kᵢ`-fibres
  have hZ : ∀ z ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin,
      (b2_facs (F (resField inp i)) (mapP z.1.π)).Nodup ∧ ∀ p ∈ z.1.places.zip z.2,
        ∀ μk ∈ b2_facs (F (resField inp i)) (mapP p.1.μ),
          b2_piOf (F (resField inp i)) z.1.π p.1.α μk ∈ b2_facs (F (resField inp i)) (mapP z.1.π) := by
    intro z hz
    have hfw := hs.fibs _ (List.of_mem_zip hz).1
    refine ⟨b2_facs_nodup _ (b2_mapP_ne_zero (b2_fibre_pi hfw (by omega)).1), fun p hp μk hμk => ?_⟩
    exact (b2_piOf_facts _ ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.of_mem_zip hp).1) hμk).1
  have hre := sum_reorg_gen (F (resField inp i)) _ (fun p μk =>
    (((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i)
      (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k).num * (μk.natDegree : ℤ)) hZ
  rw [hre]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  have hzs := (List.of_mem_zip hz).1
  have hfw := hs.fibs _ hzs
  have hlenz : z.2.length = z.1.places.length := hm'.1.2 z hz
  obtain ⟨fw, hfw0, hz1⟩ : ∃ fw ∈ (resDivOf F inp).2.1.fins, Risch.GC.K.FibreW.toK fw = z.1 := by
    simpa [Risch.GC.K.WSupp.toK] using hzs
  rw [resDivOf_s] at hfw0
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hfw0
  -- the summands, in `ℚ`
  have hterm : ∀ p ∈ z.1.places.zip z.2, ∀ μk ∈ b2_facs (F (resField inp i)) (mapP p.1.μ),
      (((((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i)
        (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k).num * (μk.natDegree : ℤ) : ℤ) : ℚ) =
      ((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i)
        (trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) p.1)))) k := by
    intro p hp μk hμk
    have hwc := (Risch.GC.K.checkFibre_spec hfw).1 _ (List.of_mem_zip hp).1
    have pc := Risch.GC.K.placeCheck_of hwc
    have hne := b2_mapP_ne_zero (K := NF (resField inp i)) pc.μlc
    have hpi := b2_piOf_facts (F (resField inp i)) hwc hμk
    have hmem : avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk ∈ avgK (F (resField inp i)) inp.C.n
        (hermOf inp.C (gOf inp)) z (b2_piOf (F (resField inp i)) z.1.π p.1.α μk) := by
      unfold avgK
      exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, by simp⟩, rfl⟩⟩
    have hdvd := resDivNFU_den_dvd F inp i hz hpi.1 hmem hk
    set q := crdK (resField inp i) (avgResK inp.C.n (hermOf inp.C (gOf inp)) p.1 μk) k with hq
    have hden : (((resDivNFU F inp i).1 : ℚ) * q).den = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num,
        show (c : ℚ) * (q.num : ℚ) = ((c * q.num : ℤ) : ℚ) by push_cast; ring]
      exact Rat.den_intCast _
    have hirr := b2_facs_irr (F (resField inp i)) hne hμk
    have hdeg : μk.natDegree ≠ 0 := by
      rw [CPolynomial.natDegree_toPoly]
      exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)).ne'
    have hd0 : ((μk.natDegree : ℚ) : NF (resField inp i)) ≠ 0 := by
      rw [Rat.cast_natCast]; exact Nat.cast_ne_zero.2 hdeg
    rw [Int.cast_mul, Rat.coe_int_num_of_den_eq_one hden, Int.cast_natCast, mul_assoc]
    congr 1
    rw [hq, mul_comm, ← crdK_ratMul, avgResK, ← Rat.cast_natCast (α := NF (resField inp i)) μk.natDegree,
      mul_div_cancel₀ _ hd0]
  -- the sum of the traces over the ℚ-fibre is `0`
  have hT : ((z.1.places.zip z.2).map fun p => ((b2_facs (F (resField inp i)) (mapP p.1.μ)).map fun μk =>
      trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) p.1)))).sum).sum = 0 := by
    apply σ.injective
    rw [map_zero, map_list_sum, List.map_map]
    have hfst : (z.1.places.zip z.2).map Prod.fst = z.1.places := List.map_fst_zip (by omega)
    have e : (z.1.places.zip z.2).map (⇑σ ∘ fun p => ((b2_facs (F (resField inp i)) (mapP p.1.μ)).map
        fun μk => trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) p.1)))).sum) =
        z.1.places.map (fun w => σ (((b2_facs (F (resField inp i)) (mapP w.μ)).map
          fun μk => trK μk (nred μk (mapP (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) w)))).sum)) := by
      conv_rhs => rw [← hfst]
      rw [List.map_map]; rfl
    rw [e, ← hz1]
    show ((fibreOf F inp.C pe.1).places.map Risch.GC.K.PlaceW.toK |>.map _).sum = 0
    rw [List.map_map]
    exact sigma_fibre_traces F hS.1 hS.2 hlen R (F (resField inp i)) σ pe hpe
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_list_sum, List.map_map]
  have key := congrArg (fun T => ((resDivNFU F inp i).1 : ℚ) * crdK (resField inp i) T k) hT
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

end Risch.AlgC.M2
