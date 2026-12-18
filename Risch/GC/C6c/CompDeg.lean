import Risch.GC.C6c.RunA
import Risch.AlgC.M2.RB.ResDivKDeg
import Risch.AlgC.M3.FacsX

/-!
# ADR 0065 C6c-2-S9: the residue divisors have degree `0`, given the residue theorem in C4's readings

* `trK_nred_C`, `sum_trK_facs_eq`: the trace of a rational reading is `q·deg μ`; over the `Kᵢ`-factors of a ℚ-place's
  `μ` the traces add up to the ℚ-trace.
* `degWK_resDivC_zero_of`, `degWK_resDivCK_zero_of`: on a certificate passing `checkAccept`, **given the residue
  theorem for that certificate and integrand** (`ResThmAt`), the ℚ divisor (under `resRatC`) and every coordinate of
  the `Kᵢ` divisor have degree `0`: regrouping the degree by ℚ-place gives `m·` (the coordinate of) the trace sum.
* `degWK_resDiv_eq_zero`: S9 (with `hD`, D-C6c12-9 (a)): the conclusion for `absIrrDecide`'s certificate, from `ResThmC`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField

local notation "tp" => CPolynomial.toPoly
local notation "WQ" => (IrrCert × Option Risch.NumField.ZCert)

/-! ## Traces -/

/-- The trace of a constant: `Tr(q) = q·deg μ`. -/
lemma trK_nred_C {μ : PQ} (hμ : μ.leadingCoeff = 1) (hirr : Irreducible (tp μ)) (q : ℚ) :
    trK μ (nred μ (pC q)) = q * μ.natDegree := by
  let σ : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  apply σ.injective
  rw [trK_nred_map σ hμ hirr, tp_pC]
  simp only [Polynomial.map_C, eval_C]
  rw [Multiset.map_const', Multiset.sum_replicate, IsAlgClosed.card_roots_eq_natDegree, natDegree_map,
    ← CPolynomial.natDegree_toPoly, map_mul, map_natCast, nsmul_eq_mul, mul_comm]

/-- Over the `K`-factors of a ℚ-place's `μ`, the traces add up to the ℚ-trace. -/
lemma sum_trK_facs_eq {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K)
    {μ : PQ} (hμ : μ.leadingCoeff = 1) (hirr : Irreducible (tp μ)) (r : PQ) :
    ((b2_facs Fs (mapP μ)).map fun μk => trK μk (nred μk (mapP r))).sum = ((trK μ (nred μ r) : ℚ) : K) := by
  let σ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  apply σ.injective
  rw [sum_trK_facs Fs σ hμ hirr r, map_ratCast]
  have h0 := trK_nred_map (algebraMap ℚ (AlgebraicClosure K)) hμ hirr r
  rw [eq_ratCast (algebraMap ℚ (AlgebraicClosure K))] at h0
  rw [h0]
  congr 1
  refine Multiset.map_congr rfl fun θ _ => ?_
  rw [eval_map]

/-! ## Shapes -/

lemma shape_of_accept {C : Curve} {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) : 2 ≤ C.n ∧ C.low.length = C.n := by
  have hmax := checkMax_of_accept hA
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  exact hval


/-! ## Sums -/

lemma cast_sum1 {β : Type*} (P : List β) (f : β → ℤ) (g : β → ℚ) (c : ℚ) (h : ∀ b ∈ P, (f b : ℚ) = c * g b) :
    (((P.map f).sum : ℤ) : ℚ) = c * (P.map g).sum := by
  rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun b hb => h b hb)

lemma cast_sum2 {α β : Type*} (L : List α) (P : α → List β) (f : β → ℤ) (g : β → ℚ) (c : ℚ)
    (h : ∀ a ∈ L, ∀ b ∈ P a, (f b : ℚ) = c * g b) :
    (((L.map fun a => ((P a).map f).sum).sum : ℤ) : ℚ) = c * (L.map fun a => ((P a).map g).sum).sum := by
  rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun a ha => cast_sum1 _ _ _ _ (h a ha))

/-- `degWK` of multiplicities given place by place on the support's own lists. -/
lemma degWK_of_fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (s : Risch.GC.K.WSuppK K W) (f : Risch.GC.K.PlaceWK K W → ℤ) :
    degWK s ⟨s.fins.map (fun z => z.places.map f), s.inf.places.map f⟩ =
      (s.fins.map fun z => (z.places.map fun w => f w * (w.μ.natDegree : ℤ)).sum).sum +
        (s.inf.places.map fun w => f w * (w.μ.natDegree : ℤ)).sum := by
  unfold degWK Risch.GC.K.degEK
  simp only [M4.P8.zip_map_self, List.map_map, Function.comp_def]
  rw [List.flatMap_map, M1.sum_flatMap_int]
  simp only [M4.P8.zip_map_self, List.map_map, Function.comp_def]

/-! ## The residue theorem, instantiated -/

section RT

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- The fibres of `resSuppC`. -/
def finsC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : List (Risch.GC.K.FibreWK ℚ WQ) :=
  (factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1)

/-- `ResThmC`'s conclusion for one certificate and integrand, on the readings `rdF`, `rdI`. -/
lemma resThm_rd (R : BElt) {Bi : OrderBasis} {mci : MaxCert} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci))
    (hF : ∀ z ∈ finsC C B mc R, ∀ w ∈ z.places, readFinC C B R (ofK w) = some (C6a.rdF C B R w))
    (hI : ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some (C6a.rdI C B R w))
    (hRT : ∀ s, C4.resSuppC C B mc R = some s →
      ∀ qs qi, s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B R (C4.ofK w)) = some qs →
        s.inf.places.mapM (fun w => C4.readInfC C B R (C4.ofK w)) = some qi →
        ((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum +
          ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0) :
    ((finsC C B mc R).map fun z => (z.places.map fun w => trK w.μ (nred w.μ (C6a.rdF C B R w))).sum).sum +
      ((fibreC2 F S C.atInf Bi mci pX).places.map fun w => trK w.μ (nred w.μ (C6a.rdI C B R w))).sum = 0 := by
  have hsupp : resSuppC C B mc R = some ⟨finsC C B mc R, fibreC2 F S C.atInf Bi mci pX⟩ := by
    unfold resSuppC; rw [hfin]; rfl
  have h := hRT _ hsupp ((finsC C B mc R).map fun z => z.places.map (C6a.rdF C B R))
    ((fibreC2 F S C.atInf Bi mci pX).places.map (C6a.rdI C B R))
    (C6a.mapM_eq_some_map _ _ _ fun z hz => C6a.mapM_eq_some_map _ _ _ fun w hw => hF z hz w hw)
    (C6a.mapM_eq_some_map _ _ _ hI)
  rw [M4.P8.zip_map_self, M4.P8.zip_map_self] at h
  simpa only [M4.P8.zip_map_self, List.map_map, Function.comp_def] using h

/-- The places of `resSuppC`'s support have monic irreducible `μ`. -/
lemma places_resSupp (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hd : R.d ≠ 0) {Bi : OrderBasis} {mci : MaxCert} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    (∀ z ∈ finsC C B mc R, ∀ w ∈ z.places, w.μ.leadingCoeff = 1 ∧ Irreducible (tp w.μ)) ∧
      ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, w.μ.leadingCoeff = 1 ∧ Irreducible (tp w.μ) := by
  have hsQ := Risch.GC.K.checkSupp_facts C (checkSupp_resSupp hB hn hl R hd hfin)
  refine ⟨fun z hz w hw => ?_, fun w hw => ?_⟩
  · have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hsQ.fibs z hz)).1 w hw)
    exact ⟨pc.μlc, S.sound _ _ pc.μIrr⟩
  · have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hsQ.fibInf).1 w hw)
    exact ⟨pc.μlc, S.sound _ _ pc.μIrr⟩

/-- **S9's ℚ conjunct, given the residue theorem for this certificate and integrand.** -/
theorem degWK_resDivC_zero_of {Bi0 : OrderBasis} {mci0 : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi0 mci0 δ = true) (g : BElt) (hg : g.d ≠ 0)
    (hRT : ∀ s, C4.resSuppC C B mc (C3.hermC C B g).r = some s →
      ∀ qs qi, s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B (C3.hermC C B g).r (C4.ofK w)) = some qs →
        s.inf.places.mapM (fun w => C4.readInfC C B (C3.hermC C B g).r (C4.ofK w)) = some qi →
        ((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum +
          ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0)
    (hrat : C4.resRatC C B mc (C3.hermC C B g).r = true) :
    ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0 := by
  intro m s Δ hres
  obtain ⟨hn, hl⟩ := shape_of_accept hA
  have hB := checkMax_of_accept hA
  set R := (C3.hermC C B g).r with hRdef
  have hd : R.d ≠ 0 := fun h0 => by
    have := (hermC_V hB g hg).1; rw [← hRdef, h0, CPolynomial.toPoly_zero] at this
    exact Polynomial.not_monic_zero this
  obtain ⟨hfinR, Bi, mci, hfin, hinfR⟩ := (resRatC_iff_hermC hB hn hl g hg).1 hrat
  have hF : ∀ z ∈ finsC C B mc R, ∀ w ∈ z.places, readFinC C B R (ofK w) = some (C6a.rdF C B R w) ∧
      C6a.rdF C B R w = pC ((C6a.rdF C B R w).coeff 0) := fun z hz w hw => by
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 (show z ∈ (factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) from hz)
    obtain ⟨q, hq⟩ := hfinR _ (List.mem_map.2 ⟨qe, hqe, rfl⟩) w hw
    rw [← hRdef] at hq
    simp only [C6a.rdF, hq, Option.getD_some, coeff_pC_zero, and_self]
  have hI : ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some (C6a.rdI C B R w) ∧
      C6a.rdI C B R w = pC ((C6a.rdI C B R w).coeff 0) := fun w hw => by
    obtain ⟨q, hq⟩ := hinfR w hw
    rw [← hRdef] at hq
    simp only [C6a.rdI, hq, Option.getD_some, coeff_pC_zero, and_self]
  have hsupp : resSuppC C B mc R = some ⟨finsC C B mc R, fibreC2 F S C.atInf Bi mci pX⟩ := by
    unfold resSuppC; rw [hfin]; rfl
  set qs := (finsC C B mc R).map fun z => z.places.map fun w => (C6a.rdF C B R w).coeff 0 with hqs
  set qi := (fibreC2 F S C.atInf Bi mci pX).places.map fun w => (C6a.rdI C B R w).coeff 0 with hqi
  set m0 := M1.denLcmL (qs.flatten ++ qi) with hm0
  have hres' : resDivC C B mc R = some (m0, ⟨finsC C B mc R, fibreC2 F S C.atInf Bi mci pX⟩,
      ⟨qs.map (·.map fun q : ℚ => (q * (m0 : ℚ)).num), qi.map fun q : ℚ => (q * (m0 : ℚ)).num⟩) := by
    have e1 : (finsC C B mc R).mapM (fun fw => fw.places.mapM fun w => (readFinC C B R (ofK w)).map (·.coeff 0)) =
        some qs := C6a.mapM_eq_some_map _ _ _ fun z hz => C6a.mapM_eq_some_map _ _ _ fun w hw => by
          rw [(hF z hz w hw).1]; rfl
    have e2 : (fibreC2 F S C.atInf Bi mci pX).places.mapM (fun w => (readInfC C B R (ofK w)).map (·.coeff 0)) =
        some qi := C6a.mapM_eq_some_map _ _ _ fun w hw => by rw [(hI w hw).1]; rfl
    unfold resDivC
    simp only [hsupp, Option.bind_eq_bind, Option.bind_some, e1, e2, Option.pure_def, hm0]
  rw [hres'] at hres
  simp only [Option.some.injEq, Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl⟩ := hres
  obtain ⟨hPF, hPI⟩ := places_resSupp hB hn hl R hd hfin
  have hden : ∀ q ∈ qs.flatten ++ qi, (((q * m0).num : ℤ) : ℚ) = q * m0 := fun q hq =>
    M4.P7.num_mul_of_den_dvd q m0 (M1.den_dvd_denLcmL _ hq)
  have hshape : (⟨qs.map (·.map fun q : ℚ => (q * (m0 : ℚ)).num), qi.map fun q : ℚ => (q * (m0 : ℚ)).num⟩ : Mults) =
      ⟨(finsC C B mc R).map (fun z => z.places.map fun w => ((C6a.rdF C B R w).coeff 0 * m0).num),
        (fibreC2 F S C.atInf Bi mci pX).places.map fun w => ((C6a.rdI C B R w).coeff 0 * m0).num⟩ := by
    simp only [hqs, hqi, List.map_map, Function.comp_def]
  -- one function on all places (the finite and infinite places are distinguished by membership)
  rw [hshape]
  have hdeg := degWK_of_fun (⟨finsC C B mc R, fibreC2 F S C.atInf Bi mci pX⟩ : Risch.GC.K.WSuppK ℚ WQ)
  have key := resThm_rd R hfin (fun z hz w hw => (hF z hz w hw).1) (fun w hw => (hI w hw).1) hRT
  apply Int.cast_injective (α := ℚ)
  unfold degWK Risch.GC.K.degEK
  simp only [M4.P8.zip_map_self, List.map_map, Function.comp_def]
  rw [List.flatMap_map, M1.sum_flatMap_int]
  simp only [M4.P8.zip_map_self, List.map_map, Function.comp_def, Int.cast_add, Int.cast_zero]
  rw [cast_sum2 _ _ _ (fun w => trK w.μ (nred w.μ (C6a.rdF C B R w))) (m0 : ℚ),
    cast_sum1 _ _ (fun w => trK w.μ (nred w.μ (C6a.rdI C B R w))) (m0 : ℚ), ← mul_add, key, mul_zero]
  · intro w hw
    rw [Int.cast_mul, hden _ (List.mem_append_right _ (List.mem_map.2 ⟨w, hw, rfl⟩)), (hI w hw).2,
      trK_nred_C (hPI w hw).1 (hPI w hw).2, coeff_pC_zero, Int.cast_natCast]; ring
  · intro z hz w hw
    rw [Int.cast_mul, hden _ (List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩,
      List.mem_map.2 ⟨w, hw, rfl⟩⟩)), (hF z hz w hw).2,
      trK_nred_C (hPF z hz w hw).1 (hPF z hz w hw).2, coeff_pC_zero, Int.cast_natCast]; ring

end RT

/-! ## The `Kᵢ` conjunct -/

section KDeg

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W₀ : Type} [Inhabited W₀]

/-- `bcSupp`'s finite fibres regrouped by ℚ-place (`uC` over the `Kᵢ`-factors of each `π`, `tPK` over the places). -/
lemma sum_uC_tPK (s : Risch.GC.K.WSuppK ℚ W₀) (φ : Risch.GC.K.PlaceWK ℚ W₀ → Poly (NF P) → ℤ)
    (hZ : ∀ z ∈ s.fins, (b2_facs (F P) (mapP z.π)).Nodup ∧ ∀ w ∈ z.places, ∀ μk ∈ b2_facs (F P) (mapP w.μ),
      b2_piOf (F P) z.π w.α μk ∈ b2_facs (F P) (mapP z.π)) :
    ((C6a.uC F P s).map fun zb => ((M4.P8.tPK (F P) zb.1 zb.2).map fun a => φ a.1 a.2).sum).sum =
      (s.fins.map fun z => (z.places.map fun w => ((b2_facs (F P) (mapP w.μ)).map (φ w)).sum).sum).sum := by
  unfold C6a.uC
  rw [b2_sum_flatMap]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  rw [List.map_map]
  have e : ∀ πj, ((M4.P8.tPK (F P) z πj).map fun a => φ a.1 a.2).sum =
      (z.places.map fun w => (((b2_facs (F P) (mapP w.μ)).filter fun μk =>
        decide (b2_piOf (F P) z.π w.α μk = πj)).map (φ w)).sum).sum := fun πj => by
    unfold M4.P8.tPK
    rw [b2_sum_flatMap]
    simp only [List.map_map, Function.comp_def]
  simp only [Function.comp_def, e]
  rw [b2_sum_comm]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  exact b2_sum_filter _ (hZ z hz).1 _ _ (fun μk hμk => (hZ z hz).2 w hw μk hμk) (φ w)

/-- At infinity every `Kᵢ`-factor lies over `x`. -/
lemma sum_tPK_inf (z : Risch.GC.K.FibreWK ℚ W₀) (hz : z.π = pX) (φ : Risch.GC.K.PlaceWK ℚ W₀ → Poly (NF P) → ℤ)
    (hZ : ∀ w ∈ z.places, ∀ μk ∈ b2_facs (F P) (mapP w.μ), b2_piOf (F P) z.π w.α μk ∈ b2_facs (F P) (mapP z.π)) :
    ((M4.P8.tPK (F P) z ((b2_facs (F P) (mapP z.π)).headD pXK)).map fun a => φ a.1 a.2).sum =
      (z.places.map fun w => ((b2_facs (F P) (mapP w.μ)).map (φ w)).sum).sum := by
  unfold M4.P8.tPK
  rw [b2_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
  rw [List.filter_eq_self.2 fun μk hμk => ?_, List.map_map]
  · rfl
  · have h := hZ w hw μk hμk
    rw [hz, b2_facs_pX] at h ⊢
    simpa using h

/-- `crd(x/d)·d = crd(x)` for the averaged traces (`d = deg μₖ`; at `d = 0` the trace is `0`). -/
lemma crdK_avg_mul (μk r : Poly (NF P)) (k : ℕ) :
    crdK P (trK μk r / (μk.natDegree : NF P)) k * (μk.natDegree : ℚ) = crdK P (trK μk r) k := by
  by_cases hd : μk.natDegree = 0
  · have h0 : trK μk r = 0 := by simp [trK, hd]
    simp [h0, hd, crdK_zero]
  · have hd' : ((μk.natDegree : ℚ) : NF P) ≠ 0 := by rw [Rat.cast_natCast]; exact Nat.cast_ne_zero.2 hd
    rw [div_eq_inv_mul, ← Rat.cast_natCast (α := NF P), ← Rat.cast_inv, crdK_ratMul]
    have : (μk.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
    field_simp

lemma mem_tPK_inf (z : Risch.GC.K.FibreWK ℚ W₀) (hz : z.π = pX) {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : w ∈ z.places)
    {μk : Poly (NF P)} (hμk : μk ∈ b2_facs (F P) (mapP w.μ))
    (hZ : b2_piOf (F P) z.π w.α μk ∈ b2_facs (F P) (mapP z.π)) :
    (w, μk) ∈ M4.P8.tPK (F P) z ((b2_facs (F P) (mapP z.π)).headD pXK) := by
  have := M4.P8.mem_tPK_of hw hμk
  rw [hz, b2_facs_pX] at hZ ⊢
  simp only [List.mem_singleton] at hZ
  rw [hz, hZ] at this
  simpa using this

lemma mC_den_inf (C : Curve) (B : OrderBasis) (R : BElt) (s : Risch.GC.K.WSuppK ℚ WQ)
    {w : Risch.GC.K.PlaceWK ℚ WQ} {μk : Poly (NF P)}
    (hmem : (w, μk) ∈ M4.P8.tPK (F P) s.inf ((b2_facs (F P) (mapP s.inf.π)).headD pXK)) {dR k : ℕ} (hk : k < dR) :
    (crdK P (C6a.avgVI P C B R w μk) k).den ∣ C6a.mC P C B R s dR := by
  unfold C6a.mC
  apply M1.den_dvd_denLcmL
  refine List.mem_flatMap.2 ⟨C6a.avgVI P C B R w μk, List.mem_append_right _ ?_,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩
  unfold C6a.avgIC
  rw [M4.P8.avgInfK_tPK]
  exact List.mem_map.2 ⟨(w, μk), hmem, rfl⟩

/-- One ℚ-place's contribution: `Σ_{μₖ} φ(w, μₖ) = c·Tr_{κ(w)/ℚ}(r_w)·crd_k(1)`. -/
lemma place_term {W₁ : Type} (c : ℚ) (k : ℕ) (rd : Risch.GC.K.PlaceWK ℚ W₁ → PQ)
    (φ : Risch.GC.K.PlaceWK ℚ W₁ → Poly (NF P) → ℤ) (w : Risch.GC.K.PlaceWK ℚ W₁) (hμ : w.μ.leadingCoeff = 1)
    (hirr : Irreducible (tp w.μ))
    (hφ : ∀ μk ∈ b2_facs (F P) (mapP w.μ), ((φ w μk : ℤ) : ℚ) = c * crdK P (trK μk (nred μk (mapP (rd w)))) k) :
    ((((b2_facs (F P) (mapP w.μ)).map (φ w)).sum : ℤ) : ℚ) = c * (trK w.μ (nred w.μ (rd w)) * crdK P 1 k) := by
  rw [cast_sum1 _ _ (fun μk => crdK P (trK μk (nred μk (mapP (rd w)))) k) c hφ]
  have e : ((b2_facs (F P) (mapP w.μ)).map fun μk => crdK P (trK μk (nred μk (mapP (rd w)))) k).sum =
      crdK P (((b2_facs (F P) (mapP w.μ)).map fun μk => trK μk (nred μk (mapP (rd w)))).sum) k := by
    rw [crdK_list_sum, List.map_map]; rfl
  rw [e, sum_trK_facs_eq (F P) hμ hirr, ← mul_one (((trK w.μ (nred w.μ (rd w)) : ℚ) : NF P)), crdK_ratMul]

end KDeg

section KMain

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

set_option maxHeartbeats 1600000 in
/-- **S9's `Kᵢ` conjunct, given the residue theorem for this certificate and integrand.** -/
theorem degWK_resDivCK_zero_of {Bi0 : OrderBasis} {mci0 : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi0 mci0 δ = true) (g : BElt) (hg : g.d ≠ 0)
    (hRT : ∀ s, C4.resSuppC C B mc (C3.hermC C B g).r = some s →
      ∀ qs qi, s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B (C3.hermC C B g).r (C4.ofK w)) = some qs →
        s.inf.places.mapM (fun w => C4.readInfC C B (C3.hermC C B g).r (C4.ofK w)) = some qi →
        ((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum +
          ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0)
    (i : ℕ) (h2 : 2 ≤ ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC C B mc (C3.hermC C B g).r i).poly)] (m : ℕ)
    (s : Risch.GC.K.WSuppK (NF (C6a.resFieldC C B mc (C3.hermC C B g).r i)) Unit) (mDs : List Mults)
    (h : C6a.resDivCK C B mc (C3.hermC C B g).r i = some (m, s, mDs)) : ∀ Δ ∈ mDs, degWK s Δ = 0 := by
  classical
  obtain ⟨hn, hl⟩ := shape_of_accept hA
  have hB := checkMax_of_accept hA
  set P := C6a.resFieldC C B mc (C3.hermC C B g).r i with hP
  obtain ⟨hVm, hR⟩ := hermC_V hB g hg
  have hd : (C3.hermC C B g).r.d ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hVm; exact Polynomial.not_monic_zero hVm
  obtain ⟨⟨Bi, mci⟩, hfin⟩ : ∃ p, Risch.GC.R2.finite C.atInf = some p := by
    cases hf : Risch.GC.R2.finite C.atInf with
    | none => simp [C6a.resDivCK, hf] at h
    | some p => exact ⟨p, rfl⟩
  have hi : i < (C6a.resFactorsC C B mc (C3.hermC C B g).r).length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega), CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at h2
    omega
  obtain ⟨pinf, hpinf⟩ : ∃ p, resInfC C B (C3.hermC C B g).r = some p := by
    unfold C6a.resFactorsC at hi
    cases hh : C6a.resPolyC C B mc (C3.hermC C B g).r with
    | none => rw [hh] at hi; simp at hi
    | some p =>
      unfold C6a.resPolyC at hh
      obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 hh
      exact ⟨q, hq⟩
  have hI : ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B (C3.hermC C B g).r (ofK w) = some (C6a.rdI C B (C3.hermC C B g).r w) := by
    intro w hw
    rw [resInfC_eq B (C3.hermC C B g).r hfin] at hpinf
    obtain ⟨zs, hzs, -⟩ := Option.map_eq_some_iff.1 hpinf
    obtain ⟨b, -, hb⟩ := (mapM_mem _ _ _ hzs).1 (ofK w) (List.mem_map_of_mem hw)
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hb
    rw [C6a.rdI, hv]; rfl
  have hF : ∀ z ∈ finsC C B mc (C3.hermC C B g).r, ∀ w ∈ z.places, readFinC C B (C3.hermC C B g).r (ofK w) = some (C6a.rdF C B (C3.hermC C B g).r w) := by
    intro z hz w hw
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 (show z ∈ (factorQ (C3.hermC C B g).r.d).map (fun qe => fibreC2 F S C B mc qe.1) from hz)
    obtain ⟨v, hv, -⟩ := fin_reading_root hB (C3.hermC C B g).r hR hVm qe.1 (List.mem_map.2 ⟨qe, hqe, rfl⟩) w hw
    rw [C6a.rdF, hv]; rfl
  have hres := C6a.resDivCK_eq C B mc (C3.hermC C B g).r i hfin hF hI
  rw [h] at hres
  simp only [Option.some.injEq, Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl⟩ := hres
  set s' : Risch.GC.K.WSuppK ℚ WQ := ⟨finsC C B mc (C3.hermC C B g).r, fibreC2 F S C.atInf Bi mci pX⟩ with hs'
  set dR := ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree with hdR
  intro Δ hΔ
  obtain ⟨k, hk, rfl⟩ : ∃ k < dR, (C6a.mDsC P C B (C3.hermC C B g).r s' dR).getD k default = Δ := by
    obtain ⟨k, hk, hkΔ⟩ := List.getElem_of_mem hΔ
    rw [C6a.mDsC_length] at hk
    exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ (by rw [C6a.mDsC_length]; exact hk)]; exact hkΔ⟩
  -- the place facts over ℚ
  have hsQ := Risch.GC.K.checkSupp_facts C (checkSupp_resSupp hB hn hl (C3.hermC C B g).r hd hfin)
  obtain ⟨hPF, hPI⟩ := places_resSupp hB hn hl (C3.hermC C B g).r hd hfin
  have hZ : ∀ z ∈ s'.fins, (b2_facs (F P) (mapP z.π)).Nodup ∧ ∀ w ∈ z.places, ∀ μk ∈ b2_facs (F P) (mapP w.μ),
      b2_piOf (F P) z.π w.α μk ∈ b2_facs (F P) (mapP z.π) := fun z hz => by
    have hfw := hsQ.fibs z hz
    exact ⟨b2_facs_nodup _ (b2_mapP_ne_zero (b2_fibre_pi hfw (by omega)).1), fun w hw μk hμk =>
      (b2_piOf_facts _ ((Risch.GC.K.checkFibre_spec hfw).1 w hw) hμk).1⟩
  have hZI : ∀ w ∈ s'.inf.places, ∀ μk ∈ b2_facs (F P) (mapP w.μ),
      b2_piOf (F P) s'.inf.π w.α μk ∈ b2_facs (F P) (mapP s'.inf.π) := fun w hw μk hμk =>
    (b2_piOf_facts _ ((Risch.GC.K.checkFibre_spec hsQ.fibInf).1 w hw) hμk).1
  have hπI : s'.inf.π = pX := fibreC2_π F S C.atInf Bi mci pX
  -- the degree, regrouped by ℚ-place
  set c := (C6a.mC P C B (C3.hermC C B g).r s' dR : ℚ) with hc
  set φF : Risch.GC.K.PlaceWK ℚ WQ → Poly (NF P) → ℤ := fun w μk =>
    (c * crdK P (C6a.avgV P C B (C3.hermC C B g).r w μk) k).num * (μk.natDegree : ℤ) with hφF
  set φI : Risch.GC.K.PlaceWK ℚ WQ → Poly (NF P) → ℤ := fun w μk =>
    (c * crdK P (C6a.avgVI P C B (C3.hermC C B g).r w μk) k).num * (μk.natDegree : ℤ) with hφI
  have hdeg : degWK (C6a.bcSupp F P C mc mci s') ((C6a.mDsC P C B (C3.hermC C B g).r s' dR).getD k default) =
      ((C6a.uC F P s').map fun zb => ((M4.P8.tPK (F P) zb.1 zb.2).map fun a => φF a.1 a.2).sum).sum +
        ((M4.P8.tPK (F P) s'.inf ((b2_facs (F P) (mapP s'.inf.π)).headD pXK)).map fun a => φI a.1 a.2).sum := by
    unfold degWK Risch.GC.K.degEK
    rw [C6a.mDsC_fin P C B (C3.hermC C B g).r s' dR k hk, C6a.mDsC_inf P C B (C3.hermC C B g).r s' mc mci dR k hk, C6a.bcSupp_fins,
      C6a.bcSupp_inf_places, M4.P8.zip_map_same, List.flatMap_map, M1.sum_flatMap_int, M4.P8.zip_map_same]
    simp only [M4.P8.zip_map_same, List.map_map, Function.comp_def]
    rfl
  change degWK (C6a.bcSupp F P C mc mci s') ((C6a.mDsC P C B (C3.hermC C B g).r s' dR).getD k default) = 0
  rw [hdeg, sum_uC_tPK P s' φF hZ, sum_tPK_inf P s'.inf hπI φI hZI]
  -- in ℚ
  have key := resThm_rd (C3.hermC C B g).r hfin hF hI hRT
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, Int.cast_zero, cast_sum2 _ _ _ (fun w => trK w.μ (nred w.μ (C6a.rdF C B (C3.hermC C B g).r w)) * crdK P 1 k) c,
    cast_sum1 _ _ (fun w => trK w.μ (nred w.μ (C6a.rdI C B (C3.hermC C B g).r w)) * crdK P 1 k) c]
  · simp only [List.sum_map_mul_right]
    rw [← mul_add, ← add_mul]
    erw [key]
    ring
  · intro w hw
    refine place_term P c k (C6a.rdI C B (C3.hermC C B g).r) φI w (hPI w hw).1 (hPI w hw).2 fun μk hμk => ?_
    have hden := mC_den_inf P C B (C3.hermC C B g).r s' (mem_tPK_inf P s'.inf hπI hw hμk (hZI w hw μk hμk)) hk
    rw [hφI, Int.cast_mul, mul_comm c, M4.P7.num_mul_of_den_dvd _ _ hden, Int.cast_natCast]
    simp only [C6a.avgVI]
    rw [← crdK_avg_mul P μk _ k, hc]; ring
  · intro z hz w hw
    refine place_term P c k (C6a.rdF C B (C3.hermC C B g).r) φF w (hPF z hz w hw).1 (hPF z hz w hw).2 fun μk hμk => ?_
    have hπ := (hZ z hz).2 w hw μk hμk
    have hzb : (z, b2_piOf (F P) z.π w.α μk) ∈ C6a.uC F P s' :=
      List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, hπ, rfl⟩⟩
    have hden := C6a.mC_den_fin P C B (C3.hermC C B g).r s' hzb (M4.P8.mem_tPK_of hw hμk) hk
    rw [hφF, Int.cast_mul, mul_comm c, M4.P7.num_mul_of_den_dvd _ _ hden, Int.cast_natCast]
    simp only [C6a.avgV]
    rw [← crdK_avg_mul P μk _ k, hc]; ring

end KMain

/-- **S9 for the run's certificate** (`absIrrDecide`'s accepted certificate): S9's conclusion from `ResThmC`, which is
stated for exactly those certificates. (S9 as signed takes any certificate passing `checkAccept`; `ResThmC` does not
reach those, see the report.) -/
theorem degWK_resDiv_eq_zero (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hD : R2.absIrrDecide C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept C B mc Bi mci δ = true) (g : BElt)
    (hg : g.d ≠ 0) (hRT : ResThmC C Fact.out) :
    (C4.resRatC C B mc (C3.hermC C B g).r = true →
      ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧
      ∀ i, 2 ≤ ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree →
        ∀ [Fact (Irreducible (C6a.resFieldC C B mc (C3.hermC C B g).r i).poly)] m s mDs,
          C6a.resDivCK C B mc (C3.hermC C B g).r i = some (m, s, mDs) → ∀ Δ ∈ mDs, degWK s Δ = 0 :=
  ⟨fun hrat => degWK_resDivC_zero_of hA g hg (hRT B mc Bi mci δ hD g hg) hrat,
    fun i h2 _ m s mDs h => degWK_resDivCK_zero_of hA g hg (hRT B mc Bi mci δ hD g hg) i h2 m s mDs h⟩

end Risch.GC.C6c
