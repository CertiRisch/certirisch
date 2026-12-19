import Risch.AlgC.M2.RB.PrinKAux
import Risch.AlgC.M1.PrinBwd

/-!
# ADR 0058 part B, B3: `prinOfK`'s kernel gives generators (M2-S11K completeness)

Milestone 1's `PrinMat`, `PrinFwd` and `PrinBwd` over `K`: `prinOfK`'s matrix applied to `v` is
`condAllK` of `combUK v` (`mulVec_prinMatK`); a principal divisor gives a nonzero kernel vector
(`prinOfK_kernel_ne`); `L(0) = K` (`eq_const_of_noPolesK`: a function with no poles is a constant,
from the value at infinity); so any nonzero kernel vector is `δ·q·a`, `q ∈ K*` (`prinOfK_gen`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear Polynomial IsDedekindDomain Matrix

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W}

/-- `prinOfK`'s matrix. -/
def prinMatK (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) (us : List (ℕ × ℕ)) :
    Matrix (Fin (condAllK C s mD ((List.range C.n).map fun _ => 0)).length) (Fin us.length) K :=
  fun r c => ((us.map fun c => condAllK C s mD (monoUK C.n c.1 c.2)).getD c []).getD r 0

/-- Extending a `Fin`-indexed vector by zero. -/
def extVK {k : ℕ} (v : Fin k → K) : ℕ → K := fun c => if h : c < k then v ⟨c, h⟩ else 0

omit [CharZero K] in
lemma find_kernelF_isSomeK {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) (x : Fin k → K) (hx : A *ᵥ x = 0)
    (hx0 : x ≠ 0) : ((kernelF m k A).find? fun v => decide (v ≠ 0)).isSome := by
  rw [List.find?_isSome]
  by_contra hno
  push Not at hno
  have hall : ∀ v ∈ kernel m k A, v = 0 := by
    intro v hv; rw [← kernelF_eq] at hv; simpa using hno v hv
  have := (kernel_spec m k A).2 x hx
  have hsub : {v | v ∈ kernel m k A} ⊆ (⊥ : Submodule K (Fin k → K)) := fun v hv => by
    simp [hall v hv]
  exact hx0 (by simpa using (Submodule.span_le.2 hsub) this)

omit [CharZero K] in
lemma combUK_congr (n : ℕ) (us : List (ℕ × ℕ)) (v v' : ℕ → K) (h : ∀ c < us.length, v c = v' c) :
    combUK n us v = combUK n us v' := by
  unfold combUK
  exact List.foldl_ext _ _ _ fun acc c hc => by rw [h c (List.mem_range.1 hc)]

section Supp
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma mulVec_prinMatK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C)
    (mD : Mults) (hp : precPK C s mD = true) (us : List (ℕ × ℕ)) (v : Fin us.length → K) (r) :
    (prinMatK C s mD us *ᵥ v) r = (condAllK C s mD (combUK C.n us (extVK v))).getD r 0 := by
  obtain ⟨hL1, hL⟩ := linL_condAllK hs hc.hmax mD (precPKFin_of hp) us
  rw [hL]
  simp only [Matrix.mulVec, dotProduct, prinMatK]
  rw [← Fin.sum_univ_eq_sum_range (fun c => extVK v c * _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [extVK, c.2, dite_true, Fin.eta]
  rw [mul_comm]
  congr 2
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem _ _ c.2]

/-- **A principal divisor gives a nonzero kernel vector.** -/
theorem prinOfK_kernel_ne (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPK C s mD = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a) :
    ∃ x : Fin (M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree
        (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (mD.inf.getD 0 0)).length → K,
      prinMatK C s mD _ *ᵥ x = 0 ∧ x ≠ 0 := by
  classical
  set δ := piPow (s.fins.map (·.π)) (aexpOfK s mD) with hδdef
  set dinf := mD.inf.getD 0 0 with hdinf
  set us := M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree δ.natDegree dinf with hus
  have hlenA := aexpOfK_length hm
  have hδ : tp δ ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  obtain ⟨u0, hu0, hdeg'⟩ := exists_clearedK hs hc mD hm E a hE ha
  set z0 := ιA (tp δ) * a with hz0
  have hz00 : z0 ≠ 0 := mul_ne_zero hδA ha.1
  set x0 : ℕ → K := fun c => (tp (lget u0 (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2 with hx0
  have hrep := combUK_coeffs (n := C.n) (m := ((Risch.GC.K.superF C).getD 0).natDegree)
    (dδ := δ.natDegree) (dinf := dinf) u0 hdeg'
  have hvec : Risch.GC.K.vecL (powBK C.n) C (combUK C.n us x0) = z0 := by
    rw [← hu0, Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB]
    exact Finset.sum_congr rfl fun k hk => by rw [hrep k (Finset.mem_range.1 hk)]
  refine ⟨fun c => x0 c, ?_, ?_⟩
  · funext r
    rw [mulVec_prinMatK hs hc mD hp, Pi.zero_apply,
      combUK_congr C.n us _ x0 fun c hc => by simp [extVK, hc]]
    refine (condAllK_zero_iff hs hc.hmax mD hm (precPKFin_of hp) _).2 (fun k hk i hi v hv => ?_) r
    rw [hvec, hz0]
    have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s mD) hlenA v hv
    have h2 := val_a_eqK mD E a hE ha (.inl v)
    rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v hv] at h2
    have h3 := tWK_eq hs mD hm k hk i hi
    simp only [Risch.GC.K.Place.val] at h1 h2 ⊢
    rw [Valuation.map_mul, h1, h2, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  · intro h0
    apply hz00
    rw [← hvec, Risch.GC.K.vecL_powB]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hzero : tp (lget (combUK C.n us x0) k) = 0 := by
      ext j
      rw [coeff_combUK C.n us x0 k j (Finset.mem_range.1 hk), coeff_zero]
      refine Finset.sum_eq_zero fun c hc => ?_
      have := congrFun h0 ⟨c, Finset.mem_range.1 hc⟩
      simp only [Pi.zero_apply] at this
      simp [this]
    rw [hzero, map_zero, zero_mul]

/-- **`L(0) = K`**: a function with no poles is a constant (from the value at infinity). -/
lemma eq_const_of_noPolesK (hc : PowCtx C) (z : FF C)
    (hfin : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), v.valuation (FF C) z ≤ 1)
    (hinf : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) z ≤ 1) :
    ∃ q : K, z = ιA (Polynomial.C q) := by
  classical
  obtain ⟨f, hf, hd2, hgcd, -, gw, hgw⟩ := hc.ex
  have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  have hzint : z ∈ integralClosure (Polynomial K) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z hfin
    rw [← hy]; exact y.2
  obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords_of hc.hmax hc.hspan z hzint
  by_cases hpos : ∃ k < C.n, tp (lget u k) ≠ 0 ∧ (1 ≤ k ∨ 1 ≤ (lget u k).natDegree)
  · exfalso
    obtain ⟨k, hk, hk0, hcond⟩ := hpos
    have hk0' : lget u k ≠ 0 := fun h => hk0 (by rw [h, CPolynomial.toPoly_zero])
    obtain ⟨w⟩ := Risch.G5.K.exists_infPlace'K C
    obtain ⟨k₀, -, -, hmax, hvv⟩ := vInf_vecL f hf hgcd gw hgw w u ⟨k, hk, hk0'⟩
    have h1 := hmax k hk hk0'
    have h0 := hinf w
    rw [← Risch.G5.K.vInf_applyK, ← hu, hvv, ← WithZero.exp_zero, WithZero.exp_le_exp] at h0
    have hle : C.n * (lget u k₀).natDegree + f.natDegree * k₀ = 0 := by omega
    rcases hcond with hk1 | hd1
    · have : 2 * 1 ≤ f.natDegree * k := Nat.mul_le_mul hd2 hk1
      omega
    · have : 2 * 1 ≤ C.n * (lget u k).natDegree := Nat.mul_le_mul hn2 hd1
      omega
  · push Not at hpos
    refine ⟨(tp (lget u 0)).coeff 0, ?_⟩
    rw [← hu, Risch.GC.K.vecL_powB, Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one]
      congr 1
      by_cases h0 : tp (lget u 0) = 0
      · rw [h0]; simp
      · have hd := hpos 0 (by omega) h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (p := tp (lget u 0))
          (by rw [← CPolynomial.natDegree_toPoly]; omega)]
        simp
    · intro k hk hk0
      by_cases h0 : tp (lget u k) = 0
      · rw [h0, map_zero, zero_mul]
      · exact absurd (hpos k (Finset.mem_range.1 hk) h0) (by omega)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma val_vecL_le_oneK (hc : PowCtx C) (u : List (Poly K)) (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    v.valuation (FF C) (Risch.GC.K.vecL (powBK C.n) C u) ≤ 1 := by
  rw [show Risch.GC.K.vecL (powBK C.n) C u =
    algebraMap (Risch.GC.K.OC C) (FF C) (Risch.GC.K.zOC hc.hmax u) from rfl,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

lemma vecL_nilK : Risch.GC.K.vecL (powBK C.n) C [] = 0 := by
  rw [Risch.GC.K.vecL_powB]
  exact Finset.sum_eq_zero fun k _ => by
    rw [show lget ([] : List (Poly K)) k = 0 from rfl, CPolynomial.toPoly_zero, map_zero, zero_mul]

lemma condAllK_zero_of_ker (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C) (mD : Mults)
    (hp : precPK C s mD = true) (us : List (ℕ × ℕ)) (v : Fin us.length → K)
    (hv : prinMatK C s mD us *ᵥ v = 0) (r : ℕ) :
    (condAllK C s mD (combUK C.n us (extVK v))).getD r 0 = 0 := by
  obtain ⟨hL1, -⟩ := linL_condAllK hs hc.hmax mD (precPKFin_of hp) us
  by_cases hr : r < (condAllK C s mD ((List.range C.n).map fun _ => 0)).length
  · have := congrFun hv ⟨r, hr⟩
    rwa [mulVec_prinMatK hs hc mD hp] at this
  · rw [List.getD_eq_default]
    rw [hL1 _ ((List.range C.n).map fun _ => 0)]; omega

/-- **A nonzero kernel vector is a generator** (times a nonzero constant). -/
theorem prinOfK_gen (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPK C s mD = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a)
    (v : Fin (M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree
        (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (mD.inf.getD 0 0)).length → K)
    (hv : prinMatK C s mD _ *ᵥ v = 0) (hv0 : v ≠ 0) :
    ∃ q : K, q ≠ 0 ∧ Risch.GC.K.vecL (powBK C.n) C (combUK C.n (M1.unknowns C.n
        ((Risch.GC.K.superF C).getD 0).natDegree (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree
        (mD.inf.getD 0 0)) (extVK v)) =
      ιA (tp (piPow (s.fins.map (·.π)) (aexpOfK s mD))) * (ιA (Polynomial.C q) * a) := by
  classical
  revert v
  set δ := piPow (s.fins.map (·.π)) (aexpOfK s mD) with hδdef
  set dinf := mD.inf.getD 0 0 with hdinf
  set us := M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree δ.natDegree dinf with hus
  intro v hv hv0
  set u := combUK C.n us (extVK v) with hudef
  have hlenA := aexpOfK_length hm
  have hδ : tp δ ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  have hvals := (condAllK_zero_iff hs hc.hmax mD hm (precPKFin_of hp) u).1 (condAllK_zero_of_ker hs hc mD hp us v hv)
  have hune : Risch.GC.K.vecL (powBK C.n) C u ≠ 0 := by
    obtain ⟨c, hc'⟩ := Function.ne_iff.1 hv0
    have hx := coeff_combUK_getElem (n := C.n) (extVK v) c.1 c.2
    have hi := ((M1.mem_unknowns _ _ _ _ _).1 (List.getElem_mem c.2)).1
    simp only [extVK, c.2, dite_true, Fin.eta] at hx
    intro h0
    have := Risch.GC.K.lget_eq_of_vecL_eq hc.hmax (h0.trans vecL_nilK.symm) _ hi
    rw [← hudef] at hx
    rw [this, show lget ([] : List (Poly K)) _ = 0 from rfl, CPolynomial.toPoly_zero, coeff_zero] at hx
    exact hc' hx.symm
  set y := Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ) * a⁻¹ with hy
  have hyu : Risch.GC.K.vecL (powBK C.n) C u = y * ιA (tp δ) * a := by
    rw [hy]; field_simp [ha.1, hδA]
  have hfin : ∀ v' : HeightOneSpectrum (Risch.GC.K.OC C), v'.valuation (FF C) y ≤ 1 := by
    intro v'
    by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v'.asIdeal
    · obtain ⟨k, hk, i, hi, hv'⟩ := hn
      have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s mD) hlenA v' hv'
      have h2 := val_a_eqK mD E a hE ha (.inl v')
      rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v' hv'] at h2
      have h3 := tWK_eq hs mD hm k hk i hi
      have h4 := hvals k hk i hi v' hv'
      simp only [Risch.GC.K.Place.val] at h1 h2 h4
      rw [hyu, Valuation.map_mul, Valuation.map_mul, h1, h2, mul_assoc, ← WithZero.exp_add] at h4
      refine M1.le_one_of_mul_exp (h4.trans (le_of_eq ?_))
      congr 1; omega
    · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w v'.asIdeal := by
        intro fw hfw w hw hP
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hn ⟨k, hk, i, hi, hP⟩
      have h2 := val_a_eqK mD E a hE ha (.inl v')
      rw [Risch.GC.K.wdivFun_inl_zero C v' hun] at h2
      simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
      have h1 := Risch.GC.K.val_piPow_unlisted hs.fin s.fins hs.fibs (aexpOfK s mD) v' hun
      simp only [Risch.GC.K.Place.val] at h1
      have := val_vecL_le_oneK hc u v'
      rwa [hyu, Valuation.map_mul, Valuation.map_mul, h1, h2, mul_one, mul_one] at this
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_oneK hs hc]; exact Nat.one_pos
  obtain ⟨w, huniq, hPw⟩ := inf_setupK hs hc hi0
  have hinf : ∀ w' : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w') y ≤ 1 := by
    intro w'
    rw [huniq w']
    have hu0ne := vecL_ne_zero_iffK u hune
    have hdeg := (degBnd_iffK hc w δ hδ u hu0ne dinf).2 (fun k hk hk0 => by
      rw [CPolynomial.natDegree_toPoly]
      exact deg_combUK_le (extVK v) k hk fun h => hk0 ((CPolynomial.toPoly_eq_zero_iff _).1 h))
    have h2 := val_a_eqK mD E a hE ha (.inr w)
    rw [Risch.GC.K.wdivFun_inr_of C hs hm 0 hi0 w hPw] at h2
    rw [show Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ) = y * a by rw [hyu]; field_simp [hδA]] at hdeg
    simp only [Risch.GC.K.Place.val, map_mul] at hdeg h2 ⊢
    rw [h2] at hdeg
    exact M1.le_one_of_mul_exp hdeg
  obtain ⟨q, hq⟩ := eq_const_of_noPolesK hc y hfin hinf
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    apply hune
    rw [hyu, hq, Polynomial.C_0, map_zero, zero_mul, zero_mul]
  · rw [hyu, hq]; ring

end Supp

end Risch.AlgC.M2
