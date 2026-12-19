import Risch.AlgC.M2.RB.PrinKReadInf
import Risch.AlgC.M1.PrinOrdAll

/-!
# ADR 0058 part B, B3: `prinOfK`'s conditions read the valuations (M2-S11K completeness)

Milestone 1's `PrinKer`, `PrinOrd`, `PrinOrdAll` over `K` (mixed: places from `SuppFacts`, coordinates
in `powBK`): at a listed place the block `condVecK C w t u` vanishes iff `v(vecL u) ≤ exp(−t)`
(`condVecK_zero_iff_val`), and `condAllK` vanishes iff that holds at every listed place with
`t_w = (e_w·A_k + d_w)⁺` (`condAllK_zero_iff`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W}

omit [CharZero K] in
lemma flatMap_zero_iffK {ι : Type*} (L : List ι) (f : ι → List K) :
    (∀ r, (L.flatMap f).getD r 0 = 0) ↔ ∀ i ∈ L, ∀ r, (f i).getD r 0 = 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      refine ⟨fun r => ?_, ih.1 fun r => ?_⟩
      · by_cases hr : r < (f i).length
        · have := h r; rwa [List.getD_append _ _ _ _ hr] at this
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · have := h ((f i).length + r)
        rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
    · rintro ⟨h1, h2⟩ r
      by_cases hr : r < (f i).length
      · rw [List.getD_append _ _ _ _ hr]; exact h1 r
      · rw [List.getD_append_right _ _ _ _ (by omega)]; exact ih.2 h2 _

section Place
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- The conditions at a place with an expansion vanish iff the first `t` coefficients of the true
series do (below the precision). -/
lemma condVecK_zero_iff {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB)
    (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))] (hμm : (tp w.μ).Monic)
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    (t : ℕ) (ht : t ≤ w.ys.length) (u : List (Poly K)) :
    (∀ r, (condVecK C w t u).getD r 0 = 0) ↔
      ∀ k < t, PowerSeries.coeff k (Risch.GC.K.numTrue hmax hε u) = 0 := by
  have hd : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (Fact.out : Irreducible (tp w.μ)).natDegree_pos
  have happ := Risch.GC.K.approx_num hmax hμm hε u
  have hnred : ∀ p : Poly K, nred w.μ p = 0 ↔ ∀ q < w.μ.natDegree, (nred w.μ p).coeff q = 0 := by
    intro p
    refine ⟨fun h q _ => by rw [h, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero],
      fun h => ?_⟩
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    ext q
    rw [Polynomial.coeff_zero, ← CPolynomial.coeff_toPoly]
    by_cases hq : q < w.μ.natDegree
    · exact h q hq
    · rw [CPolynomial.coeff_toPoly, Risch.GC.K.toPoly_nred hμm]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have := Polynomial.natDegree_modByMonic_lt (tp p) hμm (fun h1 =>
        (Fact.out : Irreducible (tp w.μ)).not_isUnit (h1 ▸ isUnit_one))
      rw [← CPolynomial.natDegree_toPoly] at this
      omega
  rw [condVecK_eq_map C w t u hd]
  constructor
  · intro h k hk
    rw [← happ k (by omega), ← Risch.GC.K.ev_nred hμm, (hnred _).2 fun q hq => ?_, map_zero]
    have := h (k * w.μ.natDegree + q)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by nlinarith),
      Option.map_some, Option.getD_some, show (k * w.μ.natDegree + q) / w.μ.natDegree = k by
        rw [show k * w.μ.natDegree + q = q + w.μ.natDegree * k by ring, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt hq, zero_add],
      show (k * w.μ.natDegree + q) % w.μ.natDegree = q by
        rw [show k * w.μ.natDegree + q = q + w.μ.natDegree * k by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hq]] at this
    exact this
  · intro h r
    by_cases hr : r < t * w.μ.natDegree
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
      have hk : r / w.μ.natDegree < t := (Nat.div_lt_iff_lt_mul hd).2 hr
      have h0 : nred w.μ (lget (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
          (r / w.μ.natDegree)) = 0 := by
        rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, happ _ (by omega)]; exact h _ hk
      rw [h0, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

end Place

section Supp
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

/-- **The conditions read the valuation** at a listed place, `t ≤ N`. -/
lemma condVecK_zero_iff_val (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB) (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
    (hi : i < s.fins[k].places.length) (t : ℕ) (ht : t ≤ (s.fins[k].places[i]).ys.length)
    (u : List (Poly K)) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal) :
    (∀ r, (condVecK C (s.fins[k].places[i]) t u).getD r 0 = 0) ↔
      Risch.GC.K.Place.val C (.inl v) (Risch.GC.K.vecL (powBK C.n) C u) ≤ WithZero.exp (-(t : ℤ)) := by
  have hfw := hs.fibs _ (List.getElem_mem hk)
  have hw := (Risch.GC.K.checkFibre_spec hfw).1 _ (List.getElem_mem hi)
  have pcw := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp (s.fins[k].places[i]).μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
  have hvv : v = v0 := (huniq v).1 hv
  subst hvv
  have hεw : Risch.GC.K.IsExpansion C (s.fins[k].places[i]) (RingEquiv.refl _) ε := hε
  rw [condVecK_zero_iff hmax _ (Risch.GC.K.monic_of_lc pcw.μlc) hεw t ht u, M1.coeff_zero_iff_orderTop,
    hbr, neg_neg]
  rw [Risch.GC.K.numTrue, Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one,
    Risch.GC.K.ofPS_sigma]
  rfl

/-- The number of conditions at place `i` of fibre `k`. -/
def tWK (s : Risch.GC.K.WSuppK K W) (mD : Mults) (k i : ℕ) : ℕ :=
  ((((clearExpK (s.fins.getD k default) (mD.fin.getD k []) *
    ((s.fins.getD k default).places.getD i default).e : ℕ) : ℤ) + (mD.fin.getD k []).getD i 0).toNat)

/-- **All the conditions read the valuations.** -/
theorem condAllK_zero_iff (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPKFin s mD = true) (u : List (Poly K)) :
    (∀ r, (condAllK C s mD u).getD r 0 = 0) ↔
      ∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal →
          Risch.GC.K.Place.val C (.inl v) (Risch.GC.K.vecL (powBK C.n) C u) ≤
            WithZero.exp (-(tWK s mD k i : ℤ)) := by
  obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hm
  unfold condAllK
  rw [flatMap_zero_iffK, M1.forall_mem_zip_iff hl1.symm]
  have hp1 := hp
  unfold precPKFin at hp1
  rw [List.all_eq_true, M1.forall_mem_zip_iff hl1.symm] at hp1
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hdl : (mD.fin[k]'(hl1 ▸ hk)).length = s.fins[k].places.length := by
    have := hl2 k hk
    rwa [List.getD_eq_getElem _ _ (hl1 ▸ hk)] at this
  have hpk := hp1 k hk
  simp only at hpk ⊢
  rw [flatMap_zero_iffK, M1.forall_mem_zip_iff hdl.symm]
  rw [List.all_eq_true, M1.forall_mem_zip_iff hdl.symm] at hpk
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hpi := hpk i hi
  simp only [decide_eq_true_eq] at hpi
  have htW : tWK s mD k i = ((((clearExpK s.fins[k] mD.fin[k] * (s.fins[k].places[i]).e : ℕ) : ℤ) +
      mD.fin[k][i]).toNat) := by
    simp only [tWK, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hl1 ▸ hk),
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hdl ▸ hi)]
  rw [htW]
  have ht : ((((clearExpK s.fins[k] mD.fin[k] * (s.fins[k].places[i]).e : ℕ) : ℤ) +
      mD.fin[k][i]).toNat) ≤ (s.fins[k].places[i]).ys.length := by omega
  constructor
  · intro h v hv
    exact (condVecK_zero_iff_val hs hmax k hk i hi _ ht u v hv).1 h
  · intro h
    have hfw := hs.fibs _ (List.getElem_mem hk)
    obtain ⟨v, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
    have hv : Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal := (huniq v).2 rfl
    exact (condVecK_zero_iff_val hs hmax k hk i hi _ ht u v hv).2 (h v hv)

end Supp

end Risch.AlgC.M2
