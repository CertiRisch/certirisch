import Risch.AlgC.M3.GCertG1Read

/-!
# ADR 0060 stage S5b2: progress of `gcertOf3`'s loop (§11ak step 3, Hess's step)

A kernel vector `c` of the band matrix `Ψ∞` (at valid reads) makes `Σ cₜ x^{dₜ} vₜ` gain `e` at every place at infinity
(`band_rows_inf_rev`, the converse of `band_rows_zero_inf`, through `blocks_of_rows`), so the updated column `k` (the
pivot) is valid at `d_k + 1` (`progress`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **Rows to blocks:** if `c` kills every row of the concatenation of fixed-length blocks, it kills every row of every
block (the converse of `rows_zero_of_blocks`). -/
lemma blocks_of_rows {K : Type*} [Field K] {ι : Type*} (ps : List ι) (g : ι → ℕ → List K) (ℓ : ι → ℕ)
    (hℓ : ∀ p ∈ ps, ∀ b, (g p b).length = ℓ p) (c : ℕ → K) (S : Finset ℕ)
    (h : ∀ q, ∑ b ∈ S, c b * (ps.flatMap fun p => g p b).getD q 0 = 0) :
    ∀ p ∈ ps, ∀ q, ∑ b ∈ S, c b * (g p b).getD q 0 = 0 := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    have hp := hℓ p (List.mem_cons_self ..)
    intro p' hp' q
    rcases List.mem_cons.1 hp' with rfl | hp'
    · by_cases hq : q < ℓ p'
      · have := h q
        simp only [List.flatMap_cons] at this
        refine (Finset.sum_congr rfl fun b _ => ?_).trans this
        rw [List.getD_append _ _ _ _ (by rw [hp b]; exact hq)]
      · exact Finset.sum_eq_zero fun b _ => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hp b]; omega)]; simp
    · refine ih (fun p'' hp'' => hℓ p'' (List.mem_cons_of_mem _ hp'')) (fun q' => ?_) p' hp' q
      have := h (q' + ℓ p)
      simp only [List.flatMap_cons] at this
      refine (Finset.sum_congr rfl fun b _ => ?_).trans this
      rw [List.getD_append_right _ _ _ _ (by rw [hp b]; omega), hp b, Nat.add_sub_cancel]

lemma ratC (D : Curve) [Fact (Irreducible D.toPolyK)] (x : ℚ) :
    algebraMap ℚ[X] (FF D) (Polynomial.C x) = (x : FF D) := by
  rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply ℚ ℚ[X], eq_ratCast]

section Band

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck C.atInf Bi pX w)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

lemma phiInf_C (x : ℚ) : phiInf C (ιA (Polynomial.C x)) = ιI (Polynomial.C x) := by
  rw [ratC, ratC, map_ratCast]

include hμm pc hε in
/-- **The converse of `band_rows_zero_inf`** (Hess's step at one place): if every `bs b` has order `≥ −m` and `c` kills
the band rows, then `Σ c_b bs_b` has order `≥ −m + e` (given the band's precision). -/
lemma band_rows_inf_rev (S : ℤ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0) {m : ℤ}
    (hok : (w.e : ℤ) * S - m + w.e ≤ w.ys.length) (Sset : Finset ℕ) (c : ℕ → ℚ) (bs : ℕ → FF C)
    (as : ℕ → List PQ)
    (hid : ∀ b ∈ Sset, phiInf C (bs b) * xF C.atInf ^ S * ιI Qt = vecL (powB C.atInf.n) C.atInf (as b))
    (hlow : ∀ b ∈ Sset, ((-m : ℤ) : WithTop ℤ) ≤ (ε (phiInf C (bs b))).orderTop)
    (hrows : ∀ r < w.e, ∀ q, ∑ b ∈ Sset, c b *
      (resCoords w.μ (iget (infBand C S w m (as b)).2.1 ((infBand C S w m []).1 + r))).getD q 0 = 0) :
    ((-m + w.e : ℤ) : WithTop ℤ) ≤ (ε (phiInf C (∑ b ∈ Sset, ιA (Polynomial.C (c b)) * bs b))).orderTop := by
  set T := max (w.M + 1) (w.ys.length + 1)
  have hone : ∀ b ∈ Sset, ε (phiInf C (bs b)) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) =
      HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (numP hε (as b)) :=
    fun b hb => by rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid b hb, eps_vecL_powB]
  have hcomb : ε (phiInf C (∑ b ∈ Sset, ιA (Polynomial.C (c b)) * bs b)) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) =
      HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (∑ b ∈ Sset, rhoW w (Polynomial.C (c b)) * numP hε (as b)) := by
    rw [map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_mul, map_mul, phiInf_C, mul_assoc, hone b hb, eps_algebraMap hε, ← map_mul]
  have hden := orderTop_den hε pc S Qt hQ0
  refine (orderTop_iff_of_mulL hden hcomb (-m + w.e)).2 fun j hj => ?_
  have hterm : ∀ b, PowerSeries.coeff j (rhoW w (Polynomial.C (c b)) * numP hε (as b)) =
      algebraMap ℚ (Kμ w.μ) (c b) * PowerSeries.coeff j (numP hε (as b)) := fun b => by
    simp only [rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
    exact rfl
  rw [map_sum, Finset.sum_congr rfl fun b _ => hterm b]
  by_cases hlo : (j : ℤ) < w.e * S - m
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [(orderTop_iff_of_mulL hden (hone b hb) (-m)).1 (hlow b hb) j (by omega), mul_zero]
  have hjN : j < w.ys.length := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (j : ℤ) = w.e * S - m + r := ⟨(j - (w.e * S - m)).toNat, by omega⟩
  have hre : r < w.e := by omega
  set p : ℕ → ℚ[X] := fun b => tp (lget (w.elemSeries C.atInf (powB C.atInf.n) T (as b)).1 j) with hpdef
  have happ : ∀ b, PowerSeries.coeff j (numP hε (as b)) = AdjoinRoot.mk (tp w.μ) (p b) := fun b => by
    rw [← approx_numP hμm hε (T := T) (by omega) (as b) j hjN, ev_apply]
  have hget : ∀ b, iget (infBand C S w m (as b)).2.1 ((infBand C S w m []).1 + r) =
      lget (w.elemSeries C.atInf (powB C.atInf.n) T (as b)).1 j := fun b => by
    show iget (w.elemSeries C.atInf (powB C.n) T (as b)).1 ((w.e : ℤ) * S - m + r) = _
    simp only [iget]; rw [if_neg (by omega), show ((w.e : ℤ) * S - m + r).toNat = j by omega]; rfl
  rw [Finset.sum_congr rfl fun b _ => by rw [happ b]]
  rw [show ∑ b ∈ Sset, algebraMap ℚ (Kμ w.μ) (c b) * AdjoinRoot.mk (tp w.μ) (p b) =
      AdjoinRoot.mk (tp w.μ) (∑ b ∈ Sset, Polynomial.C (c b) * p b) by
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul, AdjoinRoot.mk_C]; rfl]
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hμm]
  refine Polynomial.ext fun q => ?_
  rw [Polynomial.coeff_zero]
  by_cases hq : q < (tp w.μ).natDegree
  · have h := hrows r hre q
    rw [Finset.sum_congr rfl fun b _ => by
      rw [resCoords_getD, hget b, if_pos (by rw [CPolynomial.natDegree_toPoly]; exact hq), GC.toPoly_nred hμm]] at h
    rw [sum_modByMonic, Polynomial.finsetSum_coeff, ← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_eq_C_mul, smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]
  · have hμ1 : 0 < (tp w.μ).natDegree := by
      have := (Fact.out : Irreducible (tp w.μ)).natDegree_pos; exact this
    apply Polynomial.coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le (degree_modByMonic_lt _ hμm) ?_
    rw [Polynomial.degree_eq_natDegree hμm.ne_zero]
    exact_mod_cast (not_lt.1 hq)

end Band

/-! ### The updated column -/

section Col

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma lget_colN_q (N : Mat) (n j l : ℕ) (hl : l < n) : lget (colN N n j) l = mget N l j := by
  simp [lget, colN, List.getD_eq_getElem?_getD, hl]

lemma colElt_colUpd_ne (N : Mat) (c : Fin C.n → ℚ) (d : List ℤ) (k j : ℕ) (hj : j < C.n) (hjk : j ≠ k) (i : ℤ) :
    colElt C (colUpd C.n N c d k) j i = colElt C N j i := by
  unfold colElt
  congr 1
  rw [vecL_powB, vecL_powB]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  rw [lget_colN_q _ _ _ _ hl, lget_colN_q _ _ _ _ hl, colUpd, mget_tab _ _ _ _ hl hj, if_neg hjk]

/-- The updated column: `vₖ′ = Σₜ cₜ x^{(dₜ−dₖ)₊} vₜ`. -/
lemma vecL_colUpd_k (N : Mat) (c : Fin C.n → ℚ) (d : List ℤ) (k : ℕ) (hk : k < C.n) :
    vecL (powB C.n) C (colN (colUpd C.n N c d k) C.n k) = ∑ t ∈ Finset.range C.n,
      ιA (Polynomial.C (cc C.n c t)) * xF C ^ (d.getD t 0 - d.getD k 0).toNat * vecL (powB C.n) C (colN N C.n t) := by
  simp_rw [vecL_powB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  rw [lget_colN_q _ _ _ _ hl, colUpd, mget_tab _ _ _ _ hl hk, if_pos rfl, toPoly_list_sum, List.map_map,
    Risch.GC.list_sum_range, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [lget_colN_q _ _ _ _ hl]
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, tp_pC, toPoly_pX_pow, map_mul, map_pow,
    ← xF_eq_algebraMap]
  rw [show (if h : t < C.n then c ⟨t, h⟩ else 0) = cc C.n c t from rfl]
  ring

end Col

/-! ### Progress -/

section Progress

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)
  (hS : kumSqf C = true) {P : ℕ} (hW : W = fibreInfAt3 C P) (hP : precD C mD ≤ P)
  (hm0 : ∀ k < W.places.length, 0 ≤ mD.inf.getD k 0)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

include hs hm hD in
/-- The updated matrix keeps the reads valid. -/
lemma valid_colUpd {N : Mat} {d : List ℤ} (hv : Valid C D N d) (c : Fin C.n → ℚ) (k : ℕ) (hk : k < C.n)
    (hpiv : ∀ t < C.n, cc C.n c t ≠ 0 → d.getD k 0 ≤ d.getD t 0) :
    Valid C D (colUpd C.n N c d k) d ∧
      colElt C (colUpd C.n N c d k) k (d.getD k 0) =
        ∑ t ∈ Finset.range C.n, ιA (Polynomial.C (cc C.n c t)) * colElt C N t (d.getD t 0) := by
  have hx : xF C ≠ 0 := xF_ne_zero C
  have hcol : colElt C (colUpd C.n N c d k) k (d.getD k 0) =
      ∑ t ∈ Finset.range C.n, ιA (Polynomial.C (cc C.n c t)) * colElt C N t (d.getD t 0) := by
    unfold colElt
    rw [vecL_colUpd_k N c d k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hct : cc C.n c t = 0
    · simp [hct]
    · have hle := hpiv t (Finset.mem_range.1 ht) hct
      rw [show xF C ^ (d.getD t 0) = xF C ^ (d.getD k 0) * xF C ^ (d.getD t 0 - d.getD k 0).toNat by
        rw [← zpow_natCast, ← zpow_add₀ hx, Int.toNat_of_nonneg (by omega)]; ring_nf]
      ring
  refine ⟨fun j hj => ?_, hcol⟩
  by_cases hjk : j = k
  · subst hjk
    rw [hcol]
    exact inL_sum _ _ fun t ht => by rw [ratC]; exact inL_smul (hv t (Finset.mem_range.1 ht)) _
  · rw [colElt_colUpd_ne N c d k j hj hjk]; exact hv j hj

include hs hm hD hS hW hP hm0 in
/-- **Progress (Hess's step):** at valid reads `d`, a kernel vector `c` of `Ψ∞` makes the pivot column valid at
`d_k + 1`. -/
theorem progress (N : Mat) (hne : ∀ j < C.n, vecL (powB C.n) C (colN N C.n j) ≠ 0) (d : List ℤ)
    (hv : Valid C D N d) (c : Fin C.n → ℚ) (k : ℕ) (hk : k < C.n)
    (hpiv : ∀ t < C.n, cc C.n c t ≠ 0 → d.getD k 0 ≤ d.getD t 0)
    (hker : ∀ q : Fin C.n, ∑ j : Fin C.n, c j *
      ((psiInf C (infCoords C (powB C.n) N 1 d).1 (infCoords C (powB C.n) N 1 d).2 W mD.inf).getD j []).getD q 0
        = 0) :
    inL D (colElt C (colUpd C.n N c d k) k (d.getD k 0 + 1)) := by
  classical
  obtain ⟨-, hcol⟩ := valid_colUpd hs hm hD hv c k hk hpiv
  have hx : xF C ≠ 0 := xF_ne_zero C
  set z := ∑ t ∈ Finset.range C.n, ιA (Polynomial.C (cc C.n c t)) * colElt C N t (d.getD t 0) with hz
  have hxz : colElt C (colUpd C.n N c d k) k (d.getD k 0 + 1) = xF C * z := by
    rw [← hcol]; unfold colElt; rw [zpow_add₀ hx, zpow_one]; ring
  rw [hxz]
  set SA := infCoords C (powB C.n) N 1 d with hSA
  set Q : PQ := 1 * denExcept (powB C.n) C.n C.n
  have hQ : CPolynomial.toPoly Q ≠ 0 := by
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_one, one_mul]; exact toPoly_denAll_ne_zero hs.fin
  have hQ0 := coeff_zero_recip Q hQ
  have hδ : CPolynomial.toPoly (1 : PQ) ≠ 0 := by rw [CPolynomial.toPoly_one]; exact one_ne_zero
  have hid : ∀ t ∈ Finset.range C.n, phiInf C (colElt C N t (d.getD t 0)) * xF C.atInf ^ SA.1 *
      algebraMap ℚ[X] (FF C.atInf) (CPolynomial.toPoly (recip Q Q.natDegree)) =
      vecL (powB C.atInf.n) C.atInf (SA.2.getD t []) := fun t ht => by
    have := phiInf_basis C hs.fin N 1 hδ d t (Finset.mem_range.1 ht)
    rw [CPolynomial.toPoly_one, map_one, div_one] at this
    exact this
  have hms : mD.inf.length = W.places.length := by
    simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
  -- the kernel, row by row
  have hAs : SA.2.length = C.n := by simp [SA, infCoords]
  have hlenB : ∀ (wm : PlaceW × ℤ) (a : List PQ), ((List.range wm.1.e).flatMap fun r : ℕ =>
      resCoords wm.1.μ (iget (infBand C SA.1 wm.1 wm.2 a).2.1 ((infBand C SA.1 wm.1 wm.2 []).1 + (r : ℤ)))).length =
      wm.1.e * wm.1.μ.natDegree := fun wm a => by
    rw [List.length_flatMap]; simp [length_resCoords, List.sum_replicate, List.map_const']
  have hsumef : (W.places.map fun w => w.e * w.μ.natDegree).sum = C.n := by
    have := (checkFibre_spec hs.fibInf).2.1
    rw [hs.piInf, show (pX : PQ).natDegree = 1 by
      rw [CPolynomial.natDegree_toPoly, toPoly_pX, Polynomial.natDegree_X]] at this
    simp only [Nat.div_one] at this
    exact this
  have hrowlen : ∀ a : List PQ, ((W.places.zip mD.inf).flatMap fun wm => (List.range wm.1.e).flatMap fun r : ℕ =>
      resCoords wm.1.μ (iget (infBand C SA.1 wm.1 wm.2 a).2.1 ((infBand C SA.1 wm.1 wm.2 []).1 + (r : ℤ)))).length =
      C.n := fun a => by
    rw [List.length_flatMap, ← hsumef]
    simp only [hlenB]
    congr 1
    have hz : (W.places.zip mD.inf).map Prod.fst = W.places := List.map_fst_zip (by omega)
    conv_rhs => rw [← hz, List.map_map]
    rfl
  have hrows0 : ∀ q, ∑ t ∈ Finset.range C.n, cc C.n c t * ((W.places.zip mD.inf).flatMap fun wm =>
      (List.range wm.1.e).flatMap fun r : ℕ => resCoords wm.1.μ (iget (infBand C SA.1 wm.1 wm.2 (SA.2.getD t [])).2.1
        ((infBand C SA.1 wm.1 wm.2 []).1 + (r : ℤ)))).getD q 0 = 0 := by
    intro q
    by_cases hq : q < C.n
    · have h1 := hker ⟨q, hq⟩
      have e : ∑ j : Fin C.n, c j * ((psiInf C SA.1 SA.2 W mD.inf).getD j []).getD q 0 =
          ∑ t ∈ Finset.range C.n, cc C.n c t * ((psiInf C SA.1 SA.2 W mD.inf).getD t []).getD q 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp [cc, j.2]
      rw [show ((⟨q, hq⟩ : Fin C.n) : ℕ) = q from rfl, e] at h1
      refine (Finset.sum_congr rfl fun t ht => ?_).trans h1
      have ht := Finset.mem_range.1 ht
      rw [psiInf_eq, List.getD_eq_getElem?_getD (l := List.map _ SA.2), List.getElem?_map,
        List.getElem?_eq_getElem (by omega : t < SA.2.length), Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD (l := SA.2), List.getElem?_eq_getElem (by omega : t < SA.2.length),
        Option.getD_some]
    · exact Finset.sum_eq_zero fun t _ => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hrowlen]; omega)]; simp
  refine (listed_iff hs hm hD _).1 fun p hp v hv' => ?_
  obtain ⟨v₀, ε, hε, -, huniq, hval, -⟩ := fibre_place (biInf C) (mcInf C) hs.inf W hs.fibInf ⟨p, hp⟩
  have pc : PlaceCheck C.atInf (biInf C) pX (W.places.get ⟨p, hp⟩) := by
    have := placeCheck_of ((checkFibre_spec hs.fibInf).1 (W.places.get ⟨p, hp⟩) (List.get_mem _ _))
    rwa [hs.piInf] at this
  have : Fact (Irreducible (CPolynomial.toPoly (W.places.get ⟨p, hp⟩).μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm : (CPolynomial.toPoly (W.places.get ⟨p, hp⟩).μ).Monic := monic_of_checkIrrQZ pc.μIrr
  rw [(huniq v).1 hv', hval]
  -- the band rows at place `p`
  have hwm : (W.places.get ⟨p, hp⟩, mD.inf.getD p 0) ∈ W.places.zip mD.inf := by
    rw [List.mem_iff_getElem]
    refine ⟨p, by simp [hms, hp], ?_⟩
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms ▸ hp : p < mD.inf.length)]
  have hblk := blocks_of_rows (W.places.zip mD.inf) (fun wm t => (List.range wm.1.e).flatMap fun r : ℕ =>
      resCoords wm.1.μ (iget (infBand C SA.1 wm.1 wm.2 (SA.2.getD t [])).2.1 ((infBand C SA.1 wm.1 wm.2 []).1 + (r : ℤ))))
    (fun wm => wm.1.e * wm.1.μ.natDegree) (fun wm _ t => hlenB wm _) (cc C.n c) (Finset.range C.n) hrows0 _ hwm
  have hrows : ∀ r < (W.places.get ⟨p, hp⟩).e, ∀ q, ∑ t ∈ Finset.range C.n, cc C.n c t *
      (resCoords (W.places.get ⟨p, hp⟩).μ (iget (infBand C SA.1 (W.places.get ⟨p, hp⟩) (mD.inf.getD p 0)
        (SA.2.getD t [])).2.1 ((infBand C SA.1 (W.places.get ⟨p, hp⟩) (mD.inf.getD p 0) []).1 + r))).getD q 0 = 0 :=
    fun r hr q => blocks_of_rows (List.range (W.places.get ⟨p, hp⟩).e) (fun r t => resCoords (W.places.get ⟨p, hp⟩).μ
        (iget (infBand C SA.1 (W.places.get ⟨p, hp⟩) (mD.inf.getD p 0) (SA.2.getD t [])).2.1
          ((infBand C SA.1 (W.places.get ⟨p, hp⟩) (mD.inf.getD p 0) []).1 + (r : ℤ))))
      (fun _ => (W.places.get ⟨p, hp⟩).μ.natDegree) (fun _ _ _ => length_resCoords _ _) (cc C.n c)
      (Finset.range C.n) hblk r (List.mem_range.2 hr) q
  -- each column is valid at `p`
  have hlow : ∀ t ∈ Finset.range C.n, ((-(mD.inf.getD p 0) : ℤ) : WithTop ℤ) ≤
      (ε (phiInf C (colElt C N t (d.getD t 0)))).orderTop := fun t ht => by
    have := (listed_iff hs hm hD _).2 (hv t (Finset.mem_range.1 ht)) p hp v₀ ((huniq v₀).2 rfl)
    exact (hval _ _).1 this
  have hprec := prec_of_valid hs hm hD hS hW hP hm0 N d hne hv p hp
  have hzord := band_rows_inf_rev hμm hε pc SA.1 _ hQ0 hprec (Finset.range C.n) (cc C.n c)
    (fun t => colElt C N t (d.getD t 0)) (fun t => SA.2.getD t []) hid hlow hrows
  rw [map_mul, map_mul, HahnSeries.orderTop_mul, ord_phi_x hε pc]
  calc ((-(mD.inf.getD p 0) : ℤ) : WithTop ℤ) =
        ((-((W.places.get ⟨p, hp⟩).e : ℤ) : ℤ) : WithTop ℤ) +
          ((-(mD.inf.getD p 0) + (W.places.get ⟨p, hp⟩).e : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; congr 1; ring
    _ ≤ _ := add_le_add le_rfl hzord

end Progress

end Risch.AlgC.M3
