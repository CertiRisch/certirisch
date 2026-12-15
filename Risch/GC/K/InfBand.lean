import Risch.GC.K.InfLocal
import Risch.GC.K.Sep

/-!
# Divisors: the bands at infinity (ADR 0029, stage G3b)

At a place of `C.atInf` over `t`: power-basis elements and their numerator series (`eps_vecL_powB`,
`approx_numP`); the orders of `t^S` and of a unit polynomial (`orderTop_t_zpow`, `orderTop_unit`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-- `orderTop` of an integer power, over a field. -/
lemma orderTop_zpow {Kc : Type} [Field Kc] {x : LaurentSeries Kc} {o : ℤ} (hx : x.orderTop = o) (S : ℤ) :
    (x ^ S).orderTop = ((o * S : ℤ) : WithTop ℤ) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hpow : ∀ m : ℕ, (x ^ m).orderTop = ((o * m : ℤ) : WithTop ℤ) := by
    intro m
    induction m with
    | zero => simp [HahnSeries.orderTop_one]
    | succ m ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, hx, ← WithTop.coe_add]; congr 1; push_cast; ring
  rcases Int.eq_nat_or_neg S with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hpow]
  · rw [zpow_neg, zpow_natCast]
    have hm := hpow m
    have hmul : x ^ m * (x ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hx0)
    have := congrArg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, hm, HahnSeries.orderTop_one] at this
    cases h : ((x ^ m)⁻¹).orderTop with
    | top => rw [h] at this; simp at this
    | coe k =>
      rw [h, ← WithTop.coe_add] at this
      have : o * m + k = 0 := by exact_mod_cast this
      congr 1; linarith

section Place

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] {Bi : OrderBasis K} {w : (PlaceWK K W)}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)

local notation "ιI" => algebraMap (Polynomial K) (FF D)

/-- The numerator series of a power-basis element. -/
noncomputable def numP (a : List (Poly K)) : PowerSeries (Kμ w.μ) :=
  ∑ i ∈ Finset.range D.n, rhoW w (CPolynomial.toPoly (lget a i)) * sigmaW hε (yOC D) ^ i

/-- **P1.** `ε` of a power-basis element is its numerator series. -/
lemma eps_vecL_powB (a : List (Poly K)) : ε (vecL (powBK (K := K) D.n) D a) = ofPS (Kμ w.μ) (numP hε a) := by
  rw [vecL_powB, numP, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_mul, map_pow, eps_algebraMap hε, ofPS_sigma]
  rfl

include hμm in
/-- **P2.** The computed numerator approximates it below the precision. -/
lemma approx_numP {T : ℕ} (hT : w.ys.length ≤ T) (a : List (Poly K)) :
    Approx w.μ w.ys.length (w.elemSeries D (powBK (K := K) D.n) T a).1 (numP hε a) := by
  have := approx_elem_num (C := D) (B := powBK (K := K) D.n) hμm hT (Y := sigmaW hε (yOC D))
    (fun k hk => (coeff_sigma_yOC hε k hk).symm) a
  convert this using 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]
  rfl

variable (pc : PlaceCheck S D Bi pXK w)

include pc hε in
/-- **P3.** At a place over `t`: `ord t = e`. -/
lemma orderTop_t : (ε (xF D)).orderTop = ((w.e : ℤ) : WithTop ℤ) := by
  rw [show xF D = ιI X from by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF D), RatFunc.algebraMap_X]; rfl,
    eps_algebraMap hε]
  have hX : CPolynomial.toPoly (pXK : Poly K) = X := by rw [pXK, CPolynomial.X_toPoly]
  refine orderTop_ofPS (PowerSeries.order_eq_nat.2 ⟨?_, ?_⟩)
  · intro h0
    have := (X_pow_dvd_rho_pi pc (w.e + 1)).1
    rw [hX] at this
    refine absurd (this ?_) (by omega)
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · have := (X_pow_dvd_rho_pi pc w.e).2 le_rfl
      rw [hX] at this
      exact PowerSeries.X_pow_dvd_iff.1 this m hm
    · exact h0
  · have := (X_pow_dvd_rho_pi pc w.e).2 le_rfl
    rw [hX] at this
    exact PowerSeries.X_pow_dvd_iff.1 this

include pc hε in
/-- **P3.** A polynomial with a nonzero constant term is a unit at a place over `t`. -/
lemma orderTop_unit (p : K[X]) (hp : p.coeff 0 ≠ 0) : (ε (ιI p)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
  rw [eps_algebraMap hε]
  have hα : ev w.μ w.α = 0 := by
    have := ev2_pi (monic_of_lc pc.μlc) pc.α_root
    rwa [pXK, CPolynomial.X_toPoly, ev2, eval₂_X] at this
  have hc : PowerSeries.constantCoeff (rhoW w p) ≠ 0 := by
    rw [constantCoeff_rhoW pc.e_pos, ev2, hα, Polynomial.eval₂_at_zero]
    exact (map_ne_zero_iff _ (algebraMap K (Kμ w.μ)).injective).2 hp
  refine orderTop_ofPS (PowerSeries.order_eq_nat.2 ⟨by simpa using hc, fun i hi => by simp at hi⟩)

end Place

section AtInf

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {Bi : OrderBasis K} {w : (PlaceWK K W)}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck S C.atInf Bi pXK w)

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

include pc hε in
/-- The common denominator at infinity, `t^S · Q̃(t)`, has exact order `e·S`. -/
lemma orderTop_den (S : ℤ) (Qt : K[X]) (hQ0 : Qt.coeff 0 ≠ 0) :
    (ε (xF C.atInf) ^ S * ε (ιI Qt)).orderTop = ((w.e * S : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.orderTop_mul, orderTop_zpow (orderTop_t hε pc) S, orderTop_unit hε pc Qt hQ0,
    ← WithTop.coe_add, add_zero]

include hμm pc hε in
/-- **P4 (K2∞).** Membership at an infinite place, through the identity `φ(b)·t^S·Q̃ = vecL powBK (K := K) a`. -/
lemma ord_of_memInf (b : FF C) (S : ℤ) (a : List (Poly K)) (Qt : K[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powBK (K := K) C.atInf.n) C.atInf a) {m : ℤ}
    (h : memInf C S w m a = true) :
    ((-m : ℤ) : WithTop ℤ) ≤ (ε (phiInf C b)).orderTop := by
  have hmul : ε (phiInf C b) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) = ofPS (Kμ w.μ) (numP hε a) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid, eps_vecL_powB]
  simp only [memInf, infBand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨hN, hz⟩ := h
  rw [orderTop_iff_of_mulL (orderTop_den hε pc S Qt hQ0) hmul]
  intro j hj
  have hjN : j < w.ys.length := by omega
  have hap := approx_numP hμm hε (T := max (w.M + 1) (w.ys.length + 1)) (by omega) a j hjN
  rw [← hap, ← ev_nred hμm]
  exact (congrArg (ev w.μ) (hz j (by omega))).trans (map_zero _)

include hμm pc hε in
/-- **P5 (the band rows at infinity).** A combination `Σ c_b b_b` with `ord ≥ -m + e` (after `φ`) has
every band row zero. -/
lemma band_rows_zero_inf (S : ℤ) (Qt : K[X]) (hQ0 : Qt.coeff 0 ≠ 0) {m : ℤ}
    (hok : (infBand C S w m []).2.2 = true) (Sset : Finset ℕ) (c : ℕ → K) (bs : ℕ → FF C)
    (as : ℕ → List (Poly K))
    (hid : ∀ b, phiInf C (bs b) * xF C.atInf ^ S * ιI Qt = vecL (powBK (K := K) C.atInf.n) C.atInf (as b))
    (hz : ((-m + w.e : ℤ) : WithTop ℤ) ≤
      (ε (phiInf C (∑ b ∈ Sset, ιA (Polynomial.C (c b)) * bs b))).orderTop) :
    ∀ r < w.e, ∀ q, ∑ b ∈ Sset, c b *
      (resCoords w.μ (iget (infBand C S w m (as b)).2.1 ((infBand C S w m []).1 + r))).getD q 0 = 0 := by
  simp only [infBand, decide_eq_true_eq] at hok
  set T := max (w.M + 1) (w.ys.length + 1)
  have hφC : ∀ x : K, phiInf C (ιA (Polynomial.C x)) = ιI (Polynomial.C x) := fun x => by
    -- amendment C (over ℚ: `Subsingleton (ℚ →+* _)`)
    rw [← Polynomial.algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply, phiInf_const,
      ← IsScalarTower.algebraMap_apply]
  have hone : ∀ b, ε (phiInf C (bs b)) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) = ofPS (Kμ w.μ) (numP hε (as b)) :=
    fun b => by rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid b, eps_vecL_powB]
  have hcomb : ε (phiInf C (∑ b ∈ Sset, ιA (Polynomial.C (c b)) * bs b)) *
      (ε (xF C.atInf) ^ S * ε (ιI Qt)) =
      ofPS (Kμ w.μ) (∑ b ∈ Sset, rhoW w (Polynomial.C (c b)) * numP hε (as b)) := by
    rw [map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, hφC, mul_assoc, hone b, eps_algebraMap hε, ← map_mul]
  have hcoef := (orderTop_iff_of_mulL (orderTop_den hε pc S Qt hQ0) hcomb (-m + w.e)).1 hz
  intro r hr q
  set pos : ℤ := (w.e : ℤ) * S - m + r with hposdef
  have hfst : ∀ v, (infBand C S w m v).1 = (w.e : ℤ) * S - m := fun v => rfl
  have hsnd : ∀ v, (infBand C S w m v).2.1 = (w.elemSeries C.atInf (powBK (K := K) C.atInf.n) T v).1 := fun v => rfl
  simp only [hfst, hsnd, resCoords_getD]
  split_ifs with hq
  swap
  · simp
  by_cases hpos : pos < 0
  · have : ∀ b, iget (w.elemSeries C.atInf (powBK (K := K) C.atInf.n) T (as b)).1 ((w.e : ℤ) * S - m + r) = 0 :=
      fun b => by simp only [iget]; rw [if_pos (by rw [← hposdef]; exact hpos)]
    simp [this, toPoly_nred_zero hμm]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hpos)
  have hjN : j < w.ys.length := by omega
  have hget : ∀ b, iget (w.elemSeries C.atInf (powBK (K := K) C.atInf.n) T (as b)).1 ((w.e : ℤ) * S - m + r) =
      lget (w.elemSeries C.atInf (powBK (K := K) C.atInf.n) T (as b)).1 j :=
    fun b => by simp only [iget]; rw [if_neg (by rw [← hposdef]; exact hpos), ← hposdef, hj]; rfl
  simp only [hget]
  have hsum := hcoef j (by push_cast; omega)
  have hterm : ∀ b, PowerSeries.coeff j (rhoW w (Polynomial.C (c b)) * numP hε (as b)) =
      AdjoinRoot.mk (CPolynomial.toPoly w.μ)
        (Polynomial.C (c b) * CPolynomial.toPoly (lget (w.elemSeries C.atInf (powBK (K := K) C.atInf.n) T (as b)).1 j)) :=
    fun b => by
      simp only [rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
      rw [← approx_numP hμm hε (T := T) (by omega) (as b) j hjN, ev_apply, map_mul, AdjoinRoot.mk_C,
        AdjoinRoot.algebraMap_eq]
  rw [map_sum, Finset.sum_congr rfl fun b _ => hterm b, ← map_sum, AdjoinRoot.mk_eq_zero,
    ← modByMonic_eq_zero_iff_dvd hμm, sum_modByMonic] at hsum
  have hcoeff := congrArg (fun p => Polynomial.coeff p q) hsum
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [toPoly_nred hμm, ← smul_eq_C_mul, smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]

end AtInf

/-! ## Shapes and nonvanishing -/

lemma toPoly_denAll_ne_zero {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts C B mc) : CPolynomial.toPoly (denExcept B C.n C.n) ≠ 0 := by
  rw [toPoly_denAll]
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨k, hk, hk0⟩ := List.mem_map.1 h0
  exact (hmax.order).den_ne k (List.mem_range.1 hk)
    (CPolynomial.toPoly_injective (by rw [hk0, CPolynomial.toPoly_zero]))

/-- The reversal's constant term is the leading coefficient. -/
lemma coeff_zero_recip (Q : (Poly K)) (hQ : CPolynomial.toPoly Q ≠ 0) :
    (CPolynomial.toPoly (recip Q Q.natDegree)).coeff 0 ≠ 0 := by
  rw [toPoly_recip, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _))]
  · simp only [pow_zero, mul_one, Polynomial.coeff_C_zero, Nat.sub_zero]
    rw [CPolynomial.natDegree_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.2 hQ
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hj)]

lemma psiInf_eq (C : Curve K) (S : ℤ) (As : List (List (Poly K))) (fw : (FibreWK K W)) (ms : List ℤ) :
    psiInf C S As fw ms = As.map fun a => (fw.places.zip ms).flatMap fun wm =>
      (List.range wm.1.e).flatMap fun r : ℕ => resCoords wm.1.μ
        (iget (infBand C S wm.1 wm.2 a).2.1 ((infBand C S wm.1 wm.2 []).1 + (r : ℤ))) := by
  simp only [psiInf, infBand]
  congr 1; funext a; congr 1; funext wm
  rw [show (do let a ← List.range wm.1.e; pure (a : ℤ) : List ℤ) =
    List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range wm.1.e) from rfl, flatMap_cast_int]

section LocalInf

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K)

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

lemma phiInf_aeval_inv (q : K[X]) : phiInf C (aeval (xF C)⁻¹ q) = ιI q := by
  have : (phiInf C : FF C →+* FF C.atInf).comp (aeval (xF C)⁻¹).toRingHom = ιI := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · -- amendment C (over ℚ: `Subsingleton (ℚ →+* _)`)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        RingEquiv.coe_toRingHom]
      rw [phiInf_const, ← Polynomial.algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, RingEquiv.coe_toRingHom]
      rw [map_inv₀, phiInf_xF, inv_inv, ιI_X]
  exact RingHom.congr_fun this q

/-- **The key lemma's hypotheses at infinity**, from `checkL`'s K2∞ (`memInf`) and K6
(`leftInv L_∞ Ψ_∞`), for any expansions of the infinite fibre's witnesses, through `φ`. -/
theorem localData_inf (hmax : BasisFacts C B mc) (Bi : OrderBasis K) (fw : (FibreWK K W)) (hπ : fw.π = pXK)
    (hfw : checkFibreK S C.atInf Bi fw = true)
    [hF : ∀ i : Fin fw.places.length, Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ))]
    (ε : ∀ i : Fin fw.places.length, FF C.atInf →+* LaurentSeries (Kμ (fw.places.get i).μ))
    (hε : ∀ i, IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) (ε i))
    (ms : List ℤ) (hlen : ms.length = fw.places.length) (N : Mat K) (δ : (Poly K))
    (hδ : CPolynomial.toPoly δ ≠ 0) (d : List ℤ) (Lk : List (List K))
    (hmem : (fw.places.zip ms).all (fun wm => (infCoords C B N δ d).2.all fun a =>
      memInf C (infCoords C B N δ d).1 wm.1 wm.2 a) = true)
    (hinj : leftInv Lk (psiInf C (infCoords C B N δ d).1 (infCoords C B N δ d).2 fw ms) = true) :
    Key.LocalData (fun i => (ε i).comp (phiInf C : FF C →+* FF C.atInf)) (aeval (xF C)⁻¹).toRingHom (X : K[X])
      (fun i => (fw.places.get i).e) (fun i => ms.getD i 0)
      (fun j : Fin C.n => (xF C) ^ (d.getD j 0) * (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))) := by
  have pc : ∀ i : Fin fw.places.length, PlaceCheck S C.atInf Bi pXK (fw.places.get i) := fun i => by
    have := placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ i)); rwa [hπ] at this
  have hμm : ∀ i : Fin fw.places.length, (CPolynomial.toPoly (fw.places.get i).μ).Monic :=
    fun i => monic_of_lc (pc i).μlc
  set S := (infCoords C B N δ d).1
  set As := (infCoords C B N δ d).2
  set Q := δ * denExcept B C.n C.n
  have hQ : CPolynomial.toPoly Q ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  have hQ0 := coeff_zero_recip Q hQ
  have hAslen : As.length = C.n := by simp [As, infCoords]
  have hid : ∀ j : ℕ, j < C.n → phiInf C ((xF C) ^ (d.getD j 0) *
      (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))) * xF C.atInf ^ S *
      ιI (CPolynomial.toPoly (recip Q Q.natDegree)) = vecL (powBK (K := K) C.atInf.n) C.atInf (As.getD j []) :=
    fun j hj => phiInf_basis C hmax N δ hδ d j hj
  have hzip : ∀ i : Fin fw.places.length, (fw.places.get i, ms.getD i 0) ∈ fw.places.zip ms := by
    intro i
    have hi : (i : ℕ) < ms.length := by rw [hlen]; exact i.2
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hlen], ?_⟩
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hmemI : ∀ i : Fin fw.places.length, ∀ j < C.n,
      memInf C S (fw.places.get i) (ms.getD i 0) (As.getD j []) = true := by
    intro i j hj
    simp only [List.all_eq_true] at hmem
    refine hmem _ (hzip i) _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  constructor
  · intro i q
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.coe_toRingHom]
    rw [phiInf_aeval_inv]
    exact orderTop_nonneg (hε i) (algebraMap (Polynomial K) (OC C.atInf) q)
  · intro i
    have h := phiInf_aeval_inv C X
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.coe_toRingHom]
    rw [h, ιI_X]
    exact orderTop_t (hε i) (pc i)
  · intro i j
    change ((-(ms.getD i 0) : ℤ) : WithTop ℤ) ≤ ((ε i) (phiInf C ((xF C) ^ (d.getD j 0) *
      (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))))).orderTop
    exact ord_of_memInf (hμm i) (hε i) (pc i) ((xF C) ^ (d.getD j 0) *
      (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ))) S (As.getD j [])
      (CPolynomial.toPoly (recip Q Q.natDegree)) hQ0 (hid j j.2) (hmemI i j j.2)
  · -- K6: injectivity
    set n := C.n with hn
    intro c hdeg hc
    have hn0 : 0 < n := by have := (hmax.order).valid.2; omega
    have hconst : ∀ j, c j = Polynomial.C ((c j).coeff 0) := fun j =>
      Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using hdeg j))
    let cv : ℕ → K := fun j => if h : j < n then (c ⟨j, h⟩).coeff 0 else 0
    let bv : ℕ → FF C := fun j => if j < n then (xF C) ^ (d.getD j 0) *
      (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ)) else 0
    let av : ℕ → List (Poly K) := fun j => if j < n then As.getD j [] else []
    have hidv : ∀ j, phiInf C (bv j) * xF C.atInf ^ S * ιI (CPolynomial.toPoly (recip Q Q.natDegree)) =
        vecL (powBK (K := K) C.atInf.n) C.atInf (av j) := by
      intro j
      by_cases hj : j < n
      · simp only [bv, av, hj, if_true]; exact hid j hj
      · simp only [bv, av, hj, if_false, map_zero, zero_mul]
        simp [vecL, lget]
    have hAC : ∀ a : K, (aeval (xF C)⁻¹) (Polynomial.C a) = ιA (Polynomial.C a) := fun a => by
      rw [aeval_C, ← Polynomial.algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply]
    have helem : (∑ j : Fin n, (aeval (xF C)⁻¹).toRingHom (c j) * ((xF C) ^ (d.getD j 0) *
        (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ)))) =
        ∑ j ∈ Finset.range n, ιA (Polynomial.C (cv j)) * bv j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ιA (Polynomial.C (cv j)) * bv j) n]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [cv, bv, j.2, dite_true, if_true, Fin.eta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hconst j, hAC, Polynomial.coeff_C_zero]
    -- each place: the band rows
    have hplace : ∀ i : Fin fw.places.length, ∀ q, ∑ j ∈ Finset.range n, cv j *
        ((List.range (fw.places.get i).e).flatMap fun r : ℕ => resCoords (fw.places.get i).μ
          (iget (infBand C S (fw.places.get i) (ms.getD i 0) (av j)).2.1
            ((infBand C S (fw.places.get i) (ms.getD i 0) []).1 + (r : ℤ)))).getD q 0 = 0 := by
      intro i q
      have hok : (infBand C S (fw.places.get i) (ms.getD i 0) []).2.2 = true := by
        have h0 := hmemI i 0 hn0
        simp only [memInf, Bool.and_eq_true] at h0
        simpa only [infBand] using h0.1
      have hz := hc i
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at hz
      rw [helem] at hz
      have hrow := band_rows_zero_inf (hμm i) (hε i) (pc i) S _ hQ0 hok (Finset.range n) cv bv av hidv hz
      exact rows_zero_of_blocks (List.range (fw.places.get i).e)
        (fun r j => resCoords (fw.places.get i).μ
          (iget (infBand C S (fw.places.get i) (ms.getD i 0) (av j)).2.1
            ((infBand C S (fw.places.get i) (ms.getD i 0) []).1 + r)))
        (fun _ => (fw.places.get i).μ.natDegree) (fun _ _ _ => length_resCoords _ _) cv
        (Finset.range n) (fun r hr q => hrow r (List.mem_range.1 hr) q) q
    have hlenB : ∀ (wm : (PlaceWK K W) × ℤ) (a : List (Poly K)), ((List.range wm.1.e).flatMap fun r : ℕ =>
        resCoords wm.1.μ (iget (infBand C S wm.1 wm.2 a).2.1 ((infBand C S wm.1 wm.2 []).1 + (r : ℤ)))).length =
        wm.1.e * wm.1.μ.natDegree := by
      intro wm a
      rw [List.length_flatMap]
      simp [length_resCoords, List.sum_replicate, List.map_const']
    have hcols : ∀ q, ∑ j ∈ Finset.range n, cv j * ((fw.places.zip ms).flatMap fun wm =>
        (List.range wm.1.e).flatMap fun r : ℕ => resCoords wm.1.μ
          (iget (infBand C S wm.1 wm.2 (av j)).2.1 ((infBand C S wm.1 wm.2 []).1 + (r : ℤ)))).getD q 0 = 0 := by
      refine rows_zero_of_blocks (fw.places.zip ms) _ (fun wm => wm.1.e * wm.1.μ.natDegree)
        (fun wm _ j => hlenB wm (av j)) cv _ ?_
      intro wm hwm q
      obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.1 hwm
      have hk1 : k < fw.places.length := by simp at hk; omega
      have hk2 : k < ms.length := by simp at hk; omega
      have hwm' : wm = (fw.places.get ⟨k, hk1⟩, ms.getD k 0) := by
        rw [← hkw, List.getElem_zip]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      subst hwm'
      exact hplace ⟨k, hk1⟩ q
    have hlenΨ : (psiInf C S As fw ms).length = n := by rw [psiInf_eq, List.length_map, hAslen]
    have hcv := leftInv_inj hinj cv (fun q => by
      rw [hlenΨ, psiInf_eq]
      rw [Finset.sum_congr rfl fun j hj => by
        have hj := Finset.mem_range.1 hj
        rw [List.getD_eq_getElem (n := j) _ [] (by rw [List.length_map]; omega), List.getElem_map,
          show As[j]'(by omega) = av j by simp [av, hj, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show j < As.length by omega)]]]
      exact hcols q)
    funext j
    rw [hconst j]
    have h := hcv j (by rw [hlenΨ]; exact j.2)
    simp only [cv, j.2, dite_true, Fin.eta] at h
    rw [h, map_zero]; rfl

end LocalInf

end Risch.GC.K
