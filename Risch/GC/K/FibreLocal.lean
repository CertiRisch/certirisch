import Risch.GC.K.Band
import Risch.GC.K.Sep
import Risch.GC.K.Key
import Risch.GC.K.G3a

/-!
# Divisors: the key lemma's hypotheses at a listed fibre (ADR 0029, stage G3b)

From `checkL`'s conjuncts at one fibre (K2: `memFin`; K5: `leftInv L Ψ_π`), the key lemma's
`LocalData` at the places over `π`, with S8's expansions (`localData_fin`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly

section Helpers

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- `aeval x` is the algebra map `K[x] → FF C`. -/
lemma aeval_xF (q : K[X]) : aeval (xF C) q = ιA q := by
  have : (aeval (xF C)).toRingHom = ιA := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · -- over `K`: `aeval` and `algebraMap` agree on constants (no `Subsingleton (ℚ →+* _)`)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact IsScalarTower.algebraMap_apply K K[X] (FF C) a
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, xF]
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), RatFunc.algebraMap_X]
  exact RingHom.congr_fun this q

variable (B : OrderBasis K)

/-- Coordinates multiplied by `xⁱ`. -/
lemma vecL_xpow (u : List (Poly K)) (i : ℕ) :
    vecL B C (u.map (pXK ^ i * ·)) = ιA (X ^ i) * vecL B C u := by
  simp only [vecL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : lget (u.map (pXK ^ i * ·)) k = pXK ^ i * lget u k := by
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases u[(k : ℕ)]? <;> simp
  rw [this, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly, mul_smul,
    Algebra.smul_def (X ^ i)]

end Helpers

/-- The `b`-th column of a `(j, i)`-flattened list. -/
lemma getD_flatMap_range_map {α : Type*} (n d : ℕ) (f : ℕ → ℕ → α) (z : α) (b : ℕ) (hb : b < n * d) :
    ((List.range n).flatMap fun j => (List.range d).map (f j)).getD b z = f (b / d) (b % d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  induction n generalizing b with
  | zero => simp at hb
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hbn : b < n * d
    · rw [List.getD_append _ _ _ _ (by simp [List.length_flatMap, hbn]), ih b hbn]
    · have hlen : ((List.range n).flatMap fun j => (List.range d).map (f j)).length = n * d := by
        simp [List.length_flatMap, mul_comm]
      rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      have hsd : (n + 1) * d = n * d + d := by ring
      have h1 : b / d = n := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      have h2 : b % d = b - n * d := by
        have := Nat.div_add_mod b d
        rw [h1] at this
        rw [mul_comm] at this; omega
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hsd] at hb; omega)]
      simp [h1, h2]

lemma length_flatMap_range_map {α : Type*} (n d : ℕ) (f : ℕ → ℕ → α) :
    ((List.range n).flatMap fun j => (List.range d).map (f j)).length = n * d := by
  simp [List.length_flatMap, mul_comm]

/-- A sum over `b < n·d` as a double sum over `(j, i)`, `b = j·d + i`. -/
lemma sum_range_mul_div_mod {M : Type*} [AddCommMonoid M] (n d : ℕ) (hd : 0 < d) (g : ℕ → ℕ → M) :
    ∑ b ∈ Finset.range (n * d), g (b / d) (b % d) = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range d, g j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * d = n * d + d by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show (n * d + i) / d = n by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add],
      show (n * d + i) % d = i by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]]

lemma flatMap_cast_int {α : Type*} (l : List ℕ) (f : ℤ → List α) :
    (l.flatMap fun a : ℕ => [(a : ℤ)]).flatMap f = l.flatMap fun a : ℕ => f a := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatMap_append, ih]

section Bands

variable {C : Curve K} (B : OrderBasis K)

lemma bandFin_eq (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) :
    bandFin C B δ w m u = (List.range w.e).flatMap fun r : ℕ =>
      resCoords w.μ (iget (finBand C B δ w m u).2.1 ((finBand C B δ w m []).1 + (r : ℤ))) := by
  simp only [bandFin, finBand]
  rw [show (do let a ← List.range w.e; pure (a : ℤ) : List ℤ) = List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range w.e)
    from rfl, flatMap_cast_int]

lemma finBand_ok_eq (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) :
    (finBand C B δ w m u).2.2 = (finBand C B δ w m []).2.2 := by
  simp only [finBand]

lemma length_resCoords (μ a : (Poly K)) : (resCoords μ a).length = μ.natDegree := by simp [resCoords]

lemma length_bandFin (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) :
    (bandFin C B δ w m u).length = w.e * w.μ.natDegree := by
  rw [bandFin_eq, List.length_flatMap]
  simp [length_resCoords, List.sum_replicate, List.map_const']

end Bands

section LocalFin

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K)

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **The key lemma's hypotheses at a listed fibre**, from `checkL`'s K2 (`memFin`) and K5
(`leftInv L Ψ_π`), for any expansions of the fibre's witnesses. -/
theorem localData_fin (hmax : BasisFacts C B mc) (fw : (FibreWK K W)) (hfw : checkFibreK S C B fw = true)
    [hF : ∀ i : Fin fw.places.length, Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ))]
    (ε : ∀ i : Fin fw.places.length, FF C →+* LaurentSeries (Kμ (fw.places.get i).μ))
    (hε : ∀ i, IsExpansion C (fw.places.get i) (RingEquiv.refl _) (ε i))
    (ms : List ℤ) (hlen : ms.length = fw.places.length) (N : Mat K) (δ : (Poly K))
    (hδ : CPolynomial.toPoly δ ≠ 0) (Lk : List (List K))
    (hmem : (fw.places.zip ms).all (fun wm => (List.range C.n).all fun j =>
      memFin C B δ wm.1 wm.2 (colN N C.n j)) = true)
    (hinj : leftInv Lk (psiFin C B N δ fw ms) = true) :
    Key.LocalData ε (aeval (xF C)).toRingHom (CPolynomial.toPoly fw.π) (fun i => (fw.places.get i).e)
      (fun i => ms.getD i 0) (fun j : Fin C.n => vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ)) := by
  have pc : ∀ i : Fin fw.places.length, PlaceCheck S C B fw.π (fw.places.get i) :=
    fun i => placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ i))
  have hμm : ∀ i : Fin fw.places.length, (CPolynomial.toPoly (fw.places.get i).μ).Monic :=
    fun i => monic_of_lc (pc i).μlc
  have hzip : ∀ i : Fin fw.places.length, (fw.places.get i, ms.getD i 0) ∈ fw.places.zip ms := by
    intro i
    have hi : (i : ℕ) < ms.length := by rw [hlen]; exact i.2
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hlen], ?_⟩
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hmemI : ∀ i : Fin fw.places.length, ∀ j < C.n,
      memFin C B δ (fw.places.get i) (ms.getD i 0) (colN N C.n j) = true := by
    intro i j hj
    simp only [List.all_eq_true, List.mem_range] at hmem
    exact hmem _ (hzip i) j hj
  constructor
  · -- polynomials are integral at the places
    intro i q
    change (0 : WithTop ℤ) ≤ (ε i (aeval (xF C) q)).orderTop
    rw [aeval_xF]
    exact orderTop_nonneg (hε i) (algebraMap (Polynomial K) (OC C) q)
  · -- `π` has order `e`
    intro i
    change (ε i (aeval (xF C) (CPolynomial.toPoly fw.π))).orderTop = _
    rw [aeval_xF, eps_algebraMap (hε i)]
    refine orderTop_ofPS (PowerSeries.order_eq_nat.2 ⟨?_, ?_⟩)
    · intro h0
      have := (X_pow_dvd_rho_pi (pc i) ((fw.places.get i).e + 1)).1
      refine absurd (this ?_) (by omega)
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact (PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_rho_pi (pc i) _).2 le_rfl)) m hm
      · exact h0
    · exact PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_rho_pi (pc i) _).2 le_rfl)
  · -- K2: membership
    intro i j
    exact ord_of_memFin hmax (hμm i) (hε i) hδ (hmemI i j j.2)
  · -- K5: injectivity
    set n := C.n
    intro c hdeg hc
    set d := fw.π.natDegree with hd_def
    have hne : fw.places ≠ [] := by
      intro h0
      have h2 := (checkFibre_spec hfw).2.1
      rw [h0] at h2
      have := (hmax.order).valid.2
      simp at h2; omega
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ hne
    have pc0 := placeCheck_of ((checkFibre_spec hfw).1 w0 hw0)
    have hπirr := S.sound _ _ pc0.πIrr
    have hdπ : (CPolynomial.toPoly fw.π).natDegree = d := by rw [hd_def, CPolynomial.natDegree_toPoly]
    have hd : 0 < d := by rw [← hdπ]; exact Irreducible.natDegree_pos hπirr
    have hdeg' : ∀ j, (c j).natDegree < d := by
      intro j
      by_cases hc0 : c j = 0
      · rw [hc0, natDegree_zero]; exact hd
      · rw [← hdπ]; exact Polynomial.natDegree_lt_natDegree hc0 (hdeg j)
    let cfun : ℕ → K[X] := fun j => if h : j < n then c ⟨j, h⟩ else 0
    let cv : ℕ → K := fun b => (cfun (b / d)).coeff (b % d)
    let u : ℕ → List (Poly K) := fun b => (colN N n (b / d)).map (pXK ^ (b % d) * ·)
    -- the combination, column by column
    set v : ℕ → FF C := fun j => vecL B C (colN N n j) / ιA (CPolynomial.toPoly δ) with hv
    set g : ℕ → ℕ → FF C := fun j i => ιA (Polynomial.C ((cfun j).coeff i)) * (ιA (X ^ i) * v j) with hg
    have helem : (∑ j : Fin n, (aeval (xF C)).toRingHom (c j) * v j) =
        ∑ b ∈ Finset.range (n * d), ιA (Polynomial.C (cv b)) *
          (vecL B C (u b) / ιA (CPolynomial.toPoly δ)) := by
      calc (∑ j : Fin n, (aeval (xF C)).toRingHom (c j) * v j)
          = ∑ j ∈ Finset.range n, ιA (cfun j) * v j := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => ιA (cfun j) * v j) n]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [cfun, j.2, dite_true, Fin.eta]
            rw [show (aeval (xF C)).toRingHom (c j) = ιA (c j) from aeval_xF _]
        _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range d, g j i := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj := Finset.mem_range.1 hj
            have hcf : cfun j = c ⟨j, hj⟩ := by simp [cfun, hj]
            conv_lhs => rw [Polynomial.as_sum_range' (cfun j) d (by rw [hcf]; exact hdeg' _)]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hg]
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]; ring
        _ = ∑ b ∈ Finset.range (n * d), g (b / d) (b % d) := (sum_range_mul_div_mod n d hd g).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [hg, hv, u, cv, vecL_xpow, mul_div_assoc]
    -- B4 at each place, then the two block layers
    have hplace : ∀ i : Fin fw.places.length, ∀ q, ∑ b ∈ Finset.range (n * d),
        cv b * (bandFin C B δ (fw.places.get i) (ms.getD i 0) (u b)).getD q 0 = 0 := by
      intro i q
      have hok : (finBand C B δ (fw.places.get i) (ms.getD i 0) []).2.2 = true := by
        have h0 := hmemI i 0 (by have := (hmax.order).valid.2; omega)
        simp only [memFin, Bool.and_eq_true] at h0
        rw [← finBand_ok_eq]; exact h0.1
      have hz := hc i
      rw [helem] at hz
      have hrow := band_rows_zero hmax (hμm i) (hε i) hδ hok (Finset.range (n * d)) cv u hz
      simp only [bandFin_eq]
      exact rows_zero_of_blocks (List.range (fw.places.get i).e)
        (fun r b => resCoords (fw.places.get i).μ
          (iget (finBand C B δ (fw.places.get i) (ms.getD i 0) (u b)).2.1
            ((finBand C B δ (fw.places.get i) (ms.getD i 0) []).1 + r)))
        (fun _ => (fw.places.get i).μ.natDegree) (fun _ _ _ => length_resCoords _ _) cv
        (Finset.range (n * d)) (fun r hr q => hrow r (List.mem_range.1 hr) q) q
    have hcols : ∀ q, ∑ b ∈ Finset.range (n * d),
        cv b * ((fw.places.zip ms).flatMap fun wm => bandFin C B δ wm.1 wm.2 (u b)).getD q 0 = 0 := by
      refine rows_zero_of_blocks (fw.places.zip ms) (fun wm b => bandFin C B δ wm.1 wm.2 (u b))
        (fun wm => wm.1.e * wm.1.μ.natDegree) (fun _ _ _ => length_bandFin _ _ _ _ _) cv _ ?_
      intro wm hwm q
      obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.1 hwm
      have hk1 : k < fw.places.length := by simp at hk; omega
      have hk2 : k < ms.length := by simp at hk; omega
      have hwm' : wm = (fw.places.get ⟨k, hk1⟩, ms.getD k 0) := by
        rw [← hkw, List.getElem_zip]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      subst hwm'
      exact hplace ⟨k, hk1⟩ q
    -- `Ψ_π`'s columns
    have hpsi : ∀ b < n * d, (psiFin C B N δ fw ms).getD b [] =
        (fw.places.zip ms).flatMap fun wm => bandFin C B δ wm.1 wm.2 (u b) := by
      intro b hb
      exact getD_flatMap_range_map n d _ [] b hb
    have hlenΨ : (psiFin C B N δ fw ms).length = n * d := length_flatMap_range_map _ _ _
    have hcv := leftInv_inj hinj cv (fun q => by
      rw [hlenΨ, Finset.sum_congr rfl fun b hb => by rw [hpsi b (Finset.mem_range.1 hb)]]
      exact hcols q)
    -- read `c = 0` off the flattened coefficients
    funext j
    ext i
    simp only [Pi.zero_apply, Polynomial.coeff_zero]
    by_cases hi : i < d
    · have h := hcv (j * d + i) (by rw [hlenΨ]; nlinarith [j.2])
      have h1 : (j * d + i) / d = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add]
      have h2 : (j * d + i) % d = i := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      simpa [cv, cfun, h1, h2, j.2] using h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg' j; omega)

end LocalFin

end Risch.GC.K
