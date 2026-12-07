import Risch.AlgC.M3.AuxBranch3
import Risch.GC.K.Band
import Risch.AlgC.M1.OrdRedConv
import Risch.AlgC.M3.RiemInf3
import Risch.AlgC.M3.InfRows3
import Risch.AlgC.M3.PiecesConv3
import Risch.G5.RiemDvd

/-!
# ADR 0060 stage S5a: what `condInfMono`'s rows say (§11q; for `prinOfK3`'s completeness)

**Cyclic-specific.** The rows of a place at infinity (`μ`, `θ`) in `prinOf3`/`prinOfK3`:
* `resCoords_zero_iff`, `ev_eq_zero_iff_root`: all `θ`-coordinates of `a` vanish iff `a ≡ 0 mod μ` iff `a` vanishes at
  one (any) root `τ` of `μ^σ` (`μ` irreducible);
* `resCoords_lin`: the coordinates are linear.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- All coordinates vanish iff the residue is zero (`μ` monic). -/
lemma resCoords_zero_iff {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    (∀ q, (resCoords μ a).getD q 0 = 0) ↔ ev μ a = 0 := by
  rw [← Risch.GC.K.ev_nred hμ, Risch.GC.K.ev_nred_eq_zero hμ]
  constructor
  · intro h
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    ext q
    rw [Polynomial.coeff_zero]
    by_cases hq : q < μ.natDegree
    · have := h q
      rw [Risch.GC.K.resCoords_getD, if_pos hq] at this
      exact this
    · by_cases h0 : CPolynomial.toPoly (nred μ a) = 0
      · rw [h0, Polynomial.coeff_zero]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hlt : (CPolynomial.toPoly (nred μ a)).degree < (CPolynomial.toPoly μ).degree := by
          rw [nred, Risch.GC.toPoly_mod_monic hμ]; exact EuclideanDomain.mod_lt _ hμ.ne_zero
        rw [CPolynomial.natDegree_toPoly] at hq
        have := Polynomial.natDegree_lt_natDegree h0 hlt
        omega
  · intro h q
    rw [Risch.GC.K.resCoords_getD, h, CPolynomial.toPoly_zero]
    split_ifs <;> simp

/-- `a ≡ 0 mod μ` iff `a` vanishes at a root `τ` of `μ^σ` (`μ` irreducible: `K[z]/(μ)` is a field). -/
lemma ev_eq_zero_iff_root {L : Type*} [Field L] {μ : Poly K} [Fact (Irreducible (CPolynomial.toPoly μ))]
    (σ : K →+* L) (τ : L) (hτ : (CPolynomial.toPoly μ).eval₂ σ τ = 0) (a : Poly K) :
    ev μ a = 0 ↔ evK σ τ a = 0 := by
  have hlift : ∀ b : Poly K, AdjoinRoot.lift σ τ hτ (ev μ b) = evK σ τ b := fun b => by
    rw [Risch.GC.K.ev_apply, AdjoinRoot.lift_mk, evK_apply]
  constructor
  · intro h; rw [← hlift, h, map_zero]
  · intro h
    rw [← hlift] at h
    exact (map_eq_zero_iff _ (AdjoinRoot.lift σ τ hτ).injective).1 h

/-- The coordinates are linear. -/
lemma resCoords_lin {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (x : K) (a b : Poly K) (q : ℕ) :
    (resCoords μ (CPolynomial.C x * a + b)).getD q 0 =
      x * (resCoords μ a).getD q 0 + (resCoords μ b).getD q 0 := by
  rw [Risch.GC.K.resCoords_getD, Risch.GC.K.resCoords_getD, Risch.GC.K.resCoords_getD]
  split_ifs
  · have hm : ∀ P : K[X], P % CPolynomial.toPoly μ = P %ₘ CPolynomial.toPoly μ := fun P => by
      rw [Polynomial.mod_def, hμ.leadingCoeff, inv_one, Polynomial.C_1, mul_one]
    rw [nred, nred, nred, Risch.GC.toPoly_mod_monic hμ, Risch.GC.toPoly_mod_monic hμ,
      Risch.GC.toPoly_mod_monic hμ, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      hm, hm, hm, Polynomial.add_modByMonic, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
      Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  · ring

section Series

variable {L : Type*} [Field L]

/-- The series of the monomial `xˡyᵏ` on piece `r` (`condInfMono`'s `ser`). -/
def serInf (e β M cr r : ℕ) (μ : Poly K) (Wser : List (Poly K)) (kk l : ℕ) : List (Poly K) :=
  if kk % e = r then
    kMul cr μ ((List.range cr).map fun i => if i = (M - β * r) / e - β * (kk / e) - l then 1 else 0)
      (kPow cr μ Wser (kk / e))
  else (List.range cr).map fun _ => 0

/-- **A column's series at a root**: `X^{A_r − β·(k/e) − l}·W^{k/e}` on its piece, `0` off it. -/
lemma serInf_spec (φ : Poly K →+* L) (μ : Poly K) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : φ μ = 0)
    (e β M cr r : ℕ) (Wser : List (Poly K)) (W : PowerSeries L)
    (hW : ∀ j < cr, φ (Wser.getD j 0) = PowerSeries.coeff j W) (kk l : ℕ) :
    ∀ i < cr, φ ((serInf e β M cr r μ Wser kk l).getD i 0) =
      if kk % e = r then PowerSeries.coeff i (PowerSeries.X ^ ((M - β * r) / e - β * (kk / e) - l) * W ^ (kk / e))
      else 0 := by
  intro i hi
  unfold serInf
  split_ifs with h
  · rw [kMul_spec φ μ hμ hφ cr _ _ i hi]
    refine Risch.AlgC.M1.coeff_mul_congr cr (fun j hj => ?_) (fun j hj => ?_) i hi
    · rw [coeff_kSer, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
        PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    · rw [coeff_kSer, kPow_spec φ μ hμ hφ cr _ _ j hj]
      exact Risch.AlgC.M1.coeff_pow_congr cr (fun j' hj' => by rw [coeff_kSer, hW j' hj']) _ j hj
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, map_zero]

/-- **The pieces of `b = bVecL us x` as a sum over the unknowns** (power series): on piece `r`,
`Σ_m piece_m·W^m = Σ_{k_c ≡ r} x_c·X^{A_r − β·(k_c/e) − l_c}·W^{k_c/e}` (the weight bound). -/
lemma pieces_eq_sum (n e g β M r : ℕ) (heg : e * g = n) (he : 0 < e) (hr : r < e) (us : List (ℕ × ℕ))
    (hU : ∀ kl ∈ us, kl.1 < n ∧ e * kl.2 + β * kl.1 ≤ M) (y : Fin us.length → L) (W : PowerSeries L) :
    ∑ m : Fin g, ((pieceK n e g β M (Risch.AlgC.M1.bVecL n us y) r m : L[X]) : PowerSeries L) * W ^ (m : ℕ) =
      ∑ c : Fin us.length, if (us.get c).1 % e = r then
        PowerSeries.C (y c) * PowerSeries.X ^ ((M - β * r) / e - β * ((us.get c).1 / e) - (us.get c).2) *
          W ^ ((us.get c).1 / e) else 0 := by
  classical
  -- each piece, as a sum over the unknowns
  have hpiece : ∀ m : Fin g, ((pieceK n e g β M (Risch.AlgC.M1.bVecL n us y) r m : L[X]) : PowerSeries L) =
      ∑ c : Fin us.length, if (us.get c).1 = r + e * m then
        PowerSeries.C (y c) * PowerSeries.X ^ ((M - β * r) / e - β * m - (us.get c).2) else 0 := by
    intro m
    simp only [pieceK]
    split_ifs with hk
    · rw [Risch.AlgC.M1.bVecL, reflect_finset_sum]
      rw [show ∀ (t : Finset (Fin us.length)) (F : Fin us.length → L[X]),
          ((∑ c ∈ t, F c : L[X]) : PowerSeries L) = ∑ c ∈ t, ((F c : L[X]) : PowerSeries L) from
        fun t F => map_sum (Polynomial.coeToPowerSeries.ringHom (R := L)) F t]
      refine Finset.sum_congr rfl fun c _ => ?_
      obtain ⟨hkn, hw⟩ := hU _ (List.get_mem us c)
      by_cases hkr : (us.get c).1 = r + e * m
      · simp only [Fin.val_mk] at hkr ⊢
        rw [if_pos hkr, if_pos hkr, reflect_C_mul_X_pow]
        have hle : (us.get c).2 + β * m ≤ (M - β * r) / e := by
          rw [Nat.le_div_iff_mul_le he]
          have : ((us.get c).2 + β * m) * e = e * (us.get c).2 + β * (e * m) := by ring
          rw [hkr, Nat.mul_add] at hw
          omega
        rw [revAt_le (by omega), Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      · simp only [Fin.val_mk] at hkr ⊢
        rw [if_neg hkr, if_neg hkr, reflect_zero, Polynomial.coe_zero]
    · rw [Polynomial.coe_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      intro h
      obtain ⟨hkn, -⟩ := hU _ (List.get_mem us c)
      exact hk (h ▸ hkn)
  simp_rw [hpiece, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨hkn, -⟩ := hU _ (List.get_mem us c)
  by_cases hmod : (us.get c).1 % e = r
  · rw [if_pos hmod]
    have hdiv : (us.get c).1 / e < g := by
      rw [Nat.div_lt_iff_lt_mul he]; rw [← heg] at hkn; linarith
    rw [Finset.sum_eq_single ⟨(us.get c).1 / e, hdiv⟩]
    · have hk : (us.get c).1 = r + e * ((us.get c).1 / e) := by
        have := Nat.div_add_mod (us.get c).1 e; rw [hmod] at this; omega
      simp only [Fin.val_mk]
      rw [if_pos hk]
    · intro m _ hm
      rw [if_neg, zero_mul]
      intro h
      apply hm
      apply Fin.ext
      simp only [Fin.val_mk]
      rw [h, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hr, zero_add]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hmod]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg, zero_mul]
    intro h
    apply hmod
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- `resCoords` of a finite combination. -/
lemma resCoords_sum {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) {ι : Type*} (t : Finset ι) (x : ι → K)
    (a : ι → Poly K) (q : ℕ) :
    (resCoords μ (∑ c ∈ t, CPolynomial.C (x c) * a c)).getD q 0 = ∑ c ∈ t, x c * (resCoords μ (a c)).getD q 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Risch.GC.K.resCoords_getD]
    have : CPolynomial.toPoly (nred μ (0 : Poly K)) = 0 := by
      rw [nred, Risch.GC.toPoly_mod_monic hμ, CPolynomial.toPoly_zero, EuclideanDomain.zero_mod]
    rw [this]; split_ifs <;> simp
  | insert c t hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, resCoords_lin hμ, ih]

/-- Coefficients below `k` vanish iff the order is at least `k`. -/
lemma le_ofENat_order_iff {L : Type*} [Field L] (P : PowerSeries L) (k : ℕ) :
    ((k : ℤ) : WithTop ℤ) ≤ Risch.G5.ofENat P.order ↔ ∀ i < k, PowerSeries.coeff i P = 0 := by
  constructor
  · intro h i hi
    exact PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) (Risch.G5.le_of_ofENat_ge k _ h))
  · intro h
    exact Risch.G5.ofENat_ge k _ (PowerSeries.nat_le_order P k h)

/-- A nonzero coefficient of `bVecL` sits on an unknown. -/
lemma mem_of_coeff_bVecL_ne {n : ℕ} (U : List (ℕ × ℕ)) (v : Fin U.length → L) (k : Fin n) (l : ℕ)
    (h : (Risch.AlgC.M1.bVecL n U v k).coeff l ≠ 0) : ((k : ℕ), l) ∈ U := by
  rw [Risch.AlgC.M1.coeff_bVecL] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hj with hkl
  · rw [← hkl.1, ← hkl.2]; exact List.get_mem U j
  · exact absurd rfl hj

/-- `costK ≤` the fold's maximum. -/
lemma costK_le_max (e β M c r : ℕ) (hr : r < e) :
    costK e β M c r ≤ (List.range e).foldl (fun a r => max a (costK e β M c r)) 0 := by
  have key : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl (fun a r => max a (costK e β M c r)) a ∧
      ∀ r ∈ l, costK e β M c r ≤ l.foldl (fun a r => max a (costK e β M c r)) a := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih =>
      intro a
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max a (costK e β M c x))
      refine ⟨(le_max_left _ _).trans h1, fun r hr' => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact (le_max_right _ _).trans h1
      · exact h2 r hr'
  exact (key _ 0).2 r (List.mem_range.2 hr)

/-- **The rows of a place at infinity, at one root** (cyclic-specific): on the unknowns (weights `≤ M`), the rows
vanish iff `ord_{.inr θ(τ)} b ≥ c − M`, `b = bVecL us (σ ∘ x)`. -/
theorem rows_iff_ordK3 [IsAlgClosed L] [CharZero L] (σ : K →+* L) (n : ℕ) (hn2 : 2 ≤ n) (f : Poly K)
    (hf0 : CPolynomial.toPoly f ≠ 0) (μ θ : Poly K) [Fact (Irreducible (CPolynomial.toPoly μ))]
    (hμ : (CPolynomial.toPoly μ).Monic) (M c : ℕ) (us : List (ℕ × ℕ))
    (hU : ∀ kl ∈ us, kl.1 < n ∧ (n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree) * kl.2 +
      (((CPolynomial.toPoly f).map σ).natDegree / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree) * kl.1 ≤ M)
    (x : Fin us.length → K)
    (hθg : ∀ t : L, evK σ t μ = 0 →
      evK σ t θ ^ Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree = ((CPolynomial.toPoly f).map σ).leadingCoeff)
    (τ : L) (hτ : evK σ τ μ = 0) :
    (∀ r < n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree,
      ∀ i < costK (n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)
          (((CPolynomial.toPoly f).map σ).natDegree / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree) M c r,
      ∀ q, ∑ j : Fin us.length, x j * (resCoords μ ((serInf (n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)
          (((CPolynomial.toPoly f).map σ).natDegree / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree) M
          (costK (n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)
            (((CPolynomial.toPoly f).map σ).natDegree / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree) M c r) r μ
          (auxBranch (Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)
            ((List.range (n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)).foldl (fun a r => max a
              (costK (n / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)
                (((CPolynomial.toPoly f).map σ).natDegree / Nat.gcd n ((CPolynomial.toPoly f).map σ).natDegree)
                M c r)) 0) μ f θ)
          (us.get j).1 (us.get j).2).getD i 0)).getD q 0 = 0) ↔
    ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤
      ordK3 n ((CPolynomial.toPoly f).map σ) (Risch.AlgC.M1.bVecL n us (fun j => σ (x j))) (.inr (evK σ τ θ)) := by
  classical
  set F := (CPolynomial.toPoly f).map σ with hF
  set g := Nat.gcd n F.natDegree with hg
  set e := n / g with he
  set β := F.natDegree / g with hβ
  set T := (List.range e).foldl (fun a r => max a (costK e β M c r)) 0 with hT
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hf0
  have hn0 : n ≠ 0 := by omega
  have hnL : (n : L) ≠ 0 := by exact_mod_cast hn0
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; omega
  have hgL : ((g : ℕ) : L) ≠ 0 := by exact_mod_cast hg0.ne'
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF0
  have hθne : ∀ t : L, evK σ t μ = 0 → evK σ t θ ≠ 0 := fun t ht h0 => by
    have := hθg t ht; rw [h0, zero_pow hg0.ne'] at this; exact hlc this.symm
  set u := evK σ τ θ with hu
  have hu0 := hθne τ hτ
  set W := brK g F.reverse 0 u with hWdef
  have hP : u ^ g = ((CPolynomial.toPoly f).reverse.map σ).coeff 0 := by
    rw [hθg τ hτ, ← reverse_map_inj σ σ.injective, coeff_zero_reverse]
  have hW : ∀ j < T, evK σ τ ((auxBranch g T μ f θ).getD j 0) = PowerSeries.coeff j W := by
    have := auxBranch_spec σ (evK σ τ) (evK_C σ τ) μ hμ hτ g T hgL f θ hu0 hP
      (kInv_spec σ g hgL μ θ hμ hθne τ hτ)
    rwa [← reverse_map_inj σ σ.injective] at this
  have hτ' : (CPolynomial.toPoly μ).eval₂ σ τ = 0 := by rw [← evK_apply]; exact hτ
  -- piece by piece
  have hpiece : ∀ r < e, (∀ i < costK e β M c r, ∀ q, ∑ j : Fin us.length, x j * (resCoords μ
      ((serInf e β M (costK e β M c r) r μ (auxBranch g T μ f θ) (us.get j).1 (us.get j).2).getD i 0)).getD q 0 = 0) ↔
      ((costK e β M c r : ℤ) : WithTop ℤ) ≤ Risch.G5.ordK g F.reverse
        (pieceK n e g β M (Risch.AlgC.M1.bVecL n us (fun j => σ (x j))) r) (some (0, u)) := by
    intro r hr
    have hcr := costK_le_max e β M c r hr
    rw [Risch.G5.ordK, if_pos hu0]
    simp only [Risch.G5.shiftK, Polynomial.C_0, add_zero, Polynomial.comp_X]
    rw [le_ofENat_order_iff, pieces_eq_sum n e g β M r heg he0 hr us hU _ W]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [map_sum]
    have hS : ∀ j : Fin us.length, (if (us.get j).1 % e = r then
        PowerSeries.coeff i (PowerSeries.C (σ (x j)) * PowerSeries.X ^ ((M - β * r) / e - β * ((us.get j).1 / e) -
          (us.get j).2) * W ^ ((us.get j).1 / e)) else 0) =
        σ (x j) * evK σ τ ((serInf e β M (costK e β M c r) r μ (auxBranch g T μ f θ) (us.get j).1 (us.get j).2).getD i 0) := by
      intro j
      rw [serInf_spec (evK σ τ) μ hμ hτ e β M _ r _ W (fun j' hj' => hW j' (by omega)) _ _ i hi]
      split_ifs
      · rw [mul_assoc, PowerSeries.coeff_C_mul]
      · rw [mul_zero]
    have hsum : ∑ j : Fin us.length, PowerSeries.coeff i (if (us.get j).1 % e = r then
        PowerSeries.C (σ (x j)) * PowerSeries.X ^ ((M - β * r) / e - β * ((us.get j).1 / e) - (us.get j).2) *
          W ^ ((us.get j).1 / e) else 0) =
        evK σ τ (∑ j : Fin us.length, CPolynomial.C (x j) *
          (serInf e β M (costK e β M c r) r μ (auxBranch g T μ f θ) (us.get j).1 (us.get j).2).getD i 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, evK_C, ← hS j]
      split_ifs <;> simp
    rw [hsum, ← ev_eq_zero_iff_root σ τ hτ', ← resCoords_zero_iff hμ]
    refine forall_congr' fun q => ?_
    rw [resCoords_sum hμ]
  -- the weights of `b`
  have hw : ∀ k : Fin n, Risch.AlgC.M1.bVecL n us (fun j => σ (x j)) k ≠ 0 →
      e * (Risch.AlgC.M1.bVecL n us (fun j => σ (x j)) k).natDegree + β * (k : ℕ) ≤ M := by
    intro k hk
    have hmem := mem_of_coeff_bVecL_ne us _ k _ (by rw [Ne, ← leadingCoeff_eq_zero] at hk; exact hk)
    exact (hU _ hmem).2
  have hroot : (infDatumK1 n F).R.IsRoot u := by
    show (X ^ Nat.gcd n F.natDegree - Polynomial.C F.leadingCoeff).IsRoot _
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, hθg τ hτ, sub_self]
  constructor
  · intro h
    exact ordK3_inr_ge_of_pieces n hnL F hF0 _ M c hw u hroot (fun r => (hpiece r r.2).1 (h r r.2))
  · intro h r hr
    exact (hpiece r hr).2 (pieces_of_ordK3_inr_ge n hnL F hF0 _ M c hw u hroot h ⟨r, hr⟩)

end Series

end Risch.AlgC.M3
