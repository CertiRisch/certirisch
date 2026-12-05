import Risch.AlgC.M3.InfWdeg3
import Risch.AlgC.M2.RB.PrinKGen
import Risch.AlgC.M3.InfMatch3
import Risch.AlgC.M3.OrdInf3
import Risch.AlgC.M3.PrinK3Aux

/-!
# ADR 0060 stage S5a: pole bounds at every place at infinity with an integer bound (for `prinOfK3`'s completeness)

`inf_wdegK_all` (M3-S7) with the bound `log v_w(z) ≤ c` (`c : ℤ`, not a multiple of `e`): every coordinate has
`n·deg bⱼ + j·deg f ≤ g·c`, and `c ≥ 0` for `z ≠ 0` (a nonzero function with no poles at all is a constant,
whose value is `1`). This is milestone 2's `degBnd_iffK` (one place) on K1, read at every place at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open Polynomial IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **The weight bound at every place at infinity, natural bound** (`e·deg bⱼ + β·j ≤ N`). -/
theorem inf_wdeg_nat3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (b : Fin C.n → Polynomial K) (z : FF C) (hz : Risch.G5.K.InRK C z b) (N : ℕ)
    (hval : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) z ≤ WithZero.exp (N : ℤ)) :
    ∀ j : Fin C.n, b j ≠ 0 → C.n * (b j).natDegree + (j : ℕ) * f.natDegree ≤ Nat.gcd C.n f.natDegree * N := by
  classical
  intro j hj
  have hf0 := superF_ne_zero3 hf
  have hn := Risch.G5.K.two_le_n_of_superFK hf
  let _ : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set σ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K) with hσ
  have htp0 : CompPoly.CPolynomial.toPoly f ≠ 0 := fun h =>
    hf0 (CompPoly.CPolynomial.toPoly_injective (h.trans CompPoly.CPolynomial.toPoly_zero.symm))
  set F := (CompPoly.CPolynomial.toPoly f).map σ with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 htp0
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, Polynomial.natDegree_map_eq_of_injective σ.injective, CompPoly.CPolynomial.natDegree_toPoly]
  have hnK : (C.n : AlgebraicClosure K) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  have hz0 : z ≠ 0 := Risch.G5.K.ne_zero_of_inRK C hf hz (fun h => hj (congrFun h j))
  set g := Nat.gcd C.n f.natDegree with hg
  set e := C.n / g with he
  set β := f.natDegree / g with hβ
  have heg : e * g = C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = f.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hroot : ∀ u, (infDatumK1 C.n F).R.IsRoot u →
      ((infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R.map σ).IsRoot u := by
    intro u hu
    have h1 : (infDatumK1 C.n F).R = ((infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R).map σ := by
      show Polynomial.X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff = _
      rw [show (infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R =
        Polynomial.X ^ Nat.gcd C.n (CompPoly.CPolynomial.toPoly f).natDegree -
          Polynomial.C (CompPoly.CPolynomial.toPoly f).leadingCoeff from rfl,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hF,
        Polynomial.natDegree_map_eq_of_injective σ.injective, Polynomial.leadingCoeff_map_of_injective σ.injective]
    rw [← h1]; exact hu
  have key : ∀ u, (infDatumK1 C.n F).R.IsRoot u →
      ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 C.n F (fun k => (b k).map σ) (.inr u) := by
    intro u hu
    obtain ⟨w, hw⟩ := over_inr_exists hf hf0 σ u (hroot u hu)
    rw [ordK3_bridge_inf_gen σ hf hf0 w z b hz hz0 u hw]
    have hvz : Risch.GC.K.Place.val C (.inr w) z ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 hz0)
    have hle : WithZero.log (Risch.GC.K.Place.val C (.inr w) z) ≤ (N : ℤ) :=
      (WithZero.log_le_iff_le_exp hvz).2 (hval w)
    exact WithTop.coe_le_coe.2 (by linarith)
  have hbj : (b j).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hj
  have hw := weight_le_inf3 C.n hnK F hF0 (fun k => (b k).map σ) N key j hbj
  rw [hFd, Polynomial.natDegree_map_eq_of_injective σ.injective] at hw
  generalize (b j).natDegree = a at hw ⊢
  generalize (j : ℕ) = jj at hw ⊢
  change e * a + β * jj ≤ N at hw
  have h2 := Nat.mul_le_mul_right g hw
  rw [← heg, ← hβg]
  nlinarith [h2]

/-- `vecL` in `powBK` is in `R` with coordinates `toPoly (lget u k)`. -/
lemma inRK_vecL3 {C : Curve K} [Fact (Irreducible C.toPolyK)] (u : List (Poly K)) :
    Risch.G5.K.InRK C (Risch.GC.K.vecL (powBK C.n) C u) (fun k => CPolynomial.toPoly (lget u k)) := by
  rw [Risch.G5.K.InRK, Risch.GC.K.vecL_powB, ← Fin.sum_univ_eq_sum_range (fun i =>
    algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (lget u i)) * yF C ^ i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← IsScalarTower.algebraMap_apply]

/-- **`L(0) = K` on K1**: an element of `R` with no poles at infinity is a constant (every coordinate but the
constant term vanishes). -/
theorem eq_const3 {C : Curve K} [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (hd1 : 1 ≤ f.natDegree) (u : List (Poly K))
    (hinf : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u) ≤ 1) :
    Risch.GC.K.vecL (powBK C.n) C u =
      algebraMap (Polynomial K) (FF C) (Polynomial.C ((CPolynomial.toPoly (lget u 0)).coeff 0)) := by
  have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  have hw := inf_wdeg_nat3 C f hf _ _ (inRK_vecL3 u) 0 (fun w => by rw [Nat.cast_zero, WithZero.exp_zero]; exact hinf w)
  have hz : ∀ k < C.n, CPolynomial.toPoly (lget u k) ≠ 0 → k = 0 ∧ (CPolynomial.toPoly (lget u k)).natDegree = 0 := by
    intro k hk h0
    have := hw ⟨k, hk⟩ h0
    simp only [mul_zero] at this
    have h1 : k ≤ k * f.natDegree := Nat.le_mul_of_pos_right k hd1
    have h2 : (CPolynomial.toPoly (lget u k)).natDegree ≤ C.n * (CPolynomial.toPoly (lget u k)).natDegree :=
      Nat.le_mul_of_pos_left _ (by omega)
    change C.n * (CPolynomial.toPoly (lget u k)).natDegree + k * f.natDegree ≤ 0 at this
    omega
  rw [Risch.GC.K.vecL_powB, Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one]
    congr 1
    by_cases h0 : CPolynomial.toPoly (lget u 0) = 0
    · rw [h0]; simp
    · exact Polynomial.eq_C_of_natDegree_eq_zero (hz 0 (by omega) h0).2
  · intro k hk hk0
    by_cases h0 : CPolynomial.toPoly (lget u k) = 0
    · rw [h0, map_zero, zero_mul]
    · exact absurd (hz k (Finset.mem_range.1 hk) h0).1 hk0
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The weight bound at every place at infinity, integer bound**: `n·deg uⱼ + j·deg f ≤ g·c`, and `c ≥ 0`. -/
theorem inf_wdeg_int3 {C : Curve K} [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (hd1 : 1 ≤ f.natDegree) (u : List (Poly K)) (hu0 : Risch.GC.K.vecL (powBK C.n) C u ≠ 0) (c : ℤ)
    (hval : ∀ w : Risch.GC.K.InfPlace C,
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u) ≤ WithZero.exp c) :
    0 ≤ c ∧ ∀ j < C.n, lget u j ≠ 0 →
      ((C.n * (lget u j).natDegree + j * f.natDegree : ℕ) : ℤ) ≤ Nat.gcd C.n f.natDegree * c := by
  have hc : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have hle : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u) ≤ 1 :=
      fun w => (hval w).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    have hcst := eq_const3 hf hd1 u hle
    set q := (CPolynomial.toPoly (lget u 0)).coeff 0
    have hq : q ≠ 0 := by
      rintro hq0; apply hu0; rw [hcst, hq0, Polynomial.C_0, map_zero]
    obtain ⟨w⟩ := Risch.G5.K.exists_infPlace'K C
    have h1 := hval w
    rw [hcst, val_C_K q hq] at h1
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    omega
  refine ⟨hc, fun j hj h0 => ?_⟩
  have hw := inf_wdeg_nat3 C f hf _ _ (inRK_vecL3 u) c.toNat (fun w => by
    rw [Int.toNat_of_nonneg hc]; exact hval w) ⟨j, hj⟩
    (fun h => h0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
  rw [CPolynomial.natDegree_toPoly] at hw
  have := (Nat.cast_le (α := ℤ)).2 hw
  push_cast at this ⊢
  rw [Int.toNat_of_nonneg hc] at this
  simpa [CPolynomial.natDegree_toPoly] using this

/-- The largest multiplicity bounds every multiplicity. -/
lemma le_maxInf (l : List ℤ) : ∀ x ∈ l, x ≤ maxInf l := by
  intro x hx
  unfold maxInf
  have key : ∀ (l : List ℤ) (a : ℤ), ∀ y ∈ l, y ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a y hy; simp at hy
    | cons z l ih =>
      intro a y hy
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hy with rfl | hy
      · have : ∀ (l : List ℤ) (b : ℤ), b ≤ l.foldl max b := by
          intro l; induction l with
          | nil => intro b; simp
          | cons w l ih' => intro b; rw [List.foldl_cons]; exact (le_max_left _ _).trans (ih' _)
        exact (le_max_right _ _).trans (this l _)
      · exact ih _ y hy
  exact key l _ x hx

section Supp

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : Risch.GC.OrderBasis K} {mc : Risch.GC.MaxCert K} {Bi : Risch.GC.OrderBasis K} {mci : Risch.GC.MaxCert K}
  {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "tp" => CPolynomial.toPoly

/-- **`log v_w(x) = n/g` at every place at infinity** (it is listed; the witness's ramification). -/
lemma log_val_x_inf3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (w : Risch.GC.K.InfPlace C) :
    WithZero.log (Risch.GC.K.Place.val C (.inr w) (xF C)) = ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) := by
  obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hs w
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.getElem_mem hi))
  have hX : tp s.inf.π = X := by rw [hs.piInf, pXK, CPolynomial.X_toPoly]
  have : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hval⟩ := hPl
  have hint := hint_of_val hval
  have hbr : ∀ (z : FF C) (k : ℤ), Risch.GC.K.Place.val C (.inr w) z ≤ WithZero.exp k ↔
      (((-k : ℤ)) : WithTop ℤ) ≤ (ε (Risch.GC.K.phiInf C z)).orderTop := fun z k =>
    Risch.GC.K.valuation_le_iff w.1 hval hint (Risch.GC.K.phiInf C z) k
  rw [log_val_x_listed hε pc hX w hbr, wi_e_eq hε pc hf hX w hval]

/-- A nonzero polynomial's value at a place at infinity: `exp((n/g)·deg)`. -/
lemma val_poly_inf3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (w : Risch.GC.K.InfPlace C) (p : K[X]) (hp : p ≠ 0) :
    Risch.GC.K.Place.val C (.inr w) (ιA p) =
      WithZero.exp (((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) * p.natDegree) := by
  have hx := log_val_x_inf3 hs hf w
  have hvx : Risch.GC.K.Place.val C (.inr w) (xF C) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 (Risch.GC.K.xF_ne_zero C))
  rw [← Risch.G5.K.vInf_applyK, Risch.G5.K.vInf_polyK C w p hp, Risch.G5.K.vInf_applyK,
    ← WithZero.exp_log hvx, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]

/-- **Clearing a principal divisor on K1:** `δ·a` has coordinates within the bounds of the unknowns, for any lower
bound `mn` of the multiplicities at infinity (`minInf` for `D`, `−maxInf` for `−D`). -/
theorem exists_cleared3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx3 C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a) (mn : ℤ)
    (hmn : ∀ x ∈ mD.inf, mn ≤ x) :
    ∃ u0 : List (Poly K), Risch.GC.K.vecL (powBK C.n) C u0 = ιA (tp (piPow (s.fins.map (·.π)) (aexpOfK s mD))) * a ∧
      (∀ k < C.n, tp (lget u0 k) ≠ 0 → ((tp (lget u0 k)).natDegree : ℤ) ≤
        M1.degBnd C.n ((Risch.GC.K.superF C).getD 0).natDegree
          (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * mn) k) ∧
      0 ≤ (((C.n / Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree *
        (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree : ℕ) : ℤ) - mn) := by
  classical
  obtain ⟨f, hf, hd2, -, -⟩ := hc.ex
  set δ := piPow (s.fins.map (·.π)) (aexpOfK s mD) with hδdef
  have hlenA := aexpOfK_length hm
  have hδ : tp δ ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  set z0 := ιA (tp δ) * a with hz0
  have hz00 : z0 ≠ 0 := mul_ne_zero hδA ha.1
  have hint : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), v.valuation (FF C) z0 ≤ 1 := by
    intro v
    rw [hz0, Valuation.map_mul]
    by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal
    · obtain ⟨k, hk, i, hi, hv⟩ := hn
      have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s mD) hlenA v hv
      have h2 := val_a_eqK mD E a hE ha (.inl v)
      rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v hv] at h2
      have h3 := tWK_eq hs mD hm k hk i hi
      simp only [Risch.GC.K.Place.val] at h1 h2
      rw [h1, h2, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w v.asIdeal := by
        intro fw hfw w hw hP
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hn ⟨k, hk, i, hi, hP⟩
      have h2 := val_a_eqK mD E a hE ha (.inl v)
      rw [Risch.GC.K.wdivFun_inl_zero C v hun] at h2
      simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
      rw [h2, mul_one]
      exact Risch.GC.K.val_poly_le_one v _
  have hzint : z0 ∈ integralClosure (Polynomial K) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z0 hint
    rw [← hy]; exact y.2
  obtain ⟨u0, -, hu0⟩ := Risch.GC.K.exists_coords_of hc.hmax hc.hspan z0 hzint
  -- the bound at every place at infinity
  have hval : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u0) ≤
      WithZero.exp (((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) * δ.natDegree - mn) := by
    intro w
    obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hs w
    have h2 := val_a_eqK mD E a hE ha (.inr w)
    rw [Risch.GC.K.wdivFun_inr_of C hs hm i hi w hPl] at h2
    have hmi : mn ≤ mD.inf.getD i 0 := by
      obtain ⟨-, -, h3⟩ := Risch.GC.K.checkMults_spec hm
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hmn _ (List.getElem_mem _)
    rw [hu0, hz0, placeVal_mulK, val_poly_inf3 hs hf w _ hδ, h2, ← WithZero.exp_add, WithZero.exp_le_exp,
      CPolynomial.natDegree_toPoly]
    simp only [CPolynomial.natDegree_toPoly] at hmi ⊢
    omega
  have hd1 : 1 ≤ f.natDegree := by omega
  obtain ⟨hc0, hb⟩ := inf_wdeg_int3 hf hd1 u0 (by rw [hu0]; exact hz00) _ hval
  refine ⟨u0, hu0, fun k hk h0 => ?_, by rw [hf, Option.getD_some]; push_cast; push_cast at hc0; exact hc0⟩
  have h0' : lget u0 k ≠ 0 := fun h => h0 (by rw [h, CPolynomial.toPoly_zero])
  have hk' := hb k hk h0'
  have hg : (Nat.gcd C.n f.natDegree : ℤ) * ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) = C.n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [hf, Option.getD_some, M1.degBnd, CPolynomial.natDegree_toPoly]
  have hn0 : (0 : ℤ) < C.n := by have := Risch.G5.K.two_le_n_of_superFK hf; omega
  rw [Int.le_ediv_iff_mul_le hn0]
  have hge : (Nat.gcd C.n f.natDegree : ℤ) * (((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) * δ.natDegree - mn) =
      C.n * δ.natDegree - Nat.gcd C.n f.natDegree * mn := by
    rw [mul_sub, ← mul_assoc, hg]
  rw [hge] at hk'
  push_cast at hk' ⊢
  simp only [CPolynomial.natDegree_toPoly] at hk' ⊢
  linarith

end Supp

end Risch.AlgC.M3
