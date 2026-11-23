import Risch.AlgC.M1.OrdRedRed
import Risch.AlgC.M1.OrdRedNewton

/-!
# ADR 0054 `ordRed`: the truncated series, after evaluation

For a ring hom `φ : 𝔽_p[x] → L` killing a monic `μ` (evaluation at a root of `μ̄`), the lists of
`OrdRedComp` give the first `c` coefficients of the power series they stand for: products (`oMul`),
powers (`oPow`), the Taylor shift (`oTaylor`), and the branch (`oBranch`, which agrees with G5's
`brK` up to `tᶜ`).
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]

/-- The power series a list of residues stands for. -/
noncomputable def oSer (φ : PF p →+* L) (a : List (PF p)) : PowerSeries L :=
  PowerSeries.mk fun i => φ (a.getD i 0)

lemma coeff_oSer (φ : PF p →+* L) (a : List (PF p)) (i : ℕ) :
    PowerSeries.coeff i (oSer φ a) = φ (a.getD i 0) := PowerSeries.coeff_mk _ _

/-- Reduction mod `μ` is invisible to `φ` when `φ μ = 0`. -/
lemma φ_modByMonic (φ : PF p →+* L) (μ r : PF p) (hμ : (CPolynomial.toPoly μ).Monic)
    (hφ : φ μ = 0) : φ (r.modByMonic μ) = φ r := by
  have h := CPolynomial.modByMonic_add_mul_divByMonic r μ ((CPolynomial.monic_toPoly_iff μ).2 hμ)
  conv_rhs => rw [← h]
  rw [map_add, map_mul, hφ, zero_mul, add_zero]

/-- The coefficients of a product depend only on lower coefficients. -/
lemma coeff_mul_congr {A B A' B' : PowerSeries L} (c : ℕ)
    (hA : ∀ j < c, PowerSeries.coeff j A = PowerSeries.coeff j A')
    (hB : ∀ j < c, PowerSeries.coeff j B = PowerSeries.coeff j B') :
    ∀ i < c, PowerSeries.coeff i (A * B) = PowerSeries.coeff i (A' * B') := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [hA x.1 (by omega), hB x.2 (by omega)]

section Mul

variable (φ : PF p →+* L) (μ : PF p) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : φ μ = 0)
include hμ hφ

lemma oMul_spec (c : ℕ) (a b : List (PF p)) :
    ∀ i < c, φ ((oMul p c μ a b).getD i 0) = PowerSeries.coeff i (oSer φ a * oSer φ b) := by
  intro i hi
  rw [oMul, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    φ_modByMonic φ μ _ hμ hφ, map_list_sum, List.map_map, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff_oSer]
  -- (List.sum over range = Finset sum)

lemma oPow_spec (c : ℕ) (a : List (PF p)) :
    ∀ k, ∀ i < c, φ ((oPow p c μ a k).getD i 0) = PowerSeries.coeff i (oSer φ a ^ k) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [oPow, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp [φ_modByMonic φ μ _ hμ hφ]
  | succ k ih =>
    intro i hi
    rw [oPow, oMul_spec φ μ hμ hφ c _ _ i hi, pow_succ]
    refine coeff_mul_congr c (fun j hj => ?_) (fun j _ => rfl) i hi
    rw [coeff_oSer, ih j hj]

end Mul

section Taylor

variable [Algebra (ZMod p) L] (θ : L)

/-- Evaluation at `θ`: `𝔽_p[x] → L`. -/
noncomputable def oEv : PF p →+* L :=
  (Polynomial.eval₂RingHom (algebraMap (ZMod p) L) θ).comp
    (CPolynomial.ringEquiv : PF p ≃+* (ZMod p)[X]).toRingHom

lemma oEv_apply (r : PF p) :
    oEv θ r = (CPolynomial.toPoly r).eval₂ (algebraMap (ZMod p) L) θ := by
  simp [oEv, CPolynomial.ringEquiv_apply]

lemma oEv_C (a : ZMod p) : oEv θ (CPolynomial.C a) = algebraMap (ZMod p) L a := by
  rw [oEv_apply, CPolynomial.C_toPoly, eval₂_C]

/-- The series of `[α, 1]` is `α + t`. -/
lemma oSer_lin (α : PF p) : oSer (oEv θ) [α, 1] = PowerSeries.C (oEv θ α) + PowerSeries.X := by
  ext k
  rw [coeff_oSer, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases k with _ | _ | k <;> simp

variable (μ : PF p) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : oEv θ μ = 0)
include hμ hφ

/-- `oTaylor` is the Taylor shift `F(α + t)`. -/
lemma oTaylor_spec (c : ℕ) (F α : PF p) :
    ∀ i < c, oEv θ ((oTaylor p c μ F α).getD i 0) =
      PowerSeries.coeff i (shiftK ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)) (oEv θ α)) := by
  intro i hi
  set G := (CPolynomial.toPoly F).map (algebraMap (ZMod p) L) with hG
  have hGdeg : G.natDegree < F.natDegree + 1 := by
    have := natDegree_map_le (f := algebraMap (ZMod p) L) (p := CPolynomial.toPoly F)
    rw [← CPolynomial.natDegree_toPoly] at this
    rw [hG]
    omega
  have hshift : shiftK G (oEv θ α) =
      ∑ j ∈ Finset.range (F.natDegree + 1),
        PowerSeries.C (G.coeff j) * (PowerSeries.C (oEv θ α) + PowerSeries.X) ^ j := by
    rw [shiftK, Polynomial.comp, eval₂_eq_sum_range' C hGdeg]
    rw [show ((∑ j ∈ Finset.range (F.natDegree + 1), C (G.coeff j) * (X + C (oEv θ α)) ^ j : L[X]) :
        PowerSeries L) = ∑ j ∈ Finset.range (F.natDegree + 1),
          ((C (G.coeff j) * (X + C (oEv θ α)) ^ j : L[X]) : PowerSeries L) from
      map_sum (Polynomial.coeToPowerSeries.ringHom (R := L)) _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_C,
      Polynomial.coe_C, Polynomial.coe_X, add_comm PowerSeries.X]
  rw [hshift, map_sum, oTaylor, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_range, φ_modByMonic _ μ _ hμ hφ, map_list_sum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_mul, oEv_C]
  rw [oPow_spec (oEv θ) μ hμ hφ c _ j i hi, oSer_lin, PowerSeries.coeff_C_mul, hG, coeff_map,
    ← CPolynomial.coeff_toPoly]

end Taylor

section Branch

variable [Algebra (ZMod p) L] (θ : L) (μ : PF p) (hμ : (CPolynomial.toPoly μ).Monic)
  (hφ : oEv θ μ = 0)

/-- The Newton lists before the fold's `c`-th step. -/
def oList (n c : ℕ) (y₀ : PF p) (G : List (PF p)) : List (PF p) :=
  (List.range c).foldl (oStep p n μ y₀ G) []

lemma oList_succ (n c : ℕ) (y₀ : PF p) (G : List (PF p)) :
    oList μ n (c + 1) y₀ G = oStep p n μ y₀ G (oList μ n c y₀ G) c := by
  rw [oList, List.range_succ, List.foldl_append]; rfl

lemma oList_length (n : ℕ) (y₀ : PF p) (G : List (PF p)) : ∀ c, (oList μ n c y₀ G).length = c
  | 0 => rfl
  | c + 1 => by
    rw [oList_succ, oStep]
    split_ifs with h
    · subst h; rfl
    · rw [List.length_append, oList_length n y₀ G c]; rfl

lemma oList_getD (n : ℕ) (y₀ : PF p) (G : List (PF p)) :
    ∀ c c', c ≤ c' → ∀ j < c, (oList μ n c' y₀ G).getD j 0 = (oList μ n c y₀ G).getD j 0 := by
  intro c c' hcc'
  induction c' with
  | zero => intro j hj; omega
  | succ c' ih =>
    intro j hj
    rcases Nat.lt_or_ge c (c' + 1) with h | h
    · rw [oList_succ, oStep]
      split_ifs with h0
      · omega
      · rw [List.getD_append _ _ _ _ (by rw [oList_length]; omega)]
        exact ih (by omega) j hj
    · have : c = c' + 1 := by omega
      subst this; rfl

include hμ hφ

/-- **The branch.** `oBranch` agrees with G5's `brK` up to `tᶜ`. -/
lemma oBranch_spec (n c : ℕ) (hn : ((n : ℕ) : L) ≠ 0) (F α y₀ : PF p)
    (hη : oEv θ y₀ ≠ 0)
    (hP : oEv θ y₀ ^ n = ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)).eval (oEv θ α))
    (hinv : oEv θ (oInv p n μ y₀) * (n * oEv θ y₀ ^ (n - 1)) = 1) :
    ∀ j < c, oEv θ ((oBranch p n c μ F α y₀).getD j 0) =
      PowerSeries.coeff j (brK n ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)) (oEv θ α)
        (oEv θ y₀)) := by
  classical
  set φ := oEv (p := p) θ with hφdef
  set Gb := (CPolynomial.toPoly F).map (algebraMap (ZMod p) L)
  set G := oTaylor p c μ F α with hGdef
  set y : ℕ → L := fun j => φ ((oList μ n (j + 1) y₀ G).getD j 0) with hydef
  have hB : oBranch p n c μ F α y₀ = oList μ n c y₀ G := rfl
  have hy_eq : ∀ j < c, φ ((oList μ n c y₀ G).getD j 0) = y j := fun j hj => by
    rw [hydef]; simp only; rw [oList_getD μ n y₀ G (j + 1) c (by omega) j (by omega)]
  have hy0 : y 0 = φ y₀ := by
    have hy0' : y 0 = φ ((oStep p n μ y₀ G (oList μ n 0 y₀ G) 0).getD 0 0) := by
      rw [hydef]; simp only; rw [oList_succ]
    rw [hy0', oStep, if_pos rfl, List.getD_cons_zero]
    exact φ_modByMonic φ μ _ hμ hφ
  -- Newton's recursion
  have hrec : ∀ i, 1 ≤ i → i < c → y i = φ (oInv p n μ y₀) *
      (PowerSeries.coeff i (shiftK Gb (φ α)) - PowerSeries.coeff i
        (((PowerSeries.trunc i (PowerSeries.mk y) : Polynomial L) : PowerSeries L) ^ n)) := by
    intro i hi1 hic
    have hoS : oSer φ (oList μ n i y₀ G) =
        ((PowerSeries.trunc i (PowerSeries.mk y) : Polynomial L) : PowerSeries L) := by
      ext j
      rw [coeff_oSer, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hj
      · rw [PowerSeries.coeff_mk, hydef]; simp only
        rw [oList_getD μ n y₀ G (j + 1) i (by omega) j (by omega)]
      · rw [List.getD_eq_default _ _ (by rw [oList_length]; omega), map_zero]
    have hyi : y i = φ ((oStep p n μ y₀ G (oList μ n i y₀ G) i).getD i 0) := by
      rw [hydef]; simp only; rw [oList_succ]
    rw [hyi, oStep, if_neg (show i ≠ 0 by omega), List.getD_append_right _ _ _ _ (by rw [oList_length]),
      oList_length, Nat.sub_self, List.getD_cons_zero, φ_modByMonic φ μ _ hμ hφ, map_mul, map_sub,
      oTaylor_spec θ μ hμ hφ c F α i hic, oPow_spec φ μ hμ hφ (i + 1) _ n i (by omega), hoS]
  have hnewt := newton_coeff n c (shiftK Gb (φ α)) y (φ (oInv p n μ y₀)) (by rw [hy0]; exact hinv)
    (by
      rw [hy0, hP, shiftK, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add,
        eval_X, eval_C, zero_add])
    hrec
  obtain ⟨hbr, hbr0⟩ := brK_spec' n hn Gb (φ α) (φ y₀) hη hP
  have huniq := coeff_eq_of_pow_coeff_eq n hn (brK n Gb (φ α) (φ y₀)) (PowerSeries.mk y) c
    (by rw [hbr0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hy0])
    (by rw [hbr0]; exact hη)
    (fun i hi => by rw [hbr, hnewt i hi])
  intro j hj
  rw [hB, hy_eq j hj, huniq j hj, PowerSeries.coeff_mk]

end Branch

end Risch.AlgC.M1
