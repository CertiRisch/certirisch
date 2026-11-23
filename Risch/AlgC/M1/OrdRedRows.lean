import Risch.AlgC.M1.OrdRedSeries

/-!
# ADR 0054 `ordRed`: what a solution of the system says

* `exists_kernel_rows`: when `solvableN` holds, some nonzero `v` satisfies every row.
* `bVec`: the polynomial vector a solution stands for (`b_k = Σ v_{(k,l)} xˡ`).
* `ram_dvd`: the rows of a ramified place give `π̄^{⌈(c − k)/n⌉} ∣ b_k`.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5

variable {p : ℕ} [Fact p.Prime]

/-- A kernel vector of the rows' matrix satisfies every row. -/
lemma exists_kernel_rows (R : List (List (ZMod p))) (U : List (ℕ × ℕ))
    (h : (Risch.Linear.kernelF R.length U.length
      (fun i j => (R.getD i []).getD j 0 : Matrix (Fin R.length) (Fin U.length) (ZMod p))).any
        (fun v => decide (v ≠ 0)) = true) :
    ∃ v : Fin U.length → ZMod p, v ≠ 0 ∧ ∀ ρ ∈ R, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0 := by
  obtain ⟨v, hv, hne⟩ := List.any_eq_true.1 h
  refine ⟨v, of_decide_eq_true hne, fun ρ hρ => ?_⟩
  have hk := Risch.Linear.kernelF_eq R.length U.length
    (fun i j => (R.getD i []).getD j 0 : Matrix (Fin R.length) (Fin U.length) (ZMod p))
  rw [hk] at hv
  have hA := (Risch.Linear.kernel_spec _ _ _).1 v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
  have := congrFun hA ⟨i, hi⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
  rw [List.getD_eq_getElem _ _ hi] at this
  exact this

/-- The polynomial vector of a solution: `b_k = Σ_{(k,l) ∈ U} v_{(k,l)} xˡ`. -/
noncomputable def bVec (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p) :
    Fin n → (ZMod p)[X] := fun k =>
  ∑ j : Fin U.length, if (U.get j).1 = k.1 then C (v j) * X ^ (U.get j).2 else 0

/-- A polynomial of degree `< d` whose coefficients below `d` vanish is zero. -/
lemma eq_zero_of_coeff_lt (P : (ZMod p)[X]) (d : ℕ) (hP : P.degree < d)
    (h : ∀ r < d, P.coeff r = 0) : P = 0 := by
  ext r
  by_cases hr : r < d
  · exact h r hr
  · rw [coeff_zero]
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (by exact_mod_cast not_lt.1 hr))

/-- **The ramified rows.** If `v` satisfies the rows of a ramified place, then
`π̄^{⌈(c − k)/n⌉}` divides each `b_k`. -/
lemma ram_dvd (n : ℕ) (π : PF p) (hπ : (CPolynomial.toPoly π).Monic) (c : ℤ)
    (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p)
    (hv : ∀ ρ ∈ rowsRam p n π c U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0) (k : Fin n) :
    (CPolynomial.toPoly π) ^ ceilPos (c - (k : ℕ)) n ∣ bVec n U v k := by
  classical
  set πk : PF p := π ^ ceilPos (c - (k : ℕ)) n with hπk
  have hπkm : (CPolynomial.toPoly πk).Monic := by
    rw [hπk, CPolynomial.toPoly_pow]; exact hπ.pow _
  have hπk' : CPolynomial.toPoly πk = (CPolynomial.toPoly π) ^ ceilPos (c - (k : ℕ)) n := by
    rw [hπk, CPolynomial.toPoly_pow]
  rw [← hπk', ← Polynomial.modByMonic_eq_zero_iff_dvd hπkm]
  -- the remainder is the combination the rows test
  have hrem : bVec n U v k %ₘ CPolynomial.toPoly πk =
      ∑ j : Fin U.length, if (U.get j).1 = k.1 then
        C (v j) * CPolynomial.toPoly ((CPolynomial.X ^ (U.get j).2 : PF p).modByMonic πk) else 0 := by
    rw [bVec, ← Polynomial.modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Polynomial.modByMonicHom_apply, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _
        ((CPolynomial.monic_toPoly_iff _).2 hπkm)]
      simp only [CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
      rw [← smul_eq_C_mul, Polynomial.smul_modByMonic, smul_eq_C_mul]
    · simp
  rw [hrem]
  apply eq_zero_of_coeff_lt _ (CPolynomial.toPoly πk).natDegree
  · rw [← degree_eq_natDegree hπkm.ne_zero]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.2
      (by rw [Ne, degree_eq_bot]; exact hπkm.ne_zero))).2 fun j _ => ?_)
    split_ifs
    · rw [← smul_eq_C_mul]
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff _).2 hπkm)]
      exact degree_modByMonic_lt _ hπkm
    · rw [degree_zero]
      exact WithBot.bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact hπkm.ne_zero)
  · intro r hr
    have hrow : (U.map fun kl => if kl.1 = k.1 then
        ((CPolynomial.X ^ kl.2 : PF p).modByMonic πk).coeff r else 0) ∈ rowsRam p n π c U := by
      rw [rowsRam, List.mem_flatMap]
      refine ⟨k, List.mem_range.2 k.2, List.mem_map.2 ⟨r, List.mem_range.2 ?_, rfl⟩⟩
      rw [CPolynomial.natDegree_toPoly]; exact hr
    have := hv _ hrow
    rw [finsetSum_coeff]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    have hg : U.get j = U[j.1] := rfl
    by_cases hk : (U.get j).1 = k.1
    · rw [if_pos hk, if_pos (hg ▸ hk), coeff_C_mul, ← CPolynomial.coeff_toPoly, mul_comm, hg]
    · rw [if_neg hk, if_neg (hg ▸ hk), coeff_zero, zero_mul]

section Unram

variable {L : Type*} [Field L] [Algebra (ZMod p) L]

/-- Coordinates of reduced residues: the entries of `oMul` have degree `< deg μ`. -/
lemma degree_oMul_lt (c : ℕ) (μ : PF p) (hμ : (CPolynomial.toPoly μ).Monic) (a b : List (PF p))
    (i : ℕ) : (CPolynomial.toPoly ((oMul p c μ a b).getD i 0)).degree <
      (CPolynomial.toPoly μ).natDegree := by
  rw [← degree_eq_natDegree hμ.ne_zero]
  by_cases hi : i < c
  · rw [oMul, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff _).2 hμ)]
    exact degree_modByMonic_lt _ hμ
  · rw [List.getD_eq_default _ _ (by simpa [oMul] using hi), CPolynomial.toPoly_zero, degree_zero]
    exact WithBot.bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact hμ.ne_zero)

lemma shiftK_C' (a ξ : L) : shiftK (C a) ξ = PowerSeries.C a := by
  rw [shiftK, Polynomial.C_comp, Polynomial.coe_C]

lemma shiftK_X' (ξ : L) : shiftK (X : L[X]) ξ = PowerSeries.C ξ + PowerSeries.X := by
  rw [shiftK, Polynomial.X_comp, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

/-- `shiftK` of a monomial `xˡ`. -/
lemma shiftK_X_pow (ξ : L) (l : ℕ) :
    shiftK ((X : L[X]) ^ l) ξ = (PowerSeries.C ξ + PowerSeries.X) ^ l := by
  rw [shiftK, X_pow_comp, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C,
    add_comm]

/-- **The unramified rows.** If `v` satisfies the rows of an unramified place, then at every root
`θ` of `μ̄` the first `c` coefficients of the branch sum `Σ_k b_k(ξ + t)·brKᵏ` vanish. -/
lemma unram_coeff (n : ℕ) (hn : ((n : ℕ) : L) ≠ 0) (F : PF p) (w : PlaceW) (c : ℕ)
    (U : List (ℕ × ℕ)) (hU : ∀ j : Fin U.length, (U.get j).1 < n) (v : Fin U.length → ZMod p)
    (hv : ∀ ρ ∈ rowsUnram p n F w c U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (θ : L) (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic) (hφ : oEv θ (oRedP p w.μ) = 0)
    (hη : oEv θ (oRedP p (lget w.ys 0)) ≠ 0)
    (hP : oEv θ (oRedP p (lget w.ys 0)) ^ n = ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)).eval
      (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))))
    (hinv : oEv θ (oInv p n (oRedP p w.μ) (oRedP p (lget w.ys 0))) *
      (n * oEv θ (oRedP p (lget w.ys 0)) ^ (n - 1)) = 1) :
    ∀ i < c, PowerSeries.coeff i (∑ k : Fin n,
      shiftK ((bVec n U v k).map (algebraMap (ZMod p) L))
        (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))) *
      brK n ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L))
        (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))) (oEv θ (oRedP p (lget w.ys 0))) ^ (k : ℕ)) = 0 := by
  classical
  intro i hi
  set μ := oRedP p w.μ with hμdef
  set α := (oRedP p w.α).modByMonic μ with hαdef
  set y₀ := oRedP p (lget w.ys 0) with hy₀def
  set φ := oEv (p := p) θ
  set ξ := φ α
  set Gb := (CPolynomial.toPoly F).map (algebraMap (ZMod p) L)
  set B := brK n Gb ξ (φ y₀)
  set Y := oBranch p n c μ F α y₀ with hYdef
  set cols := U.map fun kl => oMul p c μ (oPow p c μ [α, 1] kl.2) (oPow p c μ Y kl.1) with hcols
  have hcj : ∀ j : Fin U.length, cols.getD j [] =
      oMul p c μ (oPow p c μ [α, 1] (U.get j).2) (oPow p c μ Y (U.get j).1) := by
    intro j; rw [hcols, List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
  -- the values of the columns
  have hYB : ∀ j < c, PowerSeries.coeff j (oSer φ Y) = PowerSeries.coeff j B := fun j hj => by
    rw [coeff_oSer]; exact oBranch_spec θ μ hμ hφ n c hn F α y₀ hη hP hinv j hj
  have hcol : ∀ j : Fin U.length, φ ((cols.getD j []).getD i 0) =
      PowerSeries.coeff i ((PowerSeries.C ξ + PowerSeries.X) ^ (U.get j).2 * B ^ (U.get j).1) := by
    intro j
    rw [hcj j, oMul_spec φ μ hμ hφ c _ _ i hi]
    refine coeff_mul_congr c (fun m hm => ?_) (fun m hm => ?_) i hi
    · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm, oSer_lin]
    · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm]
      exact coeff_pow_congr c hYB _ m hm
  -- the rows force the combination to vanish
  have hQ : (∑ j : Fin U.length, C (v j) * CPolynomial.toPoly ((cols.getD j []).getD i 0)) = 0 := by
    apply eq_zero_of_coeff_lt _ (CPolynomial.toPoly μ).natDegree
    · refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.2
        (by exact WithBot.coe_ne_bot))).2 fun j _ => ?_)
      rw [← smul_eq_C_mul]
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [hcj j]
      exact degree_oMul_lt c μ hμ _ _ i
    · intro r hr
      have hrow : (cols.map fun S => (S.getD i 0).coeff r) ∈ rowsUnram p n F w c U := by
        rw [rowsUnram, List.mem_flatMap]
        refine ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨r, List.mem_range.2 ?_, rfl⟩⟩
        rw [CPolynomial.natDegree_toPoly]; exact hr
      have := hv _ hrow
      rw [finsetSum_coeff, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlen : (j : ℕ) < cols.length := by simp [hcols]
      have e1 : cols.getD j [] = cols[(j : ℕ)] := List.getD_eq_getElem _ _ hlen
      have e2 : (cols.map fun S => (S.getD i 0).coeff r).getD j 0 =
          (cols[(j : ℕ)].getD i 0).coeff r := by
        rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
      rw [coeff_C_mul, e1, e2, mul_comm, ← CPolynomial.coeff_toPoly]
  have hφQ := congrArg (fun P => P.eval₂ (algebraMap (ZMod p) L) θ) hQ
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_zero] at hφQ
  -- the branch sum, column by column
  have hshift : ∀ k : Fin n, shiftK ((bVec n U v k).map (algebraMap (ZMod p) L)) ξ =
      ∑ j : Fin U.length, if (U.get j).1 = k.1 then
        PowerSeries.C (algebraMap (ZMod p) L (v j)) * (PowerSeries.C ξ + PowerSeries.X) ^ (U.get j).2
      else 0 := by
    intro k
    rw [bVec, Polynomial.map_sum, ← shiftRH_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_mul, map_pow, shiftRH_apply,
        shiftRH_apply, shiftK_C', shiftK_X']
    · simp
  rw [Finset.sum_congr rfl fun k _ => by rw [hshift k, Finset.sum_mul], Finset.sum_comm, map_sum,
    ← hφQ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single ⟨(U.get j).1, hU j⟩]
  · rw [if_pos rfl, mul_assoc, PowerSeries.coeff_C_mul, ← hcol j]
    simp only [φ, oEv_apply]
  · intro k _ hk
    rw [if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
  · simp

end Unram

end Risch.AlgC.M1
