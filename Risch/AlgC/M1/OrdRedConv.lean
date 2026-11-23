import Risch.AlgC.M1.OrdRedFib

/-!
# ADR 0054 `ordRed`: the converse directions (towards M1-S10)

Completeness runs soundness backwards: a principal `N·D̄` over `𝓀[𝕂]` gives a solution of the rows
over `𝓀[𝕂]`, hence (rank invariance) over `ZMod p`.

* `kernel_any_of`: a nonzero kernel vector over `ZMod p` makes `solvableN`'s test succeed
  (`kernel_spec`: the listed kernel vectors span the kernel).
* `exists_ne_zero_of_map`: rank invariance; a nonzero kernel vector of `A` over an extension field
  gives one over `ZMod p` (an injective `A` has a left inverse, which maps).
* `mulVec_map_eq_zero`: rows satisfied over `L` give a kernel vector of the mapped matrix.
* `bVecL`, `bVecL_vOf`: a polynomial vector over `L` with support in the unknowns is the vector of
  its coefficients.
* `ram_rows_of_dvd`: divisibility `π̄^{⌈(c−k)/n⌉} ∣ b_k` over `L` satisfies a ramified place's rows.
* `unram_rows_of_coeff`: vanishing of the first `c` branch coefficients at every root of a
  separable `μ̄` satisfies an unramified place's rows.
* `pow_dvd_of_roots`: `(x − ξ)ᵉ ∣ b` at every root of a separable split `π̄` gives `π̄ᵉ ∣ b`.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5

variable {p : ℕ} [Fact p.Prime]

/-! ### Linear algebra -/

/-- A nonzero kernel vector over `ZMod p` makes the kernel test succeed. -/
lemma kernel_any_of {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod p)) (u : Fin n → ZMod p)
    (hu : u ≠ 0) (hA : Matrix.mulVec A u = 0) :
    (Risch.Linear.kernelF m n A).any (fun v => decide (v ≠ 0)) = true := by
  rw [Risch.Linear.kernelF_eq]
  by_contra h
  rw [Bool.not_eq_true, List.any_eq_false] at h
  have hspan := (Risch.Linear.kernel_spec m n A).2 u hA
  have hle : Submodule.span (ZMod p) {v | v ∈ Risch.Linear.kernel m n A} ≤ ⊥ := by
    rw [Submodule.span_le]
    intro v hv
    have := h v hv
    simp only [decide_eq_true_eq, not_not] at this
    simp [this]
  exact hu ((Submodule.mem_bot _).1 (hle hspan))

/-- **Rank invariance.** A nonzero kernel vector of `A` mapped to a field `L` gives a nonzero kernel
vector over `ZMod p`. -/
lemma exists_ne_zero_of_map {L : Type*} [Field L] (φ : ZMod p →+* L) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (v : Fin n → L) (hv : v ≠ 0) (hA : Matrix.mulVec (A.map φ) v = 0) :
    ∃ u : Fin n → ZMod p, u ≠ 0 ∧ Matrix.mulVec A u = 0 := by
  by_contra hno
  push Not at hno
  have hker : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra h
    exact hno u h hu
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin A) hker
  have hBA : LinearMap.toMatrix' g * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hg
  have h1 : Matrix.mulVec ((LinearMap.toMatrix' g * A).map φ) v = v := by
    rw [hBA, Matrix.map_one _ φ.map_zero φ.map_one, Matrix.one_mulVec]
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero] at h1
  exact hv h1.symm

/-- Rows satisfied over `L` give a kernel vector of the mapped rows' matrix. -/
lemma mulVec_map_eq_zero {L : Type*} [Field L] (φ : ZMod p →+* L) (R : List (List (ZMod p)))
    (U : List (ℕ × ℕ)) (A : Matrix (Fin R.length) (Fin U.length) (ZMod p))
    (hA : ∀ i j, A i j = (R.getD i []).getD j 0) (v : Fin U.length → L)
    (h : ∀ ρ ∈ R, ∑ j : Fin U.length, φ (ρ.getD j.1 0) * v j = 0) :
    Matrix.mulVec (A.map φ) v = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, hA]
  rw [List.getD_eq_getElem _ _ i.2]
  exact h _ (List.getElem_mem _)

/-! ### Polynomial vectors over an extension -/

section BVecL

variable {L : Type*} [Field L]

/-- The polynomial vector of `v` over `L`: `b_k = Σ_{(k,l) ∈ U} v_{(k,l)} xˡ`. -/
noncomputable def bVecL (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → L) : Fin n → L[X] := fun k =>
  ∑ j : Fin U.length, if (U.get j).1 = k.1 then C (v j) * X ^ (U.get j).2 else 0

/-- The coefficient vector of `b` on the unknowns. -/
noncomputable def vOf (n : ℕ) (U : List (ℕ × ℕ)) (b : Fin n → L[X]) : Fin U.length → L := fun j =>
  if h : (U.get j).1 < n then (b ⟨(U.get j).1, h⟩).coeff (U.get j).2 else 0

lemma coeff_bVecL (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → L) (k : Fin n) (l : ℕ) :
    (bVecL n U v k).coeff l =
      ∑ j : Fin U.length, if (U.get j).1 = k.1 ∧ (U.get j).2 = l then v j else 0 := by
  rw [bVecL, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : (U.get j).1 = k.1
  · rw [if_pos h1, coeff_C_mul, coeff_X_pow]
    by_cases h2 : (U.get j).2 = l
    · rw [if_pos h2.symm, if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_neg (Ne.symm h2), if_neg (fun h => h2 h.2), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), coeff_zero]

/-- A vector supported on distinct unknowns is the vector of its coefficients. -/
lemma bVecL_vOf (n : ℕ) (U : List (ℕ × ℕ)) (hU : U.Nodup) (b : Fin n → L[X])
    (hb : ∀ (k : Fin n) (l : ℕ), (b k).coeff l ≠ 0 → ((k : ℕ), l) ∈ U) :
    bVecL n U (vOf n U b) = b := by
  classical
  funext k
  ext l
  rw [coeff_bVecL]
  by_cases hkl : ((k : ℕ), l) ∈ U
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hkl
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · have hg : U.get ⟨i, hi⟩ = ((k : ℕ), l) := he
      rw [if_pos (by rw [hg]; exact ⟨rfl, rfl⟩)]
      simp only [vOf, hg, k.2, dite_true]
    · intro j _ hj
      rw [if_neg]
      intro hc
      apply hj
      have : U.get j = U.get ⟨i, hi⟩ := by
        rw [show U.get ⟨i, hi⟩ = ((k : ℕ), l) from he]; exact Prod.ext hc.1 hc.2
      exact (hU.get_inj_iff).1 this
    · simp
  · have h0 : (b k).coeff l = 0 := by
      by_contra h; exact hkl (hb k l h)
    rw [h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hc
    apply hkl
    rw [← hc.1, ← hc.2]
    exact List.get_mem _ _

/-- `b ≠ 0` with support in `U` gives `vOf b ≠ 0`. -/
lemma vOf_ne_zero (n : ℕ) (U : List (ℕ × ℕ)) (hU : U.Nodup) (b : Fin n → L[X])
    (hb : ∀ (k : Fin n) (l : ℕ), (b k).coeff l ≠ 0 → ((k : ℕ), l) ∈ U) (hb0 : b ≠ 0) :
    vOf n U b ≠ 0 := by
  intro h
  apply hb0
  rw [← bVecL_vOf n U hU b hb, h]
  funext k
  simp [bVecL]

end BVecL

/-! ### The ramified rows from divisibility -/

section Ram

variable {L : Type*} [Field L] [Algebra (ZMod p) L]

/-- **The ramified rows.** If `π̄^{⌈(c−k)/n⌉} ∣ b_k` over `L` for every `k`, then `v` satisfies the
rows of the place. -/
lemma ram_rows_of_dvd (n : ℕ) (π : PF p) (hπ : (CPolynomial.toPoly π).Monic) (c : ℤ)
    (U : List (ℕ × ℕ)) (v : Fin U.length → L)
    (hdvd : ∀ k : Fin n, ((CPolynomial.toPoly π) ^ ceilPos (c - (k : ℕ)) n).map (algebraMap (ZMod p) L) ∣
      bVecL n U v k) :
    ∀ ρ ∈ rowsRam p n π c U, ∑ j : Fin U.length, algebraMap (ZMod p) L (ρ.getD j.1 0) * v j = 0 := by
  classical
  intro ρ hρ
  rw [rowsRam, List.mem_flatMap] at hρ
  obtain ⟨k, hk, hρ⟩ := hρ
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hρ
  have hkn : k < n := List.mem_range.1 hk
  set πk : PF p := π ^ ceilPos (c - (k : ℤ)) n with hπk
  have hπk' : CPolynomial.toPoly πk = (CPolynomial.toPoly π) ^ ceilPos (c - (k : ℕ)) n := by
    rw [hπk, CPolynomial.toPoly_pow]
  have hπkm : (CPolynomial.toPoly πk).Monic := by rw [hπk']; exact hπ.pow _
  have hπkL : ((CPolynomial.toPoly πk).map (algebraMap (ZMod p) L)).Monic := hπkm.map _
  -- the remainder of `b_k` is the combination the rows test
  have hrem : bVecL n U v ⟨k, hkn⟩ %ₘ (CPolynomial.toPoly πk).map (algebraMap (ZMod p) L) =
      ∑ j : Fin U.length, if (U.get j).1 = k then C (v j) *
        (CPolynomial.toPoly ((CPolynomial.X ^ (U.get j).2 : PF p).modByMonic πk)).map
          (algebraMap (ZMod p) L) else 0 := by
    rw [bVecL, ← Polynomial.modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Polynomial.modByMonicHom_apply, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _
        ((CPolynomial.monic_toPoly_iff _).2 hπkm), Polynomial.map_modByMonic _ hπkm]
      simp only [CPolynomial.toPoly_pow, CPolynomial.X_toPoly, Polynomial.map_pow, map_X]
      rw [← smul_eq_C_mul, Polynomial.smul_modByMonic, smul_eq_C_mul]
    · simp
  have hz : bVecL n U v ⟨k, hkn⟩ %ₘ (CPolynomial.toPoly πk).map (algebraMap (ZMod p) L) = 0 := by
    rw [Polynomial.modByMonic_eq_zero_iff_dvd hπkL, hπk']
    exact hdvd ⟨k, hkn⟩
  have hc := congrArg (fun P => P.coeff r) (hrem.symm.trans hz)
  simp only [finsetSum_coeff, coeff_zero] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  have hg : U.get j = U[j.1] := rfl
  by_cases hkj : (U.get j).1 = k
  · rw [if_pos (hg ▸ hkj), if_pos hkj, coeff_C_mul, coeff_map, ← CPolynomial.coeff_toPoly, mul_comm,
      hg]
  · rw [if_neg (hg ▸ hkj), if_neg hkj, map_zero, zero_mul, coeff_zero]

/-- **Divisibility from the roots.** For `π̄` separable and split over `L`, `(x − ξ)ᵉ ∣ b` at every
root `ξ` gives `π̄ᵉ ∣ b`. -/
lemma pow_dvd_of_roots [IsAlgClosed L] (π : L[X]) (hπ : π.Monic) (hsep : π.Separable) (e : ℕ)
    (b : L[X]) (h : ∀ ξ ∈ π.roots, (X - C ξ) ^ e ∣ b) : π ^ e ∣ b := by
  classical
  have hsplit : (π.roots.map fun a => X - C a).prod = π :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hπ IsAlgClosed.card_roots_eq_natDegree
  have hnd : π.roots.Nodup := nodup_roots hsep
  have hpow : π ^ e = ∏ ξ ∈ π.roots.toFinset, (X - C ξ) ^ e := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd,
      Multiset.prod_map_pow, hsplit]
  rw [hpow]
  refine Finset.prod_dvd_of_coprime ?_ fun ξ hξ => h ξ (Multiset.mem_toFinset.1 hξ)
  intro a _ b' _ hab
  exact IsCoprime.pow ((pairwise_coprime_X_sub_C (Function.injective_id)) hab)

end Ram

/-! ### The unramified rows from the branch coefficients -/

section Unram

variable {L : Type*} [Field L] [Algebra (ZMod p) L]

/-- **The unramified rows.** If `μ̄` is separable over the algebraically closed `L` and, at every
root `θ` of `μ̄`, the first `c` coefficients of the branch sum of `bVecL v` vanish, then `v` satisfies
the rows of the place. (The column identity is `unram_coeff`'s, for `v` over `L`.) -/
lemma unram_rows_of_coeff [IsAlgClosed L] (n : ℕ) (hn : ((n : ℕ) : L) ≠ 0) (F : PF p) (w : PlaceW)
    (c : ℕ) (U : List (ℕ × ℕ)) (hU : ∀ j : Fin U.length, (U.get j).1 < n) (v : Fin U.length → L)
    (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic)
    (hsepμ : ((CPolynomial.toPoly (oRedP p w.μ)).map (algebraMap (ZMod p) L)).Separable)
    (hroot : ∀ θ : L, oEv θ (oRedP p w.μ) = 0 →
      oEv θ (oRedP p (lget w.ys 0)) ≠ 0 ∧
      oEv θ (oRedP p (lget w.ys 0)) ^ n = ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)).eval
        (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))) ∧
      oEv θ (oInv p n (oRedP p w.μ) (oRedP p (lget w.ys 0))) *
        (n * oEv θ (oRedP p (lget w.ys 0)) ^ (n - 1)) = 1 ∧
      ∀ i < c, PowerSeries.coeff i (∑ k : Fin n,
        shiftK (bVecL n U v k) (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))) *
        brK n ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L))
          (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))) (oEv θ (oRedP p (lget w.ys 0))) ^ (k : ℕ)) = 0) :
    ∀ ρ ∈ rowsUnram p n F w c U, ∑ j : Fin U.length, algebraMap (ZMod p) L (ρ.getD j.1 0) * v j = 0 := by
  classical
  intro ρ hρ
  set μ := oRedP p w.μ with hμdef
  set α := (oRedP p w.α).modByMonic μ with hαdef
  set y₀ := oRedP p (lget w.ys 0) with hy₀def
  set Y := oBranch p n c μ F α y₀ with hYdef
  set cols := U.map fun kl => oMul p c μ (oPow p c μ [α, 1] kl.2) (oPow p c μ Y kl.1) with hcols
  have hcj : ∀ j : Fin U.length, cols.getD j [] =
      oMul p c μ (oPow p c μ [α, 1] (U.get j).2) (oPow p c μ Y (U.get j).1) := by
    intro j; rw [hcols, List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
  rw [rowsUnram, List.mem_flatMap] at hρ
  obtain ⟨i, hi, hρ⟩ := hρ
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hρ
  have hic : i < c := List.mem_range.1 hi
  -- the combination as a polynomial over `L` of degree `< deg μ̄`
  set Q : L[X] := ∑ j : Fin U.length, C (v j) *
    (CPolynomial.toPoly ((cols.getD j []).getD i 0)).map (algebraMap (ZMod p) L) with hQdef
  set μL := (CPolynomial.toPoly μ).map (algebraMap (ZMod p) L) with hμL
  have hμLm : μL.Monic := hμ.map _
  have hQdeg : Q.degree < μL.natDegree := by
    rw [hμL, natDegree_map]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.2
      (by exact WithBot.coe_ne_bot))).2 fun j _ => ?_)
    rw [← smul_eq_C_mul]
    refine lt_of_le_of_lt (degree_smul_le _ _) (lt_of_le_of_lt (degree_map_le) ?_)
    rw [hcj j]
    exact degree_oMul_lt c μ hμ _ _ i
  -- it vanishes at every root of `μ̄`
  have hQroot : ∀ θ ∈ μL.roots, Q.eval θ = 0 := by
    intro θ hθ
    have hφ : oEv θ μ = 0 := by
      rw [oEv_apply, ← eval_map]
      exact (mem_roots hμLm.ne_zero).1 hθ
    obtain ⟨hη, hP, hinv, hcoef⟩ := hroot θ hφ
    set φ := oEv (p := p) θ
    set ξ := φ α
    set B := brK n ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)) ξ (φ y₀)
    have hYB : ∀ j < c, PowerSeries.coeff j (oSer φ Y) = PowerSeries.coeff j B := fun j hj => by
      rw [coeff_oSer]; exact oBranch_spec θ μ hμ hφ n c hn F α y₀ hη hP hinv j hj
    have hcol : ∀ j : Fin U.length, φ ((cols.getD j []).getD i 0) =
        PowerSeries.coeff i ((PowerSeries.C ξ + PowerSeries.X) ^ (U.get j).2 * B ^ (U.get j).1) := by
      intro j
      rw [hcj j, oMul_spec φ μ hμ hφ c _ _ i hic]
      refine coeff_mul_congr c (fun m hm => ?_) (fun m hm => ?_) i hic
      · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm, oSer_lin]
      · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm]
        exact coeff_pow_congr c hYB _ m hm
    have hshift : ∀ k : Fin n, shiftK (bVecL n U v k) ξ =
        ∑ j : Fin U.length, if (U.get j).1 = k.1 then
          PowerSeries.C (v j) * (PowerSeries.C ξ + PowerSeries.X) ^ (U.get j).2 else 0 := by
      intro k
      rw [bVecL, ← shiftRH_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [map_mul, map_pow, shiftRH_apply, shiftRH_apply, shiftK_C', shiftK_X']
      · simp
    have hsum := hcoef i hic
    rw [Finset.sum_congr rfl fun k _ => by rw [hshift k, Finset.sum_mul], Finset.sum_comm,
      map_sum] at hsum
    rw [← hsum, hQdef, eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single ⟨(U.get j).1, hU j⟩]
    · rw [if_pos rfl, mul_assoc, PowerSeries.coeff_C_mul, ← hcol j, eval_mul, eval_C, eval_map,
        ← oEv_apply]
    · intro k _ hk
      rw [if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
    · simp
  -- so it is zero
  have hQ0 : Q = 0 := by
    by_contra hQ0
    have hnd : μL.roots.Nodup := nodup_roots hsepμ
    have hle : μL.roots ≤ Q.roots :=
      (Multiset.le_iff_subset hnd).2 fun θ hθ => (mem_roots hQ0).2 (hQroot θ hθ)
    have h1 := Multiset.card_le_card hle
    rw [IsAlgClosed.card_roots_eq_natDegree] at h1
    have h2 := card_roots' Q
    have h3 : Q.natDegree < μL.natDegree := (natDegree_lt_iff_degree_lt hQ0).2 hQdeg
    omega
  have hc := congrArg (fun P => P.coeff r) hQ0
  simp only [hQdef, finsetSum_coeff, coeff_zero, coeff_C_mul, coeff_map] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlen : (j : ℕ) < cols.length := by simp [hcols]
  have e1 : cols.getD j [] = cols[(j : ℕ)] := List.getD_eq_getElem _ _ hlen
  have e2 : (cols.map fun S => (S.getD i 0).coeff r).getD j 0 = (cols[(j : ℕ)].getD i 0).coeff r := by
    rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
  rw [e2, e1, mul_comm, ← CPolynomial.coeff_toPoly]

end Unram

end Risch.AlgC.M1
