import Risch.AlgC.M4.ClassPB
import Risch.G5.K.GoodPrime

/-!
# ADR 0062 M4-C2: the prime search succeeds at every large service prime

For a class P curve over `K` with a base point `A` (H6, `det M_g ≠ 0`), every check of T1 that the run makes at the
service prime `find B 1` holds once `B` is large:
* H4 (`SmoothProjP` of the reduction): smoothness over `K̄` gives certificates over `K`, `1 = a·F + b·F_x + c·F_y` in
  `K[x][y]` (`one_mem_affine`: each `n × n` minor of the rows `yⁱF_x mod F`, `yⁱF_y mod F` lies in `(F, F_x, F_y)`, and
  the minors have no common zero over `K̄`, as in `classPB_iff`) and `1 = u·F_n + v·F_n′ + w·F_{n−1}` in `K[y]`
  (`one_mem_inf`). At a prime where every coefficient is integral, both reduce through `liftB` to `𝓀`
  (`smooth_aff_red`, `smooth_inf_red`), so the reduction has no singular point;
* H3, H1's integrality, `x_A`, `y_A` integral, `F_y(A)` and `det M_g` units: the service's `gt` and `cofinite`
  (`F_y(A) ≠ 0` by H6).
-/

open Polynomial Risch.GC Risch.GC.K

namespace Risch.AlgC.M4

section Cert

variable {K : Type} [Field K]

local notation "Kb" => AlgebraicClosure K

/-- `q ↦ q(ξ)`, `K[x] → K̄`. -/
noncomputable abbrev evKb (ξ : Kb) : K[X] →+* Kb := eval₂RingHom (algebraMap K Kb) ξ

/-- A set of one-variable polynomials over `K` with no common root over `K̄` generates the unit ideal. -/
theorem one_mem_span_of_no_common_root (s : Set K[X]) (h : ∀ ξ : Kb, ∃ q ∈ s, evKb ξ q ≠ 0) :
    (1 : K[X]) ∈ Ideal.span s := by
  classical
  set J := Ideal.span s
  set g := Submodule.IsPrincipal.generator J
  have hJ : J = Ideal.span {g} := (Ideal.span_singleton_generator J).symm
  have hdvd : ∀ q ∈ s, g ∣ q := fun q hq => by
    have : q ∈ J := Ideal.subset_span hq
    rw [hJ] at this; exact Ideal.mem_span_singleton.1 this
  by_contra h1
  have hgu : ¬ IsUnit g := fun hu => h1 (by rw [hJ, Ideal.span_singleton_eq_top.2 hu]; trivial)
  rcases eq_or_ne g 0 with h0 | h0
  · obtain ⟨q, hq, hq0⟩ := h 0
    obtain ⟨r, hr⟩ := hdvd q hq
    rw [hr, h0, zero_mul, map_zero] at hq0
    exact hq0 rfl
  · have hdeg : (g.map (algebraMap K Kb)).degree ≠ 0 := by
      rw [degree_map]; exact fun hd => hgu (isUnit_iff_degree_eq_zero.2 hd)
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root _ hdeg
    obtain ⟨q, hq, hq0⟩ := h ξ
    obtain ⟨r, hr⟩ := hdvd q hq
    apply hq0
    rw [hr, map_mul]
    have : evKb ξ g = 0 := by rw [IsRoot, eval_map] at hξ; exact hξ
    rw [this, zero_mul]

end Cert


section Affine

variable {K : Type} [Field K]

local notation "Kb" => AlgebraicClosure K

theorem evalAt_map_K (P : K[X][X]) (ξ η : Kb) :
    evalAt (P.map (mapRingHom (algebraMap K Kb))) ξ η = (P.map (evKb ξ)).eval η := by
  rw [evalAt, Polynomial.map_map]
  congr 2
  refine RingHom.ext fun q => ?_
  simp [eval_map]

/-- The row `yⁱ·G mod F`. -/
noncomputable def certRow (F G : K[X][X]) (i : ℕ) : K[X][X] := (X ^ i * G) %ₘ F

/-- The `2n × n` matrix over `K[x]` of the rows `yⁱF_x mod F`, `yⁱF_y mod F`. -/
noncomputable def certMat (F : K[X][X]) (n : ℕ) : Matrix (Fin (2 * n)) (Fin n) K[X] :=
  Matrix.of fun k t => (certRow F (if (k : ℕ) % 2 = 0 then dXL F else derivative F) ((k : ℕ) / 2)).coeff t

theorem certRow_mem (F G : K[X][X]) (I : Ideal K[X][X]) (hF : F ∈ I) (hG : G ∈ I) (i : ℕ) : certRow F G i ∈ I := by
  have e := modByMonic_add_div (X ^ i * G) F
  have : certRow F G i = X ^ i * G - F * ((X ^ i * G) /ₘ F) := by rw [certRow]; linear_combination e
  rw [this]
  exact I.sub_mem (I.mul_mem_left _ hG) (I.mul_mem_right _ hF)

/-- Each `n × n` minor lies in `(F, F_x, F_y)` (Cramer: `adj N · N = det N · 1`, first row). -/
theorem C_det_mem (F : K[X][X]) (hF : F.Monic) (n : ℕ) (hn : F.natDegree = n) (hn1 : 1 ≤ n)
    (o : Fin n → Fin (2 * n)) :
    C ((certMat F n).submatrix o id).det ∈ Ideal.span {F, dXL F, derivative F} := by
  classical
  set I : Ideal K[X][X] := Ideal.span {F, dXL F, derivative F}
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have hxI : dXL F ∈ I := Ideal.subset_span (by simp)
  have hyI : derivative F ∈ I := Ideal.subset_span (by simp)
  have hF1 : F ≠ 1 := fun h => by rw [h, natDegree_one] at hn; omega
  set N := (certMat F n).submatrix o id
  have hrow : ∀ r : Fin n, ∑ t : Fin n, C (N r t) * X ^ (t : ℕ) ∈ I := fun r => by
    set G := if ((o r : Fin (2 * n)) : ℕ) % 2 = 0 then dXL F else derivative F
    have hG : G ∈ I := by simp only [G]; split_ifs <;> assumption
    set R := certRow F G ((o r : ℕ) / 2)
    have hR : R.natDegree < n := by
      rcases eq_or_ne R 0 with h0 | h0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_modByMonic_lt _ hF hF1).trans_eq hn
    have : ∑ t : Fin n, C (N r t) * X ^ (t : ℕ) = R := by
      rw [as_sum_range' R n hR, ← Fin.sum_univ_eq_sum_range (fun t => monomial t (R.coeff t))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [C_mul_X_pow_eq_monomial]
      rfl
    rw [this]; exact certRow_mem F G I hFI hG _
  have key : C N.det = ∑ r : Fin n, C (N.adjugate ⟨0, hn1⟩ r) * ∑ t : Fin n, C (N r t) * X ^ (t : ℕ) := by
    have h1 : ∑ r : Fin n, C (N.adjugate ⟨0, hn1⟩ r) * ∑ t : Fin n, C (N r t) * X ^ (t : ℕ) =
        ∑ t : Fin n, C ((N.adjugate * N) ⟨0, hn1⟩ t) * X ^ (t : ℕ) := by
      simp only [Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h1, Matrix.adjugate_mul, Finset.sum_eq_single ⟨0, hn1⟩]
    · simp
    · intro t _ ht
      rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm ht), smul_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [key]
  exact I.sum_mem fun r _ => I.mul_mem_left _ (hrow r)

/-- Smooth affine over `K̄`: at every `ξ ∈ K̄` some minor is nonzero (as `affine_iff`, over any field). -/
theorem exists_minor_eval_ne_zero (F : K[X][X]) (hF : F.Monic) (n : ℕ) (hn : F.natDegree = n) (hn1 : 1 ≤ n)
    (hsm : ∀ ξ η : Kb, evalAt (F.map (mapRingHom (algebraMap K Kb))) ξ η = 0 →
      evalAt (dXL (F.map (mapRingHom (algebraMap K Kb)))) ξ η ≠ 0 ∨
        evalAt (derivative (F.map (mapRingHom (algebraMap K Kb)))) ξ η ≠ 0) (ξ : Kb) :
    ∃ o : Fin n ↪o Fin (2 * n), evKb ξ ((certMat F n).submatrix o id).det ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set M := (certMat F n).map (evKb ξ)
  have hdet : ∀ o : Fin n ↪o Fin (2 * n), (M.submatrix o id).det = 0 := fun o => by
    rw [← hall o, RingHom.map_det]; rfl
  have hker : ¬ ∀ v, M.mulVec v = 0 → v = 0 := fun hinj => by
    obtain ⟨o, ho⟩ := PB.exists_minor_ne_zero M hinj
    exact ho (hdet o)
  push Not at hker
  obtain ⟨v, hMv, hv0⟩ := hker
  set f := F.map (evKb ξ)
  have hfm : f.Monic := hF.map _
  have hfn : f.natDegree = n := by rw [hF.natDegree_map, hn]
  have hent : ∀ (k : Fin (2 * n)) (t : Fin n), M k t =
      ((X ^ ((k : ℕ) / 2) * (if (k : ℕ) % 2 = 0 then dXL F else derivative F).map (evKb ξ)) %ₘ f).coeff t := by
    intro k t
    simp only [M, Matrix.map_apply, certMat, Matrix.of_apply, certRow]
    rw [← coeff_map, map_modByMonic _ hF, Polynomial.map_mul, Polynomial.map_pow, map_X]
  set w : ℕ → Kb := fun t => if h : t < n then v ⟨t, h⟩ else 0
  have hrow : ∀ k (hk : k < 2 * n), ∑ t ∈ Finset.range n,
      ((X ^ (k / 2) * (if k % 2 = 0 then dXL F else derivative F).map (evKb ξ)) %ₘ f).coeff t * w t = 0 := by
    intro k hk
    have := congrFun hMv ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hent] at this
    rw [← Fin.sum_univ_eq_sum_range (fun t => ((X ^ (k / 2) * (if k % 2 = 0 then dXL F else derivative F).map
      (evKb ξ)) %ₘ f).coeff t * w t)]
    simpa [w] using this
  have hnr : ∀ η, ¬ (f.IsRoot η ∧ ((dXL F).map (evKb ξ)).IsRoot η ∧ ((derivative F).map (evKb ξ)).IsRoot η) := by
    rintro η ⟨h1, h2, h3⟩
    have e1 : evalAt (F.map (mapRingHom (algebraMap K Kb))) ξ η = 0 := by rw [evalAt_map_K]; exact h1
    rcases hsm ξ η e1 with h | h
    · apply h; rw [dXL_map, evalAt_map_K]; exact h2
    · apply h; rw [derivative_map, evalAt_map_K]; exact h3
  have hw := PB.orth_zero f _ _ hfm n hfn hn1 hnr w
    (fun i hi => by
      have := hrow (2 * i) (by omega)
      simpa [Nat.mul_mod_right, Nat.mul_div_cancel_left i two_pos] using this)
    (fun i hi => by
      have := hrow (2 * i + 1) (by omega)
      have h1 : (2 * i + 1) / 2 = i := by omega
      have h2 : (2 * i + 1) % 2 = 1 := by omega
      simpa [h1, h2] using this)
  apply hv0
  funext t
  have := hw t t.2
  simpa [w] using this

/-- **The affine certificate.** Smooth affine over `K̄` gives `1 ∈ (F, F_x, F_y)` in `K[x][y]`. -/
theorem one_mem_affine (F : K[X][X]) (hF : F.Monic) (n : ℕ) (hn : F.natDegree = n) (hn1 : 1 ≤ n)
    (hsm : ∀ ξ η : Kb, evalAt (F.map (mapRingHom (algebraMap K Kb))) ξ η = 0 →
      evalAt (dXL (F.map (mapRingHom (algebraMap K Kb)))) ξ η ≠ 0 ∨
        evalAt (derivative (F.map (mapRingHom (algebraMap K Kb)))) ξ η ≠ 0) :
    (1 : K[X][X]) ∈ Ideal.span {F, dXL F, derivative F} := by
  have h1 : (1 : K[X]) ∈ Ideal.span (Set.range fun o : Fin n ↪o Fin (2 * n) => ((certMat F n).submatrix o id).det) :=
    one_mem_span_of_no_common_root _ fun ξ => by
      obtain ⟨o, ho⟩ := exists_minor_eval_ne_zero F hF n hn hn1 hsm ξ
      exact ⟨_, ⟨o, rfl⟩, ho⟩
  have hle : Ideal.span (Set.range fun o : Fin n ↪o Fin (2 * n) => ((certMat F n).submatrix o id).det) ≤
      (Ideal.span {F, dXL F, derivative F}).comap C :=
    Ideal.span_le.2 (by rintro _ ⟨o, rfl⟩; exact C_det_mem F hF n hn hn1 o)
  have := hle h1
  rwa [Ideal.mem_comap, map_one] at this

end Affine


section Inf

variable {K : Type} [Field K]

local notation "Kb" => AlgebraicClosure K

/-- **The certificate at infinity.** Smooth at infinity over `K̄` gives `1 ∈ (F_n, F_n′, F_{n−1})` in `K[y]`. -/
theorem one_mem_inf (n : ℕ) (F : K[X][X])
    (hsm : ∀ β : Kb, (topF n (F.map (mapRingHom (algebraMap K Kb)))).IsRoot β →
      (derivative (topF n (F.map (mapRingHom (algebraMap K Kb))))).eval β ≠ 0 ∨
        (subTopF n (F.map (mapRingHom (algebraMap K Kb)))).eval β ≠ 0) :
    (1 : K[X]) ∈ Ideal.span {topF n F, derivative (topF n F), subTopF n F} := by
  refine one_mem_span_of_no_common_root _ fun β => ?_
  by_contra h
  push Not at h
  have e : ∀ q : K[X], evKb β q = (q.map (algebraMap K Kb)).eval β := fun q => by rw [eval_map]; rfl
  have h1 := h _ (by simp : topF n F ∈ ({topF n F, derivative (topF n F), subTopF n F} : Set K[X]))
  have h2 := h _ (by simp : derivative (topF n F) ∈ ({topF n F, derivative (topF n F), subTopF n F} : Set K[X]))
  have h3 := h _ (by simp : subTopF n F ∈ ({topF n F, derivative (topF n F), subTopF n F} : Set K[X]))
  rw [e] at h1 h2 h3
  rw [topF_map, subTopF_map, derivative_map] at hsm
  rcases hsm β h1 with h | h
  · exact h h2
  · exact h h3

end Inf

section Red

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (σ : K →+* ℚ_[p])

open Valued

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

/-- `F`'s coefficients are `σ`-integral. -/
def IntB (P : K[X][X]) : Prop := ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1

theorem liftB_inj {Q Q' : 𝒪[𝕂][X][X]} (h : Q.map (mapRingHom ι) = Q'.map (mapRingHom ι)) : Q = Q' :=
  Polynomial.map_injective _ (Polynomial.map_injective ι Subtype.val_injective) h

theorem coeff_coeff_redBivσ (P : K[X][X]) (i j : ℕ) :
    ((redBivσ σ P).coeff i).coeff j = Risch.JacK.rd (Risch.G5.K.embσ σ ((P.coeff i).coeff j)) := by
  rw [redBivσ_eq, coeff_map, coe_mapRingHom, coeff_map, coeff_coeff_liftB]; rfl

theorem rd_zero' : Risch.JacK.rd (0 : 𝕂) = 0 := by
  rw [Risch.JacK.rd, lift_zero', map_zero]

/-- A one-variable `T(y)` as a bivariate polynomial constant in `x`, reduced. -/
theorem redBivσ_mapC (T : K[X]) (G : (ResidueField 𝕂)[X])
    (h : ∀ i, G.coeff i = Risch.JacK.rd (Risch.G5.K.embσ σ (T.coeff i))) :
    redBivσ σ (T.map C) = G.map C := by
  ext i j
  rw [coeff_coeff_redBivσ, coeff_map, coeff_map, coeff_C, coeff_C]
  split_ifs
  · exact (h i).symm
  · rw [map_zero, rd_zero']

theorem evalAt_mapC {L : Type} [Field L] (G : L[X]) (a b : L) : evalAt (G.map C) a b = G.eval b := by
  rw [evalAt, Polynomial.map_map]
  have : (evalRingHom a).comp C = RingHom.id L := RingHom.ext fun c => by simp
  rw [this, Polynomial.map_id]

theorem coeff_topF_le {L : Type} [Field L] (n : ℕ) (P : L[X][X]) (i : ℕ) :
    (topF n P).coeff i = if i ≤ n then (P.coeff i).coeff (n - i) else 0 := by
  classical
  rw [topF, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem coeff_subTopF {L : Type} [Field L] (n : ℕ) (P : L[X][X]) (i : ℕ) :
    (subTopF n P).coeff i = if i < n then (P.coeff i).coeff (n - 1 - i) else 0 := by
  classical
  rw [subTopF, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem redBivσ_topF (n : ℕ) (F : K[X][X]) :
    redBivσ σ ((topF n F).map C) = (topF n (redBivσ σ F)).map C := by
  refine redBivσ_mapC σ _ _ fun i => ?_
  rw [coeff_topF_le, coeff_topF_le, coeff_coeff_redBivσ]
  split_ifs
  · rfl
  · rw [map_zero, rd_zero']

theorem redBivσ_subTopF (n : ℕ) (F : K[X][X]) :
    redBivσ σ ((subTopF n F).map C) = (subTopF n (redBivσ σ F)).map C := by
  refine redBivσ_mapC σ _ _ fun i => ?_
  rw [coeff_subTopF, coeff_subTopF, coeff_coeff_redBivσ]
  split_ifs
  · rfl
  · rw [map_zero, rd_zero']

/-- **Affine smoothness of the reduction** from the certificate `a·F + b·F_x + c·F_y = 1`. -/
theorem smooth_aff_red (F a b c : K[X][X]) (h : a * F + b * dXL F + c * derivative F = 1)
    (hF : IntB σ F) (ha : IntB σ a) (hb : IntB σ b) (hc : IntB σ c) (ξ η : ResidueField 𝕂)
    (h0 : evalAt (redBivσ σ F) ξ η = 0) :
    evalAt (dXL (redBivσ σ F)) ξ η ≠ 0 ∨ evalAt (derivative (redBivσ σ F)) ξ η ≠ 0 := by
  set Q := liftB σ a * liftB σ F + liftB σ b * dXR (liftB σ F) + liftB σ c * derivative (liftB σ F)
  have e1 : (dXR (liftB σ F)).map (mapRingHom ι) = (dXL F).map (mapRingHom (Risch.G5.K.embσ σ)) := by
    rw [dXR_map, liftB_map σ _ hF, dXR_eq_dXL, dXL_map]
  have e2 : (derivative (liftB σ F)).map (mapRingHom ι) = (derivative F).map (mapRingHom (Risch.G5.K.embσ σ)) := by
    rw [← derivative_map, liftB_map σ _ hF, derivative_map]
  have hQ : Q = 1 := by
    apply liftB_inj
    rw [Polynomial.map_one, ← Polynomial.map_one (mapRingHom (Risch.G5.K.embσ σ)), ← h]
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, liftB_map σ _ hF, liftB_map σ _ ha, liftB_map σ _ hb,
      liftB_map σ _ hc, e1, e2]
  have hR := congrArg (Polynomial.map (mapRingHom Risch.JacK.resK)) hQ
  simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, dXR_map, ← derivative_map,
    ← redBivσ_eq, dXR_eq_dXL] at hR
  have hE := congrArg (fun P => evalAt P ξ η) hR
  simp only [evalAt_eq_hom] at hE h0 ⊢
  simp only [eval₂_add, eval₂_mul, eval₂_one, h0, mul_zero, zero_add] at hE
  by_contra hb'
  push Not at hb'
  rw [hb'.1, hb'.2, mul_zero, mul_zero, add_zero] at hE
  exact zero_ne_one hE

/-- **Smoothness of the reduction at infinity** from `u·F_n + v·F_n′ + w·F_{n−1} = 1`. -/
theorem smooth_inf_red (n : ℕ) (F : K[X][X]) (u v w : K[X])
    (h : u * topF n F + v * derivative (topF n F) + w * subTopF n F = 1)
    (hT : IntB σ ((topF n F).map C)) (hS : IntB σ ((subTopF n F).map C)) (hu : IntB σ (u.map C))
    (hv : IntB σ (v.map C)) (hw : IntB σ (w.map C)) (β : ResidueField 𝕂)
    (h0 : (topF n (redBivσ σ F)).IsRoot β) :
    (derivative (topF n (redBivσ σ F))).eval β ≠ 0 ∨ (subTopF n (redBivσ σ F)).eval β ≠ 0 := by
  set Tb := (topF n F).map C
  set Q := liftB σ (u.map C) * liftB σ Tb + liftB σ (v.map C) * derivative (liftB σ Tb) +
    liftB σ (w.map C) * liftB σ ((subTopF n F).map C)
  have e2 : (derivative (liftB σ Tb)).map (mapRingHom ι) =
      (derivative Tb).map (mapRingHom (Risch.G5.K.embσ σ)) := by
    rw [← derivative_map, liftB_map σ _ hT, derivative_map]
  have h' : (u.map C) * Tb + (v.map C) * derivative Tb + (w.map C) * (subTopF n F).map C = 1 := by
    simp only [Tb]
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
      ← Polynomial.map_add, h, Polynomial.map_one]
  have hQ : Q = 1 := by
    apply liftB_inj
    rw [Polynomial.map_one, ← Polynomial.map_one (mapRingHom (Risch.G5.K.embσ σ)), ← h']
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, liftB_map σ _ hT, liftB_map σ _ hS, liftB_map σ _ hu,
      liftB_map σ _ hv, liftB_map σ _ hw, e2]
  have hR := congrArg (Polynomial.map (mapRingHom Risch.JacK.resK)) hQ
  simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, ← derivative_map, ← redBivσ_eq, Tb,
    redBivσ_topF, redBivσ_subTopF] at hR
  have hE := congrArg (fun P => evalAt P 0 β) hR
  simp only [evalAt_eq_hom] at hE
  simp only [eval₂_add, eval₂_mul, eval₂_one, ← evalAt_eq_hom, derivative_map, evalAt_mapC] at hE
  rw [h0.eq_zero, mul_zero, zero_add] at hE
  by_contra hb'
  push Not at hb'
  rw [hb'.1, hb'.2, mul_zero, mul_zero, add_zero] at hE
  exact zero_ne_one hE

end Red


section Assembly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The nonzero coefficients of a bivariate polynomial. -/
noncomputable def coeffListB (P : K[X][X]) : List K :=
  P.support.toList.flatMap fun i => (P.coeff i).support.toList.map fun j => (P.coeff i).coeff j

omit [DecidableEq K] [CharZero K] in
theorem mem_coeffListB (P : K[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ coeffListB P := by
  have hi : i ∈ P.support := mem_support_iff.2 fun h0 => h (by rw [h0, Polynomial.coeff_zero])
  simp only [coeffListB, List.mem_flatMap, Finset.mem_toList, List.mem_map]
  exact ⟨i, hi, j, mem_support_iff.2 h, rfl⟩

omit [DecidableEq K] [CharZero K] in
theorem intB_of_list (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (P : K[X][X]) (h : ∀ a ∈ coeffListB P, a ≠ 0 → R.isInt a = true) : IntB σ P := by
  intro i j
  by_cases h0 : (P.coeff i).coeff j = 0
  · rw [h0, map_zero, norm_zero]; exact zero_le_one
  · exact (hR.isInt_iff _).1 (h _ (mem_coeffListB P i j h0) h0)

/-- **M4-C2.** -/
theorem primeSearch_cofinite_aux (S : Risch.GC.K.DegOnePrimeSystem K) (C : Curve K) (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hsep : (fibre C xA).Separable)
    (hW : Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B₀, ∀ B, B₀ ≤ B →
      letI : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
      ∀ σ : K →+* ℚ_[(S.find B 1).p], (S.find B 1).Realizes σ →
        (S.find B 1).p ≠ 2 ∧ BivIntK (S.find B 1) C.toPoly ∧ SmoothProjP C.n (redBivσ σ C.toPoly) ∧
        Risch.GC.K.pIntK (S.find B 1) xA = true ∧ Risch.GC.K.pIntK (S.find B 1) yA = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (evalAt (derivative C.toPoly) xA yA) = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true := by
  classical
  set F := C.toPoly with hFdef
  set n := C.n
  have hFm : F.Monic := Risch.GC.K.toPoly_monic C
  have hFn : F.natDegree = n := Risch.G5.K.natDegree_toPolyK C
  have hn1 : 1 ≤ n := by have := hC.1; omega
  -- the two certificates over `K`
  obtain ⟨a, z, hz, haz⟩ := Ideal.mem_span_insert.1 (one_mem_affine F hFm n hFn hn1 hsm.1)
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hz
  have habc : a * F + b * dXL F + c * derivative F = 1 := by rw [haz, ← hbc]; ring
  obtain ⟨u, z', hz', huz⟩ := Ideal.mem_span_insert.1 (one_mem_inf n F hsm.2)
  obtain ⟨v, w, hvw⟩ := Ideal.mem_span_pair.1 hz'
  have huvw : u * topF n F + v * derivative (topF n F) + w * subTopF n F = 1 := by rw [huz, ← hvw]; ring
  -- `F_y(A) ≠ 0` (H6)
  have hFy : evalAt (derivative F) xA yA ≠ 0 := by
    have h1 := hsep.aeval_derivative_ne_zero (x := yA) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hA)
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, fibre, derivative_map] at h1
    exact h1
  -- every element whose integrality or unit property is needed
  set L : List K := coeffListB F ++ coeffListB a ++ coeffListB b ++ coeffListB c ++
    coeffListB ((topF n F).map Polynomial.C) ++ coeffListB ((subTopF n F).map Polynomial.C) ++ coeffListB (u.map Polynomial.C) ++
    coeffListB (v.map Polynomial.C) ++ coeffListB (w.map Polynomial.C) ++
    [xA, yA, evalAt (derivative F) xA yA, Risch.GC.K.detK (taylorP C xA yA ((n - 1) * (n - 2) / 2))]
  obtain ⟨B₁, hB₁⟩ := Risch.G5.K.cofinite_listK S 1 L
  refine ⟨max B₁ 2, fun B hB => ?_⟩
  have : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
  intro σ hR
  have hL := hB₁ B (le_of_max_le_left hB)
  have hB2 : 2 ≤ B := le_of_max_le_right hB
  have h0 := Risch.G5.K.isInt_zero_res_zeroσ (S.find B 1) hR
  have hInt : ∀ x ∈ L, (S.find B 1).isInt x = true := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact h0.1
    · exact (hL x hx hx0).1
  have hIB : ∀ P : K[X][X], (∀ x ∈ coeffListB P, x ∈ L) → IntB σ P := fun P hP =>
    intB_of_list _ σ hR P fun x hx _ => hInt x (hP x hx)
  have hunit : ∀ x ∈ L, x ≠ 0 → Risch.GC.K.pUnitK (S.find B 1) x = true := fun x hx hx0 => by
    obtain ⟨h1, h2⟩ := hL x hx hx0
    simp [Risch.GC.K.pUnitK, h1, h2]
  refine ⟨?_, ?_, ⟨fun ξ η hξη => ?_, fun β hβ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := S.gt B 1; omega
  · intro i j
    by_cases hij : (F.coeff i).coeff j = 0
    · rw [hij]; exact h0.1
    · exact hInt _ (by simp [L, mem_coeffListB F i j hij])
  · exact smooth_aff_red σ F a b c habc (hIB F (by intro x hx; simp [L, hx])) (hIB a (by intro x hx; simp [L, hx]))
      (hIB b (by intro x hx; simp [L, hx])) (hIB c (by intro x hx; simp [L, hx])) ξ η hξη
  · exact smooth_inf_red σ n F u v w huvw (hIB _ (by intro x hx; simp [L, hx])) (hIB _ (by intro x hx; simp [L, hx]))
      (hIB _ (by intro x hx; simp [L, hx])) (hIB _ (by intro x hx; simp [L, hx])) (hIB _ (by intro x hx; simp [L, hx]))
      β hβ
  · exact hInt xA (by simp [L])
  · exact hInt yA (by simp [L])
  · exact hunit _ (by simp [L]) hFy
  · exact hunit _ (by simp [L]) hW

end Assembly

end Risch.AlgC.M4
