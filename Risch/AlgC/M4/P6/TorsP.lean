import Risch.AlgC.M4.P6.CodesP
import Risch.AlgC.M4.P6.Riemann
import Risch.AlgC.M4.C2

/-!
# ADR 0062 P6 (C, item (e)): the pigeonhole on P (`torsion_of_frob_countP`)

Milestone 3's `torsion_of_frob_count3` on P: `riemann_P` for `riemann_core3`, `prinP_sub` for `prinK3_sub`,
`sum_ordP_zero` for `sum_ordK3_zero`, `Res_y(F̄, ·)` (`resultant_ne_zero_of_lt`) for the norm `nrmK`, `affPts` for
`fibOver`, and `ordP_frob`, `exists_clear_polesP`, `aInfP` for their Kummer forms.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M3 Risch.AlgC.M4

lemma bivOfVec_ne_zero {E : Type} [Field E] {n : ℕ} {b : Fin n → E[X]} (hb : b ≠ 0) : bivOfVec b ≠ 0 := by
  intro h
  apply hb
  funext k
  have := congrArg (fun P => P.coeff k) h
  simp only [bivOfVec, finsetSum_coeff, coeff_monomial, coeff_zero] at this
  rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun h' => hj (Fin.ext h')) (by simp), if_pos rfl] at this
  exact this

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

open Classical in
/-- **The pigeonhole on P** (milestone 3's `torsion_of_frob_count3`; base divisor `t·A∞`): for any family `S d`
containing every effective Frobenius-stable divisor of degree `d` on `C̄`, some `N ∈ [1, |S d|]` makes `N·D`
principal, for a `d < g + n`. -/
theorem torsion_of_frob_countP [Algebra.IsAlgebraic (ZMod p) K] (n : ℕ) (hn : 1 ≤ n) (F : (ZMod p)[X][X])
    (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hmon : F.Monic) (hdeg : F.natDegree = n)
    (hsm : SmoothProjP n (F.map (mapRingHom (algebraMap (ZMod p) K))))
    (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable)
    (D : PtK3 K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap (ZMod p) K))) P)
    (hdeg0 : degK3 D = 0) (hfrob : ∀ P, D (frobPt3 p P) = D P)
    (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η)
    (S : ℕ → Finset (PtK3 K → ℤ))
    (hS : ∀ (d : ℕ) (E : PtK3 K → ℤ), d < genusP n + n → (∀ P, 0 ≤ E P) →
      (∀ ξ η, E (.inl (frobenius K p ξ, frobenius K p η)) = E (.inl (ξ, η))) →
      (∀ P, E P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap (ZMod p) K))) P) →
      (∃ T : Finset (PtK3 K), (∀ P, E P ≠ 0 → P ∈ T) ∧ ∑ P ∈ T, E P = d) → E ∈ S d) :
    ∃ N d : ℕ, d < genusP n + n ∧ 1 ≤ N ∧ N ≤ (S d).card ∧
      LinEqP n (F.map (mapRingHom (algebraMap (ZMod p) K))) (N • D) 0 := by
  have hn0 : 0 < n := by omega
  set FK := F.map (mapRingHom (algebraMap (ZMod p) K)) with hFKdef
  have hmonn : F.coeff n = 1 := by rw [← hdeg]; exact hmon
  have hFKm : FK.Monic := hmon.map _
  have hFKd : FK.natDegree = n := by rw [hmon.natDegree_map, hdeg]
  have hshK : ∀ i j, (FK.coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => hsh i j (by
    rw [hFKdef, coeff_map, coe_mapRingHom, coeff_map] at h
    exact fun h0 => h (by rw [h0, map_zero]))
  have hshape : ∀ i, n < i → F.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  set g' := genusP n with hg'
  set RT := rtInfP (K := K) p n F with hRT
  set r := RT.card with hr
  have hrn' : r = n := rtInfP_card p n F hmonn hsep
  have hr0 : 0 < r := by omega
  have hrn : r ≤ n := hrn'.le
  set t := (g' + r - 1) / r with ht
  have htr1 : g' ≤ t * r := by
    rw [ht, mul_comm]
    have h1 := Nat.div_add_mod (g' + r - 1) r
    have h2 := Nat.mod_lt (g' + r - 1) hr0
    generalize r * ((g' + r - 1) / r) = X at h1 ⊢
    omega
  have htr2 : t * r < g' + n := by
    have := Nat.div_mul_le_self (g' + r - 1) r
    rw [ht]; omega
  -- `D_N = N·D + t·A∞`
  let DN : ℕ → (PtK3 K →₀ ℤ) := fun N => N • D + (t : ℤ) • aInfP (K := K) p n F
  have hDN : ∀ N P, DN N P = N * D P + t * aInfP (K := K) p n F P := fun N P => by
    simp [DN, nsmul_eq_mul]
  have hDN_aff : ∀ N ξ η, DN N (.inl (ξ, η)) = N * D (.inl (ξ, η)) := fun N ξ η => by
    rw [hDN, aInfP_apply, if_neg (by rintro ⟨u, -, h⟩; cases h)]; ring
  have hDN_frob : ∀ N P, DN N (frobPt3 p P) = DN N P := fun N P => by
    rw [hDN, hDN, hfrob, aInfP_frob p n F hsep]
  have hDN_curve : ∀ N P, DN N P ≠ 0 → onCurveP n FK P := by
    intro N P h
    by_cases hD : D P = 0
    · rw [hDN, hD, mul_zero, zero_add, aInfP_apply] at h
      split_ifs at h with hu
      · obtain ⟨u, hu, rfl⟩ := hu; exact (mem_rtInfP p n F hsep u).1 hu
      · simp at h
    · exact hDc P hD
  have hDN_deg : ∀ N, degK3 (DN N) = t * r := by
    intro N
    have hadd : ∀ A B : PtK3 K →₀ ℤ, degK3 (A + B) = degK3 A + degK3 B := fun A B =>
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hsmul : ∀ (c : ℤ) (A : PtK3 K →₀ ℤ), degK3 (c • A) = c * degK3 A := fun c A => by
      rw [degK3, degK3, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp
    have hns : degK3 (N • D) = N * degK3 D := by
      rw [degK3, degK3, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp
    simp only [DN]
    rw [hadd, hns, hsmul, hdeg0, degK3_aInfP]
    push_cast; ring
  have hDN_rat : ∀ N, RatK3 (ZMod p) (DN N) := by
    intro N
    refine ratK3_of_frob p (DN N) (hDN_frob N) (fun ξ η h => halg ξ η ?_) (fun u h => ?_)
    · intro h0; apply h; rw [hDN_aff, h0, mul_zero]
    · have hon : (topF n FK).IsRoot u := hDN_curve N _ h
      rw [hFKdef, topF_mapP, IsRoot.def, eval_map, ← aeval_def] at hon
      refine ⟨topF n F, ?_, hon⟩
      rw [Monic, leadingCoeff, topF_natDegree n F hmonn, coeff_topF_le, if_pos le_rfl, Nat.sub_self, hmonn,
        coeff_one_zero]
  -- the denominators and `b_N ≠ 0` in `q_N·L(D_N)` (Riemann over `𝔽_p`)
  have hpole := fun N => exists_clear_polesP (k := ZMod p) n hn FK hFKm hsm.1 (DN N) (fun ξ η h => (halg ξ η (by
    intro h0; apply h; rw [hDN_aff, h0, mul_zero])).1)
  choose q hq0 hqpole using hpole
  have hb : ∀ N, ∃ b : Fin n → (ZMod p)[X], b ≠ 0 ∧ b ∈ LKqP (K := K) (ZMod p) n F (q N) (DN N) := by
    intro N
    obtain ⟨r', v, hv, hmem, hr'⟩ := riemann_P (k := ZMod p) (K := K) n hn F hshape hmonn hsm.1 hsep (DN N)
      (hDN_rat N) (hDN_curve N) (q N) (hq0 N) (fun ξ η h0 => hqpole N ξ η h0)
    rw [hDN_deg N] at hr'
    have hr1 : 1 ≤ r' := by
      have : ((t * r : ℕ) : ℤ) ≥ (g' : ℤ) := by exact_mod_cast htr1
      push_cast at this hr'
      omega
    exact ⟨v ⟨0, hr1⟩, hv.ne_zero _, hmem _⟩
  choose b hb0 hbL using hb
  -- over `K`
  let bK : ℕ → Fin n → K[X] := fun N j => (b N j).map (algebraMap (ZMod p) K)
  let qK : ℕ → K[X] := fun N => (q N).map (algebraMap (ZMod p) K)
  have hqK0 : ∀ N, qK N ≠ 0 := fun N =>
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) K).injective).2 (hq0 N)
  have hbK0 : ∀ N, bK N ≠ 0 := by
    intro N h0
    apply hb0 N
    funext j
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).1 (congrFun h0 j)
  have hNb : ∀ N, resultant FK (bivOfVec (bK N)) ≠ 0 := fun N =>
    resultant_ne_zero_of_lt n hn FK hshK hsm hFKm hFKd _ (bivOfVec_ne_zero (hbK0 N)) (natDegree_bivOfVec_lt n hn _)
  have hNq : ∀ N, resultant FK (bivOfVec (cstK n (qK N))) ≠ 0 := fun N => resultant_cstK n FK hn _ (hqK0 N)
  have hcq : ∀ N, cstK n (qK N) = fun j => (cstK n (q N) j).map (algebraMap (ZMod p) K) :=
    fun N => cstK_map n (q N)
  have hfin : ∀ (v : Fin n → K[X]), resultant FK (bivOfVec v) ≠ 0 → ∀ P, onCurveP n FK P → ordP n FK v P ≠ ⊤ :=
    fun v hv P hP => ordP_ne_top n FK hshK hFKm hFKd hsm hsep v hv P hP
  -- `E_N = div(b_N/q_N) + D_N`
  let oZ : (Fin n → K[X]) → PtK3 K → ℤ := fun v P => (ordP n FK v P).untopD 0
  have hoZ : ∀ v, resultant FK (bivOfVec v) ≠ 0 → ∀ P, onCurveP n FK P → ordP n FK v P = ((oZ v P : ℤ) : WithTop ℤ) := by
    intro v hv P hP
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (hfin v hv P hP)
    simp only [oZ, ← hz, WithTop.untopD_coe]
  let E : ℕ → PtK3 K → ℤ := fun N P =>
    if onCurveP n FK P then oZ (bK N) P - oZ (cstK n (qK N)) P + DN N P else 0
  have hE0 : ∀ N P, 0 ≤ E N P := by
    intro N P
    simp only [E]
    split_ifs with hP
    · have h := hbL N P hP
      rw [show (fun i => (b N i).map (algebraMap (ZMod p) K)) = bK N from rfl, ← hFKdef] at h
      rw [show (cstK n ((q N).map (algebraMap (ZMod p) K))) = cstK n (qK N) from rfl,
        hoZ _ (hNq N) P hP, hoZ _ (hNb N) P hP, ← WithTop.coe_add] at h
      have := WithTop.coe_le_coe.1 h
      omega
    · exact le_refl 0
  have hEf : ∀ N ξ η, E N (.inl (frobenius K p ξ, frobenius K p η)) = E N (.inl (ξ, η)) := by
    intro N ξ η
    have hcf : onCurveP n FK (.inl (frobenius K p ξ, frobenius K p η)) ↔ onCurveP n FK (.inl (ξ, η)) :=
      onCurveP_frob p n F (.inl (ξ, η))
    have h3 : DN N (.inl (frobenius K p ξ, frobenius K p η)) = DN N (.inl (ξ, η)) :=
      hDN_frob N (.inl (ξ, η))
    simp only [E]
    by_cases hP : onCurveP n FK (.inl (ξ, η))
    · have h1 : oZ (bK N) (.inl (frobenius K p ξ, frobenius K p η)) = oZ (bK N) (.inl (ξ, η)) := by
        simp only [oZ]; exact congrArg (·.untopD 0) (ordP_frob p n F hsm hsep (b N) (.inl (ξ, η)) hP)
      have h2 : oZ (cstK n (qK N)) (.inl (frobenius K p ξ, frobenius K p η)) =
          oZ (cstK n (qK N)) (.inl (ξ, η)) := by
        simp only [oZ]; rw [hcq N]
        exact congrArg (·.untopD 0) (ordP_frob p n F hsm hsep (cstK n (q N)) (.inl (ξ, η)) hP)
      rw [if_pos (hcf.2 hP), if_pos hP, h1, h2, h3]
    · rw [if_neg (fun h => hP (hcf.1 h)), if_neg hP]
  -- the finite set carrying `E_N`
  let T : ℕ → Finset (PtK3 K) := fun N =>
    affPts FK (resultant FK (bivOfVec (bK N))) ∪ affPts FK (resultant FK (bivOfVec (cstK n (qK N)))) ∪
      (DN N).support ∪ RT.image Sum.inr
  have hTaff : ∀ N (v : Fin n → K[X]), resultant FK (bivOfVec v) ≠ 0 →
      affPts FK (resultant FK (bivOfVec v)) ⊆ T N →
      ∀ ξ η : K, evalAt FK ξ η = 0 → (resultant FK (bivOfVec v)).IsRoot ξ → (.inl (ξ, η) : PtK3 K) ∈ T N := by
    intro N v hv hsub ξ η hon h0
    exact hsub (mem_affPts FK hFKm _ hv ξ η hon h0)
  have hTinf : ∀ N u, (topF n FK).IsRoot u → (.inr u : PtK3 K) ∈ T N := by
    intro N u hu
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, (mem_rtInfP p n F hsep u).2 hu, rfl⟩)
  have hsubb : ∀ N, affPts FK (resultant FK (bivOfVec (bK N))) ⊆ T N := fun N P hP => by
    simp only [T, Finset.mem_union]; tauto
  have hsubq : ∀ N, affPts FK (resultant FK (bivOfVec (cstK n (qK N)))) ⊆ T N := fun N P hP => by
    simp only [T, Finset.mem_union]; tauto
  have hT : ∀ N P, E N P ≠ 0 → P ∈ T N := by
    intro N P hne
    by_contra hPT
    apply hne
    simp only [E]
    split_ifs with hP
    · rcases P with ⟨ξ, η⟩ | u
      · have hnot : ∀ v : Fin n → K[X], resultant FK (bivOfVec v) ≠ 0 →
            affPts FK (resultant FK (bivOfVec v)) ⊆ T N → oZ v (.inl (ξ, η)) = 0 := by
          intro v hv hsub
          have hξ : ¬ (resultant FK (bivOfVec v)).IsRoot ξ := fun h0 => hPT (hTaff N v hv hsub ξ η hP h0)
          simp only [oZ]
          rw [show ordP n FK v (.inl (ξ, η)) = Risch.G5.ofENat (ordAff FK (bivOfVec v) ξ η) from rfl,
            ordAff_eq_zero_of_not_root n FK hFKm hsm _ hv ξ η hP hξ]
          rfl
        have hd : DN N (.inl (ξ, η)) = 0 := by
          by_contra h0
          exact hPT (by simp only [T, Finset.mem_union, Finsupp.mem_support_iff]; tauto)
        rw [hnot _ (hNb N) (hsubb N), hnot _ (hNq N) (hsubq N), hd]; rfl
      · exact absurd (hTinf N u hP) hPT
    · rfl
  -- `Σ_T E_N = t·r`
  have hEsum : ∀ N, ∑ P ∈ T N, E N P = ((t * r : ℕ) : ℤ) := by
    intro N
    have hsplit : ∀ P, E N P = (if onCurveP n FK P then oZ (bK N) P else 0) -
        (if onCurveP n FK P then oZ (cstK n (qK N)) P else 0) + DN N P := by
      intro P
      simp only [E]
      split_ifs with hP
      · rfl
      · have : DN N P = 0 := by by_contra h0; exact hP (hDN_curve N P h0)
        rw [this]; ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_ordP_zero n FK hshK hFKm hFKd hsm hsep _ (hNb N) (T N) (hTaff N _ (hNb N) (hsubb N)) (hTinf N),
      sum_ordP_zero n FK hshK hFKm hFKd hsm hsep _ (hNq N) (T N) (hTaff N _ (hNq N) (hsubq N)) (hTinf N)]
    have h4 : ∑ P ∈ T N, DN N P = degK3 (DN N) := by
      rw [degK3, Finsupp.sum]
      exact (Finset.sum_subset (fun P hP => by simp only [T, Finset.mem_union]; tauto) fun P _ hP =>
        Finsupp.notMem_support_iff.1 hP).symm
    rw [h4, hDN_deg]
    push_cast; ring
  -- the principal relation `div(b_N/q_N) = E_N − D_N`
  let EF : ℕ → (PtK3 K →₀ ℤ) := fun N => Finsupp.onFinset (T N) (E N) (fun P h => hT N P h)
  have hprin : ∀ N, PrinP n FK (EF N - DN N) (bK N) (qK N) := by
    intro N
    refine ⟨hqK0 N, fun P hP => ?_, fun P hP => ?_⟩
    · by_contra hc
      apply hP
      have h1 : E N P = 0 := by simp only [E, if_neg hc]
      have h2 : DN N P = 0 := by by_contra h0; exact hc (hDN_curve N P h0)
      simp [EF, h1, h2]
    · rw [hoZ _ (hNb N) P hP, hoZ _ (hNq N) P hP, ← WithTop.coe_add]
      congr 1
      simp only [EF, Finsupp.coe_sub, Pi.sub_apply, Finsupp.onFinset_apply, E, if_pos hP]
      ring
  -- the pigeonhole
  have hmem : ∀ N, E N ∈ S (t * r) := fun N =>
    hS (t * r) (E N) htr2 (hE0 N) (hEf N) (fun P h => by
      by_contra hc; apply h; simp only [E, if_neg hc]) ⟨T N, hT N, hEsum N⟩
  obtain ⟨N, hN, M, hM, hNM, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((S (t * r)).card + 1)) (t := S (t * r)) (f := E) (by simp) (fun N _ => hmem N)
  rw [Finset.mem_range] at hN hM
  have key : ∀ N M, M < N → E N = E M → LinEqP n FK ((N - M) • D) 0 := by
    intro N M hlt hEeq
    obtain ⟨b', q', hp'⟩ := prinP_sub n hn FK hshK hFKm hFKd hsm hsep (hprin M) (hprin N)
    refine ⟨b', q', ?_⟩
    have hEF : EF N = EF M := by
      ext P; simp only [EF, Finsupp.onFinset_apply, hEeq]
    have : (N - M) • D - 0 = (EF M - DN M) - (EF N - DN N) := by
      rw [hEF, sub_zero]
      ext P
      simp only [DN, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
      push_cast [Nat.cast_sub hlt.le]
      simp only [Pi.mul_apply, Pi.natCast_apply]
      ring
    rw [this]; exact hp'
  rcases lt_or_gt_of_ne hNM with h | h
  · exact ⟨M - N, t * r, htr2, by omega, by omega, key M N h hf.symm⟩
  · exact ⟨N - M, t * r, htr2, by omega, by omega, key N M h hf⟩


/-- **P6-D9.** The fuel: `(p·n + n + 1)^(g + n)·(g + n + 1)^n` (decision 3; at least `|codesP d|` for every `d < g + n`). -/
def ordFuelP (p n : ℕ) : ℕ := (p * n + n + 1) ^ (genusP n + n) * (genusP n + n + 1) ^ n

/-- **The order bound on P.** A degree-0 Frobenius-stable divisor with algebraic support on `C̄` has order at most
`ordFuelP p n` in `Pic⁰(C̄)`. -/
theorem ordFuelP_bound [Algebra.IsAlgebraic (ZMod p) K] (n : ℕ) (hn : 1 ≤ n) (F : (ZMod p)[X][X])
    (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hmon : F.Monic) (hdeg : F.natDegree = n)
    (hsm : SmoothProjP n (F.map (mapRingHom (algebraMap (ZMod p) K))))
    (hsep : (topF n (F.map (mapRingHom (algebraMap (ZMod p) K)))).Separable)
    (D : PtK3 K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap (ZMod p) K))) P)
    (hdeg0 : degK3 D = 0) (hfrob : ∀ P, D (frobPt3 p P) = D P)
    (halg : ∀ ξ η, D (.inl (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ ordFuelP p n ∧ LinEqP n (F.map (mapRingHom (algebraMap (ZMod p) K))) (N • D) 0 := by
  have hmonn : F.coeff n = 1 := by rw [← hdeg]; exact hmon
  obtain ⟨N, d, hd, h1, h2, h3⟩ := torsion_of_frob_countP p n hn F hsh hmon hdeg hsm hsep D hDc hdeg0 hfrob halg
    (codesP (K := K) p n F) (fun d E _ hE0 hEf hEc ⟨T, hT, hs⟩ =>
      mem_codesP p n F hmon hdeg hsep d E hE0 hEf hEc T hT hs)
  refine ⟨N, h1, ?_, h3⟩
  calc N ≤ _ := h2
    _ ≤ (p * n + 1) ^ d * (d + 1) ^ n := card_codesP p n F hmonn hsep d
    _ ≤ (p * n + n + 1) ^ (genusP n + n) * (genusP n + n + 1) ^ n :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hd.le))
          (Nat.pow_le_pow_left (by omega) _)
    _ = ordFuelP p n := rfl

end Risch.AlgC.M4.P6
