import Risch.AlgC.M4.LocalDVR
import Risch.AlgC.M4.ReducedTube
import Risch.G5.K.SheetHom

/-!
# ADR 0062: Lemma 1 (normality of `K[x, y]/(F)` on a smooth affine curve), by the local-DVR route

Let `B = K[x][y]/(F)`, `F` monic in `y`. At a maximal ideal `𝔪` of `B`: `𝔪 ∩ K[x] = (m)`, and `𝔪` is `(m, q̃)` for an
irreducible factor `q` of `F mod m`. Smoothness at a `K̄`-point over `𝔪` gives `F_x ∉ 𝔪` or `F_y ∉ 𝔪`; then the maximal ideal
of `B_𝔪` is `(m)` (if `F_y ∉ 𝔪`) or `(q̃)` (else), so `B_𝔪` is a DVR (`LocalDVR.lean`), hence integrally closed.

Stage 1: the ideal `𝔐 ⊆ K[x][y]`, its trace `(m)` on `K[x]`, and its image `(q)` mod `m`.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {K : Type} [Field K]

/-- The data of a maximal ideal `𝔐 ⊆ K[x][y]` over a maximal `(m) ⊆ K[x]`. -/
structure MaxData (𝔐 : Ideal K[X][X]) where
  m : K[X]
  hm0 : m ≠ 0
  hmirr : Irreducible m
  hmem : ∀ c : K[X], Polynomial.C c ∈ 𝔐 ↔ m ∣ c

namespace MaxData

variable {𝔐 : Ideal K[X][X]} (D : MaxData 𝔐)

/-- `K[x] → K[x]/(m)`. -/
noncomputable abbrev L0 := AdjoinRoot D.m

noncomputable instance : Fact (Irreducible D.m) := ⟨D.hmirr⟩

/-- Reduction mod `m`, coefficientwise. -/
noncomputable abbrev red : K[X][X] →+* (AdjoinRoot D.m)[X] := Polynomial.mapRingHom (AdjoinRoot.mk D.m)

theorem red_surjective : Function.Surjective D.red :=
  Polynomial.map_surjective _ (AdjoinRoot.mk_surjective)

theorem ker_red_le : RingHom.ker D.red ≤ 𝔐 := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  rw [← Polynomial.sum_monomial_eq f]
  refine Ideal.sum_mem _ fun i _ => ?_
  show monomial i (f.coeff i) ∈ 𝔐
  rw [← C_mul_X_pow_eq_monomial]
  refine Ideal.mul_mem_right _ _ ((D.hmem _).2 ?_)
  have := congrArg (fun g => g.coeff i) hf
  simp only [coe_mapRingHom, coeff_map, coeff_zero] at this
  exact AdjoinRoot.mk_eq_zero.1 this

end MaxData

/-! ### `∂/∂x` is a derivation -/

theorem dXL_add' (f g : K[X][X]) : dXL (f + g) = dXL f + dXL g := by
  ext1 i; simp [coeff_dXL', derivative_add]

theorem dXL_mul (f g : K[X][X]) : dXL (f * g) = dXL f * g + f * dXL g := by
  ext1 i
  simp only [coeff_dXL', coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem dXL_C (c : K[X]) : dXL (Polynomial.C c) = Polynomial.C (derivative c) := by
  ext1 i; rw [coeff_dXL', coeff_C, coeff_C]; split_ifs <;> simp

theorem dXL_pow (f : K[X][X]) (e : ℕ) : dXL (f ^ (e + 1)) = (e + 1 : K[X][X]) * f ^ e * dXL f := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, dXL_mul, ih]; push_cast; ring

namespace MaxData

variable {𝔐 : Ideal K[X][X]} (D : MaxData 𝔐)

theorem C_m_mem : Polynomial.C D.m ∈ 𝔐 := (D.hmem _).2 dvd_rfl

theorem dvd_of_red_eq_zero (f : K[X][X]) (hf : D.red f = 0) : Polynomial.C D.m ∣ f := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have := congrArg (fun g => g.coeff i) hf
  simp only [coe_mapRingHom, coeff_map, coeff_zero] at this
  exact AdjoinRoot.mk_eq_zero.1 this

variable (h𝔐 : 𝔐.IsMaximal)
include h𝔐

theorem map_isMaximal : (𝔐.map D.red).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le D.red_surjective (D.ker_red_le)

/-- The generator `q` of `𝔐` mod `m`. -/
noncomputable def q : (AdjoinRoot D.m)[X] := Submodule.IsPrincipal.generator (𝔐.map D.red)

omit h𝔐 in
theorem mem_iff (g : K[X][X]) : g ∈ 𝔐 ↔ D.q ∣ D.red g := by
  rw [q, ← Ideal.mem_span_singleton, Ideal.span_singleton_generator]
  constructor
  · exact Ideal.mem_map_of_mem _
  · intro hg
    obtain ⟨g', hg', he⟩ := (Ideal.mem_map_iff_of_surjective _ D.red_surjective).1 hg
    have : g - g' ∈ 𝔐 := D.ker_red_le (by rw [RingHom.mem_ker, map_sub, he, sub_self])
    simpa using 𝔐.add_mem this hg'

theorem q_irreducible (hF : ∃ F ∈ 𝔐, F.Monic) : Irreducible (D.q) := by
  have := D.map_isMaximal h𝔐
  have hne : 𝔐.map D.red ≠ ⊥ := by
    obtain ⟨F, hF𝔐, hFm⟩ := hF
    intro h
    have : D.red F ∈ 𝔐.map D.red := Ideal.mem_map_of_mem _ hF𝔐
    rw [h, Ideal.mem_bot] at this
    exact (hFm.map (AdjoinRoot.mk D.m)).ne_zero this
  exact (Submodule.IsPrincipal.prime_generator_of_isPrime _ hne).irreducible

omit h𝔐 in
/-- Every `g ∈ 𝔐` is `q̃·h + m·r`. -/
theorem decomp (qt : K[X][X]) (hqt : D.red qt = D.q) (g : K[X][X]) (hg : g ∈ 𝔐) :
    ∃ h r : K[X][X], g = qt * h + Polynomial.C D.m * r := by
  obtain ⟨hb, hhb⟩ := (D.mem_iff g).1 hg
  obtain ⟨h, rfl⟩ := D.red_surjective hb
  obtain ⟨r, hr⟩ := D.dvd_of_red_eq_zero (g - qt * h) (by rw [map_sub, map_mul, hqt, hhb, sub_self])
  exact ⟨h, r, by rw [← hr]; ring⟩

end MaxData

namespace MaxData

variable [CharZero K] {𝔐 : Ideal K[X][X]} (D : MaxData 𝔐) (h𝔐 : 𝔐.IsMaximal)
include D h𝔐

/-- **The maximal ideal is principal after localizing.** If `F ∈ 𝔐` is monic and `F_x ∉ 𝔐` or `F_y ∉ 𝔐`, there is
`π ∈ 𝔐` such that every `g ∈ 𝔐` satisfies `u·g ≡ π·w (mod F)` with `u ∉ 𝔐`. -/
theorem principal (F : K[X][X]) (hFm : F.Monic) (hFdeg : 0 < F.natDegree) (hF𝔐 : F ∈ 𝔐)
    (hsm : dXL F ∉ 𝔐 ∨ derivative F ∉ 𝔐) :
    ∃ π ∈ 𝔐, ¬ F ∣ π ∧ (derivative F ∉ 𝔐 → π = Polynomial.C D.m) ∧
      ∀ g ∈ 𝔐, ∃ u w : K[X][X], u ∉ 𝔐 ∧ u * g - π * w ∈ Ideal.span {F} := by
  have : CharZero (AdjoinRoot D.m) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot D.m)).injective
  have hq := D.q_irreducible h𝔐 ⟨F, hF𝔐, hFm⟩
  have hFb0 : D.red F ≠ 0 := (hFm.map (AdjoinRoot.mk D.m)).ne_zero
  obtain ⟨e, Tb, hTb, hFe⟩ := WfDvdMonoid.max_power_factor hFb0 hq
  have hqF : D.q ∣ D.red F := (D.mem_iff F).1 hF𝔐
  have he0 : e ≠ 0 := by
    rintro rfl; rw [pow_zero, one_mul] at hFe; exact hTb (hFe ▸ hqF)
  obtain ⟨qt, hqt⟩ := D.red_surjective D.q
  obtain ⟨Tt, hTt⟩ := D.red_surjective Tb
  have hqt𝔐 : qt ∈ 𝔐 := (D.mem_iff qt).2 (by rw [hqt])
  have hTt𝔐 : Tt ∉ 𝔐 := fun h => hTb (by rw [← hTt]; exact (D.mem_iff Tt).1 h)
  -- `F = q̃ᵉ·T̃ + m·H`
  obtain ⟨H, hH⟩ := D.dvd_of_red_eq_zero (F - qt ^ e * Tt) (by rw [map_sub, map_mul, map_pow, hqt, hTt, hFe, sub_self])
  have hFH : F = qt ^ e * Tt + Polynomial.C D.m * H := by rw [← hH]; ring
  have hred_der : D.red (derivative F) = derivative (D.red F) := by
    simp only [coe_mapRingHom, derivative_map]
  by_cases hy : derivative F ∈ 𝔐
  · -- `F_x ∉ 𝔐`, `e ≥ 2`, and `π = q̃`
    have hx : dXL F ∉ 𝔐 := hsm.resolve_right (not_not.2 hy)
    have he2 : 2 ≤ e := by
      by_contra h
      have h1 : e = 1 := by omega
      rw [h1, pow_one] at hFe
      have hd := (D.mem_iff _).1 hy
      rw [hred_der, hFe, derivative_mul] at hd
      have hd' : D.q ∣ derivative D.q * Tb := (dvd_add_left (dvd_mul_right _ _)).1 hd
      rcases hq.prime.dvd_or_dvd hd' with h' | h'
      · have hn : D.q.natDegree ≠ 0 :=
          (natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hq)).ne'
        have hd0 : derivative D.q ≠ 0 := fun h0 => hn (derivative_eq_zero.1 h0)
        have h1 := natDegree_le_of_dvd h' hd0
        have h2 := natDegree_derivative_lt hn
        omega
      · exact hTb h'
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he2
    have hH𝔐 : H ∉ 𝔐 := by
      intro hH𝔐
      apply hx
      rw [hFH, dXL_add', dXL_mul, dXL_mul, dXL_C, show 2 + e' = (e' + 1) + 1 by ring, dXL_pow]
      have hq1 : qt ^ (e' + 1) ∈ 𝔐 := by rw [pow_succ]; exact 𝔐.mul_mem_left _ hqt𝔐
      refine 𝔐.add_mem (𝔐.add_mem ?_ ?_) (𝔐.add_mem ?_ ?_)
      · exact 𝔐.mul_mem_right _ (𝔐.mul_mem_right _ (𝔐.mul_mem_left _ hq1))
      · exact 𝔐.mul_mem_right _ (by rw [pow_succ]; exact 𝔐.mul_mem_right _ hq1)
      · exact 𝔐.mul_mem_left _ hH𝔐
      · exact 𝔐.mul_mem_right _ D.C_m_mem
    refine ⟨qt, hqt𝔐, fun hdiv => ?_, fun h => absurd hy h, fun g hg => ?_⟩
    · have h2 : D.q * D.q ∣ D.q := by
        refine dvd_trans ?_ (hqt ▸ map_dvd D.red hdiv)
        rw [hFe]
        refine Dvd.dvd.mul_right ?_ _
        rw [← pow_two]; exact pow_dvd_pow _ (by omega)
      obtain ⟨c, hc⟩ := h2
      have h3 : D.q * (D.q * c) = D.q * 1 := by rw [mul_one, ← mul_assoc]; exact hc.symm
      exact hq.not_isUnit (isUnit_iff_exists_inv.2 ⟨c, mul_left_cancel₀ hq.ne_zero h3⟩)
    obtain ⟨h, r, rfl⟩ := D.decomp qt hqt g hg
    refine ⟨H, H * h - qt ^ (e' + 1) * Tt * r, hH𝔐, Ideal.mem_span_singleton.2 ⟨r, ?_⟩⟩
    rw [hFH]; ring
  · -- `F_y ∉ 𝔐`: `e = 1`, and `π = m`
    have he1 : e = 1 := by
      by_contra h
      obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by omega)
      apply hy
      rw [D.mem_iff, hred_der, hFe, derivative_mul, show 2 + e' = (e' + 1) + 1 by ring, derivative_pow]
      refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
    subst he1
    refine ⟨Polynomial.C D.m, D.C_m_mem, fun hdiv => ?_, fun _ => rfl, fun g hg => ?_⟩
    · have := natDegree_le_of_dvd hdiv (Polynomial.C_ne_zero.2 D.hm0)
      rw [natDegree_C] at this; omega
    obtain ⟨h, r, rfl⟩ := D.decomp qt hqt g hg
    refine ⟨Tt, Tt * r - H * h, hTt𝔐, Ideal.mem_span_singleton.2 ⟨h, ?_⟩⟩
    rw [hFH]; ring

end MaxData

/-! ### Stage 3: `B_𝔪` is a DVR -/

section Local

variable [CharZero K] (F : K[X][X]) (hFm : F.Monic) (hFdeg : 0 < F.natDegree) [IsDomain (AdjoinRoot F)]
  (𝔪 : Ideal (AdjoinRoot F)) [𝔪.IsMaximal] (D : MaxData (𝔪.comap (AdjoinRoot.mk F)))
  (hsm : dXL F ∉ 𝔪.comap (AdjoinRoot.mk F) ∨ derivative F ∉ 𝔪.comap (AdjoinRoot.mk F))
include hFm hFdeg D hsm

omit [IsDomain (AdjoinRoot F)] in
/-- The maximal ideal of `B_𝔪` is `(π)`, `π ∈ 𝔐`, `F ∤ π`, and `π = m` when `F_y ∉ 𝔐`. -/
theorem local_maximal : ∃ π ∈ 𝔪.comap (AdjoinRoot.mk F), ¬ F ∣ π ∧
    (derivative F ∉ 𝔪.comap (AdjoinRoot.mk F) → π = Polynomial.C D.m) ∧
    IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
      Ideal.span {algebraMap (AdjoinRoot F) (Localization.AtPrime 𝔪) (AdjoinRoot.mk F π)} := by
  have h𝔐 : (𝔪.comap (AdjoinRoot.mk F)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ AdjoinRoot.mk_surjective
  have hF𝔐 : F ∈ 𝔪.comap (AdjoinRoot.mk F) := by
    rw [Ideal.mem_comap, AdjoinRoot.mk_self]; exact 𝔪.zero_mem
  obtain ⟨π, hπ𝔐, hπF, hπm, hπ⟩ := D.principal h𝔐 F hFm hFdeg hF𝔐 hsm
  set R := Localization.AtPrime 𝔪
  set πR : R := algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F π)
  refine ⟨π, hπ𝔐, hπF, hπm, ?_⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 R]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
    obtain ⟨u, w, hu, huw⟩ := hπ g hb
    have hk : AdjoinRoot.mk F u * AdjoinRoot.mk F g = AdjoinRoot.mk F π * AdjoinRoot.mk F w := by
      rw [← map_mul, ← map_mul]
      exact AdjoinRoot.mk_eq_mk.2 (Ideal.mem_span_singleton.1 huw)
    have hU : IsUnit (algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F u)) :=
      IsLocalization.map_units R (⟨AdjoinRoot.mk F u, hu⟩ : 𝔪.primeCompl)
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨↑hU.unit⁻¹ * algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F w), ?_⟩
    have hk' := congrArg (algebraMap (AdjoinRoot F) R) hk
    rw [map_mul, map_mul] at hk'
    calc ↑hU.unit⁻¹ * algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F w) * πR
        = ↑hU.unit⁻¹ * (algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F u) *
            algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F g)) := by rw [hk']; ring
      _ = _ := by rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hπ𝔐

theorem local_isDVR : IsDiscreteValuationRing (Localization.AtPrime 𝔪) := by
  obtain ⟨π, -, hπF, -, hmax⟩ := local_maximal F hFm hFdeg 𝔪 D hsm
  set R := Localization.AtPrime 𝔪
  set πR : R := algebraMap (AdjoinRoot F) R (AdjoinRoot.mk F π)
  have hnil : ¬ IsNilpotent πR := by
    intro h
    have h0 : πR = 0 := h.eq_zero
    have h1 : AdjoinRoot.mk F π = 0 :=
      (IsLocalization.injective R 𝔪.primeCompl_le_nonZeroDivisors) (by rw [map_zero]; exact h0)
    exact hπF (AdjoinRoot.mk_eq_zero.1 h1)
  exact isDVR_of_maximalIdeal_eq_span πR hmax hnil

end Local

/-! ### Stage 4: every maximal ideal of `B` has its data, and smoothness holds there -/

section Points

variable (F : K[X][X]) (hFm : F.Monic)
include hFm

theorem exists_maxData (𝔪 : Ideal (AdjoinRoot F)) [𝔪.IsMaximal] :
    Nonempty (MaxData (𝔪.comap (AdjoinRoot.mk F))) := by
  have := (AdjoinRoot.powerBasis' hFm).finite
  have : Algebra.IsIntegral K[X] (AdjoinRoot F) := Algebra.IsIntegral.of_finite _ _
  set P := 𝔪.comap (algebraMap K[X] (AdjoinRoot F))
  have hP : P.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (fun x => Algebra.IsIntegral.isIntegral x) 𝔪
  have hne : P ≠ ⊥ := (Ideal.bot_lt_of_maximal P (Polynomial.not_isField K)).ne'
  have hpr := Submodule.IsPrincipal.prime_generator_of_isPrime P hne
  refine ⟨⟨Submodule.IsPrincipal.generator P, hpr.ne_zero, hpr.irreducible, fun c => ?_⟩⟩
  rw [← Submodule.IsPrincipal.mem_iff_generator_dvd, Ideal.mem_comap, Ideal.mem_comap, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

theorem smooth_at (n : ℕ) (hsm : SmoothProjP n (F.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (𝔪 : Ideal (AdjoinRoot F)) [𝔪.IsMaximal] (D : MaxData (𝔪.comap (AdjoinRoot.mk F))) :
    dXL F ∉ 𝔪.comap (AdjoinRoot.mk F) ∨ derivative F ∉ 𝔪.comap (AdjoinRoot.mk F) := by
  set ι := algebraMap K (AlgebraicClosure K)
  have h𝔐 : (𝔪.comap (AdjoinRoot.mk F)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ AdjoinRoot.mk_surjective
  have hF𝔐 : F ∈ 𝔪.comap (AdjoinRoot.mk F) := by
    rw [Ideal.mem_comap, AdjoinRoot.mk_self]; exact 𝔪.zero_mem
  have hq := D.q_irreducible h𝔐 ⟨F, hF𝔐, hFm⟩
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root (D.m.map ι)
    (by rw [degree_map]; exact (degree_pos_of_irreducible D.hmirr).ne')
  set φ : AdjoinRoot D.m →+* AlgebraicClosure K := AdjoinRoot.lift ι ξ (by rw [← eval_map]; exact hξ)
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root (D.q.map φ)
    (by rw [degree_map]; exact (degree_pos_of_irreducible hq).ne')
  have hφ : (evalRingHom ξ).comp (mapRingHom ι) = φ.comp (AdjoinRoot.mk D.m) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [φ, AdjoinRoot.mk_C]
    · simp [φ, AdjoinRoot.mk_X]
  have key : ∀ g ∈ 𝔪.comap (AdjoinRoot.mk F), evalAt (g.map (mapRingHom ι)) ξ η = 0 := by
    intro g hg
    obtain ⟨c, hc⟩ := (D.mem_iff g).1 hg
    have : evalAt (g.map (mapRingHom ι)) ξ η = ((D.red g).map φ).eval η := by
      rw [evalAt, Polynomial.map_map, hφ, ← Polynomial.map_map]; rfl
    rw [this, hc, Polynomial.map_mul, eval_mul, hη.eq_zero, zero_mul]
  rcases hsm.1 ξ η (key F hF𝔐) with hx | hy
  · left; intro h; apply hx; rw [dXL_map_alg]; exact key _ h
  · right; intro h; apply hy; rw [derivative_map]; exact key _ h

end Points

/-! ### Stage 5: `B = K[x][y]/(F)` is integrally closed, with fraction field `FF C`; Lemma 1 -/

section Curve

open Risch.GC Risch.G5.K

variable [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

theorem n_pos : 0 < C.n := by
  have h := (Fact.out : Irreducible C.toPolyK)
  have hd : C.toPolyK.natDegree = C.n := by
    rw [Curve.toPolyK, (Risch.GC.K.toPoly_monic C).natDegree_map, Risch.G5.K.natDegree_toPolyK]
  rw [← hd]; exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible h)

theorem natDegree_mod_lt (Q : K[X][X]) : (Q %ₘ C.toPoly).natDegree < C.n := by
  rw [← Risch.G5.K.natDegree_toPolyK C]
  refine natDegree_modByMonic_lt _ (Risch.GC.K.toPoly_monic C) fun h1 => ?_
  have := congrArg natDegree h1
  rw [Risch.G5.K.natDegree_toPolyK, natDegree_one] at this
  have := n_pos C; omega

theorem toFFK_mk (Q : K[X][X]) :
    toFFK C (AdjoinRoot.mk C.toPoly Q) = AdjoinRoot.mk C.toPolyK (Q.map (algebraMap K[X] (RatFunc K))) := by
  rw [toFFK, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map, AdjoinRoot.algebraMap_eq,
    ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  rfl

theorem toFFK_injective : Function.Injective (toFFK C) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [toFFK_mk, AdjoinRoot.mk_eq_zero] at hb
  rw [mk_eq_modK]
  have hsplit := congrArg (Polynomial.map (algebraMap K[X] (RatFunc K))) (modByMonic_add_div Q C.toPoly)
  rw [Polynomial.map_add, Polynomial.map_mul] at hsplit
  have hr : C.toPolyK ∣ (Q %ₘ C.toPoly).map (algebraMap K[X] (RatFunc K)) := by
    have : C.toPolyK ∣ (Q %ₘ C.toPoly).map (algebraMap K[X] (RatFunc K)) +
        C.toPolyK * (Q /ₘ C.toPoly).map (algebraMap K[X] (RatFunc K)) := by
      rw [Curve.toPolyK] at hb ⊢; rw [hsplit]; exact hb
    exact (dvd_add_left (dvd_mul_right _ _)).1 this
  have hdeg : ((Q %ₘ C.toPoly).map (algebraMap K[X] (RatFunc K))).natDegree < C.toPolyK.natDegree := by
    rw [Curve.toPolyK, (Risch.GC.K.toPoly_monic C).natDegree_map, Risch.G5.K.natDegree_toPolyK]
    exact (natDegree_map_le).trans_lt (natDegree_mod_lt C Q)
  have h0 := eq_zero_of_dvd_of_natDegree_lt hr hdeg
  rw [Polynomial.map_eq_zero_iff (IsFractionRing.injective K[X] (RatFunc K))] at h0
  rw [h0, map_zero]

instance isDomain_B : IsDomain (AdjoinRoot C.toPoly) := (toFFK_injective C).isDomain (toFFK C)

theorem isIntegrallyClosed_B
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) :
    IsIntegrallyClosed (AdjoinRoot C.toPoly) := by
  refine IsIntegrallyClosed.of_localization_maximal fun 𝔪 _ _ => ?_
  have hFm := Risch.GC.K.toPoly_monic C
  have hFdeg : 0 < C.toPoly.natDegree := by rw [Risch.G5.K.natDegree_toPolyK]; exact n_pos C
  obtain ⟨D⟩ := exists_maxData C.toPoly hFm 𝔪
  have := local_isDVR C.toPoly hFm hFdeg 𝔪 D (smooth_at C.toPoly hFm C.n hsm 𝔪 D)
  infer_instance

/-- `FF C` is the fraction field of `B` (through `toFFK`). -/
theorem isFractionRing_B :
    letI : Algebra (AdjoinRoot C.toPoly) (FF C) := (toFFK C).toAlgebra
    IsFractionRing (AdjoinRoot C.toPoly) (FF C) := by
  let _ : Algebra (AdjoinRoot C.toPoly) (FF C) := (toFFK C).toAlgebra
  have : FaithfulSMul (AdjoinRoot C.toPoly) (FF C) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (toFFK_injective C)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) P
  refine ⟨AdjoinRoot.mk C.toPoly (IsLocalization.integerNormalization (nonZeroDivisors K[X]) P),
    AdjoinRoot.mk C.toPoly (Polynomial.C b), ?_⟩
  change _ = toFFK C _ / toFFK C _
  rw [toFFK_mk, toFFK_mk, hQ, Polynomial.map_C, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  have hc : AdjoinRoot.mk C.toPolyK (Polynomial.C (algebraMap K[X] (RatFunc K) b)) ≠ 0 := by
    rw [AdjoinRoot.mk_C]
    refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 ?_)
    exact nonZeroDivisors.ne_zero hb
  rw [mul_div_cancel_left₀ _ hc]

/-- **Lemma 1 (normality).** -/
theorem normal_main
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (z : Risch.GC.K.OC C) :
    ∃ b : Fin C.n → K[X], Risch.G5.K.InRK C (z : FF C) b := by
  let _ : Algebra (AdjoinRoot C.toPoly) (FF C) := (toFFK C).toAlgebra
  have := isFractionRing_B C
  have := isIntegrallyClosed_B C hsm
  have : IsScalarTower K[X] (AdjoinRoot C.toPoly) (FF C) := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = toFFK C (AdjoinRoot.of C.toPoly x)
    rw [toFFK, AdjoinRoot.lift_of]
  have hz : IsIntegral K[X] (z : FF C) := z.2
  obtain ⟨β, hβ⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FF C)).1
    (hz.tower_top (A := AdjoinRoot C.toPoly))
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective β
  refine ⟨fun j => (Q %ₘ C.toPoly).coeff j, ?_⟩
  rw [InRK, ← hβ]
  change toFFK C _ = _
  rw [mk_eq_modK, toFFK, AdjoinRoot.lift_mk, ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_lt C Q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← IsScalarTower.algebraMap_apply]

end Curve

end Risch.AlgC.M4
