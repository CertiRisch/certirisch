import Risch.AlgC.M4.LocalDVR
import Risch.AlgC.M4.ReducedTube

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

theorem ker_red_le (h𝔐 : 𝔐.IsMaximal) : RingHom.ker D.red ≤ 𝔐 := by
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
  Ideal.IsMaximal.map_of_surjective_of_ker_le D.red_surjective (D.ker_red_le h𝔐)

/-- The generator `q` of `𝔐` mod `m`. -/
noncomputable def q : (AdjoinRoot D.m)[X] := Submodule.IsPrincipal.generator (𝔐.map D.red)

theorem mem_iff (g : K[X][X]) : g ∈ 𝔐 ↔ D.q ∣ D.red g := by
  rw [q, ← Ideal.mem_span_singleton, Ideal.span_singleton_generator]
  constructor
  · exact Ideal.mem_map_of_mem _
  · intro hg
    obtain ⟨g', hg', he⟩ := (Ideal.mem_map_iff_of_surjective _ D.red_surjective).1 hg
    have : g - g' ∈ 𝔐 := D.ker_red_le h𝔐 (by rw [RingHom.mem_ker, map_sub, he, sub_self])
    simpa using 𝔐.add_mem this hg'

theorem q_irreducible (hF : ∃ F ∈ 𝔐, F.Monic) : Irreducible (D.q) := by
  haveI := D.map_isMaximal h𝔐
  have hne : 𝔐.map D.red ≠ ⊥ := by
    obtain ⟨F, hF𝔐, hFm⟩ := hF
    intro h
    have : D.red F ∈ 𝔐.map D.red := Ideal.mem_map_of_mem _ hF𝔐
    rw [h, Ideal.mem_bot] at this
    exact (hFm.map (AdjoinRoot.mk D.m)).ne_zero this
  exact (Submodule.IsPrincipal.prime_generator_of_isPrime _ hne).irreducible

/-- Every `g ∈ 𝔐` is `q̃·h + m·r`. -/
theorem decomp (qt : K[X][X]) (hqt : D.red qt = D.q) (g : K[X][X]) (hg : g ∈ 𝔐) :
    ∃ h r : K[X][X], g = qt * h + Polynomial.C D.m * r := by
  obtain ⟨hb, hhb⟩ := (D.mem_iff h𝔐 g).1 hg
  obtain ⟨h, rfl⟩ := D.red_surjective hb
  obtain ⟨r, hr⟩ := D.dvd_of_red_eq_zero (g - qt * h) (by rw [map_sub, map_mul, hqt, hhb, sub_self])
  exact ⟨h, r, by rw [← hr]; ring⟩

end MaxData

end Risch.AlgC.M4
