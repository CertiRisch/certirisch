import Risch.JacK.Cp.TinyAbel
import Risch.Jac.Disc.TinyAbel

/-!
# ADR 0027 K1b: base change of the library's `ℤ_p` discs to `ℂ_p`

A disc datum over `ℤ_p` (`Risch.Jac.Padic.Disc`, the rational pair, Weierstrass and `∞` discs)
mapped along `ℚ_p → ℂ_p` (`jq`, isometric) and `ℤ_p → 𝒪` (`κ`) keeps its hypotheses
(`Disc.ofZp_hyp`), and its `λ` and residue terms map (`Disc.ofZp_lam`, `Disc.ofZp_res`). So the
`ℚ_p` discs and the conjugate-pair discs (over `𝒪`) enter one `Cp.tiny_abel`.
-/

open Polynomial

namespace Risch.JacK.Cp

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ℚ_p → ℂ_p`. -/
noncomputable abbrev jq : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]

lemma norm_jq (x : ℚ_[p]) : ‖jq x‖ = ‖x‖ := PadicComplex.norm_extends' p x

lemma continuous_jq : Continuous (jq (p := p)) :=
  (AddMonoidHomClass.isometry_of_norm (jq (p := p)) norm_jq).continuous

/-- `ℤ_p → 𝒪`. -/
noncomputable def κ : ℤ_[p] →+* OCp p :=
  (jq.comp PadicInt.Coe.ringHom).codRestrict (OC p) fun x => by
    show ‖jq (x : ℚ_[p])‖ ≤ 1
    rw [norm_jq, PadicInt.norm_coe]; exact x.2

lemma ι_κ (x : ℤ_[p]) : ι (κ x) = jq (x : ℚ_[p]) := rfl

lemma resP_map {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {W : R[X]} (hW : W.Monic) (Q : R[X]) :
    Risch.Jac.Padic.resP (W.map φ) (Q.map φ) = φ (Risch.Jac.Padic.resP W Q) := by
  rw [Risch.Jac.Padic.resP_def, Risch.Jac.Padic.resP_def, ← map_modByMonic φ hW, coeff_map,
    hW.natDegree_map]

lemma ps_map (Q : ℤ_[p][X]) : ps (Q.map κ) = (Risch.Jac.Padic.ps Q).map jq := by
  ext n
  rw [coeff_ps, PowerSeries.coeff_map, Risch.Jac.Padic.coeff_ps, coeff_map]; rfl

lemma Integral.map {A : PowerSeries ℚ_[p]} (h : Risch.Jac.Padic.Integral A) :
    Integral (A.map jq) := fun n => by
  rw [PowerSeries.coeff_map, norm_jq]; exact h n

lemma derivative_map (A : PowerSeries ℚ_[p]) :
    PowerSeries.derivative (A.map jq) = (PowerSeries.derivative A).map jq := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul, map_add, map_natCast,
    map_one]

lemma Dist.map {W : ℤ_[p][X]} (h : Risch.Jac.Padic.Dist W) : Dist (W.map κ) := by
  refine ⟨h.1.map κ, ?_⟩
  have h2 := h.2
  rw [Ideal.mem_map_C_iff] at h2 ⊢
  intro n
  rw [h.1.natDegree_map, show (W.map κ - X ^ W.natDegree) = (W - X ^ W.natDegree).map κ by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X], coeff_map]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h2 n)
  rw [← hc, map_mul, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

lemma res_map {W : ℤ_[p][X]} (hW : Risch.Jac.Padic.Dist W) {A : PowerSeries ℚ_[p]}
    (hA : Risch.Jac.Padic.Growth A) :
    res (W.map κ) (A.map jq) = jq (Risch.Jac.Padic.res W A) := by
  rw [res, Risch.Jac.Padic.res, (Risch.Jac.Padic.summable_term hW hA).map_tsum jq continuous_jq]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_map, map_mul, cf, Risch.Jac.Padic.cf, ← ι_κ, ← resP_map κ hW.1,
    Polynomial.map_pow, map_X]

/-- A library disc (over `ℤ_p`), mapped to `ℂ_p`. -/
noncomputable def Disc.ofZp (δ : Risch.Jac.Padic.Disc p) : Disc p :=
  ⟨δ.ω.map jq, δ.F.map jq, δ.Z.map κ, δ.D.map κ, δ.u.map jq, δ.uinv.map jq, δ.B.map jq⟩

lemma Disc.ofZp_hyp {δ : Risch.Jac.Padic.Disc p} (h : δ.Hyp) : (Disc.ofZp δ).Hyp := by
  refine ⟨Integral.map h.ω_int, ?_, Dist.map h.Z_dist, Dist.map h.D_dist, Integral.map h.u_int,
    Integral.map h.uinv_int, ?_, Integral.map h.B_int, ?_⟩
  · show PowerSeries.derivative (δ.F.map jq) = δ.ω.map jq
    rw [derivative_map, h.F_deriv]
  · show δ.u.map jq * δ.uinv.map jq = 1
    rw [← map_mul, h.u_mul, map_one]
  · show δ.u.map jq * ps (δ.Z.map κ) = ps (δ.D.map κ) + (p : ℂ_[p]) • δ.B.map jq
    rw [ps_map, ps_map, ← map_mul, h.spec, map_add, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, map_natCast]

/-- `λ` maps. -/
lemma Disc.ofZp_lam {δ : Risch.Jac.Padic.Disc p} (h : δ.Hyp) :
    (Disc.ofZp δ).lam = jq δ.lam := by
  have hF := h.F_growth
  show res (δ.Z.map κ) (δ.F.map jq * ps (derivative (δ.Z.map κ))) -
      res (δ.D.map κ) (δ.F.map jq * ps (derivative (δ.D.map κ))) = _
  rw [Polynomial.derivative_map, Polynomial.derivative_map, ps_map, ps_map, ← map_mul, ← map_mul,
    res_map h.Z_dist (hF.mul_integral (Risch.Jac.Padic.integral_ps _)),
    res_map h.D_dist (hF.mul_integral (Risch.Jac.Padic.integral_ps _)), Risch.Jac.Padic.Disc.lam,
    map_sub]

/-- The residue-theorem terms map. -/
lemma Disc.ofZp_res {δ : Risch.Jac.Padic.Disc p} (h : δ.Hyp) (j : ℕ) :
    res ((Disc.ofZp δ).D ^ j) ((Disc.ofZp δ).ω * (Disc.ofZp δ).B ^ j) =
      jq (Risch.Jac.Padic.res (δ.D ^ j) (δ.ω * δ.B ^ j)) := by
  show res ((δ.D.map κ) ^ j) (δ.ω.map jq * (δ.B.map jq) ^ j) = _
  rw [← Polynomial.map_pow, ← map_pow, ← map_mul,
    res_map (h.D_dist.pow j) (h.ω_int.mul (h.B_int.pow j)).growth]

end Risch.JacK.Cp
