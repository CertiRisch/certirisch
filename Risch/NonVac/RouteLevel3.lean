import Risch.NonVac.RouteLevel
import Risch.Route.Run3

/-!
# ADR 0030 amendment S7d, stage N1: the route-level form of W8d on ADR 0024's normalized routes

Signed off 2026-11-15 (ADR 0030 amendment S7d, draft v2, Appendix S7d-A; statements verbatim apart
from the namespace). Every verdict of `routeExpr3`'s normalized Hyp/HypB/HypK routes comes with an
accepted model certificate: the canonical one (`canonCert e`, on `e` itself, radicand `a = g²·P`).
The source check transfers by ADR 0024's W2′ (`checkSrcH_norm`); the regularity of `ℚ(x)(log a)`
needs `a′ ≠ 0` (`D_ne_zero_norm`, from H1 at `K = ℚ`).
-/

namespace Risch.NonVac

open Risch Risch.Build Risch.Route Risch.Hyp Risch.HypK Risch.G0 Polynomial

/-- **The radicand is not a constant (stage S1).** On a normalized problem whose curve checks,
`a = g²·P` has `a′ ≠ 0`. *Plan:* if `a′ = 0` then `a = q ∈ ℚ` (`IsRegularTower.base`), `q ≠ 0`
(`radNorm_spec`). Write `g = u/v`, `u`, `v` coprime polynomials: `u²·P = q·v²`. An irreducible
`π ∣ P` (one exists: `deg P ≥ 3`) divides `v`, so `π ∤ u` and `π² ∣ P`, against `P` squarefree
(H1 at `K = ℚ`, `checkCurve_irreducible`). Elementary, over `ℚ` (review L-2). -/
theorem D_ne_zero_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    {s : HypStored} {c : HypCert} (hc : checkCurve (nq.q.toHyp s) c = true) :
    Tower.base.D p.a ≠ 0 := by
  intro h0
  obtain ⟨-, -, r, hr, -, hq'⟩ := normXY_spec hq
  obtain ⟨ha, -, hgP, hpoly, -⟩ := radNorm_spec hr
  obtain ⟨q, hqa⟩ := IsRegularTower.base p.a h0
  have hP : (nq.q.toHyp s).P = r.P := by rw [hq']; rfl
  have hsep := checkCurve_separable hc ℚ
  rw [hP, Algebra.algebraMap_self, Polynomial.map_id] at hsep
  set Pn := numQ r.P with hPn
  have hsq : Squarefree Pn := hsep.1.squarefree
  have hq0 : (q : ℚ) ≠ 0 := by rintro rfl; exact ha (by rw [hqa]; simp)
  -- `g²·P = q` in `ℚ(x)`, as polynomials: `N²·P = q·D²`
  set G := toR0 r.g with hG
  have e1 : G ^ 2 * algebraMap ℚ[X] (RatFunc ℚ) Pn = algebraMap ℚ[X] (RatFunc ℚ) (C q) := by
    have := congrArg toR0 hgP
    rw [map_mul, map_pow, toRF_of_isPoly hpoly, hqa, map_ratCast] at this
    rw [this, RatFunc.algebraMap_C]
    exact (map_ratCast (RatFunc.C (K := ℚ)) q).symm
  have hD : G.denom ≠ 0 := RatFunc.denom_ne_zero G
  have hDm : algebraMap ℚ[X] (RatFunc ℚ) G.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hD
  have e2 : G.num ^ 2 * Pn = C q * G.denom ^ 2 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [← RatFunc.num_div_denom G] at e1
    simp only [map_mul, map_pow]
    field_simp at e1
    linear_combination e1
  -- an irreducible factor of `P`
  have hPn0 : Pn ≠ 0 := by rintro h; rw [h] at hsep; simp at hsep
  have hPnu : ¬ IsUnit Pn := fun h => by
    have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨π, hπ, hπP⟩ := WfDvdMonoid.exists_irreducible_factor hPnu hPn0
  have hpr := hπ.prime
  have h1 : π ∣ C q * G.denom ^ 2 := e2 ▸ dvd_mul_of_dvd_right hπP _
  have h2 : π ∣ G.denom ^ 2 := by
    rcases hpr.dvd_or_dvd h1 with h | h
    · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _ hq0))) hπ.not_isUnit
    · exact h
  have h3 : π ∣ G.denom := hpr.dvd_of_dvd_pow h2
  have hcop : IsCoprime G.num π := (RatFunc.isCoprime_num_denom G).of_isCoprime_of_dvd_right h3
  have h4 : π ^ 2 ∣ G.num ^ 2 * Pn := by rw [e2]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h3 2) _
  have h5 : π ^ 2 ∣ Pn := (hcop.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left h4
  exact hπ.not_isUnit (hsq π (by rw [← pow_two]; exact h5))

/-- **The canonical certificate is accepted on the normalized routes' class (stage S1).** -/
theorem canon_accepts_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) {c : HypCert}
    (hc : checkCurve (nq.q.toHyp s) c = true) (hs : checkSrcH (nq.q.toHyp s) = true) :
    modelCheck e (canonCert e) = true := by
  obtain ⟨hk, hn, r, hr, hg, -⟩ := normXY_spec hq
  obtain ⟨ha, -, -, -, -⟩ := radNorm_spec hr
  exact canon_accepts_of hp hk hn ha (D_ne_zero_norm hq hc) ⟨s.A, s.B / nq.g⟩
    ((checkSrcH_norm hq s).symm.trans hs)

/-- **S7d-a (W8d on the normalized Hyp route, route-level).** A verdict of ADR 0024's run on its
normalized `hyp` route comes with an accepted model certificate (so `routed3_no_flip_of_check`
applies: no flip on that input). Existential, as S7a–c. -/
theorem routed3_check_of_hyp {pr : Producers} {pr2 : Producers2} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {nq : NormProblem} {hq : normXY p = some nq} {s : HypStored}
    {r : HypResult (nq.q.toHyp s)} (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r) {b : Bool}
    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true := by
  rw [hr] at hv
  obtain ⟨c, hc, hs⟩ := hyp_checks_of_verdict r (by rcases r with _ | _ | _ <;> simp_all [Routed3.verdict])
  exact ⟨canonCert e, canon_accepts_norm hp hq s hc hs⟩

/-- **S7d-b (W8d on the normalized HypB route).** -/
theorem routed3_check_of_hypB {pr : Producers} {pr2 : Producers2} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {nq : NormProblem} {hq : normXY p = some nq} {s : HypStored}
    {r : HypBResult (nq.q.toHyp s)} (hr : routeExpr3 pr pr2 e = .hypB p hp nq hq s r) {b : Bool}
    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true := by
  rw [hr] at hv
  suffices ∃ c, checkCurve (nq.q.toHyp s) c = true ∧ checkSrcH (nq.q.toHyp s) = true by
    obtain ⟨c, hc, hs⟩ := this
    exact ⟨canonCert e, canon_accepts_norm hp hq s hc hs⟩
  rcases r with r' | ⟨c, h1⟩ | ⟨c, c₂, h1, -⟩ | _
  · exact hyp_checks_of_verdict r' (by rcases r' with _ | _ | _ <;> simp_all [Routed3.verdict])
  · simp only [Bool.and_eq_true] at h1; exact ⟨c.toCert, h1.1.1, h1.1.2⟩
  · simp only [Bool.and_eq_true] at h1; exact ⟨c.toCert, h1.1.1, h1.1.2⟩
  · simp [Routed3.verdict] at hv

/-- **S7d-c (W8d on the normalized HypK route).** -/
theorem routed3_check_of_hypK {pr : Producers} {pr2 : Producers2} {e : Expr} {p : XYProblem}
    {hp : toXY e = some p} {nq : NormProblem} {hq : normXY p = some nq} {s : HypStored}
    {o : HypKOffer} {r : HypKResult (QF o.d) (nq.q.toHyp s)}
    (hr : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r) {b : Bool}
    (hv : (routeExpr3 pr pr2 e).verdict = some b) : ∃ c : MCert, modelCheck e c = true := by
  rw [hr] at hv
  rcases r with _ | ⟨c, h1⟩ | _
  · simp [Routed3.verdict] at hv
  · simp only [Bool.and_eq_true] at h1
    exact ⟨canonCert e, canon_accepts_norm hp hq s h1.1.1 h1.1.2⟩
  · simp [Routed3.verdict] at hv

end Risch.NonVac
