import Risch.GC.C5c.RedBasic
import Risch.GC.R2Total

/-!
# ADR 0065 C5c-3: `redPlace` reads each place in the charts that contain it (§19.21, amended D-C5c-4)

The curve `y² = x⁴ + x + 1` over `ℚ` is accepted and has good reduction at `5`.

1. **Several places at infinity.** On the curve at infinity (`y = w/t²`) the fibre over `t = 0` is `w² − 1 = 0`: two
   places at infinity, also after reduction at `5`. Under the old D-C5c-4 a place at infinity was also read in the
   affine chart, where the lattice elements vanishing at it (such as `y − x²`, a function with `ord = 2` at one place at
   infinity) have affine zeros; that `redIdeal` is `⊤` needs Riemann–Roch on `C̄`. Amended, a place at infinity has no
   affine factors at all (`redPlace_inr_inl`).
2. **A finite place whose `x` is not `5`-integral.** Places over `x = 1/5` exist (lying over). Their affine part is
   empty (`5·x − 1` is in the lattice, vanishes there, and reduces to `−1`), and the chart at infinity is still applied
   (`x ≠ 0` there): `redPlace = factorsInf (redIdealInf …)`.
-/

namespace Adr65C5c3Tests

open CompPoly Risch.GC Risch.GC.C5 Risch.GC.C5c Risch.GC.K IsDedekindDomain Polynomial

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

/-- `y² = x⁴ + x + 1`. -/
def Cq : Curve := ⟨2, [oz [-1, -1, 0, 0, -1], 0]⟩

def good (q : ℕ) [Fact q.Prime] (C : Curve) : Bool :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc Bi mci δ => goodRedC q C B mc Bi mci δ
  | _ => false

-- accepted, with good reduction at 5
#guard good 5 Cq

-- the curve at infinity: `y = w/t²`, and over `t = 0` the fibre is `w² − 1`
#guard Cq.infExp == 2
#guard (Cq.atInf.low.getD 0 0).coeff 0 == -1 && Cq.atInf.low.getD 1 0 == 0

/-! ## 1. Places at infinity have no affine factors -/

section Inf

variable [Fact (Irreducible Cq.toPolyK)] [Fact (Irreducible (redCurve 5 Cq).toPolyK)]
  [Algebra.IsSeparable (RatFunc (Kbar 5)) (FF (redCurve 5 Cq))] (B Bi : OrderBasis ℚ)

example (w : K.InfPlace Cq) (v : HeightOneSpectrum (K.OC (redCurve 5 Cq))) :
    redPlace 5 Cq B Bi (.inr w) (.inl v) = 0 :=
  redPlace_inr_inl 5 Cq B Bi w v

end Inf

/-! ## 2. A finite place reducing to `x̄ = ∞` keeps the chart at infinity -/

section Fin

variable [Fact (Irreducible Cq.toPolyK)] [Fact (Irreducible (redCurve 5 Cq).toPolyK)]
  [Algebra.IsSeparable (RatFunc (Kbar 5)) (FF (redCurve 5 Cq))]
  {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- Places over `x = 1/5` exist. -/
example : ∃ v : HeightOneSpectrum (K.OC Cq),
    algebraMap (Polynomial ℚ) (K.OC Cq) (Polynomial.C (5 : ℚ) * X - 1) ∈ v.asIdeal := by
  set P : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.C (5 : ℚ) * X - 1}
  have hirr : Irreducible (Polynomial.C (5 : ℚ) * X - 1) := by
    apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp
  have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := K.OC Cq) P (by
    intro r hr
    rw [RingHom.mem_ker] at hr
    rw [(map_eq_zero_iff _ (K.algebraMap_OC_injective Cq)).1 hr]
    exact P.zero_mem)
  have hmem : Polynomial.C (5 : ℚ) * X - 1 ∈ Q.under (Polynomial ℚ) := by
    rw [hQP]; exact Ideal.mem_span_singleton_self _
  refine ⟨⟨Q, hQ.isPrime, fun h0 => ?_⟩, hmem⟩
  rw [h0, Ideal.under, Ideal.comap_bot_of_injective _ (K.algebraMap_OC_injective Cq)] at hQP
  exact (Ideal.span_singleton_eq_bot.not.2 hirr.ne_zero) hQP.symm

/-- At such a place, `redPlace` is exactly the chart at infinity's part. -/
example (hA : AC.checkAccept Cq B mc Bi mci δ = true) (hg : goodRedC 5 Cq B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC Cq))
    (hv : algebraMap (Polynomial ℚ) (K.OC Cq) (Polynomial.C (5 : ℚ) * X - 1) ∈ v.asIdeal) :
    redPlace 5 Cq B Bi (.inl v) = factorsInf (redCurve 5 Cq) (redIdealInf 5 Cq Bi (.inl v)) := by
  have hx : algebraMap (Polynomial ℚ) (K.OC Cq) X ∉ v.asIdeal := by
    intro hX
    have h1 : algebraMap (Polynomial ℚ) (K.OC Cq) 1 ∈ v.asIdeal := by
      have : (1 : Polynomial ℚ) = Polynomial.C (5 : ℚ) * X - (Polynomial.C (5 : ℚ) * X - 1) := by ring
      rw [this, map_sub, map_mul]
      exact sub_mem (Ideal.mul_mem_left _ _ hX) hv
    rw [map_one] at h1
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  rw [redPlace_inl_of_not_mem 5 Cq B Bi v hx, redIdeal_eq_top_of_mem 5 Cq hA hg v hv, factorsFin_top, zero_add]

end Fin

end Adr65C5c3Tests
