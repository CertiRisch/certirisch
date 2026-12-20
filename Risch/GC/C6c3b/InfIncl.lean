import Risch.GC.C6c3b.InfHensel

/-!
# ADR 0065 C6c-3b D3b: the inclusion with two bases (the power trick on true series)

`incl_two`: a lattice element `z_u` (integral coordinates `u` in a basis `Bl`) in the place `P` of a checked witness
`w` reduces, in the reduced basis, into the place `Q` of the reduced witness `w̄` (`RedWit`). The witness may have
been checked against **any** basis: nothing reads `Bl`'s denominators against `w`'s truncation. This is the gap G2 of
the C6c-3b design (at infinity `redIdealInfK` reads `Bi`, the witnesses were checked against `Bs`).

**Proof.** By `exists_intY` the `y`-series is `Y ∈ O⟦t⟧` on both sides, so `σ(z_u)·ρ(D)` and `σ₀(z̄)·ρ₀(D̄)` are
the two images of one `G ∈ O⟦t⟧` (`D` the common denominator, `sigma_zOC_mul`). Take `k = ord ρ₀(D̄) + 1` and the
power `z_u^k = z_{u_k}` (`cpowL`): `t^k ∣ σ(z_u)^k`, so `t^k ∣ G` (`O ⊆ K(θ)`), so `t^k ∣ σ₀(z̄)^k·ρ₀(D̄)`; the
coefficient at `ord ρ₀(D̄)` gives `σ₀(z̄)(0)^k = 0`, so `z̄ ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial
open Risch.GC.C6 (RedData PI rc rcL IL rcC rcB rcMC IC IB IMC)
open Risch.GC.C6c.Gate (ModRed)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## The numerator list reduces -/

section NumRed

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma numPolyL_mem {B : OrderBasis K} (hB : IB q B) (n : ℕ) {u : List (Poly K)} (hu : IL q u) :
    IL q (numPolyL B n u) := by
  have hf : ∀ j ∈ List.range n, IL q (lscale (lget u j * denExcept B n j) (B.num.getD j [])) :=
    fun j _ => Risch.GC.C6.lscale_mem q ((PI q).mul_mem (Risch.GC.C6.lget_mem q hu j)
      (Risch.GC.C6.denExcept_mem q hB n j)) (Risch.GC.C6.IL_getD q hB.1 j)
  exact Risch.GC.C6.foldl_ladd_mem q (List.range n) _ hf [] (fun x hx => by simp at hx)

lemma numPolyL_rc {B : OrderBasis K} (hB : IB q B) (n : ℕ) {u : List (Poly K)} (hu : IL q u) :
    numPolyL (rcB q B) n (rcL q u) = rcL q (numPolyL B n u) := by
  have hf : ∀ j ∈ List.range n, IL q (lscale (lget u j * denExcept B n j) (B.num.getD j [])) :=
    fun j _ => Risch.GC.C6.lscale_mem q ((PI q).mul_mem (Risch.GC.C6.lget_mem q hu j)
      (Risch.GC.C6.denExcept_mem q hB n j)) (Risch.GC.C6.IL_getD q hB.1 j)
  have hfun : (fun acc j => ladd acc (lscale (lget (rcL q u) j * denExcept (rcB q B) n j) ((rcB q B).num.getD j [])))
      = (fun acc j => ladd acc (rcL q (lscale (lget u j * denExcept B n j) (B.num.getD j [])))) := by
    funext acc j
    rw [Risch.GC.C6.lget_rcL, Risch.GC.C6.denExcept_rc q hB, show (rcB q B).num = Risch.GC.C6.rcM q B.num from rfl,
      Risch.GC.C6.getD_rcM, ← Risch.GC.C6.rc_mul q (Risch.GC.C6.lget_mem q hu j) (Risch.GC.C6.denExcept_mem q hB n j),
      Risch.GC.C6.lscale_rcL q ((PI q).mul_mem (Risch.GC.C6.lget_mem q hu j)
        (Risch.GC.C6.denExcept_mem q hB n j)) (Risch.GC.C6.IL_getD q hB.1 j)]
  unfold numPolyL
  rw [hfun, show ([] : List (Poly Fk)) = rcL q [] from rfl]
  exact Risch.GC.C6.foldl_ladd_rc q (List.range n) _ hf [] (fun x hx => by simp at hx)

end NumRed

/-! ## Generic facts -/

section Gen

variable {F : Type} [Field F] [DecidableEq F] {W' : Type} [Inhabited W'] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

lemma denAll_ne {B : OrderBasis F} {mc : MaxCert F} (hmax : Risch.GC.K.BasisFacts D B mc) :
    tp (denExcept B D.n D.n) ≠ 0 := by
  rw [Risch.GC.K.toPoly_denAll]
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨k, hk, hk0⟩ := List.mem_map.1 h0
  exact hmax.order.den_ne k (List.mem_range.1 hk) (CPolynomial.toPoly_injective (by rw [hk0, CPolynomial.toPoly_zero]))

lemma rhoW_ne_zero {w : Risch.GC.K.PlaceWK F W'} [Fact (Irreducible (tp w.μ))]
    {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε)
    {a : F[X]} (ha : a ≠ 0) : Risch.GC.K.rhoW w a ≠ 0 := by
  intro h0
  have h1 := Risch.GC.K.eps_algebraMap hε a
  rw [h0, map_zero] at h1
  have h2 : algebraMap F[X] (FF D) a = 0 := (map_eq_zero_iff ε ε.injective).1 h1
  exact ha (Risch.GC.K.algebraMap_injective D (h2.trans (map_zero _).symm))

/-- A nonzero power series has a first nonzero coefficient. -/
lemma exists_first_ne {E : Type} [Field E] {φ : PowerSeries E} (h : φ ≠ 0) :
    ∃ o, PowerSeries.coeff o φ ≠ 0 ∧ ∀ j < o, PowerSeries.coeff j φ = 0 := by
  classical
  have hex : ∃ o, PowerSeries.coeff o φ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h (PowerSeries.ext fun n => by rw [hno n, map_zero])
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this⟩

end Gen

/-! ## The inclusion -/

section Incl

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] {q : RedData K Fk}
  {W W' : Type} [Inhabited W] [Inhabited W']

/-- **D3b `incl_two`. The inclusion with two bases.** `w` checked against any basis `Bw` of an integral curve `D`,
`w̄` its reduction (`RedWit`); `z_u` a lattice element of another basis `Bl` (integral, reducing to a basis of the
reduced curve) in the place of `w`. Then the reduced element is in the place of `w̄`. -/
theorem incl_two [PerfectField K] (S : IrrCertSystem K W) {D : Curve K} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF D)] (hD : IC q D) {Bw : OrderBasis K} {π : Poly K}
    {w : Risch.GC.K.PlaceWK K W} (hw : Risch.GC.K.checkPlaceK S D Bw π w = true)
    {wb : Risch.GC.K.PlaceWK Fk W'} (h : RedWit q w wb) [Fact (Irreducible (tp wb.μ))]
    {D0 : Curve Fk} [Fact (Irreducible D0.toPolyK)] [Algebra.IsSeparable (RatFunc Fk) (FF D0)] (hD0 : D0 = rcC q D)
    {Bl : OrderBasis K} {ml : MaxCert K} (hmax : Risch.GC.K.BasisFacts D Bl ml) (hBl : IB q Bl)
    (hml : Risch.GC.C6.I3 q ml.m) (hmax0 : Risch.GC.K.BasisFacts D0 (rcB q Bl) (rcMC q ml))
    {P : Ideal (Risch.GC.K.OC D)} (hP : Risch.GC.K.PlaceIs D w P)
    {Q : Ideal (Risch.GC.K.OC D0)} (hQ : Risch.GC.K.PlaceIs D0 wb Q)
    (u : List (Poly K)) (hu : IL q u) (hmem : Risch.GC.K.zOC hmax u ∈ P) :
    Risch.GC.K.zOC hmax0 (rcL q u) ∈ Q := by
  subst hD0
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ (Risch.GC.K.placeCheck_of hw).μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hP
  obtain ⟨ε0, hε0, hv0⟩ := hQ
  obtain ⟨Y, hYK, hYF⟩ := exists_intY h S hD hw hε hε0
  set ιO := (Oμ q w.μ).subtype
  have hιO : Function.Injective ιO := Subtype.val_injective
  have hn : (rcC q D).n = D.n := rfl
  -- the element identity on both sides, through one `G ∈ O⟦t⟧`
  let G : List (Poly K) → PowerSeries (Oμ q w.μ) := fun u' => ∑ i ∈ Finset.range D.n,
    rhoS (xO q w) (liftS q (lget (numPolyL Bl D.n u') i)) * Y ^ i
  have hGK : ∀ u', IL q u' → Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u') *
      Risch.GC.K.rhoW w (tp (denExcept Bl D.n D.n)) = PowerSeries.map ιO (G u') := by
    intro u' hu'
    rw [Risch.GC.K.sigma_zOC_mul hε hmax u', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hYK, ← rhoW_eq_sub h (Risch.GC.C6.lget_mem q (numPolyL_mem q hBl D.n hu') i)]
  have hGF : ∀ u', IL q u' → Risch.GC.K.sigmaW hε0 (Risch.GC.K.zOC hmax0 (rcL q u')) *
      Risch.GC.K.rhoW wb (tp (rc q (denExcept Bl D.n D.n))) = PowerSeries.map (redO h.mod) (G u') := by
    intro u' hu'
    have e := Risch.GC.K.sigma_zOC_mul hε0 hmax0 (rcL q u')
    rw [hn, Risch.GC.C6.denExcept_rc q hBl, numPolyL_rc q hBl D.n hu'] at e
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hYF, Risch.GC.C6.lget_rcL,
      ← rhoW_eq_red h (Risch.GC.C6.lget_mem q (numPolyL_mem q hBl D.n hu') i)]
  -- the order of the reduced denominator
  have hd0 : Risch.GC.K.rhoW wb (tp (rc q (denExcept Bl D.n D.n))) ≠ 0 := by
    refine rhoW_ne_zero hε0 ?_
    have := denAll_ne hmax0
    rwa [hn, Risch.GC.C6.denExcept_rc q hBl] at this
  obtain ⟨o, ho, hbelow⟩ := exists_first_ne hd0
  -- the power `z_u^{o+1}`
  set uk := cpowL ml D.n u o
  have huk : IL q uk := cpowL_mem q hml D.n hu o
  have hzk : Risch.GC.K.zOC hmax uk = Risch.GC.K.zOC hmax u ^ (o + 1) := zOC_cpowL hmax u o
  have hzk0 : Risch.GC.K.zOC hmax0 (rcL q uk) = Risch.GC.K.zOC hmax0 (rcL q u) ^ (o + 1) := by
    rw [← cpowL_rc q hml D.n hu o]
    exact zOC_cpowL hmax0 (rcL q u) o
  -- over `K`: `t ∣ σ(z_u)`, so `t^{o+1} ∣ G`
  have h1 : PowerSeries.X ∣ Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u) := by
    have := (X_pow_dvd_of_mem_pow hε hv (Risch.GC.K.zOC hmax u) 1).1 (by rw [pow_one]; exact hmem)
    rwa [pow_one] at this
  have hG : PowerSeries.X ^ (o + 1) ∣ G uk := by
    refine X_pow_dvd_of_map hιO ?_
    rw [← hGK uk huk, hzk, map_pow]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 _) _
  -- over `Fk[z]/μ̄`: the coefficient at `o`
  have hGF' := X_pow_dvd_map (redO h.mod) hG
  rw [← hGF uk huk, hzk0, map_pow] at hGF'
  have hco := Risch.GC.K.constantCoeff_mul_coeff (rfl : (Risch.GC.K.sigmaW hε0 (Risch.GC.K.zOC hmax0 (rcL q u)) ^ (o + 1)) *
    Risch.GC.K.rhoW wb (tp (rc q (denExcept Bl D.n D.n))) = _) hbelow
  rw [PowerSeries.X_pow_dvd_iff.1 hGF' o (Nat.lt_succ_self o)] at hco
  have hc0 : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε0 (Risch.GC.K.zOC hmax0 (rcL q u))) = 0 := by
    have := (mul_eq_zero.1 hco).resolve_right ho
    rw [map_pow] at this
    exact pow_eq_zero_iff (Nat.succ_ne_zero o) |>.1 this
  have h2 := (X_pow_dvd_of_mem_pow hε0 hv0 (Risch.GC.K.zOC hmax0 (rcL q u)) 1).2
    (by rw [pow_one]; exact PowerSeries.X_dvd_iff.2 hc0)
  rwa [pow_one] at h2

end Incl

end Risch.GC.C6c3b
