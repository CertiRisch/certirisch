import Risch.GC.C6c4.Place
import Risch.GC.C6c4.Value
/-!
# ADR 0065 C6c-4b L1-20 `sepRow_red_same`: rows between reduced places over the same `K`-place

Signed statement draft v1 (2026-12-18, sha256 `2e7882e2664a5e94…`; ADR 0065 §28.25), texts verbatim.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate

open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord

local notation "tp" => CPolynomial.toPoly

section Rows


variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

namespace RowSameB

theorem redMCK_eq_G (c : MaxCert K) :
    Risch.GC.C6.redMCK R c = Risch.GC.C6.redMCG (RedData.ofPrime R hR) c := by
  have hf : Risch.GC.C6.redRatK R = Risch.GC.C6.redRatG (RedData.ofPrime R hR) := rfl
  have hP : Risch.GC.C6.redPK R = Risch.GC.C6.redPG (RedData.ofPrime R hR) := by
    funext a; simp only [Risch.GC.C6.redPK, Risch.GC.C6.redPG, hf]
  have hL : Risch.GC.C6.redLK R = Risch.GC.C6.redLG (RedData.ofPrime R hR) := by
    funext l; simp only [Risch.GC.C6.redLK, Risch.GC.C6.redLG, hP]
  have hM : Risch.GC.C6.redMK R = Risch.GC.C6.redMG (RedData.ofPrime R hR) := by
    funext m; simp only [Risch.GC.C6.redMK, Risch.GC.C6.redMG, hL]
  have hM3 : Risch.GC.C6.redM3K R = Risch.GC.C6.redM3G (RedData.ofPrime R hR) := by
    funext m; simp only [Risch.GC.C6.redM3K, Risch.GC.C6.redM3G, hM]
  simp only [Risch.GC.C6.redMCK, Risch.GC.C6.redMCG, hL, hM, hM3, hP]

omit [Fact R.p.Prime] in
theorem nred_eq_zero_iff {F : Type} [Field F] [DecidableEq F] {μ : Poly F} (hm : (tp μ).Monic) (a : Poly F) :
    nred μ a = 0 ↔ tp μ ∣ tp a := by
  constructor
  · intro h
    have := congrArg CPolynomial.toPoly h
    rw [nred, Risch.GC.toPoly_mod_monic hm, CPolynomial.toPoly_zero] at this
    exact EuclideanDomain.mod_eq_zero.1 this
  · intro h
    apply CPolynomial.toPoly_injective
    rw [nred, Risch.GC.toPoly_mod_monic hm, CPolynomial.toPoly_zero]
    exact EuclideanDomain.mod_eq_zero.2 h

omit [Fact R.p.Prime] in
theorem rq_eq_zero_iff {F : Type} [Field F] [DecidableEq F] (μ a : Poly F) : rq μ a = 0 ↔ tp μ ∣ tp a := by
  show Ideal.Quotient.mk _ (CPolynomial.ringEquiv a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, CPolynomial.ringEquiv_apply, Ideal.mem_span_singleton]

omit [Fact R.p.Prime] in
theorem sord_le_of {F : Type} [Field F] [DecidableEq F] {μ : Poly F} {T o : ℕ} {s : List (Poly F)}
    (h : nred μ (lget s o) ≠ 0) : sord μ T s ≤ o := by
  by_contra hlt
  rw [Nat.not_le] at hlt
  exact h ((Risch.GC.K.sord_spec μ T s).1 o hlt)

end RowSameB

/-- **L1-20 `sepRow_red_same`** (item 11). Two reduced places over the **same** `K`-place `w`, at distinct factors
`μa ≠ μb` of `μ̄`: `μa(resgen)` (coordinates through `mc0`) passes. Proof: `polyAt_value_series` at `g = liftPZ μa`
over `K`, reduced by L1-17 and `polyAtCoords_red`: the numerator's coefficient at `o` is `≡ μa·d̄_o`, which is `0`
mod `μa` and a unit mod `μb` (`μa` coprime to `μb`, `d̄_o` a unit by `PlaceBez`). -/
theorem sepRow_red_same [CharZero K] (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc)
    (π : Poly K) (w : PlaceWK K W) (hw' : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)}
    {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hB0 : Risch.GC.C6.redBK R B = some B0) (hmc0 : Risch.GC.C6.redMCK R mc = some mc0) (hw : intPlace R w = true)
    (μa μb πj : Poly (ZMod R.p)) (ha : ModRed (RedData.ofPrime R hR) w.μ μa)
    (hb : ModRed (RedData.ofPrime R hR) w.μ μb) (hairr : Irreducible (tp μa)) (hbirr : Irreducible (tp μb))
    (hab : μa ≠ μb) (hbez : PlaceBez R C B w) :
    sepRowK C0 B0 (redPlaceAt R w μa πj) (redPlaceAt R w μb πj)
      (Risch.AlgC.M2.polyAtCoords C.n mc0 μa (w.resgen.map (redP0 R))) = true := by
  classical
  set q := RedData.ofPrime R hR with hq
  set T := max (w.M + 1) (w.ys.length + 1) with hT
  have pc := Risch.GC.K.placeCheck_of hw'
  have hwI := List.all_eq_true.1 hw
  have hres : IL q w.resgen := fun x hx => (intP_iff R hR x).1 (hwI x (by simp [hx]))
  have hresmap : w.resgen.map (redP0 R) = rcL q w.resgen :=
    List.map_congr_left fun x hx => redP0_eq R hR (hres x hx)
  have hmcI : Risch.GC.C6.IMC q mc :=
    Risch.GC.C6.IMC_of_redMCG q (by rw [← RowSameB.redMCK_eq_G R hR, hmc0]; rfl)
  have hmc0' : mc0 = rcMC q mc := by
    have h := hmc0
    rw [RowSameB.redMCK_eq_G R hR, Risch.GC.C6.redMC_eq q hmcI] at h
    exact (Option.some.inj h).symm
  have hμa1 : μa.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact ha.kmonic
  obtain ⟨hgI, hgrc, hgdeg⟩ := liftPZ_spec R hR μa hμa1
  have hpa := polyAt_value_series S hmax hw' (liftPZ R μa)
  obtain ⟨huI, hu⟩ := polyAtCoords_red C.n hmcI hgI (by rw [hgrc]; exact hgdeg.symm) hres
  rw [hgrc, ← hmc0', ← hresmap] at hu
  set u := Risch.AlgC.M2.polyAtCoords C.n mc (liftPZ R μa) w.resgen with hudef
  set v := Risch.AlgC.M2.polyAtCoords C.n mc0 μa (w.resgen.map (redP0 R)) with hvdef
  have hA := SRp_elemSeries R hR C B hC0 hB0 w hw μa πj ha T u v huI hu
  have hB := SRp_elemSeries R hR C B hC0 hB0 w hw μb πj hb T u v huI hu
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  have hbD : BezAt q w.μ T (w.elemSeries C B T u).2 := by
    rw [elemSeries_snd C B w T u w.unif]; exact (bezR_iff R hR _ _ _).1 hbez.1
  have hka : 0 < (tp μa).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hairr)
  have hkb : 0 < (tp μb).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hbirr)
  have hoa := sord_red_eq ha hka T hA.2 hbD
  have hob := sord_red_eq hb hkb T hB.2 hbD
  have ho1 : o + 1 < w.ys.length := by
    have h := pc.unif.1
    rw [elemSeries_snd C B w T w.unif u] at h
    exact h
  have hoT : o < T := by omega
  -- the reduced numerator's coefficient at `o` is `μa·d̄_o`
  have hcong : ∀ (μk : Poly (ZMod R.p)) (hm : ModRed q w.μ μk) (Nk Dk : List (Poly (ZMod R.p))),
      SRp q μk (w.elemSeries C B T u).1 Nk → SRp q μk (w.elemSeries C B T u).2 Dk →
      rq μk (lget Nk o) = rq μk μa * rq μk (lget Dk o) := by
    intro μk hm Nk Dk hN hD
    have hn := (hN o).1
    have hd := (hD o).1
    have hmem : lget (w.elemSeries C B T u).1 o - liftPZ R μa * lget (w.elemSeries C B T u).2 o ∈ PI q :=
      (PI q).sub_mem hn ((PI q).mul_mem hgI hd)
    have h0 := nred_zero_red hm (b := lget Nk o - μa * lget Dk o) hmem (by
      rw [Risch.GC.C6.rc_sub q hn ((PI q).mul_mem hgI hd), Risch.GC.C6.rc_mul q hgI hd, hgrc, map_sub, map_sub,
        map_mul, map_mul, (hN o).2, (hD o).2]) hpa.2
    have h1 := rq_nred hm.kmonic (lget Nk o - μa * lget Dk o)
    rw [h0, map_zero, map_sub, map_mul] at h1
    exact (sub_eq_zero.1 h1.symm)
  have hN : (redPlaceAt R w μa πj).ys.length = w.ys.length := List.length_map _
  unfold sepRowK
  rw [show (redPlaceAt R w μa πj).M = w.M from rfl, show (redPlaceAt R w μb πj).M = w.M from rfl,
    show (redPlaceAt R w μa πj).ys = w.ys.map (redP0 R) from rfl,
    show (redPlaceAt R w μb πj).ys = w.ys.map (redP0 R) from rfl,
    show (redPlaceAt R w μa πj).μ = μa from rfl, show (redPlaceAt R w μb πj).μ = μb from rfl, List.length_map]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, gt_iff_lt]
  rw [← hT, hoa, hob]
  refine ⟨⟨⟨by omega, ?_⟩, by omega⟩, ?_⟩
  · -- order `> o` at `μa`
    have hle : o ≤ sord μa T ((redPlaceAt R w μa πj).elemSeries C0 B0 T v).1 :=
      hpa.1.trans (sord_le_red ha T hA.1)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hz : nred μa (lget ((redPlaceAt R w μa πj).elemSeries C0 B0 T v).1 o) = 0 := by
      rw [RowSameB.nred_eq_zero_iff ha.kmonic, ← RowSameB.rq_eq_zero_iff,
        hcong μa ha _ _ hA.1 hA.2, (RowSameB.rq_eq_zero_iff μa μa).2 dvd_rfl, zero_mul]
    exact (Risch.GC.K.sord_spec μa T ((redPlaceAt R w μa πj).elemSeries C0 B0 T v).1).2 (by omega) (by rw [← heq]; exact hz)
  · -- order `= o` at `μb`
    have hle : o ≤ sord μb T ((redPlaceAt R w μb πj).elemSeries C0 B0 T v).1 :=
      hpa.1.trans (sord_le_red hb T hB.1)
    refine le_antisymm (RowSameB.sord_le_of fun hz => ?_) hle
    rw [RowSameB.nred_eq_zero_iff hb.kmonic, ← RowSameB.rq_eq_zero_iff, hcong μb hb _ _ hB.1 hB.2,
      ← map_mul, RowSameB.rq_eq_zero_iff, CPolynomial.toPoly_mul] at hz
    rcases hbirr.prime.dvd_or_dvd hz with h | h
    · have hass := hbirr.associated_of_dvd hairr h
      have hka' : (tp μa).Monic := ha.kmonic
      exact hab (CPolynomial.toPoly_injective (Polynomial.eq_of_monic_of_associated hka' hb.kmonic hass.symm))
    · have hdo := (Risch.GC.K.sord_spec μb T ((redPlaceAt R w μb πj).elemSeries C0 B0 T v).2).2 (by omega)
      rw [hob] at hdo
      exact hdo ((RowSameB.nred_eq_zero_iff hb.kmonic _).2 h)


end Rows

end Risch.GC.C6c.Gate
