import Risch.GC.C6.C5c5.NonWeierBC
import Risch.GC.R2RefuseSound
import Risch.AlgC.M2.RB.BCK

/-!
# ADR 0065 C6-7de-E1: L8-C for base points in any extension `K′ ⊇ K` (`exists_nonWeierCK`; §25, signed draft v1)

`R := D·∏ⱼdⱼ·q₁·q₂` from `C`'s own `q₁·Wr⁻¹ = Q₁(x, y)`, `q₂·F_y⁻¹ = Q₂(x, y)` (as in `exists_nonWeierC`), so `R`
does not depend on `K′`. Given `ι : K →+* K′`, the base change `ιF : FF C → FF C′` (`C′ = mapC ι C`) carries both
identities to `C′` with `q₁^ι, Q₁^ι, q₂^ι, Q₂^ι` (`NonWeierBC`: `ιF` commutes with `d/dx`, so `ιF Wr = Wr′`), and
`R(x₀) ≠ 0` gives `D′(ι x₀), dⱼ^ι(ι x₀), q₁^ι(ι x₀), q₂^ι(ι x₀) ≠ 0`. Then `exists_nonWeierC`'s pieces apply to `C′`
over `K′` at `x_A = ι x₀`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open scoped Differential Risch

attribute [local instance] zeroDiffK zeroDiffK_fact factMonicK

local notation "tp" => CPolynomial.toPoly

lemma eval_map_ne_zero {K K' : Type} [Field K] [Field K'] (ι : K →+* K') {p : K[X]} {x : K} (h : p.eval x ≠ 0) :
    (p.map ι).eval (ι x) ≠ 0 := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  exact (map_ne_zero ι).2 h

/-- **C6-7de-E1 (`exists_nonWeierCK`).** L8-C over `K`, for base points in any extension `K′`: one `R ∈ K[x]` works
for every `ι : K →+* K′` (`R` must not depend on `K′`, which is chosen after `x₀`). -/
theorem exists_nonWeierCK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rp : K[X], Rp ≠ 0 ∧ ∀ {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K') (x₀ : K)
      (a : List K'), Rp.eval x₀ ≠ 0 → checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true →
        (discBK C.n (CM.mapMC ι mc)).eval (ι x₀) ≠ 0 ∧
          Risch.GC.K.detK (taylorCK C.n (CM.mapMC ι mc) (ι x₀) a δ (genusC δ)) ≠ 0 := by
  have hW0 := wronskian_fHolo_ne_zero hn hl hA
  obtain ⟨Q1, q1, hq1, h1⟩ := exists_biv ((Risch.AlgC.M2.wronskianD (fHolo C B mc δ))⁻¹)
  obtain ⟨Q2, q2, hq2, h2⟩ := exists_biv ((FyF C)⁻¹)
  refine ⟨_, R_ne_zero hA hq1 hq2, fun {K'} _ _ _ ι x₀ a hR hPA => ?_⟩
  obtain ⟨hD, hden, hq1A, hq2A⟩ := R_eval_ne_zero hR
  -- the base-changed curve and certificate
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ =
      true := by
    rw [AC.checkAccept_map]; exact hA
  have : Fact (Irreducible (CM.mapC ι C).toPolyK) :=
    ⟨R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ hA')⟩
  have hC : (CM.mapC ι C).n = C.n ∧ (CM.mapC ι C).low = C.low.map (CPolynomial.mapRingHom ι) := ⟨rfl, rfl⟩
  obtain ⟨ιF, hx, hy, hc⟩ := Risch.AlgC.M2.exists_bcMapK ι C (CM.mapC ι C) hC
  -- `R(x₀) ≠ 0`, mapped
  have hD' : (tp (discBK C.n (CM.mapMC ι mc))).eval (ι x₀) ≠ 0 := by
    rw [tp_discBK_map]; exact eval_map_ne_zero ι hD
  have hden' : ∀ j : Fin (CM.mapC ι C).n, (tp (lget (CM.mapB ι B).den j)).eval (ι x₀) ≠ 0 := fun j => by
    rw [show (CM.mapB ι B).den = CM.LM ι B.den from rfl, CM.lget_LM, CM.toPoly_pm]
    exact eval_map_ne_zero ι (hden j)
  -- the identities `q₁·Wr⁻¹ = Q₁(x, y)`, `q₂·F_y⁻¹ = Q₂(x, y)`, mapped
  have h1' : algebraMap K'[X] (FF (CM.mapC ι C)) (q1.map ι) *
      (Risch.AlgC.M2.wronskianD (fHolo (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ))⁻¹ =
        (Q1.map (mapRingHom ι)).eval₂ (algebraMap K'[X] (FF (CM.mapC ι C))) (yF (CM.mapC ι C)) := by
    have e := congrArg ιF h1
    rwa [map_mul, map_inv₀, map_algPoly hx hc, map_wronskian_fHolo hx hy hc, map_biv hx hc hy] at e
  have h2' : algebraMap K'[X] (FF (CM.mapC ι C)) (q2.map ι) * (FyF (CM.mapC ι C))⁻¹ =
      (Q2.map (mapRingHom ι)).eval₂ (algebraMap K'[X] (FF (CM.mapC ι C))) (yF (CM.mapC ι C)) := by
    have e := congrArg ιF h2
    rwa [map_mul, map_inv₀, map_algPoly hx hc, map_FyF hx hc hy, map_biv hx hc hy] at e
  have hW0' : Risch.AlgC.M2.wronskianD (fHolo (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ) ≠ 0 := by
    rw [← map_wronskian_fHolo hx hy hc]
    exact (map_ne_zero ιF).2 hW0
  refine ⟨by rw [CPolynomial.eval_toPoly]; exact hD', ?_⟩
  exact detK_taylorC_ne_zero_of_q1 hA' (ι x₀) a hPA hD' hden'
    (fy_ne_zero_of_q2 hA' (ι x₀) a hPA h2' (eval_map_ne_zero ι hq2A)) hW0' h1' (eval_map_ne_zero ι hq1A)

end Risch.GC.C5c.OverK
