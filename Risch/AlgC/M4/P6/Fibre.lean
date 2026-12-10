import Risch.AlgC.M4.P6.Basis
import Risch.AlgC.M4.P6.RamCheck
import Risch.G5.K.WAssembly
import Risch.AlgC.M2.FibreW

/-!
# ADR 0062 P6 (§2.27, A): checked fibres on P

- `exists_placeW_P`: every finite place `v` over a monic irreducible `π` has a checked witness naming it, at any
  precision: through P's residue field (`exists_resField_P`), unramified (`F_y ≠ 0`, `exists_checked_unram_P`) or
  ramified (`F_y = 0`; then `F_x ≠ 0` by smoothness over `K̄`, through an embedding `K[z]/μ → K̄`;
  `exists_checked_ram_P`).
- `exists_fibre_P`: the places over `π` with their witnesses form a checked fibre (milestone 2's generic
  `exists_fibreW_of'`, with `basisFacts_powP` and `span_powP`).

The certificate system's completeness on monic irreducibles is the hypothesis `hZ` (as milestone 3's
`exists_placeW_of_ofK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Risch.GC Risch.GC.K Risch.G5.K
open Risch.AlgC (IrrCertSystem)
open Polynomial CompPoly IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

set_option synthInstance.maxHeartbeats 200000 in
/-- **A checked witness at every finite place of P.** -/
theorem exists_placeW_P (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hv : C.low.length = C.n) (hn : 2 ≤ C.n)
    (hZ : ∀ q : Poly K, q.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly q) → ∃ c, S.check q c = true)
    (π : Poly K) (cπ : W) (hπ : S.check π cπ = true) (hπm : π.leadingCoeff = 1)
    (v : HeightOneSpectrum (OC C)) (hvπ : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C (powBK C.n) π w = true ∧ PlaceIs C w v.asIdeal ∧ N₀ ≤ w.ys.length := by
  classical
  obtain ⟨μ, hμm, hμirr, φ, hφs, hker, hK⟩ := exists_resField_P C hsm π (monic_of_lc hπm) v hvπ
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  have hμlc : μ.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm
  obtain ⟨cμ, hcμ⟩ := hZ μ hμlc hμirr
  have hB := basisFacts_powP C hv hn
  have hspan := span_powP C hv hn hsm
  set α := liftK μ (φ (algebraMap K[X] (OC C) Polynomial.X))
  set y0 := liftK μ (φ (yOC C))
  have hx : φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = ev μ α := (ev_liftK _ _).symm
  have hy : φ (yOC C) = ev μ y0 := (ev_liftK _ _).symm
  have hπ0 : φ (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [← RingHom.mem_ker, hker]
    have h := (Ideal.liesOver_iff _ _).1 hvπ
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by rw [← h]; exact Ideal.subset_span rfl
    exact this
  set FE := C.toPoly.map (mapRingHom (algebraMap K (Kμ μ))) with hFE
  by_cases hyP : ((derivative FE).map (evalRingHom (ev μ α))).eval (ev μ y0) = 0
  · -- ramified: `F_x ≠ 0` from smoothness over `K̄`
    have hxR : ((Risch.AlgC.M4.dXR FE).map (evalRingHom (ev μ α))).eval (ev μ y0) ≠ 0 := by
      -- `φ` on `K[x]` is evaluation at `α`; the point is on the curve
      have hφa : ∀ a : K[X], φ (algebraMap K[X] (OC C) a) = aeval (ev μ α) a := by
        intro a
        have : φ.comp (algebraMap K[X] (OC C)) = (aeval (ev μ α)).toRingHom :=
          Polynomial.ringHom_ext (fun q => by
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply]
            exact hK q) (by simp [hx])
        exact RingHom.congr_fun this a
      have hon : evalAt FE (ev μ α) (ev μ y0) = 0 := by
        have h0 := congrArg φ (aeval_yOC C)
        rw [map_zero, aeval_def, Polynomial.hom_eval₂, hy] at h0
        rw [evalAt, hFE, Polynomial.map_map, Polynomial.eval_map, ← h0]
        congr 1
        exact Polynomial.ringHom_ext (fun q => by simp [hφa]) (by simp [hφa])
      -- embed `K[z]/μ` into `K̄`
      have : FiniteDimensional K (Kμ μ) := (AdjoinRoot.powerBasis hμirr.ne_zero).finite
      let ψ : Kμ μ →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
      set ψr : Kμ μ →+* AlgebraicClosure K := ψ.toRingHom with hψr
      have hF' : C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))) =
          FE.map (mapRingHom ψr) := by
        rw [hFE, Polynomial.map_map, Polynomial.mapRingHom_comp, hψr, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
      have h0' : evalAt (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) (ψr (ev μ α)) (ψr (ev μ y0)) = 0 := by
        rw [hF', evalAt_mapP, hon, map_zero]
      rcases hsm.1 _ _ h0' with hdx | hdy
      · rw [hF', dXL_mapP, evalAt_mapP] at hdx
        rw [Risch.AlgC.M4.dXR_eq_dXL]
        exact fun h => hdx (by rw [show evalAt (dXL FE) (ev μ α) (ev μ y0) = 0 from h, map_zero])
      · rw [hF', derivative_mapP, evalAt_mapP] at hdy
        exact absurd (by rw [show evalAt (derivative FE) (ev μ α) (ev μ y0) = 0 from hyP, map_zero]) hdy
    obtain ⟨w, hw, hpl, hN, -, -, -⟩ := exists_checked_ram_P (S := S) hsm hB hspan π cπ hπ hπm μ cμ hcμ hμlc φ hφs
      hK hπ0 α y0 hx hy hyP hxR N₀
    exact ⟨w, hw, hker ▸ hpl, hN⟩
  · obtain ⟨w, hw, hpl, -, hN, -, -, -⟩ := exists_checked_unram_P (S := S) hsm hB hspan π cπ hπ hπm μ cμ hcμ hμlc
      φ hφs hK hπ0 α y0 hx hy hyP N₀
    exact ⟨w, hw, hker ▸ hpl, hN⟩

/-- **A checked fibre over every monic irreducible `π` on P.** -/
theorem exists_fibre_P (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hv : C.low.length = C.n) (hn : 2 ≤ C.n)
    (hZ : ∀ q : Poly K, q.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly q) → ∃ c, S.check q c = true)
    (π : Poly K) (cπ : W) (hπ : S.check π cπ = true) (hπm : π.leadingCoeff = 1) :
    ∃ fw : FibreWK K W, fw.π = π ∧ checkFibreK S C (powBK C.n) fw = true := by
  classical
  have hπirr := S.sound _ _ hπ
  have hB := basisFacts_powP C hv hn
  have hspan := span_powP C hv hn hsm
  obtain ⟨L, hnd, hL⟩ := Risch.G5.K.exists_placeList (C := C) hπirr
  have hw : ∀ v ∈ L, ∃ w : PlaceWK K W, checkPlaceK S C (powBK C.n) π w = true ∧ PlaceIs C w v.asIdeal ∧
      0 ≤ w.ys.length := fun v hvL => exists_placeW_P C hsm hv hn hZ π cπ hπ hπm v ((hL v).1 hvL) 0
  let wsel : HeightOneSpectrum (OC C) → PlaceWK K W := fun v => if h : v ∈ L then (hw v h).choose else default
  have hwsel : ∀ v ∈ L, checkPlaceK S C (powBK C.n) π (wsel v) = true ∧ PlaceIs C (wsel v) v.asIdeal := by
    intro v hvL
    simp only [wsel, dif_pos hvL]
    exact ⟨(hw v hvL).choose_spec.1, (hw v hvL).choose_spec.2.1⟩
  set ws := L.map wsel with hws
  have hlen : ws.length = L.length := List.length_map _
  have hget : ∀ i : Fin ws.length, ws.get i = wsel (L.get (Fin.cast hlen i)) := fun i => by
    simp [hws, List.get_eq_getElem]
  have hwsC : ∀ w ∈ ws, checkPlaceK S C (powBK C.n) π w = true := by
    intro w hw'
    obtain ⟨v, hvL, rfl⟩ := List.mem_map.1 hw'
    exact (hwsel v hvL).1
  have hpl : ∀ v : HeightOneSpectrum (OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal := by
    intro v hvπ
    obtain ⟨j, hj⟩ := List.get_of_mem ((hL v).2 hvπ)
    refine ⟨Fin.cast hlen.symm j, ?_, fun i hi => ?_⟩
    · dsimp only; rw [hget]
      have : Fin.cast hlen (Fin.cast hlen.symm j) = j := Fin.ext rfl
      rw [this, hj]
      exact (hwsel v ((hL v).2 hvπ)).2
    · dsimp only at hi; rw [hget] at hi
      have hmem : L.get (Fin.cast hlen i) ∈ L := List.get_mem _ _
      have heq := Risch.G5.K.placeIs_eq_of_check_of hB hspan (hwsel _ hmem).1 hi (hwsel _ hmem).2
      have hv' : v = L.get (Fin.cast hlen i) := HeightOneSpectrum.ext heq
      have : Fin.cast hlen i = j := (List.nodup_iff_injective_get.1 hnd) (by rw [hj, ← hv'])
      ext; simp [← this]
  obtain ⟨sep, hsep⟩ := Risch.G5.K.exists_fibreW_of' (S := S) hB hspan π (monic_of_lc hπm) hπirr ws hwsC hpl
  exact ⟨⟨π, ws, sep⟩, rfl, hsep⟩

end Risch.AlgC.M4.P6
