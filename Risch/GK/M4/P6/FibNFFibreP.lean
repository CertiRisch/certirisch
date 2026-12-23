import Risch.GK.M4.P6.FibNFPlaceP
import Risch.GK.M4.P6.FibQFibreP

/-!
# ADR 0065 GK group 3 (over a constant field `K`): the fibres over `π` of degree `≥ 2` pass `checkFibreK`

Ported from `Risch/AlgC/M4/P6/FibNFFibreP.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with `ClassCBase K`
(`ℚ(α) = NF P` becomes the checked presentation `K[x]/(π) = NF (presField w)`); same proof. Reused generic twins:
`natDegree_prod_powG`, `not_root_of_ne`, `checkFibreK_of_parts'`, `two_le_sum`. The ℚ file is unchanged.

`checkFibre_NFP_core` (any passing presentation `w` of `π`, any factorization system over `NF M`) and
`checkFibre_fibreNFP` (with `PresComplete K`): the places by `checkPlace_placeNFP`; `Σ eᵢ·(deg μᵢ / deg π) =
Σ eᵢ·deg gᵢ = n`; the separators (a factor's value at a place is `σ(gᵢ)(B)`, zero exactly at its own place).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open Polynomial CompPoly Risch Risch.GC Risch.GC.K Risch.NumField Risch.AlgCK
open Risch.AlgC.M4.P6 (placeP precP checkFibreK_of_parts' two_le_sum natDegree_prod_powG not_root_of_ne)
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {W : Type} [Inhabited W]

/-- **The fibre over `π` of degree `≥ 2` passes `checkFibreK`** (core: any passing presentation `w` of `π`). -/
theorem checkFibre_NFP_core (F : FactorSystem K) (S : IrrCertSystem K W) (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : Poly K) (hloc : LocSmooth D π) (hπm : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (w : PresW) (hw : checkPres π w = true) [Fact (Irreducible (presField w).poly)]
    (FN : FactorSystem (NF (presField w))) (N : ℕ) :
    checkFibreK S D (powBK D.n) ⟨π, (FN.factor (fibAtNF w D)).map (placeNFP F S D π w N),
      Risch.GK.M1.sepsOf ((FN.factor (fibAtNF w D)).map fun ge => coordsNF D.n π.natDegree w ge.1)⟩ = true := by
  classical
  have hf0 := fibAtNF_ne_zero hw D
  obtain ⟨-, hnd, hgs⟩ := FN.spec _ hf0
  set gs := FN.factor (fibAtNF w D) with hgsdef
  have hπ0 : 0 < π.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hπirr.natDegree_pos
  -- the degree sum
  have hsum0 : (gs.map fun ge => ge.2 * ge.1.natDegree).sum = D.n := by
    have h := congrArg Polynomial.natDegree (tp_factorNF FN _ hf0)
    have hlc : (fibAtNF w D).leadingCoeff ≠ 0 := by
      rw [CPolynomial.leadingCoeff_toPoly]
      exact leadingCoeff_ne_zero.2 (fun h => hf0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
    rw [natDegree_C_mul hlc, natDegree_tp_fibAtNF hw] at h
    have h2 := natDegree_prod_powG (gs.map fun ge => (tp ge.1, ge.2)) (fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg; exact (hgs g' hg').2.1.ne_zero)
    rw [List.map_map, List.map_map] at h2
    rw [h, show (gs.map fun ge => tp ge.1 ^ ge.2) = (gs.map ((fun ge => ge.1 ^ ge.2) ∘ fun ge => (tp ge.1, ge.2)))
      from rfl, h2]
    exact congrArg _ (List.map_congr_left fun ge _ => by
      simp only [Function.comp_apply]; rw [CPolynomial.natDegree_toPoly])
  -- the places' data
  have hdata : ∀ ge ∈ gs, ∃ μ A B rg, ∃ _ : Fact (Irreducible (tp μ)),
      placeNFP F S D π w N ge = placeP S D π μ A B ge.2 N (unifP D.n ge.2 π (coordsNF D.n π.natDegree w ge.1)) rg ∧
      μ.natDegree = π.natDegree * ge.1.natDegree ∧ (tp μ).Monic ∧
      ∃ σ : NF (presField w) →+* Kμ μ, (∀ k, σ (ιOf w k) = algebraMap K (Kμ μ) k) ∧
        σ (NF.ofCPoly w.θ) = ev μ A ∧ ((tp ge.1).map σ).eval (ev μ B) = 0 := by
    intro ge hge
    obtain ⟨hgm, hgirr, -⟩ := hgs ge hge
    obtain ⟨hgn, -⟩ := natDegree_factor_fibAtNF hw D FN ge hge
    obtain ⟨μ, A, B, rg, hres, hμdeg, hμm, hμirr, σ, hσι, hσθ, hroot, -⟩ :=
      resNF_facts F D.n π hπm hπirr w hw ge.1 hgm hgirr hgn
    exact ⟨μ, A, B, rg, ⟨hμirr⟩, by simp only [placeNFP, hres], hμdeg, hμm, σ, hσι, hσθ, hroot⟩
  unfold Risch.GK.M1.sepsOf
  refine checkFibreK_of_parts' S D (powBK D.n) π (gs.map (placeNFP F S D π w N)) _ (by simp)
    (fun w' hw' => ?_) ?_ (fun i j hij hj => ?_)
  · obtain ⟨ge, hge, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨μ, A, B, rg, _, hwp, hμdeg, -, -⟩ := hdata ge hge
    refine ⟨(checkPlace_placeNFP F S D hn π hloc hπm hπirr w hw FN N ge hge).1, ?_⟩
    rw [hwp, (placeP_fields S D π μ A B ge.2 N _ rg).1, hμdeg, Nat.mul_mod_right]
  · rw [List.map_map, ← hsum0]
    congr 1
    refine List.map_congr_left fun ge hge => ?_
    obtain ⟨μ, A, B, rg, _, hwp, hμdeg, -, -⟩ := hdata ge hge
    simp only [Function.comp_apply]
    rw [hwp, (placeP_fields S D π μ A B ge.2 N _ rg).1, (placeP_fields S D π μ A B ge.2 N _ rg).2.2.1, hμdeg,
      Nat.mul_div_cancel_left _ hπ0]
  · have hjl : j < gs.length := by simpa using hj
    have hil : i < gs.length := by omega
    have hgi := List.getElem_mem hil
    have hgj := List.getElem_mem hjl
    have hdeg : gs[i].1.natDegree < D.n := by
      have h2 := two_le_sum (fun ge : Poly (NF (presField w)) × ℕ => ge.2 * ge.1.natDegree) gs i j hij hjl
      have h3 := (hgs _ hgj).2.1.natDegree_pos
      have h4 := (hgs _ hgj).2.2
      have h5 := (hgs _ hgi).2.2
      rw [hsum0] at h2
      rw [← CPolynomial.natDegree_toPoly] at h3
      nlinarith
    have hne : tp gs[j].1 ≠ tp gs[i].1 := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := i) (hi := by simpa using hjl)
        (hj := by simpa using hil)).1 (by simpa [List.getElem_map] using CPolynomial.toPoly_injective h)
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getD_eq_getElem _ _ (by simpa using hjl),
      List.getD_eq_getElem _ _ (by simpa using hil)]
    simp only [List.getElem_map]
    obtain ⟨μi, Ai, Bi, rgi, hfi, hwi, -, hmi, σi, hσιi, hσθi, hri⟩ := hdata _ hgi
    obtain ⟨μj, Aj, Bj, rgj, hfj, hwj, -, hmj, σj, hσιj, hσθj, hrj⟩ := hdata _ hgj
    have : Fact (Irreducible (tp (placeP S D π μi Ai Bi gs[i].2 N
      (unifP D.n gs[i].2 π (coordsNF D.n π.natDegree w gs[i].1)) rgi).μ)) := hfi
    have : Fact (Irreducible (tp (placeP S D π μj Aj Bj gs[j].2 N
      (unifP D.n gs[j].2 π (coordsNF D.n π.natDegree w gs[j].1)) rgj).μ)) := hfj
    rw [hwi, hwj]
    obtain ⟨h1i, h2i, h3i, h4i, h5i⟩ := placeP_fields S D π μi Ai Bi gs[i].2 N
      (unifP D.n gs[i].2 π (coordsNF D.n π.natDegree w gs[i].1)) rgi
    obtain ⟨h1j, h2j, h3j, h4j, h5j⟩ := placeP_fields S D π μj Aj Bj gs[j].2 N
      (unifP D.n gs[j].2 π (coordsNF D.n π.natDegree w gs[j].1)) rgj
    have hei := (hgs _ hgi).2.2
    have hej := (hgs _ hgj).2.2
    obtain ⟨hdi, hzi, -⟩ := readings_of D (placeP S D π μi Ai Bi gs[i].2 N
      (unifP D.n gs[i].2 π (coordsNF D.n π.natDegree w gs[i].1)) rgi) hmi (by rw [h3i]; exact hei)
      (by rw [h4i]; simp only [precP]; omega) (coordsNF D.n π.natDegree w gs[i].1)
    obtain ⟨hdj, -, hnj⟩ := readings_of D (placeP S D π μj Aj Bj gs[j].2 N
      (unifP D.n gs[j].2 π (coordsNF D.n π.natDegree w gs[j].1)) rgj) hmj (by rw [h3j]; exact hej)
      (by rw [h4j]; simp only [precP]; omega) (coordsNF D.n π.natDegree w gs[i].1)
    have hvi : (∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev μi Ai) (tp (lget (coordsNF (K := K) D.n π.natDegree w gs[i].1) k)) *
        Risch.GC.K.ev μi (lget (placeP S D π μi Ai Bi gs[i].2 N
          (unifP D.n gs[i].2 π (coordsNF D.n π.natDegree w gs[i].1)) rgi).ys 0) ^ k) = 0 := by
      rw [h5i, Risch.GC.K.ev_nred hmi, ← hσθi, val_coordsNF hw _ _ hdeg σi hσιi]; exact hri
    have hvj : (∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev μj Aj) (tp (lget (coordsNF (K := K) D.n π.natDegree w gs[i].1) k)) *
        Risch.GC.K.ev μj (lget (placeP S D π μj Aj Bj gs[j].2 N
          (unifP D.n gs[j].2 π (coordsNF D.n π.natDegree w gs[j].1)) rgj).ys 0) ^ k) ≠ 0 := by
      rw [h5j, Risch.GC.K.ev_nred hmj, ← hσθj, val_coordsNF hw _ _ hdeg σj hσιj]
      have hgim : (tp gs[i].1).Monic := by
        rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs _ hgi).1
      have hgjm : (tp gs[j].1).Monic := by
        rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs _ hgj).1
      exact not_root_of_ne _ (hgs _ hgj).2.1 (hgs _ hgi).2.1 hgjm hgim (Ne.symm hne) hrj
    refine ⟨by rw [hdi]; rw [h4i]; simp only [precP]; omega, by rw [hdi]; exact hzi hvi, by rw [hdj]; rw [h4j]; simp only [precP]; omega,
      by rw [hdj]; exact hnj hvj⟩

/-- **The fibre over `π` of degree `≥ 2` passes `checkFibreK`** (`fibreNFP`; its presentation passes by
`PresComplete K`). -/
theorem checkFibre_fibreNFP [PresComplete K] (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W)
    (D : Curve K) [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : Poly K) (hloc : LocSmooth D π)
    (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (h2 : 2 ≤ π.natDegree) (N : ℕ) :
    checkFibreK S D (powBK D.n) (fibreNFP F FD S D π N) = true := by
  have hw : checkPres π (ClassCBase.pres π) = true :=
    PresComplete.complete π hπm hπirr (by have := d_pos (K := K); nlinarith)
  unfold fibreNFP
  rw [dif_pos hw]
  haveI := (checkPres_sound π _ hw).1
  exact checkFibre_NFP_core F S D hn π hloc hπm hπirr _ hw (FD (presField (ClassCBase.pres π))) N

/-- The places of `fibreNFP` carry at least `N` coefficients. -/
theorem fibreNFP_ys [PresComplete K] (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W)
    (D : Curve K) [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : Poly K) (hloc : LocSmooth D π)
    (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (h2 : 2 ≤ π.natDegree) (N : ℕ) :
    ∀ w' ∈ (fibreNFP F FD S D π N).places, N ≤ w'.ys.length := by
  have hw : checkPres π (ClassCBase.pres π) = true :=
    PresComplete.complete π hπm hπirr (by have := d_pos (K := K); nlinarith)
  intro w' hw'
  unfold fibreNFP at hw'
  rw [dif_pos hw] at hw'
  haveI := (checkPres_sound π _ hw).1
  simp only [List.mem_map] at hw'
  obtain ⟨ge, hge, rfl⟩ := hw'
  exact (checkPlace_placeNFP F S D hn π hloc hπm hπirr _ hw _ N ge hge).2

end Risch.GK.M4.P6
