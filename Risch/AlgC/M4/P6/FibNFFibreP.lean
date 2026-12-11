import Risch.AlgC.M4.P6.FibNFPlaceP

/-!
# ADR 0062 P6-S1 for `supportP`: the fibres over `π` of degree `≥ 2` pass `checkFibreK`

`checkFibre_NFP_core` (any `P` with `P.poly = π`, any factorization system over `ℚ(α)`) and `checkFibre_fibreNFP`:
the places by `checkPlace_placeNFP`; `Σ eᵢ·(deg μᵢ / deg π) = Σ eᵢ·deg gᵢ = n`; the separators (a factor's value at a
place is `σ(gᵢ)(B)`, zero exactly at its own place: distinct monic irreducibles over `ℚ(α)` are coprime).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.NumField
open Risch.AlgC (IrrCertSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

lemma natDegree_prod_powG {F₀ : Type} [Field F₀] (gs : List (F₀[X] × ℕ)) (hgs : ∀ ge ∈ gs, ge.1 ≠ 0) :
    ((gs.map fun ge : F₀[X] × ℕ => ge.1 ^ ge.2).prod).natDegree =
      (gs.map fun ge : F₀[X] × ℕ => ge.2 * ge.1.natDegree).sum := by
  induction gs with
  | nil => simp
  | cons ge gs ih =>
    have h0 := hgs ge (List.mem_cons_self ..)
    have hrest : (gs.map fun ge => ge.1 ^ ge.2).prod ≠ 0 := by
      refine List.prod_ne_zero fun h => ?_
      obtain ⟨g', hg', he⟩ := List.mem_map.1 h
      exact pow_ne_zero _ (hgs g' (List.mem_cons_of_mem _ hg')) he
    rw [List.map_cons, List.prod_cons, natDegree_mul (pow_ne_zero _ h0) hrest, natDegree_pow,
      ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'), List.map_cons, List.sum_cons]

section Core

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] {W : Type} [Inhabited W]

/-- **The fibre over `π` of degree `≥ 2` passes `checkFibreK`** (core: any `P` with `P.poly = π`). -/
theorem checkFibre_NFP_core (S : IrrCertSystem ℚ W) (D : Curve ℚ) [Fact (Irreducible D.toPolyK)]
    (hn : 2 ≤ D.n) (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (hP : P.poly = tp π) (hd : P.d = π.natDegree)
    (F : Risch.AlgC.FactorSystem (NF P)) (N : ℕ) :
    checkFibreK S D (powBK D.n) ⟨π, (F.factor (fibAtNF D)).map (placeNFP S D π N),
      M1.sepsOf ((F.factor (fibAtNF D)).map fun ge => M1.coordsNF D.n ge.1)⟩ = true := by
  classical
  have hf0 := fibAtNF_ne_zero (P := P) D
  obtain ⟨-, hnd, hgs⟩ := F.spec _ hf0
  set gs := F.factor (fibAtNF (P := P) D) with hgsdef
  have hπ0 : 0 < π.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hπirr.natDegree_pos
  -- the degree sum
  have hsum0 : (gs.map fun ge => ge.2 * ge.1.natDegree).sum = D.n := by
    have h := congrArg Polynomial.natDegree (tp_factor F _ hf0)
    have hlc : (fibAtNF (P := P) D).leadingCoeff ≠ 0 := by
      rw [CPolynomial.leadingCoeff_toPoly]
      exact leadingCoeff_ne_zero.2 (fun h => hf0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
    rw [natDegree_C_mul hlc, natDegree_tp_fibAtNF] at h
    have h2 := natDegree_prod_powG (gs.map fun ge => (tp ge.1, ge.2)) (fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg; exact (hgs g' hg').2.1.ne_zero)
    rw [List.map_map, List.map_map] at h2
    rw [h, show (gs.map fun ge => tp ge.1 ^ ge.2) = (gs.map ((fun ge => ge.1 ^ ge.2) ∘ fun ge => (tp ge.1, ge.2)))
      from rfl, h2]
    exact congrArg _ (List.map_congr_left fun ge _ => by
      simp only [Function.comp_apply]; rw [CPolynomial.natDegree_toPoly])
  -- the places' data
  have hdata : ∀ ge ∈ gs, ∃ μ A B rg, ∃ _ : Fact (Irreducible (tp μ)),
      placeNFP S D π N ge = placeP S D π μ A B ge.2 N (unifP D.n ge.2 π (M1.coordsNF D.n ge.1)) rg ∧
      μ.natDegree = π.natDegree * ge.1.natDegree ∧ (tp μ).Monic ∧
      ∃ hA : Polynomial.aeval (Risch.GC.K.ev μ A) P.poly = 0,
        ((tp ge.1).map (M1.nfLift _ hA)).eval (Risch.GC.K.ev μ B) = 0 := by
    intro ge hge
    obtain ⟨hgm, hgirr, -⟩ := hgs ge hge
    obtain ⟨μ, A, B, rg, hres, hμdeg, hμm, hμirr, hA, hroot, -⟩ :=
      M1.resNF_facts D.n hn π hπm hπirr hP hd ge.1 hgm hgirr
    exact ⟨μ, A, B, rg, ⟨hμirr⟩, by simp only [placeNFP, hres], hμdeg, hμm, hA,
      by rw [Polynomial.eval_map]; exact hroot⟩
  unfold M1.sepsOf
  refine checkFibreK_of_parts' S D (powBK D.n) π (gs.map (placeNFP S D π N)) _ (by simp)
    (fun w hw => ?_) ?_ (fun i j hij hj => ?_)
  · obtain ⟨ge, hge, rfl⟩ := List.mem_map.1 hw
    obtain ⟨μ, A, B, rg, _, hw, hμdeg, -, -⟩ := hdata ge hge
    refine ⟨(checkPlace_placeNFP S D hn hsm π hπm hπirr hP hd F N ge hge).1, ?_⟩
    rw [hw, (placeP_fields S D π μ A B ge.2 N _ rg).1, hμdeg, Nat.mul_mod_right]
  · rw [List.map_map, ← hsum0]
    congr 1
    refine List.map_congr_left fun ge hge => ?_
    obtain ⟨μ, A, B, rg, _, hw, hμdeg, -, -⟩ := hdata ge hge
    simp only [Function.comp_apply]
    rw [hw, (placeP_fields S D π μ A B ge.2 N _ rg).1, (placeP_fields S D π μ A B ge.2 N _ rg).2.2.1, hμdeg,
      Nat.mul_div_cancel_left _ hπ0]
  · have hjl : j < gs.length := by simpa using hj
    have hil : i < gs.length := by omega
    have hgi := List.getElem_mem hil
    have hgj := List.getElem_mem hjl
    have hdeg : gs[i].1.natDegree < D.n := by
      have h2 := two_le_sum (fun ge : Poly (NF P) × ℕ => ge.2 * ge.1.natDegree) gs i j hij hjl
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
    obtain ⟨μi, Ai, Bi, rgi, hfi, hwi, -, hmi, hAi, hri⟩ := hdata _ hgi
    obtain ⟨μj, Aj, Bj, rgj, hfj, hwj, -, hmj, hAj, hrj⟩ := hdata _ hgj
    have : Fact (Irreducible (tp (placeP S D π μi Ai Bi gs[i].2 N
      (unifP D.n gs[i].2 π (M1.coordsNF D.n gs[i].1)) rgi).μ)) := hfi
    have : Fact (Irreducible (tp (placeP S D π μj Aj Bj gs[j].2 N
      (unifP D.n gs[j].2 π (M1.coordsNF D.n gs[j].1)) rgj).μ)) := hfj
    rw [hwi, hwj]
    obtain ⟨h1i, h2i, h3i, h4i, h5i⟩ := placeP_fields S D π μi Ai Bi gs[i].2 N
      (unifP D.n gs[i].2 π (M1.coordsNF D.n gs[i].1)) rgi
    obtain ⟨h1j, h2j, h3j, h4j, h5j⟩ := placeP_fields S D π μj Aj Bj gs[j].2 N
      (unifP D.n gs[j].2 π (M1.coordsNF D.n gs[j].1)) rgj
    have hei := (hgs _ hgi).2.2
    have hej := (hgs _ hgj).2.2
    obtain ⟨hdi, hzi, -⟩ := readings_of D (placeP S D π μi Ai Bi gs[i].2 N
      (unifP D.n gs[i].2 π (M1.coordsNF D.n gs[i].1)) rgi) hmi (by rw [h3i]; exact hei)
      (by rw [h4i]; simp only [precP]; omega) (M1.coordsNF D.n gs[i].1)
    obtain ⟨hdj, -, hnj⟩ := readings_of D (placeP S D π μj Aj Bj gs[j].2 N
      (unifP D.n gs[j].2 π (M1.coordsNF D.n gs[j].1)) rgj) hmj (by rw [h3j]; exact hej)
      (by rw [h4j]; simp only [precP]; omega) (M1.coordsNF D.n gs[i].1)
    have hvi : (∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev μi Ai) (tp (lget (M1.coordsNF D.n gs[i].1) k)) *
        Risch.GC.K.ev μi (lget (placeP S D π μi Ai Bi gs[i].2 N
          (unifP D.n gs[i].2 π (M1.coordsNF D.n gs[i].1)) rgi).ys 0) ^ k) = 0 := by
      rw [h5i, Risch.GC.K.ev_nred hmi, val_coordsNF _ _ hdeg _ hAi]; exact hri
    have hvj : (∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev μj Aj) (tp (lget (M1.coordsNF D.n gs[i].1) k)) *
        Risch.GC.K.ev μj (lget (placeP S D π μj Aj Bj gs[j].2 N
          (unifP D.n gs[j].2 π (M1.coordsNF D.n gs[j].1)) rgj).ys 0) ^ k) ≠ 0 := by
      rw [h5j, Risch.GC.K.ev_nred hmj, val_coordsNF _ _ hdeg _ hAj]
      have hgim : (tp gs[i].1).Monic := by
        rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs _ hgi).1
      have hgjm : (tp gs[j].1).Monic := by
        rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs _ hgj).1
      exact not_root_of_ne _ (hgs _ hgj).2.1 (hgs _ hgi).2.1 hgjm hgim (Ne.symm hne) hrj
    refine ⟨by rw [hdi]; rw [h4i]; simp only [precP]; omega, by rw [hdi]; exact hzi hvi, by rw [hdj]; rw [h4j]; simp only [precP]; omega,
      by rw [hdj]; exact hnj hvj⟩

end Core

end Risch.AlgC.M4.P6
