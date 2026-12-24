import Risch.GK.M2.RB.PsiBlockK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): one block's contribution to a row of the trace equations

Port of `Risch/AlgC/M2/RB/PsiRow.lean` and `PsiSem.lean`'s `ψ` on `τ_ρ`'s image over `K`:
`blockRowK blk c dᵢ l = Σ_{mk < dᵢ²} blk[mk][l]·coeff_{mk/dᵢ}(c_{mk % dᵢ})` is what block `i` adds to row `(j, l)` of
`psiSystem` against `psiVec`. For a nonlinear `Rᵢ` with a passing presentation it is, in `Ck`,
`Σ_{R_j(β)=0} βˡ·Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(β))`, `π_ρ` relative to `K` (`blockRowK_NF`).

Helpers: `tauVK` (`τ_ρ` by coordinates over `K`), `trKi_eq'`, `coordAtK_embP`, `psiNFK` and `psiAtK_embP`
(`ψ^{(ρ)}(τ_ρ y) = τ_ρ(ψ(y))`), `embP_evθ`, `embP_psiNFK_sum`, `sum_rootsSK_pow`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open Polynomial CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- `0` as the default. -/
local instance instInhabitedK'' : Inhabited K := ⟨0⟩

/-- `τ_ρ` by coordinates over `K` (it is `embP` at a root: `embP_apply`). -/
noncomputable def tauVK (n : ℕ) (w : PresW) (ρ : Ck) (x : NF (presField w)) : Ck :=
  ∑ k ∈ Finset.range n, algebraMap K Ck (crdK (K := K) n w x k) * ρ ^ k

/-- **`trKi` is the sum over the roots**, by coordinates. -/
theorem trKi_eq' (R : Poly K) (w : PresW) (hirr : Irreducible (tp R)) (hm : R.leadingCoeff = 1)
    (x : NF (presField w)) :
    algebraMap K Ck (trKi R.natDegree w (psK R R.natDegree) x) =
      ∑ ρ ∈ rootsZK Ck R, tauVK (K := K) R.natDegree w ρ x := by
  set f := (tp R).map (algebraMap K Ck)
  have hL : algebraMap K Ck (trKi R.natDegree w (psK R R.natDegree) x) = ∑ k ∈ Finset.range R.natDegree,
      algebraMap K Ck (crdK (K := K) R.natDegree w x k) * Risch.AlgC.M2.psumR f k := by
    unfold trKi
    rw [map_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Function.comp_apply, map_mul]
    rw [psK_cast R hm R.natDegree k (Finset.mem_range.1 hk)]
  rw [hL]
  simp only [tauVK]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, sum_rootsZK_pow R hirr k]

section Emb

variable (R : Poly K) (w : PresW) (h : checkPres R w = true) [Fact (Irreducible (tp R))]
variable (ρ : Ck) (hρ : (tp R).eval₂ (algebraMap K Ck) ρ = 0)

lemma tauVK_eq (y : NF (presField w)) : tauVK (K := K) R.natDegree w ρ y = embP R w h ρ hρ y :=
  (embP_apply R w h ρ hρ y).symm

omit h hρ [Fact (Irreducible (tp R))] in
lemma crdK_ge (y : NF (presField w)) (k : ℕ) (hk : R.natDegree ≤ k) : crdK (K := K) R.natDegree w y k = 0 := by
  unfold crdK
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [Risch.GK.M4.P6.length_backOf]; exact hk),
    Option.getD_none]

/-- `coordAtK` on `τ_ρ`'s image reads the coordinates over `K`. -/
lemma coordAtK_embP (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R) (y : NF (presField w)) (k : ℕ) :
    coordAtK (K := K) R.natDegree ρ (embP R w h ρ hρ y) k = crdK (K := K) R.natDegree w y k := by
  have hint := isIntegral_of_rootsZK R hm Fact.out ρ hR
  have hmin := minpoly_rootsZK R hm Fact.out ρ hR
  have hrep : embP R w h ρ hρ y =
      ∑ j : Fin R.natDegree, algebraMap K Ck (crdK (K := K) R.natDegree w y j) * ρ ^ (j : ℕ) := by
    rw [embP_apply, Finset.sum_range]
  rw [hrep, coordAtK_rep ρ R.natDegree (by rw [hmin, CPolynomial.natDegree_toPoly]) hint _ k]
  split_ifs with hk
  · rfl
  · rw [crdK_ge R w y k (by omega)]

lemma embP_evθ (c : Poly K) : embP R w h ρ hρ (Risch.GK.M4.P6.evθ w c) = cvalK ρ c := by
  have := fact_presField R w h
  rw [Risch.GK.M4.P6.map_evθ R w h (embP R w h ρ hρ) (embP_ι R w h ρ hρ), embP_θ]
  rfl

/-- The map `ψ` of a coefficient list, in `Kᵢ`: `y ↦ Σₖ cₖ(θ)·coordₖ(y)`. -/
noncomputable def psiNFK (c : List (Poly K)) (y : NF (presField w)) : NF (presField w) :=
  haveI := fact_presField R w h
  ∑ k ∈ Finset.range R.natDegree, Risch.GK.M4.P6.evθ w (c.getD k 0) * ιOf w (crdK (K := K) R.natDegree w y k)

lemma psiAtK_embP (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R) (c : List (Poly K)) (y : NF (presField w)) :
    psiAtK c R.natDegree ρ (embP R w h ρ hρ y) = embP R w h ρ hρ (psiNFK R w h c y) := by
  have := fact_presField R w h
  rw [psiAtK, psiNFK, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordAtK_embP R w h ρ hρ hm hR, map_mul, embP_evθ, embP_ι]

omit h hρ [ClassCBase K] in
lemma cvalK_sum (c : Poly K) (hc : c.natDegree < R.natDegree) :
    cvalK ρ c = ∑ m ∈ Finset.range R.natDegree, algebraMap K Ck (c.coeff m) * ρ ^ m := by
  rw [cvalK, eval₂_eq_sum_range' (algebraMap K Ck) (n := R.natDegree)
    (by rw [← CPolynomial.natDegree_toPoly]; exact hc)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← CPolynomial.coeff_toPoly]

/-- `τ_ρ(ψ(y))` as the double sum the block entries use. -/
lemma embP_psiNFK_sum (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R) (c : List (Poly K))
    (hc : ∀ k < R.natDegree, (c.getD k 0).natDegree < R.natDegree) (y : NF (presField w)) :
    embP R w h ρ hρ (psiNFK R w h c y) = ∑ mk ∈ Finset.range (R.natDegree * R.natDegree),
      algebraMap K Ck (crdK (K := K) R.natDegree w y (mk % R.natDegree)) *
        algebraMap K Ck ((c.getD (mk % R.natDegree) 0).coeff (mk / R.natDegree)) * ρ ^ (mk / R.natDegree) := by
  rw [← psiAtK_embP R w h ρ hρ hm hR, psiAtK,
    Risch.AlgC.M2.sum_range_sq R.natDegree (fun k m =>
      algebraMap K Ck (crdK (K := K) R.natDegree w y k) * algebraMap K Ck ((c.getD k 0).coeff m) * ρ ^ m)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordAtK_embP R w h ρ hρ hm hR, cvalK_sum R ρ _ (hc k (Finset.mem_range.1 hk)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- `psiBlockNF`'s power sums of a factor `S` (`ts`), seen at `ρ`, are the power sums of `τ_ρ(S)`'s roots. -/
lemma sum_rootsSK_pow [Fact (Irreducible (presField w).poly)] (S : Poly (NF (presField w)))
    (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S)) (dj l : ℕ) (hl : l < dj) :
    ∑ β ∈ rootsSK R w h ρ hρ S, β ^ l = embP R w h ρ hρ ((Risch.AlgC.M2.psGen NF.ofRat
      ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray S.natDegree dj)[l]!) := by
  classical
  let _ : Inhabited Ck := ⟨0⟩
  set a : Array (NF (presField w)) := ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
  set f := (tp S).map (embP R w h ρ hρ)
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hnd : f.roots.Nodup := nodup_roots (hirr.separable.map)
  have hsize : S.natDegree < a.size := by simp [a]
  rw [← Risch.AlgC.M2.psGen_map (embP R w h ρ hρ) NF.ofRat a S.natDegree hsize dj l hl]
  have hfun : (fun q : ℚ => embP R w h ρ hρ (NF.ofRat q)) = fun q : ℚ => (q : Ck) :=
    funext fun q => embP_ofRat R w h ρ hρ q
  rw [hfun, Risch.AlgC.M2.psGen_get f (hmon.map _) (IsAlgClosed.splits _) (a.map (embP R w h ρ hρ)) S.natDegree
    (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (fun k hk => ?_) dj l hl]
  · rw [rootsSK, Risch.AlgC.M2.sum_toFinset_of_nodup _ hnd]; rfl
  · rw [getElem!_pos _ k (by simp [a]; omega), Array.getElem_map]
    simp only [a, List.getElem_toArray, List.getElem_map, List.getElem_range, hlc, inv_one, mul_one,
      f, coeff_map]
    rw [CPolynomial.coeff_toPoly]

end Emb

omit [ClassCBase K] in
lemma pm_ne_zero {L : Type} [Field L] [DecidableEq L] (φ : K →+* L) (Rj : Poly K) (hRj : Rj ≠ 0) :
    CM.pm φ Rj ≠ 0 := by
  intro h0
  exact hRj (CM.pm_injective φ (by rw [h0, map_zero]))

/-- What block `i` adds to row `l`, against `ψᵢ`'s coefficients `c`. -/
def blockRowK (blk : Array (Array K)) (c : List (Poly K)) (di l : ℕ) : K :=
  ∑ mk ∈ Finset.range (di * di), cellK blk mk l * (c.getD (mk % di) 0).coeff (mk / di)

/-- **Block `i`'s contribution to row `(j, l)`, nonlinear `Rᵢ` over `K`.** -/
theorem blockRowK_NF (Ri Rj : Poly K) (w : PresW) (h : checkPres Ri w = true)
    (hmi : Ri.leadingCoeff = 1) (hirr : Irreducible (tp Ri)) (hRj : Rj ≠ 0) (c : List (Poly K))
    (hc : ∀ k < Ri.natDegree, (c.getD k 0).natDegree < Ri.natDegree) (l : ℕ) (hl : l < Rj.natDegree) :
    algebraMap K Ck (blockRowK (psiBlockNF Ri Rj w h) c Ri.natDegree l) =
      ∑ β ∈ rootsZK Ck Rj, β ^ l * ∑ ρ ∈ rootsZK Ck Ri, psiAtK c Ri.natDegree ρ (avgOverF K ρ β) := by
  classical
  have := fact_presField Ri w h
  have : Fact (Irreducible (tp Ri)) := ⟨hirr⟩
  have hmon : (tp Ri).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hmi]
  have hRi0 : Ri ≠ 0 := ne_zero_of_lcK hmi
  set L := (Risch.GK.C4.FDk (presField w)).factor (CM.pm (presHom Ri w h) Rj)
  obtain ⟨-, -, hfac⟩ := (Risch.GK.C4.FDk (presField w)).spec _ (pm_ne_zero (presHom Ri w h) Rj hRj)
  set ts : Poly (NF (presField w)) × ℕ → NF (presField w) := fun fe =>
    (Risch.AlgC.M2.psGen NF.ofRat ((List.range (fe.1.natDegree + 1)).map
      fun k => fe.1.coeff k * fe.1.leadingCoeff⁻¹).toArray fe.1.natDegree Rj.natDegree)[l]!
  set θ : NF (presField w) := NF.ofCPoly w.θ
  set Xf : ℕ → Poly (NF (presField w)) × ℕ → Ck → Ck := fun mk fe ρ =>
    algebraMap K Ck (crdK (K := K) Ri.natDegree w (Risch.AlgC.M2.piOf (presField w) fe.1) (mk % Ri.natDegree)) *
      algebraMap K Ck ((c.getD (mk % Ri.natDegree) 0).coeff (mk / Ri.natDegree)) * tauVK (K := K) Ri.natDegree w ρ (θ ^ (mk / Ri.natDegree) * ts fe)
  have hL : algebraMap K Ck (blockRowK (psiBlockNF Ri Rj w h) c Ri.natDegree l) =
      ∑ ρ ∈ rootsZK Ck Ri, ∑ mk ∈ Finset.range (Ri.natDegree * Ri.natDegree), (L.map fun fe => Xf mk fe ρ).sum := by
    unfold blockRowK
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun mk hmk => ?_
    rw [psiBlockNFK_get Ri Rj w h mk l (Finset.mem_range.1 hmk) hl, map_mul, map_list_sum,
      List.map_map, ← List.sum_map_mul_right, ← Risch.AlgC.M2.list_sum_finset_comm]
    refine congrArg List.sum (List.map_congr_left fun fe _ => ?_)
    simp only [Function.comp_apply]
    rw [show blkVK Ri Rj w h fe (mk / Ri.natDegree) (mk % Ri.natDegree) l = crdK (K := K) Ri.natDegree w (Risch.AlgC.M2.piOf (presField w) fe.1) (mk % Ri.natDegree) *
      trKi Ri.natDegree w (psK Ri Ri.natDegree) (θ ^ (mk / Ri.natDegree) * ts fe) from rfl, map_mul, trKi_eq' Ri w hirr hmi, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Xf]
    ring
  rw [hL]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ hρR => ?_
  have hρ : (tp Ri).eval₂ (algebraMap K Ck) ρ = 0 := (mem_rootsZK hRi0 ρ).1 hρR
  have hne : ∀ fe ∈ L, fe.1 ≠ 0 := fun fe hfe h0 => by
    have := (hfac fe hfe).1
    rw [h0, CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at this
    exact zero_ne_one this
  have hLρ : ∑ mk ∈ Finset.range (Ri.natDegree * Ri.natDegree), (L.map fun fe => Xf mk fe ρ).sum =
      (L.map fun fe => embP Ri w h ρ hρ (ts fe) *
        embP Ri w h ρ hρ (psiNFK Ri w h c (Risch.AlgC.M2.piOf (presField w) fe.1))).sum := by
    rw [← Risch.AlgC.M2.list_sum_finset_comm L (Finset.range (Ri.natDegree * Ri.natDegree)) (fun fe mk => Xf mk fe ρ)]
    refine congrArg List.sum (List.map_congr_left fun fe _ => ?_)
    rw [embP_psiNFK_sum Ri w h ρ hρ hmon hρR c hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mk _ => ?_
    have hτ : ∀ y, tauVK (K := K) Ri.natDegree w ρ y = embP Ri w h ρ hρ y := tauVK_eq Ri w h ρ hρ
    have hθ : embP Ri w h ρ hρ θ = ρ := embP_θ Ri w h ρ hρ
    simp only [Xf, hτ, map_mul, map_pow, hθ]
    ring
  have hRρ : ∑ β ∈ rootsZK Ck Rj, β ^ l * psiAtK c Ri.natDegree ρ (avgOverF K ρ β) =
      (L.map fun fe => embP Ri w h ρ hρ (ts fe) *
        embP Ri w h ρ hρ (psiNFK Ri w h c (Risch.AlgC.M2.piOf (presField w) fe.1))).sum := by
    rw [sum_rootsZK_factorNF Ri w h ρ hρ hmon hρR Rj hRj]
    refine congrArg List.sum (List.map_congr_left fun fe hfe => ?_)
    have hlc := (hfac fe hfe).1
    have hirrS := (hfac fe hfe).2.1
    have hstep : ∀ β ∈ rootsSK Ri w h ρ hρ fe.1, β ^ l * psiAtK c Ri.natDegree ρ (avgOverF K ρ β) =
        β ^ l * embP Ri w h ρ hρ (psiNFK Ri w h c (Risch.AlgC.M2.piOf (presField w) fe.1)) := fun β hβ => by
      rw [avgOverK_factor Ri w h ρ hρ hmon hρR fe.1 hlc hirrS β ((mem_rootsSK Ri w h ρ hρ fe.1 (hne fe hfe) β).1 hβ),
        psiAtK_embP Ri w h ρ hρ hmon hρR]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, sum_rootsSK_pow Ri w h ρ hρ fe.1 hlc hirrS _ l hl, mul_comm]
  rw [hLρ, hRρ]

end Risch.GK.M2
