import Risch.AlgC.M4.P7.PrimeCofP
import Risch.AlgC.M4.P7.TorsExtP
import Risch.K0.G5Compat
import Risch.NumField.ServiceNF
import Risch.AlgC.M4.P7.PrimeJump

/-!
# ADR 0062 P7 (D, E2): the split prime tests (§2.28.22 E2, signed off §2.28.23)

- `suppTestsP`: `primeTestsP`'s rows without the base point (`primeTestsP_eq`: `primeTestsP = suppTestsP && baseTestP`);
  its soundness (`RedHypP`, `p ≠ 2`, `BivIntK`, `F̄` smooth) and cofiniteness.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2
  Risch.AlgC.M4.P6

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **E2.** `primeTestsP`'s rows without the base point. -/
def suppTestsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) : Bool :=
  R.p != 2 && decide (C.n + 2 ≤ R.p) && curveIntK R C && goodTestP R C && sepTestK R (topK C) &&
    sepTestK R (piProdK s) && finRowsP R C s && infRowsP R C s

theorem primeTestsP_eq (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) (xA yA : K) :
    primeTestsP R C s xA yA = (suppTestsP R C s && baseTestP R C xA yA) := rfl

section Sound

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

include hR in
/-- The support rows give `RedHypP`, `p ≠ 2`, `BivIntK` and `F̄` smooth. -/
theorem suppTests_sound (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (s : WSuppK K W) (h : suppTestsP R C s = true) :
    RedHypP R σ C s ∧ R.p ≠ 2 ∧ C.n + 2 ≤ R.p ∧ BivIntK R C.toPoly ∧ SmoothProjP C.n (redBivσ σ C.toPoly) := by
  simp only [suppTestsP, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp2, hpn⟩, hci⟩, hgd⟩, htop⟩, hpi⟩, hfin⟩, hinf⟩ := h
  simp only [goodTestP, Bool.and_eq_true] at hgd
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hai⟩, hbi⟩, hci'⟩, hu⟩, hui⟩, hvi⟩, hwi⟩ := hgd
  have hfin' := List.all_eq_true.1 hfin
  have hinf' := List.all_eq_true.1 hinf
  have hpt : ∀ fw ∈ s.fins, polyIntK R fw.π = true ∧
      ∀ w ∈ fw.places, ptTestP R (csC C) w.e w.μ w.α (lget w.ys 0) = true := fun fw hfw => by
    have := hfin' fw hfw
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact this
  have hptI : ∀ w ∈ s.inf.places, w.e = 1 ∧ ptTestP R (csC C.atInf) 1 w.μ w.α (lget w.ys 0) = true :=
    fun w hw => by
      have := hinf' w hw
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this
  have hints : ∀ e μ α y, ptTestP R (csC C) e μ α y = true ∨ ptTestP R (csC C.atInf) e μ α y = true →
      polyIntK R μ = true ∧ polyIntK R α = true ∧ polyIntK R y = true := fun e μ α y hh => by
    rcases hh with hh | hh <;>
    · simp only [ptTestP, Bool.and_eq_true] at hh
      exact ⟨hh.1.1.1.1.1.1, hh.1.1.1.1.1.2, hh.1.1.1.1.2⟩
  have hG := int_csC R hR C hci
  have hT := P6.atInf_toPoly C hC (infExp_eq_one C hC hsq)
  have hgood := smoothProjP_of R hR C hci ha hai hbi hci' hu hui hvi hwi
  refine ⟨⟨bivIntK_of R hR C hci, hgood, ?_,
    fun fw hfw w hw => hints _ _ _ _ (Or.inl ((hpt fw hfw).2 w hw)),
    fun w hw => hints _ _ _ _ (Or.inr (hptI w hw).2), fun fw hfw => (hpt fw hfw).1, sepTest_sound R hR _ hpi,
    fun fw hfw w hw t ht => ?_, fun w hw => ⟨(hptI w hw).1, fun t ht => ?_⟩⟩,
    hp2, hpn, bivIntK_of R hR C hci, hgood⟩
  · rw [← redPolyσ_topF, ← toPoly_topK]; exact sepTest_sound R hR _ htop
  · have := ptTest_sound R hR (csC C) hG w.e w.μ w.α (lget w.ys 0) ((hpt fw hfw).2 w hw) t ht
    rwa [bivL_csC] at this
  · have := ptTest_sound R hR (csC C.atInf) (int_atInf R hR C hC hsq hci) 1 w.μ w.α (lget w.ys 0)
      (hptI w hw).2 t ht
    rwa [bivL_csC, hT, redBivσ_Fst' σ] at this

end Sound

section Cof

open Risch.AlgC (IrrCertSystem)

/-- **The support rows are cofinite.** -/
theorem suppTests_cofinite {S : IrrCertSystem K W} (D : DegOnePrimeSystem K) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsq : (topF C.n C.toPoly).Separable) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (hsF : SuppFacts S C B mc Bi mci s) :
    ∃ B₀, ∀ B', B₀ ≤ B' → suppTestsP (D.find B' 1) C s = true := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  obtain ⟨B₁, hB₁⟩ := cof_and (cof_and (curveInt_cofinite D C) (goodTest_cofinite D C hC hsm hsq))
    (cof_and (sepTest_cofinite D (topK C) (by rw [toPoly_topK]; exact hsq))
      (sepTest_cofinite D (piProdK s) (piSep_K C hn B mc Bi mci s hsF)))
  obtain ⟨B₂, hB₂⟩ := rows_cofinite D C hC hsm hsq B mc Bi mci s hsF
  refine ⟨max (max B₁ B₂) (C.n + 2), fun B' hB' => ?_⟩
  have hL := le_of_max_le_left hB'
  obtain ⟨⟨hci, hgd⟩, htop, hpi⟩ := hB₁ B' (le_of_max_le_left hL)
  obtain ⟨hfin, hinf⟩ := hB₂ B' (le_of_max_le_right hL)
  have hgt := D.gt B' 1
  have hn2 : C.n + 2 ≤ B' := le_of_max_le_right hB'
  have hp2 : ((D.find B' 1).p != 2) = true := by simp only [bne_iff_ne, ne_eq]; omega
  have hpn : C.n + 2 ≤ (D.find B' 1).p := by omega
  simp only [suppTestsP, hci, hgd, htop, hpi, hfin, hinf, hp2, hpn, decide_true, Bool.and_true]

/-- Over `ℚ`, every prime is a service prime: `degOnePrimeQ.find (p − 1) 1 = Rp p`. -/
lemma find_pred_eq (p : ℕ) (hp : p.Prime) : degOnePrimeQ.find (p - 1) 1 = Risch.K0.G5C.Rp p := by
  rw [Risch.K0.G5C.find_eq]
  congr 1
  have h1 := (findPrime_spec (p - 1) 1).1
  have h2 := findPrime_le (p - 1) 1 p ⟨by have := hp.two_le; omega, hp, by simp [Nat.mod_one]⟩
  omega

/-- **The support rows over `ℚ` hold at every large prime.** -/
theorem suppTestsQ_cofinite {S : IrrCertSystem ℚ W} (C : Curve ℚ) [Fact (Irreducible C.toPolyK)]
    (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsq : (topF C.n C.toPoly).Separable) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (s : WSuppK ℚ W) (hsF : SuppFacts S C B mc Bi mci s) :
    ∃ p₀, ∀ p, p₀ ≤ p → p.Prime → suppTestsP (Risch.K0.G5C.Rp p) C s = true := by
  obtain ⟨B₀, hB₀⟩ := suppTests_cofinite degOnePrimeQ C hC hsm hsq B mc Bi mci s hsF
  refine ⟨B₀ + 1, fun p hp hpr => ?_⟩
  rw [← find_pred_eq p hpr]
  exact hB₀ _ (by omega)

/-- **The base-point rows are cofinite** (at a point with H6 and `det M_g ≠ 0`). -/
theorem baseTest_cofinite (D : DegOnePrimeSystem K) (C : Curve K) [Fact (Irreducible C.toPolyK)] (xA yA : K)
    (hA : evalAt C.toPoly xA yA = 0) (hsep : (fibre C xA).Separable)
    (hW : detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B₀, ∀ B', B₀ ≤ B' → baseTestP (D.find B' 1) C xA yA = true := by
  classical
  have hFy : evalAt (derivative C.toPoly) xA yA ≠ 0 := by
    have h1 := hsep.aeval_derivative_ne_zero (x := yA) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hA)
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, fibre, derivative_map] at h1
    exact h1
  have hFyK : evalK (csD (csC C)) xA yA = evalAt (derivative C.toPoly) xA yA := by
    rw [evalK_eq, bivL_csD, bivL_csC]
  have hdetK : detK (taylorPK C xA yA ((C.n - 1) * (C.n - 2) / 2)) =
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) := by rw [taylorPK_eq C xA yA hA hFy]
  obtain ⟨B₃, hB₃⟩ := cofinite_listK D 1 [xA, yA, evalAt (derivative C.toPoly) xA yA,
    detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))]
  obtain ⟨B₄, hB₄⟩ := sepTest_cofinite D (fibK C xA) (by rw [toPoly_fibK]; exact hsep)
  refine ⟨max B₃ B₄, fun B' hB' => ?_⟩
  have h3 := hB₃ B' (le_of_max_le_left hB')
  have hfib := hB₄ B' (le_of_max_le_right hB')
  have : Fact (D.find B' 1).p.Prime := ⟨D.prime B' 1⟩
  obtain ⟨σ, hR⟩ := D.realizes B' 1
  have h0 := isInt_zero_res_zeroσ (D.find B' 1) hR
  have hI : ∀ x, x ∈ [xA, yA, evalAt (derivative C.toPoly) xA yA,
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))] → pIntK (D.find B' 1) x = true := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact h0.1
    · exact (h3 x hx hx0).1
  have hU : ∀ x, x ∈ [xA, yA, evalAt (derivative C.toPoly) xA yA,
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))] → x ≠ 0 → pUnitK (D.find B' 1) x = true :=
    fun x hx hx0 => by
      obtain ⟨h1, h2⟩ := h3 x hx hx0
      simp only [pUnitK, h1, Bool.true_and, bne_iff_ne, ne_eq]
      exact h2
  have m1 : xA ∈ [xA, yA, evalAt (derivative C.toPoly) xA yA,
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))] := List.mem_cons.2 (Or.inl rfl)
  have m2 : yA ∈ [xA, yA, evalAt (derivative C.toPoly) xA yA,
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))] := List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
  have m3 : evalAt (derivative C.toPoly) xA yA ∈ [xA, yA, evalAt (derivative C.toPoly) xA yA,
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))] :=
    List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))
  have m4 : detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ∈ [xA, yA, evalAt (derivative C.toPoly) xA yA,
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))] :=
    List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))))
  simp only [baseTestP, hFyK, hdetK, hfib, hI xA m1, hI yA m2, hU _ m3 hFy, hU _ m4 hW, Bool.and_true]

end Cof

section Ext

open Risch.NumField CompPoly.Extension
open Risch.AlgC (IrrCertSystem)

variable {P : ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- `C` over `K' = NF P`. -/
abbrev curveK (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve ℚ) : Curve (NF P) :=
  curveMap (algebraMap ℚ (NF P)) C

/-- **E2. The extension's tests at `R'`:** the support rows over `ℚ` at `p = R'.p`, and over `K'` the curve rows
and the base point `A = (x₀, Y)`. -/
def primeTestsExtP (R' : DegOnePrime (NF P)) (C : Curve ℚ) (s : WSuppK ℚ W) (x₀ : ℚ) : Bool :=
  suppTestsP (Risch.K0.G5C.Rp R'.p) C s && curveIntK R' (curveK P C) && goodTestP R' (curveK P C) &&
    sepTestK R' (topK (curveK P C)) && baseTestP R' (curveK P C) (x₀ : NF P) NF.gen

/-- **E2. The extension's prime:** the first `degOnePrimeNF` prime passing `primeTestsExtP`. -/
def primeExtP (C : Curve ℚ) (s : WSuppK ℚ W) (x₀ : ℚ)
    (hex : ∃ B, primeTestsExtP ((degOnePrimeNF P).find B 1) C s x₀ = true) : DegOnePrime (NF P) :=
  (degOnePrimeNF P).find (Nat.find hex) 1

/-- `primeExtP` by the jump search (§2.29.23 (f)): each candidate prime is tested once. -/
def primeExtPF (C : Curve ℚ) (s : WSuppK ℚ W) (x₀ : ℚ)
    (hex : ∃ B, primeTestsExtP ((degOnePrimeNF P).find B 1) C s x₀ = true) : DegOnePrime (NF P) :=
  (degOnePrimeNF P).find (jumpFind (degOnePrimeNF P) 1 (fun R => primeTestsExtP R C s x₀) hex (stepwise_NF P 1)) 1

/-- **`primeExtP = primeExtPF`** (ADR 0062 §2.29.23 (f); compiled code only). -/
@[csimp] theorem primeExtP_eq_F : @primeExtP = @primeExtPF := by
  funext W P _ C s x₀ hex
  rw [primeExtP, primeExtPF, jumpFind_eq]

theorem primeExtP_passes (C : Curve ℚ) (s : WSuppK ℚ W) (x₀ : ℚ)
    (hex : ∃ B, primeTestsExtP ((degOnePrimeNF P).find B 1) C s x₀ = true) :
    primeTestsExtP (primeExtP C s x₀ hex) C s x₀ = true := Nat.find_spec hex

/-- **E2's soundness.** -/
theorem primeTestsExt_sound (R' : DegOnePrime (NF P)) [Fact R'.p.Prime] {σ' : NF P →+* ℚ_[R'.p]}
    (hR' : R'.Realizes σ') (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) [Fact (Irreducible (curveK P C).toPolyK)] (s : WSuppK ℚ W) (x₀ : ℚ)
    (hA : evalAt (curveK P C).toPoly (x₀ : NF P) NF.gen = 0) (h : primeTestsExtP R' C s x₀ = true) :
    letI : Fact (Risch.K0.G5C.Rp R'.p).p.Prime := ‹Fact R'.p.Prime›
    RedHypP (Risch.K0.G5C.Rp R'.p) (algebraMap ℚ ℚ_[R'.p]) C s ∧ R'.p ≠ 2 ∧
      BivIntK R' (curveK P C).toPoly ∧ SmoothProjP C.n (redBivσ σ' (curveK P C).toPoly) ∧
      (topF C.n (redBivσ σ' (curveK P C).toPoly)).Separable ∧ pIntK R' (x₀ : NF P) = true ∧
      pIntK R' NF.gen = true ∧ pUnitK R' (evalAt (derivative (curveK P C).toPoly) (x₀ : NF P) NF.gen) = true ∧
      pUnitK R' (detK (taylorP (curveK P C) (x₀ : NF P) NF.gen ((C.n - 1) * (C.n - 2) / 2))) = true ∧
      (redPolyσ σ' (fibre (curveK P C) (x₀ : NF P))).Separable := by
  letI : Fact (Risch.K0.G5C.Rp R'.p).p.Prime := ‹Fact R'.p.Prime›
  simp only [primeTestsExtP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hsupp, hci⟩, hgd⟩, htop⟩, hbase⟩ := h
  obtain ⟨hRH, hp2, -, -, -⟩ := suppTests_sound (Risch.K0.G5C.Rp R'.p) Risch.K0.G5C.realizes_alg C hC hsq s hsupp
  simp only [goodTestP, Bool.and_eq_true] at hgd
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hai⟩, hbi⟩, hci'⟩, hu⟩, hui⟩, hvi⟩, hwi⟩ := hgd
  simp only [baseTestP, Bool.and_eq_true] at hbase
  obtain ⟨⟨⟨⟨hxA, hyA⟩, hfy⟩, hdet⟩, hfib⟩ := hbase
  have hFy : evalK (csD (csC (curveK P C))) (x₀ : NF P) NF.gen =
      evalAt (derivative (curveK P C).toPoly) (x₀ : NF P) NF.gen := by
    rw [evalK_eq, bivL_csD, bivL_csC]
  rw [hFy] at hfy
  have hne := ne_zero_of_pUnitK R' hR' _ hfy
  rw [taylorPK_eq (curveK P C) _ _ hA hne] at hdet
  refine ⟨hRH, hp2, bivIntK_of R' hR' _ hci, smoothProjP_of R' hR' _ hci ha hai hbi hci' hu hui hvi hwi, ?_,
    hxA, hyA, hfy, hdet, ?_⟩
  · have := sepTest_sound R' hR' _ htop
    rwa [toPoly_topK, redPolyσ_topF] at this
  · rw [← toPoly_fibK]; exact sepTest_sound R' hR' _ hfib

/-- **E2's termination** (the lead's note, §2.28.23): the `K'`-side primes `degOnePrimeNF.find B 1` are infinitely
many (Schur), one past every `B`, so they meet the cofinite set of primes at which the support rows over `ℚ` hold;
past a bound the `K'`-side rows hold too. -/
theorem primeExtP_exists {S : IrrCertSystem ℚ W} (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hC : ClassP C)
    (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ) (s : WSuppK ℚ W)
    (hsF : SuppFacts S C B mc Bi mci s) (x₀ : ℚ) (hA : evalAt (curveK P C).toPoly (x₀ : NF P) NF.gen = 0)
    (hsep : (fibre (curveK P C) (x₀ : NF P)).Separable)
    (hW : detK (taylorP (curveK P C) (x₀ : NF P) NF.gen ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B', primeTestsExtP ((degOnePrimeNF P).find B' 1) C s x₀ = true := by
  obtain ⟨hCs, hsq, hsm⟩ := hC
  haveI : Fact (Irreducible (curveK P C).toPolyK) := ⟨irreducible_curveMap _ C ⟨hCs, hsq, hsm⟩⟩
  have hC' := classPShape_curveMap (algebraMap ℚ (NF P)) C hCs
  have hsq' := topSep_curveMap (algebraMap ℚ (NF P)) C hsq
  have hsm' := smoothProjP_curveMap (algebraMap ℚ (NF P)) C ⟨hCs, hsq, hsm⟩
  obtain ⟨p₀, hp₀⟩ := suppTestsQ_cofinite C hCs hsm hsq B mc Bi mci s hsF
  obtain ⟨B₁, hB₁⟩ := cof_and (cof_and (curveInt_cofinite (degOnePrimeNF P) (curveK P C))
      (goodTest_cofinite (degOnePrimeNF P) (curveK P C) hC' hsm' hsq'))
    (cof_and (sepTest_cofinite (degOnePrimeNF P) (topK (curveK P C)) (by rw [toPoly_topK]; exact hsq'))
      (baseTest_cofinite (degOnePrimeNF P) (curveK P C) (x₀ : NF P) NF.gen hA hsep hW))
  refine ⟨max B₁ p₀, ?_⟩
  obtain ⟨⟨hci, hgd⟩, htop, hbase⟩ := hB₁ _ (le_max_left _ _)
  have hgt := (degOnePrimeNF P).gt (max B₁ p₀) 1
  have hsupp := hp₀ _ (by have := le_max_right B₁ p₀; omega) ((degOnePrimeNF P).prime (max B₁ p₀) 1)
  simp only [primeTestsExtP, hsupp, Bool.true_and, Bool.and_eq_true]
  exact ⟨⟨⟨hci, hgd⟩, htop⟩, hbase⟩

end Ext

end Risch.AlgC.M4.P7
