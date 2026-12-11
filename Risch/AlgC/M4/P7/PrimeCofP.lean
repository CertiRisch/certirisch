import Risch.AlgC.M4.P7.WitKP

/-!
# ADR 0062 P7 (C, step 6): the rows' cofiniteness

One cofiniteness lemma per row of `primeTestsP` (§2.28.16, §2.28.19): each row holds at every service prime
`D.find B 1` past some bound, given the facts over `K` it reads (from `witK` for the witness rows).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2
  Risch.AlgC.M4.P6 Risch.AlgC.M2
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Comb

lemma cof_and {P Q : ℕ → Prop} (hP : ∃ B₀, ∀ B, B₀ ≤ B → P B) (hQ : ∃ B₀, ∀ B, B₀ ≤ B → Q B) :
    ∃ B₀, ∀ B, B₀ ≤ B → P B ∧ Q B := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  exact ⟨max a b, fun B hB => ⟨ha B (le_of_max_le_left hB), hb B (le_of_max_le_right hB)⟩⟩

lemma cof_all {α : Type*} (P : α → ℕ → Prop) :
    ∀ L : List α, (∀ x ∈ L, ∃ B₀, ∀ B, B₀ ≤ B → P x B) → ∃ B₀, ∀ B, B₀ ≤ B → ∀ x ∈ L, P x B
  | [], _ => ⟨0, by simp⟩
  | a :: L, h => by
    obtain ⟨B₀, hB⟩ := cof_and (h a (by simp)) (cof_all P L fun x hx => h x (by simp [hx]))
    exact ⟨B₀, fun B hB' x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hB B hB').1
      · exact (hB B hB').2 x hx⟩

lemma coprime_list_prod (a : K[X]) : ∀ L : List K[X], (∀ b ∈ L, IsCoprime a b) → IsCoprime a L.prod
  | [], _ => by simpa using isCoprime_one_right
  | b :: L, h => by
    rw [List.prod_cons]
    exact IsCoprime.mul_right (h b (by simp)) (coprime_list_prod a L fun c hc => h c (by simp [hc]))

/-- A product of separable, pairwise coprime polynomials is separable. -/
lemma separable_list_prod : ∀ L : List K[X], (∀ f ∈ L, f.Separable) → L.Pairwise IsCoprime → L.prod.Separable
  | [], _, _ => by simpa using separable_one
  | a :: L, h1, h2 => by
    rw [List.prod_cons]
    rw [List.pairwise_cons] at h2
    exact (h1 a (by simp)).mul (separable_list_prod L (fun f hf => h1 f (by simp [hf])) h2.2)
      (coprime_list_prod a L h2.1)

end Comb

section Rows

variable (D : DegOnePrimeSystem K)

theorem divTest_cofinite (μ H : Poly K) (hμ : μ.leadingCoeff = 1)
    (hdvd : CPolynomial.toPoly μ ∣ CPolynomial.toPoly H) :
    ∃ B₀, ∀ B, B₀ ≤ B → divTestK (D.find B 1) μ H = true := by
  have hm : (CPolynomial.toPoly μ).Monic := monic_of_lc hμ
  have hq : H.divByMonic μ * μ = H := by
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.divByMonic_toPoly_eq_divByMonic _ _ (by simp [CPolynomial.monic, hμ]),
      mul_comm]
    have := modByMonic_add_div (CPolynomial.toPoly H) (CPolynomial.toPoly μ)
    rwa [(modByMonic_eq_zero_iff_dvd hm).2 hdvd, zero_add] at this
  obtain ⟨B₀, hB⟩ := polyIntK_cofinite D [H.divByMonic μ]
  exact ⟨B₀, fun B hB0 => by simp [divTestK, hq, hB B hB0 (H.divByMonic μ) (by simp)]⟩

lemma ne_zero_of_lc {μ : Poly K} (hμ : μ.leadingCoeff = 1) : μ ≠ 0 := by
  rintro rfl
  have := (monic_of_lc hμ).ne_zero
  rw [CPolynomial.toPoly_zero] at this
  exact this rfl

/-- **The point test's cofiniteness**, from the facts over `K` (`witK`). -/
theorem ptTest_cofinite (G : List (Poly K)) (e : ℕ) (μ α y : Poly K) (hμ : μ.leadingCoeff = 1)
    (h0 : CPolynomial.toPoly μ ∣ CPolynomial.toPoly (evalPtK G α y))
    (h1 : e ≠ 1 → CPolynomial.toPoly μ ∣ CPolynomial.toPoly (evalPtK (csD G) α y))
    (he : IsCoprime (CPolynomial.toPoly μ) (CPolynomial.toPoly (evalPtK (csDn e G) α y)))
    (hx : e ≠ 1 → IsCoprime (CPolynomial.toPoly μ) (CPolynomial.toPoly (evalPtK (dxL G) α y))) :
    ∃ B₀, ∀ B, B₀ ≤ B → ptTestP (D.find B 1) G e μ α y = true := by
  have hμ0 := ne_zero_of_lc hμ
  obtain ⟨B₁, hB₁⟩ := polyIntK_cofinite D [μ, α, y, evalPtK G α y, evalPtK (csD G) α y]
  obtain ⟨B₂, hB₂⟩ := divTest_cofinite D μ _ hμ h0
  obtain ⟨B₃, hB₃⟩ := copTest_cofinite D μ _ (Or.inl hμ0) he
  by_cases he1 : e = 1
  · subst he1
    refine ⟨max B₁ (max B₂ B₃), fun B hB => ?_⟩
    have hI := hB₁ B (le_of_max_le_left hB)
    have h3 := hB₃ B (le_of_max_le_right (le_of_max_le_right hB))
    simp only [csDn, Function.iterate_one] at h3
    simp [ptTestP, hI _, hB₂ B (le_of_max_le_left (le_of_max_le_right hB)), h3, csDn]
  · obtain ⟨B₄, hB₄⟩ := divTest_cofinite D μ _ hμ (h1 he1)
    obtain ⟨B₅, hB₅⟩ := copTest_cofinite D μ _ (Or.inl hμ0) (hx he1)
    refine ⟨max (max B₁ B₂) (max B₃ (max B₄ B₅)), fun B hB => ?_⟩
    have hA := le_of_max_le_left hB
    have hC := le_of_max_le_right hB
    have hI := hB₁ B (le_of_max_le_left hA)
    simp [ptTestP, he1, hI _, hB₂ B (le_of_max_le_right hA), hB₃ B (le_of_max_le_left hC),
      hB₄ B (le_of_max_le_left (le_of_max_le_right hC)), hB₅ B (le_of_max_le_right (le_of_max_le_right hC))]

/-- `sepTestK` is cofinite on a polynomial separable over `K`. -/
theorem sepTest_cofinite (f : Poly K) (hf : (CPolynomial.toPoly f).Separable) :
    ∃ B₀, ∀ B, B₀ ≤ B → sepTestK (D.find B 1) f = true := by
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by rw [h, CPolynomial.toPoly_zero])
  refine copTest_cofinite D f _ (Or.inl hf0) ?_
  rw [CPolynomial.derivative_toPoly]
  exact hf

theorem curveInt_cofinite (C : Curve K) : ∃ B₀, ∀ B, B₀ ≤ B → curveIntK (D.find B 1) C = true := by
  obtain ⟨B₀, hB⟩ := polyIntK_cofinite D C.low
  exact ⟨B₀, fun B hB0 => List.all_eq_true.2 (hB B hB0)⟩

/-- `goodTestP` is cofinite on a smooth class P curve with `F_n(1, ·)` separable. -/
theorem goodTest_cofinite (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsq : (topF C.n C.toPoly).Separable) :
    ∃ B₀, ∀ B, B₀ ≤ B → goodTestP (D.find B 1) C = true := by
  obtain ⟨B₀, hB⟩ := polyIntK_cofinite D ((smoothCertP C).1.1 ++ (smoothCertP C).1.2.1 ++ (smoothCertP C).1.2.2 ++
    [(smoothCertP C).2.1, (smoothCertP C).2.2.1, (smoothCertP C).2.2.2])
  refine ⟨B₀, fun B hB0 => ?_⟩
  have h := hB B hB0
  have ha : affK C (smoothCertP C).1 = true := smoothAffP_ok C hC hsm
  have hu : infK C (smoothCertP C).2 = true := smoothInfP_ok C hsq
  have h1 : ∀ x ∈ (smoothCertP C).1.1, polyIntK (D.find B 1) x = true := fun x hx => h x (by simp [hx])
  have h2 : ∀ x ∈ (smoothCertP C).1.2.1, polyIntK (D.find B 1) x = true := fun x hx => h x (by simp [hx])
  have h3 : ∀ x ∈ (smoothCertP C).1.2.2, polyIntK (D.find B 1) x = true := fun x hx => h x (by simp [hx])
  have h4 : polyIntK (D.find B 1) (smoothCertP C).2.1 = true := h _ (by simp)
  have h5 : polyIntK (D.find B 1) (smoothCertP C).2.2.1 = true := h _ (by simp)
  have h6 : polyIntK (D.find B 1) (smoothCertP C).2.2.2 = true := h _ (by simp)
  have e1 : listIntK (D.find B 1) (smoothCertP C).1.1 = true := List.all_eq_true.2 h1
  have e2 : listIntK (D.find B 1) (smoothCertP C).1.2.1 = true := List.all_eq_true.2 h2
  have e3 : listIntK (D.find B 1) (smoothCertP C).1.2.2 = true := List.all_eq_true.2 h3
  simp only [goodTestP, ha, hu, e1, e2, e3, h4, h5, h6, Bool.and_self]

end Rows

section Wit

variable {S : IrrCertSystem K W} (D : DegOnePrimeSystem K)

/-- **Every witness at infinity has `e = 1`** on a smooth class P curve with `F_n(1, ·)` separable (the argument of
`rows_cofinite`, at one good service prime). -/
theorem inf_e_one (D : DegOnePrimeSystem K) (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsq : (topF C.n C.toPoly).Separable) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (hsF : SuppFacts S C B mc Bi mci s) : ∀ w ∈ s.inf.places, w.e = 1 := by
  classical
  obtain ⟨B₀, hB₀⟩ := cof_and (cof_and (curveInt_cofinite D C) (goodTest_cofinite D C hC hsm hsq))
    (sepTest_cofinite D (topK C) (by rw [toPoly_topK]; exact hsq))
  set R := D.find B₀ 1
  haveI : Fact R.p.Prime := ⟨D.prime B₀ 1⟩
  obtain ⟨σ, hR⟩ := D.realizes B₀ 1
  obtain ⟨⟨hci, hgd⟩, htop⟩ := hB₀ B₀ le_rfl
  have hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j =>
    (hR.isInt_iff _).1 (bivIntK_of R hR C hci i j)
  simp only [goodTestP, Bool.and_eq_true] at hgd
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hai⟩, hbi⟩, hci'⟩, hu⟩, hui⟩, hvi⟩, hwi⟩ := hgd
  have hgood : SmoothProjP C.n (redBivσ σ C.toPoly) := smoothProjP_of R hR C hci ha hai hbi hci' hu hui hvi hwi
  have hsepb : (topF C.n (redBivσ σ C.toPoly)).Separable := by
    rw [← redPolyσ_topF, ← toPoly_topK]; exact sepTest_sound R hR _ htop
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
  have hT := atInf_toPoly C hC (infExp_eq_one C hC hsq)
  have hnI : 1 ≤ C.atInf.n := by have := (classPShape_atInf C hC hsq).1; omega
  have hsmI := smoothProjP_atInf C hC hsq hsm
  have hsmCpI := smoothCp_atInf σ C hC hsq hint hgood hsepb
  have hintI : ∀ i j, ‖σ ((C.atInf.toPoly.coeff i).coeff j)‖ ≤ 1 := by
    have := int_atInf R hR C hC hsq hci; rwa [bivL_csC] at this
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  have hπiI : ∀ j, ‖σ ((CPolynomial.toPoly s.inf.π).coeff j)‖ ≤ 1 := fun j => by
    rw [hX, coeff_X]; split_ifs <;> simp
  intro w hw
  obtain ⟨-, -, -, -, hpt⟩ := witK σ C.atInf hnI hsmI Bi mci hsF.inf s.inf hsF.fibInf w hw hintI hsmCpI hπiI
  by_contra hne
  obtain ⟨ξ, η, hπξ, hc0, hc1⟩ := hpt hne
  rw [hX, eval₂_X] at hπξ
  subst hπξ
  rw [hT, Fst_map, evalAt_Fst_zero, topF_mapP] at hc0
  rw [hT, ← derivative_map, Fst_map, evalAt, ← derivative_map, Fst_map_eval_zero, topF_mapP] at hc1
  have hs := hsq.map (f := embC σ)
  have := hs.aeval_derivative_ne_zero (x := η) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hc0)
  rw [aeval_def, Algebra.algebraMap_self, eval₂_id] at this
  exact this hc1

/-- **The witness rows' cofiniteness.** One service prime at which `F` is integral, `F̄` smooth, `F̄_n(1, ·)`
separable and every `π` integral supplies `witK`'s hypotheses; `witK` gives each row's facts over `K`, and
`ptTest_cofinite` the row. At infinity, `e_w = 1` because `F_n(1, ·)` is separable. -/
theorem rows_cofinite (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsq : (topF C.n C.toPoly).Separable) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (hsF : SuppFacts S C B mc Bi mci s) :
    ∃ B₀, ∀ B', B₀ ≤ B' → finRowsP (D.find B' 1) C s = true ∧ infRowsP (D.find B' 1) C s = true := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  -- one good service prime
  obtain ⟨B₀, hB₀⟩ := cof_and (cof_and (curveInt_cofinite D C) (goodTest_cofinite D C hC hsm hsq))
    (cof_and (sepTest_cofinite D (topK C) (by rw [toPoly_topK]; exact hsq)) (polyIntK_cofinite D (s.fins.map (·.π))))
  set R := D.find B₀ 1
  haveI : Fact R.p.Prime := ⟨D.prime B₀ 1⟩
  obtain ⟨σ, hR⟩ := D.realizes B₀ 1
  obtain ⟨⟨hci, hgd⟩, htop, hπ⟩ := hB₀ B₀ le_rfl
  have hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j =>
    (hR.isInt_iff _).1 (bivIntK_of R hR C hci i j)
  simp only [goodTestP, Bool.and_eq_true] at hgd
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hai⟩, hbi⟩, hci'⟩, hu⟩, hui⟩, hvi⟩, hwi⟩ := hgd
  have hgood : SmoothProjP C.n (redBivσ σ C.toPoly) := smoothProjP_of R hR C hci ha hai hbi hci' hu hui hvi hwi
  have hsepb : (topF C.n (redBivσ σ C.toPoly)).Separable := by
    rw [← redPolyσ_topF, ← toPoly_topK]; exact sepTest_sound R hR _ htop
  have hsmCp := smoothCp_of_goodRed σ C hC hint hgood
  -- the curve at infinity
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
  have hT := atInf_toPoly C hC (infExp_eq_one C hC hsq)
  have hnI : 1 ≤ C.atInf.n := by have := (classPShape_atInf C hC hsq).1; omega
  have hsmI := smoothProjP_atInf C hC hsq hsm
  have hsmCpI := smoothCp_atInf σ C hC hsq hint hgood hsepb
  have hintI : ∀ i j, ‖σ ((C.atInf.toPoly.coeff i).coeff j)‖ ≤ 1 := by
    have := int_atInf R hR C hC hsq hci; rwa [bivL_csC] at this
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  have hπiI : ∀ j, ‖σ ((CPolynomial.toPoly s.inf.π).coeff j)‖ ≤ 1 := fun j => by
    rw [hX, coeff_X]; split_ifs <;> simp
  -- the finite rows
  have hfin : ∀ fw ∈ s.fins, ∃ B₁, ∀ B', B₁ ≤ B' → polyIntK (D.find B' 1) fw.π = true ∧
      ∀ w ∈ fw.places, ptTestP (D.find B' 1) (csC C) w.e w.μ w.α (lget w.ys 0) = true := fun fw hfw => by
    refine cof_and (by
      obtain ⟨B₂, hB₂⟩ := polyIntK_cofinite D [fw.π]
      exact ⟨B₂, fun B' h => hB₂ B' h _ (by simp)⟩) (cof_all _ _ fun w hw => ?_)
    have hπi := coeff_int_of_polyInt R hR fw.π (hπ _ (List.mem_map_of_mem hfw))
    obtain ⟨h0, h1, he, hx, -⟩ := witK σ C hn hsm B mc hsF.fin fw (hsF.fibs fw hfw) w hw hint hsmCp hπi
    have pc : PlaceCheck S C B fw.π w := Risch.GC.K.placeCheck_of (S := S) (C := C) (B := B) (π := fw.π) (w := w)
      ((Risch.GC.K.checkFibre_spec (hsF.fibs fw hfw)).1 w hw)
    exact ptTest_cofinite D (csC C) w.e w.μ w.α (lget w.ys 0) pc.μlc h0 h1 he hx
  -- the rows at infinity
  have hinf : ∀ w ∈ s.inf.places, ∃ B₁, ∀ B', B₁ ≤ B' →
      w.e = 1 ∧ ptTestP (D.find B' 1) (csC C.atInf) 1 w.μ w.α (lget w.ys 0) = true := fun w hw => by
    obtain ⟨h0, h1, he, hx, hpt⟩ := witK σ C.atInf hnI hsmI Bi mci hsF.inf s.inf hsF.fibInf w hw hintI hsmCpI hπiI
    have pc : PlaceCheck S C.atInf Bi s.inf.π w := Risch.GC.K.placeCheck_of (S := S) (C := C.atInf) (B := Bi)
      (π := s.inf.π) (w := w) ((Risch.GC.K.checkFibre_spec hsF.fibInf).1 w hw)
    have he1 : w.e = 1 := by
      by_contra hne
      obtain ⟨ξ, η, hπξ, hc0, hc1⟩ := hpt hne
      rw [hX, eval₂_X] at hπξ
      subst hπξ
      rw [hT, Fst_map, evalAt_Fst_zero, topF_mapP] at hc0
      rw [hT, ← derivative_map, Fst_map, evalAt, ← derivative_map, Fst_map_eval_zero, topF_mapP] at hc1
      have hs := hsq.map (f := embC σ)
      have := hs.aeval_derivative_ne_zero (x := η) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hc0)
      rw [aeval_def, Algebra.algebraMap_self, eval₂_id] at this
      exact this hc1
    rw [he1] at he hx h1
    obtain ⟨B₁, hB₁⟩ := ptTest_cofinite D (csC C.atInf) 1 w.μ w.α (lget w.ys 0) pc.μlc h0 h1 he hx
    exact ⟨B₁, fun B' h => ⟨he1, hB₁ B' h⟩⟩
  obtain ⟨B₁, hB₁⟩ := cof_and (cof_all _ _ hfin) (cof_all _ _ hinf)
  refine ⟨B₁, fun B' hB' => ⟨?_, ?_⟩⟩
  · simp only [finRowsP, List.all_eq_true, Bool.and_eq_true]
    exact fun fw hfw => (hB₁ B' hB').1 fw hfw
  · simp only [infRowsP, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact fun w hw => (hB₁ B' hB').2 w hw

lemma toPoly_piProdK (s : WSuppK K W) :
    CPolynomial.toPoly (piProdK s) = (s.fins.map fun fw => CPolynomial.toPoly fw.π).prod := by
  rw [piProdK, ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map]
  congr 1

/-- `Π π` is separable over `K`: distinct monic irreducible `π`s. -/
theorem piSep_K (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 1 ≤ C.n) (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (hsF : SuppFacts S C B mc Bi mci s) :
    (CPolynomial.toPoly (piProdK s)).Separable := by
  rw [toPoly_piProdK]
  refine separable_list_prod _ (fun f hf => ?_) ?_
  · obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hf
    exact (pi_monic_irrK C hn s hsF fw hfw).2.separable
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < s.fins.length := by simpa using hi
    have hj' : j < s.fins.length := by simpa using hj
    simp only [List.getElem_map]
    obtain ⟨hm1, hirr1⟩ := pi_monic_irrK C hn s hsF _ (List.getElem_mem hi')
    obtain ⟨hm2, hirr2⟩ := pi_monic_irrK C hn s hsF _ (List.getElem_mem hj')
    refine (Irreducible.coprime_iff_not_dvd hirr1).2 fun hd => ?_
    have heq := eq_of_monic_of_associated hm1 hm2 (hirr1.associated_of_dvd hirr2 hd)
    have hd' := hsF.dist i j hi' hj' (ne_of_lt hij)
    simp only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
      at hd'
    exact hd' (CPolynomial.toPoly_injective heq)

/-- **The rows' cofiniteness**: `primeTestsP` holds at every service prime past some bound. -/
theorem primeTestsP_cofinite (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsq : (topF C.n C.toPoly).Separable) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (hsF : SuppFacts S C B mc Bi mci s) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hsep : (fibre C xA).Separable) (hW : detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B₀, ∀ B', B₀ ≤ B' → primeTestsP (D.find B' 1) C s xA yA = true := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hFy : evalAt (derivative C.toPoly) xA yA ≠ 0 := by
    have h1 := hsep.aeval_derivative_ne_zero (x := yA) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hA)
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, fibre, derivative_map] at h1
    exact h1
  have hFyK : evalK (csD (csC C)) xA yA = evalAt (derivative C.toPoly) xA yA := by
    rw [evalK_eq, bivL_csD, bivL_csC]
  have hdetK : detK (taylorPK C xA yA ((C.n - 1) * (C.n - 2) / 2)) =
      detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) := by rw [taylorPK_eq C xA yA hA hFy]
  obtain ⟨B₁, hB₁⟩ := cof_and (cof_and (curveInt_cofinite D C) (goodTest_cofinite D C hC hsm hsq))
    (cof_and (sepTest_cofinite D (topK C) (by rw [toPoly_topK]; exact hsq))
      (sepTest_cofinite D (piProdK s) (piSep_K C hn B mc Bi mci s hsF)))
  obtain ⟨B₂, hB₂⟩ := rows_cofinite D C hC hsm hsq B mc Bi mci s hsF
  obtain ⟨B₃, hB₃⟩ := cofinite_listK D 1 [xA, yA, evalAt (derivative C.toPoly) xA yA,
    detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))]
  obtain ⟨B₄, hB₄⟩ := sepTest_cofinite D (fibK C xA) (by rw [toPoly_fibK]; exact hsep)
  refine ⟨max (max (max B₁ B₂) (max B₃ B₄)) (C.n + 2), fun B' hB' => ?_⟩
  have hM := le_of_max_le_left hB'
  have hL := le_of_max_le_left hM
  have hR' := le_of_max_le_right hM
  obtain ⟨⟨hci, hgd⟩, htop, hpi⟩ := hB₁ B' (le_of_max_le_left hL)
  obtain ⟨hfin, hinf⟩ := hB₂ B' (le_of_max_le_right hL)
  have h3 := hB₃ B' (le_of_max_le_left hR')
  have hfib := hB₄ B' (le_of_max_le_right hR')
  have hgt := D.gt B' 1
  have hn2 : C.n + 2 ≤ B' := le_of_max_le_right hB'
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
  have hp2 : (D.find B' 1).p ≠ 2 := by omega
  have hpn : C.n + 2 ≤ (D.find B' 1).p := by omega
  have hp2' : ((D.find B' 1).p != 2) = true := by simpa using hp2
  simp only [primeTestsP, baseTestP, hFyK, hdetK, hci, hgd, htop, hpi, hfin, hinf, hfib,
    hI xA m1, hI yA m2, hU _ m3 hFy, hU _ m4 hW, Bool.and_true, hp2', hpn, decide_true]

end Wit

section Prime

/-- **(C) `primeP`** (§2.28.16): the first service prime passing `primeTestsP`. -/
def primeP (D : DegOnePrimeSystem K) (C : Curve K) (s : WSuppK K W) (xA yA : K)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) : DegOnePrime K :=
  D.find (Nat.find hex) 1

/-- `primeP` passes the tests. -/
theorem primeP_passes (D : DegOnePrimeSystem K) (C : Curve K) (s : WSuppK K W) (xA yA : K)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) :
    primeTestsP (primeP D C s xA yA hex) C s xA yA = true :=
  Nat.find_spec hex

/-- **P7-S4 `primeP_spec`** (signed off §2.28.17): `primeP` passes `primeTestsP`, and at any `σ` realizing it the
tests give `RedHypP`, T1's prime hypotheses at `A` (H9 at every `d ≤ g`) and H6 mod `p`. -/
theorem primeP_spec (D : DegOnePrimeSystem K) (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (s : WSuppK K W) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) :
    letI : Fact (primeP D C s xA yA hex).p.Prime := ⟨D.prime _ 1⟩
    primeTestsP (primeP D C s xA yA hex) C s xA yA = true ∧
    ∀ σ : K →+* ℚ_[(primeP D C s xA yA hex).p], (primeP D C s xA yA hex).Realizes σ →
      RedHypP (primeP D C s xA yA hex) σ C s ∧
      ((primeP D C s xA yA hex).p ≠ 2 ∧ BivIntK (primeP D C s xA yA hex) C.toPoly ∧
        SmoothProjP C.n (redBivσ σ C.toPoly) ∧ pIntK (primeP D C s xA yA hex) xA = true ∧
        pIntK (primeP D C s xA yA hex) yA = true ∧
        pUnitK (primeP D C s xA yA hex) (evalAt (derivative C.toPoly) xA yA) = true ∧
        ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 →
          ∃ L : List (List K), leftInvPK (primeP D C s xA yA hex) L (taylorP C xA yA d) d = true) ∧
      (redPolyσ σ (fibre C xA)).Separable :=
  letI : Fact (primeP D C s xA yA hex).p.Prime := ⟨D.prime _ 1⟩
  ⟨primeP_passes D C s xA yA hex, fun _ hR =>
    primeTests_sound _ hR C hC hsq s xA yA hA (primeP_passes D C s xA yA hex)⟩

/-- On a smooth class P curve with a base point as in C2, `primeP`'s search succeeds. -/
theorem primeP_exists {S : IrrCertSystem K W} (D : DegOnePrimeSystem K) (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsq : (topF C.n C.toPoly).Separable) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (hsF : SuppFacts S C B mc Bi mci s) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hsep : (fibre C xA).Separable) (hW : detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B', primeTestsP (D.find B' 1) C s xA yA = true := by
  obtain ⟨B₀, h⟩ := primeTestsP_cofinite D C hC hsm hsq B mc Bi mci s hsF xA yA hA hsep hW
  exact ⟨B₀, h B₀ le_rfl⟩

end Prime

end Risch.AlgC.M4.P7
