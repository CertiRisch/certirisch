import Risch.GK.M4.P6.SupportNFP
import Risch.GK.M4.P6.FibQPlaceP

/-!
# ADR 0065 GK group 3 (over a constant field `K`): the residue data of a factor over `K[x]/(π)`

Ported from `Risch/AlgC/M4/P6/ResNFP.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with `ClassCBase K`.
`resNF_facts`: for a monic irreducible factor `g` over `NF M = K[x]/(π)` (a presentation passing `checkPres`), `resNF`'s
data `(μ, A, B, rg)` has `μ` monic irreducible over `K` of degree `deg π · deg g`, and a residue map
`σ : NF M → K[z]/(μ)` over `K` with `σ(θ) = A(z)`, `g^σ(B(z)) = 0`, and the residue generator's value `z`.

The proof reads only S-K6 (`checkPres_sound`, at `K` for `π` and at `NF M` for `g`), S-K7b (`presComplete_NF`, the
`NF M` instance's producer passes on `g`) and the factorization `F`'s spec. Helpers: `Ψμ`, the inverse of
`K[z]/(μ) → E, z ↦ γ` when `γ` generates `E` over `K` (here `E = NF M` with `γ = θ`, or `E = NF M₂` with `γ` its
generator); `finrank_K` (`[K : ℚ] = d`, from `coordQ`); the degree count `d · deg μ = [NF M₂ : ℚ]`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open Polynomial CompPoly Risch Risch.GC Risch.GC.K Risch.NumField Risch.AlgCK
open Risch.AlgC (IrrCertSystem FactorSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-! ## Generic helpers -/

lemma tp_lsum {R : Type} [Field R] [DecidableEq R] (l : List (Poly R)) : tp l.sum = (l.map tp).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.sum_cons, CPolynomial.toPoly_add, ih, List.map_cons, List.sum_cons]

lemma tp_backPoly (m : ℕ) (w : PresW) (y : NF (presField w)) :
    tp (backPoly (K := K) m w y) = ∑ i ∈ Finset.range m, Polynomial.C ((backOf m w y).getD i 0) * X ^ i := by
  rw [backPoly, tp_lsum, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK, pCK, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly]

omit [ClassCBase K] in
lemma tp_castQ (p : PQ) : tp (castQ (K := K) p) = (tp p).map (algebraMap ℚ K) := by
  rw [castQ, tp_lsum, List.map_map, list_sum_range]
  ext k
  rw [finsetSum_coeff, Polynomial.coeff_map]
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK, pCK, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly, coeff_C_mul_X_pow]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd (Finset.mem_range.2 hk) h),
      if_pos rfl, CPolynomial.coeff_toPoly]; rfl
  · rw [Finset.sum_eq_zero fun b hb => if_neg (fun h => hk (by subst h; exact Finset.mem_range.1 hb)),
      coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero]

lemma length_backOf (m : ℕ) (w : PresW) (y : NF (presField w)) : (backOf (K₀ := K) m w y).length = m := by
  simp [backOf]

/-- `NF.ofCPoly p = p(gen)`. -/
lemma nf_ofCPoly_eval₂ {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] (p : PQ) :
    (NF.ofCPoly p : NF Q) = (tp p).eval₂ (algebraMap ℚ (NF Q)) NF.gen := by
  apply (NF.equivAdjoinRoot Q).injective
  rw [equivAdjoinRoot_ofCPoly, ← RingEquiv.coe_toRingHom, hom_eval₂, RingEquiv.coe_toRingHom, equivAdjoinRoot_gen,
    show ((NF.equivAdjoinRoot Q : NF Q →+* AdjoinRoot Q.poly).comp (algebraMap ℚ (NF Q))) =
      algebraMap ℚ (AdjoinRoot Q.poly) from Subsingleton.elim _ _, ← Polynomial.aeval_def]
  exact (AdjoinRoot.aeval_eq _).symm

/-- `[K : ℚ] = d`, from `K`'s coordinates. -/
lemma finrank_K : Module.finrank ℚ K = ClassCBase.d K := by
  let f : K →ₗ[ℚ] (Fin (ClassCBase.d K) → ℚ) :=
    { toFun := ClassCBase.coordQ, map_add' := ClassCBase.coordQ_add,
      map_smul' := fun q a => by rw [Rat.smul_def]; exact ClassCBase.coordQ_ratMul q a }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 ClassCBase.coordQ_inj
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨∑ j, (c j : K) * ClassCBase.basis j, ?_⟩
    rw [map_sum]
    funext i
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, ClassCBase.coordQ_ratMul, ClassCBase.coordQ_basis,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

lemma d_pos : 0 < ClassCBase.d K := by
  rcases Nat.eq_zero_or_pos (ClassCBase.d K) with h | h
  · exfalso
    have : ClassCBase.coordQ (1 : K) = 0 := funext fun i => absurd i.2 (by omega)
    exact one_ne_zero (ClassCBase.coordQ_inj _ this)
  · exact h

/-! ## The residue field through a generator -/

section Psi

variable {E : Type} [Field E] (e : K →+* E) (μ : Poly K) [Fact (Irreducible (tp μ))] (γ : E)
  (hμ : (tp μ).eval₂ e γ = 0) (hgen : ∀ y : E, ∃ p : K[X], p.eval₂ e γ = y)

/-- `K[z]/(μ) → E`, `z ↦ γ`. -/
noncomputable def Φμ : Kμ μ →+* E := AdjoinRoot.lift e γ hμ

omit [ClassCBase K] in
include hgen in
lemma Φμ_bij : Function.Bijective (Φμ e μ γ hμ) := by
  refine ⟨(Φμ e μ γ hμ).injective, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := hgen y
  exact ⟨AdjoinRoot.mk _ p, by rw [Φμ, AdjoinRoot.lift_mk]⟩

omit [ClassCBase K] in
/-- Its inverse `E ≃ K[z]/(μ)` when `γ` generates `E` over `K`. -/
noncomputable def Ψμ : E ≃+* Kμ μ := (RingEquiv.ofBijective (Φμ e μ γ hμ) (Φμ_bij e μ γ hμ hgen)).symm

omit [ClassCBase K] in
lemma Ψμ_eval₂ (p : K[X]) : Ψμ e μ γ hμ hgen (p.eval₂ e γ) = AdjoinRoot.mk (tp μ) p := by
  apply (Ψμ e μ γ hμ hgen).symm.injective
  rw [RingEquiv.symm_apply_apply]
  simp only [Ψμ, RingEquiv.symm_symm, RingEquiv.ofBijective_apply, Φμ, AdjoinRoot.lift_mk]

omit [ClassCBase K] in
lemma Ψμ_e (k : K) : Ψμ e μ γ hμ hgen (e k) = algebraMap K (Kμ μ) k := by
  have := Ψμ_eval₂ e μ γ hμ hgen (Polynomial.C k)
  rwa [eval₂_C, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq] at this

omit [ClassCBase K] in
lemma Ψμ_γ : Ψμ e μ γ hμ hgen γ = AdjoinRoot.root (tp μ) := by
  have := Ψμ_eval₂ e μ γ hμ hgen X
  rwa [eval₂_X, AdjoinRoot.mk_X] at this

include hμ hgen in
/-- **The degree count.** `[K[z]/(μ) : ℚ] = [E : ℚ]`, so `d · deg μ = [E : ℚ]`. -/
lemma d_mul_natDegree [Algebra ℚ E] : ClassCBase.d K * μ.natDegree = Module.finrank ℚ E := by
  have hμ0 : tp μ ≠ 0 := (Fact.out : Irreducible (tp μ)).ne_zero
  have h1 := ((RingEquiv.ofBijective (Φμ e μ γ hμ) (Φμ_bij e μ γ hμ hgen)).toRatAlgEquiv.toLinearEquiv).finrank_eq
  rw [← h1, ← Module.finrank_mul_finrank ℚ K (Kμ μ), finrank_K, (AdjoinRoot.powerBasis hμ0).finrank,
    AdjoinRoot.powerBasis_dim, CPolynomial.natDegree_toPoly]

end Psi

/-! ## Reading back over `K` -/

/-- **`backPoly` reads back**: `(Σ cᵢxⁱ)(τ θ) = τ y` for any `τ` extending `f` on `K`. -/
lemma eval₂_backPoly (π : Poly K) (w : PresW) (hw : checkPres π w = true) {R : Type} [CommRing R]
    (τ : NF (presField w) →+* R) (f : K →+* R) (hτ : ∀ k, τ (ιOf w k) = f k) (y : NF (presField w)) :
    (tp (backPoly π.natDegree w y)).eval₂ f (τ (NF.ofCPoly w.θ)) = τ y := by
  obtain ⟨hF, ι, hι, -, hback, -⟩ := checkPres_sound π w hw
  have hb := hback y
  rw [zipIdx_sum_eq, length_backOf] at hb
  conv_rhs => rw [← hb]
  rw [tp_backPoly, eval₂_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow, hι, hτ]

lemma aeval_backPoly (π : Poly K) (w : PresW) (hw : checkPres π w = true) {R : Type} [CommRing R] [Algebra K R]
    (τ : NF (presField w) →+* R) (hτ : ∀ k, τ (ιOf w k) = algebraMap K R k) (y : NF (presField w)) :
    Polynomial.aeval (τ (NF.ofCPoly w.θ)) (tp (backPoly (K := K) π.natDegree w y)) = τ y := by
  rw [Polynomial.aeval_def]; exact eval₂_backPoly π w hw τ _ hτ y

/-- `τ(evθ w p) = p(τ θ)`. -/
lemma map_evθ (π : Poly K) (w : PresW) (hw : checkPres π w = true) {R : Type} [CommRing R] [Algebra K R]
    (τ : NF (presField w) →+* R) (hτ : ∀ k, τ (ιOf w k) = algebraMap K R k) (p : Poly K) :
    τ (evθ w p) = Polynomial.aeval (τ (NF.ofCPoly w.θ)) (tp p) := by
  rw [evθ, list_sum_range, map_sum, aeval_eq_sum_range, CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, hτ, Algebra.smul_def, CPolynomial.coeff_toPoly]

/-- `evθ w π = 0` for a passing presentation of `π`. -/
lemma evθ_self (π : Poly K) (w : PresW) (hw : checkPres π w = true) : evθ w π = 0 := by
  have h := hw
  simp only [checkPres, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- The degree facts of a passing presentation. -/
lemma checkPres_deg (π : Poly K) (w : PresW) (hw : checkPres π w = true) :
    2 ≤ w.M.natDegree ∧ w.M.leadingCoeff = 1 ∧ w.M.natDegree = π.natDegree * ClassCBase.d K ∧
      (presField w).d = w.M.natDegree := by
  have h := hw
  simp only [checkPres, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hlc⟩, -⟩, hdeg⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hd, hlc, hdeg, by simp only [presField, hd, ↓reduceDIte]; rfl⟩

lemma presField_poly (w : PresW) (hd : 2 ≤ w.M.natDegree) (hlc : w.M.leadingCoeff = 1) :
    (presField w).poly = tp w.M := by
  simp only [presField, hd, ↓reduceDIte]; exact nfParams_poly w.M hd hlc

/-! ## The residue data -/

/-- **The residue data of a factor over `K[x]/(π)`.** -/
theorem resNF_facts (F : FactorSystem K) (n : ℕ) (π : Poly K) (hπ : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (w : PresW) (hw : checkPres π w = true) [Fact (Irreducible (presField w).poly)]
    (g : Poly (NF (presField w))) (hg : g.leadingCoeff = 1) (hgirr : Irreducible (tp g)) (hgn : g.natDegree ≤ n) :
    ∃ μ A B : Poly K, ∃ rg : List (Poly K), resNF F n π w g = (μ, A, B, rg) ∧
      μ.natDegree = π.natDegree * g.natDegree ∧ (tp μ).Monic ∧ Irreducible (tp μ) ∧
      ∃ σ : NF (presField w) →+* Kμ μ, (∀ k, σ (ιOf w k) = algebraMap K (Kμ μ) k) ∧
        σ (NF.ofCPoly w.θ) = ev μ A ∧ ((tp g).map σ).eval (ev μ B) = 0 ∧
        ∑ i ∈ Finset.range n, Polynomial.aeval (ev μ A) (tp (lget rg i)) * ev μ B ^ i = ev μ pXK := by
  classical
  have hgm : (tp g).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hg
  obtain ⟨-, ι₁, hι₁, hroot₁, hback₁, -⟩ := checkPres_sound π w hw
  set θ₁ : NF (presField w) := NF.ofCPoly w.θ with hθ₁
  by_cases hg1 : g.natDegree ≤ 1
  · -- linear: `μ = π`, `x(0) = x`, `y(0) = −g₀`
    have hdg : g.natDegree = 1 := by
      have := hgirr.natDegree_pos; rw [CPolynomial.natDegree_toPoly] at hg1; rw [CPolynomial.natDegree_toPoly]; omega
    haveI : Fact (Irreducible (tp π)) := ⟨hπirr⟩
    have hμ : (tp π).eval₂ ι₁ θ₁ = 0 := by rw [← eval_map]; exact hroot₁
    have hgen : ∀ y : NF (presField w), ∃ p : K[X], p.eval₂ ι₁ θ₁ = y := fun y =>
      ⟨_, eval₂_backPoly π w hw (RingHom.id _) ι₁ (fun k => (hι₁ k).symm) y⟩
    set Ψ := Ψμ ι₁ π θ₁ hμ hgen with hΨ
    have hσι : ∀ k, (Ψ : NF (presField w) →+* Kμ π) (ιOf w k) = algebraMap K (Kμ π) k := fun k => by
      rw [← hι₁]; exact Ψμ_e ι₁ π θ₁ hμ hgen k
    have hσθ : (Ψ : NF (presField w) →+* Kμ π) θ₁ = ev π pXK := by
      rw [ev_pX_root]; exact Ψμ_γ ι₁ π θ₁ hμ hgen
    refine ⟨π, pXK, backPoly π.natDegree w (-(g.coeff 0)),
      (List.range n).map fun i => if i = 0 then pXK else 0, by rw [resNF, if_pos hg1], by rw [hdg, mul_one],
      monic_of_lc hπ, hπirr, Ψ, hσι, hσθ, ?_, ?_⟩
    · have hB : ev π (backPoly π.natDegree w (-(g.coeff 0))) = (Ψ : NF (presField w) →+* Kμ π) (-(g.coeff 0)) := by
        rw [Risch.GC.K.ev_apply, ← AdjoinRoot.aeval_eq, ← ev_pX_root, ← hσθ]
        exact aeval_backPoly π w hw _ hσι _
      rw [hB, hgm.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly]; exact hdg), Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C, ← CPolynomial.coeff_toPoly, map_neg,
        neg_add_cancel]
    · rw [Finset.sum_eq_single 0]
      · rw [Risch.GC.K.lget_map_range _ (by omega), if_pos rfl, pow_zero, mul_one, pXK, CPolynomial.X_toPoly, aeval_X]
      · intro k hk hk0
        rw [Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hk), if_neg hk0, CPolynomial.toPoly_zero, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · -- `μ` the factor of `M₂` over `K` vanishing at `γ`
    have hg2 : 2 ≤ g.natDegree := by omega
    obtain ⟨hd₁, -, hdeg₁, hdM₁⟩ := checkPres_deg π w hw
    have hpos₁ : 0 < (presField w).d := (presField w).d_pos
    set w₂ := ClassCBase.pres (K₀ := NF (presField w)) g with hw₂def
    have hw₂ : checkPres g w₂ = true :=
      PresComplete.complete g hg hgirr (by
        show 2 ≤ g.natDegree * (presField w).d
        nlinarith)
    obtain ⟨hF₂, ι₂, hι₂, hroot₂, hback₂, -⟩ := checkPres_sound g w₂ hw₂
    haveI := hF₂
    obtain ⟨hd₂, hlc₂, hdeg₂, hdM₂⟩ := checkPres_deg g w₂ hw₂
    set e : K →+* NF (presField w₂) := ι₂.comp ι₁ with he
    set γ : NF (presField w₂) := NF.gen with hγ
    have hevE : ∀ q : Poly K, evE w w₂ q = (tp q).eval₂ e γ := fun q => by
      rw [evE, list_sum_range, eval₂_eq_sum_range, CPolynomial.natDegree_toPoly]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he, RingHom.comp_apply, hι₁, hι₂, CPolynomial.coeff_toPoly]
    have heQ : e.comp (algebraMap ℚ K) = algebraMap ℚ (NF (presField w₂)) := Subsingleton.elim _ _
    have hcast : ∀ p : PQ, (tp (castQ (K := K) p)).eval₂ e γ = NF.ofCPoly p := fun p => by
      rw [tp_castQ, eval₂_map, heQ, nf_ofCPoly_eval₂]
    -- a factor of `M₂` over `K` vanishes at `γ`
    have hM0 : castQ (K := K) w₂.M ≠ 0 := by
      intro h0
      have h1 := congrArg Polynomial.natDegree (tp_castQ (K := K) w₂.M)
      rw [h0, CPolynomial.toPoly_zero, natDegree_zero, natDegree_map, ← CPolynomial.natDegree_toPoly] at h1
      omega
    have hMz : (tp (castQ (K := K) w₂.M)).eval₂ e γ = 0 := by
      rw [hcast, nf_ofCPoly_eval₂, ← presField_poly w₂ hd₂ hlc₂]
      exact Risch.GC.C6a.eval₂_gen
    obtain ⟨hspec, -, hfac⟩ := F.spec _ hM0
    have hex : ∃ qe ∈ F.factor (castQ w₂.M), (fun qe : Poly K × ℕ => evE w w₂ qe.1 == 0) qe = true := by
      have h : (tp (CPolynomial.C (castQ (K := K) w₂.M).leadingCoeff *
          ((F.factor (castQ w₂.M)).map fun qe => qe.1 ^ qe.2).prod)).eval₂ e γ =
          (tp (castQ (K := K) w₂.M)).eval₂ e γ := by rw [hspec]
      rw [hMz, CPolynomial.toPoly_mul, eval₂_mul, CPolynomial.C_toPoly, eval₂_C] at h
      have hlc0 : e (castQ (K := K) w₂.M).leadingCoeff ≠ 0 := by
        rw [_root_.map_ne_zero, CPolynomial.leadingCoeff_toPoly]
        exact leadingCoeff_ne_zero.2 (fun h0 => hM0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))
      have hprod := (mul_eq_zero.1 h).resolve_left hlc0
      have htpP : ∀ l : List (Poly K × ℕ),
          (tp (l.map fun qe => qe.1 ^ qe.2).prod).eval₂ e γ = (l.map fun qe => ((tp qe.1).eval₂ e γ) ^ qe.2).prod := by
        intro l
        induction l with
        | nil => simp [CPolynomial.toPoly_one]
        | cons x l ih =>
          rw [List.map_cons, List.prod_cons, CPolynomial.toPoly_mul, eval₂_mul, ih, CPolynomial.toPoly_pow,
            eval₂_pow, List.map_cons, List.prod_cons]
      rw [htpP, List.prod_eq_zero_iff] at hprod
      obtain ⟨qe, hqe, h0⟩ := List.mem_map.1 hprod
      exact ⟨qe, hqe, by simp only [beq_iff_eq, hevE]; exact eq_zero_of_pow_eq_zero h0⟩
    obtain ⟨qe, hfind⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hqe := List.mem_of_find?_eq_some hfind
    have hqz : (tp qe.1).eval₂ e γ = 0 := by
      have := List.find?_some hfind; simp only [beq_iff_eq, hevE] at this; exact this
    obtain ⟨hqm, hqirr, -⟩ := hfac qe hqe
    set μ := qe.1 with hμdef
    haveI : Fact (Irreducible (tp μ)) := ⟨hqirr⟩
    have hμm : (tp μ).Monic := monic_of_lc hqm
    have hgen : ∀ y : NF (presField w₂), ∃ p : K[X], p.eval₂ e γ = y := by
      intro y
      refine ⟨∑ i : Fin (presField w₂).d, Polynomial.C ((NF.coord y i : ℚ) : K) * X ^ (i : ℕ), ?_⟩
      conv_rhs => rw [nf_repr y]
      rw [eval₂_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_ratCast, ratCast_eq_ofRat]
    set Ψ := Ψμ e μ γ hqz hgen with hΨ
    set σ : NF (presField w) →+* Kμ μ := (Ψ : NF (presField w₂) →+* Kμ μ).comp ι₂ with hσ
    have hσι : ∀ k, σ (ιOf w k) = algebraMap K (Kμ μ) k := fun k => by
      rw [← hι₁, hσ, RingHom.comp_apply]
      exact Ψμ_e e μ γ hqz hgen k
    have hΨc : ∀ p : PQ, Ψ (NF.ofCPoly p) = ev μ (castQ p) := fun p => by
      rw [← hcast, Risch.GC.K.ev_apply]; exact Ψμ_eval₂ e μ γ hqz hgen _
    refine ⟨μ, Risch.GC.nred μ (castQ (ιOf w₂ θ₁).toCPoly), Risch.GC.nred μ (castQ w₂.θ),
      (List.range n).map fun i => backPoly π.natDegree w ((backOf g.natDegree w₂ γ).getD i 0), ?_, ?_, hμm, hqirr,
      σ, hσι, ?_, ?_, ?_⟩
    · rw [resNF, if_neg hg1]
      simp only []
      rw [if_pos hw₂, hfind]
    · -- the degree: `d · deg μ = [NF M₂ : ℚ] = deg g · deg π · d`
      have h1 := d_mul_natDegree e μ γ hqz hgen
      rw [nf_finrank, hdM₂, hdeg₂] at h1
      have h2 : ClassCBase.d (NF (presField w)) = (presField w).d := rfl
      rw [h2, hdM₁, hdeg₁] at h1
      have hd := d_pos (K := K)
      have : ClassCBase.d K * μ.natDegree = ClassCBase.d K * (π.natDegree * g.natDegree) := by rw [h1]; ring
      exact Nat.eq_of_mul_eq_mul_left hd this
    · rw [ev_nred hμm, ← hΨc, Risch.GC.C6a.ofCPoly_toCPoly, ← hι₂]; rfl
    · rw [ev_nred hμm, ← hΨc, hσ, ← Polynomial.map_map,
        show Ψ (NF.ofCPoly w₂.θ) = (Ψ : NF (presField w₂) →+* Kμ μ) (NF.ofCPoly w₂.θ) from rfl, eval_map_apply,
        hroot₂, map_zero]
    · have hA : ev μ (Risch.GC.nred μ (castQ (ιOf w₂ θ₁).toCPoly)) = σ θ₁ := by
        rw [ev_nred hμm, ← hΨc, Risch.GC.C6a.ofCPoly_toCPoly, ← hι₂]; rfl
      have hB : ev μ (Risch.GC.nred μ (castQ w₂.θ)) = Ψ (NF.ofCPoly w₂.θ) := by rw [ev_nred hμm, ← hΨc]
      rw [hA, hB]
      have hb := hback₂ γ
      rw [zipIdx_sum_eq, length_backOf] at hb
      set c := backOf (K₀ := NF (presField w)) g.natDegree w₂ γ with hc
      have hterm : ∀ i ∈ Finset.range n, Polynomial.aeval (σ θ₁)
          (tp (lget ((List.range n).map fun i => backPoly (K := K) π.natDegree w (c.getD i 0)) i)) *
            Ψ (NF.ofCPoly w₂.θ) ^ i = Ψ (ι₂ (c.getD i 0) * (NF.ofCPoly w₂.θ) ^ i) := by
        intro i hi
        rw [Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hi), aeval_backPoly π w hw σ hσι, map_mul, map_pow]
        rfl
      rw [Finset.sum_congr rfl hterm, ← map_sum, ev_pX_root]
      rw [← Finset.sum_subset (Finset.range_subset_range.2 hgn) (fun i hi hni => by
        rw [List.getD_eq_default _ _ (by rw [hc, length_backOf (K := NF (presField w))]; simpa using hni), map_zero, zero_mul]), hb]
      exact Ψμ_γ e μ γ hqz hgen

end Risch.GK.M4.P6
