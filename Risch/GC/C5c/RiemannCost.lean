import Risch.GC.C5c.RiemannRev

/-!
# ADR 0065 C5c-2, L1d: one place costs at most its degree (§19.7)

`ℓ(E + P) ≤ ℓ(E) + deg P`, and `L(E + P)` is finite-dimensional when `L(E)` is (`ell_cost`).

The argument is generic over a Dedekind domain `R` with fraction field `L` (`cost_one`): with `u` of order `e + 1` at
`v`, every `z ∈ L(E + P)` has `ψ(z)·u` integral at `v`, so it is approximated mod `v` by some `a ∈ R`
(`exists_valuation_sub_lt_of_integer`). More than `dim_F R/v` elements independent modulo `L(E)` would have a
combination whose approximations sum into `v`; that combination then has order `≥ −e` at `v`, so lies in `L(E)`.
At a finite place `R = OC C`, `ψ = id`; at a place at infinity `R = OC C.atInf`, `ψ = φ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial

/-- In `ℤᵐ⁰`, `x < exp (e + 1)` gives `x ≤ exp e`. -/
lemma le_exp_of_lt_exp_add_one {x : WithZero (Multiplicative ℤ)} {e : ℤ} (h : x < WithZero.exp (e + 1)) :
    x ≤ WithZero.exp e := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

section Generic

variable {F V R L : Type*} [Field F] [AddCommGroup V] [Module F V]
  [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
  [Algebra F R] [Algebra F L] [IsScalarTower F R L]

/-- The key count: a family in `S'` independent modulo `S` has at most `dim_F R/v` members. -/
lemma card_le_of_indep_mod (v : HeightOneSpectrum R) [FiniteDimensional F (R ⧸ v.asIdeal)]
    (ψ : V →ₗ[F] L) (e : ℤ) (S S' : Submodule F V)
    (h1 : ∀ z ∈ S', v.valuation L (ψ z) ≤ WithZero.exp (e + 1))
    (h0 : ∀ z ∈ S', v.valuation L (ψ z) ≤ WithZero.exp e → z ∈ S)
    {ι : Type*} [Fintype ι] (z : ι → V) (hz : ∀ i, z i ∈ S')
    (hind : ∀ c : ι → F, ∑ i, c i • z i ∈ S → c = 0) :
    Fintype.card ι ≤ Module.finrank F (R ⧸ v.asIdeal) := by
  classical
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set u : L := π ^ (e + 1)
  have hu : v.valuation L u = WithZero.exp (-(e + 1)) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]; congr 1; simp
  have hu0 : u ≠ 0 := zpow_ne_zero _ hπ0
  -- approximations
  have happ : ∀ i, ∃ a : R, v.valuation L (algebraMap R L a - ψ (z i) * u) < 1 := fun i => by
    have hle : v.valuation L (ψ (z i) * u) ≤ 1 := by
      rw [map_mul, hu]
      calc _ ≤ WithZero.exp (e + 1) * WithZero.exp (-(e + 1)) := by gcongr; exact h1 _ (hz i)
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hle 1
    exact ⟨a, by simpa using ha⟩
  choose a ha using happ
  have hconst : ∀ c : F, v.valuation L (algebraMap F L c) ≤ 1 := fun c => by
    rw [IsScalarTower.algebraMap_apply F R L]; exact v.valuation_le_one _
  by_contra hlt
  push Not at hlt
  let T : (ι → F) →ₗ[F] R ⧸ v.asIdeal := Fintype.linearCombination F (fun i => Ideal.Quotient.mk v.asIdeal (a i))
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  apply hc0
  apply hind c
  -- the combination has order `≥ −e`
  refine h0 _ (Submodule.sum_mem _ fun i _ => S'.smul_mem _ (hz i)) ?_
  have hmem : ∑ i, c i • a i ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc
    rw [map_sum]
    simpa [Algebra.smul_def, Ideal.Quotient.mk_algebraMap] using hc
  have hA : v.valuation L (algebraMap R L (∑ i, c i • a i)) < 1 := (v.valuation_lt_one_iff_mem _).2 hmem
  have hdiff : v.valuation L (ψ (∑ i, c i • z i) * u - algebraMap R L (∑ i, c i • a i)) < 1 := by
    have : ψ (∑ i, c i • z i) * u - algebraMap R L (∑ i, c i • a i) =
        ∑ i, algebraMap F L (c i) * -(algebraMap R L (a i) - ψ (z i) * u) := by
      simp only [map_sum, LinearMap.map_smul, Finset.sum_mul, ← Finset.sum_sub_distrib, Algebra.smul_def,
        IsScalarTower.algebraMap_apply F R L, map_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul, Valuation.map_neg]
    calc _ ≤ 1 * v.valuation L (algebraMap R L (a i) - ψ (z i) * u) := by gcongr; exact hconst _
      _ < 1 := by rw [one_mul]; exact ha i
  have hlt1 : v.valuation L (ψ (∑ i, c i • z i) * u) < 1 := by
    have := Valuation.map_add_lt (v.valuation L) hdiff hA
    rwa [sub_add_cancel] at this
  rw [map_mul, hu] at hlt1
  apply le_exp_of_lt_exp_add_one
  have h' : v.valuation L (ψ (∑ i, c i • z i)) * WithZero.exp (-(e + 1)) * WithZero.exp (e + 1) <
      1 * WithZero.exp (e + 1) := mul_lt_mul_of_pos_right hlt1 (by simp)
  rwa [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one, one_mul] at h'

/-- **The cost of one step.** If `S ≤ S'`, `S` is finite-dimensional, every `z ∈ S'` has `ψ z` of order `≥ −(e+1)` at
`v`, and those of order `≥ −e` lie in `S`, then `S'` is finite-dimensional and `dim S' ≤ dim S + dim_F R/v`. -/
theorem cost_one (v : HeightOneSpectrum R) [FiniteDimensional F (R ⧸ v.asIdeal)]
    (ψ : V →ₗ[F] L) (e : ℤ) (S S' : Submodule F V) (hle : S ≤ S') (hS : FiniteDimensional F S)
    (h1 : ∀ z ∈ S', v.valuation L (ψ z) ≤ WithZero.exp (e + 1))
    (h0 : ∀ z ∈ S', v.valuation L (ψ z) ≤ WithZero.exp e → z ∈ S) :
    FiniteDimensional F S' ∧ Module.finrank F S' ≤ Module.finrank F S + Module.finrank F (R ⧸ v.asIdeal) := by
  classical
  set N : Submodule F S' := S.comap S'.subtype
  set d := Module.finrank F (R ⧸ v.asIdeal)
  have eN : N ≃ₗ[F] S := Submodule.comapSubtypeEquivOfLe hle
  -- independent families in the quotient have at most `d` members
  choose rep hrep using fun q : S' ⧸ N => Submodule.Quotient.mk_surjective N q
  have hQ : Module.rank F (S' ⧸ N) ≤ d := by
    refine rank_le fun s hs => ?_
    have hcard := card_le_of_indep_mod v ψ e S S' h1 h0 (ι := s) (fun i => (rep i : V)) (fun i => (rep i).2) ?_
    · simpa using hcard
    intro c hc
    have hmem : (∑ i : s, c i • rep i) ∈ N := by
      change ((∑ i : s, c i • rep i : S') : V) ∈ S
      simpa using hc
    have h0' : N.mkQ (∑ i : s, c i • rep i) = 0 := (Submodule.Quotient.mk_eq_zero N).2 hmem
    rw [map_sum] at h0'
    simp only [map_smul, Submodule.mkQ_apply, hrep] at h0'
    exact funext (Fintype.linearIndependent_iff.1 hs c h0')
  have hN : Module.rank F N < Cardinal.aleph0 := by
    rw [eN.rank_eq]; exact Module.rank_lt_aleph0 F S
  have hS' : Module.rank F S' < Cardinal.aleph0 := by
    rw [← Submodule.rank_quotient_add_rank N]
    exact Cardinal.add_lt_aleph0 (hQ.trans_lt (Cardinal.natCast_lt_aleph0)) hN
  have hfin : FiniteDimensional F S' := Module.rank_lt_aleph0_iff.1 hS'
  refine ⟨hfin, ?_⟩
  rw [← Submodule.finrank_quotient_add_finrank N, ← eN.finrank_eq, add_comm]
  gcongr
  exact Module.finrank_le_of_rank_le hQ

end Generic

/-! ## At the places of a GC/K curve -/

section Places

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

/-- Residue fields are finite over `F`. -/
instance finiteDimensional_quot (D : Curve F) [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc F) (FF D)] (v : HeightOneSpectrum (K.OC D)) :
    FiniteDimensional F (K.OC D ⧸ v.asIdeal) := by
  set p := v.asIdeal.under (Polynomial F)
  have hp0 : p ≠ ⊥ := Ideal.under_ne_bot (Polynomial F) v.ne_bot
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal p).principal
  have hg0 : g ≠ 0 := by rintro rfl; exact hp0 (by rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot])
  have : Module.Finite F (Polynomial F ⧸ Ideal.span {g}) := (AdjoinRoot.powerBasis hg0).finite
  have : Module.Finite F (Polynomial F ⧸ p) :=
    Module.Finite.equiv (Ideal.quotientEquivAlgOfEq F (hg.trans (Ideal.submodule_span_eq))).symm.toLinearEquiv
  have : v.asIdeal.LiesOver p := ⟨rfl⟩
  let _ : Algebra (Polynomial F ⧸ p) (K.OC D ⧸ v.asIdeal) := Ideal.Quotient.algebraOfLiesOver _ _
  have : IsScalarTower F (Polynomial F ⧸ p) (K.OC D ⧸ v.asIdeal) :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := Polynomial F ⧸ p) (A := K.OC D ⧸ v.asIdeal) fun a => rfl
  have : IsScalarTower (Polynomial F) (Polynomial F ⧸ p) (K.OC D ⧸ v.asIdeal) :=
    IsScalarTower.of_algebraMap_eq (R := Polynomial F) (S := Polynomial F ⧸ p) (A := K.OC D ⧸ v.asIdeal)
      fun a => rfl
  have : Module.Finite (Polynomial F ⧸ p) (K.OC D ⧸ v.asIdeal) :=
    Module.Finite.of_restrictScalars_finite (Polynomial F) _ _
  exact Module.Finite.trans (Polynomial F ⧸ p) _

variable (C) in
/-- `φ` as an `F`-linear map. -/
noncomputable def phiL : FF C →ₗ[F] FF C.atInf where
  toFun := K.phiInf C
  map_add' := map_add _
  map_smul' c z := by rw [Algebra.smul_def, Algebra.smul_def, map_mul, K.phiInf_const]; rfl

lemma val_inl (v : HeightOneSpectrum (K.OC C)) (z : FF C) : K.Place.val C (.inl v) z = v.valuation (FF C) z := rfl
lemma val_inr (w : K.InfPlace C) (z : FF C) :
    K.Place.val C (.inr w) z = w.1.valuation (FF C.atInf) (phiL C z) := rfl

lemma placeDeg_inl (v : HeightOneSpectrum (K.OC C)) :
    placeDeg C (.inl v) = Module.finrank F (K.OC C ⧸ v.asIdeal) := rfl
lemma placeDeg_inr' (w : K.InfPlace C) :
    placeDeg C (.inr w) = Module.finrank F (K.OC C.atInf ⧸ w.1.asIdeal) := rfl

lemma LSub_mono {D D' : K.Divisor C} (h : D ≤ D') : K.LSub C D ≤ K.LSub C D' := fun _ hz Q =>
  (hz Q).trans (WithZero.exp_le_exp.2 (h Q))


/-- **L1d.** `ℓ(E + P) ≤ ℓ(E) + deg P`, and `L(E + P)` is finite-dimensional when `L(E)` is. -/
theorem ell_cost (E : K.Divisor C) (P : K.Place C) (hE : FiniteDimensional F (K.LSub C E)) :
    FiniteDimensional F (K.LSub C (E + Finsupp.single P 1)) ∧
      Module.finrank F (K.LSub C (E + Finsupp.single P 1)) ≤ Module.finrank F (K.LSub C E) + placeDeg C P := by
  classical
  have hle : K.LSub C E ≤ K.LSub C (E + Finsupp.single P 1) :=
    LSub_mono fun Q => by
      rw [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hval : ∀ z ∈ K.LSub C (E + Finsupp.single P 1), K.Place.val C P z ≤ WithZero.exp (E P + 1) :=
    fun z hz => by have := hz P; rwa [Finsupp.add_apply, Finsupp.single_eq_same] at this
  have hback : ∀ z ∈ K.LSub C (E + Finsupp.single P 1), K.Place.val C P z ≤ WithZero.exp (E P) →
      z ∈ K.LSub C E := by
    intro z hz hP Q
    by_cases hQ : Q = P
    · subst hQ; exact hP
    · have := hz Q
      simpa [Finsupp.single_apply, Ne.symm hQ] using this
  rcases P with v | w
  · rw [placeDeg_inl]
    refine cost_one (F := F) (V := FF C) (R := K.OC C) (L := FF C) v LinearMap.id (E (.inl v)) _ _ hle hE (fun z hz => by rw [LinearMap.id_apply, ← val_inl]; exact hval z hz) ?_
    intro z hz h
    exact hback z hz (by rw [val_inl]; rwa [LinearMap.id_apply] at h)
  · rw [placeDeg_inr']
    have h := cost_one (F := F) (V := FF C) (R := K.OC C.atInf) (L := FF C.atInf) w.1 (phiL C) (E (.inr w))
      _ _ hle hE (fun z hz => by rw [← val_inr]; exact hval z hz)
      (fun z hz h => hback z hz (by rw [val_inr]; exact h))
    exact h

/-! ## Several steps -/

lemma deg_add (D₁ D₂ : K.Divisor C) : Divisor.deg C (D₁ + D₂) = Divisor.deg C D₁ + Divisor.deg C D₂ := by
  unfold Divisor.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

lemma deg_single (P : K.Place C) (k : ℤ) : Divisor.deg C (Finsupp.single P k) = k * placeDeg C P := by
  unfold Divisor.deg
  exact Finsupp.sum_single_index (zero_mul _)

lemma deg_zero : Divisor.deg C (0 : K.Divisor C) = 0 := by simp [Divisor.deg]

/-- The cost along a multiset of places. -/
lemma ell_cost_multiset (E : K.Divisor C) (hE : FiniteDimensional F (K.LSub C E)) :
    ∀ M : Multiset (K.Place C), FiniteDimensional F (K.LSub C (E + (M.map fun P => Finsupp.single P 1).sum)) ∧
      (Module.finrank F (K.LSub C (E + (M.map fun P => Finsupp.single P 1).sum)) : ℤ) ≤
        Module.finrank F (K.LSub C E) + Divisor.deg C (M.map fun P => Finsupp.single P 1).sum := by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.sum_zero, add_zero, deg_zero, add_zero]
    exact ⟨hE, le_refl _⟩
  | cons P M ih =>
    obtain ⟨hfin, hle⟩ := ih
    have h := ell_cost (E + (M.map fun P => Finsupp.single P 1).sum) P hfin
    rw [Multiset.map_cons, Multiset.sum_cons, add_comm (Finsupp.single P 1), ← add_assoc]
    refine ⟨h.1, ?_⟩
    rw [deg_add, deg_single]
    have := h.2
    omega

/-- A divisor `D ≥ 0` is a sum of single places. -/
lemma exists_multiset (D : K.Divisor C) (hD : 0 ≤ D) :
    ∃ M : Multiset (K.Place C), D = (M.map fun P => Finsupp.single P 1).sum := by
  classical
  let Φ : Multiset (K.Place C) →+ K.Divisor C :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun P => Finsupp.single P (1 : ℤ))
  refine ⟨∑ P ∈ D.support, Multiset.replicate (D P).toNat P, ?_⟩
  change D = Φ _
  rw [map_sum]
  conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  show _ = ((Multiset.replicate (D P).toNat P).map fun P => Finsupp.single P (1 : ℤ)).sum
  rw [Multiset.map_replicate, Multiset.sum_replicate, Finsupp.smul_single, nsmul_eq_mul, mul_one,
    Int.toNat_of_nonneg (hD P)]

/-- **L1d, several steps.** For `E ≤ E'` with `L(E)` finite-dimensional: `L(E')` is finite-dimensional and
`ℓ(E') ≤ ℓ(E) + deg (E' − E)`. -/
theorem ell_le_of_le {E E' : K.Divisor C} (h : E ≤ E') (hE : FiniteDimensional F (K.LSub C E)) :
    FiniteDimensional F (K.LSub C E') ∧
      (Module.finrank F (K.LSub C E') : ℤ) ≤ Module.finrank F (K.LSub C E) + Divisor.deg C (E' - E) := by
  obtain ⟨M, hM⟩ := exists_multiset (E' - E) (sub_nonneg.2 h)
  have := ell_cost_multiset E hE M
  rwa [← hM, add_sub_cancel] at this

/-- **L1d.** Every `L(D)` is finite-dimensional (`L(D) ⊆ L(D ⊔ 0)`, reached from `L(0)` one place at a time). -/
theorem finiteDimensional_LSub {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (D : K.Divisor C) : FiniteDimensional F (K.LSub C D) := by
  have h0 : FiniteDimensional F (K.LSub C 0) := by
    have := finiteDimensional_LSub_xInf hA 0
    rwa [zero_smul] at this
  have hD : (0 : K.Divisor C) ≤ D ⊔ 0 := le_sup_right
  have h1 := (ell_le_of_le hD h0).1
  exact Submodule.finiteDimensional_of_le (LSub_mono (le_sup_left : D ≤ D ⊔ 0))

end Places

end Risch.GC.C5c
