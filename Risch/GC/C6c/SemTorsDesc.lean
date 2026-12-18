import Risch.GC.C6c.SemDefs

/-!
# ADR 0065 C6c-6 (§28.17 F5): the descent of principality, generic

Class P's descent over `Kᵢ` (`principal_descent_PK`, `Risch/AlgC/M4/P8/DescKP.lean`), with its class-specific inputs
replaced by hypotheses, for any curve `C` over `K` and any embedding `E : FF C → L` fixing the constants through
`τ : K → Ck`:

* `ReadsAt`: over every place of a chart (`C` itself, or `C.atInf` through `phiInf`), every residue embedding is read
  by some `DPlace` (class P: its branch places; class C: C2's fibres, `SemTorsQ`);
* the coordinates of an element of `L` pole-free wherever `x` is (`hcoord`), up to a nonzero `H(x)`, `H ∈ K[x]`;
* the constants of `FF C` (`hkc`): no poles means `K`.

Then CL at every place (`cl_gen`), a `DPlace` over every place (`surj_gen`), the constants of `L` (`const_gen`), and
the descent (`principal_descent_gen`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 IsDedekindDomain
open scoped Differential

section Gen

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- A `DPlace` over the place `v` of a chart `ψ : FF C ≃ FF D`, with index `e` (an untrusted helper). -/
def DOverV {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (q : DPlace Ck L) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF C) (j : ℤ), a ≠ 0 → v.valuation (FF D) (ψ a) = WithZero.exp (-j) →
    (q.φ (E a)).order = (e : ℤ) * j

/-- Every residue embedding of the chart place `v` (over `τ`) is read by a `DPlace` over `v` (an untrusted helper). -/
def ReadsAt {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) : Prop :=
  ∀ σ : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* Ck,
    (∀ c : K, σ (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c))) = τ c) →
    ∃ (q : DPlace Ck L) (e : ℕ), DOverV E ψ v q e ∧ ∀ c : Risch.GC.K.OC D,
      (0 : WithTop ℤ) ≤ (q.φ (E (ψ.symm c))).orderTop ∧
        (q.φ (E (ψ.symm c))).coeff 0 = σ (Ideal.Quotient.mk v.asIdeal c)

/-- A `DPlace` over a place of `C` with index `e`, for any embedding `E` (`DOverC` and `DOverK` are instances). -/
def DOverG (E : FF C →+* L) (q : DPlace Ck L) (P : Risch.GC.K.Place C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF C) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val C P a = WithZero.exp (-j) →
    (q.φ (E a)).order = (e : ℤ) * j

lemma dOverG_inl (E : FF C →+* L) (q : DPlace Ck L) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (e : ℕ) :
    DOverG E q (.inl v) e ↔ DOverV E (RingEquiv.refl _) v q e := Iff.rfl

lemma dOverG_inr (E : FF C →+* L) (q : DPlace Ck L) (w : Risch.GC.K.InfPlace C) (e : ℕ) :
    DOverG E q (.inr w) e ↔ DOverV E (Risch.GC.K.phiInf C) w.1 q e := Iff.rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- **CL at a chart place** (`cl_finK_P`/`cl_infK_P` with the reading hypothesis). -/
theorem cl_gen {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hR : ReadsAt E ψ τ v)
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF C) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * E (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverV E ψ v q e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * E (a j))).order) :
    ∀ j, v.valuation (FF D) (ψ (a j)) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => v.valuation (FF D) (ψ (a j))) hne
  have hlt0 : WithZero.exp (-k) < v.valuation (FF D) (ψ (a j0)) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : v.valuation (FF D) (ψ (a j0)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
  set m : ℤ := -WithZero.log (v.valuation (FF D) (ψ (a j0))) with hm
  have hvm : v.valuation (FF D) (ψ (a j0)) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF C := fun j => a j / a j0 with hb
  have hbv : ∀ j, v.valuation (FF D) (ψ (b j)) ≤ 1 := fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    rw [hb, map_div₀, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => v.exists_primeCompl_mul_eq_of_integer (K := FF D) (ψ (b j)) (hbv j)
  have := v.isMaximal
  let _ : Field (Risch.GC.K.OC D ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC D) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC D ⧸ v.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC D) inferInstance inferInstance
  have : Module.Finite K (Risch.GC.K.OC D ⧸ v.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC D ⧸ v.asIdeal)
  let _ : Algebra K Ck := τ.toAlgebra
  set mk := Ideal.Quotient.mk v.asIdeal
  have hd0 : ∀ j, mk (d j : Risch.GC.K.OC D) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → Risch.GC.K.OC D ⧸ v.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (Risch.GC.K.OC D ⧸ v.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* Ck)
        (mk (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c))) = τ c := by
      intro c
      have e1 : mk (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c)) =
          algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC D),
          Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, hval⟩ := hR σ hστ
    have hrd : ∀ j, q.φ (E (b j)) = q.φ (E (ψ.symm (ψ (b j)))) := fun j => by
      rw [RingEquiv.symm_apply_apply]
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (E (b j))).orderTop ∧
        (q.φ (E (b j))).coeff 0 = σ (γ j) := fun j => by
      rw [hrd j]
      have hm' : q.φ (E (ψ.symm (ψ (b j)))) * q.φ (E (ψ.symm ((d j : Risch.GC.K.OC D) : FF D))) =
          q.φ (E (ψ.symm ((n j : Risch.GC.K.OC D) : FF D))) := by
        rw [← map_mul, ← map_mul, ← map_mul]; exact congrArg (fun z => q.φ (E (ψ.symm z))) (hnd j)
      obtain ⟨h1, h2⟩ := hval (d j)
      obtain ⟨h3, h4⟩ := hval (n j)
      have hσd : σ (mk (d j)) ≠ 0 := fun h0 => hd0 j (σ.toRingHom.injective (by
        rw [map_zero]; exact h0))
      obtain ⟨h5, h6⟩ := nn_div_of_mul hm' h1 (by rw [h2]; exact hσd) h3
      exact ⟨h5, by rw [h6, h2, h4, hγ, map_div₀]; rfl⟩
    have hU : ∑ j, algebraMap Ck L (β j) * E (a j) = E (a j0) * ∑ j, algebraMap Ck L (β j) * E (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hea : E (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
      rw [hb, map_div₀]; field_simp
    have hU0 : ∑ j, algebraMap Ck L (β j) * E (b j) ≠ 0 := by
      intro h0; rw [hU, h0, mul_zero] at hu; exact hu rfl
    have hφa : q.φ (E (a j0)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
    have hφU : q.φ (∑ j, algebraMap Ck L (β j) * E (b j)) ≠ 0 := (_root_.map_ne_zero _).2 hU0
    have hord := h q e hD
    rw [hU, map_mul, HahnSeries.order_mul hφa hφU, hD.2 (a j0) m ha0 hvm] at hord
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
    have hpos : 1 ≤ (q.φ (∑ j, algebraMap Ck L (β j) * E (b j))).order := by nlinarith
    have hφsum : q.φ (∑ j, algebraMap Ck L (β j) * E (b j)) = ∑ j, HahnSeries.C (β j) * q.φ (E (b j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, q.φ_C]
    have hterm : ∀ j, (0 : WithTop ℤ) ≤ (HahnSeries.C (β j) * q.φ (E (b j))).orderTop ∧
        (HahnSeries.C (β j) * q.φ (E (b j))).coeff 0 = β j * σ (γ j) := fun j => by
      have hC := nn_C (β j)
      exact ⟨nonneg_mul hC.1 (hbj j).1, by rw [coeff_zero_mul hC.1 (hbj j).1, hC.2, (hbj j).2]⟩
    have hs := nn_sum Finset.univ _ fun j _ => (hterm j).1
    have hc0 : (q.φ (∑ j, algebraMap Ck L (β j) * E (b j))).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hφsum, hs.2] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2.symm
  -- sum over the embeddings: traces
  have htr : ∑ j, τ (Algebra.trace K (Risch.GC.K.OC D ⧸ v.asIdeal) (γ j)) * β j = 0 := by
    have h1 : ∑ σ : (Risch.GC.K.OC D ⧸ v.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := K), mul_comm]
    rfl
  have hz := hβ _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, map_one, one_mul] at h1
    have h2 : (d j0 : Risch.GC.K.OC D) = n j0 :=
      (IsFractionRing.injective (Risch.GC.K.OC D) (FF D)) h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : Risch.GC.K.OC D ⧸ v.asIdeal) = algebraMap K _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz

set_option synthInstance.maxHeartbeats 200000 in
/-- **A `DPlace` over every chart place** (`dplace_surjK_P`, from the reading hypothesis). -/
theorem surj_gen {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hR : ReadsAt E ψ τ v) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOverV E ψ v q e := by
  have := v.isMaximal
  let _ : Field (Risch.GC.K.OC D ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC D) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC D ⧸ v.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC D) inferInstance inferInstance
  have : Module.Finite K (Risch.GC.K.OC D ⧸ v.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC D ⧸ v.asIdeal)
  have : Algebra.IsAlgebraic K (Risch.GC.K.OC D ⧸ v.asIdeal) := Algebra.IsAlgebraic.of_finite K _
  let _ : Algebra K Ck := τ.toAlgebra
  let σ : (Risch.GC.K.OC D ⧸ v.asIdeal) →ₐ[K] Ck := IsAlgClosed.lift
  have hστ : ∀ c : K, (σ : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* Ck)
      (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c))) = τ c := by
    intro c
    have e1 : Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c)) =
        algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal) c := by
      rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC D),
        Polynomial.algebraMap_eq]
    rw [e1]
    exact σ.commutes c
  obtain ⟨q, e, hD, -⟩ := hR σ hστ
  exact ⟨q, e, hD⟩

/-- `E` on `K[x]`: evaluation at `X` through `τ`. -/
lemma E_poly (E : FF C →+* L) (τ : K →+* Ck) (xL : L)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c)) (hEx : E (xF C) = xL)
    (p : K[X]) : E (algebraMap K[X] (FF C) p) = p.eval₂ ((algebraMap Ck L).comp τ) xL := by
  have h : E.comp (algebraMap K[X] (FF C)) = Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) xL := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]; exact hE c
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rw [← Risch.GC.K.xF_eq_algebraMap]; exact hEx
  exact congrArg (fun g : K[X] →+* L => g p) h

/-- At a `DPlace` over an infinite place, `x` has negative order. -/
lemma neg_order_inf (E : FF C →+* L) (xL : L) (hEx : E (xF C) = xL) (q : DPlace Ck L)
    (w : Risch.GC.K.InfPlace C) {e : ℕ} (hD : DOverG E q (.inr w) e) : (q.φ xL).order < 0 := by
  have hX : algebraMap K[X] (Risch.GC.K.OC C.atInf) Polynomial.X ∈ w.1.asIdeal := w.2
  have hlt := (w.1.valuation_lt_one_iff_mem (K := FF C.atInf) _).2 hX
  have hx0 : xF C ≠ 0 := by
    rw [Risch.GC.K.xF_eq_algebraMap]; intro h0
    exact X_ne_zero (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hxval : Risch.GC.K.Place.val C (.inr w) (xF C) =
      (w.1.valuation (FF C.atInf) (algebraMap K[X] (FF C.atInf) Polynomial.X))⁻¹ := by
    simp only [Risch.GC.K.Place.val]
    rw [Risch.GC.K.phiInf_xF, map_inv₀, Risch.GC.K.xF_eq_algebraMap (C := C.atInf)]
  have hne : Risch.GC.K.Place.val C (.inr w) (xF C) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]
    exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx0)
  have hX0 : w.1.valuation (FF C.atInf) (algebraMap K[X] (FF C.atInf) Polynomial.X) ≠ 0 := by
    rw [hxval] at hne; exact fun h0 => hne (by rw [h0, inv_zero])
  have hgt : 1 < Risch.GC.K.Place.val C (.inr w) (xF C) := by
    rw [hxval]; exact (one_lt_inv₀ (zero_lt_iff.2 hX0)).2 hlt
  have hxord := hD.2 (xF C) (-WithZero.log (Risch.GC.K.Place.val C (.inr w) (xF C))) hx0
    (by rw [neg_neg, WithZero.exp_log hne])
  rw [hEx] at hxord
  have hlog : 0 < WithZero.log (Risch.GC.K.Place.val C (.inr w) (xF C)) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hgt
  rw [hxord]; have : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  nlinarith

/-- **The decomposition** (`exists_decompK` for any elements `bₖ`): `Σ Pₖ(x)·E(bₖ)` with `Pₖ ∈ Ck[x]` is
`Σⱼ βⱼ·E(wⱼ)` with the `βⱼ` linearly independent over `K` (through `τ`) and `wⱼ ∈ FF C`. -/
lemma decomp_gen (E : FF C →+* L) (τ : K →+* Ck) (xL : L)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c)) (hEx : E (xF C) = xL)
    {m : ℕ} (P : Fin m → Ck[X]) (bb : Fin m → FF C) :
    ∃ (r : ℕ) (β : Fin r → Ck) (_ : ∀ g : Fin r → K, ∑ j, τ (g j) * β j = 0 → ∀ j, g j = 0)
      (w : Fin r → FF C), ∑ k, aeval xL (P k) * E (bb k) = ∑ j, algebraMap Ck L (β j) * E (w j) := by
  classical
  let _ : Algebra K Ck := τ.toAlgebra
  set hb := Module.Basis.ofVectorSpace K Ck
  set supp : Finset (Module.Basis.ofVectorSpaceIndex K Ck) := Finset.univ.biUnion fun k =>
    (P k).support.biUnion fun i => (hb.repr ((P k).coeff i)).support with hsupp
  set e : Fin supp.card ≃ supp := supp.equivFin.symm
  set β : Fin supp.card → Ck := fun j => hb (e j)
  have hβ : LinearIndependent K β :=
    hb.linearIndependent.comp (fun j => ((e j : supp) : Module.Basis.ofVectorSpaceIndex K Ck))
      (fun j₁ j₂ h => e.injective (Subtype.ext h))
  set c : Fin supp.card → Fin m → K[X] := fun j k =>
    ∑ i ∈ (P k).support, Polynomial.C (hb.repr ((P k).coeff i) (e j)) * X ^ i
  have hexp : ∀ k i, (P k).coeff i = ∑ j, (hb.repr ((P k).coeff i) (e j)) • β j := by
    intro k i
    by_cases hi : i ∈ (P k).support
    · conv_lhs => rw [← hb.linearCombination_repr ((P k).coeff i), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _ (s := supp) ?_ (fun a r => r • hb a) (fun _ _ => zero_smul _ _)]
      · rw [← Finset.sum_coe_sort supp]
        exact (Equiv.sum_comp e (fun a : supp => (hb.repr ((P k).coeff i) a) • hb a)).symm
      · intro a ha
        exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, hi, ha⟩⟩
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]; simp
  have hcc : ∀ j k i, (c j k).coeff i =
      if i ∈ (P k).support then hb.repr ((P k).coeff i) (e j) else 0 := by
    intro j k i
    simp only [c, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_ite_eq (P k).support i _
  have hbk : ∀ k, P k = ∑ j, Polynomial.C (β j) * (c j k).map τ := by
    intro k
    ext i
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, hcc]
    by_cases hm : i ∈ (P k).support
    · conv_lhs => rw [hexp k i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos hm, Algebra.smul_def]; rw [mul_comm]; rfl
    · rw [Polynomial.notMem_support_iff.1 hm]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg hm, map_zero, mul_zero]
  refine ⟨supp.card, β, fun g hg j => ?_, fun j => ∑ k, algebraMap K[X] (FF C) (c j k) * bb k, ?_⟩
  · have hg' : ∑ j, g j • β j = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]; rfl
    exact (Fintype.linearIndependent_iff.1 hβ) g hg' j
  simp_rw [map_sum, map_mul, E_poly E τ xL hE hEx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hbk k, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, aeval_def, eval₂_map]
  ring

/-- A `DPlace` that sees `FF C` lies over a place of `C` (M2's `dplace_over_gen`). -/
lemma dover_gen (E : FF C →+* L) (τ : K →+* Ck)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c)) (q : DPlace Ck L)
    (hq : ∃ a : FF C, a ≠ 0 ∧ (q.φ (E a)).order ≠ 0) : ∃ (P : Risch.GC.K.Place C) (e : ℕ), DOverG E q P e := by
  obtain ⟨Q, k, hk, h⟩ := dplace_over_gen K E τ hE q hq
  exact ⟨Q, k, hk, h⟩

/-- A `DPlace` over every place (from the readings). -/
lemma surj_place (E : FF C →+* L) (τ : K →+* Ck)
    (hfin : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), ReadsAt E (RingEquiv.refl (FF C)) τ v)
    (hinf : ∀ w : Risch.GC.K.InfPlace C, ReadsAt E (Risch.GC.K.phiInf C) τ w.1)
    (P : Risch.GC.K.Place C) : ∃ (q : DPlace Ck L) (e : ℕ), DOverG E q P e := by
  rcases P with v | w
  · obtain ⟨q, e, h⟩ := surj_gen E _ τ v (hfin v); exact ⟨q, e, h⟩
  · obtain ⟨q, e, h⟩ := surj_gen E _ τ w.1 (hinf w); exact ⟨q, e, h⟩

/-- CL at every place (from the readings). -/
lemma cl_place (E : FF C →+* L) (τ : K →+* Ck)
    (hfin : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), ReadsAt E (RingEquiv.refl (FF C)) τ v)
    (hinf : ∀ w : Risch.GC.K.InfPlace C, ReadsAt E (Risch.GC.K.phiInf C) τ w.1)
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF C) (P : Risch.GC.K.Place C) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * E (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverG E q P e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * E (a j))).order) :
    ∀ j, Risch.GC.K.Place.val C P (a j) ≤ WithZero.exp (-k) := by
  rcases P with v | w
  · exact cl_gen E _ τ v (hfin v) β hβ a k hu h
  · exact cl_gen E _ τ w.1 (hinf w) β hβ a k hu h

/-- `E` on the constants. -/
lemma E_const (E : FF C →+* L) (τ : K →+* Ck)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c)) (c : K) :
    E (algebraMap K (FF C) c) = algebraMap Ck L (τ c) := by
  rw [IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]; exact hE c

/-- **The constants of `L`**: an element without poles at any `DPlace` is a constant (from the coordinates, the
decomposition, CL at every place and the constants of `FF C`). -/
theorem const_gen (E : FF C →+* L) (τ : K →+* Ck) (xL : L)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c)) (hEx : E (xF C) = xL)
    (hfin : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), ReadsAt E (RingEquiv.refl (FF C)) τ v)
    (hinf : ∀ w : Risch.GC.K.InfPlace C, ReadsAt E (Risch.GC.K.phiInf C) τ w.1)
    (hcoord : ∀ z : L, (∀ q : DPlace Ck L, 0 ≤ (q.φ xL).order → 0 ≤ (q.φ z).order) →
      ∃ (H : K[X]) (m : ℕ) (bb : Fin m → FF C) (P : Fin m → Ck[X]), H ≠ 0 ∧
        E (algebraMap K[X] (FF C) H) * z = ∑ k, aeval xL (P k) * E (bb k))
    (hkc : ∀ a : FF C, (∀ P, Risch.GC.K.Place.val C P a ≤ 1) → ∃ c : K, a = algebraMap K (FF C) c)
    (t : L) (ht : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order) : ∃ c : Ck, t = algebraMap Ck L c := by
  classical
  by_cases ht0 : t = 0
  · exact ⟨0, by rw [ht0, map_zero]⟩
  obtain ⟨H, m, bb, P, hH, heq⟩ := hcoord t fun q _ => ht q
  obtain ⟨r, β, hβ, w, hw⟩ := decomp_gen E τ xL hE hEx P bb
  set HF := algebraMap K[X] (FF C) H with hHF
  have hHF0 : HF ≠ 0 := fun h0 => hH (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hEH : E HF ≠ 0 := (_root_.map_ne_zero _).2 hHF0
  set a : Fin r → FF C := fun j => w j / HF with ha
  have hta : t = ∑ j, algebraMap Ck L (β j) * E (a j) := by
    have : t = (∑ j, algebraMap Ck L (β j) * E (w j)) / E HF := by
      rw [← hw, ← heq]; field_simp
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; simp only; rw [map_div₀]; ring
  have hsum0 : ∑ j, algebraMap Ck L (β j) * E (a j) ≠ 0 := hta ▸ ht0
  have hCL : ∀ P j, Risch.GC.K.Place.val C P (a j) ≤ 1 := by
    intro P j
    have := cl_place E τ hfin hinf β hβ a P 0 hsum0 (fun q e _ => by rw [← hta, mul_zero]; exact ht q) j
    rwa [neg_zero, WithZero.exp_zero] at this
  choose c hc using fun j => hkc (a j) (fun P => hCL P j)
  refine ⟨∑ j, β j * τ (c j), ?_⟩
  rw [hta, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j, E_const E τ hE, map_mul]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The descent** (`principal_descent_PK` with its class-specific inputs as hypotheses): `u` with
`ord_q u = e·D(P)` over every place (and `0` where nothing is seen) makes `D` principal. -/
theorem principal_descent_gen (E : FF C →+* L) (τ : K →+* Ck) (xL : L)
    (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c)) (hEx : E (xF C) = xL)
    (hfin : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), ReadsAt E (RingEquiv.refl (FF C)) τ v)
    (hinf : ∀ w : Risch.GC.K.InfPlace C, ReadsAt E (Risch.GC.K.phiInf C) τ w.1)
    (hcoord : ∀ z : L, (∀ q : DPlace Ck L, 0 ≤ (q.φ xL).order → 0 ≤ (q.φ z).order) →
      ∃ (H : K[X]) (m : ℕ) (bb : Fin m → FF C) (P : Fin m → Ck[X]), H ≠ 0 ∧
        E (algebraMap K[X] (FF C) H) * z = ∑ k, aeval xL (P k) * E (bb k))
    (hkc : ∀ a : FF C, (∀ P, Risch.GC.K.Place.val C P a ≤ 1) → ∃ c : K, a = algebraMap K (FF C) c)
    (D : Risch.GC.K.Divisor C) (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Risch.GC.K.Place C) (e : ℕ), DOverG E q P e → (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF C, a ≠ 0 → (q.φ (E a)).order = 0) → (q.φ u).order = 0) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := exists_deltaK D
  set δF := algebraMap K[X] (FF C) δ with hδF
  have hδF0 : δF ≠ 0 := fun h0 => hδ0 (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hEδ : E δF ≠ 0 := (_root_.map_ne_zero _).2 hδF0
  have hvne : ∀ (P : Risch.GC.K.Place C) (a : FF C), a ≠ 0 → Risch.GC.K.Place.val C P a ≠ 0 := fun P a ha => by
    rcases P with v | w
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ha
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha)
  have hDO : ∀ (q : DPlace Ck L) (P : Risch.GC.K.Place C) (e : ℕ), DOverG E q P e → ∀ a : FF C, a ≠ 0 →
      (q.φ (E a)).order = (e : ℤ) * (-WithZero.log (Risch.GC.K.Place.val C P a)) :=
    fun q P e hD a ha => hD.2 a _ ha (by rw [neg_neg, WithZero.exp_log (hvne P a ha)])
  have hφu : ∀ q : DPlace Ck L, q.φ u ≠ 0 := fun q => (_root_.map_ne_zero _).2 hu
  -- `z = δ·u` has order `≥ 0` wherever `x` has
  set z := E δF * u with hz
  have hzo : ∀ q : DPlace Ck L, 0 ≤ (q.φ xL).order → 0 ≤ (q.φ z).order := by
    intro q hx
    have hφδ : q.φ (E δF) ≠ 0 := (_root_.map_ne_zero _).2 hEδ
    rw [hz, map_mul, HahnSeries.order_mul hφδ (hφu q)]
    by_cases hseen : ∃ a : FF C, a ≠ 0 ∧ (q.φ (E a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dover_gen E τ hE q hseen
      rcases P with v | w
      · rw [hDO q _ e hD δF hδF0, hord q _ e hD]
        have h1 := hδ v
        rw [← WithZero.exp_log (hvne _ δF hδF0), WithZero.exp_le_exp] at h1
        have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
        nlinarith
      · exfalso
        have := neg_order_inf E xL hEx q w hD
        omega
    · push Not at hseen
      rw [hseen δF hδF0, hunseen q hseen, add_zero]
  obtain ⟨H, m, bb, P, hH, heq⟩ := hcoord z hzo
  obtain ⟨r, β, hβ, w, hw⟩ := decomp_gen E τ xL hE hEx P bb
  set HF := algebraMap K[X] (FF C) H with hHF
  have hHF0 : HF ≠ 0 := fun h0 => hH (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hEH : E HF ≠ 0 := (_root_.map_ne_zero _).2 hHF0
  set a : Fin r → FF C := fun j => w j / (HF * δF) with ha
  have hua : u = ∑ j, algebraMap Ck L (β j) * E (a j) := by
    have : u = (∑ j, algebraMap Ck L (β j) * E (w j)) / (E HF * E δF) := by
      rw [← hw, ← heq, hz]; field_simp
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; simp only; rw [map_div₀, map_mul]; ring
  have hsum0 : ∑ j, algebraMap Ck L (β j) * E (a j) ≠ 0 := hua ▸ hu
  -- CL at every place
  have hCL : ∀ P j, Risch.GC.K.Place.val C P (a j) ≤ WithZero.exp (-D P) := fun P =>
    cl_place E τ hfin hinf β hβ a P (D P) hsum0 fun q e hD => by rw [← hua, hord q P e hD]
  -- some `a j` is nonzero
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hsum0 (Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  obtain ⟨j0, ha0⟩ := hex
  -- `a/u` has no poles, so it is a constant
  have hEa : E (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
  set t := E (a j0) / u with ht
  have ht0 : t ≠ 0 := div_ne_zero hEa hu
  have htu : ∀ q : DPlace Ck L, (q.φ (E (a j0))).order = (q.φ t).order + (q.φ u).order := by
    intro q
    have : E (a j0) = t * u := by rw [ht]; field_simp
    rw [this, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 ht0) (hφu q)]
  have hnn : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order := by
    intro q
    have h1 := htu q
    by_cases hseen : ∃ a : FF C, a ≠ 0 ∧ (q.φ (E a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dover_gen E τ hE q hseen
      rw [hDO q P e hD _ ha0, hord q P e hD] at h1
      have h2 := hCL P j0
      rw [← WithZero.exp_log (hvne _ _ ha0), WithZero.exp_le_exp] at h2
      have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
      nlinarith
    · push Not at hseen
      rw [hseen _ ha0, hunseen q hseen] at h1
      omega
  obtain ⟨cst, hcst⟩ := const_gen E τ xL hE hEx hfin hinf hcoord hkc t hnn
  have ht_ord : ∀ q : DPlace Ck L, (q.φ t).order = 0 := by
    intro q; rw [hcst, q.φ_C, HahnSeries.order_C]
  refine ⟨a j0, ha0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  obtain ⟨q, e, hD⟩ := surj_place E τ hfin hinf P
  have h1 := htu q
  rw [hDO q P e hD _ ha0, hord q P e hD, ht_ord q, zero_add] at h1
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  have h2 : -WithZero.log (Risch.GC.K.Place.val C P (a j0)) = D P :=
    mul_left_cancel₀ (show (e : ℤ) ≠ 0 by omega) h1
  rw [← WithZero.exp_log (hvne _ _ ha0), ← h2, neg_neg]

end Gen

end Risch.GC.C6c
