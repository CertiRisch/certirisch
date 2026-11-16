import Risch.GCInt.Coords

/-!
# ADR 0032 stage GI4: GI-S5, steps E–G — descent to ADR 0029's `L(D)` over `ℚ`

* `descent_coeff`: if `Σ_s γ_s ρ_θ(c_s) = 0` at every root `θ ∈ Ck` of `μ`, with the `γ_s`
  `ℚ`-linearly independent, then every `c_s = 0` (the power basis of `ℚ(θ)`, and a polynomial of
  degree `< deg μ` with `deg μ` roots).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

section Descent

variable {Ck : Type*} [Field Ck] [CharZero Ck]

/-- **Descent of a linear relation.** -/
lemma descent_coeff {μ : PQ} (hμ : (tp μ).Monic) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (rts : Finset Ck) (hrts : ∀ θ ∈ rts, (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (hcard : rts.card = (tp μ).natDegree) (c : ι → AdjoinRoot (tp μ))
    (h : ∀ θ (hθ : θ ∈ rts), ∑ s, γ s * AdjoinRoot.lift (algebraMap ℚ Ck) θ (hrts θ hθ) (c s) = 0) :
    ∀ s, c s = 0 := by
  classical
  set pb := AdjoinRoot.powerBasis' hμ
  set q : ι → Fin pb.dim → ℚ := fun s => pb.basis.repr (c s)
  have hc : ∀ s, c s = ∑ k, q s k • AdjoinRoot.root (tp μ) ^ (k : ℕ) := fun s => by
    conv_lhs => rw [← pb.basis.sum_repr (c s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  by_cases hd0 : pb.dim = 0
  · intro s
    rw [hc s]
    exact Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
  -- the polynomial `g = Σ_k (Σ_s γ_s q_sk) Xᵏ`
  set g : Ck[X] := ∑ k : Fin pb.dim, Polynomial.C (∑ s, γ s * (q s k : Ck)) * X ^ (k : ℕ)
  have hg : ∀ θ ∈ rts, g.eval θ = 0 := by
    intro θ hθ
    rw [← h θ hθ]
    simp only [g, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc s, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of]
    simp only [eq_ratCast]
    ring
  have hdeg : g.natDegree < Fintype.card rts := by
    rw [Fintype.card_coe, hcard, ← AdjoinRoot.powerBasis'_dim hμ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := pb.dim - 1) _ _ fun k _ => ?_) ?_
    · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt k.2)
    · show pb.dim - 1 < pb.dim
      omega
  have hg0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero g (f := fun θ : rts => (θ : Ck))
    Subtype.val_injective (fun θ => hg θ θ.2) hdeg
  -- read off the coefficients
  have hqk : ∀ k : Fin pb.dim, ∑ s, γ s * (q s k : Ck) = 0 := by
    intro k
    have := congrArg (Polynomial.coeff · k) hg0
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single k (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at this
    exact this
  have hq0 : ∀ s k, q s k = 0 := by
    intro s k
    have := Fintype.linearIndependent_iff.1 hγ (fun s => q s k) (by
      rw [← hqk k]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.smul_def, mul_comm])
    exact this s
  intro s
  rw [hc s]
  exact Finset.sum_eq_zero fun k _ => by rw [hq0, zero_smul]

/-- **Descent of an order bound.** If at every root `θ` the combination `Σ_s γ_s ρ_θ(f_s)` has no
coefficient below `b`, then no `f_s` has one. -/
lemma descent_order {μ : PQ} (hμ : (tp μ).Monic) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (rts : Finset Ck) (hrts : ∀ θ ∈ rts, (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (hcard : rts.card = (tp μ).natDegree) (f : ι → LaurentSeries (AdjoinRoot (tp μ))) (b : ℤ)
    (h : ∀ θ (hθ : θ ∈ rts) (n : ℤ), n < b →
      (∑ s, HahnSeries.C (γ s) * lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ (hrts θ hθ)) (f s)).coeff n = 0) :
    ∀ s (n : ℤ), n < b → (f s).coeff n = 0 := by
  intro s n hn
  refine descent_coeff hμ γ hγ rts hrts hcard (fun s => (f s).coeff n) (fun θ hθ => ?_) s
  have := h θ hθ n hn
  rw [HahnSeries.coeff_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, lmap_coeff]

end Descent

/-- A height-one prime containing a listed `π` is one of the fibre's places (S8's completeness). -/
lemma fin_listed {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : checkMaxAt C B mc = true) {fw : FibreW} (hfw : checkFibre C B fw = true)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hπ : algebraMap (Polynomial ℚ) (OC C) (tp fw.π) ∈ v.asIdeal) :
    ∃ (i : ℕ) (hi : i < fw.places.length), PlaceIs C fw.places[i] v.asIdeal := by
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_checkMaxAt B mc hmax fw hfw
  obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ (fibre_nonempty hmax hfw)
  have pc := placeCheck_of ((checkFibre_spec hfw).1 w0 hw0)
  have hirr := irreducible_of_checkIrrQ _ _ pc.πIrr
  haveI := v.isPrime
  have hlo : v.asIdeal.LiesOver (Ideal.span {tp fw.π}) := by
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le
      (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  obtain ⟨i, hi⟩ := hcomp _ v.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  exact ⟨i, i.2, ε, hε, hi ▸ hv⟩

lemma orderTop_ge_of_coeff {K : Type*} [Field K] {f : LaurentSeries K} {b : ℤ}
    (h : ∀ n : ℤ, n < b → f.coeff n = 0) : (b : WithTop ℤ) ≤ f.orderTop := by
  by_cases hf : f = 0
  · rw [hf, HahnSeries.orderTop_zero]; exact le_top
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  exact WithTop.coe_le_coe.2 (by
    by_contra hlt
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf (h _ (not_le.mp hlt)))

section AtPlace

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **Descent at one witnessed place.** -/
lemma GReal.descent_at_place {D : Curve} [Fact (Irreducible D.toPolyK)] {B' : OrderBasis} {π : PQ}
    {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck D B' π w)
    (ε : FF D →+* LaurentSeries (Kμ w.μ)) (Φ : FF inp.C →+* FF D)
    (P : ∀ θ : Ck, (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 → DPlace Ck L)
    (hP : ∀ θ hθ, (P θ hθ).φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp Φ)
    {ι : Type*} [Fintype ι] (γ : ι → Ck) (hγ : LinearIndependent ℚ γ) (z : ι → FF inp.C) (v : L)
    (hvz : v = ∑ s, algebraMap Ck L (γ s) * R.toFF (z s)) (b : ℤ)
    (hv : ∀ θ hθ (n : ℤ), n < b → ((P θ hθ).φ v).coeff n = 0) :
    ∀ s, (b : WithTop ℤ) ≤ (ε (Φ (z s))).orderTop := by
  classical
  have hμm := monic_of_checkIrrQ pc.μIrr
  obtain ⟨hnd, hcard⟩ := card_roots_irr (Ck := Ck) pc.μIrr
  set rts := ((tp w.μ).map (algebraMap ℚ Ck)).roots.toFinset
  have hrts : ∀ θ ∈ rts, (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 := fun θ hθ => by
    rw [Multiset.mem_toFinset, mem_roots ((hμm.map _).ne_zero), IsRoot, eval_map] at hθ
    exact hθ
  have hrc : rts.card = (tp w.μ).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard, CPolynomial.natDegree_toPoly]
  have hd := descent_order hμm γ hγ rts hrts hrc (fun s => ε (Φ (z s))) b (fun θ hθ n hn => by
    rw [← hv θ (hrts θ hθ) n hn, hvz, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, (P θ _).φ_C, ← RingHom.comp_apply (P θ _).φ, hP]
    rfl)
  exact fun s => orderTop_ge_of_coeff (hd s)

end AtPlace

end Risch.GCInt
