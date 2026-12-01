import Risch.AlgC.M2.RB.OrdKVal
import Risch.AlgC.M1.OrdRedFib
import Risch.G5.K.RiemTorsRed
import Risch.G5.K.CompleteDefs

/-!
# ADR 0058 part B, B3: `ordRedK`'s soundness (M2-S10sK; milestone 1's `OrdRedQ`/`Main`/`Fib` over `K`)

The search's `𝔽_p` system is milestone 1's on the lifted support `liftS R s` (`OrdK.lean`), so the
rows, the kernel, `bVec`/`bK`, `prinK_of_ge`, `ord_ram_ge`, `ord_unram_ge`, `oInv_spec` and the unknowns'
lemmas are milestone 1's, used as they are. What changes is the reading of the reduced data: a lifted
coefficient reduces to `R.res`, which is `σ₀`'s reduction on `R`-integral input (`redP_specK`).

* `oRedP_liftP_monic`, `natDegree_liftP`, `oEv_oRedPK`: the lifted polynomials.
* `qBarK`: the denominator `Π π̄ᵢ^{aᵢ}`, its degree and root multiplicities.
* `hge_infK`, `hge_offK`, `lift_witnessK`, `hroots_unramK`, `hge_fibK`: the order bounds.
* `ordRedK_sound_core`: an answer `N` has `N·D̄` principal on the reduced curve (milestone 1's
  `ordRed_sound` with `superM1 C` replaced by `gcd(n, deg f) = 1`); M2-S10sK follows.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec bK topW ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Lift

variable (R : DegOnePrime K)

omit [CharZero K] in
lemma liftP_coeff (hR0 : R.res 0 = 0) (a : Poly K) (j : ℕ) : (liftP R a).coeff j = liftQ R (a.coeff j) := by
  rw [CPolynomial.coeff_toPoly]; unfold liftP; rw [Risch.JacK.tp_ofList]
  by_cases hj : j ≤ a.natDegree
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    have : a.coeff j = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    rw [this, liftQ, hR0, ZMod.val_zero, Nat.cast_zero]

omit [CharZero K] in
lemma liftQ_eq_zero_iff (a : K) : liftQ R a = 0 ↔ R.res a = 0 := by
  rw [liftQ, Nat.cast_eq_zero, ZMod.val_eq_zero]

omit [CharZero K] in
/-- A lifted polynomial whose leading coefficient survives reduction keeps its degree. -/
lemma natDegree_liftP (hR0 : R.res 0 = 0) (a : Poly K) (hlc : R.res (a.coeff a.natDegree) ≠ 0) :
    (liftP R a).natDegree = a.natDegree := by
  have hc : ∀ k, (CPolynomial.toPoly (liftP R a)).coeff k = liftQ R ((CPolynomial.toPoly a).coeff k) :=
    fun k => by rw [← CPolynomial.coeff_toPoly, ← CPolynomial.coeff_toPoly, liftP_coeff R hR0]
  have hlc' : R.res ((CPolynomial.toPoly a).coeff (CPolynomial.toPoly a).natDegree) ≠ 0 := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  rw [CPolynomial.natDegree_toPoly (liftP R a), CPolynomial.natDegree_toPoly a]
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hc, coeff_eq_zero_of_natDegree_lt hk, (liftQ_eq_zero_iff R 0).2 hR0]
  · apply le_natDegree_of_ne_zero
    rw [hc]
    exact fun h => hlc' ((liftQ_eq_zero_iff R _).1 h)

end Lift

section Main

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgMK : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

lemma res_one_of_realizes : R.res 1 = 1 := by
  have h1 : ‖σ₀ 1‖ ≤ 1 := by rw [map_one, norm_one]
  have h := hR.res_eq 1 h1
  have hz : (⟨σ₀ 1, h1⟩ : ℤ_[R.p]) = 1 := PadicInt.ext (by simp)
  rw [hz] at h
  rw [← h]
  exact (PadicInt.toZMod (p := R.p)).map_one

/-- The reduction of a monic lifted polynomial is monic of the same degree. -/
lemma oRedP_liftP_monic (a : Poly K) (ha : (CPolynomial.toPoly a).Monic) :
    (CPolynomial.toPoly (oRedP R.p (liftP R a))).Monic ∧
      (CPolynomial.toPoly (oRedP R.p (liftP R a))).natDegree = a.natDegree := by
  have hR0 := res_zero_of_realizes R hR
  have hco := oRedP_liftP_coeff R hR0 a
  have h1 : a.coeff a.natDegree = 1 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]; exact ha
  have hdeg : (CPolynomial.toPoly (oRedP R.p (liftP R a))).natDegree ≤ a.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hco]
    have : a.coeff k = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; exact_mod_cast hk)
    rw [this, hR0]
  have hlead : (CPolynomial.toPoly (oRedP R.p (liftP R a))).coeff a.natDegree = 1 := by
    rw [hco, h1, res_one_of_realizes R hR]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one a.natDegree hdeg hlead, le_antisymm hdeg ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)

/-- A monic polynomial keeps its degree under the lift. -/
lemma natDegree_liftP_monic (a : Poly K) (ha : (CPolynomial.toPoly a).Monic) :
    (liftP R a).natDegree = a.natDegree := by
  apply natDegree_liftP R (res_zero_of_realizes R hR)
  have h1 : a.coeff a.natDegree = 1 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]; exact ha
  rw [h1, res_one_of_realizes R hR]; exact one_ne_zero

/-- Evaluating a reduced lifted polynomial at a residue. -/
lemma oEv_oRedPK (a : Poly K) (ha : polyIntK R a = true) (θ : 𝓀[𝕂]) :
    oEv θ (oRedP R.p (liftP R a)) = (redPolyσ σ₀ (CPolynomial.toPoly a)).eval θ := by
  rw [oEv_apply, ← redP_specK R hR a ha, eval_map, ← aeval_def]

/-! ### The lifted support -/

omit hR in
@[simp] lemma liftS_fins_length (s : WSuppK K W) : (liftS R s).fins.length = s.fins.length := by
  simp [liftS]

omit hR in
lemma liftS_fins_getElem (s : WSuppK K W) (k : ℕ) (hk : k < (liftS R s).fins.length) :
    (liftS R s).fins[k] = liftF R (s.fins[k]'(by simpa using hk)) := by
  simp [liftS]

omit hR in
@[simp] lemma liftF_places_length (fw : FibreWK K W) : (liftF R fw).places.length = fw.places.length := by
  simp [liftF]

omit hR in
lemma liftF_places_getElem (fw : FibreWK K W) (j : ℕ) (hj : j < (liftF R fw).places.length) :
    (liftF R fw).places[j] = liftW R (fw.places[j]'(by simpa using hj)) := by
  simp [liftF]

omit hR in
@[simp] lemma liftF_π (fw : FibreWK K W) : (liftF R fw).π = liftP R fw.π := rfl

omit hR in
@[simp] lemma liftW_e (w : PlaceWK K W) : (liftW R w).e = w.e := rfl

omit hR in
@[simp] lemma liftW_μ (w : PlaceWK K W) : (liftW R w).μ = liftP R w.μ := rfl

omit hR in
@[simp] lemma liftW_α (w : PlaceWK K W) : (liftW R w).α = liftP R w.α := rfl

omit hR in
lemma lget_liftW_ys (w : PlaceWK K W) (i : ℕ) (hR0 : R.res 0 = 0) :
    lget (liftW R w).ys i = liftP R (lget w.ys i) := by
  have hz : liftP R (0 : Poly K) = 0 := by
    apply CPolynomial.toPoly_injective
    ext k
    rw [← CPolynomial.coeff_toPoly, liftP_coeff R hR0, CPolynomial.toPoly_zero, coeff_zero,
      CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, coeff_zero, (liftQ_eq_zero_iff R 0).2 hR0]
  simp only [liftW, lget]
  rw [show (0 : PQ) = liftP R 0 from hz.symm, List.getD_map]

/-! ### The denominator `q̄ = Π π̄ᵢ^{aᵢ}` -/

omit hR in
/-- The denominator for `N·D` over `K`. -/
noncomputable def qBarK (s : WSuppK K W) (m : Mults) (N : ℕ) : (𝓀[𝕂])[X] :=
  ∏ i : Fin s.fins.length,
    (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(i : ℕ)]).π)) ^ ((denExp (liftS R s) m N).getD i 0)

variable (s : WSuppK K W) (f : Poly K) (hsep : SepRedK R σ₀ s f)
  (hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic)

include hsep hπm in
lemma redPoly_pi_monicK (k : Fin s.fins.length) :
    (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).Monic ∧
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).natDegree = (s.fins[(k : ℕ)]).π.natDegree := by
  have hi := hsep.1 _ (List.getElem_mem k.2)
  rw [← redP_specK R hR _ hi]
  obtain ⟨hm, hd⟩ := oRedP_liftP_monic R hR _ (hπm k)
  exact ⟨hm.map _, by rw [natDegree_map, hd]⟩

include hsep hπm in
lemma qBarK_monic (m : Mults) (N : ℕ) : (qBarK R (σ₀ := σ₀) s m N).Monic :=
  monic_prod_of_monic _ _ fun k _ => ((redPoly_pi_monicK R hR s f hsep hπm k).1).pow _

include hsep hπm in
lemma natDegree_qBarK (m : Mults) (N : ℕ) :
    (qBarK R (σ₀ := σ₀) s m N).natDegree = ((List.range (liftS R s).fins.length).map fun i =>
      ((denExp (liftS R s) m N).getD i 0 * (((liftS R s).fins.getD i default).π.natDegree) : ℕ)).sum := by
  rw [qBarK, natDegree_prod_of_monic _ _ fun k _ => ((redPoly_pi_monicK R hR s f hsep hπm k).1).pow _,
    liftS_fins_length, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [natDegree_pow, (redPoly_pi_monicK R hR s f hsep hπm k).2,
    List.getD_eq_getElem (liftS R s).fins default (by rw [liftS_fins_length]; exact k.2), liftS_fins_getElem, liftF_π,
    natDegree_liftP_monic R hR _ (hπm k)]

include hsep hπm in
/-- At a root of `π̄ₖ`, `q̄` has multiplicity `aₖ`. -/
lemma rootMult_qBarK (m : Mults) (N : ℕ) (k : Fin s.fins.length) (x : 𝓀[𝕂])
    (hx : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0) :
    (qBarK R (σ₀ := σ₀) s m N).rootMultiplicity x = (denExp (liftS R s) m N).getD k 0 := by
  classical
  set g : Fin s.fins.length → (𝓀[𝕂])[X] := fun i =>
    redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(i : ℕ)]).π) with hg
  have hg0 : ∀ i, g i ≠ 0 := fun i => (redPoly_pi_monicK R hR s f hsep hπm i).1.ne_zero
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s f hsep hπm m N).ne_zero
  rw [← count_roots, qBarK, roots_prod _ _ (by rw [← qBarK]; exact hq0), Multiset.count_bind,
    ← Finset.sum_eq_multiset_sum, Finset.sum_eq_single k]
  · rw [roots_pow, Multiset.count_nsmul, count_roots]
    have h1 := rootMultiplicity_le_one_of_separable (sep_fibreK R hR s f hsep k).1 x
    have h2 : 0 < (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).rootMultiplicity x :=
      (rootMultiplicity_pos (hg0 k)).2 hx
    have : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).rootMultiplicity x = 1 := by
      omega
    rw [this, mul_one]
  · intro i _ hik
    rw [roots_pow, Multiset.count_nsmul, count_roots, rootMultiplicity_eq_zero, mul_zero]
    intro hr
    obtain ⟨u, v, huv⟩ := (sep_fibreK R hR s f hsep k).2 i hik
    have := congrArg (eval x) huv
    rw [eval_add, eval_mul, eval_mul, hx, hr.eq_zero, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  · simp

omit hR hsep hπm in
/-- Off the fibres, `q̄` does not vanish. -/
lemma rootMult_qBarK_off (m : Mults) (N : ℕ) (x : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    (qBarK R (σ₀ := σ₀) s m N).rootMultiplicity x = 0 := by
  apply rootMultiplicity_eq_zero
  rw [IsRoot, qBarK, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun k _ => by rw [eval_pow]; exact pow_ne_zero _ (hx k)

end Main

end Risch.AlgC.M2
