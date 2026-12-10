import Risch.AlgC.M4.P6.OrdRowsPt
import Risch.AlgC.M4.P6.Inf

/-!
# ADR 0062 P6 (C, item (a)): the rows at infinity

At a point at infinity `u` (P is transversal there: `e = 1`, `x = 1/s`, `y = U_u(s)/s`),
`s^M·b(1/s, U_u/s) = vStar M b U_u = Σ v_{kl}·s^{M−k−l}·U_uᵏ`. So the rows at an infinity place are the finite rows
(`rowsPlaceP`) on `F̄* = Fst n F̄` at `(0, u)`, with each unknown `(k, l)` remapped to `(k, M − k − l)`
(`remapInf`). `rowsInf_ge`: they give `ordInf_u(b) ≥ c − M`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M3 Risch.AlgC.M4

/-- `(k, l) ↦ (k, M − k − l)`. -/
def remapInf (M : ℕ) (U : List (ℕ × ℕ)) : List (ℕ × ℕ) := U.map fun kl => (kl.1, M - kl.1 - kl.2)

lemma remapInf_length (M : ℕ) (U : List (ℕ × ℕ)) : (remapInf M U).length = U.length := by simp [remapInf]

lemma remapInf_get (M : ℕ) (U : List (ℕ × ℕ)) (j : Fin (remapInf M U).length) :
    (remapInf M U).get j = ((U.get (Fin.cast (remapInf_length M U) j)).1,
      M - (U.get (Fin.cast (remapInf_length M U) j)).1 - (U.get (Fin.cast (remapInf_length M U) j)).2) := by
  show (U.map fun kl => (kl.1, M - kl.1 - kl.2))[(j : ℕ)] = _
  rw [List.getElem_map]
  rfl

section Reflect

variable {R : Type*} [Semiring R]

lemma reflect_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (N : ℕ) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

end Reflect

variable {p : ℕ} [Fact p.Prime]

/-- The remapped vector is the reflection. -/
lemma bVec_remapInf (n M : ℕ) (U : List (ℕ × ℕ)) (hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M)
    (v : Fin U.length → ZMod p) (k : Fin n) :
    bVec n (remapInf M U) (fun j => v (Fin.cast (remapInf_length M U) j)) k = reflect (M - k) (bVec n U v k) := by
  classical
  rw [bVec, bVec, reflect_finset_sum]
  refine Fintype.sum_equiv (finCongr (remapInf_length M U)) _ _ fun j => ?_
  rw [remapInf_get]
  simp only [finCongr_apply]
  split_ifs with h
  · have := hUM (Fin.cast (remapInf_length M U) j)
    rw [reflect_C_mul_X_pow, revAt_le (by omega)]
    congr 2
    omega
  · simp

lemma natDegree_bVec_le (n M : ℕ) (U : List (ℕ × ℕ)) (hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M)
    (v : Fin U.length → ZMod p) (k : Fin n) (hk : (k : ℕ) ≤ M) : (bVec n U v k).natDegree + k ≤ M := by
  classical
  have : (bVec n U v k).natDegree ≤ M - k := by
    rw [bVec]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    split_ifs with h
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      rw [natDegree_X_pow]
      have := hUM j
      omega
    · simp
  omega

variable {E : Type} [Field E]

lemma evalSerL_reflect (n M : ℕ) (b : Fin n → E[X]) (Ys : PowerSeries E) :
    evalSerL (bivOfVec fun k => reflect (M - k) (b k)) (PowerSeries.C 0 + PowerSeries.X) Ys = vStar M b Ys := by
  simp only [evalSerL, bivOfVec, Polynomial.map_sum, Polynomial.map_monomial, eval_finset_sum, eval_monomial,
    coe_eval₂RingHom, vStar, map_zero, zero_add]

/-- **The order at infinity from the curve at infinity.** At a root `u` of `F_n(1, ·)` that is simple, the order of
`b` at `u` is `ordAff` of `s^M·b(1/s, w/s)` on `F*` at `(0, u)`, minus `M`. -/
theorem ordInf_of_ordAff (n M : ℕ) (F : E[X][X]) (u : E) (_hu : (topF n F).IsRoot u)
    (hs : (derivative (topF n F)).eval u ≠ 0) (b : Fin n → E[X]) (hM : ∀ k : Fin n, (b k).natDegree + k ≤ M) :
    ordInfDatum (infDatumP n F) b u =
      Risch.G5.ofENat (ordAff (Fst n F) (bivOfVec fun k => reflect (M - k) (b k)) 0 u) - (M : ℤ) := by
  have hy : evalAt (derivative (Fst n F)) 0 u ≠ 0 := by
    rw [evalAt, ← Polynomial.derivative_map, Risch.AlgC.M4.Fst_zero n F]; exact hs
  rw [ordInf_eq n F u M b hM, ordAff, parP, if_pos hy, evalSerL_reflect]
  rfl

lemma ofENat_mono_nat (c : ℕ) (x : ℕ∞) (h : (c : ℕ∞) ≤ x) : ((c : ℤ) : WithTop ℤ) ≤ Risch.G5.ofENat x := by
  induction x using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    simp only [Risch.G5.ofENat]
    exact WithTop.coe_le_coe.2 (by simpa using (show c ≤ m by exact_mod_cast h))

section Rows

variable {L : Type} [Field L] [Algebra (ZMod p) L] (w : PlaceW)

local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)

/-- **Soundness at a point at infinity.** The finite rows on `F̄* = Fst n F̄` at an infinity place (`α ≡ 0`,
`e = 1`), with the unknowns remapped, give `ordInf_u(b) ≥ c − M` at `u = ȳ(θ)`. -/
theorem rowsInf_ge (n M c : ℕ) (Fs : List (PF p)) (hw : w.e = 1) (U : List (ℕ × ℕ))
    (hU : ∀ j : Fin U.length, (U.get j).1 < n) (hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M)
    (hnM : ∀ k : Fin n, (k : ℕ) ≤ M) (v : Fin U.length → ZMod p)
    (hv : ∀ ρ ∈ rowsPlaceP p Fs w c (remapInf M U),
      ∑ j : Fin (remapInf M U).length, ρ.getD j.1 0 * v (Fin.cast (remapInf_length M U) j) = 0)
    (θ : L) (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic) (hφ : oEv θ (oRedP p w.μ) = 0)
    (hok : PtOK Fs w θ) (F : L[X][X]) (hFs : bivLL (L := L) Fs = Fst n F) (hα : oEv θ ᾱ = 0) :
    ((c : ℤ) : WithTop ℤ) - (M : ℤ) ≤
      ordInfDatum (infDatumP n F) (fun k => (bVec n U v k).map (algebraMap (ZMod p) L)) (oEv θ ȳ) := by
  have hU' : ∀ j : Fin (remapInf M U).length, ((remapInf M U).get j).1 < n := fun j => by
    rw [remapInf_get]; exact hU _
  have hge := rowsPlace_ge n c (remapInf M U) hU' _ hv hμ hφ hok
  rw [hFs, hα] at hge
  simp only [bVec_remapInf n M U hUM, ← reflect_map] at hge
  obtain ⟨h0, hyc, -⟩ := hok
  rw [hFs, hα] at h0
  have hroot : (topF n F).IsRoot (oEv θ ȳ) := by
    rw [IsRoot, ← Risch.AlgC.M4.Fst_zero n F]; exact h0
  have hs : (derivative (topF n F)).eval (oEv θ ȳ) ≠ 0 := by
    have hκ := hyc hw
    rw [hFs, hα] at hκ
    intro hz
    rw [evalAt, ← Polynomial.derivative_map, Risch.AlgC.M4.Fst_zero n F, hz, mul_zero] at hκ
    exact zero_ne_one hκ
  have hM : ∀ k : Fin n, ((bVec n U v k).map (algebraMap (ZMod p) L)).natDegree + k ≤ M := fun k =>
    (Nat.add_le_add_right natDegree_map_le _).trans (natDegree_bVec_le n M U hUM v k (hnM k))
  rw [ordInf_of_ordAff n M F _ hroot hs _ hM, sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left (ofENat_mono_nat c _ hge) _

end Rows

lemma bVecL_remapInf {L : Type} [Field L] (n M : ℕ) (U : List (ℕ × ℕ))
    (hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M) (v : Fin U.length → L) (k : Fin n) :
    bVecL n (remapInf M U) (fun j => v (Fin.cast (remapInf_length M U) j)) k = reflect (M - k) (bVecL n U v k) := by
  classical
  rw [bVecL, bVecL, reflect_finset_sum]
  refine Fintype.sum_equiv (finCongr (remapInf_length M U)) _ _ fun j => ?_
  rw [remapInf_get]
  simp only [finCongr_apply]
  split_ifs with h
  · have := hUM (Fin.cast (remapInf_length M U) j)
    rw [reflect_C_mul_X_pow, revAt_le (by omega)]
    congr 2
    omega
  · simp

lemma natDegree_bVecL_le {L : Type} [Field L] (n M : ℕ) (U : List (ℕ × ℕ))
    (hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M) (v : Fin U.length → L) (k : Fin n)
    (hk : (k : ℕ) ≤ M) : (bVecL n U v k).natDegree + k ≤ M := by
  classical
  have : (bVecL n U v k).natDegree ≤ M - k := by
    rw [bVecL]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    split_ifs with h
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      rw [natDegree_X_pow]
      have := hUM j
      omega
    · simp
  omega

lemma le_of_ofENat_sub (c M : ℕ) (x : ℕ∞)
    (h : ((c : ℤ) : WithTop ℤ) - (M : ℤ) ≤ Risch.G5.ofENat x - (M : ℤ)) : (c : ℕ∞) ≤ x := by
  induction x using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    have e : Risch.G5.ofENat (m : ℕ∞) = (((m : ℤ)) : WithTop ℤ) := rfl
    rw [e] at h
    norm_cast at h
    simp only [Int.subNatNat_eq_coe] at h
    exact_mod_cast (show c ≤ m by omega)

section RowsC

variable {L : Type} [Field L] [Algebra (ZMod p) L] (w : PlaceW)

local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)

/-- **Completeness at an infinity place.** If at every root of `μ̄` the point conditions hold, `ᾱ ≡ 0`, and
`ordInf(b) ≥ c − M` at `u = ȳ(θ)`, the remapped rows hold. -/
theorem rowsInf_of_ord [IsAlgClosed L] (n M c : ℕ) (Fs : List (PF p)) (hw : w.e = 1) (U : List (ℕ × ℕ))
    (hU : ∀ j : Fin U.length, (U.get j).1 < n) (hUM : ∀ j : Fin U.length, (U.get j).1 + (U.get j).2 ≤ M)
    (hnM : ∀ k : Fin n, (k : ℕ) ≤ M) (v : Fin U.length → L)
    (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic)
    (hsepμ : ((CPolynomial.toPoly (oRedP p w.μ)).map (algebraMap (ZMod p) L)).Separable)
    (F : L[X][X]) (hFs : bivLL (L := L) Fs = Fst n F)
    (hroot : ∀ θ : L, oEv θ (oRedP p w.μ) = 0 → PtOK Fs w θ ∧ oEv θ ᾱ = 0 ∧
      ((c : ℤ) : WithTop ℤ) - (M : ℤ) ≤ ordInfDatum (infDatumP n F) (bVecL n U v) (oEv θ ȳ)) :
    ∀ ρ ∈ rowsPlaceP p Fs w c (remapInf M U), ∑ j : Fin (remapInf M U).length,
      algebraMap (ZMod p) L (ρ.getD j.1 0) * v (Fin.cast (remapInf_length M U) j) = 0 := by
  have hU' : ∀ j : Fin (remapInf M U).length, ((remapInf M U).get j).1 < n := fun j => by
    rw [remapInf_get]; exact hU _
  refine rowsPlace_of_ord n c (remapInf M U) hU' _ hμ hsepμ fun θ hφ => ?_
  obtain ⟨hok, hα, hord⟩ := hroot θ hφ
  refine ⟨hok, ?_⟩
  obtain ⟨h0, hyc, -⟩ := hok
  rw [hFs, hα] at h0
  have hrt : (topF n F).IsRoot (oEv θ ȳ) := by
    rw [IsRoot, ← Risch.AlgC.M4.Fst_zero n F]; exact h0
  have hs : (derivative (topF n F)).eval (oEv θ ȳ) ≠ 0 := by
    have hκ := hyc hw
    rw [hFs, hα] at hκ
    intro hz
    rw [evalAt, ← Polynomial.derivative_map, Risch.AlgC.M4.Fst_zero n F, hz, mul_zero] at hκ
    exact zero_ne_one hκ
  rw [ordInf_of_ordAff n M F _ hrt hs _ fun k => natDegree_bVecL_le n M U hUM v k (hnM k)] at hord
  rw [hFs, hα]
  rw [show bVecL n (remapInf M U) (fun j => v (Fin.cast (remapInf_length M U) j)) =
    fun k : Fin n => reflect (M - k) (bVecL n U v k) from funext (bVecL_remapInf n M U hUM v)]
  exact le_of_ofENat_sub c M _ hord

end RowsC

end Risch.AlgC.M4.P6
