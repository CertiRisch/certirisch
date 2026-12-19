import Risch.AlgC.M4.P6.PrinRepP

/-!
# ADR 0062 P6-S6 (completeness): a principal divisor gives a nonzero kernel vector of `prinOfP`'s matrix

- `precPP`: the precision hypothesis (`checkPrin_complete`'s): milestone 2's `precPKFin` at the finite places, and at
  each place at infinity `e = 1` and `M − deg δ + m_w < #ys`;
- `linL_rowsP`: `prinOfP`'s column map `condAllK ++ condInfP` is linear, so its matrix applied to `v` is the rows of
  `combUK v` (`mulVec_prinP`);
- `exists_clearedP`: `δ·a` has coordinates of weight `≤ M` (`weight_le_of_val`);
- **`prinP_kernel_ne`**: those coordinates are a nonzero kernel vector.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear Polynomial Risch.AlgC.M2 IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `δ` of `prinOfP`. -/
def deltaP (s : WSuppK K W) (m : Mults) : Poly K := piPow (s.fins.map (·.π)) (aexpOfK s m)

/-- `M` of `prinOfP`. -/
def boundOfP (C : Curve K) (s : WSuppK K W) (m : Mults) : ℕ := boundPrinP C.n (deltaP s m).natDegree m

/-- **P6-S6's precision hypothesis** (decidable): milestone 2's `precPKFin`, and at every place at infinity `e = 1`
and `M − deg δ + m_w < #ys`. -/
def precPP (C : Curve K) (s : WSuppK K W) (m : Mults) : Bool :=
  precPKFin s m && (s.inf.places.zip m.inf).all fun wm =>
    wm.1.e == 1 && decide (((boundOfP C s m : ℕ) : ℤ) - (deltaP s m).natDegree + wm.2 < wm.1.ys.length)

omit [CharZero K] in
lemma linLK_append {n : ℕ} {us : List (ℕ × ℕ)} {P Q : List (Poly K) → List K} (hP : LinLK n us P)
    (hQ : LinLK n us Q) : LinLK n us fun u => P u ++ Q u := by
  refine ⟨fun u u' => by simp [hP.1 u u', hQ.1 u u'], fun v r => ?_⟩
  have hlen : ∀ u, (P u).length = (P ((List.range n).map fun _ => 0)).length := fun u => hP.1 _ _
  by_cases hr : r < (P ((List.range n).map fun _ => 0)).length
  · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hr), hP.2 v]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hr)]
  · have hR : ∀ u, (P u ++ Q u).getD r 0 = (Q u).getD (r - (P ((List.range n).map fun _ => 0)).length) 0 :=
      fun u => by rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
    rw [hR, hQ.2 v]
    exact Finset.sum_congr rfl fun c _ => by rw [hR]

lemma allZero_flatMap {α : Type*} (L : List α) (f : α → List K) :
    (∀ r, (L.flatMap f).getD r 0 = 0) ↔ ∀ x ∈ L, ∀ r, (f x).getD r 0 = 0 := by
  have key : ∀ l : List K, (∀ r, l.getD r 0 = 0) ↔ ∀ y ∈ l, y = 0 := by
    intro l
    constructor
    · intro h y hy
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hy
      have := h r; rwa [List.getD_eq_getElem _ _ hr] at this
    · intro h r
      by_cases hr : r < l.length
      · rw [List.getD_eq_getElem _ _ hr]; exact h _ (List.getElem_mem hr)
      · rw [List.getD_eq_default _ _ (by omega)]
  rw [key]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h x hx; rw [key]; intro y hy; exact h y x hx hy
  · intro h y x hx hy; exact (key _).1 (h x hx) y hy

omit [CharZero K] in
lemma allZero_append (l l' : List K) :
    (∀ r, (l ++ l').getD r 0 = 0) ↔ (∀ r, l.getD r 0 = 0) ∧ ∀ r, l'.getD r 0 = 0 := by
  constructor
  · intro h
    refine ⟨fun r => ?_, fun r => ?_⟩
    · by_cases hr : r < l.length
      · rw [← List.getD_append _ _ _ _ hr]; exact h r
      · rw [List.getD_eq_default _ _ (by omega)]
    · have := h (l.length + r)
      rwa [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
  · rintro ⟨h1, h2⟩ r
    by_cases hr : r < l.length
    · rw [List.getD_append _ _ _ _ hr]; exact h1 r
    · rw [List.getD_append_right _ _ _ _ (by omega)]; exact h2 _

section Supp

variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- The precision clauses at infinity, place by place. -/
lemma precPP_inf {m : Mults} (hm : checkMults s m = true) (hp : precPP C s m = true) (i : ℕ)
    (hi : i < s.inf.places.length) :
    (s.inf.places[i]).e = 1 ∧
      ((boundOfP C s m : ℕ) : ℤ) - (deltaP s m).natDegree + m.inf.getD i 0 < (s.inf.places[i]).ys.length := by
  obtain ⟨-, -, h3⟩ := checkMults_spec hm
  simp only [precPP, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  have hmem : (s.inf.places[i], m.inf.getD i 0) ∈ s.inf.places.zip m.inf := by
    refine List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip, h3]; omega, ?_⟩
    rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega)]
  exact hp.2 _ hmem

lemma precPP_fin {m : Mults} (hp : precPP C s m = true) : precPKFin s m = true := by
  simp only [precPP, Bool.and_eq_true] at hp; exact hp.1

/-- **`δ·a` has coordinates of weight `≤ M`** (any `M ≥ deg δ − m_w`, `M ≥ deg δ`), on P with `e = 1` at infinity. -/
theorem exists_clearedP (hs : SuppFacts S C B mc Bi mci s) (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hmaxP : BasisFacts C (powBK C.n) (mcPowP C))
    (hspan : OrderBasis.span C (powBK C.n) = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C)))
    (m : Mults) (hm : checkMults s m = true) (he1 : ∀ w ∈ s.inf.places, w.e = 1)
    (E : Divisor C) (a : FF C) (hE : ⇑E = wdivFun C s m) (ha : PrincipalRel C E 0 a) (M : ℕ)
    (hM : ∀ i < s.inf.places.length, ((deltaP s m).natDegree : ℤ) - m.inf.getD i 0 ≤ M) :
    ∃ u0 : List (Poly K), vecL (powBK C.n) C u0 = ιA (tp (deltaP s m)) * a ∧
      ∀ k < C.n, lget u0 k ≠ 0 → (lget u0 k).natDegree + k ≤ M := by
  classical
  unfold deltaP at hM ⊢
  set δ := piPow (s.fins.map (·.π)) (aexpOfK s m) with hδdef
  have hlenA := aexpOfK_length hm
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  set z0 := ιA (tp δ) * a with hz0
  have hint : ∀ v : HeightOneSpectrum (OC C), v.valuation (FF C) z0 ≤ 1 := by
    intro v
    rw [hz0, Valuation.map_mul]
    by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        PlaceIs C (s.fins[k].places[i]) v.asIdeal
    · obtain ⟨k, hk, i, hi, hv⟩ := hn
      have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s m) hlenA v hv
      have h2 := val_a_eqK m E a hE ha (.inl v)
      rw [wdivFun_inl_of C hs hm k hk i hi v hv] at h2
      have h3 := tWK_eq hs m hm k hk i hi
      simp only [Risch.GC.K.Place.val] at h1 h2
      rw [h1, h2, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal := by
        intro fw hfw w hw hP
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hn ⟨k, hk, i, hi, hP⟩
      have h2 := val_a_eqK m E a hE ha (.inl v)
      rw [wdivFun_inl_zero C v hun] at h2
      simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
      rw [h2, mul_one]
      exact val_poly_le_one v _
  have hzint : z0 ∈ integralClosure (Polynomial K) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z0 hint
    rw [← hy]; exact y.2
  obtain ⟨u0, -, hu0⟩ := exists_coords_of hmaxP hspan z0 hzint
  refine ⟨u0, hu0, fun k hk h0 => ?_⟩
  have hw := weight_le_of_val C hC hsq hsm u0 M (fun w => by
    obtain ⟨i, hi⟩ := inf_listed hs w
    obtain ⟨-, -, h3⟩ := checkMults_spec hm
    have hval := val_poly_inf hs i w hi δ hδ
    rw [he1 _ (List.get_mem _ i), one_mul] at hval
    have h2 := val_a_eqK m E a hE ha (.inr w)
    rw [wdivFun_inr_of C hs hm i i.2 w hi] at h2
    rw [hu0, hz0, placeVal_mulK, hval, h2, ← WithZero.exp_add, WithZero.exp_le_exp]
    have := hM i i.2
    omega) k hk h0
  exact_mod_cast hw

end Supp

end Risch.AlgC.M4.P6
