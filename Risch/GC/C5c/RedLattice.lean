import Risch.GC.C5c.RedIntegral

/-!
# ADR 0065 C5c-3: the lattice `⊕ ℤ_(p)[x]·wᵢ` and its reduction (§19.21, step 1)

Generic over a curve `D` over `ℚ` with a basis `B` and certificate `c` (`BasisFacts`), and a curve `D'` over `𝔽̄_p`
with a basis `B'` and certificate `c'` whose table is the reduction of `c`'s. For coefficient vectors `c` with
`p`-integral entries (`IntP`): `LamF c = Σ cᵢ·wᵢ` in `FF D`, `LamK c = Σ c̄ᵢ·w̄ᵢ` in `FF D'`, and both are
multiplicative for the table product (`LamF_mul`, `LamK_mul`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Polynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

/-! ## `p`-integral polynomials and their reduction to `𝔽̄_p[x]` -/

/-- Every coefficient is `p`-integral. -/
def IntP (r : ℚ[X]) : Prop := ∀ k, r.coeff k ∈ Zq q

/-- The reduction to `𝔽̄_p[x]`. -/
noncomputable def redK (r : ℚ[X]) : (Kbar q)[X] := (rPoly q r).map (algebraMap (ZMod q) (Kbar q))

variable {q}

lemma lift_of_IntP {r : ℚ[X]} (h : IntP q r) : ∃ r' : (Zq q)[X], Lift q r r' :=
  ⟨r.toSubring (Zq q) fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact h n, (Polynomial.map_toSubring _ _ _).symm⟩

lemma IntP_of_lift {r : ℚ[X]} {r' : (Zq q)[X]} (h : Lift q r r') : IntP q r := fun k => by
  rw [h, Polynomial.coeff_map]; exact (r'.coeff k).2

lemma IntP.add {r s : ℚ[X]} (hr : IntP q r) (hs : IntP q s) : IntP q (r + s) := fun k => by
  rw [Polynomial.coeff_add]; exact (Zq q).add_mem (hr k) (hs k)

lemma IntP.mul {r s : ℚ[X]} (hr : IntP q r) (hs : IntP q s) : IntP q (r * s) := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  obtain ⟨s', hs'⟩ := lift_of_IntP hs
  exact IntP_of_lift (lift_mul q hr' hs')

lemma IntP.neg {r : ℚ[X]} (hr : IntP q r) : IntP q (-r) := fun k => by
  rw [Polynomial.coeff_neg]; exact (Zq q).neg_mem (hr k)

lemma IntP_zero : IntP q 0 := fun k => by rw [Polynomial.coeff_zero]; exact (Zq q).zero_mem

lemma IntP_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (h : ∀ i ∈ s, IntP q (f i)) : IntP q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IntP_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IntP_intCast (r : ℤ[X]) : IntP q (Polynomial.mapRingHom (Int.castRingHom ℚ) r) := fun k => by
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  exact intCast_mem (Zq q) _

lemma redK_of_lift {r : ℚ[X]} {r' : (Zq q)[X]} (h : Lift q r r') :
    redK q r = (r'.map (σq q)).map (algebraMap (ZMod q) (Kbar q)) := by
  rw [redK, rPoly_of_lift q h]

lemma redK_add {r s : ℚ[X]} (hr : IntP q r) (hs : IntP q s) : redK q (r + s) = redK q r + redK q s := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  obtain ⟨s', hs'⟩ := lift_of_IntP hs
  rw [redK_of_lift (lift_add q hr' hs'), redK_of_lift hr', redK_of_lift hs', Polynomial.map_add, Polynomial.map_add]

lemma redK_mul {r s : ℚ[X]} (hr : IntP q r) (hs : IntP q s) : redK q (r * s) = redK q r * redK q s := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  obtain ⟨s', hs'⟩ := lift_of_IntP hs
  rw [redK_of_lift (lift_mul q hr' hs'), redK_of_lift hr', redK_of_lift hs', Polynomial.map_mul, Polynomial.map_mul]

lemma redK_zero : redK q 0 = 0 := by
  rw [redK_of_lift (lift_zero q), Polynomial.map_zero, Polynomial.map_zero]

lemma redK_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (h : ∀ i ∈ s, IntP q (f i)) :
    redK q (∑ i ∈ s, f i) = ∑ i ∈ s, redK q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, redK_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IntP q (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, redK_add (h a (Finset.mem_insert_self a s)) (IntP_sum s f hs),
      ih hs]

/-- On integer polynomials, `redK` is the cast. -/
lemma redK_intCast (r : ℤ[X]) :
    redK q (Polynomial.mapRingHom (Int.castRingHom ℚ) r) = Polynomial.mapRingHom (Int.castRingHom (Kbar q)) r := by
  ext k
  rw [redK, Polynomial.coeff_map, coeff_rPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast, eq_intCast, Rat.cast_intCast, map_intCast]

/-- The reduction of a `CompPoly` reduction mapped to `𝔽̄_p` is `redK`. -/
lemma tp_pm_rc (a : Poly ℚ) :
    tp (CM.pm (algebraMap (ZMod q) (Kbar q)) (rc q a)) = redK q (tp a) := by
  rw [CM.toPoly_pm, tp_rc, redK]

/-! ## The lattice maps -/

section Lattice

variable (D : Curve ℚ) [Nontrivial (FF D)] (B : OrderBasis ℚ) (c : MaxCert ℚ)
  (D' : Curve (Kbar q)) [Nontrivial (FF D')] (B' : OrderBasis (Kbar q)) (c' : MaxCert (Kbar q))

/-- `Σ cᵢ·wᵢ` in `FF D`. -/
noncomputable def LamF (v : Fin D.n → ℚ[X]) : FF D := ∑ i, algebraMap ℚ[X] (FF D) (v i) * B.elemR D i

/-- `Σ c̄ᵢ·w̄ᵢ` in `FF D'` (the index read in `D'`, as `latK`). -/
noncomputable def LamK (v : Fin D.n → ℚ[X]) : FF D' :=
  ∑ i : Fin D.n, if h : (i : ℕ) < D'.n then algebraMap (Kbar q)[X] (FF D') (redK q (v i)) * B'.elemR D' ⟨i, h⟩ else 0

/-- The table product of coefficient vectors. -/
noncomputable def tabMul (v w : Fin D.n → ℚ[X]) : Fin D.n → ℚ[X] := fun k =>
  ∑ i, ∑ j, v i * w j * tp (m3 c i j k)

variable {D B c D' B' c'}

lemma sum_comm3 {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → Fin n → Fin n → M) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

lemma LamF_mul (hf : KR.BasisFacts D B c) (v w : Fin D.n → ℚ[X]) :
    LamF D B v * LamF D B w = LamF D B (tabMul D c v w) := by
  have hmul : ∀ i j : Fin D.n, B.elemR D i * B.elemR D j =
      ∑ k : Fin D.n, algebraMap ℚ[X] (FF D) (tp (m3 c i j k)) * B.elemR D k := fun i j => by
    have := KR.bv_mul hf i j
    rw [KR.bv_eq_elem hf] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _
  set g : Fin D.n → Fin D.n → Fin D.n → FF D := fun i j k =>
    algebraMap ℚ[X] (FF D) (v i * w j * tp (m3 c i j k)) * B.elemR D k
  have h1 : LamF D B v * LamF D B w = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [LamF, LamF, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap ℚ[X] (FF D) (v i) * B.elemR D i * (algebraMap ℚ[X] (FF D) (w j) * B.elemR D j) =
      algebraMap ℚ[X] (FF D) (v i * w j) * (B.elemR D i * B.elemR D j) by rw [map_mul]; ring, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, map_mul]; ring
  have h2 : LamF D B (tabMul D c v w) = ∑ k, ∑ i, ∑ j, g i j k := by
    rw [LamF]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tabMul, map_sum, Finset.sum_mul, g]
  rw [h1, h2, sum_comm3]

/-- `LamK` with the index cast away (`D'.n = D.n`). -/
lemma LamK_eq (hn : D'.n = D.n) (v : Fin D.n → ℚ[X]) :
    LamK D D' B' v = ∑ i : Fin D.n, algebraMap (Kbar q)[X] (FF D') (redK q (v i)) * B'.elemR D' (finCongr hn.symm i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos (by rw [hn]; exact i.2)]
  rfl

lemma LamK_mul (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    (v w : Fin D.n → ℚ[X]) (hv : ∀ i, IntP q (v i)) (hw : ∀ i, IntP q (w i)) :
    LamK D D' B' v * LamK D D' B' w = LamK D D' B' (tabMul D c v w) := by
  set e : Fin D.n ≃ Fin D'.n := finCongr hn.symm
  have hmul : ∀ i j : Fin D.n, B'.elemR D' (e i) * B'.elemR D' (e j) =
      ∑ k : Fin D.n, algebraMap (Kbar q)[X] (FF D') (redK q (tp (m3 c i j k))) * B'.elemR D' (e k) := fun i j => by
    have := KR.bv_mul hf' (e i) (e j)
    rw [KR.bv_eq_elem hf'] at this
    rw [this, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, KR.mm, hm]
    rfl
  have hInt : ∀ i j k, IntP q (v i * w j * tp (m3 c i j k)) := fun i j k => ((hv i).mul (hw j)).mul (hI i j k)
  set g : Fin D.n → Fin D.n → Fin D.n → FF D' := fun i j k =>
    algebraMap (Kbar q)[X] (FF D') (redK q (v i * w j * tp (m3 c i j k))) * B'.elemR D' (e k)
  have h1 : LamK D D' B' v * LamK D D' B' w = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [LamK_eq hn, LamK_eq hn, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap (Kbar q)[X] (FF D') (redK q (v i)) * B'.elemR D' (e i) *
        (algebraMap (Kbar q)[X] (FF D') (redK q (w j)) * B'.elemR D' (e j)) =
      algebraMap (Kbar q)[X] (FF D') (redK q (v i) * redK q (w j)) * (B'.elemR D' (e i) * B'.elemR D' (e j)) by
        rw [map_mul]; ring, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g]
    rw [redK_mul ((hv i).mul (hw j)) (hI i j k), redK_mul (hv i) (hw j), map_mul, map_mul, map_mul]; ring
  have h2 : LamK D D' B' (tabMul D c v w) = ∑ k, ∑ i, ∑ j, g i j k := by
    rw [LamK_eq hn]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tabMul, g]
    rw [redK_sum _ _ fun i _ => IntP_sum _ _ fun j _ => hInt i j k, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [redK_sum _ _ fun j _ => hInt i j k, map_sum, Finset.sum_mul]
  rw [h1, h2, sum_comm3]

end Lattice

end Risch.GC.C5c
