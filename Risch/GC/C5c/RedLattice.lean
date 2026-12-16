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

/-! ## Dividing by `p` -/

section Div

lemma mem_Zq_div (a : ℤ) (b : ℕ) (hb : (b : ZMod q) ≠ 0) : ((a : ℚ) / b) ∈ Zq q := by
  refine (mem_Zq q).2 (den_ne_of_dvd q ?_ hb)
  have := Rat.den_dvd a b
  rw [Rat.divInt_eq_div, Int.cast_natCast] at this
  exact_mod_cast this

lemma div_mem_Zq {r : ℚ} (hr : r ∈ Zq q) (h0 : (r : ZMod q) = 0) : r / q ∈ Zq q := by
  have hd : ((r.den : ℕ) : ZMod q) ≠ 0 := (mem_Zq q).1 hr
  rw [Rat.cast_def, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 h0
    have : r / q = (a : ℚ) / r.den := by
      conv_lhs => rw [← Rat.num_div_den r, ha]
      have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
      push_cast
      field_simp
    rw [this]
    exact mem_Zq_div a r.den hd
  · exact absurd h0 hd

lemma exists_pow_mul_mem (r : ℚ) : ∃ a : ℕ, ∀ k ≥ a, (q : ℚ) ^ k * r ∈ Zq q := by
  obtain ⟨e, m, hm, hden⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz q (Fact.out : q.Prime).one_lt.ne'
  refine ⟨e, fun k hk => ?_⟩
  have hmq : (m : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  have : (q : ℚ) ^ k * r = ((q ^ (k - e) * r.num : ℤ) : ℚ) / m := by
    conv_lhs => rw [← Rat.num_div_den r, hden]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hm (h ▸ dvd_zero q)
    push_cast
    rw [show k = (k - e) + e by omega, pow_add]
    field_simp
    ring_nf
    rw [show k - e + e - e = k - e by omega]
  rw [this]
  exact mem_Zq_div _ m hmq

lemma IntP_div_of_redK {r : ℚ[X]} (hr : IntP q r) (h0 : redK q r = 0) :
    IntP q (Polynomial.C ((q : ℚ)⁻¹) * r) := fun k => by
  have hr0 : rPoly q r = 0 :=
    Polynomial.map_injective _ (algebraMap (ZMod q) (Kbar q)).injective (by rw [Polynomial.map_zero]; exact h0)
  have hk : ((r.coeff k : ℚ) : ZMod q) = 0 := by rw [← coeff_rPoly, hr0, Polynomial.coeff_zero]
  rw [Polynomial.coeff_C_mul, inv_mul_eq_div]
  exact div_mem_Zq (hr k) hk

lemma exists_IntP_pow (r : ℚ[X]) : ∃ a : ℕ, ∀ k ≥ a, IntP q (Polynomial.C ((q : ℚ) ^ k) * r) := by
  classical
  choose f hf using fun n => exists_pow_mul_mem (q := q) (r.coeff n)
  refine ⟨r.support.sup f, fun k hk j => ?_⟩
  rw [Polynomial.coeff_C_mul]
  by_cases hj : j ∈ r.support
  · exact hf j k ((Finset.le_sup hj).trans hk)
  · rw [Polynomial.notMem_support_iff.1 hj, mul_zero]; exact (Zq q).zero_mem

lemma IntP_C_natCast_pow (k : ℕ) : IntP q (Polynomial.C ((q : ℚ) ^ k)) := fun j => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact (Zq q).pow_mem (natCast_mem (Zq q) q) k
  · exact (Zq q).zero_mem

lemma redK_C_pow_succ (k : ℕ) : redK q (Polynomial.C ((q : ℚ) ^ (k + 1))) = 0 := by
  ext j
  rw [redK, Polynomial.coeff_map, coeff_rPoly, Polynomial.coeff_C, Polynomial.coeff_zero]
  split_ifs <;> simp [CharP.cast_eq_zero]

end Div

/-! ## Injectivity, and division in the lattice -/

section Inj

variable {D : Curve ℚ} [Nontrivial (FF D)] {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {D' : Curve (Kbar q)} [Nontrivial (FF D')] {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

lemma LamF_smul (s : ℚ[X]) (v : Fin D.n → ℚ[X]) :
    LamF D B (fun i => s * v i) = algebraMap ℚ[X] (FF D) s * LamF D B v := by
  rw [LamF, LamF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

lemma LamF_injective (hf : KR.BasisFacts D B c) {v w : Fin D.n → ℚ[X]} (h : LamF D B v = LamF D B w) : v = w := by
  have hli := KR.bv_indepA hf
  rw [KR.bv_eq_elem hf] at hli
  have h0 : ∑ i, (v i - w i) • B.elemR D i = 0 := by
    rw [show (∑ i, (v i - w i) • B.elemR D i) = LamF D B v - LamF D B w by
      rw [LamF, LamF, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_sub, sub_mul], h, sub_self]
  funext i
  exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ h0 i)

lemma redK_of_LamK_eq_zero (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n) {v : Fin D.n → ℚ[X]}
    (h : LamK D D' B' v = 0) (i : Fin D.n) : redK q (v i) = 0 := by
  have hli := KR.bv_indepA hf'
  rw [KR.bv_eq_elem hf'] at hli
  set e : Fin D.n ≃ Fin D'.n := finCongr hn.symm
  rw [LamK_eq hn] at h
  have h0 : ∑ j : Fin D'.n, redK q (v (e.symm j)) • B'.elemR D' j = 0 := by
    rw [← h, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Equiv.apply_symm_apply]
  have := (Fintype.linearIndependent_iff.1 hli) _ h0 (e i)
  rwa [Equiv.symm_apply_apply] at this

lemma LamK_C_mul (hn : D'.n = D.n) (s : ℚ[X]) (hs : IntP q s) (v : Fin D.n → ℚ[X]) (hv : ∀ i, IntP q (v i)) :
    LamK D D' B' (fun i => s * v i) = algebraMap (Kbar q)[X] (FF D') (redK q s) * LamK D D' B' v := by
  rw [LamK_eq hn, LamK_eq hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [redK_mul hs (hv i), map_mul, mul_assoc]

lemma IntP_tabMul (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k))) {v w : Fin D.n → ℚ[X]} (hv : ∀ i, IntP q (v i))
    (hw : ∀ i, IntP q (w i)) (k : Fin D.n) : IntP q (tabMul D c v w k) :=
  IntP_sum _ _ fun i _ => IntP_sum _ _ fun j _ => ((hv i).mul (hw j)).mul (hI i j k)

/-- **Division in the lattice.** If `a = LamF u` has a nonzero reduction and `a·b = LamF w` with `b ∈ ⊕ ℚ[x]·wᵢ`,
then `b = LamF y` with `y` integral, and `w̄ = ā·ȳ`. -/
theorem div_lattice (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    [NoZeroDivisors (FF D')]
    {u w : Fin D.n → ℚ[X]} (hu : ∀ i, IntP q (u i)) (hw : ∀ i, IntP q (w i)) (hK : LamK D D' B' u ≠ 0)
    {b : FF D} (hb : b ∈ Submodule.span ℚ[X] (Set.range (B.elemR D))) (hab : LamF D B u * b = LamF D B w) :
    ∃ y : Fin D.n → ℚ[X], (∀ i, IntP q (y i)) ∧ b = LamF D B y ∧ LamK D D' B' w = LamK D D' B' u * LamK D D' B' y := by
  classical
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ[X]).1 hb
  have hbd : ∑ i, d i • B.elemR D i = LamF D B d := Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [hbd] at hab ⊢
  let P : ℕ → Prop := fun k => ∀ i, IntP q (Polynomial.C ((q : ℚ) ^ k) * d i)
  have hex : ∃ k, P k := by
    choose a ha using fun i => exists_IntP_pow (q := q) (d i)
    exact ⟨Finset.univ.sup a, fun i => ha i _ (Finset.le_sup (Finset.mem_univ i))⟩
  have hP0 : P 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hne (h ▸ Nat.find_spec hex)
    have hspec := Nat.find_spec hex
    rw [hk] at hspec
    obtain ⟨y', hy'⟩ : ∃ y' : Fin D.n → ℚ[X], y' = fun i => Polynomial.C ((q : ℚ) ^ (k + 1)) * d i := ⟨_, rfl⟩
    have hspec' : ∀ i, IntP q (y' i) := fun i => by rw [hy']; exact hspec i
    have hF : LamF D B (tabMul D c u y') = LamF D B (fun i => Polynomial.C ((q : ℚ) ^ (k + 1)) * w i) := by
      rw [← LamF_mul hf, hy', LamF_smul, LamF_smul, ← hab, mul_left_comm]
    have hT := LamF_injective hf hF
    have hK0 : LamK D D' B' u * LamK D D' B' y' = 0 := by
      rw [LamK_mul hf' hn hm hI u y' hu hspec', hT, LamK_C_mul hn _ (IntP_C_natCast_pow _) w hw, redK_C_pow_succ,
        map_zero, zero_mul]
    have hy0 : LamK D D' B' y' = 0 := (mul_eq_zero.1 hK0).resolve_left hK
    have hPk : P k := fun i => by
      have := IntP_div_of_redK (hspec' i) (redK_of_LamK_eq_zero hf' hn hy0 i)
      rw [hy'] at this
      rwa [← mul_assoc, ← Polynomial.C_mul, pow_succ, mul_comm ((q : ℚ) ^ k) q, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero), one_mul] at this
    exact absurd (Nat.find_min hex (by omega : k < Nat.find hex)) (not_not.2 hPk)
  have hd : ∀ i, IntP q (d i) := fun i => by
    have := hP0 i; rwa [pow_zero, Polynomial.C_1, one_mul] at this
  refine ⟨d, hd, rfl, ?_⟩
  rw [LamK_mul hf' hn hm hI u d hu hd, LamF_injective hf ((LamF_mul hf u d).symm.trans hab)]

end Inj

/-! ## Specialization of ideals -/

section Sp

open Risch.GC.K

variable {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc ℚ) (FF D)]
  {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {D' : Curve (Kbar q)} [Fact (Irreducible D'.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF D')]
  {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

variable (D D' B B' q) in
/-- **The specialization of an ideal of `OC D`**: the ideal of `OC D'` generated by the reductions of the lattice
elements in it. -/
noncomputable def spI (I : Ideal (K.OC D)) : Ideal (K.OC D') :=
  Ideal.span {u | ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ (∃ y ∈ I, (y : FF D) = LamF D B v) ∧
    (u : FF D') = LamK D D' B' v}

lemma spI_mul (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k))) (I J : Ideal (K.OC D)) :
    spI q D B D' B' I * spI q D B D' B' J ≤ spI q D B D' B' (I * J) := by
  rw [spI, spI, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨u, ⟨v, hv, ⟨y, hy, hyv⟩, huv⟩, u', ⟨v', hv', ⟨y', hy', hyv'⟩, huv'⟩, rfl⟩
  refine Submodule.subset_span ⟨tabMul D c v v', IntP_tabMul hI hv hv', ⟨y * y', Ideal.mul_mem_mul hy hy', ?_⟩, ?_⟩
  · rw [Subalgebra.coe_mul, hyv, hyv', LamF_mul hf]
  · rw [Subalgebra.coe_mul, huv, huv', LamK_mul hf' hn hm hI v v' hv hv']

lemma spI_mono {I J : Ideal (K.OC D)} (h : I ≤ J) : spI q D B D' B' I ≤ spI q D B D' B' J :=
  Ideal.span_mono fun _ ⟨v, hv, ⟨y, hy, hyv⟩, huv⟩ => ⟨v, hv, ⟨y, h hy, hyv⟩, huv⟩

lemma spI_top (h1 : ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1) :
    spI q D B D' B' ⊤ = ⊤ := by
  obtain ⟨v, hv, hF, hK⟩ := h1
  refine Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨v, hv, ⟨1, Submodule.mem_top, ?_⟩, ?_⟩) isUnit_one
  · rw [OneMemClass.coe_one, hF]
  · rw [OneMemClass.coe_one, hK]

lemma spI_pow (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    (h1 : ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1)
    (I : Ideal (K.OC D)) (k : ℕ) : spI q D B D' B' I ^ k ≤ spI q D B D' B' (I ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, spI_top h1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (spI_mul hf hf' hn hm hI _ _)

lemma spI_prod (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    (h1 : ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1)
    {ι : Type*} (s : Finset ι) (I : ι → Ideal (K.OC D)) :
    ∏ i ∈ s, spI q D B D' B' (I i) ≤ spI q D B D' B' (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.one_eq_top, spI_top h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Ideal.mul_mono_right ih).trans (spI_mul hf hf' hn hm hI _ _)

/-- Elements of the reduced lattice are integral. -/
lemma LamK_isIntegral (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n) (v : Fin D.n → ℚ[X]) :
    IsIntegral (Kbar q)[X] (LamK D D' B' v) := by
  have : Module.Finite (Kbar q)[X] (KR.ord hf') := Module.Finite.of_basis (KR.bO hf')
  have hw : ∀ j, IsIntegral (Kbar q)[X] (B'.elemR D' j) := fun j => by
    have hmem : B'.elemR D' j ∈ KR.ord hf' := by
      rw [← Subalgebra.mem_toSubmodule, KR.ord_toSubmodule hf']
      exact Submodule.subset_span ⟨j, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := (Kbar q)[X]) (⟨_, hmem⟩ : KR.ord hf')).map (KR.ord hf').val
  rw [LamK_eq hn]
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (hw _)

/-- **`sp(a·O) ⊆ ā·Ō`.** -/
lemma spI_span_le (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    (hspan : ∀ y : K.OC D, (y : FF D) ∈ Submodule.span ℚ[X] (Set.range (B.elemR D)))
    {u : Fin D.n → ℚ[X]} (hu : ∀ i, IntP q (u i)) (hK : LamK D D' B' u ≠ 0)
    (a : K.OC D) (ha : (a : FF D) = LamF D B u) (a' : K.OC D') (ha' : (a' : FF D') = LamK D D' B' u) :
    spI q D B D' B' (Ideal.span {a}) ≤ Ideal.span {a'} := by
  rw [spI, Ideal.span_le]
  rintro _ ⟨v, hv, ⟨y, hy, hyv⟩, huv⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨y', hy', hb, hK'⟩ := div_lattice hf hf' hn hm hI hu hv hK (hspan b)
    (by rw [← ha, ← hyv, Subalgebra.coe_mul, mul_comm])
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  refine ⟨⟨LamK D D' B' y', LamK_isIntegral hf' hn y'⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, huv, ha', hK', mul_comm]

end Sp

end Risch.GC.C5c
