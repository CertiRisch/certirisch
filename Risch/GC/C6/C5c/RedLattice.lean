import Risch.GC.C5c.RedLattice
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedIntegral

/-!
# ADR 0065 C5c-3: the lattice `⊕ ℤ_(p)[x]·wᵢ` and its reduction (§19.21, step 1)

Generic over a curve `D` over `K` with a basis `B` and certificate `c` (`BasisFacts`), and a curve `D'` over `𝔽̄_p`
with a basis `B'` and certificate `c'` whose table is the reduction of `c`'s. For coefficient vectors `c` with
`p`-integral entries (`IntP`): `LamF c = Σ cᵢ·wᵢ` in `FF D`, `LamK c = Σ c̄ᵢ·w̄ᵢ` in `FF D'`, and both are
multiplicative for the table product (`LamF_mul`, `LamK_mul`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

/-! ## `p`-integral polynomials and their reduction to `𝔽̄_p[x]` -/

/-- Every coefficient is `p`-integral. -/
def IntP (r : K[X]) : Prop := ∀ k, r.coeff k ∈ ZS hR

/-- The reduction to `𝔽̄_p[x]`. -/
noncomputable def redK (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (r : K[X]) : (Kbar R.p)[X] := resKbar R r

variable {hR}

lemma lift_of_IntP {r : K[X]} (h : IntP hR r) : ∃ r' : (ZS hR)[X], Lift qR r r' :=
  ⟨r.toSubring (ZS hR) fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact h n, (Polynomial.map_toSubring _ _ _).symm⟩

lemma IntP_of_lift {r : K[X]} {r' : (ZS hR)[X]} (h : Lift qR r r') : IntP hR r := fun k => by
  rw [h, Polynomial.coeff_map]; exact (r'.coeff k).2

lemma IntP.add {r s : K[X]} (hr : IntP hR r) (hs : IntP hR s) : IntP hR (r + s) := fun k => by
  rw [Polynomial.coeff_add]; exact (ZS hR).add_mem (hr k) (hs k)

lemma IntP.mul {r s : K[X]} (hr : IntP hR r) (hs : IntP hR s) : IntP hR (r * s) := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  obtain ⟨s', hs'⟩ := lift_of_IntP hs
  exact IntP_of_lift (lift_mul qR hr' hs')

lemma IntP.neg {r : K[X]} (hr : IntP hR r) : IntP hR (-r) := fun k => by
  rw [Polynomial.coeff_neg]; exact (ZS hR).neg_mem (hr k)

lemma IntP_zero : IntP hR 0 := fun k => by rw [Polynomial.coeff_zero]; exact (ZS hR).zero_mem

lemma IntP_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (h : ∀ i ∈ s, IntP hR (f i)) : IntP hR (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IntP_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IntP_intCast (r : ℤ[X]) : IntP hR (Polynomial.mapRingHom (Int.castRingHom K) r) := fun k => by
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  exact intCast_mem (ZS hR) _

lemma redK_of_lift {r : K[X]} {r' : (ZS hR)[X]} (h : Lift qR r r') :
    redK R r = (r'.map (σS hR)).map (algebraMap (ZMod R.p) (Kbar R.p)) := by
  rw [redK, resKbar_eq hR, rPoly_of_lift _ h]

lemma redK_add {r s : K[X]} (hr : IntP hR r) (hs : IntP hR s) : redK R (r + s) = redK R r + redK R s := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  obtain ⟨s', hs'⟩ := lift_of_IntP hs
  rw [redK_of_lift (lift_add qR hr' hs'), redK_of_lift hr', redK_of_lift hs', Polynomial.map_add, Polynomial.map_add]

lemma redK_mul {r s : K[X]} (hr : IntP hR r) (hs : IntP hR s) : redK R (r * s) = redK R r * redK R s := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  obtain ⟨s', hs'⟩ := lift_of_IntP hs
  rw [redK_of_lift (lift_mul qR hr' hs'), redK_of_lift hr', redK_of_lift hs', Polynomial.map_mul, Polynomial.map_mul]

lemma redK_zero (hR : R.Realizes σ) : redK R 0 = 0 := by
  rw [redK_of_lift (hR := hR) (lift_zero _), Polynomial.map_zero, Polynomial.map_zero]

lemma redK_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (h : ∀ i ∈ s, IntP hR (f i)) :
    redK R (∑ i ∈ s, f i) = ∑ i ∈ s, redK R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, redK_zero hR]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IntP hR (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, redK_add (h a (Finset.mem_insert_self a s)) (IntP_sum s f hs),
      ih hs]

/-- On integer polynomials, `redK` is the cast. -/
lemma redK_intCast (hR : R.Realizes σ) (r : ℤ[X]) :
    redK R (Polynomial.mapRingHom (Int.castRingHom K) r) = Polynomial.mapRingHom (Int.castRingHom (Kbar R.p)) r := by
  ext k
  rw [redK, coeff_resKbar hR, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, eq_intCast, eq_intCast, res_eq_σS hR ⟨_, intCast_mem _ (r.coeff k)⟩,
    show (⟨((r.coeff k : ℤ) : K), intCast_mem _ (r.coeff k)⟩ : ZS hR) = ((r.coeff k : ℤ) : ZS hR) from
      Subtype.ext (by simp), map_intCast, map_intCast]

/-- The reduction of a `CompPoly` reduction mapped to `𝔽̄_p` is `redK`. -/
lemma tp_pm_rc (a : Poly K) :
    tp (CM.pm (algebraMap (ZMod R.p) (Kbar R.p)) (rc qR a)) = redK R (tp a) := by
  rw [CM.toPoly_pm, tp_rc, redK, resKbar_eq hR]

/-! ## The lattice maps -/

section Lattice

variable (D : Curve K) [Nontrivial (FF D)] (B : OrderBasis K) (c : MaxCert K)
  (D' : Curve (Kbar R.p)) [Nontrivial (FF D')] (B' : OrderBasis (Kbar R.p)) (c' : MaxCert (Kbar R.p))

/-- `Σ cᵢ·wᵢ` in `FF D`. -/
noncomputable def LamF (v : Fin D.n → K[X]) : FF D := ∑ i, algebraMap K[X] (FF D) (v i) * B.elemR D i

/-- `Σ c̄ᵢ·w̄ᵢ` in `FF D'` (the index read in `D'`, as `latKK`). -/
noncomputable def LamK (v : Fin D.n → K[X]) : FF D' :=
  ∑ i : Fin D.n, if h : (i : ℕ) < D'.n then algebraMap (Kbar R.p)[X] (FF D') (redK R (v i)) * B'.elemR D' ⟨i, h⟩ else 0

/-- The table product of coefficient vectors. -/
noncomputable def tabMul (v w : Fin D.n → K[X]) : Fin D.n → K[X] := fun k =>
  ∑ i, ∑ j, v i * w j * tp (m3 c i j k)

variable {D B c D' B' c'}

lemma sum_comm3 {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → Fin n → Fin n → M) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

lemma LamF_mul (hf : KR.BasisFacts D B c) (v w : Fin D.n → K[X]) :
    LamF D B v * LamF D B w = LamF D B (tabMul D c v w) := by
  have hmul : ∀ i j : Fin D.n, B.elemR D i * B.elemR D j =
      ∑ k : Fin D.n, algebraMap K[X] (FF D) (tp (m3 c i j k)) * B.elemR D k := fun i j => by
    have := KR.bv_mul hf i j
    rw [KR.bv_eq_elem hf] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _
  set g : Fin D.n → Fin D.n → Fin D.n → FF D := fun i j k =>
    algebraMap K[X] (FF D) (v i * w j * tp (m3 c i j k)) * B.elemR D k
  have h1 : LamF D B v * LamF D B w = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [LamF, LamF, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap K[X] (FF D) (v i) * B.elemR D i * (algebraMap K[X] (FF D) (w j) * B.elemR D j) =
      algebraMap K[X] (FF D) (v i * w j) * (B.elemR D i * B.elemR D j) by rw [map_mul]; ring, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, map_mul]; ring
  have h2 : LamF D B (tabMul D c v w) = ∑ k, ∑ i, ∑ j, g i j k := by
    rw [LamF]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tabMul, map_sum, Finset.sum_mul, g]
  rw [h1, h2, sum_comm3]

/-- `LamK` with the index cast away (`D'.n = D.n`). -/
lemma LamK_eq (hn : D'.n = D.n) (v : Fin D.n → K[X]) :
    LamK D D' B' v = ∑ i : Fin D.n, algebraMap (Kbar R.p)[X] (FF D') (redK R (v i)) * B'.elemR D' (finCongr hn.symm i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos (by rw [hn]; exact i.2)]
  rfl

lemma LamK_mul (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    (v w : Fin D.n → K[X]) (hv : ∀ i, IntP hR (v i)) (hw : ∀ i, IntP hR (w i)) :
    LamK D D' B' v * LamK D D' B' w = LamK D D' B' (tabMul D c v w) := by
  set e : Fin D.n ≃ Fin D'.n := finCongr hn.symm
  have hmul : ∀ i j : Fin D.n, B'.elemR D' (e i) * B'.elemR D' (e j) =
      ∑ k : Fin D.n, algebraMap (Kbar R.p)[X] (FF D') (redK R (tp (m3 c i j k))) * B'.elemR D' (e k) := fun i j => by
    have := KR.bv_mul hf' (e i) (e j)
    rw [KR.bv_eq_elem hf'] at this
    rw [this, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, KR.mm, hm]
    rfl
  have hInt : ∀ i j k, IntP hR (v i * w j * tp (m3 c i j k)) := fun i j k => ((hv i).mul (hw j)).mul (hI i j k)
  set g : Fin D.n → Fin D.n → Fin D.n → FF D' := fun i j k =>
    algebraMap (Kbar R.p)[X] (FF D') (redK R (v i * w j * tp (m3 c i j k))) * B'.elemR D' (e k)
  have h1 : LamK D D' B' v * LamK D D' B' w = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [LamK_eq hn, LamK_eq hn, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap (Kbar R.p)[X] (FF D') (redK R (v i)) * B'.elemR D' (e i) *
        (algebraMap (Kbar R.p)[X] (FF D') (redK R (w j)) * B'.elemR D' (e j)) =
      algebraMap (Kbar R.p)[X] (FF D') (redK R (v i) * redK R (w j)) * (B'.elemR D' (e i) * B'.elemR D' (e j)) by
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

lemma mem_Zq_div (a : ℤ) (b : ℕ) (hb : (b : ZMod R.p) ≠ 0) : ((a : K) / b) ∈ ZS hR := by
  have hbS : (b : K) ∈ ZS hR := natCast_mem _ b
  have hbinv : (b : K)⁻¹ ∈ ZS hR := (RedData.ofPrime R hR).inv_mem _ hbS (by
    rw [show (⟨(b : K), hbS⟩ : ZS hR) = (b : ZS hR) from Subtype.ext (by simp), map_natCast]; exact hb)
  rw [div_eq_mul_inv]; exact (ZS hR).mul_mem (intCast_mem _ a) hbinv

lemma div_mem_Zq {r : K} (hr : r ∈ ZS hR) (h0 : R.res r = 0) : r / (R.p : K) ∈ ZS hR := by
  obtain ⟨y, hy⟩ := exists_eq_p_mul hR ⟨r, hr⟩ (by rw [← res_eq_σS hR ⟨r, hr⟩]; exact h0)
  have hr' : r = R.p * (y : K) := congrArg Subtype.val hy
  have hq : (R.p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero
  rw [hr', mul_div_cancel_left₀ _ hq]; exact y.2

lemma exists_pow_mul_mem (r : K) : ∃ a : ℕ, ∀ k ≥ a, (R.p : K) ^ k * r ∈ ZS hR := by
  by_cases hr : r = 0
  · exact ⟨0, fun k _ => by rw [hr, mul_zero]; exact (ZS hR).zero_mem⟩
  have hy0 : σ r ≠ 0 := (map_ne_zero σ).2 hr
  refine ⟨(-(σ r).valuation).toNat, fun k hk => ?_⟩
  rw [mem_ZS, map_mul, norm_mul, norm_σ_pow_p, Padic.norm_eq_zpow_neg_valuation hy0,
    ← zpow_add₀ (by linarith [one_lt_p (R := R)])]
  refine zpow_le_one_of_nonpos₀ (one_lt_p).le ?_
  have h1 : -(σ r).valuation ≤ ((-(σ r).valuation).toNat : ℤ) := Int.self_le_toNat _
  have h2 : (((-(σ r).valuation).toNat : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  linarith

lemma IntP_div_of_redK {r : K[X]} (hr : IntP hR r) (h0 : redK R r = 0) :
    IntP hR (Polynomial.C ((R.p : K)⁻¹) * r) := fun k => by
  have hr0 : rPoly qR r = 0 :=
    Polynomial.map_injective _ (algebraMap (ZMod R.p) (Kbar R.p)).injective
      (by rw [Polynomial.map_zero, ← resKbar_eq hR]; exact h0)
  have hk : R.res (r.coeff k) = 0 := by
    rw [show R.res = (RedData.ofPrime R hR).ρ from rfl, ← coeff_rPoly, hr0, Polynomial.coeff_zero]
  rw [Polynomial.coeff_C_mul, inv_mul_eq_div]
  exact div_mem_Zq (hr k) hk

lemma exists_IntP_pow (r : K[X]) : ∃ a : ℕ, ∀ k ≥ a, IntP hR (Polynomial.C ((R.p : K) ^ k) * r) := by
  classical
  choose f hf using fun n => exists_pow_mul_mem (hR := hR) (r.coeff n)
  refine ⟨r.support.sup f, fun k hk j => ?_⟩
  rw [Polynomial.coeff_C_mul]
  by_cases hj : j ∈ r.support
  · exact hf j k ((Finset.le_sup hj).trans hk)
  · rw [Polynomial.notMem_support_iff.1 hj, mul_zero]; exact (ZS hR).zero_mem

lemma IntP_C_natCast_pow (k : ℕ) : IntP hR (Polynomial.C ((R.p : K) ^ k)) := fun j => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact (ZS hR).pow_mem (natCast_mem (ZS hR) R.p) k
  · exact (ZS hR).zero_mem

lemma redK_C_pow_succ (hR : R.Realizes σ) (k : ℕ) : redK R (Polynomial.C ((R.p : K) ^ (k + 1))) = 0 := by
  have hl : Lift (RedData.ofPrime R hR) (Polynomial.C ((R.p : K) ^ (k + 1))) (Polynomial.C (pS hR ^ (k + 1))) := by
    rw [Lift, Polynomial.map_C]; rfl
  have hφp : (RedData.ofPrime R hR).φ (pS hR) = 0 := by
    rw [show pS hR = (R.p : ZS hR) from Subtype.ext rfl, map_natCast, ZMod.natCast_self]
  rw [redK, resKbar_eq hR, rPoly_of_lift _ hl, Polynomial.map_C, map_pow, hφp, zero_pow (Nat.succ_ne_zero k),
    Polynomial.C_0, Polynomial.map_zero]

end Div

/-! ## Injectivity, and division in the lattice -/

section Inj

variable {D : Curve K} [Nontrivial (FF D)] {B : OrderBasis K} {c : MaxCert K}
  {D' : Curve (Kbar R.p)} [Nontrivial (FF D')] {B' : OrderBasis (Kbar R.p)} {c' : MaxCert (Kbar R.p)}

lemma LamF_smul (s : K[X]) (v : Fin D.n → K[X]) :
    LamF D B (fun i => s * v i) = algebraMap K[X] (FF D) s * LamF D B v := by
  rw [LamF, LamF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

lemma LamF_injective (hf : KR.BasisFacts D B c) {v w : Fin D.n → K[X]} (h : LamF D B v = LamF D B w) : v = w := by
  have hli := KR.bv_indepA hf
  rw [KR.bv_eq_elem hf] at hli
  have h0 : ∑ i, (v i - w i) • B.elemR D i = 0 := by
    rw [show (∑ i, (v i - w i) • B.elemR D i) = LamF D B v - LamF D B w by
      rw [LamF, LamF, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_sub, sub_mul], h, sub_self]
  funext i
  exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ h0 i)

lemma redK_of_LamK_eq_zero (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n) {v : Fin D.n → K[X]}
    (h : LamK D D' B' v = 0) (i : Fin D.n) : redK R (v i) = 0 := by
  have hli := KR.bv_indepA hf'
  rw [KR.bv_eq_elem hf'] at hli
  set e : Fin D.n ≃ Fin D'.n := finCongr hn.symm
  rw [LamK_eq hn] at h
  have h0 : ∑ j : Fin D'.n, redK R (v (e.symm j)) • B'.elemR D' j = 0 := by
    rw [← h, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Equiv.apply_symm_apply]
  have := (Fintype.linearIndependent_iff.1 hli) _ h0 (e i)
  rwa [Equiv.symm_apply_apply] at this

lemma LamK_C_mul (hn : D'.n = D.n) (s : K[X]) (hs : IntP hR s) (v : Fin D.n → K[X]) (hv : ∀ i, IntP hR (v i)) :
    LamK D D' B' (fun i => s * v i) = algebraMap (Kbar R.p)[X] (FF D') (redK R s) * LamK D D' B' v := by
  rw [LamK_eq hn, LamK_eq hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [redK_mul hs (hv i), map_mul, mul_assoc]

lemma IntP_tabMul (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k))) {v w : Fin D.n → K[X]} (hv : ∀ i, IntP hR (v i))
    (hw : ∀ i, IntP hR (w i)) (k : Fin D.n) : IntP hR (tabMul D c v w k) :=
  IntP_sum _ _ fun i _ => IntP_sum _ _ fun j _ => ((hv i).mul (hw j)).mul (hI i j k)

/-- **Division in the lattice.** If `a = LamF u` has a nonzero reduction and `a·b = LamF w` with `b ∈ ⊕ K[x]·wᵢ`,
then `b = LamF y` with `y` integral, and `w̄ = ā·ȳ`. -/
theorem div_lattice (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    [NoZeroDivisors (FF D')]
    {u w : Fin D.n → K[X]} (hu : ∀ i, IntP hR (u i)) (hw : ∀ i, IntP hR (w i)) (hK : LamK D D' B' u ≠ 0)
    {b : FF D} (hb : b ∈ Submodule.span K[X] (Set.range (B.elemR D))) (hab : LamF D B u * b = LamF D B w) :
    ∃ y : Fin D.n → K[X], (∀ i, IntP hR (y i)) ∧ b = LamF D B y ∧ LamK D D' B' w = LamK D D' B' u * LamK D D' B' y := by
  classical
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 hb
  have hbd : ∑ i, d i • B.elemR D i = LamF D B d := Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [hbd] at hab ⊢
  let P : ℕ → Prop := fun k => ∀ i, IntP hR (Polynomial.C ((R.p : K) ^ k) * d i)
  have hex : ∃ k, P k := by
    choose a ha using fun i => exists_IntP_pow (hR := hR) (d i)
    exact ⟨Finset.univ.sup a, fun i => ha i _ (Finset.le_sup (Finset.mem_univ i))⟩
  have hP0 : P 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hne (h ▸ Nat.find_spec hex)
    have hspec := Nat.find_spec hex
    rw [hk] at hspec
    obtain ⟨y', hy'⟩ : ∃ y' : Fin D.n → K[X], y' = fun i => Polynomial.C ((R.p : K) ^ (k + 1)) * d i := ⟨_, rfl⟩
    have hspec' : ∀ i, IntP hR (y' i) := fun i => by rw [hy']; exact hspec i
    have hF : LamF D B (tabMul D c u y') = LamF D B (fun i => Polynomial.C ((R.p : K) ^ (k + 1)) * w i) := by
      rw [← LamF_mul hf, hy', LamF_smul, LamF_smul, ← hab, mul_left_comm]
    have hT := LamF_injective hf hF
    have hK0 : LamK D D' B' u * LamK D D' B' y' = 0 := by
      rw [LamK_mul hf' hn hm hI u y' hu hspec', hT, LamK_C_mul hn _ (IntP_C_natCast_pow _) w hw, redK_C_pow_succ hR,
        map_zero, zero_mul]
    have hy0 : LamK D D' B' y' = 0 := (mul_eq_zero.1 hK0).resolve_left hK
    have hPk : P k := fun i => by
      have := IntP_div_of_redK (hspec' i) (redK_of_LamK_eq_zero hf' hn hy0 i)
      rw [hy'] at this
      rwa [← mul_assoc, ← Polynomial.C_mul, pow_succ, mul_comm ((R.p : K) ^ k) (R.p : K), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero), one_mul] at this
    exact absurd (Nat.find_min hex (by omega : k < Nat.find hex)) (not_not.2 hPk)
  have hd : ∀ i, IntP hR (d i) := fun i => by
    have := hP0 i; rwa [pow_zero, Polynomial.C_1, one_mul] at this
  refine ⟨d, hd, rfl, ?_⟩
  rw [LamK_mul hf' hn hm hI u d hu hd, LamF_injective hf ((LamF_mul hf u d).symm.trans hab)]

end Inj

/-! ## Specialization of ideals -/

section Sp

open Risch.GC.K

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]
  {B : OrderBasis K} {c : MaxCert K}
  {D' : Curve (Kbar R.p)} [Fact (Irreducible D'.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF D')]
  {B' : OrderBasis (Kbar R.p)} {c' : MaxCert (Kbar R.p)}

variable (D D' B B' hR) in
/-- **The specialization of an ideal of `OC D`**: the ideal of `OC D'` generated by the reductions of the lattice
elements in it. -/
noncomputable def spI (I : Ideal (Risch.GC.K.OC D)) : Ideal (Risch.GC.K.OC D') :=
  Ideal.span {u | ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ (∃ y ∈ I, (y : FF D) = LamF D B v) ∧
    (u : FF D') = LamK D D' B' v}

lemma spI_mul (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k))) (I J : Ideal (Risch.GC.K.OC D)) :
    spI hR D B D' B' I * spI hR D B D' B' J ≤ spI hR D B D' B' (I * J) := by
  rw [spI, spI, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨u, ⟨v, hv, ⟨y, hy, hyv⟩, huv⟩, u', ⟨v', hv', ⟨y', hy', hyv'⟩, huv'⟩, rfl⟩
  refine Submodule.subset_span ⟨tabMul D c v v', IntP_tabMul hI hv hv', ⟨y * y', Ideal.mul_mem_mul hy hy', ?_⟩, ?_⟩
  · rw [Subalgebra.coe_mul, hyv, hyv', LamF_mul hf]
  · rw [Subalgebra.coe_mul, huv, huv', LamK_mul hf' hn hm hI v v' hv hv']

lemma spI_mono {I J : Ideal (Risch.GC.K.OC D)} (h : I ≤ J) : spI hR D B D' B' I ≤ spI hR D B D' B' J :=
  Ideal.span_mono fun _ ⟨v, hv, ⟨y, hy, hyv⟩, huv⟩ => ⟨v, hv, ⟨y, h hy, hyv⟩, huv⟩

lemma spI_top (h1 : ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1) :
    spI hR D B D' B' ⊤ = ⊤ := by
  obtain ⟨v, hv, hF, hK⟩ := h1
  refine Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨v, hv, ⟨1, Submodule.mem_top, ?_⟩, ?_⟩) isUnit_one
  · rw [OneMemClass.coe_one, hF]
  · rw [OneMemClass.coe_one, hK]

lemma spI_pow (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    (h1 : ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1)
    (I : Ideal (Risch.GC.K.OC D)) (k : ℕ) : spI hR D B D' B' I ^ k ≤ spI hR D B D' B' (I ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, spI_top h1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (spI_mul hf hf' hn hm hI _ _)

lemma spI_prod (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    (h1 : ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1)
    {ι : Type*} (s : Finset ι) (I : ι → Ideal (Risch.GC.K.OC D)) :
    ∏ i ∈ s, spI hR D B D' B' (I i) ≤ spI hR D B D' B' (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.one_eq_top, spI_top h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Ideal.mul_mono_right ih).trans (spI_mul hf hf' hn hm hI _ _)

/-- Elements of the reduced lattice are integral. -/
lemma LamK_isIntegral (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n) (v : Fin D.n → K[X]) :
    IsIntegral (Kbar R.p)[X] (LamK D D' B' v) := by
  have : Module.Finite (Kbar R.p)[X] (KR.ord hf') := Module.Finite.of_basis (KR.bO hf')
  have hw : ∀ j, IsIntegral (Kbar R.p)[X] (B'.elemR D' j) := fun j => by
    have hmem : B'.elemR D' j ∈ KR.ord hf' := by
      rw [← Subalgebra.mem_toSubmodule, KR.ord_toSubmodule hf']
      exact Submodule.subset_span ⟨j, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := (Kbar R.p)[X]) (⟨_, hmem⟩ : KR.ord hf')).map (KR.ord hf').val
  rw [LamK_eq hn]
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (hw _)

/-- **`sp(a·O) ⊆ ā·Ō`.** -/
lemma spI_span_le (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    (hspan : ∀ y : Risch.GC.K.OC D, (y : FF D) ∈ Submodule.span K[X] (Set.range (B.elemR D)))
    {u : Fin D.n → K[X]} (hu : ∀ i, IntP hR (u i)) (hK : LamK D D' B' u ≠ 0)
    (a : Risch.GC.K.OC D) (ha : (a : FF D) = LamF D B u) (a' : Risch.GC.K.OC D') (ha' : (a' : FF D') = LamK D D' B' u) :
    spI hR D B D' B' (Ideal.span {a}) ≤ Ideal.span {a'} := by
  rw [spI, Ideal.span_le]
  rintro _ ⟨v, hv, ⟨y, hy, hyv⟩, huv⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨y', hy', hb, hK'⟩ := div_lattice hf hf' hn hm hI hu hv hK (hspan b)
    (by rw [← ha, ← hyv, Subalgebra.coe_mul, mul_comm])
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  refine ⟨⟨LamK D D' B' y', LamK_isIntegral hf' hn y'⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, huv, ha', hK', mul_comm]

end Sp

end Risch.GC.C5c.OverK
