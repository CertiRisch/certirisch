import Risch.AlgC.M4.P6.PrinLinP
import Risch.AlgC.M2.RB.PrinKSpec

/-!
# ADR 0062 P6-S6 (completeness): `prinOfP` at the places at infinity

On a `SuppFacts` support whose places at infinity have `e = 1` (true on P; checked by `precPP`):
- `inf_listed`: every place at infinity is a listed one (`Risch.GC.K.fibre_complete_of_basis` on `C.atInf`);
- `val_poly_inf`: a nonzero polynomial `p(x)` has value `exp(e·deg p)` there;
- `condInfBlock_iff`: the block of `condInfP` at the `i`-th place vanishes iff `v(z) ≤ exp(M − t)`, where `z = vecL u`
  has its coordinates within the weight `M` and `t` is the block's length (`u* = t^M·φ(z)`, `ord t = 1`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K CompPoly Risch.AlgC.M2 IsDedekindDomain
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma orderTop_npowP {Kc : Type} [Field Kc] (x : LaurentSeries Kc) (m : ℕ) :
    (x ^ m).orderTop = m • x.orderTop := by
  induction m with
  | zero => simp [HahnSeries.orderTop_one]
  | succ m ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- **Every place at infinity is listed.** -/
lemma inf_listed (hs : SuppFacts S C B mc Bi mci s) (w : InfPlace C) :
    ∃ i : Fin s.inf.places.length, PlaceIs C.atInf (s.inf.places.get i) w.1.asIdeal := by
  obtain ⟨P, -, hP, -, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis Bi mci hs.inf s.inf hs.fibInf
  have hlo : w.1.asIdeal.LiesOver (Ideal.span {tp s.inf.π}) := by
    rw [hs.piInf, pXK, CPolynomial.X_toPoly]
    constructor
    have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    refine hmax.eq_of_le (Ideal.comap_ne_top _ w.1.isPrime.ne_top) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact w.2
  obtain ⟨i, hi⟩ := hcomp w.1.asIdeal w.1.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  exact ⟨i, ε, hε, hi ▸ hv⟩

/-- From the bridge, the exact value. -/
lemma val_eq_of_orderTop {x : WithZero (Multiplicative ℤ)} {o : WithTop ℤ} (d : ℤ) (ho : o = (d : WithTop ℤ))
    (hbr : ∀ k : ℤ, x ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ o) : x = WithZero.exp (-d) := by
  have h1 : x ≤ WithZero.exp (-d) := (hbr (-d)).2 (by rw [ho, neg_neg])
  have h2 : ¬ x ≤ WithZero.exp (-d - 1) := fun h => by
    have := (hbr (-d - 1)).1 h
    rw [ho, WithTop.coe_le_coe] at this; omega
  rcases eq_or_ne x 0 with rfl | hx
  · exact absurd zero_le' h2
  · rw [← WithZero.exp_log hx] at h1 h2 ⊢
    rw [WithZero.exp_le_exp] at h1 h2
    congr 1; omega

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- **A nonzero polynomial at a place at infinity**: `v(p(x)) = exp(e·deg p)`. -/
lemma val_poly_inf (hs : SuppFacts S C B mc Bi mci s) (i : Fin s.inf.places.length) (w : InfPlace C)
    (hw : PlaceIs C.atInf (s.inf.places.get i) w.1.asIdeal) (p : Poly K) (hp : tp p ≠ 0) :
    Place.val C (.inr w) (ιA (tp p)) = WithZero.exp (((s.inf.places.get i).e * p.natDegree : ℕ) : ℤ) := by
  have pc : PlaceCheck S C.atInf Bi pXK (s.inf.places.get i) := by
    have hc : checkPlaceK S C.atInf Bi s.inf.π (s.inf.places.get i) = true :=
      (Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.get_mem _ i)
    have := Risch.GC.K.placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := s.inf.places.get i) hc
    rwa [hs.piInf] at this
  obtain ⟨w0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf i
  obtain rfl : w = w0 := (huniq w).1 hw
  have : Fact (Irreducible (tp (s.inf.places.get i).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hε' : IsExpansion C.atInf (s.inf.places.get i) (RingEquiv.refl _) ε := hε
  set d := p.natDegree with hd
  have hid : ιI (tp (recip p d)) = (xF C.atInf) ^ d * phiInf C (ιA (tp p)) :=
    Risch.GC.K.phiInf_recip C p d (by rw [← CPolynomial.natDegree_toPoly])
  have hc0 : (tp (recip p d)).coeff 0 ≠ 0 := by
    rw [tp_recip_coeff, if_pos (Nat.zero_le _), Nat.sub_zero, hd, CPolynomial.natDegree_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.2 hp
  have hu := Risch.GC.K.orderTop_unit hε' pc _ hc0
  have ht := Risch.GC.K.orderTop_t hε' pc
  rw [hid, map_mul, map_pow, HahnSeries.orderTop_mul, orderTop_npowP, ht] at hu
  have hord : (ε (phiInf C (ιA (tp p)))).orderTop = ((-(((s.inf.places.get i).e * d : ℕ) : ℤ)) : WithTop ℤ) := by
    revert hu
    cases h : (ε (phiInf C (ιA (tp p)))).orderTop with
    | top => intro hu; simp at hu
    | coe o =>
      intro hu
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe] at hu
      congr 1; push_cast at hu ⊢; simp only [nsmul_eq_mul] at hu; push_cast at hu; linarith
  rw [val_eq_of_orderTop _ hord (fun k => hbr _ k), neg_neg]

/-- **A block of the rows at infinity reads the value.** With `z = vecL u` of weight `≤ M` and `e = 1` at the `i`-th
place, the block of length `t ≤ N` vanishes iff `v(z) ≤ exp(M − t)`. -/
lemma condInfBlock_iff (hs : SuppFacts S C B mc Bi mci s) {mcI : MaxCert K}
    (hmaxI : BasisFacts C.atInf (powBK C.atInf.n) mcI) (i : Fin s.inf.places.length) (he : (s.inf.places.get i).e = 1)
    (w : InfPlace C) (hw : PlaceIs C.atInf (s.inf.places.get i) w.1.asIdeal) (u : List (Poly K)) (M : ℕ)
    (hdeg : ∀ k < C.n, lget u k ≠ 0 → (lget u k).natDegree + k ≤ M) (t : ℕ)
    (ht : t ≤ (s.inf.places.get i).ys.length) (hE : C.infExp = 1) :
    (∀ r, (condVecK C.atInf (s.inf.places.get i) t (uStarP C.n M u)).getD r 0 = 0) ↔
      Place.val C (.inr w) (vecL (powBK C.n) C u) ≤ WithZero.exp ((M : ℤ) - t) := by
  have pc : PlaceCheck S C.atInf Bi pXK (s.inf.places.get i) := by
    have hc : checkPlaceK S C.atInf Bi s.inf.π (s.inf.places.get i) = true :=
      (Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.get_mem _ i)
    have := Risch.GC.K.placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := s.inf.places.get i) hc
    rwa [hs.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places.get i).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨w0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf i
  obtain rfl : w = w0 := (huniq w).1 hw
  have hε' : IsExpansion C.atInf (s.inf.places.get i) (RingEquiv.refl _) ε := hε
  rw [condVecK_zero_iff hmaxI _ (monic_of_lc pc.μlc) hε' t ht _, M1.coeff_zero_iff_orderTop]
  rw [Risch.GC.K.numTrue, Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one, Risch.GC.K.ofPS_sigma]
  change ((t : ℤ) : WithTop ℤ) ≤ (ε (vecL (powBK C.atInf.n) C.atInf (uStarP C.n M u))).orderTop ↔ _
  rw [← phiInf_vecL_uStar C hE u M hdeg, map_mul, map_pow, HahnSeries.orderTop_mul, orderTop_npowP,
    Risch.GC.K.orderTop_t hε' pc, he, hbr]
  cases h : (ε (phiInf C (vecL (powBK C.n) C u))).orderTop with
  | top => simp
  | coe o =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    simp only [nsmul_eq_mul, Nat.cast_one, mul_one]
    constructor <;> intro h <;> omega

end Risch.AlgC.M4.P6
