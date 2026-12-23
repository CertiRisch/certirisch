import Risch.GK.BC.SuppOk
import Risch.AlgC.M3.FibreNamed
/-!
# ADR 0060 stage S3: part A's base change of a fibre over `π = x` (general)

**General.** Over any `K`, `x` stays irreducible: `b2_facs Fs ((CM.pm φ) x) = [x]`, so part A's filter keeps
every factor of every place's `μ` (`b2_piOf … = x`), the `K`-places over `x` are all `(w, μₖ)`, and their
sum condition is the ℚ fibre's (`Σ_{μₖ ∣ μ} deg μₖ = deg μ`). Used for the fibre at infinity (`π = t`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.AlgC IsDedekindDomain
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

namespace Risch.GK.BC
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

local notation "tp" => CPolynomial.toPoly

lemma tp_mapP_pX : tp ((CM.pm φ) (pXK : Poly K₀)) = X := by
  rw [ebc_toPoly_mapP, show tp (pXK : Poly K₀) = X from CPolynomial.X_toPoly, Polynomial.map_X]

lemma mapP_pX_ne : (CM.pm φ) (pXK : Poly K₀) ≠ 0 := fun h0 => by
  have := tp_mapP_pX φ; rw [h0, CPolynomial.toPoly_zero] at this; exact X_ne_zero this.symm

/-- **`x` stays irreducible over `K`.** -/
lemma b2_facs_pX (Fs : FactorSystem K) : b2_facs Fs ((CM.pm φ) (pXK : Poly K₀)) = [pXK] := by
  have hne := mapP_pX_ne φ
  have hall : ∀ q ∈ b2_facs Fs ((CM.pm φ) (pXK : Poly K₀)), q = pXK := by
    intro q hq
    have hlc := b2_facs_lc Fs hne hq
    have hirr := b2_facs_irr Fs hne hq
    have hdvd := b2_facs_dvd Fs hne hq
    rw [tp_mapP_pX] at hdvd
    apply CPolynomial.toPoly_injective
    rw [show tp (pXK : Poly K) = X from CPolynomial.X_toPoly]
    exact Polynomial.eq_of_monic_of_associated (Risch.GC.K.monic_of_lc hlc) monic_X
      (hirr.associated_of_dvd irreducible_X hdvd)
  have hprod := b2_facs_prod Fs hne (by
      rw [CPolynomial.leadingCoeff_toPoly, tp_mapP_pX, leadingCoeff_X])
    (by rw [tp_mapP_pX]; exact irreducible_X.squarefree)
  rw [tp_mapP_pX] at hprod
  have hrep : b2_facs Fs ((CM.pm φ) (pXK : Poly K₀)) = List.replicate (b2_facs Fs ((CM.pm φ) (pXK : Poly K₀))).length pXK :=
    List.eq_replicate_iff.2 ⟨rfl, hall⟩
  rw [hrep, List.map_replicate, List.prod_replicate,
    show tp (pXK : Poly K) = X from CPolynomial.X_toPoly] at hprod
  have hlen := congrArg Polynomial.natDegree hprod
  rw [natDegree_X, natDegree_X_pow] at hlen
  rw [hrep, ← hlen]; rfl

/-- The degrees of a squarefree monic polynomial's factors add up to its degree. -/
lemma sum_natDegree_facs (Fs : FactorSystem K) {g : Poly K} (hg : g ≠ 0) (hlc : g.leadingCoeff = 1)
    (hsq : Squarefree (tp g)) : ((b2_facs Fs g).map fun q => q.natDegree).sum = g.natDegree := by
  have hprod := b2_facs_prod Fs hg hlc hsq
  have h := congrArg Polynomial.natDegree hprod
  rw [← Multiset.prod_coe, natDegree_multiset_prod_of_monic _ (fun f hf => ?_), Multiset.map_coe,
    Multiset.sum_coe, List.map_map] at h
  · rw [CPolynomial.natDegree_toPoly, h]
    exact congrArg List.sum (List.map_congr_left fun q _ => by
      simp only [Function.comp_apply, CPolynomial.natDegree_toPoly])
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hf)
    exact Risch.GC.K.monic_of_lc (b2_facs_lc Fs hg hq)

lemma sum_map_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

omit [CharZero K₀] in
lemma pXK_natDegree : (pXK : Poly K₀).natDegree = 1 := by
  rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly K₀) = X from CPolynomial.X_toPoly,
    Polynomial.natDegree_X]

/-- **The sum condition over `x`:** the `K`-places of a checked ℚ fibre over `π = x` satisfy the ℚ
fibre's sum condition. -/
lemma b2_sum_pX (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K) {D : Curve K₀}
    [Fact (Irreducible D.toPolyK)] {B : OrderBasis K₀}
    (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ D B z.1 = true) (hπ : z.1.π = (pXK : Poly K₀)) :
    (((b2_H φ S Fs z pXK).map Prod.fst).map fun w => w.e * (w.μ.natDegree / (pXK : Poly K).natDegree)).sum =
      D.n := by
  obtain ⟨hpl, hsum, -⟩ := Risch.GC.K.checkFibre_spec hfw
  have hd1 : (pXK : Poly K).natDegree = 1 := by
    rw [CPolynomial.natDegree_toPoly, show tp (pXK : Poly K) = X from CPolynomial.X_toPoly, natDegree_X]
  have hdQ : ((pXK : Poly K₀) : (Poly K₀)).natDegree = 1 := pXK_natDegree
  rw [List.map_map]
  unfold b2_H
  rw [sum_map_flatMap_nat]
  rw [hπ, hdQ] at hsum
  simp only [Nat.div_one] at hsum
  rw [← hsum]
  conv_rhs => rw [show z.1.places = (z.1.places.zip z.2).map Prod.fst from (List.map_fst_zip (by omega)).symm,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hwc := hpl _ (List.of_mem_zip hp).1
  have pc := Risch.GC.K.placeCheck_of hwc
  have hne := b2_mapP_ne_zero φ pc.μlc
  have hfilt : ((b2_facs Fs ((CM.pm φ) p.1.μ)).filter fun μk => decide (b2_piOf φ Fs z.1.π p.1.α μk = pXK)) =
      b2_facs Fs ((CM.pm φ) p.1.μ) := by
    refine List.filter_eq_self.2 fun μk hμk => ?_
    have h1 := (b2_piOf_facts φ Fs hwc hμk).1
    rw [hπ, b2_facs_pX, List.mem_singleton] at h1
    rw [hπ, h1]; simp
  rw [hfilt]
  simp only [Function.comp_apply, show ∀ μk : Poly K, (PlaceWK.bcAt S p.1 μk pXK).e = p.1.e from fun _ => rfl,
    show ∀ μk : Poly K, (PlaceWK.bcAt S p.1 μk pXK).μ = μk from fun _ => rfl, hd1, Nat.div_one]
  rw [List.map_map]
  change ((b2_facs Fs ((CM.pm φ) p.1.μ)).map fun μk => p.1.e * μk.natDegree).sum = _
  rw [List.sum_map_mul_left, sum_natDegree_facs Fs hne (b2_lc_mapP φ pc.μlc)
    (b2_sqfree_mapP φ (S₀.sound _ _ pc.μIrr)), CPolynomial.natDegree_toPoly, ebc_toPoly_mapP,
    natDegree_map, ← CPolynomial.natDegree_toPoly]

end Risch.GK.BC
