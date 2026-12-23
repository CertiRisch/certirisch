import Risch.GK.BC.LocalBC
import Risch.AlgC.M2.FibreW
import Risch.G5.K.WFibre2
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# ADR 0065 GK group 4: bridge B2's helpers along `φ` (generic part of `Risch/AlgC/M2/B2.lean` the support base
change needs: the factors of a factor system, a factor's root, `b2_piOf`'s facts, `b2_H`'s witnesses); the ℚ lemmas
are their instances at `φ = Rat.castHom K`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.BC
open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
section Lists
end Lists
section Facs
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)
variable (Fs : FactorSystem K)
lemma b2_facs_nodup {g : Poly K} (hg : g ≠ 0) : (b2_facs Fs g).Nodup := (Fs.spec g hg).2.1

lemma b2_facs_mem {g q : Poly K} (hq : q ∈ b2_facs Fs g) : ∃ e, (q, e) ∈ Fs.factor g := by
  obtain ⟨⟨q', e⟩, h, rfl⟩ := List.mem_map.1 hq
  exact ⟨e, h⟩

lemma b2_facs_lc {g q : Poly K} (hg : g ≠ 0) (hq : q ∈ b2_facs Fs g) : q.leadingCoeff = 1 := by
  obtain ⟨e, he⟩ := b2_facs_mem Fs hq
  exact ((Fs.spec g hg).2.2 _ he).1

lemma b2_facs_irr {g q : Poly K} (hg : g ≠ 0) (hq : q ∈ b2_facs Fs g) :
    Irreducible (CPolynomial.toPoly q) := by
  obtain ⟨e, he⟩ := b2_facs_mem Fs hq
  exact ((Fs.spec g hg).2.2 _ he).2.1

lemma b2_toPoly_prod (l : List (Poly K × ℕ)) :
    CPolynomial.toPoly ((l.map fun qe => qe.1 ^ qe.2).prod) =
      (l.map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
  induction l with
  | nil => simp [CPolynomial.toPoly_one]
  | cons a l ih => simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, ih]

lemma b2_toPoly_eq {g : Poly K} (hg : g ≠ 0) :
    CPolynomial.toPoly g = Polynomial.C g.leadingCoeff *
      ((Fs.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
  have hp := congrArg CPolynomial.toPoly (Fs.spec g hg).1
  rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, b2_toPoly_prod] at hp
  exact hp.symm

lemma b2_facs_dvd {g q : Poly K} (hg : g ≠ 0) (hq : q ∈ b2_facs Fs g) :
    CPolynomial.toPoly q ∣ CPolynomial.toPoly g := by
  obtain ⟨e, he⟩ := b2_facs_mem Fs hq
  have he1 := ((Fs.spec g hg).2.2 _ he).2.2
  rw [b2_toPoly_eq Fs hg]
  refine Dvd.dvd.mul_left ?_ _
  refine (dvd_pow_self (CPolynomial.toPoly q) (show e ≠ 0 by simp only at he1; omega)).trans ?_
  exact List.dvd_prod (List.mem_map.2 ⟨(q, e), he, rfl⟩)

lemma b2_facs_prod {g : Poly K} (hg : g ≠ 0) (hlc : g.leadingCoeff = 1)
    (hsq : Squarefree (CPolynomial.toPoly g)) :
    CPolynomial.toPoly g = ((b2_facs Fs g).map CPolynomial.toPoly).prod := by
  rw [b2_toPoly_eq Fs hg, hlc, Polynomial.C_1, one_mul, b2_facs, List.map_map]
  congr 1
  refine List.map_congr_left fun qe hqe => ?_
  obtain ⟨-, hirr, he⟩ := (Fs.spec g hg).2.2 _ hqe
  simp only [Function.comp_apply]
  suffices qe.2 = 1 by rw [this, pow_one]
  by_contra hne
  apply hirr.not_isUnit
  apply hsq
  rw [b2_toPoly_eq Fs hg]
  refine Dvd.dvd.mul_left ?_ _
  have h2 : CPolynomial.toPoly qe.1 * CPolynomial.toPoly qe.1 ∣ CPolynomial.toPoly qe.1 ^ qe.2 := by
    rw [← pow_two]; exact pow_dvd_pow _ (by omega)
  refine h2.trans ?_
  exact List.dvd_prod (List.mem_map.2 ⟨qe, hqe, rfl⟩)

lemma b2_coprime_of_ne {a b : Poly K} (ha : a.leadingCoeff = 1) (hb : b.leadingCoeff = 1)
    (hai : Irreducible (CPolynomial.toPoly a)) (hbi : Irreducible (CPolynomial.toPoly b)) (hne : a ≠ b) :
    IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b) := by
  rw [Irreducible.coprime_iff_not_dvd hai]
  intro hdvd
  apply hne
  apply CPolynomial.toPoly_injective
  exact Polynomial.eq_of_monic_of_associated (Risch.GC.K.monic_of_lc ha) (Risch.GC.K.monic_of_lc hb)
    (hai.associated_of_dvd hbi hdvd)

end Facs
section Root
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)
lemma b2_nred_zero_iff {μ : Poly K} (hm : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    nred μ a = 0 ↔ Risch.GC.K.ev μ a = 0 := by
  rw [cbc_nred_eq_zero_iff hm, cbc_q_eq_zero, Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_zero]

lemma b2_root_iff {μ : Poly K} (hm : (CPolynomial.toPoly μ).Monic) (g a : Poly K) :
    nred μ (sevalQ μ 1 g [a]).head! = 0 ↔
      (CPolynomial.toPoly g).eval₂ (algebraMap K (Risch.GC.K.Kμ μ)) (Risch.GC.K.ev μ a) = 0 := by
  let w : Risch.GC.K.PlaceWK K Unit := { (default : Risch.GC.K.PlaceWK K Unit) with μ := μ, α := a }
  have hx : Risch.GC.K.Approx μ 1 [a] (PowerSeries.C (Risch.GC.K.ev μ a)) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [lget]
  have h := Risch.GC.K.approx_sevalQ hm le_rfl g hx 0 one_pos
  have h2 := Risch.GC.K.aeval_C_eq (w := w) (CPolynomial.toPoly g)
  change _ = PowerSeries.C ((CPolynomial.toPoly g).eval₂ (algebraMap K (Risch.GC.K.Kμ μ))
    (Risch.GC.K.ev μ a)) at h2
  rw [h2, PowerSeries.coeff_zero_C] at h
  rw [b2_nred_zero_iff hm, Risch.GC.K.head!_eq_lget, h]


lemma b2_lc_mapP {a : (Poly K₀)} (h : a.leadingCoeff = 1) : ((CM.pm φ) a).leadingCoeff = 1 := by
  rw [CPolynomial.leadingCoeff_toPoly, ebc_toPoly_mapP, Polynomial.leadingCoeff_map,
    ← CPolynomial.leadingCoeff_toPoly, h, map_one]

lemma b2_mapP_ne_zero {a : (Poly K₀)} (h : a.leadingCoeff = 1) : (CM.pm φ) a ≠ 0 := by
  intro h0
  have := b2_lc_mapP φ h
  rw [h0] at this
  simp [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero] at this

lemma b2_sqfree_mapP {a : (Poly K₀)} (h : Irreducible (CPolynomial.toPoly a)) :
    Squarefree (CPolynomial.toPoly ((CM.pm φ) a)) :=
  cb_squarefree_map φ h.squarefree

variable (Fs : FactorSystem K)
lemma b2_exists_root {W₀ : Type} [Inhabited W₀] {S₀ : IrrCertSystem K₀ W₀}
    {C : Curve K₀} {B : OrderBasis K₀} {π : (Poly K₀)} {w : Risch.GC.K.PlaceWK K₀ W₀}
    (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {μk : Poly K} (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ)) :
    ∃ πj ∈ b2_facs Fs ((CM.pm φ) π), nred μk (sevalQ μk 1 πj [(CM.pm φ) w.α]).head! = 0 := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hm := Risch.GC.K.monic_of_lc pc.μlc
  have hkm := Risch.GC.K.monic_of_lc hμk
  have hπirr : Irreducible (CPolynomial.toPoly π) := S₀.sound _ _ pc.πIrr
  have hSR := cbc_SR_sevalQ φ hm hkm hdvd 1 π (cbc_SR_map φ μk [w.α])
  have h1 : cbc_q μk (lget (sevalQ μk 1 ((CM.pm φ) π) [(CM.pm φ) w.α]) 0) = 0 := by
    have := hSR 0
    simp only [List.map_cons, List.map_nil] at this
    rw [this, ← cbc_q_mapP_nred φ hm hdvd, ← Risch.GC.K.head!_eq_lget, pc.α_root, map_zero, map_zero]
  have h2 : nred μk (sevalQ μk 1 ((CM.pm φ) π) [(CM.pm φ) w.α]).head! = 0 :=
    cbc_nred_eq_zero hkm (by rw [Risch.GC.K.head!_eq_lget]; exact h1)
  have h3 := (b2_root_iff hkm _ _).1 h2
  have hne := b2_mapP_ne_zero φ pc.πlc
  rw [b2_facs_prod Fs hne (b2_lc_mapP φ pc.πlc) (b2_sqfree_mapP φ hπirr), Polynomial.eval₂_list_prod] at h3
  have : Fact (Irreducible (CPolynomial.toPoly μk)) := ⟨hμkirr⟩
  rw [List.prod_eq_zero_iff, List.map_map, List.mem_map] at h3
  obtain ⟨πj, hπj, h0⟩ := h3
  exact ⟨πj, hπj, (b2_root_iff hkm _ _).2 h0⟩

lemma b2_piOf_spec {π α : (Poly K₀)} {μk : Poly K}
    (h : ∃ πj ∈ b2_facs Fs ((CM.pm φ) π), nred μk (sevalQ μk 1 πj [(CM.pm φ) α]).head! = 0) :
    b2_piOf φ Fs π α μk ∈ b2_facs Fs ((CM.pm φ) π) ∧
      nred μk (sevalQ μk 1 (b2_piOf φ Fs π α μk) [(CM.pm φ) α]).head! = 0 := by
  unfold b2_piOf
  cases hf : (b2_facs Fs ((CM.pm φ) π)).find? fun πj => nred μk (sevalQ μk 1 πj [(CM.pm φ) α]).head! == 0 with
  | none =>
    obtain ⟨πj, hπj, h0⟩ := h
    exact absurd (by simpa using h0) (List.find?_eq_none.1 hf πj hπj)
  | some x =>
    refine ⟨List.mem_of_find?_eq_some hf, ?_⟩
    have := List.find?_some hf
    simpa using this

end Root
section Local
open IsDedekindDomain
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
end Local
section Defs
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
variable (S : IrrCertSystem K W) (Fs : FactorSystem K)
end Defs
section Fibres
open IsDedekindDomain
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
lemma b2_piOf_facts (Fs : FactorSystem K) {S₀ : IrrCertSystem K₀ W₀} {C : Curve K₀} {B : OrderBasis K₀} {π : (Poly K₀)}
    {w : Risch.GC.K.PlaceWK K₀ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true) {μk : Poly K}
    (hμk : μk ∈ b2_facs Fs ((CM.pm φ) w.μ)) :
    b2_piOf φ Fs π w.α μk ∈ b2_facs Fs ((CM.pm φ) π) ∧
      nred μk (sevalQ μk 1 (b2_piOf φ Fs π w.α μk) [(CM.pm φ) w.α]).head! = 0 := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hne := b2_mapP_ne_zero φ pc.μlc
  exact b2_piOf_spec φ Fs (b2_exists_root φ Fs hw (b2_facs_lc Fs hne hμk) (b2_facs_irr Fs hne hμk)
    (b2_facs_dvd Fs hne hμk))

open Classical in
noncomputable def b2_name (D : Curve K) [Fact (Irreducible D.toPolyK)] (x : Risch.GC.K.PlaceWK K W) :
    Ideal (Risch.GC.K.OC D) :=
  if h : ∃ Q, Risch.GC.K.PlaceIs D x Q then h.choose else ⊥

lemma b2_name_eq {D : Curve K} [Fact (Irreducible D.toPolyK)] {x : Risch.GC.K.PlaceWK K W}
    (huniq : ∀ Q Q', Risch.GC.K.PlaceIs D x Q → Risch.GC.K.PlaceIs D x Q' → Q = Q')
    {Q : Ideal (Risch.GC.K.OC D)} (hQ : Risch.GC.K.PlaceIs D x Q) : b2_name D x = Q := by
  have hex : ∃ Q, Risch.GC.K.PlaceIs D x Q := ⟨Q, hQ⟩
  rw [b2_name, dif_pos hex]
  exact huniq _ _ hex.choose_spec hQ

lemma b2_bcMap_poly (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (p : Polynomial K₀) :
    bcMap φ C (algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap (Polynomial K₀) (Risch.GC.K.OC C) p)) =
      algebraMap (Risch.GC.K.OC (CM.mapC φ C)) (FF (CM.mapC φ C))
        (algebraMap (Polynomial K) (Risch.GC.K.OC (CM.mapC φ C)) (p.map φ)) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K₀) (RatFunc K₀) (FF C),
    bcMap_algebraMap, ratBC_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]


lemma b2_fibre_pi {S₀ : IrrCertSystem K₀ W₀} {C : Curve K₀} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K₀}
    {fw : Risch.GC.K.FibreWK K₀ W₀} (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true) (hn : 1 ≤ C.n) :
    fw.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly fw.π) := by
  obtain ⟨hpl, hsum, -⟩ := Risch.GC.K.checkFibre_spec hfw
  cases hl : fw.places with
  | nil => rw [hl] at hsum; simp at hsum; omega
  | cons w l =>
    have pc := Risch.GC.K.placeCheck_of (hpl w (by rw [hl]; exact List.mem_cons_self))
    exact ⟨pc.πlc, S₀.sound _ _ pc.πIrr⟩

lemma b2_mem_ws (S : IrrCertSystem K W) (Fs : FactorSystem K) {z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ}
    {πj : Poly K} {x : Risch.GC.K.PlaceWK K W} (hx : x ∈ (b2_H φ S Fs z πj).map Prod.fst) :
    ∃ w ∈ z.1.places, ∃ μk ∈ b2_facs Fs ((CM.pm φ) w.μ), b2_piOf φ Fs z.1.π w.α μk = πj ∧
      x = (PlaceWK.bcAt φ) S w μk πj := by
  obtain ⟨⟨x', k⟩, hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx'
  obtain ⟨μk, hμk, he⟩ := List.mem_map.1 hxp
  obtain ⟨hμ, hpi⟩ := List.mem_filter.1 hμk
  rw [decide_eq_true_eq] at hpi
  simp only [Prod.mk.injEq] at he
  exact ⟨p.1, (List.of_mem_zip hp).1, μk, hμ, hpi, he.1.symm⟩

end Fibres
section Inf
open IsDedekindDomain
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
end Inf
section Sums
open IsDedekindDomain
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
end Sums
section Main
open IsDedekindDomain
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
end Main
end Risch.GK.BC
