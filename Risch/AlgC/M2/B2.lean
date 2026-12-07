import Risch.AlgC.M2.LocalBC
import Risch.AlgC.M2.FibreW
import Risch.AlgC.M2.DivBCLin
import Risch.AlgC.M2.Defs
import Risch.AlgC.M1.PrinInf
import Risch.AlgC.M1.ResFree
import Risch.G5.K.RedInfVal
import Risch.G5.K.RedDeg
import Risch.G5.K.WFibre2
import Risch.K0.G5Compat
import Risch.K0.DivToK
import Risch.GC.Div.G3a
import Risch.GC.K.G3b

/-!
# ADR 0058 part A, S3: bridge B2 (A.6, amendment A2)

**B2 `exists_checkedK_divBC`** via `b2_main` (any `K` algebraic over ℚ): the closed-form bases over `K`
(`Bases`); for each ℚ fibre and each `K`-factor `πj` of its `π`, a `K`-fibre of the base-changed witnesses
`PlaceWK.bcAt S w μk πj` (`μk` the `K`-factors of `w.μ` assigned to `πj`, `b2_piOf`), checked by
`exists_fibreW_of'` (each place over `πj` named once: `b2_local` from `LocalBC`, ℚ fibre completeness);
the fibre at infinity base-changed at its degree-1 `μ`; multiplicities copied (index 1, `b2_e_one`); the
degree from `Σ deg μk = deg μ` (`b2_deg_facs`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1



/-! ## 1. List sums -/

section Lists

lemma b2_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (t : β → ℤ) :
    ((l.flatMap f).map t).sum = (l.map fun a => ((f a).map t).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma b2_sum_comm {α β : Type*} (L : List α) (M : List β) (g : α → β → ℤ) :
    (L.map fun a => (M.map fun b => g a b).sum).sum = (M.map fun b => (L.map fun a => g a b).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

lemma b2_sum_ite_mem {β : Type*} [DecidableEq β] (L : List β) (hL : L.Nodup) (b : β) (hb : b ∈ L)
    (c : ℤ) : (L.map fun x => if b = x then c else 0).sum = c := by
  rw [← List.sum_toFinset _ hL]
  simp only [Finset.sum_ite_eq, List.mem_toFinset, hb, ite_true]

/-- Regrouping a sum over a partition of `l` by the values of `f` in `L`. -/
lemma b2_sum_filter {α β : Type*} [DecidableEq β] (L : List β) (hL : L.Nodup) (l : List α) (f : α → β)
    (hf : ∀ a ∈ l, f a ∈ L) (φ : α → ℤ) :
    (L.map fun b => ((l.filter fun a => decide (f a = b)).map φ).sum).sum = (l.map φ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ b, ((((a :: l).filter fun a => decide (f a = b))).map φ).sum =
        (if f a = b then φ a else 0) + ((l.filter fun a => decide (f a = b)).map φ).sum := by
      intro b
      by_cases h : f a = b
      · simp [h]
      · simp [h]
    simp only [h1]
    rw [List.sum_map_add, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)),
      b2_sum_ite_mem L hL (f a) (hf a List.mem_cons_self), List.map_cons, List.sum_cons]

lemma b2_sum_eq_zero {α : Type*} (l : List α) (t : α → ℤ) (h : ∀ a ∈ l, t a = 0) :
    (l.map t).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

end Lists

/-! ## 2. Factors from a factorization system -/

section Facs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The monic irreducible factors of `g` from a factorization system. -/
def b2_facs (Fs : FactorSystem K) (g : Poly K) : List (Poly K) := (Fs.factor g).map (·.1)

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

/-! ## 3. Roots: `πⱼ(α) ≡ 0 mod μₖ` for some factor -/

section Root

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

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


lemma b2_lc_mapP {a : PQ} (h : a.leadingCoeff = 1) : (mapP (K := K) a).leadingCoeff = 1 := by
  rw [CPolynomial.leadingCoeff_toPoly, ebc_toPoly_mapP, Polynomial.leadingCoeff_map,
    ← CPolynomial.leadingCoeff_toPoly, h, map_one]

lemma b2_mapP_ne_zero {a : PQ} (h : a.leadingCoeff = 1) : mapP (K := K) a ≠ 0 := by
  intro h0
  have := b2_lc_mapP (K := K) h
  rw [h0] at this
  simp [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero] at this

lemma b2_sqfree_mapP {a : PQ} (h : Irreducible (CPolynomial.toPoly a)) :
    Squarefree (CPolynomial.toPoly (mapP (K := K) a)) :=
  cb_squarefree_map K h.squarefree

variable (Fs : FactorSystem K)

/-- A factor `μk` of the mapped `μ` of a checked ℚ witness has a root factor of `mapP π`. -/
lemma b2_exists_root {W₀ : Type} [Inhabited W₀] {S₀ : IrrCertSystem ℚ W₀}
    {C : Curve} {B : OrderBasis} {π : PQ} {w : Risch.GC.K.PlaceWK ℚ W₀}
    (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {μk : Poly K} (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ)) :
    ∃ πj ∈ b2_facs Fs (mapP π), nred μk (sevalQ μk 1 πj [mapP w.α]).head! = 0 := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hm := Risch.GC.K.monic_of_lc pc.μlc
  have hkm := Risch.GC.K.monic_of_lc hμk
  have hπirr : Irreducible (CPolynomial.toPoly π) := S₀.sound _ _ pc.πIrr
  have hSR := cbc_SR_sevalQ hm hkm hdvd 1 π (cbc_SR_map μk [w.α])
  have h1 : cbc_q μk (lget (sevalQ μk 1 (mapP π) [mapP w.α]) 0) = 0 := by
    have := hSR 0
    simp only [List.map_cons, List.map_nil] at this
    rw [this, ← cbc_q_mapP_nred hm hdvd, ← Risch.GC.K.head!_eq_lget, pc.α_root, map_zero, map_zero]
  have h2 : nred μk (sevalQ μk 1 (mapP π) [mapP w.α]).head! = 0 :=
    cbc_nred_eq_zero hkm (by rw [Risch.GC.K.head!_eq_lget]; exact h1)
  have h3 := (b2_root_iff hkm _ _).1 h2
  have hne := b2_mapP_ne_zero (K := K) pc.πlc
  rw [b2_facs_prod Fs hne (b2_lc_mapP pc.πlc) (b2_sqfree_mapP hπirr), Polynomial.eval₂_list_prod] at h3
  have : Fact (Irreducible (CPolynomial.toPoly μk)) := ⟨hμkirr⟩
  rw [List.prod_eq_zero_iff, List.map_map, List.mem_map] at h3
  obtain ⟨πj, hπj, h0⟩ := h3
  exact ⟨πj, hπj, (b2_root_iff hkm _ _).2 h0⟩

/-- The `K`-factor of `π` assigned to the factor `μk` (the first one vanishing at `α` mod `μk`). -/
def b2_piOf (π α : PQ) (μk : Poly K) : Poly K :=
  ((b2_facs Fs (mapP π)).find? fun πj => nred μk (sevalQ μk 1 πj [mapP α]).head! == 0).getD 0

lemma b2_piOf_spec {π α : PQ} {μk : Poly K}
    (h : ∃ πj ∈ b2_facs Fs (mapP π), nred μk (sevalQ μk 1 πj [mapP α]).head! = 0) :
    b2_piOf Fs π α μk ∈ b2_facs Fs (mapP π) ∧
      nred μk (sevalQ μk 1 (b2_piOf Fs π α μk) [mapP α]).head! = 0 := by
  unfold b2_piOf
  cases hf : (b2_facs Fs (mapP π)).find? fun πj => nred μk (sevalQ μk 1 πj [mapP α]).head! == 0 with
  | none =>
    obtain ⟨πj, hπj, h0⟩ := h
    exact absurd (by simpa using h0) (List.find?_eq_none.1 hf πj hπj)
  | some x =>
    refine ⟨List.mem_of_find?_eq_some hf, ?_⟩
    have := List.find?_some hf
    simpa using this

end Root


/-! ## 4. The base change at one witnessed finite place (from `LocalBC`) -/

section Local

open IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- `b2_local` from its inputs (generalized in place, ADR 0060 S3). -/
theorem b2_local_of (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (πj μk')) Q' → μk = μk') := by
  have hdvdOf : ∀ ν ∈ μs, CPolynomial.toPoly ν ∣ CPolynomial.toPoly (mapP w.μ) := fun ν hν =>
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have hchk : ∀ ν ∈ μs, Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc (powB C.n)) (πj ν)
      (PlaceWK.bcAt S w ν (πj ν)) = true := fun ν hν =>
    checkPlaceK_bcAt S₀ S C (powB C.n) π w hw ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν)
  have huniq : ∀ ν ∈ μs, ∀ {Q Q' : Ideal (Risch.GC.K.OC (C.baseChange K))},
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) Q →
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) Q' → Q = Q' :=
    fun ν hν _ _ h1 h2 => Risch.G5.K.placeIs_eq_of_check_of (cb_basisFacts_powB_of K C hC01)
      (cb_powB_span_of K C hf hsq) (hchk ν hν) h1 h2
  have hex : ∀ ν ∈ μs, ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 := fun ν hν =>
    lb_exists_place_bc_powB_of S₀ S C hC01 π w hw P hP ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν)
  refine ⟨fun ν hν => ?_, fun Q' e hlo => ?_, fun ν hν ν' hν' Q' h1 h2 => ?_⟩
  · obtain ⟨Q, hQ, hlo⟩ := hex ν hν
    exact ⟨Q, hlo, fun Q' => ⟨fun h' => huniq ν hν h' hQ, fun e => e ▸ hQ⟩⟩
  · have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) := ⟨Q'⟩
    choose! Qf hQf using hex
    obtain ⟨μk, hm, rfl⟩ := lb_place_complete_powB_of hK S₀ S C hC01 hf hsq π w hw P hP μs hprod πj hμk hμkirr
      hπj hπjirr hroot Qf (fun ν hν => (hQf ν hν).1) Q' hlo
    exact ⟨μk, hm, (hQf μk hm).1⟩
  · obtain ⟨Q0, -⟩ := hex ν hν
    have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) := ⟨Q0⟩
    choose! Qf hQf using hex
    by_contra hne
    apply lb_place_distinct_powB_of hK S₀ S C hC01 hf hsq π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr
      hroot Qf (fun ν hν => (hQf ν hν).1) hν hν' hne
    apply HeightOneSpectrum.ext
    exact (huniq ν hν (hQf ν hν).1 h1).trans (huniq ν' hν' h2 (hQf ν' hν').1)

/-- For a checked ℚ witness `w` naming the finite place `P`: each base change names exactly one place,
lying over `P` with index 1; every place over `P` is named by one; distinct factors name distinct places. -/
theorem b2_local (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (πj μk')) Q' → μk = μk') := by
  obtain ⟨f, hf, hsq⟩ := M1.squarefree_of_superM1 h
  exact b2_local_of hK S₀ S C (M1.checkC01_mcPow C h) hf hsq π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot

end Local


/-! ## 5. The support over `K` -/

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
variable (S : IrrCertSystem K W) (Fs : FactorSystem K)

/-- The `K`-places (with multiplicities) over `πj` from a ℚ fibre with multiplicities `z`. -/
def b2_H (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) : List (Risch.GC.K.PlaceWK K W × ℤ) :=
  (z.1.places.zip z.2).flatMap fun p =>
    ((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π p.1.α μk = πj)).map
      fun μk => (PlaceWK.bcAt S p.1 μk πj, p.2)

/-- The `K`-fibres (with multiplicities): one per `K`-factor of each ℚ fibre polynomial. -/
def b2_G (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (Z : List (Risch.GC.K.FibreWK ℚ W₀ × List ℤ)) : List (Risch.GC.K.FibreWK K W × List ℤ) :=
  Z.flatMap fun z => (b2_facs Fs (mapP z.1.π)).map fun πj =>
    (⟨πj, (b2_H S Fs z πj).map Prod.fst, sepF z πj⟩, (b2_H S Fs z πj).map Prod.snd)

/-- The fibre at infinity over `K`. -/
def b2_infK (fi : Risch.GC.K.FibreWK ℚ W₀) : Risch.GC.K.FibreWK K W :=
  ⟨pXK, fi.places.map fun w => PlaceWK.bcAt S w (mapP w.μ) pXK, []⟩

def b2_sK (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (s' : Risch.GC.K.WSuppK ℚ W₀) (m : Mults) : Risch.GC.K.WSuppK K W :=
  ⟨(b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst, b2_infK S s'.inf⟩

def b2_mK (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (s' : Risch.GC.K.WSuppK ℚ W₀) (m : Mults) : Mults :=
  ⟨(b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.snd, m.inf⟩

lemma b2_zip_fst_snd {α β : Type*} (l : List (α × β)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  rw [List.zip_map']; simp

lemma b2_G_flat (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (Z : List (Risch.GC.K.FibreWK ℚ W₀ × List ℤ)) :
    ((b2_G S Fs sepF Z).flatMap fun fm => fm.1.places.zip fm.2) =
      Z.flatMap fun z => (b2_facs Fs (mapP z.1.π)).flatMap fun πj => b2_H S Fs z πj := by
  simp only [b2_G, List.flatMap_assoc, List.flatMap_map, b2_zip_fst_snd]

lemma b2_H_sum (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) (t : Risch.GC.K.PlaceWK K W × ℤ → ℤ) :
    ((b2_H S Fs z πj).map t).sum = ((z.1.places.zip z.2).map fun p =>
      (((b2_facs Fs (mapP p.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π p.1.α μk = πj)).map
        fun μk => t (PlaceWK.bcAt S p.1 μk πj, p.2)).sum).sum := by
  unfold b2_H
  rw [b2_sum_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- The sum over all `K`-places regrouped by ℚ places and factors. -/
lemma b2_sum_reorg (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (Z : List (Risch.GC.K.FibreWK ℚ W₀ × List ℤ)) (t : Risch.GC.K.PlaceWK K W × ℤ → ℤ)
    (hZ : ∀ z ∈ Z, (b2_facs Fs (mapP z.1.π)).Nodup ∧ ∀ p ∈ z.1.places.zip z.2,
      ∀ μk ∈ b2_facs Fs (mapP p.1.μ), b2_piOf Fs z.1.π p.1.α μk ∈ b2_facs Fs (mapP z.1.π)) :
    (((b2_G S Fs sepF Z).flatMap fun fm => fm.1.places.zip fm.2).map t).sum =
      (Z.map fun z => ((z.1.places.zip z.2).map fun p => ((b2_facs Fs (mapP p.1.μ)).map fun μk =>
        t (PlaceWK.bcAt S p.1 μk (b2_piOf Fs z.1.π p.1.α μk), p.2)).sum).sum).sum := by
  rw [b2_G_flat, b2_sum_flatMap]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  rw [b2_sum_flatMap]
  simp only [b2_H_sum]
  rw [b2_sum_comm]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [← b2_sum_filter (b2_facs Fs (mapP z.1.π)) (hZ z hz).1 (b2_facs Fs (mapP p.1.μ))
    (fun μk => b2_piOf Fs z.1.π p.1.α μk) ((hZ z hz).2 p hp)]
  congr 1
  refine List.map_congr_left fun πj _ => ?_
  congr 1
  refine List.map_congr_left fun μk hμk => ?_
  have := (List.mem_filter.1 hμk).2
  rw [decide_eq_true_eq] at this
  rw [this]

end Defs


/-! ## 6. The finite fibres over `K` pass the fibre check -/

section Fibres

open IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

lemma b2_piOf_facts (Fs : FactorSystem K) {S₀ : IrrCertSystem ℚ W₀} {C : Curve} {B : OrderBasis} {π : PQ}
    {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true) {μk : Poly K}
    (hμk : μk ∈ b2_facs Fs (mapP w.μ)) :
    b2_piOf Fs π w.α μk ∈ b2_facs Fs (mapP π) ∧
      nred μk (sevalQ μk 1 (b2_piOf Fs π w.α μk) [mapP w.α]).head! = 0 := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hne := b2_mapP_ne_zero (K := K) pc.μlc
  exact b2_piOf_spec Fs (b2_exists_root Fs hw (b2_facs_lc Fs hne hμk) (b2_facs_irr Fs hne hμk)
    (b2_facs_dvd Fs hne hμk))

/-- `b2_local_w` from its inputs (generalized in place, ADR 0060 S3). -/
theorem b2_local_w_of (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs (mapP w.μ), Risch.GC.K.PlaceIs (C.baseChange K)
          (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∀ μk' ∈ b2_facs Fs (mapP w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (b2_piOf Fs π w.α μk')) Q' →
          μk = μk') := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S₀.sound _ _ pc.μIrr
  have hne := b2_mapP_ne_zero (K := K) pc.μlc
  have hneπ := b2_mapP_ne_zero (K := K) pc.πlc
  exact b2_local_of hK S₀ S C hC01 hf hsq π w hw P hP _ (b2_facs_prod Fs hne (b2_lc_mapP pc.μlc) (b2_sqfree_mapP hμirr))
    (fun a ha b hb hab => b2_coprime_of_ne (b2_facs_lc Fs hne ha) (b2_facs_lc Fs hne hb)
      (b2_facs_irr Fs hne ha) (b2_facs_irr Fs hne hb) hab) _
    (fun μk hm => b2_facs_lc Fs hne hm) (fun μk hm => b2_facs_irr Fs hne hm)
    (fun μk hm => b2_facs_lc Fs hneπ (b2_piOf_facts Fs hw hm).1)
    (fun μk hm => b2_facs_irr Fs hneπ (b2_piOf_facts Fs hw hm).1)
    (fun μk hm => (b2_piOf_facts Fs hw hm).2)

/-- `b2_local` with the factors of a factorization system. -/
theorem b2_local_w (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs (mapP w.μ), Risch.GC.K.PlaceIs (C.baseChange K)
          (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∀ μk' ∈ b2_facs Fs (mapP w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (b2_piOf Fs π w.α μk')) Q' →
          μk = μk') := by
  obtain ⟨f, hf, hsq⟩ := M1.squarefree_of_superM1 h
  exact b2_local_w_of hK S₀ S Fs C (M1.checkC01_mcPow C h) hf hsq π w hw P hP

open Classical in
/-- The place a witness names (`⊥` if none). -/
noncomputable def b2_name (D : Curve K) [Fact (Irreducible D.toPolyK)] (x : Risch.GC.K.PlaceWK K W) :
    Ideal (Risch.GC.K.OC D) :=
  if h : ∃ Q, Risch.GC.K.PlaceIs D x Q then h.choose else ⊥

lemma b2_name_eq {D : Curve K} [Fact (Irreducible D.toPolyK)] {x : Risch.GC.K.PlaceWK K W}
    (huniq : ∀ Q Q', Risch.GC.K.PlaceIs D x Q → Risch.GC.K.PlaceIs D x Q' → Q = Q')
    {Q : Ideal (Risch.GC.K.OC D)} (hQ : Risch.GC.K.PlaceIs D x Q) : b2_name D x = Q := by
  have hex : ∃ Q, Risch.GC.K.PlaceIs D x Q := ⟨Q, hQ⟩
  rw [b2_name, dif_pos hex]
  exact huniq _ _ hex.choose_spec hQ

lemma b2_bcMap_poly (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (p : Polynomial ℚ) :
    bcMap K C (algebraMap (OC C) (FF C) (algebraMap (Polynomial ℚ) (OC C) p)) =
      algebraMap (Risch.GC.K.OC (C.baseChange K)) (FF (C.baseChange K))
        (algebraMap (Polynomial K) (Risch.GC.K.OC (C.baseChange K)) (p.map (Rat.castHom K))) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C),
    bcMap_algebraMap, ratBC_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]


/-- A checked ℚ fibre (with `n ≥ 1`) has a monic irreducible `π`. -/
lemma b2_fibre_pi {S₀ : IrrCertSystem ℚ W₀} {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}
    {fw : Risch.GC.K.FibreWK ℚ W₀} (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true) (hn : 1 ≤ C.n) :
    fw.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly fw.π) := by
  obtain ⟨hpl, hsum, -⟩ := Risch.GC.K.checkFibre_spec hfw
  cases hl : fw.places with
  | nil => rw [hl] at hsum; simp at hsum; omega
  | cons w l =>
    have pc := Risch.GC.K.placeCheck_of (hpl w (by rw [hl]; exact List.mem_cons_self))
    exact ⟨pc.πlc, S₀.sound _ _ pc.πIrr⟩

lemma b2_mem_ws (S : IrrCertSystem K W) (Fs : FactorSystem K) {z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ}
    {πj : Poly K} {x : Risch.GC.K.PlaceWK K W} (hx : x ∈ (b2_H S Fs z πj).map Prod.fst) :
    ∃ w ∈ z.1.places, ∃ μk ∈ b2_facs Fs (mapP w.μ), b2_piOf Fs z.1.π w.α μk = πj ∧
      x = PlaceWK.bcAt S w μk πj := by
  obtain ⟨⟨x', k⟩, hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx'
  obtain ⟨μk, hμk, he⟩ := List.mem_map.1 hxp
  obtain ⟨hμ, hpi⟩ := List.mem_filter.1 hμk
  rw [decide_eq_true_eq] at hpi
  simp only [Prod.mk.injEq] at he
  exact ⟨p.1, (List.of_mem_zip hp).1, μk, hμ, hpi, he.1.symm⟩

/-- `b2_fibre_ok` from its inputs (generalized in place, ADR 0060 S3). -/
theorem b2_fibre_ok_of (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f)) (hB0 : Risch.GC.K.BasisFacts C (powB C.n) (M1.mcPow C))
    (fw : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C (powB C.n) fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
      ⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true := by
  have hn := two_le_n_of_superF hf
  obtain ⟨hπlc, hπirr⟩ := b2_fibre_pi hfw (by omega)
  have hneπ := b2_mapP_ne_zero (K := K) hπlc
  have hpl := (Risch.GC.K.checkFibre_spec hfw).1
  have hBK := cb_basisFacts_powB_of K C hC01
  have hspK := cb_powB_span_of K C hf hsq
  set ws := (b2_H S Fs (fw, ms) πj).map Prod.fst with hws_def
  -- every listed `K`-witness is checked
  have hws : ∀ x ∈ ws, Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc (powB C.n)) πj x = true := by
    intro x hx
    obtain ⟨w, hw, μk, hμk, hpi, rfl⟩ := b2_mem_ws S Fs hx
    have hwc := hpl w hw
    have pc := Risch.GC.K.placeCheck_of hwc
    have hne := b2_mapP_ne_zero (K := K) pc.μlc
    have hf2 := b2_piOf_facts Fs hwc hμk
    rw [hpi] at hf2
    exact checkPlaceK_bcAt S₀ S C (powB C.n) fw.π w hwc μk πj (b2_facs_lc Fs hne hμk)
      (b2_facs_irr Fs hne hμk) (b2_facs_dvd Fs hne hμk) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hπj) hf2.2
  have huniqK : ∀ x ∈ ws, ∀ Q Q', Risch.GC.K.PlaceIs (C.baseChange K) x Q →
      Risch.GC.K.PlaceIs (C.baseChange K) x Q' → Q = Q' := fun x hx Q Q' h1 h2 =>
    Risch.G5.K.placeIs_eq_of_check_of hBK hspK (hws x hx) h1 h2
  -- the ℚ place of each listed witness
  have hPw : ∀ i : Fin fw.places.length, ∃ P : HeightOneSpectrum (OC C),
      Risch.GC.K.PlaceIs C (fw.places.get i) P.asIdeal ∧
      ∀ P' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C (fw.places.get i) P'.asIdeal ↔ P' = P := by
    intro i
    obtain ⟨v, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C (powB C.n) (M1.mcPow C) hB0 fw hfw i
    exact ⟨v, (huniq v).2 rfl, huniq⟩
  -- the names are distinct
  have hnodup : (ws.map (b2_name (C.baseChange K))).Nodup := by
    rw [hws_def, List.map_map]
    simp only [b2_H, List.map_flatMap, List.map_map]
    rw [List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
      have hi' : i < fw.places.length := by rw [List.length_zip] at hi; omega
      have hpe : p.1 = fw.places.get ⟨i, hi'⟩ := by rw [← hpi, List.getElem_zip]; rfl
      obtain ⟨P, hP, -⟩ := hPw ⟨i, hi'⟩
      rw [← hpe] at hP
      have hwc := hpl p.1 (List.of_mem_zip hp).1
      obtain ⟨ha, -, hc⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq fw.π p.1 hwc P hP
      have hne := b2_mapP_ne_zero (K := K) (Risch.GC.K.placeCheck_of hwc).μlc
      refine List.Nodup.map_on (fun μk hμk μk' hμk' heq => ?_) ((b2_facs_nodup Fs hne).filter _)
      obtain ⟨hm, hp1⟩ := List.mem_filter.1 hμk
      obtain ⟨hm', hp2⟩ := List.mem_filter.1 hμk'
      rw [decide_eq_true_eq] at hp1 hp2
      simp only [Function.comp_apply] at heq
      obtain ⟨Q1, -, hQ1⟩ := ha μk hm
      obtain ⟨Q2, -, hQ2⟩ := ha μk' hm'
      rw [hp1] at hQ1
      rw [hp2] at hQ2
      have e1 := b2_name_eq (fun Q Q' h1 h2 => (hQ1 Q).1 h1 ▸ ((hQ1 Q').1 h2).symm ▸ rfl)
        ((hQ1 _).2 rfl)
      have e2 := b2_name_eq (fun Q Q' h1 h2 => (hQ2 Q).1 h1 ▸ ((hQ2 Q').1 h2).symm ▸ rfl)
        ((hQ2 _).2 rfl)
      rw [e1, e2] at heq
      refine hc μk hm μk' hm' Q1.asIdeal ?_ ?_
      · rw [hp1]; exact (hQ1 _).2 rfl
      · rw [hp2, heq]; exact (hQ2 _).2 rfl
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij a ha hb
      have hi' : i < fw.places.length := by rw [List.length_zip] at hi; omega
      have hj' : j < fw.places.length := by rw [List.length_zip] at hj; omega
      have hpi : ((fw.places.zip ms)[i]).1 = fw.places.get ⟨i, hi'⟩ := by rw [List.getElem_zip]; rfl
      have hpj : ((fw.places.zip ms)[j]).1 = fw.places.get ⟨j, hj'⟩ := by rw [List.getElem_zip]; rfl
      obtain ⟨Pi, hPi, -⟩ := hPw ⟨i, hi'⟩
      obtain ⟨Pj, hPj, -⟩ := hPw ⟨j, hj'⟩
      have hwi := hpl _ (List.get_mem fw.places ⟨i, hi'⟩)
      have hwj := hpl _ (List.get_mem fw.places ⟨j, hj'⟩)
      obtain ⟨hai, -, -⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq fw.π _ hwi Pi hPi
      obtain ⟨haj, -, -⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq fw.π _ hwj Pj hPj
      obtain ⟨μk, hμk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨μk', hμk', heq⟩ := List.mem_map.1 hb
      simp only [Function.comp_apply, hpi, hpj] at heq hμk hμk'
      obtain ⟨hm, hp1⟩ := List.mem_filter.1 hμk
      obtain ⟨hm', hp2⟩ := List.mem_filter.1 hμk'
      rw [decide_eq_true_eq] at hp1 hp2
      obtain ⟨Q1, hl1, hQ1⟩ := hai μk hm
      obtain ⟨Q2, hl2, hQ2⟩ := haj μk' hm'
      rw [hp1] at hQ1
      rw [hp2] at hQ2
      have e1 := b2_name_eq (fun Q Q' h1 h2 => (hQ1 Q).1 h1 ▸ ((hQ1 Q').1 h2).symm ▸ rfl)
        ((hQ1 _).2 rfl)
      have e2 := b2_name_eq (fun Q Q' h1 h2 => (hQ2 Q).1 h1 ▸ ((hQ2 Q').1 h2).symm ▸ rfl)
        ((hQ2 _).2 rfl)
      rw [e1, e2] at heq
      have hQQ : Q1 = Q2 := HeightOneSpectrum.ext heq.symm
      subst hQQ
      obtain ⟨hPP, -⟩ := liesOver_unique hl1 hl2
      have hPP' : Pi = Pj := Sum.inl_injective hPP
      subst hPP'
      exact Risch.GC.K.placeIs_inj hB0 fw hfw (i := ⟨i, hi'⟩) (i' := ⟨j, hj'⟩)
        (fun e => by simp [Fin.ext_iff] at e; omega) hPi hPj
  refine Risch.G5.K.exists_fibreW_of' hBK hspK πj (Risch.GC.K.monic_of_lc (b2_facs_lc Fs hneπ hπj))
    (b2_facs_irr Fs hneπ hπj) ws hws fun v hlo => ?_
  have hvπj : algebraMap (Polynomial K) (Risch.GC.K.OC (C.baseChange K)) (CPolynomial.toPoly πj) ∈
      v.asIdeal := by
    have : CPolynomial.toPoly πj ∈ v.asIdeal.under (Polynomial K) := by
      rw [← hlo.over]; exact Ideal.mem_span_singleton_self _
    exact this
  obtain ⟨P, e, he, hmem, hval⟩ := exists_under hK C (C.baseChange K) (bcMap K C)
    (bcMap_algebraMap K C) v
  have hloQ : LiesOver C K (.inl v) (.inl P) e := ⟨he, hval⟩
  -- `π ∈ P`
  have hπP : algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly fw.π) ∈ P.asIdeal := by
    rw [hmem, b2_bcMap_poly, HeightOneSpectrum.valuation_lt_one_iff_mem, ← ebc_toPoly_mapP]
    obtain ⟨c, hc⟩ := b2_facs_dvd Fs hneπ hπj
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ hvπj
  have hloP : P.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    have := P.isPrime
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hπirr).eq_of_le
      (Ideal.comap_ne_top _ P.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hπP
  obtain ⟨Pf, -, hPf, -, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis (powB C.n) (M1.mcPow C) hB0 fw hfw
  obtain ⟨i, hi⟩ := hcomp P.asIdeal P.isPrime hloP
  have hPi : Risch.GC.K.PlaceIs C (fw.places.get i) P.asIdeal := by
    obtain ⟨ε, hε, hv⟩ := hPf i
    exact ⟨ε, hε, hi ▸ hv⟩
  have hwc := hpl _ (List.get_mem fw.places i)
  obtain ⟨-, hb, -⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq fw.π _ hwc P hPi
  obtain ⟨μk, hμk, hvμ⟩ := hb v e hloQ
  have hpieq : b2_piOf Fs fw.π (fw.places.get i).α μk = πj := by
    by_contra hne
    have hf2 := b2_piOf_facts Fs hwc hμk
    have hne0 := b2_mapP_ne_zero (K := K) (Risch.GC.K.placeCheck_of hwc).μlc
    obtain ⟨a, b, hab⟩ := b2_coprime_of_ne (b2_facs_lc Fs hneπ hf2.1) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hf2.1) (b2_facs_irr Fs hneπ hπj) hne
    have hchk := checkPlaceK_bcAt S₀ S C (powB C.n) fw.π _ hwc μk _ (b2_facs_lc Fs hne0 hμk)
      (b2_facs_irr Fs hne0 hμk) (b2_facs_dvd Fs hne0 hμk) (b2_facs_lc Fs hneπ hf2.1)
      (b2_facs_irr Fs hneπ hf2.1) hf2.2
    have h1 := Risch.GC.K.pi_mem_of_placeIs hchk hvμ
    have h2 : (1 : Risch.GC.K.OC (C.baseChange K)) ∈ v.asIdeal := by
      have := congrArg (algebraMap (Polynomial K) (Risch.GC.K.OC (C.baseChange K))) hab
      rw [map_add, map_mul, map_mul, map_one] at this
      rw [← this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ hvπj)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  rw [hpieq] at hvμ
  -- the `K`-witness is listed
  have hi' : (i : ℕ) < (fw.places.zip ms).length := by rw [List.length_zip]; omega
  have hmemx : PlaceWK.bcAt S (fw.places.get i) μk πj ∈ ws := by
    rw [hws_def]
    refine List.mem_map.2 ⟨(PlaceWK.bcAt S (fw.places.get i) μk πj, ms[(i : ℕ)]'(by omega)), ?_, rfl⟩
    refine List.mem_flatMap.2 ⟨(fw.places.zip ms)[(i : ℕ)], List.getElem_mem hi', ?_⟩
    rw [List.getElem_zip]
    refine List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, ?_⟩, rfl⟩
    rw [decide_eq_true_eq]; exact hpieq
  obtain ⟨i0, hi0, hxi0⟩ := List.getElem_of_mem hmemx
  have hname : ∀ (k : ℕ) (hk : k < ws.length),
      Risch.GC.K.PlaceIs (C.baseChange K) ws[k] v.asIdeal → (ws.map (b2_name (C.baseChange K)))[k]'(by
        rw [List.length_map]; exact hk) = v.asIdeal := by
    intro k hk hP
    rw [List.getElem_map]
    exact b2_name_eq (huniqK _ (List.getElem_mem hk)) hP
  refine ⟨⟨i0, hi0⟩, by simpa [hxi0] using hvμ, fun k hk => ?_⟩
  have e1 := hname k k.2 (by simpa using hk)
  have e2 := hname i0 hi0 (by rw [hxi0]; exact hvμ)
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 (e1.trans e2.symm))

/-- **The finite fibres.** Each `K`-factor `πj` of a ℚ fibre's `π` gives a checked `K`-fibre. -/
theorem b2_fibre_ok (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true) (hB0 : Risch.GC.K.BasisFacts C (powB C.n) (M1.mcPow C))
    (fw : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C (powB C.n) fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
      ⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true := by
  obtain ⟨f, hf, hsq⟩ := M1.squarefree_of_superM1 h
  exact b2_fibre_ok_of hK S₀ S Fs C (M1.checkC01_mcPow C h) hf hsq hB0 fw ms hlen hfw πj hπj

end Fibres


/-! ## 7. The fibre at infinity over `K` -/

section Inf

open IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

lemma b2_root_mapP {S₀ : IrrCertSystem ℚ W₀} {C : Curve} {B : OrderBasis} {π : PQ}
    {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {μk : Poly K} (hμk : μk.leadingCoeff = 1)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ)) :
    nred μk (sevalQ μk 1 (mapP π) [mapP w.α]).head! = 0 := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hm := Risch.GC.K.monic_of_lc pc.μlc
  have hkm := Risch.GC.K.monic_of_lc hμk
  have hSR := cbc_SR_sevalQ hm hkm hdvd 1 π (cbc_SR_map μk [w.α])
  have h1 : cbc_q μk (lget (sevalQ μk 1 (mapP π) [mapP w.α]) 0) = 0 := by
    have := hSR 0
    simp only [List.map_cons, List.map_nil] at this
    rw [this, ← cbc_q_mapP_nred hm hdvd, ← Risch.GC.K.head!_eq_lget, pc.α_root, map_zero, map_zero]
  exact cbc_nred_eq_zero hkm (by rw [Risch.GC.K.head!_eq_lget]; exact h1)

/-- The ℚ data at infinity: one witness, `e = n`, `deg μ = 1`. -/
lemma b2_inf_data {S₀ : IrrCertSystem ℚ W₀} (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : M1.superM1 C = true) {s' : Risch.GC.K.WSuppK ℚ W₀}
    (hs : Risch.GC.K.SuppFacts S₀ C (powB C.n) (M1.mcPow C) (M1.biInf C) (M1.mcInf C) s') :
    ∃ w0, s'.inf.places = [w0] ∧ w0.e = C.n ∧ w0.μ.natDegree = 1 := by
  obtain ⟨T, st, tt, hT, hgw, -, -⟩ := M1.superM1_data h
  obtain ⟨T', hT', -, -, hgcd, -, -⟩ := M1.infData_facts h
  have hTT : T' = T := Option.some.inj (hT'.symm.trans hT)
  subst hTT
  have hT2 : Risch.GC.K.superF C = some T' := hT
  have hlen := Risch.G5.K.inf_places_length_of C T' hT2 ⟨st, tt⟩ hgw hgcd hs
  obtain ⟨w0, hw0⟩ := List.length_eq_one_iff.1 hlen
  have he := Risch.G5.K.inf_e_eq_n_of C T' hT2 ⟨st, tt⟩ hgw hgcd hs 0 (by omega)
  have hd := Risch.G5.K.inf_deg_mu_of C T' hT2 ⟨st, tt⟩ hgw hgcd hs 0 (by omega)
  simp only [hw0, List.getElem_cons_zero] at he hd
  exact ⟨w0, hw0, he, hd⟩

/-- **The fibre at infinity.** -/
theorem b2_inf_ok (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : M1.superM1 C = true) {s' : Risch.GC.K.WSuppK ℚ W₀}
    (hs : Risch.GC.K.SuppFacts S₀ C (powB C.n) (M1.mcPow C) (M1.biInf C) (M1.mcInf C) s') :
    Risch.GC.K.checkFibreK S (C.baseChange K).atInf (OrderBasis.bc (M1.biInf C)) (b2_infK S s'.inf) = true := by
  obtain ⟨w0, hw0, he, hd⟩ := b2_inf_data C h hs
  have hwc : Risch.GC.K.checkPlaceK S₀ C.atInf (M1.biInf C) s'.inf.π w0 = true :=
    (Risch.GC.K.checkFibre_spec hs.fibInf).1 w0 (by rw [hw0]; exact List.mem_cons_self)
  have pc := Risch.GC.K.placeCheck_of hwc
  have hdK : (CPolynomial.toPoly (mapP (K := K) w0.μ)).natDegree = 1 := by
    rw [← CPolynomial.natDegree_toPoly, natDegree_mapRingHom, hd]
  have hX : (pXK : Poly K) = mapP pXK := by simp [pXK]
  have hroot : nred (mapP (K := K) w0.μ) (sevalQ (mapP w0.μ) 1 pXK [mapP w0.α]).head! = 0 := by
    have := b2_root_mapP hwc (b2_lc_mapP (K := K) pc.μlc) dvd_rfl
    rwa [hs.piInf, ← hX] at this
  have hchk := checkPlaceK_bcAt S₀ S C.atInf (M1.biInf C) s'.inf.π w0 hwc (mapP w0.μ) pXK
    (b2_lc_mapP pc.μlc) (Polynomial.irreducible_of_degree_eq_one
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos |>.2 hdK)) dvd_rfl
    (by simp [pXK, CPolynomial.leadingCoeff_toPoly, CPolynomial.X_toPoly])
    (by rw [pXK, CPolynomial.X_toPoly]; exact Polynomial.irreducible_X) hroot
  rw [← atInf_baseChange] at hchk
  have hdX : (pXK : Poly K).natDegree = 1 := by
    rw [CPolynomial.natDegree_toPoly, pXK, CPolynomial.X_toPoly, Polynomial.natDegree_X]
  simp only [b2_infK, hw0, Risch.GC.K.checkFibreK, List.map_cons, List.map_nil, List.all_cons,
    List.all_nil, hchk, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq, hdX, Nat.mod_one,
    Nat.div_one, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨trivial, ?_⟩
    rw [show (PlaceWK.bcAt S w0 (mapP w0.μ) pXK).e = w0.e from rfl,
      show (PlaceWK.bcAt S w0 (mapP w0.μ) pXK).μ = mapP w0.μ from rfl, CPolynomial.natDegree_toPoly, hdK,
      he, mul_one]
    rfl
  · decide
  · simp
end Inf


/-! ## 8. Pointwise and degree computations -/

section Sums

open IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

open Classical in
/-- At a finite place `v` over `P0`, the base changes of one ℚ witness `w` contribute `c` iff `w`
names `P0`. -/
theorem b2_T (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C))
    (huniqP : ∀ P' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C w P'.asIdeal ↔ P' = P)
    (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (P0 : HeightOneSpectrum (OC C)) (e : ℕ)
    (hlo : LiesOver C K (.inl v) (.inl P0) e) (c : ℤ) :
    ((b2_facs Fs (mapP w.μ)).map fun μk => if Risch.GC.K.PlaceIs (C.baseChange K)
        (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) v.asIdeal then c else 0).sum =
      if Risch.GC.K.PlaceIs C w P0.asIdeal then c else 0 := by
  have hP := (huniqP P).2 rfl
  obtain ⟨ha, hb, hc⟩ := b2_local_w hK S₀ S Fs C h π w hw P hP
  have hne := b2_mapP_ne_zero (K := K) (Risch.GC.K.placeCheck_of hw).μlc
  by_cases hP0 : P0 = P
  · subst hP0
    rw [if_pos hP]
    obtain ⟨μk0, hm0, hv0⟩ := hb v e hlo
    rw [List.map_congr_left (g := fun μk => if μk0 = μk then c else 0) fun μk hμk => ?_]
    · exact b2_sum_ite_mem _ (b2_facs_nodup Fs hne) μk0 hm0 c
    · by_cases hpl : Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) v.asIdeal
      · rw [if_pos hpl, if_pos (hc μk0 hm0 μk hμk _ hv0 hpl)]
      · rw [if_neg hpl, if_neg]
        rintro rfl; exact hpl hv0
  · rw [if_neg (fun h' => hP0 ((huniqP P0).1 h'))]
    refine b2_sum_eq_zero _ _ fun μk hμk => ?_
    rw [if_neg]
    intro hpl
    obtain ⟨Qh, hlQ, hQ⟩ := ha μk hμk
    have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hpl)
    subst hvQ
    exact hP0 (Sum.inl_injective (liesOver_unique hlo hlQ).1)

/-- `e = 1` at a finite place over a named ℚ place. -/
theorem b2_e_one (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P0 : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P0.asIdeal)
    (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ)
    (hlo : LiesOver C K (.inl v) (.inl P0) e) : e = 1 := by
  obtain ⟨ha, hb, -⟩ := b2_local_w hK S₀ S Fs C h π w hw P0 hP
  obtain ⟨μk, hm, hv⟩ := hb v e hlo
  obtain ⟨Qh, hlQ, hQ⟩ := ha μk hm
  have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hv)
  subst hvQ
  exact (liesOver_unique hlo hlQ).2

lemma b2_natDegree_prod (l : List (Polynomial K)) (h : ∀ q ∈ l, q ≠ 0) :
    l.prod.natDegree = (l.map Polynomial.natDegree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 : l.prod ≠ 0 := List.prod_ne_zero fun h0 => h 0 (List.mem_cons_of_mem _ h0) rfl
    rw [List.prod_cons, Polynomial.natDegree_mul (h a List.mem_cons_self) h0, List.map_cons, List.sum_cons,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- The degrees of the factors of `mapP μ` add up to `deg μ`. -/
lemma b2_deg_facs (Fs : FactorSystem K) {μ : PQ} (hlc : μ.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly μ)) (c : ℤ) :
    ((b2_facs Fs (mapP (K := K) μ)).map fun μk => c * (μk.natDegree : ℤ)).sum = c * (μ.natDegree : ℤ) := by
  have hne := b2_mapP_ne_zero (K := K) hlc
  have hprod := b2_facs_prod Fs hne (b2_lc_mapP hlc) (b2_sqfree_mapP hirr)
  have hd : (CPolynomial.toPoly (mapP (K := K) μ)).natDegree = μ.natDegree := by
    rw [← CPolynomial.natDegree_toPoly, natDegree_mapRingHom]
  rw [hprod, b2_natDegree_prod _ (fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact (b2_facs_irr Fs hne hq').ne_zero)] at hd
  rw [← hd, List.map_map]
  simp only [Function.comp_def, ← CPolynomial.natDegree_toPoly]
  rw [Nat.cast_list_sum, List.sum_map_mul_left, List.map_map]
  rfl

end Sums


/-! ## 9. The infinite place and the assembly -/

section Main

open IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- Every listed witness at infinity names every infinite place (there is only one). -/
lemma b2_inf_named {L : Type} [Field L] [DecidableEq L] [CharZero L] {V : Type} [Inhabited V]
    {S' : IrrCertSystem L V} (D : Curve L) [Fact (Irreducible D.toPolyK)]
    {Bi : OrderBasis L} {mci : MaxCert L} (hBi : Risch.GC.K.BasisFacts D.atInf Bi mci)
    (fi : Risch.GC.K.FibreWK L V) (hπ : fi.π = pXK) (hfi : Risch.GC.K.checkFibreK S' D.atInf Bi fi = true)
    (f : Poly L) (hf : Risch.GC.K.superF D = some f) (hgcd : Nat.gcd D.n f.natDegree = 1)
    (gw : Risch.GC.K.GoodWK L) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (i : Fin fi.places.length) (w : Risch.GC.K.InfPlace D) :
    Risch.GC.K.PlaceIs D.atInf (fi.places.get i) w.1.asIdeal := by
  obtain ⟨w1, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_inf_of D Bi mci hBi fi hπ hfi i
  rw [Risch.G5.K.infPlace_uniqueK D f hf hgcd gw hgw w w1]
  exact (huniq w1).2 rfl

theorem b2_main (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true) (s' : Risch.GC.K.WSuppK ℚ W₀)
    (hs : Risch.GC.K.SuppFacts S₀ C (powB C.n) (M1.mcPow C) (M1.biInf C) (M1.mcInf C) s')
    (m : Mults) (hm : Risch.GC.K.checkMults s' m = true) (hdeg : degWK s' m = 0)
    (D : Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s' m) :
    ∃ (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K)
      (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K)
      (sK : Risch.GC.K.WSuppK K W) (mK : Mults),
      Risch.GC.K.SuppFacts S (C.baseChange K) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBC K C D) = Risch.GC.K.wdivFun (C.baseChange K) sK mK := by
  classical
  obtain ⟨T, st, tt, hT, hgw, hn, -⟩ := M1.superM1_data h
  obtain ⟨T', hT', -, -, hgcd, -, -⟩ := M1.infData_facts h
  have hTT : T' = T := Option.some.inj (hT'.symm.trans hT)
  subst hTT
  set Z := s'.fins.zip m.fin with hZdef
  have hcm := hm
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcm
  obtain ⟨⟨hlenF, hlenZ⟩, hlenI⟩ := hcm
  have hZfib : ∀ z ∈ Z, z.1 ∈ s'.fins := fun z hz => (List.of_mem_zip hz).1
  have hZlen : ∀ z ∈ Z, z.2.length = z.1.places.length := fun z hz => by simpa using hlenZ z hz
  have hZchk : ∀ z ∈ Z, Risch.GC.K.checkFibreK S₀ C (powB C.n) z.1 = true := fun z hz =>
    hs.fibs _ (hZfib z hz)
  have hZpi : ∀ z ∈ Z, z.1.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly z.1.π) := fun z hz =>
    b2_fibre_pi (hZchk z hz) (by omega)
  have hZw : ∀ z ∈ Z, ∀ p ∈ z.1.places.zip z.2,
      Risch.GC.K.checkPlaceK S₀ C (powB C.n) z.1.π p.1 = true := fun z hz p hp =>
    (Risch.GC.K.checkFibre_spec (hZchk z hz)).1 p.1 (List.of_mem_zip hp).1
  have hsep : ∀ (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K), ∃ sep : List (List (Poly K)),
      z ∈ Z → πj ∈ b2_facs Fs (mapP z.1.π) →
      Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
        ⟨πj, (b2_H S Fs z πj).map Prod.fst, sep⟩ = true := by
    intro z πj
    by_cases hz : z ∈ Z
    · by_cases hπ : πj ∈ b2_facs Fs (mapP z.1.π)
      · obtain ⟨sep, hsep⟩ := b2_fibre_ok hK S₀ S Fs C h hs.fin z.1 z.2 (hZlen z hz) (hZchk z hz) πj hπ
        exact ⟨sep, fun _ _ => hsep⟩
      · exact ⟨[], fun _ h' => absurd h' hπ⟩
    · exact ⟨[], fun h' => absurd h' hz⟩
  choose sepF hsepF using hsep
  have hreorg := fun t => b2_sum_reorg S Fs sepF Z t (fun z hz =>
    ⟨b2_facs_nodup Fs (b2_mapP_ne_zero (hZpi z hz).1), fun p hp μk hμk =>
      (b2_piOf_facts Fs (hZw z hz p hp) hμk).1⟩)
  refine ⟨OrderBasis.bc (powB C.n), MaxCert.bc (M1.mcPow C), OrderBasis.bc (M1.biInf C),
    MaxCert.bc (M1.mcInf C), b2_sK S Fs sepF s' m, b2_mK S Fs sepF s' m,
    ⟨cb_basisFacts_powB K C h, cb_powB_span K C h, cb_basisFacts_biInf K C h, ?_,
      b2_inf_ok S₀ S C h hs, rfl, ?_⟩, ?_, ?_, ?_⟩
  · -- the finite fibres
    intro fw hfw
    simp only [b2_sK, b2_G, List.map_flatMap, List.map_map, List.mem_flatMap, List.mem_map,
      Function.comp_apply] at hfw
    obtain ⟨z, hz, πj, hπ, rfl⟩ := hfw
    exact hsepF z πj hz hπ
  · -- distinct fibre polynomials
    have hnd : ((b2_sK S Fs sepF s' m).fins.map (·.π)).Nodup := by
      have hmap : (b2_sK S Fs sepF s' m).fins.map (·.π) = Z.flatMap fun z => b2_facs Fs (mapP z.1.π) := by
        simp [b2_sK, b2_G, List.map_flatMap, List.map_map, Function.comp_def, hZdef]
      rw [hmap, List.nodup_flatMap]
      refine ⟨fun z hz => b2_facs_nodup Fs (b2_mapP_ne_zero (hZpi z hz).1), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij q hq1 hq2
      have hi' : i < s'.fins.length := by rw [List.length_zip] at hi; omega
      have hj' : j < s'.fins.length := by rw [List.length_zip] at hj; omega
      have e1 : (Z[i]).1 = s'.fins[i] := by simp only [hZdef, List.getElem_zip]
      have e2 : (Z[j]).1 = s'.fins[j] := by simp only [hZdef, List.getElem_zip]
      have hd := hs.dist i j hi' hj' (by omega)
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at hd
      simp only [Option.map_some, Option.getD_some] at hd
      obtain ⟨lci, irri⟩ := hZpi _ (List.getElem_mem hi)
      obtain ⟨lcj, irrj⟩ := hZpi _ (List.getElem_mem hj)
      have hcop := b2_coprime_of_ne lci lcj irri irrj (by rw [e1, e2]; exact hd)
      have hcopK := hcop.map (Polynomial.mapRingHom (Rat.castHom K))
      have hd1 := b2_facs_dvd Fs (b2_mapP_ne_zero lci) hq1
      have hd2 := b2_facs_dvd Fs (b2_mapP_ne_zero lcj) hq2
      rw [ebc_toPoly_mapP] at hd1 hd2
      exact (b2_facs_irr Fs (b2_mapP_ne_zero lci) hq1).not_isUnit (hcopK.isUnit_of_dvd' hd1 hd2)
    intro i j hi hj hij heq
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
    simp only [Option.map_some, Option.getD_some] at heq
    have hi2 : i < ((b2_sK S Fs sepF s' m).fins.map (·.π)).length := by simpa using hi
    have hj2 : j < ((b2_sK S Fs sepF s' m).fins.map (·.π)).length := by simpa using hj
    exact hij ((List.Nodup.getElem_inj_iff hnd (hi := hi2) (hj := hj2)).1 (by simpa using heq))
  · -- multiplicities
    simp only [Risch.GC.K.checkMults, b2_sK, b2_mK, b2_infK, List.length_map, b2_zip_fst_snd,
      Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hlenI, and_true, true_and]
    intro g hg
    simp only [b2_G, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨z, -, πj, -, rfl⟩ := hg
    simp
  · -- degree
    have hE : Risch.GC.K.degEK (b2_sK S Fs sepF s' m) (b2_mK S Fs sepF s' m) = Risch.GC.K.degEK s' m := by
      unfold Risch.GC.K.degEK
      simp only [b2_sK, b2_mK, b2_zip_fst_snd]
      rw [← List.map_flatMap, hreorg, ← List.map_flatMap, b2_sum_flatMap]
      congr 1
      refine List.map_congr_left fun z hz => ?_
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have pc := Risch.GC.K.placeCheck_of (hZw z hz p hp)
      exact b2_deg_facs Fs pc.μlc (S₀.sound _ _ pc.μIrr) p.2
    have hW : degWK (b2_sK S Fs sepF s' m) (b2_mK S Fs sepF s' m) = degWK s' m := by
      unfold degWK
      rw [hE]
      congr 1
      simp only [b2_sK, b2_mK, b2_infK, List.zip_map_left, List.map_map]
      congr 1
      refine List.map_congr_left fun wk _ => ?_
      simp [PlaceWK.bcAt, natDegree_mapRingHom]
    rw [hW, hdeg]
  · funext Q
    rcases Q with v | w
    · -- a finite place
      obtain ⟨P0, e, he, -, hval⟩ := exists_under hK C (C.baseChange K) (bcMap K C) (bcMap_algebraMap K C) v
      have hlo : LiesOver C K (.inl v) (.inl P0) e := ⟨he, hval⟩
      rw [divBC_apply, divBCFun_eq C K D hlo]
      have hRHS : Risch.GC.K.wdivFun (C.baseChange K) (b2_sK S Fs sepF s' m) (b2_mK S Fs sepF s' m)
          (.inl v) = D (.inl P0) := by
        rw [hD]
        simp only [Risch.GC.K.wdivFun, b2_sK, b2_mK, b2_zip_fst_snd]
        rw [hreorg, b2_sum_flatMap]
        congr 1
        refine List.map_congr_left fun z hz => ?_
        congr 1
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (List.of_mem_zip hp).1
        obtain ⟨P, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C (powB C.n) (M1.mcPow C) hs.fin z.1
          (hZchk z hz) ⟨i, hi⟩
        have huniq' : ∀ P' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C p.1 P'.asIdeal ↔ P' = P := by
          intro P'
          have := huniq P'
          simp only [List.get_eq_getElem, hpi] at this
          exact this
        exact b2_T hK S₀ S Fs C h z.1.π p.1 (hZw z hz p hp) P huniq' v P0 e hlo p.2
      rw [hRHS]
      by_cases hex : ∃ z ∈ Z, ∃ p ∈ z.1.places.zip z.2, Risch.GC.K.PlaceIs C p.1 P0.asIdeal
      · obtain ⟨z, hz, p, hp, hpl⟩ := hex
        rw [b2_e_one hK S₀ S Fs C h z.1.π p.1 (hZw z hz p hp) P0 hpl v e hlo]
        simp
      · push Not at hex
        have h0 : D (.inl P0) = 0 := by
          rw [hD]
          simp only [Risch.GC.K.wdivFun]
          refine b2_sum_eq_zero _ _ fun a ha => ?_
          obtain ⟨z, hz, ha'⟩ := List.mem_flatMap.1 ha
          rw [if_neg (hex z hz a ha')]
        rw [h0, mul_zero]
    · -- the infinite place
      have hfK := cb_superF_bc K C hT
      have hgcdK : Nat.gcd (C.baseChange K).n (mapP (K := K) T').natDegree = 1 := by
        rw [natDegree_mapRingHom]; exact hgcd
      obtain ⟨gwK, hgwK⟩ := lb_goodW K ⟨st, tt⟩ hgw
      obtain ⟨P, e, he, hval⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C) (.inr w)
      rcases P with p | p
      · exfalso
        have h1 := hval (xF C)
        rw [bcMap_x] at h1
        have hgt := Risch.G5.K.one_lt_vInf_xFK (C.baseChange K) w
        rw [Risch.G5.K.vInf_applyK, h1] at hgt
        exact absurd (pow_le_one' (val_xF_le_one C p) e) (not_le.2 hgt)
      · have he1 : e = 1 := by
          have h1 := hval (xF C)
          rw [bcMap_x, ← Risch.G5.K.vInf_applyK, ← Risch.G5.vInf_apply] at h1
          have hK1 := Risch.G5.K.log_vInf_xFK (C.baseChange K) _ hfK hgcdK gwK hgwK w
          have hQ1 := Risch.G5.log_vInf_xF C T' hT hgcd ⟨st, tt⟩ hgw p
          rw [h1, WithZero.log_pow, hQ1] at hK1
          have hn' : ((C.baseChange K).n : ℤ) = C.n := rfl
          rw [hn', nsmul_eq_mul] at hK1
          have : ((e : ℤ) - 1) * C.n = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · omega
          · omega
        subst he1
        rw [divBC_apply, divBCFun_eq C K D ⟨he, hval⟩, Nat.cast_one, one_mul]
        obtain ⟨w0, hw0, -, -⟩ := b2_inf_data C h hs
        obtain ⟨m0, hm0⟩ := List.length_eq_one_iff.1 (hlenI.trans (by rw [hw0]; rfl))
        have hnQ : Risch.GC.K.PlaceIs C.atInf w0 p.1.asIdeal := by
          have := b2_inf_named C hs.inf s'.inf hs.piInf hs.fibInf T' hT hgcd ⟨st, tt⟩ hgw
            ⟨0, by rw [hw0]; simp⟩ p
          simpa [hw0] using this
        have hnK : Risch.GC.K.PlaceIs (C.baseChange K).atInf (PlaceWK.bcAt S w0 (mapP w0.μ) pXK)
            w.1.asIdeal := by
          have := b2_inf_named (C.baseChange K) (cb_basisFacts_biInf K C h) (b2_infK S s'.inf) rfl
            (b2_inf_ok S₀ S C h hs) _ hfK hgcdK gwK hgwK ⟨0, by simp [b2_infK, hw0]⟩ w
          simpa [b2_infK, hw0] using this
        rw [hD]
        simp only [Risch.GC.K.wdivFun, b2_sK, b2_mK, b2_infK, hw0, hm0, List.map_cons, List.map_nil,
          List.zip_cons_cons, List.zip_nil_left, List.sum_cons, List.sum_nil, add_zero, if_pos hnQ,
          if_pos hnK]

end Main

/-- **Bridge B2 (new; a checked support over `K` for `divBC D`).** From ℚ's checked degree-0 support
of `D`, a checked support over `K = NF P` of `divBC D`, of degree 0 (the ℚ places factored over `K`
through `Fs`, certified by `S`). An existence statement: S3 builds it. -/
theorem exists_checkedK_divBC {W : Type} [Inhabited W] (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S : IrrCertSystem (Risch.NumField.NF P) W)
    (Fs : FactorSystem (Risch.NumField.NF P)) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)]
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    ∃ (B : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mc : Risch.GC.MaxCert (Risch.NumField.NF P))
      (Bi : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mci : Risch.GC.MaxCert (Risch.NumField.NF P))
      (sK : Risch.GC.K.WSuppK (Risch.NumField.NF P) W) (mK : Mults),
      Risch.GC.K.SuppFacts S (C.baseChange (Risch.NumField.NF P)) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBC (Risch.NumField.NF P) C D) = Risch.GC.K.wdivFun (C.baseChange (Risch.NumField.NF P)) sK mK := by
  have hS : M1.superM1 C = true := by
    simp only [checkSuppP, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.1
  have hdeg' : degWK (Risch.GC.K.WSupp.toK s) m = 0 := by
    rw [← hdeg]
    unfold degWK degW
    rw [Risch.K0.G5C.degEK_toK]
    congr 1
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map]
    rfl
  exact b2_main (Risch.NumField.NF.isAlgebraic (P := P)) Risch.GC.K.irrQZ S Fs C hS (Risch.GC.K.WSupp.toK s)
    (suppFacts_toK C (checkSuppP_facts hs)) m ((Risch.GC.K.checkMults_toK s m).trans hm) hdeg' D
    (hD.trans (Risch.K0.Wrap.wdivFun_eq C s m).symm)


end Risch.AlgC.M2
