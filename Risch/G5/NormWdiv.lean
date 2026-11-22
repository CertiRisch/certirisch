import Risch.G5.NormVal
import Risch.GC.Div.G3b

/-!
# ADR 0038 P3d: the norm of a principal function from its divisor

On a checked support, if `φ`'s divisor is `wdivFun s m` at every finite place, then
`Nm φ = c · Π_fw Π_{w ∈ fw} π̂_fw^{m(w)·f_w}` (`norm_of_wdiv`). At a prime `v` of `ℚ[x]`, both sides
have the same order: `ord_v Nm φ = Σ_{P | v} f_P·ord_P φ` (`valuation_norm`); if `v = (π_fw)` its
primes are the fibre's places (`fibre_complete`), where `ord_P φ` is the listed multiplicity
(`wdivFun_inl`); otherwise no listed witness names a prime above `v` (`wdivFun_inl_zero`). The
quotient has valuation `1` everywhere, so it is a constant (`eq_C_of_valuation_eq_one`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain UniqueFactorizationMonoid CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- An irreducible `π` has order `1` at `(π)` and `0` elsewhere. -/
lemma valuation_irr (v : HeightOneSpectrum ℚ[X]) (π : ℚ[X]) (hi : Irreducible π) :
    v.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) π) =
      WithZero.exp (-(if v.asIdeal = Ideal.span {π} then 1 else 0 : ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hi
  split_ifs with h
  · have hpr : (Ideal.span {π}).IsPrime := hmax.isPrime
    have hne : Ideal.span {π} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hi.ne_zero
    rw [intValuation_eq_count v hi.ne_zero, normalizedFactors_irreducible
      ((Ideal.prime_of_isPrime hne hpr).irreducible), normalize_eq, h, Multiset.count_singleton_self]
    rfl
  · rw [neg_zero, WithZero.exp_zero, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have hle : Ideal.span {π} ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hm
    exact h (hmax.eq_of_le v.isPrime.ne_top hle).symm

/-- Valuation of a list product of `zpow`s. -/
lemma valuation_list_prod_zpow {ι : Type*} (v : HeightOneSpectrum ℚ[X]) (l : List ι)
    (a : ι → RatFunc ℚ) (n e : ι → ℤ) (ha : ∀ x ∈ l, v.valuation (RatFunc ℚ) (a x) = WithZero.exp (-e x)) :
    v.valuation (RatFunc ℚ) ((l.map fun x => a x ^ n x).prod) =
      WithZero.exp (-(l.map fun x => e x * n x).sum) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, map_zpow₀, ha x List.mem_cons_self,
      ih fun y hy => ha y (List.mem_cons_of_mem _ hy), List.map_cons, List.sum_cons,
      ← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1
    simp only [smul_eq_mul]
    ring

/-- Valuation of a list product. -/
lemma valuation_list_prod {ι : Type*} (v : HeightOneSpectrum ℚ[X]) (l : List ι)
    (F : ι → RatFunc ℚ) (E : ι → ℤ) (hF : ∀ x ∈ l, v.valuation (RatFunc ℚ) (F x) = WithZero.exp (-E x)) :
    v.valuation (RatFunc ℚ) ((l.map F).prod) = WithZero.exp (-(l.map E).sum) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, hF x List.mem_cons_self,
      ih fun y hy => hF y (List.mem_cons_of_mem _ hy), List.map_cons, List.sum_cons,
      ← WithZero.exp_add]
    congr 1
    ring

/-- A sum over `zip` of equal-length lists as a sum over `Fin`. -/
lemma sum_zip_fin {α β : Type*} (g : α × β → ℤ) :
    ∀ (l : List α) (ms : List β) (h : ms.length = l.length),
      ((l.zip ms).map g).sum = ∑ i : Fin l.length, g (l[i], ms[i]'(by rw [h]; exact i.2))
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l, b :: ms, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_zip_fin g l ms (by simpa using h)]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) =>
      g ((a :: l)[i], (b :: ms)[i]'(by rw [h]; exact i.2)))).symm

/-- A checked fibre has a place, so its `π` is irreducible and monic. -/
lemma fibre_pi_facts {B : OrderBasis} {mc : MaxCert} (hB : checkMax C B mc = true) (fw : FibreW)
    (h : checkFibre C B fw = true) :
    Irreducible (CPolynomial.toPoly fw.π) ∧ (CPolynomial.toPoly fw.π).Monic := by
  have hn0 : 0 < C.n := by
    have := (checkMaxAt_order (checkMaxAt_of_checkMax hB)).valid.2; omega
  obtain ⟨h1, h2, -⟩ := checkFibre_spec h
  obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
    rcases hp : fw.places with _ | ⟨w, _⟩
    · rw [hp] at h2; simp at h2; omega
    · exact ⟨w, by simp⟩
  have pc := placeCheck_of (h1 w hw)
  exact ⟨irreducible_of_checkIrrQZ _ _ _ pc.πIrr, monic_of_checkIrrQZ pc.πIrr⟩

end Risch.G5

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain UniqueFactorizationMonoid CompPoly

/-- **P3d (the bridge: the norm of a principal function from its divisor;** v3, re-review M-1). On a
checked support `s`, if `φ`'s divisor is the witnessed `wdivFun s m` at every finite place (so `0`
at every unlisted finite place), then `Nm_{FF/ℚ(x)} φ = c · Π_{fw ∈ s.fins} Π_{w ∈ fw} π̂_fw^{m(w)·(deg μ_w / deg π_fw)}`
for a constant `c ≠ 0`. Step 3 uses it for `Nm φ = c·u_E^N/(x − x_A)^{Nd}`: it reads the divisor at
every finite place, including the unwitnessed ones, and each listed place's residue degree. -/
theorem norm_of_wdiv (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (m : Mults) (hm : checkMults s m = true)
    (Y : Divisor C) (hY : ∀ v : HeightOneSpectrum (OC C), Y (.inl v) = wdivFun C s m (.inl v))
    (φ : FF C) (hφ : PrincipalRel C Y 0 φ) :
    ∃ c : ℚ, c ≠ 0 ∧ Algebra.norm (RatFunc ℚ) φ = RatFunc.C c *
      ((s.fins.zip m.fin).map fun fm => ((fm.1.places.zip fm.2).map fun wk =>
        piHat fm.1.π ^ (wk.2 * ((wk.1.μ.natDegree / fm.1.π.natDegree : ℕ) : ℤ))).prod).prod := by
  classical
  obtain ⟨hB, -, hfib, -, -, hdist⟩ := checkSupp_spec C hsupp
  have hmax := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  have hπ : ∀ fw ∈ s.fins, Irreducible (CPolynomial.toPoly fw.π) ∧ (CPolynomial.toPoly fw.π).Monic :=
    fun fw hfw => fibre_pi_facts C hB fw (hfib fw hfw)
  set R0 := ((s.fins.zip m.fin).map fun fm => ((fm.1.places.zip fm.2).map fun wk =>
        piHat fm.1.π ^ (wk.2 * ((wk.1.μ.natDegree / fm.1.π.natDegree : ℕ) : ℤ))).prod).prod with hR0def
  have hφ0 : φ ≠ 0 := hφ.1
  have hN0 : Algebra.norm (RatFunc ℚ) φ ≠ 0 := Algebra.norm_ne_zero_iff.2 hφ0
  have hpiHat : ∀ fw ∈ s.fins, piHat fw.π = algebraMap ℚ[X] (RatFunc ℚ) (CPolynomial.toPoly fw.π) :=
    fun fw hfw => piHat_of_monic _ (hπ fw hfw).2
  have hR0 : R0 ≠ 0 := by
    rw [hR0def, Ne, List.prod_eq_zero_iff, List.mem_map]
    rintro ⟨fm, hfm, h0⟩
    rw [List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨wk, -, h0⟩ := h0
    have hfw := (List.of_mem_zip hfm).1
    rw [hpiHat _ hfw] at h0
    exact (zpow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2
      (hπ _ hfw).1.ne_zero)) h0
  -- `δ v fw`: whether `v` is the prime `(π_fw)`
  let δ : HeightOneSpectrum ℚ[X] → FibreW → ℤ := fun v fw =>
    if v.asIdeal = Ideal.span {CPolynomial.toPoly fw.π} then 1 else 0
  let fdeg : FibreW → PlaceW → ℤ := fun fw w => ((w.μ.natDegree / fw.π.natDegree : ℕ) : ℤ)
  -- the valuation of the right-hand side
  have hRv : ∀ v : HeightOneSpectrum ℚ[X], v.valuation (RatFunc ℚ) R0 = WithZero.exp
      (-((s.fins.zip m.fin).map fun fm =>
        ((fm.1.places.zip fm.2).map fun wk => δ v fm.1 * (wk.2 * fdeg fm.1 wk.1)).sum).sum) := by
    intro v
    rw [hR0def]
    refine valuation_list_prod v _ _ _ fun fm hfm => ?_
    have hfw := (List.of_mem_zip hfm).1
    refine valuation_list_prod_zpow v _ (fun _ => piHat fm.1.π) _ (fun _ => δ v fm.1) fun wk _ => ?_
    rw [hpiHat _ hfw, valuation_irr v _ (hπ _ hfw).1]
  -- the valuation of the norm
  let k : HeightOneSpectrum ℚ[X] → Ideal (OC C) → ℤ := fun v P =>
    if h : P ∈ primesAbove C v then Y (.inl (toHOS C P h)) else 0
  have hNv : ∀ v : HeightOneSpectrum ℚ[X], v.valuation (RatFunc ℚ) (Algebra.norm (RatFunc ℚ) φ) =
      WithZero.exp (-∑ P ∈ primesAbove C v, (P.inertiaDeg ℚ[X] : ℤ) * k v P) := by
    intro v
    refine valuation_norm C φ hφ0 v (k v) fun P hP => ?_
    have := hφ.2 (.inl (toHOS C P hP))
    simp only [Place.val, Finsupp.coe_zero, Pi.zero_apply, zero_sub] at this
    simp only [k, hP, ↓reduceDIte]
    exact this
  -- the two orders agree at every `v`
  have hord : ∀ v : HeightOneSpectrum ℚ[X],
      ∑ P ∈ primesAbove C v, (P.inertiaDeg ℚ[X] : ℤ) * k v P =
      ((s.fins.zip m.fin).map fun fm =>
        ((fm.1.places.zip fm.2).map fun wk => δ v fm.1 * (wk.2 * fdeg fm.1 wk.1)).sum).sum := by
    intro v
    -- a listed `π` whose prime is `v` is the only one
    have hδ0 : ∀ fw ∈ s.fins, (∀ k0 (hk0 : k0 < s.fins.length),
        v.asIdeal = Ideal.span {CPolynomial.toPoly s.fins[k0].π} → s.fins[k0] = fw) ∨
        δ v fw = 0 := by
      intro fw hfw
      by_cases hvf : v.asIdeal = Ideal.span {CPolynomial.toPoly fw.π}
      · left
        intro k0 hk0 hv0
        obtain ⟨t0, ht0, rfl⟩ := List.mem_iff_getElem.1 hfw
        by_contra hne
        have htk : t0 ≠ k0 := fun e => hne (by subst e; rfl)
        have hassoc := (Ideal.span_singleton_eq_span_singleton).1 (hvf.symm.trans hv0)
        have heq := Polynomial.eq_of_monic_of_associated (hπ _ (List.getElem_mem ht0)).2
          (hπ _ (List.getElem_mem hk0)).2 hassoc
        have := hdist t0 k0 ht0 hk0 htk
        simp only [List.getElem?_eq_getElem ht0, List.getElem?_eq_getElem hk0, Option.map_some,
          Option.getD_some] at this
        exact this (CPolynomial.toPoly_injective heq)
      · right; simp only [δ, hvf, ↓reduceIte]
    by_cases hA : ∃ k0, ∃ hk0 : k0 < s.fins.length,
        v.asIdeal = Ideal.span {CPolynomial.toPoly s.fins[k0].π}
    · obtain ⟨k0, hk0, hv⟩ := hA
      have hfwmem : s.fins[k0] ∈ s.fins := List.getElem_mem hk0
      obtain ⟨P, hinj, hPe, hPp, hcomp⟩ := fibre_complete C B mc hB s.fins[k0] (hfib _ hfwmem)
      have himg : primesAbove C v = Finset.univ.image P := by
        ext Q
        rw [mem_primesAbove, Finset.mem_image]
        constructor
        · rintro ⟨hQp, hQu⟩
          have hlo : Q.LiesOver (Ideal.span {CPolynomial.toPoly s.fins[k0].π}) :=
            (Ideal.liesOver_iff _ _).2 (by rw [hQu, hv])
          obtain ⟨i, rfl⟩ := hcomp Q hQp hlo
          exact ⟨i, Finset.mem_univ _, rfl⟩
        · rintro ⟨i, -, rfl⟩
          obtain ⟨hmx, hlo, -, -⟩ := hPp i
          exact ⟨hmx.isPrime, by rw [hv]; exact ((Ideal.liesOver_iff _ _).1 hlo).symm⟩
      have hlk : (m.fin[k0]'(by omega)).length = s.fins[k0].places.length := by
        have := hl2 k0 hk0
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      rw [himg, Finset.sum_image fun i _ j _ h => hinj h]
      rw [sum_zip_single s.fins m.fin hl1 _ k0 hk0 ?_]
      · have hδk : δ v s.fins[k0] = 1 := by simp only [δ, hv, ↓reduceIte]
        simp only [hδk, one_mul]
        rw [sum_zip_fin _ _ _ hlk]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hPi : P i ∈ primesAbove C v := by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hkv : k v (P i) = (m.fin.getD k0 []).getD i 0 := by
          simp only [k, hPi, ↓reduceDIte]
          rw [hY]
          exact wdivFun_inl C hsupp hm k0 hk0 i i.2 _ (hPe i)
        rw [hkv, (hPp i).2.2.2]
        simp only [fdeg, List.get_eq_getElem]
        have hg1 : m.fin.getD k0 [] = m.fin[k0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [hg1, List.getD_eq_getElem _ _ (by rw [hlk]; exact i.2)]
        simp only [Fin.getElem_fin]
        ring
      · intro t ht htk
        rcases hδ0 _ (List.getElem_mem ht) with h1 | h1
        · exact absurd (h1 k0 hk0 hv) (fun e => by
            have := hdist t k0 ht hk0 htk
            simp only [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hk0, Option.map_some,
              Option.getD_some] at this
            exact this (by rw [e]))
        · simp [h1]
    · have hzero : ∀ fw ∈ s.fins, δ v fw = 0 := by
        intro fw hfw
        simp only [δ]
        split_ifs with hvf
        · obtain ⟨t0, ht0, rfl⟩ := List.mem_iff_getElem.1 hfw
          exact absurd ⟨t0, ht0, hvf⟩ hA
        · rfl
      have hR : ((s.fins.zip m.fin).map fun fm =>
          ((fm.1.places.zip fm.2).map fun wk => δ v fm.1 * (wk.2 * fdeg fm.1 wk.1)).sum).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨fm, hfm, rfl⟩ := List.mem_map.1 hx
        simp [hzero _ (List.of_mem_zip hfm).1]
      rw [hR]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      have hQ0 : k v Q = 0 := by
        simp only [k, hQ, ↓reduceDIte]
        rw [hY]
        refine wdivFun_inl_zero C _ fun fw hfw w hw hpl => ?_
        have hmem := pi_mem_of_placeIs ((checkFibre_spec (hfib fw hfw)).1 w hw) hpl
        have hu : CPolynomial.toPoly fw.π ∈ v.asIdeal := by
          rw [← ((mem_primesAbove C).1 hQ).2]
          exact hmem
        have hle : Ideal.span {CPolynomial.toPoly fw.π} ≤ v.asIdeal :=
          (Ideal.span_singleton_le_iff_mem _).2 hu
        have heq := (PrincipalIdealRing.isMaximal_of_irreducible (hπ fw hfw).1).eq_of_le
          v.isPrime.ne_top hle
        obtain ⟨t0, ht0, rfl⟩ := List.mem_iff_getElem.1 hfw
        exact hA ⟨t0, ht0, heq.symm⟩
      rw [hQ0, mul_zero]
  suffices hv : ∀ v : HeightOneSpectrum ℚ[X],
      v.valuation (RatFunc ℚ) (Algebra.norm (RatFunc ℚ) φ / R0) = 1 by
    obtain ⟨c, hc, hz⟩ := eq_C_of_valuation_eq_one _ (div_ne_zero hN0 hR0) hv
    exact ⟨c, hc, by rw [← hz, div_mul_cancel₀ _ hR0]⟩
  intro v
  rw [map_div₀, hNv v, hRv v, hord v, div_self]
  exact WithZero.exp_ne_zero

end Risch.G5
