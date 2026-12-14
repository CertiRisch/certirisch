import Risch.GC.C2.Mono
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field

/-!
# ADR 0065 C2, amendment A: A-S4, the local data at one prime

At a prime `P` of `S` over a maximal `p` of `R`, with `k = R ⧸ p` of characteristic 0 and `S` finite over `R`: a
lift `y` whose residue `x` is a primitive element of `S ⧸ P` over `k`, with trace normalized by an index `n`
(`−nextCoeff (minpoly k x) = deg · n`, so different indices give different minimal polynomials), and a lift `G` of
`minpoly k x` with `G(y) ∈ P ∖ P²` (§12.7.2 item 2).
-/

namespace Risch.GC.C2

open Ideal Polynomial IntermediateField Module

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
variable (p : Ideal R) [p.IsMaximal] [CharZero (R ⧸ p)]

attribute [local instance] Ideal.Quotient.field

/-- The local data at `P` (§12.7.2 item 2). -/
theorem exists_local (P : Ideal S) [P.IsMaximal] [P.LiesOver p] (hP0 : P ≠ ⊥) (n : ℕ) :
    ∃ (y : S) (G : R[X]),
      Algebra.adjoin (R ⧸ p) {Ideal.Quotient.mk P y} = ⊤ ∧
      G.map (Ideal.Quotient.mk p) = minpoly (R ⧸ p) (Ideal.Quotient.mk P y) ∧
      aeval y G ∈ P ∧ aeval y G ∉ P ^ 2 ∧
      -(minpoly (R ⧸ p) (Ideal.Quotient.mk P y)).nextCoeff =
        ((minpoly (R ⧸ p) (Ideal.Quotient.mk P y)).natDegree : R ⧸ p) * (n : R ⧸ p) := by
  set k := R ⧸ p
  set L := S ⧸ P
  have : Algebra.IsSeparable k L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element k L
  set f := finrank k L with hf
  have hf0 : (f : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  set c : k := -(Algebra.trace k L β) / f + n
  set x : L := β + algebraMap k L c
  -- `x` is primitive
  have hx : k⟮x⟯ = ⊤ := by
    rw [eq_top_iff, ← hβ, adjoin_simple_le_iff]
    have : β = x - algebraMap k L c := by simp [x]
    rw [this]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ c)
  have hxi : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hdeg : (minpoly k x).natDegree = f := by
    rw [← adjoin.finrank hxi, hx, IntermediateField.finrank_top']
  have htr : -(minpoly k x).nextCoeff = (f : k) * n := by
    have h1 := trace_eq_finrank_mul_minpoly_nextCoeff k x
    rw [hx, IntermediateField.finrank_top, Nat.cast_one, one_mul] at h1
    have h2 : Algebra.trace k L x = Algebra.trace k L β + f • c := by
      simp only [x, map_add, Algebra.trace_algebraMap]; rfl
    rw [← h1, h2, nsmul_eq_mul]
    show Algebra.trace k L β + (f : k) * (-(Algebra.trace k L β) / f + n) = f * n
    rw [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hf0]
    ring
  -- lifts
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective (I := P) x
  obtain ⟨G, hG⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective (minpoly k x)
  obtain ⟨u, hu1, hu2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP0 (Ideal.IsMaximal.ne_top ‹_›) 1
  rw [pow_one] at hu1
  -- residues of `aeval z G`
  have hres : ∀ z : S, Ideal.Quotient.mk P (aeval z G) = aeval (Ideal.Quotient.mk P z) (minpoly k x) := by
    intro z
    rw [← hG, show (Ideal.Quotient.mk p) = algebraMap R k from (Ideal.Quotient.algebraMap_eq p).symm,
      Polynomial.aeval_map_algebraMap, ← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]
  have hresD : ∀ z : S, Ideal.Quotient.mk P (aeval z (derivative G)) =
      aeval (Ideal.Quotient.mk P z) (derivative (minpoly k x)) := by
    intro z
    rw [← hG, derivative_map,
      show (Ideal.Quotient.mk p) = algebraMap R k from (Ideal.Quotient.algebraMap_eq p).symm,
      Polynomial.aeval_map_algebraMap, ← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]
  have hGP : aeval y₀ G ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hres, hy₀, minpoly.aeval]
  have hG' : aeval y₀ (derivative G) ∉ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hresD, hy₀]
    exact (Algebra.IsSeparable.isSeparable k x).aeval_derivative_ne_zero (minpoly.aeval k x)
  have hyu : Ideal.Quotient.mk P (y₀ + u) = x := by
    rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hu1, add_zero, hy₀]
  -- the Taylor step picks `y`
  have key : ∀ y : S, Ideal.Quotient.mk P y = x → aeval y G ∉ P ^ 2 → ∃ (y : S) (G : R[X]),
      Algebra.adjoin (R ⧸ p) {Ideal.Quotient.mk P y} = ⊤ ∧
      G.map (Ideal.Quotient.mk p) = minpoly (R ⧸ p) (Ideal.Quotient.mk P y) ∧
      aeval y G ∈ P ∧ aeval y G ∉ P ^ 2 ∧
      -(minpoly (R ⧸ p) (Ideal.Quotient.mk P y)).nextCoeff =
        ((minpoly (R ⧸ p) (Ideal.Quotient.mk P y)).natDegree : R ⧸ p) * (n : R ⧸ p) := by
    intro y hy hy2
    refine ⟨y, G, ?_, ?_, ?_, hy2, ?_⟩
    · rw [hy, ← adjoin_simple_toSubalgebra_of_isAlgebraic hxi.isAlgebraic, hx]; rfl
    · rw [hy, hG]
    · rw [← Ideal.Quotient.eq_zero_iff_mem, hres, hy, minpoly.aeval]
    · rw [hy, htr, hdeg]
  rcases taylor_unif P G y₀ u hG' hu1 hu2 with h | h
  · exact key y₀ hy₀ h
  · exact key (y₀ + u) hyu h

omit [IsDedekindDomain S] [Module.Finite R S] [p.IsMaximal] [CharZero (R ⧸ p)] in
/-- Residues of polynomial values (`k = R ⧸ p`, `L = S ⧸ P`). -/
lemma mk_aeval (P : Ideal S) [P.IsMaximal] [P.LiesOver p] (z : S) (Q : R[X]) :
    Ideal.Quotient.mk P (aeval z Q) = aeval (Ideal.Quotient.mk P z) (Q.map (Ideal.Quotient.mk p)) := by
  rw [show (Ideal.Quotient.mk p) = algebraMap R (R ⧸ p) from (Ideal.Quotient.algebraMap_eq p).symm,
    Polynomial.aeval_map_algebraMap, ← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]

omit [IsDedekindDomain S] [Module.Finite R S] [p.IsMaximal] [CharZero (R ⧸ p)] in
/-- Congruent arguments give congruent values. -/
lemma aeval_sub_mem (J : Ideal S) {z y : S} (h : z - y ∈ J) (H : R[X]) : aeval z H - aeval y H ∈ J := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq.2 h]

/-- The local data at `P` without residue-field types: coverage of residues by polynomials in `y`, `G(y) ∈ P ∖ P²`,
`P`-membership of `H(y)` as divisibility by `m = G mod p` (monic irreducible), and the normalized trace. -/
theorem exists_local' (P : Ideal S) [P.IsMaximal] [P.LiesOver p] (hP0 : P ≠ ⊥) (n : ℕ) :
    ∃ (y : S) (G : R[X]),
      (∀ t : S, ∃ Q : R[X], t - aeval y Q ∈ P) ∧ aeval y G ∈ P ∧ aeval y G ∉ P ^ 2 ∧
      (∀ H : R[X], aeval y H ∈ P ↔ G.map (Ideal.Quotient.mk p) ∣ H.map (Ideal.Quotient.mk p)) ∧
      (G.map (Ideal.Quotient.mk p)).Monic ∧ Irreducible (G.map (Ideal.Quotient.mk p)) ∧
      0 < (G.map (Ideal.Quotient.mk p)).natDegree ∧
      -(G.map (Ideal.Quotient.mk p)).nextCoeff =
        ((G.map (Ideal.Quotient.mk p)).natDegree : R ⧸ p) * (n : R ⧸ p) := by
  obtain ⟨y, G, hadj, hG, hGP, hGP2, htr⟩ := exists_local p P hP0 n
  have hyi : IsIntegral (R ⧸ p) (Ideal.Quotient.mk P y) := Algebra.IsIntegral.isIntegral _
  refine ⟨y, G, fun t => ?_, hGP, hGP2, fun H => ?_, ?_, ?_, ?_, ?_⟩
  · have hmem : Ideal.Quotient.mk P t ∈ Algebra.adjoin (R ⧸ p) {Ideal.Quotient.mk P y} := hadj ▸ trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective q
    refine ⟨Q, ?_⟩
    rw [← Ideal.Quotient.eq, mk_aeval p P y Q]
    exact hq.symm
  · rw [← Ideal.Quotient.eq_zero_iff_mem, mk_aeval p P y H, hG, minpoly.dvd_iff]
  · rw [hG]; exact minpoly.monic hyi
  · rw [hG]; exact minpoly.irreducible hyi
  · rw [hG]; exact minpoly.natDegree_pos hyi
  · rw [hG]; exact htr

omit [Module.Finite R S] [CharZero (R ⧸ p)] in
/-- A factor of `pS` lies over `p` and is maximal. -/
lemma factor_facts (_hI : p.map (algebraMap R S) ≠ ⊥) {P : Ideal S}
    (hP : P ∈ (UniqueFactorizationMonoid.factors (p.map (algebraMap R S))).toFinset) :
    Prime P ∧ P ≠ ⊥ ∧ P.IsMaximal ∧ P.LiesOver p := by
  have hm := Multiset.mem_toFinset.1 hP
  have hpr : Prime P := UniqueFactorizationMonoid.prime_of_factor _ hm
  have hP0 : P ≠ ⊥ := hpr.ne_zero
  have hPp : P.IsPrime := Ideal.isPrime_of_prime hpr
  have hmax : P.IsMaximal := hPp.isMaximal hP0
  have hle : p.map (algebraMap R S) ≤ P :=
    Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_factors hm)
  have hcomap : p = P.comap (algebraMap R S) :=
    (‹p.IsMaximal›.eq_of_le (Ideal.comap_ne_top _ hmax.ne_top) (Ideal.map_le_iff_le_comap.1 hle))
  exact ⟨hpr, hP0, hmax, ⟨hcomap⟩⟩

omit [Module.Finite R S] [CharZero (R ⧸ p)] in
/-- Membership in `pS` from membership in every prime-power factor. -/
lemma mem_of_forall_factor (hI : p.map (algebraMap R S) ≠ ⊥) (z : S)
    (h : ∀ P ∈ (UniqueFactorizationMonoid.factors (p.map (algebraMap R S))).toFinset,
      z ∈ P ^ (UniqueFactorizationMonoid.factors (p.map (algebraMap R S))).count P) :
    z ∈ p.map (algebraMap R S) := by
  classical
  set I := p.map (algebraMap R S)
  have hprod : ∏ P ∈ (UniqueFactorizationMonoid.factors I).toFinset,
      P ^ (UniqueFactorizationMonoid.factors I).count P = I := by
    calc _ = ((UniqueFactorizationMonoid.factors I).map fun P => P).prod :=
          (Finset.prod_multiset_map_count (UniqueFactorizationMonoid.factors I) id).symm
      _ = (UniqueFactorizationMonoid.factors I).prod := by rw [Multiset.map_id']
      _ = I := associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hI)
  rw [← hprod, ← IsDedekindDomain.inf_pow_eq_prod_of_prime _ _ _
    (fun P hP => (factor_facts p hI hP).1) (fun P _ Q _ h => h)]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf]
  exact h

/-- **A-S4 (the fibre algebra `S ⧸ pS` is monogenic over `R`).** Some `θ ∈ S` has `R[θ] + pS = S`. -/
theorem exists_theta (hI : p.map (algebraMap R S) ≠ ⊥) :
    ∃ θ : S, ∀ t : S, ∃ a ∈ Algebra.adjoin R {θ}, t - a ∈ p.map (algebraMap R S) := by
  classical
  set I := p.map (algebraMap R S)
  set Ps := (UniqueFactorizationMonoid.factors I).toFinset
  set e : Ideal S → ℕ := fun P => (UniqueFactorizationMonoid.factors I).count P
  set idx : Ideal S → ℕ := fun P => Ps.toList.idxOf P
  have hidx : ∀ P ∈ Ps, ∀ Q ∈ Ps, idx P = idx Q → P = Q := fun P hP Q hQ h =>
    (List.idxOf_inj (Finset.mem_toList.2 hP)).1 h
  -- the local data at every factor
  have hloc : ∀ P ∈ Ps, ∃ (y : S) (G : R[X]),
      (∀ t : S, ∃ Q : R[X], t - aeval y Q ∈ P) ∧ aeval y G ∈ P ∧ aeval y G ∉ P ^ 2 ∧
      (∀ H : R[X], aeval y H ∈ P ↔ G.map (Ideal.Quotient.mk p) ∣ H.map (Ideal.Quotient.mk p)) ∧
      (G.map (Ideal.Quotient.mk p)).Monic ∧ Irreducible (G.map (Ideal.Quotient.mk p)) ∧
      0 < (G.map (Ideal.Quotient.mk p)).natDegree ∧
      -(G.map (Ideal.Quotient.mk p)).nextCoeff =
        ((G.map (Ideal.Quotient.mk p)).natDegree : R ⧸ p) * (idx P : R ⧸ p) := by
    intro P hP
    have hff := factor_facts p hI hP
    obtain ⟨_, hP0, hmax, hlies⟩ := hff
    exact exists_local' p P hP0 (idx P)
  choose! y G hcov hGP hGP2 hdvd hmon hirr hdeg htr using hloc
  have hfacts := fun P (hP : P ∈ Ps) => factor_facts p hI hP
  -- θ ≡ y P (mod P²) for every factor
  obtain ⟨θ, hθ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Ps) id (fun _ => 2)
    (fun P hP => (hfacts P hP).1) (fun P _ Q _ h => h) (fun P => y P)
  have hθ2 : ∀ P ∈ Ps, θ - y P ∈ P ^ 2 := fun P hP => hθ P hP
  have hθ1 : ∀ P ∈ Ps, θ - y P ∈ P := fun P hP =>
    Ideal.pow_le_self (by norm_num) (hθ2 P hP)
  set M := Algebra.adjoin R {θ}
  set w : Ideal S → S := fun P => aeval θ (G P)
  have hwM : ∀ P, w P ∈ M := fun P => Polynomial.aeval_mem_adjoin_singleton R θ
  -- membership of values at θ, read at y P
  have hval : ∀ P ∈ Ps, ∀ H : R[X], aeval θ H ∈ P ↔ aeval (y P) H ∈ P := by
    intro P hP H
    have := aeval_sub_mem P (hθ1 P hP) H
    constructor
    · intro h; have := Ideal.sub_mem _ h this; rwa [sub_sub_cancel] at this
    · intro h; have := Ideal.add_mem _ this h; rwa [sub_add_cancel] at this
  -- residues are covered by `M`
  have hres : ∀ P ∈ Ps, ∀ t : S, ∃ a ∈ M, t - a ∈ P := by
    intro P hP t
    obtain ⟨Q, hQ⟩ := hcov P hP t
    refine ⟨aeval θ Q, Polynomial.aeval_mem_adjoin_singleton R θ, ?_⟩
    have := aeval_sub_mem P (hθ1 P hP) Q
    have h' : t - aeval θ Q = (t - aeval (y P) Q) - (aeval θ Q - aeval (y P) Q) := by ring
    rw [h']; exact Ideal.sub_mem _ hQ this
  have hwP : ∀ P ∈ Ps, w P ∈ P := fun P hP => (hval P hP (G P)).2 (hGP P hP)
  have hwP2 : ∀ P ∈ Ps, w P ∉ P ^ 2 := by
    intro P hP h
    have := aeval_sub_mem (P ^ 2) (hθ2 P hP) (G P)
    exact hGP2 P hP (by have := Ideal.sub_mem _ h this; rwa [sub_sub_cancel] at this)
  -- `w Q ∉ P` for `Q ≠ P`
  have hwQ : ∀ P ∈ Ps, ∀ Q ∈ Ps, Q ≠ P → w Q ∉ P := by
    intro P hP Q hQ hne h
    have hd := (hdvd P hP (G Q)).1 ((hval P hP (G Q)).1 h)
    have heq : (G P).map (Ideal.Quotient.mk p) = (G Q).map (Ideal.Quotient.mk p) :=
      Polynomial.eq_of_monic_of_associated (hmon P hP) (hmon Q hQ)
        ((hirr P hP).associated_of_dvd (hirr Q hQ) hd)
    have h1 := htr P hP
    rw [heq, htr Q hQ] at h1
    have hd0 : (((G Q).map (Ideal.Quotient.mk p)).natDegree : R ⧸ p) ≠ 0 :=
      Nat.cast_ne_zero.2 (hdeg Q hQ).ne'
    have : (idx Q : R ⧸ p) = idx P := mul_left_cancel₀ hd0 h1
    exact hne (hidx Q hQ P hP (Nat.cast_injective this))
  -- local hits mod `P^{e P}` (F2), then all at once (F4)
  have hloc2 : ∀ P ∈ Ps, ∀ t : S, ∃ a ∈ M, t - a ∈ P ^ e P := by
    intro P hP t
    have := (hfacts P hP).2.2.1.isPrime
    exact exists_mem_sub_mem_pow' M (hfacts P hP).2.1 (hres P hP) (hwM P) (hwP P hP) (hwP2 P hP) _ t
  have hsep : ∀ P ∈ Ps, ∃ h ∈ M, h ∉ P ∧ ∀ Q ∈ Ps, Q ≠ P → h ∈ Q ^ e Q := by
    intro P hP
    refine ⟨∏ Q ∈ Ps.erase P, w Q ^ e Q, M.prod_mem fun Q _ => M.pow_mem (hwM Q) _, ?_, ?_⟩
    · have := (hfacts P hP).2.2.1.isPrime
      rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨Q, hQ, hQP⟩
      obtain ⟨hne, hQ'⟩ := Finset.mem_erase.1 hQ
      exact hwQ P hP Q hQ' hne (Ideal.IsPrime.mem_of_pow_mem ‹_› _ hQP)
    · intro Q hQ hne
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, hQ⟩)]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hwP Q hQ) _)
  refine ⟨θ, fun t => ?_⟩
  obtain ⟨a, haM, ha⟩ := exists_mem_sub_mem_forall M Ps id e (fun P hP => (hfacts P hP).2.2.1) hloc2 hsep t
  exact ⟨a, haM, mem_of_forall_factor p hI _ ha⟩

end Risch.GC.C2
