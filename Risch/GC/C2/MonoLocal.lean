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

end Risch.GC.C2
