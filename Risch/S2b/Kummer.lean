import Risch.S2b.Amalg
import Mathlib.Algebra.Field.GeomSum

/-!
# ADR 0051 S2b-R: C-S5 (`kummer_elem_iff`), the Kummer descent

**C-S5** (signed text, v3.4, moved verbatim). With `X^p − β` irreducible over `F₀` and `α^p = β`,
`α′ = 0` in a finite differential extension `F`: `Σ αⁱ·fᵢ` has an elementary integral over `F` (new
constants allowed) iff every `fᵢ` has one over `F₀`. No hypothesis on the constants.

* `⇐`: each `fᵢ` is carried to `F` (`anyConstants_map`), multiplied by the constant `αⁱ` and summed
  (`anyConstants_sum`; amalgamation, `Risch/S2b/Amalg.lean`).
* `⇒`: descend from `F` to `A = F₀[X]/(X^p − β)` (`F` is finite over `A`); in the splitting field `N`
  of `X^p − β` take two roots `r₀ ≠ r₁` and `ζ = r₁/r₀` (a primitive `p`-th root of unity); the
  conjugates `τ_k : A → N`, `root ↦ ζᵏ·r₀`, are differential (`Differential.algHom_deriv'`), so each
  `τ_k(f)` has an elementary integral over `N`; `Σ_k ζ^{k(p−j)}·τ_k(f) = p·r₀ʲ·fⱼ` (geometric sums);
  divide by the constant `p·r₀ʲ` and descend from `N` to `F₀`.
-/

namespace Risch.S2b

open Risch Polynomial
open scoped Differential

/-- A nonzero element with a constant power is a constant (characteristic 0). -/
theorem deriv_eq_zero_of_pow {N : Type*} [Field N] [CharZero N] [Differential N] {x : N} {n : ℕ}
    (hn : 0 < n) (hx : x ≠ 0) (h : (x ^ n)′ = 0) : x′ = 0 := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (Nat.cast_ne_zero.mpr hn.ne')
  · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)

/-- The inverse of a constant is a constant. -/
theorem deriv_inv_eq_zero {N : Type*} [Field N] [Differential N] {x : N} (h : x′ = 0) :
    (x⁻¹)′ = 0 := by
  rw [Derivation.leibniz_inv, h, smul_zero]

/-- **The geometric sums** of a primitive `p`-th root of unity, `p` prime: `Σ_{k<p} (ζᵐ)ᵏ` is `p` if
`m = p` and `0` if `0 < m < 2p`, `m ≠ p`. -/
theorem geom_sum_root {N : Type*} [Field N] {p : ℕ} (hp : p.Prime) {ζ : N} (hζ : ζ ^ p = 1)
    (hζ1 : ζ ≠ 1) {m : ℕ} (hm0 : 0 < m) (hm : m < 2 * p) :
    ∑ k ∈ Finset.range p, (ζ ^ m) ^ k = if m = p then (p : N) else 0 := by
  split_ifs with hmp
  · subst hmp
    simp [hζ]
  · have : Fact p.Prime := ⟨hp⟩
    have hord : orderOf ζ = p := orderOf_eq_prime hζ hζ1
    have hne : ζ ^ m ≠ 1 := by
      intro h
      rw [← orderOf_dvd_iff_pow_eq_one, hord] at h
      obtain ⟨c, rfl⟩ := h
      have hc1 : c < 2 := by
        by_contra hc; push Not at hc
        have := Nat.mul_le_mul_left p hc; omega
      interval_cases c <;> simp_all
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ, one_pow, sub_self, zero_div]

/-- **The descent at `A = F₀[X]/(X^p − β)`** (the `⇒` direction of C-S5 at the generic root). -/
theorem kummer_descend_adjoin {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀] (p : ℕ)
    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)
    [Fact (Irreducible (X ^ p - C β))] [Fact (X ^ p - C β).Monic] (fs : Fin p → F₀)
    (h : HasElementaryIntegralAnyConstants (AdjoinRoot (X ^ p - C β))
      (∑ i : Fin p, AdjoinRoot.root (X ^ p - C β) ^ (i : ℕ) *
        algebraMap F₀ (AdjoinRoot (X ^ p - C β)) (fs i))) (j : Fin p) :
    HasElementaryIntegralAnyConstants F₀ (fs j) := by
  classical
  set q : F₀[X] := X ^ p - C β with hqdef
  have hp0 : 0 < p := hp.pos
  have hβ0 : β ≠ 0 := fun h0 => hirr 0 (by rw [zero_pow hp.ne_zero, h0])
  have hq : Irreducible q := Fact.out
  have : Fact (Irreducible q) := ⟨hq⟩
  have : FiniteDimensional F₀ (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have : CharZero (AdjoinRoot q) :=
    charZero_of_injective_algebraMap (algebraMap F₀ (AdjoinRoot q)).injective
  -- the splitting field, with Mathlib's derivation
  let N := q.SplittingField
  let _ : Differential N := Differential.differentialFiniteDimensional F₀ N
  have : DifferentialAlgebra F₀ N := Differential.differentialAlgebraFiniteDimensional
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap F₀ N).injective
  -- two distinct roots
  have hcard : Fintype.card (q.rootSet N) = p := by
    rw [card_rootSet_eq_natDegree hq.separable (SplittingField.splits q), hqdef,
      natDegree_X_pow_sub_C]
  obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, hne⟩ := Fintype.exists_pair_of_one_lt_card
    (by rw [hcard]; exact hp.one_lt)
  have hroot : ∀ r ∈ q.rootSet N, r ^ p = algebraMap F₀ N β := fun r hr => by
    have h1 : aeval r (X ^ p - C β) = 0 := ((mem_rootSet).mp hr).2
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h1
    exact h1
  have hr₀p := hroot r₀ hr₀
  have hr₁p := hroot r₁ hr₁
  have hr₀0 : r₀ ≠ 0 := fun h0 => hβ0 ((algebraMap F₀ N).injective (by
    rw [← hr₀p, h0, zero_pow hp.ne_zero, map_zero]))
  set ζ := r₁ / r₀ with hζdef
  have hζp : ζ ^ p = 1 := by
    rw [hζdef, div_pow, hr₀p, hr₁p, div_self ((map_ne_zero (algebraMap F₀ N)).mpr hβ0)]
  have hζ1 : ζ ≠ 1 := fun h1 => hne (Subtype.ext (by
    rw [hζdef, div_eq_one_iff_eq hr₀0] at h1; exact h1.symm))
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne_zero] at hζp; exact zero_ne_one hζp
  -- constants
  have hr₀d : r₀′ = 0 := deriv_eq_zero_of_pow hp0 hr₀0 (by
    rw [hr₀p, DifferentialAlgebra.deriv_algebraMap, hβ, map_zero])
  have hζd : ζ′ = 0 := deriv_eq_zero_of_pow hp0 hζ0 (by rw [hζp, Derivation.map_one_eq_zero])
  -- the conjugates
  have hτroot : ∀ k : ℕ, eval₂ (↑(Algebra.ofId F₀ N)) (ζ ^ k * r₀) q = 0 := fun k => by
    show eval₂ (↑(Algebra.ofId F₀ N)) (ζ ^ k * r₀) (X ^ p - C β) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← pow_mul, mul_comm k p, pow_mul, hζp,
      one_pow, one_mul, hr₀p]
    exact sub_self _
  let τ : ℕ → AdjoinRoot q →ₐ[F₀] N := fun k =>
    AdjoinRoot.liftAlgHom q (Algebra.ofId F₀ N) (ζ ^ k * r₀) (hτroot k)
  have hτd : ∀ k x, τ k x′ = (τ k x)′ := fun k x =>
    Differential.algHom_deriv' (τ k) (τ k).toRingHom.injective x
  have hτf : ∀ k : ℕ, τ k (∑ i : Fin p, AdjoinRoot.root q ^ (i : ℕ) *
      algebraMap F₀ (AdjoinRoot q) (fs i)) =
      ∑ i : Fin p, (ζ ^ k * r₀) ^ (i : ℕ) * algebraMap F₀ N (fs i) := fun k => by
    simp only [map_sum, map_mul, map_pow, AlgHom.commutes]
    rw [show τ k (AdjoinRoot.root q) = ζ ^ k * r₀ from AdjoinRoot.liftAlgHom_root _ _ _ _]
  have hN : ∀ k : ℕ, HasElementaryIntegralAnyConstants N
      (∑ i : Fin p, (ζ ^ k * r₀) ^ (i : ℕ) * algebraMap F₀ N (fs i)) := fun k => by
    have := anyConstants_map (τ k).toRingHom (hτd k) h
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hτf] at this
  -- the combination
  have hcomb : ∑ k ∈ Finset.range p, ζ ^ (k * (p - j)) *
      ∑ i : Fin p, (ζ ^ k * r₀) ^ (i : ℕ) * algebraMap F₀ N (fs i) =
      ((p : N) * r₀ ^ (j : ℕ)) * algebraMap F₀ N (fs j) := by
    rw [Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _), Finset.sum_comm]
    have hi : ∀ i : Fin p, ∑ k ∈ Finset.range p, ζ ^ (k * (p - j)) *
        ((ζ ^ k * r₀) ^ (i : ℕ) * algebraMap F₀ N (fs i)) =
        (r₀ ^ (i : ℕ) * algebraMap F₀ N (fs i)) *
          ∑ k ∈ Finset.range p, (ζ ^ (p - j + i)) ^ k := fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have : ζ ^ (k * (p - j)) * ζ ^ (k * i) = ζ ^ ((p - j + i) * k) := by
        rw [← pow_add]; ring_nf
      rw [← this]; ring
    simp_rw [hi]
    rw [Finset.sum_eq_single j]
    · rw [geom_sum_root hp hζp hζ1 (by omega) (by omega)]
      split_ifs with h
      · ring
      · omega
    · intro i _ hij
      rw [geom_sum_root hp hζp hζ1 (by omega) (by omega)]
      split_ifs with h
      · exact absurd (Fin.ext (by omega)) hij
      · rw [mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcN : HasElementaryIntegralAnyConstants N
      (((p : N) * r₀ ^ (j : ℕ)) * algebraMap F₀ N (fs j)) := by
    rw [← hcomb]
    refine anyConstants_sum _ _ fun k _ => anyConstants_const_mul ?_ (hN k)
    rw [Derivation.leibniz_pow, hζd, smul_zero, smul_zero]
  have hc0 : ((p : N) * r₀ ^ (j : ℕ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (pow_ne_zero _ hr₀0)
  have hcd : ((p : N) * r₀ ^ (j : ℕ))′ = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, hr₀d, Risch.deriv_natCast]
    simp
  have hfN : HasElementaryIntegralAnyConstants N (algebraMap F₀ N (fs j)) := by
    have := anyConstants_const_mul (deriv_inv_eq_zero hcd) hcN
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  obtain ⟨TN⟩ := nonempty_tower_of_finite F₀ N
  exact anyConstants_descend TN hfN

/-- **C-S5 (v2, H-3; the spike's W-2). The Kummer descent:** with `X^p − β` irreducible
(`irrCheck`, `X_pow_sub_C_irreducible_of_prime`) and `f = Σ αⁱ fᵢ` over a differential field `F₀`
with `α^p = β`, `α′ = 0`: `f` has an elementary integral (new constants allowed) iff every `fᵢ`
does. Its call site needs `F₀ ∌ σ_j` as a differential subfield: C-D16 (v3, N-1). -/
theorem kummer_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀] (p : ℕ)
    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (α : F) (hα : α ^ p = algebraMap F₀ F β) (hα' : α′ = 0)
    (fs : Fin p → F₀) :
    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔
      ∀ i, HasElementaryIntegralAnyConstants F₀ (fs i) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap F₀ F).injective
  constructor
  · intro h j
    have hq : Irreducible (X ^ p - C β) := X_pow_sub_C_irreducible_of_prime hp hirr
    have : Fact (Irreducible (X ^ p - C β)) := ⟨hq⟩
    have : Fact (X ^ p - C β).Monic := ⟨monic_X_pow_sub_C β hp.ne_zero⟩
    have : FiniteDimensional F₀ (AdjoinRoot (X ^ p - C β)) :=
      (AdjoinRoot.powerBasis hq.ne_zero).finite
    have : CharZero (AdjoinRoot (X ^ p - C β)) :=
      charZero_of_injective_algebraMap (algebraMap F₀ (AdjoinRoot (X ^ p - C β))).injective
    have hαroot : eval₂ (↑(Algebra.ofId F₀ F)) α (X ^ p - C β) = 0 := by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hα]
      exact sub_self _
    let ι : AdjoinRoot (X ^ p - C β) →ₐ[F₀] F :=
      AdjoinRoot.liftAlgHom _ (Algebra.ofId F₀ F) α hαroot
    have hιd : ∀ x, ι x′ = (ι x)′ := fun x =>
      Differential.algHom_deriv' ι ι.toRingHom.injective x
    let _ : Algebra (AdjoinRoot (X ^ p - C β)) F := ι.toRingHom.toAlgebra
    have : IsScalarTower F₀ (AdjoinRoot (X ^ p - C β)) F :=
      IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
    have : DifferentialAlgebra (AdjoinRoot (X ^ p - C β)) F := ⟨fun x => (hιd x).symm⟩
    have : FiniteDimensional (AdjoinRoot (X ^ p - C β)) F :=
      Module.Finite.of_restrictScalars_finite F₀ _ F
    obtain ⟨TF⟩ := nonempty_tower_of_finite (AdjoinRoot (X ^ p - C β)) F
    have hfA : algebraMap (AdjoinRoot (X ^ p - C β)) F
        (∑ i : Fin p, AdjoinRoot.root (X ^ p - C β) ^ (i : ℕ) *
          algebraMap F₀ (AdjoinRoot (X ^ p - C β)) (fs i)) =
        ∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i) := by
      change ι _ = _
      simp only [map_sum, map_mul, map_pow, AlgHom.commutes]
      rw [show ι (AdjoinRoot.root (X ^ p - C β)) = α from AdjoinRoot.liftAlgHom_root _ _ _ _]
    exact kummer_descend_adjoin p hp β hβ hirr fs (anyConstants_descend TF (by rw [hfA]; exact h)) j
  · intro h
    refine anyConstants_sum _ _ fun i _ => anyConstants_const_mul ?_
      (anyConstants_map (algebraMap F₀ F) (fun x => (DifferentialAlgebra.deriv_algebraMap x).symm)
        (h i))
    rw [Derivation.leibniz_pow, hα', smul_zero, smul_zero]

end Risch.S2b
