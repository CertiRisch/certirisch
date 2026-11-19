import Risch.G5.RedDS2

/-!
# G5c milestone 2 (C2g): the points over a place; D-S3d

* `overPl_inl_eq`: a point over a finite place `v` has `v` as its evaluation kernel.
* `overPl_finite` (re-review L-2): the points over any place form a finite set (the `x`-values are
  roots of a nonzero element of `v ∩ ℚ[x]`).
* `overPl_atMostOne`: a point lies over at most one place.
* `redDiv_single` (D-S3d, signed off, statement verbatim): `red(A) = Ā` for a place over a
  `ℚ`-point with `p`-integral `x`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p


section Helpers

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma overPl_inl_iff {f : PQ} (v : HeightOneSpectrum (OC C)) (ξ η : PadicAlgCl p) :
    OverPl (p := p) C f (.inl v) (some (ξ, η)) ↔
      (η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ ∧
        ∀ (z : FF C) (b : Fin C.n → ℚ[X]), InR C z b → Place.val C (.inl v) z < 1 →
          (∑ k : Fin C.n, (toKK (p := p) (b k)).eval ξ * η ^ (k : ℕ)) = 0) := Iff.rfl

/-- The coordinates of `y`. -/
noncomputable def yB (n : ℕ) : Fin n → ℚ[X] := fun k => if (k : ℕ) = 1 then 1 else 0

lemma inR_y (hn : 2 ≤ C.n) : InR C (yF C) (yB C.n) := by
  unfold InR
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [yB]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
    simp [yB, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inR_sub {z₁ z₂ : FF C} {b₁ b₂ : Fin C.n → ℚ[X]} (h₁ : InR C z₁ b₁) (h₂ : InR C z₂ b₂) :
    InR C (z₁ - z₂) (b₁ - b₂) := by
  unfold InR at *
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply, map_sub, sub_mul]

lemma evK_sub {n : ℕ} (b₁ b₂ : Fin n → ℚ[X]) (ξ η : PadicAlgCl p) :
    evK (p := p) (b₁ - b₂) ξ η = evK (p := p) b₁ ξ η - evK (p := p) b₂ ξ η := by
  unfold evK toKK
  simp only [Pi.sub_apply, Polynomial.map_sub, eval_sub, sub_mul, Finset.sum_sub_distrib]

lemma evK_yB {n : ℕ} (hn : 2 ≤ n) (ξ η : PadicAlgCl p) : evK (p := p) (yB n) ξ η = η := by
  rw [evK, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [yB, toKK]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
    simp [yB, this, toKK]
  · intro h; exact absurd (Finset.mem_univ _) h

end Helpers

section Points

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

lemma overPl_inl_eq (v : HeightOneSpectrum (OC C)) (ξ η : PadicAlgCl p)
    (hP : OverPl (p := p) C f (.inl v) (some (ξ, η)))
    (hon : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := ((overPl_inl_iff C v ξ η).1 hP).1) :
    v.asIdeal = evIdeal C hf gw hgw ξ η hon :=
  v.isMaximal.eq_of_le (evIdeal_ne_top C hf gw hgw ξ η hon) (le_evIdeal C hf gw hgw ξ η hon v hP)

include hf gw hgw in
/-- **The points over any place are finitely many** (re-review L-2). -/
theorem overPl_finite (v : Place C) : {P : PtK 𝕂 | OverPl (p := p) C f v P}.Finite := by
  classical
  rcases v with v | w
  · have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
    -- a nonzero element of `v ∩ ℚ[x]`
    obtain ⟨u, huv, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨q, hqv, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.under_ne_bot_of_integral_mem hu0 huv (integralClosure.isIntegral u))
    have hqK : toKK (p := p) q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hq0
    set F := toKK (p := p) (CPolynomial.toPoly f)
    refine (Finset.finite_toSet (ptsOver C.n F (toKK (p := p) q).roots.toFinset)).subset ?_
    rintro (_ | ⟨ξ, η⟩) hP
    · exact absurd hP (by simp [OverPl])
    · have hon := ((overPl_inl_iff C v ξ η).1 hP).1
      have hev := (mem_evIdeal C hf gw hgw ξ η hon _).1
        ((overPl_inl_eq C hf gw hgw v ξ η hP hon) ▸ (show algebraMap ℚ[X] (OC C) q ∈ v.asIdeal from hqv))
      rw [coOC_poly, evK_polyB (p := p) hn] at hev
      exact mem_ptsOver C.n hn F _ ξ η (Multiset.mem_toFinset.2 ((mem_roots hqK).2 hev)) hon
  · refine (Set.finite_singleton (none : PtK 𝕂)).subset ?_
    rintro (_ | ⟨ξ, η⟩) hP
    · rfl
    · exact absurd hP (by simp [OverPl])

include hf gw hgw in
/-- **A point lies over at most one place.** -/
theorem overPl_atMostOne (hgcd : Nat.gcd C.n f.natDegree = 1) (v₁ v₂ : Place C) (P : PtK 𝕂)
    (h₁ : OverPl (p := p) C f v₁ P) (h₂ : OverPl (p := p) C f v₂ P) : v₁ = v₂ := by
  cases P with
  | none =>
    rcases v₁ with v₁ | w₁
    · exact (show False from h₁).elim
    rcases v₂ with v₂ | w₂
    · exact (show False from h₂).elim
    rw [infPlace_unique C f hf hgcd gw hgw w₁ w₂]
  | some pt =>
    obtain ⟨ξ, η⟩ := pt
    rcases v₁ with v₁ | w₁
    swap
    · exact (show False from h₁).elim
    rcases v₂ with v₂ | w₂
    swap
    · exact (show False from h₂).elim
    congr 1
    apply HeightOneSpectrum.ext
    rw [overPl_inl_eq C hf gw hgw v₁ ξ η h₁, overPl_inl_eq C hf gw hgw v₂ ξ η h₂]

end Points

/-- **D-S3d.** `red(A) = Ā` for a place `A` over a `ℚ`-point with `p`-integral `x` (`A` is then
rational: one point over it). A non-integral `x_A` reduces to `∞` (`redPt_big`): choosing `p` with
`x_A` `p`-integral is the consumer's (C5's) obligation (review L-3). -/
theorem redDiv_single (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (A : Place C) (xA yA : ℚ)
    (hA : OverPl (p := p) C f A (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)))
    (hx : pInt p xA = true) :
    redDiv (p := p) C f (Finsupp.single A 1) =
      Finsupp.single (some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA), Risch.JacK.rd (algebraMap ℚ 𝕂 yA))) 1 := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  rcases A with v | w
  swap
  · exact absurd hA (by simp [OverPl])
  set x₀ := algebraMap ℚ 𝕂 xA
  set y₀ := algebraMap ℚ 𝕂 yA
  -- the coordinates of `y − y_A`
  set cy : Fin C.n → ℚ[X] := yB C.n - polyB C.n (Polynomial.C yA)
  have hcy : InR C (yF C - algebraMap ℚ[X] (FF C) (Polynomial.C yA)) cy :=
    inR_sub C (inR_y C hn) (inR_polyB C _)
  have hevy : ∀ ξ' η' : 𝕂, evK (p := p) cy ξ' η' = η' - y₀ := by
    intro ξ' η'
    rw [evK_sub, evK_yB hn, evK_polyB (p := p) (by omega)]
    simp [toKK, y₀]
  -- every point over `v` is `(x_A, y_A)`
  have hpts : {P : PtK 𝕂 | OverPl (p := p) C f (.inl v) P} = {some (x₀, y₀)} := by
    ext P
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hP
      rcases P with _ | ⟨ξ, η⟩
      · exact absurd hP (by simp [OverPl])
      have hv₀ := overPl_inl_eq C hf gw hgw v x₀ y₀ hA
      have hv := overPl_inl_eq C hf gw hgw v ξ η hP
      -- `x − x_A ∈ v`
      have hxv : algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
        rw [hv₀, mem_evIdeal, coOC_poly, evK_polyB (p := p) (by omega)]
        simp [toKK, x₀]
      rw [hv, mem_evIdeal, coOC_poly, evK_polyB (p := p) (by omega)] at hxv
      have hξ : ξ = x₀ := by
        have : ξ - x₀ = 0 := by simpa [toKK, x₀] using hxv
        exact sub_eq_zero.1 this
      -- `y − y_A ∈ v`
      set yv : OC C := ⟨_, mem_OC_of_inR C hcy⟩
      have hco : coOC C hf gw hgw yv = cy := inR_unique C hf (coOC_spec C hf gw hgw yv) hcy
      have hyv : yv ∈ v.asIdeal := by
        rw [hv₀, mem_evIdeal, hco, hevy, sub_self]
      rw [hv, mem_evIdeal, hco, hevy] at hyv
      rw [hξ, sub_eq_zero.1 hyv]
    · rintro rfl; exact hA
  have hfin : {P : PtK 𝕂 | OverPl (p := p) C f (.inl v) P}.Finite := by rw [hpts]; exact Set.finite_singleton _
  have hx1 : ‖x₀‖ ≤ 1 := by
    rw [show x₀ = algebraMap ℚ_[p] 𝕂 ((xA : ℚ) : ℚ_[p]) by simp [x₀], norm_algebraMap']
    exact norm_rat_le_one_of_pInt xA hx
  rw [redDiv, Finsupp.sum_single_index (by rw [zero_smul]), one_smul, ptsRed, dif_pos hfin]
  have : hfin.toFinset = {some (x₀, y₀)} := by
    ext P; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]; rw [hpts]; rfl
  rw [this, Finset.sum_singleton, redPt, if_pos hx1]

end Risch.G5
