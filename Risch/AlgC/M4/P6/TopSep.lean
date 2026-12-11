import Risch.AlgC.M4.C2

/-!
# ADR 0062 P6 (§2.27.9, the lead's point 1): `F̄_n(1, ·)` separable mod `p` holds at all large service primes

The new prime condition for `ordRedP` (`e = 1` at infinity mod `p`). It is **not** implied by C2's conclusion:
`SmoothProjP` of the reduction allows a double root of `F̄_n(1, ·)` where `F̄_{n−1}(1, ·) ≠ 0` (a smooth point
tangent to the line at infinity). C2's signed text is unchanged; this companion holds past its own bound, and the
prime search takes the larger bound.
- `topF_sep_red`: `u·F_n + v·F_n′ = 1` over `K` with `σ`-integral data reduces to a Bézout identity over the residue
  field (as C2's `smooth_inf_red`, without `F_{n−1}`), so the reduction is separable;
- `primeSearch_topSep`: for class P (`F_n(1, ·)` separable over `K`), this holds at `find B 1` for every large `B`.
-/

open Polynomial Risch.GC Risch.GC.K Risch.AlgC.M4

namespace Risch.AlgC.M4.P6

section Red

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (σ : K →+* ℚ_[p])

open Valued

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

/-- **The Bézout identity for `F_n(1, ·)` reduces**: the reduction of `F_n(1, ·)` is separable. -/
theorem topF_sep_red (n : ℕ) (F : K[X][X]) (u v : K[X])
    (h : u * topF n F + v * derivative (topF n F) = 1)
    (hT : IntB σ ((topF n F).map C)) (hu : IntB σ (u.map C)) (hv : IntB σ (v.map C)) :
    (topF n (redBivσ σ F)).Separable := by
  set Tb := (topF n F).map C
  set Q := liftB σ (u.map C) * liftB σ Tb + liftB σ (v.map C) * derivative (liftB σ Tb)
  have e2 : (derivative (liftB σ Tb)).map (mapRingHom ι) =
      (derivative Tb).map (mapRingHom (Risch.G5.K.embσ σ)) := by
    rw [← derivative_map, liftB_map σ _ hT, derivative_map]
  have h' : (u.map C) * Tb + (v.map C) * derivative Tb = 1 := by
    simp only [Tb]
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, h, Polynomial.map_one]
  have hQ : Q = 1 := by
    apply liftB_inj
    rw [Polynomial.map_one, ← Polynomial.map_one (mapRingHom (Risch.G5.K.embσ σ)), ← h']
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, liftB_map σ _ hT, liftB_map σ _ hu, liftB_map σ _ hv, e2]
  have hR := congrArg (Polynomial.map (mapRingHom Risch.JacK.resK)) hQ
  simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, ← derivative_map, ← redBivσ_eq, Tb,
    redBivσ_topF] at hR
  -- evaluate the coefficients at `x = 0`
  have hE := congrArg (Polynomial.map (evalRingHom (0 : ResidueField 𝕂))) hR
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, ← derivative_map,
    Polynomial.map_map] at hE
  have hid : (evalRingHom (0 : ResidueField 𝕂)).comp (C : ResidueField 𝕂 →+* (ResidueField 𝕂)[X]) = RingHom.id _ := by
    ext; simp
  rw [hid, Polynomial.map_id] at hE
  exact ⟨_, _, hE⟩

end Red

section Assembly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **The companion of C2**: for `F_n(1, ·)` separable over `K` (class P's H2), the reduction of `F_n(1, ·)` at
`find B 1` is separable for every large `B`. -/
theorem primeSearch_topSep (S : Risch.GC.K.DegOnePrimeSystem K) (C : Curve K)
    (hT : (topF C.n C.toPoly).Separable) :
    ∃ B₀, ∀ B, B₀ ≤ B →
      letI : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
      ∀ σ : K →+* ℚ_[(S.find B 1).p], (S.find B 1).Realizes σ → (topF C.n (redBivσ σ C.toPoly)).Separable := by
  classical
  obtain ⟨u, v, huv⟩ := hT
  set L : List K := coeffListB ((topF C.n C.toPoly).map Polynomial.C) ++ coeffListB (u.map Polynomial.C) ++
    coeffListB (v.map Polynomial.C)
  obtain ⟨B₁, hB₁⟩ := Risch.G5.K.cofinite_listK S 1 L
  refine ⟨B₁, fun B hB => ?_⟩
  have : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
  intro σ hR
  have hL := hB₁ B hB
  have h0 := Risch.G5.K.isInt_zero_res_zeroσ (S.find B 1) hR
  have hInt : ∀ x ∈ L, (S.find B 1).isInt x = true := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact h0.1
    · exact (hL x hx hx0).1
  have hIB : ∀ P : K[X][X], (∀ x ∈ coeffListB P, x ∈ L) → IntB σ P := fun P hP =>
    intB_of_list _ σ hR P fun x hx _ => hInt x (hP x hx)
  exact topF_sep_red σ C.n C.toPoly u v huv (hIB _ (by intro x hx; simp [L, hx]))
    (hIB _ (by intro x hx; simp [L, hx])) (hIB _ (by intro x hx; simp [L, hx]))

end Assembly

end Risch.AlgC.M4.P6
