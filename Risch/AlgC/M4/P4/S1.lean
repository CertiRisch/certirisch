import Risch.AlgC.M4.P4.Bridge

/-!
# ADR 0062 P4-S1 `res_root_P`: every residue is `m` times a root, with `m` named (§2.24.1a)

- **Finite places** (`ord φ(x) ≥ 0`, `α = φ(x)₀`, `β = φ(y)₀`, `m = ord(φ(x) − α)`): the residue of `g dx` is `0`, or
  `V(α) = 0` and it is `m·a(α, β)` with `a(α, β)` a root of `resFinP` (`res_g_fin`, `resFinP_map`).
- **Places over `∞`** (`ord φ(x) = −e`): the residue is `e·ρ(β)` for a root `β` of `topF`, and `ρ(β)` is a root of
  `resInfP` (`res_inf`, `rho_res`, `resInfP_map`).
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3

local notation "tp" => CompPoly.CPolynomial.toPoly

section S1

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- `a(α, β)` for the run's `a = G·t mod V`. -/
noncomputable def aEvalP (inp : AlgInput) (α β : Ck) : Ck :=
  aEval inp.C.n (aCoords inp.C.n (hermP inp.C (gP inp)).r (hermP inp.C (gP inp)).t) α β

/-- `ρ(β)` for the run's `ρ`. -/
noncomputable def rhoEvP (inp : AlgInput) (β : Ck) : Ck := evB β (rhoP inp.C (hermP inp.C (gP inp)).r)

/-- At a root `α` of `V`: `a(α, β) = G(α, β)/V′(α)`. -/
theorem aEvalP_eq (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (α β : Ck)
    (hα : ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval α = 0) :
    aEvalP inp α β = (∑ k ∈ Finset.range inp.C.n, ((tp (lget (hermP inp.C (gP inp)).r.c k)).map
        (algebraMap ℚ Ck)).eval α * β ^ k) /
      ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).derivative.eval α := by
  set hw := hermP inp.C (gP inp)
  have hh := checkHerm_hermP inp.C hC (gP inp) hd
  have hbz : hw.s * hw.r.d + hw.t * CPolynomial.derivative hw.r.d = 1 := by
    simp only [checkHerm, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1.2
  have hVm : (tp hw.r.d).Monic := hermV_monic inp.C hC inp.den hd
  have hb := congrArg (fun p : PQ => ((tp p).map (algebraMap ℚ Ck)).eval α) hbz
  simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_one, CPolynomial.derivative_toPoly,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul, eval_one, hα, mul_zero,
    zero_add, ← derivative_map] at hb
  have hd' : ((tp hw.r.d).map (algebraMap ℚ Ck)).derivative.eval α ≠ 0 := fun h => by rw [h, mul_zero] at hb; exact zero_ne_one hb
  rw [aEvalP, aEval, eq_div_iff hd', Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmod : (tp (lget (aCoords inp.C.n hw.r hw.t) k)).eval₂ (algebraMap ℚ Ck) α =
      ((tp (lget hw.r.c k)).map (algebraMap ℚ Ck)).eval α * ((tp hw.t).map (algebraMap ℚ Ck)).eval α := by
    rw [aCoords, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hk),
      Option.map_some, Option.getD_some, Risch.GC.toPoly_mod_monic hVm, Polynomial.mod_def, hVm.leadingCoeff, inv_one,
      Polynomial.C_1, mul_one, CPolynomial.toPoly_mul, ← eval_map]
    conv_rhs => rw [← eval_mul, ← Polynomial.map_mul,
      ← Polynomial.modByMonic_add_div (tp (lget hw.r.c k) * tp hw.t) (tp hw.r.d)]
    rw [Polynomial.map_add, eval_add, Polynomial.map_mul, eval_mul, hα, zero_mul, add_zero]
  rw [hmod]
  linear_combination ((tp (lget hw.r.c k)).map (algebraMap ℚ Ck)).eval α * β ^ k * hb

theorem aEvalP_root (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (α β : Ck)
    (hα : ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval α = 0)
    (hβ : ((FCk Ck inp.C).map (evalRingHom α)).IsRoot β) : cval (aEvalP inp α β) (resFinP inp) = 0 := by
  have hVm : (tp (hermP inp.C (gP inp)).r.d).Monic := hermV_monic inp.C hC inp.den hd
  rw [cval, ← eval_map, resFinP_map inp hC hd, pFin, eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨α, (mem_roots (hVm.map _).ne_zero).2 hα,
    rfl⟩, ?_⟩)
  rw [eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨β,
    (mem_roots ((FCk_monic Ck inp.C).map _).ne_zero).2 hβ, rfl⟩, ?_⟩)
  rw [eval_sub, eval_X, eval_C, aEvalP, sub_self]

theorem rhoEvP_root (hC : ClassP inp.C) (β : Ck) (hβ : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β) :
    cval (rhoEvP inp β) (resInfP inp) = 0 := by
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hTm : (topF inp.C.n inp.C.toPoly).Monic := Risch.AlgC.M4.PB.toPoly_topB inp.C hv ▸ topB_monic inp.C hv
  rw [cval, ← eval_map, resInfP_map inp hC, eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨β,
    (mem_roots (hTm.map _).ne_zero).2 hβ, rfl⟩, ?_⟩)
  rw [eval_sub, eval_X, eval_C, rhoEvP, evB, sub_self]

/-- **P4-S1 (signed off 2026-12-10, §2.24.2 with §2.24.1a).** In every realization, at every `DPlace`:
- a finite place (`ord φ(x) ≥ 0`): with `α = φ(x)₀`, `β = φ(y)₀` and `m = ord(φ(x) − α)` (so `1 ≤ m`), the residue of
  `g dx` is `0`, or `V(α) = 0`, it is `m·a(α, β)`, and `a(α, β)` is a root of `resFinP`;
- a place over `∞` (`ord φ(x) = −e`, `e > 0`): there is a root `β` of `topF` with residue `e·ρ(β)`, a root of `resInfP`. -/
theorem res_root_P (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ((0 : WithTop ℤ) ≤ (p.φ R.x).orderTop →
      ∃ m : ℤ, 1 ≤ m ∧ (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (m : WithTop ℤ) ∧
        (p.res R.gVal = 0 ∨
          (((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) = 0 ∧
            p.res R.gVal = (m : Ck) * aEvalP inp ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) ∧
            cval (aEvalP inp ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0)) (resFinP inp) = 0))) ∧
    (∀ e : ℤ, 0 < e → (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ) →
      ∃ β : Ck, ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β ∧
        p.res R.gVal = (e : Ck) * rhoEvP inp β ∧ cval (rhoEvP inp β) (resInfP inp) = 0) := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  refine ⟨fun hx => ?_, fun e he hx => ?_⟩
  · rcases DPlace.cases R p with ⟨-, m, hm, hse⟩ | ⟨e, he, hx'⟩
    · refine ⟨m, hm, hse, ?_⟩
      rw [res_g_fin R hC hd p hx hm hse]
      split_ifs with hα
      · right
        refine ⟨hα, ?_, aEvalP_root hC hd _ _ hα (y_reg_P R p hx).2⟩
        rw [aEvalP_eq hC hd _ _ hα, mul_div_assoc]
      · left; rfl
    · exfalso
      rw [hx'] at hx
      have : (0 : ℤ) ≤ -e := by exact_mod_cast hx
      omega
  · obtain ⟨β, hβ, -, -, p₀, hp₀x, hp₀y, hres⟩ := res_inf R hC p he hx
    refine ⟨β, hβ, ?_, rhoEvP_root hC β hβ⟩
    rw [hres, rho_res R hC hd p₀ hp₀x, hp₀y]; rfl

/-- **P4-S1′ (the shape of `res_root3`).** Every residue of `g dx` is `m·z` with `1 ≤ m` and `z` zero or a root of one of
the two polynomials. -/
theorem res_root_P' (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ∃ (m : ℤ) (z : Ck), 1 ≤ m ∧ p.res R.gVal = (m : Ck) * z ∧
      (z = 0 ∨ cval z (resFinP inp) = 0 ∨ cval z (resInfP inp) = 0) := by
  obtain ⟨hfin, hinf⟩ := res_root_P hC hd R p
  rcases DPlace.cases R p with ⟨hx, -⟩ | ⟨e, he, hx⟩
  · obtain ⟨m, hm, -, h | ⟨-, hr, hroot⟩⟩ := hfin hx
    · exact ⟨1, 0, le_rfl, by rw [h, mul_zero], Or.inl rfl⟩
    · exact ⟨m, _, hm, hr, Or.inr (Or.inl hroot)⟩
  · obtain ⟨β, -, hr, hroot⟩ := hinf e he hx
    exact ⟨e, _, by omega, hr, Or.inr (Or.inr hroot)⟩

end S1

end Risch.AlgC.M4.P4
