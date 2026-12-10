import Risch.AlgC.M4.P5.LinIff
import Risch.AlgC.M4.Top
import Risch.AlgC.M3.CompleteM3

/-!
# ADR 0062 P5-D4–D7, P5-S3: the residue-free run and the partial gate `S₄⁰`

- `antiP` (P5-D4): `v = h + Σₜ cₜ xⁱᵗyʲᵗ` as an `AElt`.
- `residueFreeP` (P5-D5): `.sol cs ↦ integral`, `.incons ↦ notElementary`.
- `S40` (P5-D6, a **partial-gate scope**, not milestone 4's claim) and `integrateM40` (P5-D7).
- `completeOn_M40` (P5-S3): `CompleteOn2 S40 integrateM40`.
-/

open Polynomial Matrix

namespace Risch.AlgC.M4.P5

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P3
  Risch.AlgC.M4.P4
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- The numerator of coordinate `k`: `hₖ + h_d·Σₜ [jₜ = k]·cₜ·xⁱᵗ`. -/
def antiNsP (inp : AlgInput) (cs : List ℚ) (k : ℕ) : PQ :=
  lget (hermP inp.C (gP inp)).h.c k + (hermP inp.C (gP inp)).h.d *
    ((List.range (monP inp.C.n (kP inp)).length).map fun t =>
      if ((monP inp.C.n (kP inp)).getD t (0, 0)).2 = k then
        pC (cs.getD t 0) * pX ^ ((monP inp.C.n (kP inp)).getD t (0, 0)).1 else 0).sum

/-- **P5-D4.** `h + Σₜ cₜ xⁱᵗyʲᵗ` over the power basis. -/
def antiP (inp : AlgInput) (cs : List ℚ) : AElt :=
  ⟨(List.range inp.C.n).map fun k => aeltPoly (antiNsP inp cs k), aeltPoly (hermP inp.C (gP inp)).h.d⟩

/-- **P5-D5.** The residue-free branch on class P. -/
def residueFreeP (inp : AlgInput) : AlgResult2 inp :=
  match linP inp with
  | .sol cs => .integral ⟨antiP inp cs, []⟩
  | .incons _ => .notElementary

/-- **P5-D6. A partial-gate scope** (not milestone 4's claim): milestone 3's scope, or class P residue-free. -/
def S40 (inp : AlgInput) : Prop := Risch.AlgC.M3.S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0 ∧ ResidueFree inp)

/-- **P5-D7.** The partial-gate run: class P residue-free first, else milestone 3's run. -/
def integrateM40 (inp : AlgInput) : AlgResult2 inp :=
  if classPB inp.C && inp.den != 0 && resZeroP inp then residueFreeP inp else Risch.AlgC.M3.integrateM3 inp

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- A solution of the system gives `(Σ cₜ xⁱᵗyʲᵗ)′ = r`. -/
theorem sol_deriv (hC : ClassP inp.C) (hd : inp.den ≠ 0) {cs : List ℚ} (hcs : linP inp = .sol cs) :
    (wsum R fun t => algebraMap ℚ Ck (cs.getD t 0))′ = rL inp R := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  have hspec := Risch.Linear.solve_spec (inp.C.n * linBound (linColsP inp) (linRhsP inp)) (linColsP inp).length
    (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp))
    (linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp))
  rw [← Risch.Linear.solveF_eq] at hspec
  rcases hs : Risch.Linear.solveF (inp.C.n * linBound (linColsP inp) (linRhsP inp)) (linColsP inp).length
    (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp))
    (linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp)) with x | y
  · rw [hs] at hspec
    have hl : linP inp = .sol ((List.finRange (linColsP inp).length).map x) := by simp only [linP, hs]
    rw [hl] at hcs
    cases hcs
    have hc : (fun t : Fin (linColsP inp).length =>
        algebraMap ℚ Ck (((List.finRange (linColsP inp).length).map x).getD t 0)) = (algebraMap ℚ Ck) ∘ x := by
      funext t
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      rfl
    rw [hc]
    have hsys : (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp)).map (algebraMap ℚ Ck) *ᵥ
        ((algebraMap ℚ Ck) ∘ x) =
        fun r => algebraMap ℚ Ck (linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp) r) := by
      funext r; rw [← RingHom.map_mulVec, hspec]
    exact (wsum_iff R hC hd _).2 ((sys_iff inp.C.n (linColsP inp) (linRhsP inp) _).1 hsys)
  · have hl : ∃ lam, linP inp = .incons lam := by
      simp only [linP, hs]
      try exact ⟨_, rfl⟩
    obtain ⟨lam, hlam⟩ := hl
    rw [hlam] at hcs; cases hcs

theorem hd_ne (hC : ClassP inp.C) (hd : inp.den ≠ 0) : (hermP inp.C (gP inp)).h.d ≠ 0 := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  have hh := checkHerm_hermP inp.C hC (gP inp) hd
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
  exact hh.1.1.1.2

/-- **`antiP`'s value:** `h + Σₜ cₜ xⁱᵗyʲᵗ`. -/
theorem eval_antiP (hC : ClassP inp.C) (hd : inp.den ≠ 0) (cs : List ℚ) :
    R.eval 0 (antiP inp cs) = (toGP R hC).eVal (powB inp.C.n) (hermP inp.C (gP inp)).h +
      wsum R (fun t => algebraMap ℚ Ck (cs.getD t 0)) := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  set G := toGP R hC
  set H := (hermP inp.C (gP inp)).h
  set mp := monP inp.C.n (kP inp)
  have hHd : R.vx H.d ≠ 0 := by
    rw [vx_eq_aeval R]
    exact aeval_x_ne R hC ((Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 (tp_ne (hd_ne hC hd)))
  have hS : ∀ k, R.vx (antiNsP inp cs k) = R.vx (lget H.c k) + R.vx H.d *
      ∑ t ∈ Finset.range mp.length, if (mp.getD t (0, 0)).2 = k then
        algebraMap ℚ L (cs.getD t 0) * R.x ^ (mp.getD t (0, 0)).1 else 0 := fun k => by
    rw [antiNsP, vx_eq_vxH, map_add, map_mul, Risch.GC.list_sum_range, map_sum]
    simp only [← vx_eq_vxH]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [vx_eq_vxH, map_mul, map_pow, vxH_pC, vxH_pX]
    · rw [vx_eq_vxH, map_zero]
  have hnum : (antiP inp cs).num.length = inp.C.n := by simp [antiP]
  rw [AlgReal.eval, hnum, show (antiP inp cs).den = aeltPoly H.d from rfl, kx_aeltPoly]
  have hk : ∀ k ∈ Finset.range inp.C.n, R.kx 0 ((antiP inp cs).num.getD k []) * R.y ^ k =
      R.vx (antiNsP inp cs k) * R.y ^ k := fun k hk => by
    rw [show (antiP inp cs).num = (List.range inp.C.n).map fun k => aeltPoly (antiNsP inp cs k) from rfl,
      List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range, kx_aeltPoly]
  rw [Finset.sum_congr rfl hk]
  simp only [hS, add_mul, Finset.sum_add_distrib, add_div]
  congr 1
  · rw [GReal.eVal]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hb : G.bL (powB inp.C.n) k = R.y ^ k := G.bL_powB k (Finset.mem_range.1 hk)
    rw [hb]; rfl
  · simp_rw [mul_assoc (R.vx H.d), ← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ hHd]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    have hmp : ∀ t ∈ Finset.range mp.length, mp.getD t (0, 0) ∈ mp := fun t ht => by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 ht)]; exact List.getElem_mem _
    rw [Finset.sum_congr rfl fun t ht => Finset.sum_ite_eq (Finset.range inp.C.n) (mp.getD t (0, 0)).2
      (fun k => algebraMap ℚ L (cs.getD t 0) * R.x ^ (mp.getD t (0, 0)).1 * R.y ^ k)]
    rw [Finset.sum_congr rfl fun t ht => if_pos (Finset.mem_range.2 (mem_monP.1 (hmp t ht)).1), Finset.sum_range,
      wsum]
    refine Fintype.sum_equiv (finCongr (length_linColsP inp).symm) _ _ fun t => ?_
    rw [List.getD_eq_getElem _ _ t.2, IsScalarTower.algebraMap_apply ℚ Ck L]
    rfl

/-- **The residue-free branch is sound** on class P residue-free inputs. -/
theorem residueFreeP_holds (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrf : ResidueFree inp) :
    (residueFreeP inp).Holds R := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  unfold residueFreeP
  rcases hl : linP inp with cs | lam
  · refine ⟨fun b hb => by simp at hb, ?_, fun b hb => by simp at hb, ?_⟩
    · rw [show (antiP inp cs).den = aeltPoly (hermP inp.C (gP inp)).h.d from rfl, kx_aeltPoly, vx_eq_aeval R]
      exact aeval_x_ne R hC ((Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 (tp_ne (hd_ne hC hd)))
    · rw [List.map_nil, List.sum_nil, add_zero, eval_antiP R hC hd, map_add, sol_deriv R hC hd hl]
      exact gVal_herm R hC hd
  · intro he
    rw [elementary_iff_of_residueFree_P hC Ck L R (hrf Ck L R)] at he
    obtain ⟨cs, hcs⟩ := (linP_iff R hC hd hrf).2 he
    rw [hl] at hcs
    cases hcs

end Real

theorem guard_iff (inp : AlgInput) :
    (classPB inp.C && inp.den != 0 && resZeroP inp) = true ↔ ClassP inp.C ∧ inp.den ≠ 0 ∧ ResidueFree inp := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, classPB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, (resZeroP_iff inp h1 h2).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, (resZeroP_iff inp h1 h2).2 h3⟩

theorem valid_of_classP {inp : AlgInput} (hC : ClassP inp.C) (hd : inp.den ≠ 0) : inp.Valid := by
  refine ⟨?_, irreducible_toPolyK inp.C hC, hd⟩
  simp only [Curve.Valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨by have := hC.1.1; omega, hC.1.2.1⟩

theorem residueFreeP_ne_refused (inp : AlgInput) (why : AlgRefuse) : residueFreeP inp ≠ .refused why := by
  unfold residueFreeP
  cases linP inp <;> simp

/-- **P5-S3 (`completeOn_M40`, signed off 2026-12-10).** The partial gate: `integrateM40` is complete on `S₄⁰`. -/
theorem completeOn_M40 : CompleteOn2 S40 integrateM40 where
  sound inp Ck L _ _ _ _ _ _ _ R := by
    unfold integrateM40
    split_ifs with h
    · obtain ⟨hC, hd, hrf⟩ := (guard_iff inp).1 h
      exact residueFreeP_holds R hC hd hrf
    · exact Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
  total inp hv hS why := by
    unfold integrateM40
    split_ifs with h
    · exact residueFreeP_ne_refused inp why
    · rcases hS with hS | hP
      · exact Risch.AlgC.M3.completeOn_M3.total inp hv hS why
      · exact absurd ((guard_iff inp).2 hP) h
  refused_of_invalid inp hv := by
    unfold integrateM40
    split_ifs with h
    · obtain ⟨hC, hd, -⟩ := (guard_iff inp).1 h
      exact absurd (valid_of_classP hC hd) hv
    · exact Risch.AlgC.M3.completeOn_M3.refused_of_invalid inp hv
  refused_meaning inp why hr := by
    unfold integrateM40 at hr
    split_ifs at hr with h
    · exact absurd hr (residueFreeP_ne_refused inp why)
    · have hm := Risch.AlgC.M3.completeOn_M3.refused_meaning inp why hr
      cases why with
      | outOfScope =>
        rintro (hS | hP)
        · exact hm hS
        · exact h ((guard_iff inp).2 hP)
      | _ => exact hm

end Risch.AlgC.M4.P5
