import Risch.AlgC.M4.P5.Lin

/-!
# ADR 0062 P5-S2: the residue-free system decides

- `deriv_wsum`: `E·V·(Σₜ cₜ xⁱᵗyʲᵗ)′ = Σₗ (Σₜ cₜ colₜₗ)(x)·yˡ`.
- `wsum_iff`: `(Σₜ cₜ xⁱᵗyʲᵗ)′ = r ⟺` the coordinate identities over `Ck`.
- `linP_iff` (P5-S2): `(∃ cs, linP inp = .sol cs) ↔ ∃ w, w′ = g`.
-/

open Polynomial Matrix

namespace Risch.AlgC.M4.P5

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

theorem list_sum_map_fin {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ t : Fin l.length, f l[t] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := l.length) (fun t => f (a :: l)[t])).symm

theorem lget_map_range (n : ℕ) (f : ℕ → PQ) {l : ℕ} (hl : l < n) : lget ((List.range n).map f) l = f l := by
  rw [lget, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range]

theorem length_linColsP (inp : AlgInput) : (linColsP inp).length = (monP inp.C.n (kP inp)).length := by
  unfold linColsP; exact List.length_map _

/-- The monomial of column `t`. -/
def prP (inp : AlgInput) (t : Fin (linColsP inp).length) : ℕ × ℕ :=
  (monP inp.C.n (kP inp))[t.1]'(by rw [← length_linColsP]; exact t.2)

theorem getD_linColsP (inp : AlgInput) (t : Fin (linColsP inp).length) :
    (linColsP inp).getD t [] = colP inp.C.n (hermP inp.C (gP inp)).r.d (derivP inp.C) (prP inp t) := by
  rw [List.getD_eq_getElem _ _ t.2]
  simp [linColsP, prP]

theorem prP_lt (inp : AlgInput) (t : Fin (linColsP inp).length) : (prP inp t).2 < inp.C.n :=
  (mem_monP.1 (List.getElem_mem _)).1

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- `Σₜ cₜ xⁱᵗyʲᵗ`. -/
noncomputable def wsum (c : Fin (linColsP inp).length → Ck) : L :=
  ∑ t, algebraMap Ck L (c t) * R.x ^ (prP inp t).1 * R.y ^ (prP inp t).2

theorem deriv_wsum (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (c : Fin (linColsP inp).length → Ck) :
    R.vx (derivP inp.C).E * R.vx (hermP inp.C (gP inp)).r.d * (wsum R c)′ =
      ∑ l ∈ Finset.range inp.C.n, aeval R.x (∑ t, Polynomial.C (c t) *
        (tp (lget ((linColsP inp).getD t []) l)).map (algebraMap ℚ Ck)) * R.y ^ l := by
  rw [wsum, map_sum, Finset.mul_sum]
  have h1 : ∀ t, R.vx (derivP inp.C).E * R.vx (hermP inp.C (gP inp)).r.d *
      (algebraMap Ck L (c t) * R.x ^ (prP inp t).1 * R.y ^ (prP inp t).2)′ =
      ∑ l ∈ Finset.range inp.C.n, algebraMap Ck L (c t) *
        R.vx (lget ((linColsP inp).getD t []) l) * R.y ^ l := fun t => by
    rw [mul_assoc (algebraMap Ck L (c t)), Derivation.leibniz, R.const, smul_zero, add_zero, smul_eq_mul,
      getD_linColsP]
    have := col_identity R hC (hermP inp.C (gP inp)).r.d (i := (prP inp t).1) (prP_lt inp t)
    rw [show R.vx (derivP inp.C).E * R.vx (hermP inp.C (gP inp)).r.d *
        (algebraMap Ck L (c t) * (R.x ^ (prP inp t).1 * R.y ^ (prP inp t).2)′) =
        algebraMap Ck L (c t) * (R.vx (derivP inp.C).E * R.vx (hermP inp.C (gP inp)).r.d *
          (R.x ^ (prP inp t).1 * R.y ^ (prP inp t).2)′) by ring, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, aeval_C, vx_eq_aeval R]

theorem aeval_x_ne (hC : ClassP inp.C) {q : Ck[X]} (hq : q ≠ 0) : aeval R.x q ≠ 0 := by
  intro h
  have := coord_unique_P R hC (fun k => if k = 0 then q else 0) (by
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · rw [h, zero_mul]
    · rw [map_zero, zero_mul]) 0 (by have := hC.1.1; omega)
  exact hq (by simpa using this)

/-- **The coordinate form of `(Σ cₜ xⁱᵗyʲᵗ)′ = r`.** -/
theorem wsum_iff (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0)
    (c : Fin (linColsP inp).length → Ck) :
    (wsum R c)′ = rL inp R ↔ ∀ l < inp.C.n, ∑ t, Polynomial.C (c t) *
        (tp (lget ((linColsP inp).getD t []) l)).map (algebraMap ℚ Ck) =
      (tp (lget (linRhsP inp) l)).map (algebraMap ℚ Ck) := by
  set E := (derivP inp.C).E
  set V := (hermP inp.C (gP inp)).r.d
  have hE : R.vx E ≠ 0 := by
    rw [vx_eq_aeval R]
    refine aeval_x_ne R hC ((Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 ?_)
    exact tp_ne (Risch.GCInt.checkDeriv_E (checkDeriv_derivP inp.C hC))
  have hV : R.vx V ≠ 0 := by
    rw [vx_eq_aeval R]
    exact aeval_x_ne R hC ((hermV_monic inp.C hC inp.den hd).map _).ne_zero
  have hr : R.vx E * R.vx V * rL inp R =
      ∑ l ∈ Finset.range inp.C.n, aeval R.x ((tp (lget (linRhsP inp) l)).map (algebraMap ℚ Ck)) * R.y ^ l := by
    have hψV : R.ψ (algebraMap Ck[X] (RatFunc Ck) ((tp V).map (algebraMap ℚ Ck))) = R.vx V := by
      rw [R.ψ_algebraMap, ← vx_eq_aeval R]
    rw [rL, hψV]
    rw [show ∀ S : L, R.vx E * R.vx V * (S / R.vx V) = R.vx E * S from fun S => by field_simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [linRhsP, lget_map_range _ _ (Finset.mem_range.1 hl), ← vx_eq_aeval R, R.ψ_algebraMap, ← vx_eq_aeval R,
      vx_eq_vxH, vx_eq_vxH, vx_eq_vxH, map_mul]
    ring
  constructor
  · intro h l hl
    have hdiff : ∑ l ∈ Finset.range inp.C.n, aeval R.x (∑ t, Polynomial.C (c t) *
        (tp (lget ((linColsP inp).getD t []) l)).map (algebraMap ℚ Ck) -
          (tp (lget (linRhsP inp) l)).map (algebraMap ℚ Ck)) * R.y ^ l = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← deriv_wsum R hC c, ← hr, h, sub_self]
    exact sub_eq_zero.1 (coord_unique_P R hC _ hdiff l hl)
  · intro h
    have h2 := deriv_wsum R hC c
    rw [Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)], ← hr] at h2
    exact mul_left_cancel₀ (mul_ne_zero hE hV) h2

/-- **P5-S2 (`linP_iff`, signed off 2026-12-10).** On a residue-free class P input, in every realization, the run's
system has a solution iff `g dx` has an antiderivative in `L`. -/
theorem linP_iff (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrf : ResidueFree inp) :
    (∃ cs, linP inp = .sol cs) ↔ ∃ w : L, w′ = R.gVal := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  have hg : R.gVal = ((toGP R hC).eVal (powB inp.C.n) (hermP inp.C (gP inp)).h)′ + rL inp R := gVal_herm R hC hd
  have hspec := Risch.Linear.solve_spec (inp.C.n * linBound (linColsP inp) (linRhsP inp)) (linColsP inp).length
    (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp))
    (linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp))
  rw [← Risch.Linear.solveF_eq] at hspec
  rcases hs : Risch.Linear.solveF (inp.C.n * linBound (linColsP inp) (linRhsP inp)) (linColsP inp).length
    (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp))
    (linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp)) with x | y
  · rw [hs] at hspec
    have hl : linP inp = .sol ((List.finRange (linColsP inp).length).map x) := by simp only [linP, hs]
    refine ⟨fun _ => ?_, fun _ => ⟨_, hl⟩⟩
    set c : Fin (linColsP inp).length → Ck := (algebraMap ℚ Ck) ∘ x
    have hsys : (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp)).map (algebraMap ℚ Ck) *ᵥ c =
        fun r => algebraMap ℚ Ck (linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp) r) := by
      funext r; rw [← RingHom.map_mulVec, hspec]
    have hw := (wsum_iff R hC hd c).2 ((sys_iff inp.C.n (linColsP inp) (linRhsP inp) c).1 hsys)
    exact ⟨(toGP R hC).eVal (powB inp.C.n) (hermP inp.C (gP inp)).h + wsum R c, by rw [map_add, hw, hg]⟩
  · rw [hs] at hspec
    obtain ⟨hyA, hyu⟩ := hspec
    have hl : ∃ lam, linP inp = .incons lam := by
      simp only [linP, hs]
      try exact ⟨_, rfl⟩
    refine ⟨fun ⟨cs, hcs⟩ => absurd hcs (by obtain ⟨lam, hlam⟩ := hl; rw [hlam]; exact fun h => by cases h), ?_⟩
    rintro ⟨w, hw⟩
    exfalso
    set h := (toGP R hC).eVal (powB inp.C.n) (hermP inp.C (gP inp)).h
    have hw' : (w - h)′ = rL inp R := by rw [map_sub, hw, hg]; ring
    obtain ⟨a, c, hc⟩ := antideriv_P R hC hd hrf (w - h) hw'
    set v : Fin (linColsP inp).length → Ck := fun t => c (prP inp t)
    have hsum : ((monP inp.C.n (kP inp)).map fun ij => algebraMap Ck L (c ij) * R.x ^ ij.1 * R.y ^ ij.2).sum =
        wsum R v := by
      rw [list_sum_map_fin, wsum]
      exact Fintype.sum_equiv (finCongr (length_linColsP inp).symm) _ _ fun t => rfl
    have hv : (wsum R v)′ = rL inp R := by
      rw [← hsum, ← hw', hc, map_add, R.const, zero_add]
    have hsys := (sys_iff inp.C.n (linColsP inp) (linRhsP inp) v).2 ((wsum_iff R hC hd v).1 hv)
    apply hyu
    apply (algebraMap ℚ Ck).injective
    rw [map_zero, RingHom.map_dotProduct]
    have : (⇑(algebraMap ℚ Ck) ∘ linVec inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linRhsP inp)) =
        (linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp)).map (algebraMap ℚ Ck) *ᵥ v :=
      hsys.symm
    rw [this, dotProduct_mulVec]
    have h0 : vecMul (⇑(algebraMap ℚ Ck) ∘ y)
        ((linMat inp.C.n (linBound (linColsP inp) (linRhsP inp)) (linColsP inp)).map (algebraMap ℚ Ck)) = 0 := by
      funext i; rw [← RingHom.map_vecMul, hyA]; simp
    rw [h0, zero_dotProduct]

end Real

end Risch.AlgC.M4.P5
