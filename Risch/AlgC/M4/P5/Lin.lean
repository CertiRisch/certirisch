import Risch.AlgC.M4.P5.Anti
import Risch.AlgC.M1.Lin

/-!
# ADR 0062 P5-D2/D3: the residue-free linear system

- `colP`: the coordinates of `E·V·(xⁱyʲ)′ = V·(i·xⁱ⁻¹·E·yʲ + xⁱ·Σₗ Mⱼₗ yˡ)` (`derivP`'s `E`, `M`).
- `linColsP`/`linRhsP` (P5-D2): the columns over `monP n K`, and `E·Gₗ`.
- `linP` (P5-D3): `solveF` on the coefficient system (rows `(l, m)`: coordinate `l`, coefficient of `xᵐ`), as M1's `linOf`.
- `sys_iff`: over any field of characteristic `0`, the mapped system holds iff the coordinate identities hold.
-/

open Polynomial Matrix

namespace Risch.AlgC.M4.P5

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- The coordinates of `E·V·(xⁱyʲ)′`. -/
def colP (n : ℕ) (V : PQ) (D : DerivW) (ij : ℕ × ℕ) : List PQ :=
  (List.range n).map fun l =>
    V * (pC (ij.1 : ℚ) * pX ^ (ij.1 - 1) * D.E * (if l = ij.2 then 1 else 0) + pX ^ ij.1 * mget D.M ij.2 l)

/-- **P5-D2.** The columns, one per monomial of `monP n K`. -/
def linColsP (inp : AlgInput) : List (List PQ) :=
  (monP inp.C.n (kP inp)).map (colP inp.C.n (hermP inp.C (gP inp)).r.d (derivP inp.C))

/-- **P5-D2.** The right-hand side `E·Gₗ`. -/
def linRhsP (inp : AlgInput) : List PQ :=
  (List.range inp.C.n).map fun l => (derivP inp.C).E * lget (hermP inp.C (gP inp)).r.c l

/-- **P5-D3.** The residue-free system, decided by `solveF` over `ℚ`. -/
def linP (inp : AlgInput) : LinW :=
  let n := inp.C.n
  let cols := linColsP inp
  let rhs := linRhsP inp
  let M := linBound cols rhs
  match Risch.Linear.solveF (n * M) cols.length (linMat n M cols) (linVec n M rhs) with
  | .inl x => .sol ((List.finRange cols.length).map x)
  | .inr y => .incons ((List.range n).map fun k => (List.range M).map fun m =>
      if h : k < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0)

section Sys

variable {F : Type} [Field F] [CharZero F]

theorem coeff_tp_map (p : PQ) (m : ℕ) : ((tp p).map (algebraMap ℚ F)).coeff m = algebraMap ℚ F (p.coeff m) := by
  rw [coeff_map, CPolynomial.toPoly_coeff]

/-- **The system and the coordinate identities.** -/
theorem sys_iff (n : ℕ) (cols : List (List PQ)) (rhs : List PQ) (x : Fin cols.length → F) :
    ((linMat n (linBound cols rhs) cols).map (algebraMap ℚ F) *ᵥ x =
        fun r => algebraMap ℚ F (linVec n (linBound cols rhs) rhs r)) ↔
      ∀ l < n, ∑ j, Polynomial.C (x j) * (tp (lget (cols.getD j []) l)).map (algebraMap ℚ F) =
        (tp (lget rhs l)).map (algebraMap ℚ F) := by
  set M := linBound cols rhs
  have hdeg : ∀ (u : List PQ), (u ∈ cols ∨ u = rhs) → ∀ l m, M ≤ m → u.length ≥ 0 →
      (lget u l).coeff m = 0 := fun u hu l m hm _ => by
    rw [← CPolynomial.toPoly_coeff]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have := lget_natDegree_lt hu l
    rw [CPolynomial.natDegree_toPoly] at this
    omega
  have hcol : ∀ j : Fin cols.length, cols.getD j [] ∈ cols ∨ cols.getD j [] = rhs := fun j => by
    left; rw [List.getD_eq_getElem _ _ j.2]; exact List.getElem_mem j.2
  have hrow : ∀ (l : Fin n) (m : Fin M), ((linMat n M cols).map (algebraMap ℚ F) *ᵥ x) (finProdFinEquiv (l, m)) =
      ∑ j, x j * algebraMap ℚ F ((lget (cols.getD j []) l).coeff m) := fun l m => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, linMat, Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hvec : ∀ (l : Fin n) (m : Fin M), linVec n M rhs (finProdFinEquiv (l, m)) = (lget rhs l).coeff m :=
    fun l m => by simp only [linVec, Equiv.symm_apply_apply]
  have hpoly : ∀ l m, (∑ j, Polynomial.C (x j) * (tp (lget (cols.getD j []) l)).map (algebraMap ℚ F)).coeff m =
      ∑ j, x j * algebraMap ℚ F ((lget (cols.getD j []) l).coeff m) := fun l m => by
    rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, coeff_tp_map]
  constructor
  · intro h l hl
    ext m
    rw [hpoly, coeff_tp_map]
    by_cases hm : m < M
    · have := congrFun h (finProdFinEquiv (⟨l, hl⟩, ⟨m, hm⟩))
      rw [hrow, hvec] at this
      exact this
    · rw [hdeg rhs (Or.inr rfl) l m (by omega) (Nat.zero_le _), map_zero]
      exact Finset.sum_eq_zero fun j _ => by
        rw [hdeg _ (hcol j) l m (by omega) (Nat.zero_le _), map_zero, mul_zero]
  · intro h
    funext r
    obtain ⟨⟨l, m⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [hrow, hvec, ← hpoly, h l l.2, coeff_tp_map]

end Sys

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

open scoped Differential

/-- `R.vx` as a ring hom. -/
noncomputable def vxH : PQ →+* L := (eval₂RingHom (algebraMap ℚ L) R.x).comp CPolynomial.ringEquiv.toRingHom

theorem vx_eq_vxH (p : PQ) : R.vx p = vxH R p := rfl

theorem vx_eq_aeval (p : PQ) : R.vx p = aeval R.x ((tp p).map (algebraMap ℚ Ck)) := by
  rw [AlgReal.vx, aeval_def, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

theorem vxH_pC (c : ℚ) : vxH R (pC c) = algebraMap ℚ L c := by
  rw [← vx_eq_vxH, AlgReal.vx, pC, CPolynomial.C_toPoly, eval₂_C]

theorem vxH_pX : vxH R pX = R.x := by
  rw [← vx_eq_vxH, AlgReal.vx, pX, CPolynomial.X_toPoly, eval₂_X]

/-- **`derivP` in a realization:** `E·(yʲ)′ = Σₗ Mⱼₗ yˡ`. -/
theorem deriv_y_pow (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] {j : ℕ} (hj : j < inp.C.n) :
    R.vx (derivP inp.C).E * (R.y ^ j)′ =
      ∑ l ∈ Finset.range inp.C.n, R.vx (mget (derivP inp.C).M j l) * R.y ^ l := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := toGP R hC
  have h := deriv_bE (C := (gin inp).C) (checkDeriv_derivP inp.C hC) (i := j) hj
  have hL := congrArg G.toFF h
  have hb : ∀ k < inp.C.n, bE (gin inp).C (powB inp.C.n) k = yF (gin inp).C ^ k := fun k hk =>
    bE_powB (C := (gin inp).C) hk
  rw [map_mul, G.toFF_ιA, G.toFF_deriv, hb j hj, map_pow, map_sum] at hL
  have hy : G.toFF (yF (gin inp).C) = R.y := G.toFF_root
  rw [hy] at hL
  refine (hL : R.vx (derivP inp.C).E * (R.y ^ j)′ = _).trans ?_
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_mul, G.toFF_ιA, hb l (Finset.mem_range.1 hl), map_pow, hy]
  rfl

/-- **The column identity** for one monomial: `E·V·(xⁱyʲ)′ = Σₗ colₗ·yˡ`. -/
theorem col_identity (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (V : PQ) {i j : ℕ}
    (hj : j < inp.C.n) :
    R.vx (derivP inp.C).E * R.vx V * (R.x ^ i * R.y ^ j)′ =
      ∑ l ∈ Finset.range inp.C.n, R.vx (lget (colP inp.C.n V (derivP inp.C) (i, j)) l) * R.y ^ l := by
  set E := (derivP inp.C).E
  set M := (derivP inp.C).M
  have hcol : ∀ l ∈ Finset.range inp.C.n, R.vx (lget (colP inp.C.n V (derivP inp.C) (i, j)) l) =
      R.vx V * ((i : L) * R.x ^ (i - 1) * R.vx E * (if l = j then 1 else 0) + R.x ^ i * R.vx (mget M j l)) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [colP, lget, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range]
    simp only [vx_eq_vxH, map_mul, map_add, map_pow, vxH_pC, vxH_pX, apply_ite (vxH R), map_one, map_zero]
    rw [map_natCast]
  rw [Finset.sum_congr rfl fun l hl => by rw [hcol l hl]]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, if_pos hj]
  have hxi : (R.x ^ i)′ = (i : L) * R.x ^ (i - 1) := by
    rw [Derivation.leibniz_pow, R.x_deriv, smul_eq_mul, nsmul_eq_mul, mul_one]
  rw [Derivation.leibniz, hxi, smul_eq_mul, smul_eq_mul]
  have hd := deriv_y_pow R hC hj
  have hsum : ∑ l ∈ Finset.range inp.C.n, R.vx V * (R.x ^ i * R.vx (mget M j l)) * R.y ^ l =
      R.vx V * R.x ^ i * ∑ l ∈ Finset.range inp.C.n, R.vx (mget M j l) * R.y ^ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, ← hd]
  ring

/-- **Uniqueness of coordinates** on class P: `1, y, …, yⁿ⁻¹` are independent over `Ck[x]` (`F` irreducible over
`Ck(x)`, L1). -/
theorem coord_unique_P (hC : ClassP inp.C) (a : ℕ → Ck[X])
    (h : ∑ k ∈ Finset.range inp.C.n, aeval R.x (a k) * R.y ^ k = 0) : ∀ k < inp.C.n, a k = 0 := by
  classical
  set C' := inp.C.baseChange Ck
  have hrat : ∀ (A : Type) [Field A] (f g : ℚ →+* A), f = g := fun A _ f g => Subsingleton.elim f g
  have hK : C'.toPolyK = inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck))) := by
    rw [Curve.toPolyK, toPoly_baseChange, Polynomial.map_map, hrat Ck (Rat.castHom Ck) (algebraMap ℚ Ck)]
  haveI : Fact (Irreducible C'.toPolyK) := ⟨hK ▸ irreducible_RatFunc Ck inp.C hC⟩
  have hroot : C'.toPolyK.eval₂ R.ψ R.y = 0 := by
    rw [hK, eval₂_map]
    have : R.ψ.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck))) =
        eval₂RingHom (algebraMap ℚ L) R.x := by
      refine Polynomial.ringHom_ext (fun q => ?_) ?_
      · exact congrArg (· q) (Subsingleton.elim
          ((R.ψ.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck)))).comp Polynomial.C)
          ((eval₂RingHom (algebraMap ℚ L) R.x).comp Polynomial.C))
      · simp [R.ψ_algebraMap, R.ψ_X]
    rw [this]; exact R.curve
  set Φ : FF C' →+* L := AdjoinRoot.lift R.ψ R.y hroot
  set p : (RatFunc Ck)[X] := ∑ k ∈ Finset.range inp.C.n,
    Polynomial.C (algebraMap Ck[X] (RatFunc Ck) (a k)) * X ^ k
  have hΦ : Φ (AdjoinRoot.mk _ p) = 0 := by
    rw [AdjoinRoot.lift_mk, ← h, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, R.ψ_algebraMap]
  have hmk : AdjoinRoot.mk C'.toPolyK p = 0 := Φ.injective (by rw [hΦ, map_zero])
  have hv : C'.low.length = C'.n := by
    simp only [C', Curve.baseChange, List.length_map]; exact hC.1.2.1
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.1 hmk) ?_
    rw [Risch.GC.K.natDegree_toPolyK C' hv]
    have hn : 0 < inp.C.n := by have := hC.1.1; omega
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := inp.C.n - 1) fun k hk => ?_) (by
      show inp.C.n - 1 < inp.C.n; omega)
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (by have := Finset.mem_range.1 hk; omega)
  intro k hk
  have := congrArg (Polynomial.coeff · k) hp0
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single k (fun k' _ hk' => if_neg (fun h => hk' h.symm))
    (fun h => absurd (Finset.mem_range.2 hk) h), if_pos rfl] at this
  exact (IsFractionRing.injective Ck[X] (RatFunc Ck)) (by rw [this, map_zero])

end Real

end Risch.AlgC.M4.P5
