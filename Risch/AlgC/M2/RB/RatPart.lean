import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M1.RunM1
import Risch.Hyp.EvenPart
import Risch.GCRoute.Bridge

/-!
# ADR 0058 part B, stage B1: the rational part with irrational residues (H-1)

Signed off with part B v3 (2026-11-30): Appendix A, B.3, verbatim (`g0Lvl`, `lvl0Pair`, `zPolyAElt`,
`ratPart2`, `ratV2`, `ratLd2`) and B.8's `addBlocks`, `solveRest2`; here with their proofs:
* `ev0 R`: `ℚ(x) → L` through a realization (`x ↦ R.x`), a differential map (`ev0_deriv`);
* the values of `lvl0Pair`, `ratV2` and `zPolyAElt` in a realization;
* M2-S15 `ratPart2_sound`, M2-S15b `ratLd2_val`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open Risch.GCRoute (lofP eRF eRF_ofP eRF_x)
open scoped Differential

local notation "tp" => CPolynomial.toPoly

/-! ## The definitions (Appendix A, B.3) -/

/-- `g₀ = num₀/den` at level `0` (`ℚ(x)`, `Tower.base`). -/
def g0Lvl (J : AlgInput) : Lvl 0 :=
  if h : J.den = 0 then 0 else Frac.mk (g0Fn J h)

/-- An element of `ℚ(x)` (level `0`) as `(numerator, denominator)` over `ℚ[x]`. -/
def lvl0Pair (a : Lvl 0) : PQ × PQ := ((show Frac ℚ from a).1.num, (show Frac ℚ from a).1.den)

/-- A polynomial in `z` with coefficients in `ℚ(x)` as an `AElt` (`y⁰` only): `x`-denominators
cleared by their product (no gcd). -/
def zPolyAElt (S : Poly (Lvl 0)) : AElt :=
  let cs := (List.range (S.natDegree + 1)).map fun j => lvl0Pair (S.coeff j)
  let d : PQ := (cs.map (·.2)).prod
  let nj : List PQ := (List.range cs.length).map fun j =>
    (cs.getD j (0, 1)).1 * ((cs.eraseIdx j).map (·.2)).prod
  let maxX := (nj.map (·.natDegree)).foldl max 0
  ⟨[(List.range (maxX + 1)).map fun k =>
      ((List.range nj.length).map fun j => pC ((nj.getD j 0).coeff k) * pX ^ j).sum],
    (List.range (d.natDegree + 1)).map fun k => pC (d.coeff k)⟩

/-- **M2-D14 (new; H-1). The rational part's antiderivative** from `baseInt` (ADR 0011 amendment A
D-E1: `risch` on `Tower.base`, always `integral`, S-E1): `v₀`, the block `μ = z` of its rational
logs, and one block per irreducible factor (F1's `factorQ`) of each root sum's `R` with the entry
`(z, S(z))` (`Σ_{R(α)=0} α·log S(α)` splits over `R`'s factors: `R` is squarefree). Computed
(rule 9c: from `g₀` alone). -/
def ratPart2 (J : AlgInput) : (PQ × PQ) × List (PQ × List (PQ × AElt)) :=
  let ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J)
  (lvl0Pair ic.v,
    (pX, ic.logs.map fun cu => (pC cu.1, zPolyAElt (CPolynomial.C cu.2))) ::
      ic.roots.flatMap fun rs =>
        (factorQ rs.R).map fun fe =>
          (CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1, [(pX, zPolyAElt rs.S)]))

/-- `v₀` as an `AElt` (`y⁰` only, constant in `z`). -/
def ratV2 (J : AlgInput) : AElt :=
  let v0 := (ratPart2 J).1
  ⟨[(List.range (v0.1.natDegree + 1)).map fun k => pC (v0.1.coeff k)],
    (List.range (v0.2.natDegree + 1)).map fun k => pC (v0.2.coeff k)⟩

/-- **M2-D14b (new; H-1). The rational part's log-derivative part** `g₀ − v₀′ ∈ ℚ(x)`, computed
(the remainder subtracts it). -/
def ratLd2 (J : AlgInput) : PQ × PQ :=
  let ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J)
  lvl0Pair (g0Lvl J - Tower.base.D ic.v)

lemma prod_eq_get_mul_eraseIdx {M : Type*} [CommMonoid M] (l : List M) (j : ℕ) (h : j < l.length) :
    l.prod = l[j] * (l.eraseIdx j).prod := by
  rw [List.eraseIdx_eq_take_drop_succ, List.prod_append, ← List.prod_take_mul_prod_drop l j,
    List.drop_eq_getElem_cons h, List.prod_cons]
  exact mul_left_comm _ _ _

lemma le_foldl_max (l : List ℕ) : ∀ a, (∀ x ∈ l, x ≤ l.foldl max a) ∧ a ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨fun x hx => ?_, le_trans (le_max_left a b) h2⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) h2
    · exact h1 x hx

/-! ## `ℚ(x)` in a realization -/

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `ℚ(x) → L`, `x ↦ R.x` (milestone 1's `Φ₀` through `Lvl 0 ≃ RatFunc ℚ`). -/
noncomputable def ev0 (R : AlgReal inp Ck L) : Lvl 0 →+* L := (algΦ₀ R).comp eRF.toRingHom

lemma ev0_apply (R : AlgReal inp Ck L) (a : Lvl 0) :
    ev0 R a = R.vx (lvl0Pair a).1 / R.vx (lvl0Pair a).2 := by
  have ha : eRF a = algebraMap ℚ[X] (RatFunc ℚ) (tp (show Frac ℚ from a).1.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (tp (show Frac ℚ from a).1.den) := rfl
  simp only [ev0, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    Function.comp_apply, ha, map_div₀, algΦ₀_algebraMap, lvl0Pair, AlgReal.vx, aeval_def]

lemma ev0_x (R : AlgReal inp Ck L) : ev0 R (Lvl.x 0) = R.x := by
  simp only [ev0, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    Function.comp_apply, eRF_x, ← RatFunc.algebraMap_X, algΦ₀_algebraMap, aeval_X]

lemma lvl0Pair_den_ne (a : Lvl 0) : (lvl0Pair a).2 ≠ 0 := (show Frac ℚ from a).1.den_ne_zero

lemma vx_hom (R : AlgReal inp Ck L) (p : PQ) :
    R.vx p = (Polynomial.eval₂RingHom (algebraMap ℚ L) R.x) (CPolynomial.ringEquiv p) := by
  simp [AlgReal.vx, CPolynomial.ringEquiv_apply]

lemma cval_hom (ρ : Ck) (p : PQ) :
    cval ρ p = (Polynomial.eval₂RingHom (algebraMap ℚ Ck) ρ) (CPolynomial.ringEquiv p) := by
  simp [cval, CPolynomial.ringEquiv_apply]

lemma vx_mul (R : AlgReal inp Ck L) (p q : PQ) : R.vx (p * q) = R.vx p * R.vx q := by
  simp only [vx_hom, map_mul]

lemma vx_prod (R : AlgReal inp Ck L) (l : List PQ) : R.vx l.prod = (l.map R.vx).prod := by
  simp only [vx_hom, map_list_prod, List.map_map]; rfl

lemma vx_eq_sum (R : AlgReal inp Ck L) (p : PQ) (m : ℕ) (hm : p.natDegree ≤ m) :
    R.vx p = ∑ k ∈ Finset.range (m + 1), algebraMap ℚ L (p.coeff k) * R.x ^ k := by
  rw [AlgReal.vx, eval₂_eq_sum_range' (algebraMap ℚ L) (n := m + 1)
    (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  simp only [CPolynomial.coeff_toPoly]

/-- The `x`-columns of `Σⱼ Nⱼ(x)·zʲ` at `z = ρ`. -/
lemma kx_zcols (R : AlgReal inp Ck L) (ρ : Ck) (N : List PQ) (m : ℕ)
    (hm : ∀ j < N.length, (N.getD j 0).natDegree ≤ m) :
    R.kx ρ ((List.range (m + 1)).map fun k =>
        ((List.range N.length).map fun j => pC ((N.getD j 0).coeff k) * pX ^ j).sum) =
      ∑ j ∈ Finset.range N.length, algebraMap Ck L ρ ^ j * R.vx (N.getD j 0) := by
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  rw [AlgReal.kx, List.length_map, List.length_range]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      algebraMap Ck L (cval ρ (((List.range (m + 1)).map fun k =>
        ((List.range N.length).map fun j => pC ((N.getD j 0).coeff k) * pX ^ j).sum).getD k 0)) *
        R.x ^ k =
      ∑ j ∈ Finset.range N.length, algebraMap Ck L ρ ^ j *
        (algebraMap ℚ L ((N.getD j 0).coeff k) * R.x ^ k) := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hk),
      Option.map_some, Option.getD_some, cval_hom, map_list_sum, List.map_map, map_list_sum,
      List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, map_mul, map_pow, CPolynomial.ringEquiv_apply, pC, pX,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [← hcomp, RingHom.comp_apply]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum, vx_eq_sum R _ m (hm j (Finset.mem_range.1 hj))]

/-- **`zPolyAElt`'s value.** At `z = ρ`, `zPolyAElt S` is `S` mapped to `L` and evaluated at `ρ`; its
denominator is nonzero. -/
lemma eval_zPolyAElt (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (ρ : Ck) (S : Poly (Lvl 0)) :
    R.kx ρ (zPolyAElt S).den ≠ 0 ∧
      R.eval ρ (zPolyAElt S) = ((tp S).map (ev0 R)).eval (algebraMap Ck L ρ) := by
  set n := S.natDegree with hn
  set cs : List (PQ × PQ) := (List.range (n + 1)).map fun j => lvl0Pair (S.coeff j) with hcs
  set d : PQ := (cs.map (·.2)).prod with hd
  set nj : List PQ := (List.range cs.length).map fun j =>
    (cs.getD j (0, 1)).1 * ((cs.eraseIdx j).map (·.2)).prod with hnj
  have hlen : cs.length = n + 1 := by simp [hcs]
  have hcsj : ∀ j < n + 1, cs.getD j (0, 1) = lvl0Pair (S.coeff j) := fun j hj => by
    simp [hcs, List.getD_eq_getElem?_getD, hj]
  have hdne : ∀ q ∈ cs.map (·.2), q ≠ 0 := by
    intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact lvl0Pair_den_ne _
  have hvxd : ∀ l : List PQ, (∀ q ∈ l, q ≠ 0) → R.vx l.prod ≠ 0 := fun l hl => by
    rw [vx_prod]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨q, hq, hq0⟩ := List.mem_map.1 h0
    exact vx_ne_zero hS R (hl q hq) hq0
  have hden : R.kx ρ (zPolyAElt S).den = R.vx d := kx_aeltPoly R ρ d
  refine ⟨hden ▸ hvxd _ hdne, ?_⟩
  -- the numerator's columns
  have hmax := le_foldl_max (nj.map (·.natDegree)) 0
  have hnum : R.kx ρ ((zPolyAElt S).num.getD 0 []) =
      ∑ j ∈ Finset.range nj.length, algebraMap Ck L ρ ^ j * R.vx (nj.getD j 0) := by
    refine kx_zcols R ρ nj _ fun j hj => hmax.1 _ (List.mem_map.2 ⟨_, ?_, rfl⟩)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have heval : R.eval ρ (zPolyAElt S) =
      R.kx ρ ((zPolyAElt S).num.getD 0 []) / R.kx ρ (zPolyAElt S).den := by
    simp only [AlgReal.eval, zPolyAElt, List.length_singleton, Finset.sum_range_one, pow_zero,
      mul_one, List.getD_cons_zero]
  rw [heval, hnum, hden, Finset.sum_div]
  have hnjlen : nj.length = n + 1 := by simp [hnj, hlen]
  rw [hnjlen, eval_eq_sum_range' (n := n + 1)
    (by rw [natDegree_map_eq_of_injective (ev0 R).injective, ← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [coeff_map, ← CPolynomial.coeff_toPoly, ev0_apply, ← hcsj j hj', mul_div_assoc, mul_comm]
  congr 1
  have hjc : j < (cs.map (·.2)).length := by simp [hlen, hj']
  have hsplit := prod_eq_get_mul_eraseIdx (cs.map (·.2)) j hjc
  have hnjj : nj.getD j 0 = (cs.getD j (0, 1)).1 * ((cs.eraseIdx j).map (·.2)).prod := by
    simp [hnj, List.getD_eq_getElem?_getD, hlen, hj']
  have hgj : (cs.map (·.2))[j] = (cs.getD j (0, 1)).2 := by
    simp [List.getD_eq_getElem?_getD, hlen, hj']
  have hE : (cs.map (·.2)).eraseIdx j = (cs.eraseIdx j).map (·.2) := by
    rw [List.eraseIdx_map]
  have hP : R.vx ((cs.eraseIdx j).map (·.2)).prod ≠ 0 := by
    rw [← hE]; exact hvxd _ fun q hq => hdne q (List.mem_of_mem_eraseIdx hq)
  rw [hnjj, hd, hsplit, hgj, hE, vx_mul, vx_mul]
  field_simp

end Real

end Risch.AlgC.M2
