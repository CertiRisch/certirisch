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
open Risch.AlgC.M1 (eval_single cval_pC)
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

/-! ## A polynomial's roots split over its `factorQ` factors -/

section Roots

variable {Ck : Type} [Field Ck] [CharZero Ck]

lemma ne_zero_of_lc {p : PQ} (h : p.leadingCoeff = 1) : p ≠ 0 := by
  rintro rfl
  rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at h
  exact zero_ne_one h

lemma mem_rootsZ {q : PQ} (hq : q ≠ 0) (α : Ck) :
    α ∈ rootsZ Ck q ↔ (tp q).eval₂ (algebraMap ℚ Ck) α = 0 := by
  classical
  rw [rootsZ, Multiset.mem_toFinset, mem_roots_map_of_injective (algebraMap ℚ Ck).injective]
  intro h0; exact hq (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

/-- A root of `g ≠ 0` is a root of one of `factorQ g`'s factors, and conversely. -/
lemma mem_rootsZ_iff_factorQ {g : PQ} (hg : g ≠ 0) (α : Ck) :
    α ∈ rootsZ Ck g ↔ ∃ fe ∈ factorQ g, α ∈ rootsZ Ck fe.1 := by
  obtain ⟨hexp, -, hfac⟩ := factorQ_spec g hg
  have hne : ∀ fe ∈ factorQ g, fe.1 ≠ 0 := fun fe hfe => ne_zero_of_lc (hfac fe hfe).1
  rw [mem_rootsZ hg]
  conv_lhs => rw [← hexp]
  rw [expandF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, eval₂_mul, eval₂_C, mul_eq_zero,
    ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map, eval₂_list_prod, List.map_map,
    List.prod_eq_zero_iff]
  have hlc : algebraMap ℚ Ck g.leadingCoeff ≠ 0 := by
    rw [_root_.map_ne_zero]; intro h0
    exact hg (CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_zero]; exact leadingCoeff_eq_zero.1 (by rw [← CPolynomial.leadingCoeff_toPoly]; exact h0)))
  simp only [hlc, false_or, List.mem_map, Function.comp_apply, CPolynomial.ringEquiv_apply,
    CPolynomial.toPoly_pow, eval₂_pow]
  constructor
  · rintro ⟨fe, hfe, h0⟩
    exact ⟨fe, hfe, (mem_rootsZ (hne fe hfe) α).2 (pow_eq_zero_iff (by have := (hfac fe hfe).2.2; omega) |>.1 h0)⟩
  · rintro ⟨fe, hfe, h0⟩
    exact ⟨fe, hfe, by rw [(mem_rootsZ (hne fe hfe) α).1 h0, zero_pow (by have := (hfac fe hfe).2.2; omega)]⟩

/-- Two distinct monic irreducible factors share no root. -/
lemma rootsZ_disjoint {p q : PQ} (hp : p.leadingCoeff = 1 ∧ Irreducible (tp p))
    (hq : q.leadingCoeff = 1 ∧ Irreducible (tp q)) (hpq : p ≠ q) :
    Disjoint (rootsZ Ck p) (rootsZ Ck q) := by
  have hp0 : p ≠ 0 := ne_zero_of_lc hp.1
  have hq0 : q ≠ 0 := ne_zero_of_lc hq.1
  refine Finset.disjoint_left.2 fun α hαp hαq => hpq ?_
  have hm : ∀ r : PQ, r.leadingCoeff = 1 → (tp r).Monic := fun r hr => by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hr]
  have e1 : tp p = minpoly ℚ α := minpoly.eq_of_irreducible_of_monic hp.2
    (by rw [aeval_def]; exact (mem_rootsZ hp0 α).1 hαp) (hm p hp.1)
  have e2 : tp q = minpoly ℚ α := minpoly.eq_of_irreducible_of_monic hq.2
    (by rw [aeval_def]; exact (mem_rootsZ hq0 α).1 hαq) (hm q hq.1)
  exact CPolynomial.toPoly_injective (e1.trans e2.symm)

/-- **Root sums split over `factorQ`.** -/
lemma sum_rootsZ_factorQ {M : Type*} [AddCommMonoid M] {g : PQ} (hg : g ≠ 0) (F : Ck → M) :
    ∑ α ∈ rootsZ Ck g, F α = ((factorQ g).map fun fe => ∑ ρ ∈ rootsZ Ck fe.1, F ρ).sum := by
  classical
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec g hg
  have hU : rootsZ Ck g = ((factorQ g).map (·.1)).toFinset.biUnion (rootsZ Ck) := by
    ext α
    rw [mem_rootsZ_iff_factorQ hg, Finset.mem_biUnion]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨fe, hfe, h⟩; exact ⟨fe.1, ⟨fe, hfe, rfl⟩, h⟩
    · rintro ⟨q, ⟨fe, hfe, rfl⟩, h⟩; exact ⟨fe, hfe, h⟩
  rw [hU, Finset.sum_biUnion, List.sum_toFinset _ hnd, List.map_map]
  · rfl
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp hq
    obtain ⟨fe, hfe, rfl⟩ := hp
    obtain ⟨fe', hfe', rfl⟩ := hq
    exact rootsZ_disjoint ⟨(hfac fe hfe).1, (hfac fe hfe).2.1⟩ ⟨(hfac fe' hfe').1, (hfac fe' hfe').2.1⟩ hpq

end Roots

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
lemma eval_zPolyAElt (hS : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (ρ : Ck) (S : Poly (Lvl 0)) :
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
    exact vx_ne_zero_E hS R (hl q hq) hq0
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

lemma g0Val_ev0 (R : AlgReal inp Ck L) (hd : inp.den ≠ 0) : g0Val R = ev0 R (g0Lvl inp) := by
  have hg : g0Lvl inp = Frac.mk (g0Fn inp hd) := by unfold g0Lvl; simp only [hd, ↓reduceDIte]; rfl
  rw [hg, ev0]
  simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  show _ = algΦ₀ R (Frac.toRF (Frac.mk (g0Fn inp hd)))
  rw [Frac.toRF_mk, RatFn.toRatFunc_def, map_div₀, algΦ₀_algebraMap, algΦ₀_algebraMap]
  rfl

lemma eval_ratV2 (R : AlgReal inp Ck L) (ρ : Ck) (J : AlgInput) :
    R.eval ρ (ratV2 J) = ev0 R (Risch.Hyp.EvenPart.baseInt (g0Lvl J)).v := by
  show R.eval ρ ⟨[aeltPoly _], aeltPoly _⟩ = _
  rw [eval_single, ev0_apply]
  rfl

lemma kx_ratV2_den (hS : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (ρ : Ck) (J : AlgInput) :
    R.kx ρ (ratV2 J).den ≠ 0 := by
  show R.kx ρ (aeltPoly _) ≠ 0
  rw [kx_aeltPoly]; exact vx_ne_zero_E hS R (lvl0Pair_den_ne _)

lemma eval_zPolyAElt_C (hS : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (ρ : Ck) (u : Lvl 0) :
    R.eval ρ (zPolyAElt (CPolynomial.C u)) = ev0 R u := by
  rw [(eval_zPolyAElt hS R ρ _).2, CPolynomial.C_toPoly, Polynomial.map_C, eval_C]

lemma algebraMap_rat (q : ℚ) : algebraMap Ck L (algebraMap ℚ Ck q) = (q : L) := by
  rw [← RingHom.comp_apply, RingHom.ext_rat ((algebraMap Ck L).comp (algebraMap ℚ Ck)) (algebraMap ℚ L),
    eq_ratCast]

/-- The rational logs' block. -/
lemma blockVal_logs (hS : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (logs : List (ℚ × Lvl 0)) :
    blockVal R (pX, logs.map fun cu => (pC cu.1, zPolyAElt (CPolynomial.C cu.2))) =
      (logs.map fun cu => (cu.1 : L) * Differential.logDeriv (ev0 R cu.2)).sum := by
  rw [blockVal, rootsZ_pX, Finset.sum_singleton, List.map_map]
  congr 1
  refine List.map_congr_left fun cu _ => ?_
  simp only [Function.comp_apply, cval_pC, algebraMap_rat, eval_zPolyAElt_C hS, Differential.logDeriv,
    mul_div_assoc]

/-- A root-sum block. -/
lemma blockVal_root (hS : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (μ : PQ) (S : Poly (Lvl 0)) :
    blockVal R (μ, [(pX, zPolyAElt S)]) = ∑ ρ ∈ rootsZ Ck μ,
      algebraMap Ck L ρ * Differential.logDeriv (((tp S).map (ev0 R)).eval (algebraMap Ck L ρ)) := by
  rw [blockVal]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cval_pX,
    (eval_zPolyAElt hS R ρ S).2, Differential.logDeriv, mul_div_assoc]

/-- At a root of a checked root sum's `R`, `S(α) ≠ 0` (`S·A − B = R·Q`, `B ≠ 0`). -/
lemma S_eval_ne (R : AlgReal inp Ck L) (rs : Risch.RootSumX 0)
    (hok : Risch.rootSumOk Tower.base rs = true) (α : Ck) (hα : α ∈ rootsZ Ck rs.R) :
    ((tp rs.S).map (ev0 R)).eval (algebraMap Ck L α) ≠ 0 := by
  simp only [Risch.rootSumOk, Risch.Run.rootOkG, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR, -⟩, -⟩, -⟩, hB⟩, -⟩, -⟩, hid⟩, -⟩ := hok
  have h := congrArg (fun p : Poly (Lvl 0) => ((tp p).map (ev0 R)).eval (algebraMap Ck L α)) hid
  simp only [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_mul, eval_C, Risch.Run.toPoly_toK,
    Polynomial.map_map] at h
  have hRα : ((tp rs.R).map ((ev0 R).comp (Rat.castHom (Lvl 0)))).eval (algebraMap Ck L α) = 0 := by
    rw [RingHom.ext_rat ((ev0 R).comp (Rat.castHom (Lvl 0))) ((algebraMap Ck L).comp (algebraMap ℚ Ck)),
      eval_map, ← hom_eval₂, (mem_rootsZ hR α).1 hα, map_zero]
  rw [hRα, zero_mul, sub_eq_zero] at h
  intro h0
  rw [h0, zero_mul] at h
  exact (_root_.map_ne_zero (ev0 R)).2 hB h.symm

lemma sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **M2-S15 (new; H-1, `ratPart2` is sound).** On G5's curves with `den ≠ 0`, in every realization:
every block's `μ` is monic irreducible, every denominator and every `u(ρ)` is nonzero, and
`g₀ = (v₀)′ + Σ_b blockVal b` (from S-E1 `baseInt_check`, S-E2 `certVal_baseInt`, and the root
sums' splitting over `factorQ`'s factors; `R` squarefree by `rootOkG`'s Bézout pair). -/
theorem ratPart2_sound_E {J : AlgInput} (hS : checkEis J.C (eisOf J.C) = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    (∀ b ∈ (ratPart2 J).2, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
    R.kx 0 (ratV2 J).den ≠ 0 ∧
    (∀ b ∈ (ratPart2 J).2, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
      R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    g0Val R = (R.eval 0 (ratV2 J))′ + ((ratPart2 J).2.map (blockVal R)).sum := by
  classical
  set ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J) with hic
  have hchk := Risch.Hyp.EvenPart.baseInt_check (g0Lvl J)
  simp only [Risch.checkTowerIntegral, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hlogs, hroots⟩, -⟩ := hchk
  have hR0 : ∀ rs ∈ ic.roots, rs.R ≠ 0 := fun rs hrs => by
    have h := hroots rs hrs
    simp only [Risch.rootSumOk, Risch.Run.rootOkG, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1
  have hnorm : ∀ rs ∈ ic.roots, ∀ fe ∈ factorQ rs.R,
      CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1 = fe.1 := fun rs hrs fe hfe => by
    rw [((factorQ_spec _ (hR0 rs hrs)).2.2 fe hfe).1, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  have hblocks : (ratPart2 J).2 =
      (pX, ic.logs.map fun cu => (pC cu.1, zPolyAElt (CPolynomial.C cu.2))) ::
        ic.roots.flatMap fun rs => (factorQ rs.R).map fun fe =>
          (CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1, [(pX, zPolyAElt rs.S)]) := rfl
  refine ⟨?_, kx_ratV2_den hS R 0 J, ?_, ?_⟩
  · intro b hb
    rw [hblocks] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨by show (tp pX).Monic; rw [Risch.NumField.toPoly_pX]; exact monic_X,
        by show Irreducible (tp pX); rw [Risch.NumField.toPoly_pX]; exact irreducible_X⟩
    · obtain ⟨rs, hrs, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hb
      rw [hnorm rs hrs fe hfe]
      obtain ⟨hlc, hirr, -⟩ := (factorQ_spec _ (hR0 rs hrs)).2.2 fe hfe
      exact ⟨by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc], hirr⟩
  · intro b hb ρ hρ cu hcu
    rw [hblocks] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcu
      refine ⟨(eval_zPolyAElt hS R ρ _).1, ?_⟩
      rw [eval_zPolyAElt_C hS]
      exact (_root_.map_ne_zero (ev0 R)).2 (hlogs c hc).2
    · obtain ⟨rs, hrs, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hb
      rcases List.mem_singleton.1 hcu with rfl
      rw [hnorm rs hrs fe hfe] at hρ
      have hρR : ρ ∈ rootsZ Ck rs.R := (mem_rootsZ_iff_factorQ (hR0 rs hrs) ρ).2 ⟨fe, hfe, hρ⟩
      refine ⟨(eval_zPolyAElt hS R ρ _).1, ?_⟩
      rw [(eval_zPolyAElt hS R ρ _).2]
      exact S_eval_ne R rs (hroots rs hrs) ρ hρR
  · have hx : (ev0 R (Lvl.x 0))′ = 1 := by rw [ev0_x]; exact R.x_deriv
    rw [g0Val_ev0 R hd, ← Risch.Hyp.EvenPart.certVal_baseInt (C := Ck) (ev0 R) hx R.const,
      Risch.G0.certVal, eval_ratV2, hblocks, List.map_cons, List.sum_cons, blockVal_logs hS,
      sum_map_flatMap, ← add_assoc]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun rs hrs => ?_)
    show ∑ α ∈ rootsZ Ck rs.R, _ = _
    rw [sum_rootsZ_factorQ (hR0 rs hrs), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun fe hfe => ?_)
    simp only [Function.comp_apply]
    rw [hnorm rs hrs fe hfe, blockVal_root hS]

/-- **M2-S15 (new; H-1, `ratPart2` is sound)** (statement as signed; the proof is `ratPart2_sound_E`'s). -/
theorem ratPart2_sound {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    (∀ b ∈ (ratPart2 J).2, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
    R.kx 0 (ratV2 J).den ≠ 0 ∧
    (∀ b ∈ (ratPart2 J).2, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
      R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    g0Val R = (R.eval 0 (ratV2 J))′ + ((ratPart2 J).2.map (blockVal R)).sum :=
  ratPart2_sound_E (checkEis_eisOf _ hS) hd R

/-- `ev0` is a differential map (`exists_base`'s map agrees with it on `x`, so everywhere). -/
lemma ev0_D (R : AlgReal inp Ck L) (a : Lvl 0) : ev0 R (Tower.base.D a) = (ev0 R a)′ := by
  obtain ⟨φ, hφD, hφx⟩ := Risch.Build.exists_base R.x R.x_deriv
  have hφ : ∀ b : Lvl 0, φ b = ev0 R b := by
    intro b
    have hb : b = lofP (lvl0Pair b).1 / lofP (lvl0Pair b).2 :=
      eRF.injective (by rw [map_div₀, eRF_ofP, eRF_ofP]; rfl)
    rw [hb, map_div₀, map_div₀]
    simp only [Risch.GCRoute.ev_ofP φ hφx, Risch.GCRoute.ev_ofP (ev0 R) (ev0_x R)]
  rw [← hφ, hφD, hφ]

/-- **M2-S15b (new; H-1).** `ratLd2` is the log part's value: `g₀ − (v₀)′` (its denominator nonzero
in every realization). -/
theorem ratLd2_val_E {J : AlgInput} (hS : checkEis J.C (eisOf J.C) = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    R.vx (ratLd2 J).2 ≠ 0 ∧
    R.vx (ratLd2 J).1 / R.vx (ratLd2 J).2 = g0Val R - (R.eval 0 (ratV2 J))′ :=
  ⟨vx_ne_zero_E hS R (lvl0Pair_den_ne _), by
    rw [show R.vx (ratLd2 J).1 / R.vx (ratLd2 J).2 = ev0 R (g0Lvl J -
        Tower.base.D (Risch.Hyp.EvenPart.baseInt (g0Lvl J)).v) from (ev0_apply R _).symm,
      map_sub, ev0_D, ← g0Val_ev0 R hd, eval_ratV2]⟩

/-- **M2-S15b (new; H-1)** (statement as signed; the proof is `ratLd2_val_E`'s). -/
theorem ratLd2_val {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    R.vx (ratLd2 J).2 ≠ 0 ∧
    R.vx (ratLd2 J).1 / R.vx (ratLd2 J).2 = g0Val R - (R.eval 0 (ratV2 J))′ :=
  ratLd2_val_E (checkEis_eisOf _ hS) hd R

end Real

/-! ## The residue-free branch (Appendix A, B.8) -/

/-- Extra blocks appended to an `integral` answer (other answers unchanged). -/
def addBlocks {inp : AlgInput} : AlgResult2 inp → List (PQ × List (PQ × AElt)) → AlgResult2 inp
  | .integral a, bs => .integral ⟨a.v, a.blocks ++ bs⟩
  | r, _ => r

/-- **M2-D2c (new; H-1). The residue-free branch** with the rational part from `ratPart2`
(`baseInt`), so irrational residues of `g₀` are not refused: the `y^{≥1}` part by M1⁰'s system.
Where `ratCert` answers (rational residues), it is milestone 1's `solveRest` (conservativity). -/
def solveRest2 (inp : AlgInput) (J : AlgInput) (extra : List (PQ × List (PQ × AElt))) :
    AlgResult2 inp :=
  match ratCert J with
  | some _ => addBlocks (toR2 (solveRest inp J [])) extra
  | none =>
    match (gcertOf J).lin with
    | .sol cs => .integral ⟨addAnti (gcertOf J).B.num.length (antiNs (gcertOf J) cs)
        (antiDd (gcertOf J)) (ratPart2 J).1.1 (ratPart2 J).1.2, (ratPart2 J).2 ++ extra⟩
    | .incons _ => .notElementary

end Risch.AlgC.M2
