import Risch.GC.C6c4.Defs
import Risch.GC.C6a.FlattenComplete
import Risch.GC.C6.C5c5.NonWeierExt
import Risch.GC.C6a.TaylorEq

/-!
# ADR 0065 C6c-4 S9 `exists_baseOKNF`, D7e `xASearch`, S10 `xASearch_spec` (signed draft v1, `e75550d4…`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Srch

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField

local notation "tp" => CPolynomial.toPoly


/-! ### Helpers (namespace `BaseNF`): a point of the curve gives a character -/

namespace BaseNF

section Point

variable {L : Type} [Field L] [DecidableEq L] [CharZero L]

/-- A bivariate polynomial vanishing at `y` in `FF C` vanishes at every point of the curve. -/
lemma evalAt_zero_of_FF {C : Curve L} [Fact (Irreducible C.toPolyK)] (G : L[X][X])
    (hG : G.eval₂ (algebraMap L[X] (FF C)) (yF C) = 0) {x y : L}
    (hF : Risch.AlgC.M4.evalAt C.toPoly x y = 0) : Risch.AlgC.M4.evalAt G x y = 0 := by
  have hd : C.toPoly ∣ G := by
    rw [← Polynomial.map_dvd_map (algebraMap L[X] (RatFunc L)) (IsFractionRing.injective L[X] (RatFunc L))
      (Risch.GC.K.toPoly_monic C), ← AdjoinRoot.mk_eq_zero]
    show AdjoinRoot.mk C.toPolyK (G.map (algebraMap L[X] (RatFunc L))) = 0
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
    exact hG
  obtain ⟨Q, rfl⟩ := hd
  rw [Risch.GC.C6a.evalAt_mul, hF, zero_mul]

/-- `Nᵢ(x, Y) = Σᵣ nᵢᵣ(x)·Yʳ`. -/
noncomputable def Nb (C : Curve L) (B : OrderBasis L) (i : ℕ) : L[X][X] :=
  ∑ r ∈ Finset.range C.n, Polynomial.C (tp (lget (B.num.getD i []) r)) * X ^ r

lemma evalAt_Nb (C : Curve L) (B : OrderBasis L) (i : ℕ) (x y : L) :
    Risch.AlgC.M4.evalAt (Nb C B i) x y = ∑ r ∈ Finset.range C.n, (tp (lget (B.num.getD i []) r)).eval x * y ^ r := by
  simp [Nb, Risch.AlgC.M4.evalAt, Polynomial.map_sum, Polynomial.eval_finsetSum]

lemma eval₂_Nb {C : Curve L} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis L} {mc mci : MaxCert L}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (i : Fin C.n) :
    (Nb C B i).eval₂ (algebraMap L[X] (FF C)) (yF C) =
      B.elemR C i * algebraMap L[X] (FF C) (tp (lget B.den i)) := by
  rw [Risch.GC.C5c.OverK.elemR_mul_den hA i]
  simp [Nb, Polynomial.eval₂_finsetSum]

lemma aOfY_getD (C : Curve L) (B : OrderBasis L) (x y : L) {i : ℕ} (hi : i < C.n) :
    (aOfY C B x y).getD i 0 =
      (∑ r ∈ Finset.range C.n, (tp (lget (B.num.getD i []) r)).eval x * y ^ r) / (tp (lget B.den i)).eval x := by
  rw [aOfY, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [Risch.AlgC.M2.nm_sum_range]
  simp only [CPolynomial.eval_toPoly]

lemma aOfY_length (C : Curve L) (B : OrderBasis L) (x y : L) : (aOfY C B x y).length = C.n := by
  simp [aOfY]


/-- `dᵢ(x)·aᵢ = Nᵢ(x, y)` (denominators nonzero). -/
lemma den_mul_aOfY (C : Curve L) (B : OrderBasis L) (x y : L) {i : ℕ} (hi : i < C.n)
    (hd : (tp (lget B.den i)).eval x ≠ 0) :
    (tp (lget B.den i)).eval x * (aOfY C B x y).getD i 0 = Risch.AlgC.M4.evalAt (Nb C B i) x y := by
  rw [aOfY_getD C B x y hi, evalAt_Nb, mul_div_cancel₀ _ hd]

/-- **The basis values at a point of the curve form a character** (the converse of `yA_eq_of_check`). -/
theorem checkPtAK_aOfY {C : Curve L} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis L} {mc mci : MaxCert L}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) {x y : L}
    (hF : Risch.AlgC.M4.evalAt C.toPoly x y = 0) (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval x ≠ 0) :
    checkPtAK C.n mc x (aOfY C B x y) = true := by
  set a := aOfY C B x y with ha
  have hn0 := Risch.GC.C5b.OverK.n_pos_of_accept hA
  set d : ℕ → L[X] := fun i => tp (lget B.den i) with hd
  -- `nᵢ := Nᵢ(x, y) = dᵢ(x)·aᵢ`
  have hN : ∀ i : Fin C.n, Risch.AlgC.M4.evalAt (Nb C B i) x y = (d i).eval x * a.getD i 0 := fun i =>
    (den_mul_aOfY C B x y i.2 (hden i)).symm
  -- `a₀ = 1`
  have h0 : a.getD 0 0 = 1 := by
    have hG : (Nb C B 0 - Polynomial.C (d 0)).eval₂ (algebraMap L[X] (FF C)) (yF C) = 0 := by
      rw [eval₂_sub, eval₂_C, show (0 : ℕ) = ((⟨0, hn0⟩ : Fin C.n) : ℕ) from rfl, eval₂_Nb hA,
        Risch.GC.C5b.OverK.elemR_zero hA, one_mul, sub_self]
    have h := evalAt_zero_of_FF _ hG hF
    rw [show Risch.AlgC.M4.evalAt (Nb C B 0 - Polynomial.C (d 0)) x y =
      Risch.AlgC.M4.evalAt (Nb C B 0) x y - (d 0).eval x by
        simp [Risch.AlgC.M4.evalAt], hN ⟨0, hn0⟩, sub_eq_zero] at h
    have hd0 := hden ⟨0, hn0⟩
    exact (mul_eq_left₀ hd0).1 h
  -- the table
  have hT : ∀ i j : Fin C.n, a.getD i 0 * a.getD j 0 = ∑ k : Fin C.n, (tp (m3 mc i j k)).eval x * a.getD k 0 := by
    intro i j
    set P : L[X] := ∏ l : Fin C.n, d l
    set G : L[X][X] := Polynomial.C P * Nb C B i * Nb C B j -
      Polynomial.C (d i * d j) * ∑ k : Fin C.n,
        Polynomial.C (tp (m3 mc i j k) * ∏ l ∈ Finset.univ.erase k, d l) * Nb C B k
    have hG : G.eval₂ (algebraMap L[X] (FF C)) (yF C) = 0 := by
      simp only [G, eval₂_sub, eval₂_mul, eval₂_C, eval₂_finsetSum]
      rw [eval₂_Nb hA, eval₂_Nb hA, sub_eq_zero]
      simp only [eval₂_Nb hA]
      have hP : ∀ k : Fin C.n, algebraMap L[X] (FF C) (∏ l ∈ Finset.univ.erase k, d l) *
          algebraMap L[X] (FF C) (d k) = algebraMap L[X] (FF C) P := fun k => by
        rw [← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      have e : B.elemR C i * algebraMap L[X] (FF C) (d i) * (B.elemR C j * algebraMap L[X] (FF C) (d j)) =
          algebraMap L[X] (FF C) (d i) * algebraMap L[X] (FF C) (d j) * (B.elemR C i * B.elemR C j) := by ring
      rw [mul_assoc, e, Risch.GC.C5b.OverK.elemR_mul hA i j, map_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, map_mul, ← hP k]
      ring
    have h := evalAt_zero_of_FF _ hG hF
    have hev : Risch.AlgC.M4.evalAt G x y = P.eval x * ((d i).eval x * (d j).eval x) *
        (a.getD i 0 * a.getD j 0 - ∑ k : Fin C.n, (tp (m3 mc i j k)).eval x * a.getD k 0) := by
      have e1 : Risch.AlgC.M4.evalAt G x y = P.eval x * Risch.AlgC.M4.evalAt (Nb C B i) x y *
          Risch.AlgC.M4.evalAt (Nb C B j) x y - (d i).eval x * (d j).eval x * ∑ k : Fin C.n,
            (tp (m3 mc i j k)).eval x * (∏ l ∈ Finset.univ.erase k, d l).eval x *
              Risch.AlgC.M4.evalAt (Nb C B k) x y := by
        simp only [G, Risch.AlgC.M4.evalAt, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
          Polynomial.map_C, eval_sub, eval_mul, eval_C, eval_finsetSum, coe_evalRingHom]
      rw [e1, hN i, hN j]
      simp only [hN]
      have e2 : ∀ k : Fin C.n, (tp (m3 mc i j k)).eval x * (∏ l ∈ Finset.univ.erase k, d l).eval x *
          ((d k).eval x * a.getD k 0) = P.eval x * ((tp (m3 mc i j k)).eval x * a.getD k 0) := fun k => by
        rw [show P.eval x = (∏ l ∈ Finset.univ.erase k, d l).eval x * (d k).eval x by
          rw [← eval_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]]
        ring
      rw [Finset.sum_congr rfl fun k _ => e2 k, ← Finset.mul_sum]
      ring
    have hPx : P.eval x ≠ 0 := by
      rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hden l
    rw [hev, mul_eq_zero, mul_eq_zero, mul_eq_zero] at h
    rcases h with (h | h | h) | h
    · exact absurd h hPx
    · exact absurd h (hden i)
    · exact absurd h (hden j)
    · exact sub_eq_zero.1 h
  -- assemble
  simp only [checkPtAK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨aOfY_length C B x y, h0⟩, fun i hi j hj => ?_⟩
  rw [Risch.AlgC.M2.nm_sum_range, hT ⟨i, hi⟩ ⟨j, hj⟩, ← Fin.sum_univ_eq_sum_range (fun k =>
    (m3 mc i j k).eval x * a.getD k 0) C.n]
  simp only [CPolynomial.eval_toPoly]

/-- `aOfY` passes `checkYA` at a point of the curve (denominators nonzero). -/
theorem checkYA_aOfY (C : Curve L) (B : OrderBasis L) {x y : L} (hF : Risch.AlgC.M4.evalAt C.toPoly x y = 0)
    (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval x ≠ 0) : checkYA C B x (aOfY C B x y) y = true := by
  simp only [checkYA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨by rw [Risch.AlgC.M4.P2.evalK_eq, Risch.AlgC.M4.P2.bivL_csC]; exact hF, fun i hi => ?_⟩
  have h := den_mul_aOfY C B x y hi (hden ⟨i, hi⟩)
  rw [evalAt_Nb, ← Risch.AlgC.M2.nm_sum_range] at h
  simpa only [CPolynomial.eval_toPoly] using h

end Point

/-- A nonzero polynomial over a field of characteristic zero is nonzero at some natural number. -/
lemma exists_nat_eval_ne_zero {K : Type} [Field K] [CharZero K] (R : K[X]) (hR : R ≠ 0) :
    ∃ x : ℕ, R.eval (x : K) ≠ 0 := by
  by_contra h
  push Not at h
  refine hR (Polynomial.eq_zero_of_infinite_isRoot R ?_)
  refine Set.Infinite.mono (fun z hz => ?_) (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
  obtain ⟨x, rfl⟩ := hz
  exact h x

section Fibre

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

lemma tp_fibreNF (C : Curve) (x0 : ℚ) :
    tp (fibreNF (P := P) C x0) = X ^ C.n + ∑ i ∈ Finset.range C.n,
      Polynomial.C (algebraMap ℚ (NF P) ((tp (lget C.low i)).eval x0)) * X ^ i := by
  simp only [fibreNF, ← CPolynomial.toPolyRingHom_apply, map_add, map_pow, map_list_sum, List.map_map]
  simp [Risch.GC.list_sum_range, Risch.AlgC.F2.ofRat_eq_algebraMap, CPolynomial.eval_toPoly]

/-- The mapped curve at `x` is the mapped fibre. -/
lemma fibre_eq {K' : Type} [Field K'] [DecidableEq K'] (ι : NF P →+* K') (C : Curve) (x : ℕ) :
    (CM.mapC ι (curveNF (P := P) C)).toPoly.map (evalRingHom (x : K')) =
      (tp (fibreNF (P := P) C (x : ℚ))).map ι := by
  rw [AC.toPoly_mapC, AC.toPoly_mapC, tp_fibreNF, Polynomial.map_map, Polynomial.map_map]
  have hx : (x : K') = (ι.comp (algebraMap ℚ (NF P))) (x : ℚ) := by simp
  simp only [Curve.toPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [RingHom.comp_apply, RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, coe_mapRingHom,
    Polynomial.map_map, hx, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rfl

lemma tp_fibreNF_monic (C : Curve) (x0 : ℚ) :
    (tp (fibreNF (P := P) C x0)).Monic ∧ (tp (fibreNF (P := P) C x0)).natDegree = C.n := by
  have hlt : (∑ i ∈ Finset.range C.n,
      Polynomial.C (algebraMap ℚ (NF P) ((tp (lget C.low i)).eval x0)) * X ^ i).degree < (C.n : WithBot ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (algebraMap ℚ (NF P) ((tp (lget C.low i)).eval x0)) *
      X ^ i) C.n]
    exact Polynomial.degree_sum_fin_lt _
  rw [tp_fibreNF]
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), natDegree_X_pow]

/-- The fibre's first factor is monic, irreducible, and divides the fibre. -/
lemma fibFac_spec (C : Curve) (hn : 2 ≤ C.n) (x0 : ℚ) :
    (fibFacNF (P := P) C x0).leadingCoeff = 1 ∧ Irreducible (tp (fibFacNF (P := P) C x0)) ∧
      tp (fibFacNF (P := P) C x0) ∣ tp (fibreNF (P := P) C x0) := by
  set g := fibreNF (P := P) C x0 with hgdef
  obtain ⟨hmon, hdeg⟩ := tp_fibreNF_monic (P := P) C x0
  have hg : g ≠ 0 := fun h => hmon.ne_zero (by rw [← hgdef, h, CPolynomial.toPoly_zero])
  obtain ⟨hprod, -, hall⟩ := Risch.AlgC.F2.factorNF_spec g hg
  unfold fibFacNF
  rw [← hgdef]
  cases hl : Risch.AlgC.F2.factorNF g with
  | nil =>
    rw [hl] at hprod
    exfalso
    have h := congrArg CPolynomial.toPoly hprod
    rw [List.map_nil, List.prod_nil, mul_one, CPolynomial.C_toPoly] at h
    rw [← h, natDegree_C] at hdeg
    omega
  | cons qe t =>
    have hq := hall qe (by rw [hl]; exact List.mem_cons_self)
    refine ⟨hq.1, hq.2.1, ?_⟩
    simp only [List.headD_cons]
    have hd : qe.1 ∣ g := by
      have h1 : qe.1 ∣ qe.1 ^ qe.2 := dvd_pow_self _ (by omega)
      have h2 : qe.1 ^ qe.2 ∣ ((Risch.AlgC.F2.factorNF g).map fun qe => qe.1 ^ qe.2).prod :=
        List.dvd_prod (List.mem_map.2 ⟨qe, by rw [hl]; exact List.mem_cons_self, rfl⟩)
      exact (h1.trans h2).trans (Dvd.intro_left _ hprod)
    have := map_dvd CPolynomial.toPolyRingHom hd
    simpa only [CPolynomial.toPolyRingHom_apply] using this

/-- The base point's checks at a root `α ∈ K′` of the mapped first factor, given L8-C's conclusions at `ι x`. -/
theorem baseCheck_of_root (C : Curve) {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
    (ι : NF P →+* K') (x : ℕ) (α : K') (hdvd : tp (fibFacNF (P := P) C (x : ℚ)) ∣ tp (fibreNF (P := P) C (x : ℚ)))
    (hroot : ((tp (fibFacNF (P := P) C (x : ℚ))).map ι).eval α = 0)
    (hden : ∀ j : Fin (curveNF (P := P) C).n,
      (tp (lget (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B)).den j)).eval (ι (x : NF P)) ≠ 0)
    (hrest : ∀ (a : List K') (y' : K'),
      checkPtAK (curveNF (P := P) C).n (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)) (ι (x : NF P)) a = true →
      checkYA (CM.mapC ι (curveNF (P := P) C)) (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B)) (ι (x : NF P)) a y'
        = true →
      (discBK (curveNF (P := P) C).n (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc))).eval (ι (x : NF P)) ≠ 0 ∧
      Risch.AlgC.M4.evalAt (derivative (CM.mapC ι (curveNF (P := P) C)).toPoly) (ι (x : NF P)) y' ≠ 0 ∧
      Risch.GC.K.detK (taylorCK (curveNF (P := P) C).n (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc))
        (ι (x : NF P)) a δ (genusC δ)) ≠ 0) :
    baseCheckC (CM.mapC ι (curveNF (P := P) C)) (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B))
      (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)) δ (x : K') α
      (aOfY (CM.mapC ι (curveNF (P := P) C)) (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B)) (x : K') α) = true := by
  have hxι : ι (x : NF P) = (x : K') := map_natCast ι x
  rw [hxι] at hden hrest
  have hF : Risch.AlgC.M4.evalAt (CM.mapC ι (curveNF (P := P) C)).toPoly (x : K') α = 0 := by
    rw [Risch.AlgC.M4.evalAt, fibre_eq]
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, Polynomial.map_mul, eval_mul, hroot, zero_mul]
  have hAK : AC.checkAccept (CM.mapC ι (curveNF (P := P) C)) (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B))
      (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)) (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) Bi))
      (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mci)) δ = true := by
    rw [AC.checkAccept_map, AC.checkAccept_map]; exact hA
  have : Fact (Irreducible (CM.mapC ι (curveNF (P := P) C)).toPolyK) :=
    ⟨R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ hAK)⟩
  have hPA := checkPtAK_aOfY hAK hF hden
  have hy := checkYA_aOfY _ _ hF hden
  obtain ⟨hD, hfy, hdet⟩ := hrest _ α hPA hy
  have hg : genericA (CM.mapC ι (curveNF (P := P) C)) (CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B))
      (CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)) (x : K') α = true := by
    simp only [genericA, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨fun j hj => ?_, hD⟩, ?_⟩
    · have := hden ⟨j, hj⟩; rwa [CPolynomial.eval_toPoly]
    · rw [Risch.AlgC.M4.P2.fy_eq]; exact hfy
  simp only [baseCheckC, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hPA, hy⟩, hg⟩, ?_⟩
  rw [Risch.GC.C6a.taylorCKc_eq hAK (x : K') _ hPA α hy hg]
  exact hdet

end Fibre

section NonWeier

attribute [local instance] Risch.GC.C5c.OverK.zeroDiffK Risch.GC.C5c.OverK.zeroDiffK_fact
  Risch.GC.C5c.OverK.factMonicK

/-- **L8-C over `K` for points in any extension**, the variant of `exists_nonWeierCK` (same proof) that also
exports the basis denominators and `F_y` at any checked `y′` (through `eq_of_lin`). -/
theorem nonWeierCK' {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rp : K[X], Rp ≠ 0 ∧ ∀ {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K') (x₀ : K),
      Rp.eval x₀ ≠ 0 →
        (∀ j : Fin C.n, (tp (lget (CM.mapB ι B).den j)).eval (ι x₀) ≠ 0) ∧
        ∀ (a : List K') (y' : K'), checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true →
          checkYA (CM.mapC ι C) (CM.mapB ι B) (ι x₀) a y' = true →
          (discBK C.n (CM.mapMC ι mc)).eval (ι x₀) ≠ 0 ∧
          Risch.AlgC.M4.evalAt (derivative (CM.mapC ι C).toPoly) (ι x₀) y' ≠ 0 ∧
          Risch.GC.K.detK (taylorCK C.n (CM.mapMC ι mc) (ι x₀) a δ (genusC δ)) ≠ 0 := by
  open Risch.GC.C5c.OverK in
  have hW0 := wronskian_fHolo_ne_zero hn hl hA
  open Risch.GC.C5c.OverK in
  obtain ⟨Q1, q1, hq1, h1⟩ := exists_biv ((Risch.AlgC.M2.wronskianD (fHolo C B mc δ))⁻¹)
  open Risch.GC.C5c.OverK in
  obtain ⟨Q2, q2, hq2, h2⟩ := exists_biv ((FyF C)⁻¹)
  refine ⟨_, Risch.GC.C5c.OverK.R_ne_zero hA hq1 hq2, fun {K'} _ _ _ ι x₀ hR => ?_⟩
  obtain ⟨hD, hden, hq1A, hq2A⟩ := Risch.GC.C5c.OverK.R_eval_ne_zero hR
  have hden' : ∀ j : Fin (CM.mapC ι C).n, (tp (lget (CM.mapB ι B).den j)).eval (ι x₀) ≠ 0 := fun j => by
    rw [show (CM.mapB ι B).den = CM.LM ι B.den from rfl, CM.lget_LM, CM.toPoly_pm]
    exact Risch.GC.C5c.OverK.eval_map_ne_zero ι (hden j)
  refine ⟨hden', fun a y' hPA hy => ?_⟩
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ =
      true := by
    rw [AC.checkAccept_map]; exact hA
  have : Fact (Irreducible (CM.mapC ι C).toPolyK) :=
    ⟨R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ hA')⟩
  have hC : (CM.mapC ι C).n = C.n ∧ (CM.mapC ι C).low = C.low.map (CPolynomial.mapRingHom ι) := ⟨rfl, rfl⟩
  obtain ⟨ιF, hx, hy', hc⟩ := Risch.AlgC.M2.exists_bcMapK ι C (CM.mapC ι C) hC
  have hD' : (tp (discBK C.n (CM.mapMC ι mc))).eval (ι x₀) ≠ 0 := by
    rw [Risch.GC.C5c.OverK.tp_discBK_map]; exact Risch.GC.C5c.OverK.eval_map_ne_zero ι hD
  open Risch.GC.C5c.OverK in
  have h1' : algebraMap K'[X] (FF (CM.mapC ι C)) (q1.map ι) *
      (Risch.AlgC.M2.wronskianD (fHolo (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ))⁻¹ =
        (Q1.map (mapRingHom ι)).eval₂ (algebraMap K'[X] (FF (CM.mapC ι C))) (yF (CM.mapC ι C)) := by
    have e := congrArg ιF h1
    rwa [map_mul, map_inv₀, map_algPoly hx hc, map_wronskian_fHolo hx hy' hc, map_biv hx hc hy'] at e
  open Risch.GC.C5c.OverK in
  have h2' : algebraMap K'[X] (FF (CM.mapC ι C)) (q2.map ι) * (FyF (CM.mapC ι C))⁻¹ =
      (Q2.map (mapRingHom ι)).eval₂ (algebraMap K'[X] (FF (CM.mapC ι C))) (yF (CM.mapC ι C)) := by
    have e := congrArg ιF h2
    rwa [map_mul, map_inv₀, map_algPoly hx hc, map_FyF hx hc hy', map_biv hx hc hy'] at e
  open Risch.GC.C5c.OverK in
  have hW0' : Risch.AlgC.M2.wronskianD (fHolo (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ) ≠ 0 := by
    rw [← map_wronskian_fHolo hx hy' hc]
    exact (map_ne_zero ιF).2 hW0
  have hfy := Risch.GC.C5c.OverK.fy_ne_zero_of_q2 hA' (ι x₀) a hPA h2'
    (Risch.GC.C5c.OverK.eval_map_ne_zero ι hq2A)
  obtain ⟨hF, hlin⟩ := Risch.GC.C6a.checkYA_spec hy
  have hyy : y' = Risch.GC.C5c.OverK.yA hA' (ι x₀) a hPA :=
    (Risch.GC.C6a.eq_of_lin hA' (ι x₀) a y' hF hlin hden').trans (Risch.GC.C6a.yA_eq_sum hA' (ι x₀) a hPA).symm
  refine ⟨by rw [CPolynomial.eval_toPoly]; exact hD', hyy ▸ hfy, ?_⟩
  exact Risch.GC.C5c.OverK.detK_taylorC_ne_zero_of_q1 hA' (ι x₀) a hPA hD' hden' hfy hW0' h1'
    (Risch.GC.C5c.OverK.eval_map_ne_zero ι hq1A)

end NonWeier

end BaseNF

section BaseNF

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]


/-- **C6c-4-S9 `exists_baseOKNF`** (the base point's termination). On an accepted curve over ℚ with `n ≥ 2`, some
`x ∈ ℕ` passes: off the finitely many roots of L8-C's `Rp ≠ 0` (`exists_nonWeierCK`, over `K = NF P` for points in
any extension) and of the denominators and `F`'s `y`-discriminant, `factorNF_spec` gives a monic irreducible `q`,
`checkFlat_flattenNF` passes, `α` is a root of `F(x, ·)` over `K′`, `aOfY` is a character (`checkPtAK`), and
`det taylorCKc = det taylorCK ≠ 0` (`taylorCKc_eq`). -/
theorem exists_baseOKNF (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ x : ℕ, baseOKNF (P := P) C B mc δ x = true := by
  have hA1 : AC.checkAccept (curveNF (P := P) C) (CM.mapB (algebraMap ℚ (NF P)) B)
      (CM.mapMC (algebraMap ℚ (NF P)) mc) (CM.mapB (algebraMap ℚ (NF P)) Bi) (CM.mapMC (algebraMap ℚ (NF P)) mci)
      δ = true := by
    rw [AC.checkAccept_map]; exact hA
  have : Fact (Irreducible (curveNF (P := P) C).toPolyK) :=
    ⟨R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ hA1)⟩
  have hl1 : (curveNF (P := P) C).low.length = (curveNF (P := P) C).n := by
    simpa [CM.mapC, CM.LM] using hl
  obtain ⟨Rp, hRp, hR⟩ := BaseNF.nonWeierCK' (curveNF (P := P) C) hn hl1 hA1
  obtain ⟨x, hx⟩ := BaseNF.exists_nat_eval_ne_zero Rp hRp
  refine ⟨x, ?_⟩
  obtain ⟨hlc, hirr, hdvd⟩ := BaseNF.fibFac_spec (P := P) C hn (x : ℚ)
  have hfl := Risch.GC.C6a.checkFlat_flattenNF _ hlc hirr
  unfold baseOKNF
  rw [dite_eq_left_of_eq_true (eq_true hfl)]
  have : Fact (Irreducible (Risch.GC.C6a.flatField (Risch.GC.C6a.flattenNF (fibFacNF (P := P) C (x : ℚ)))).poly) :=
    (Risch.GC.C6a.checkFlat_sound _ _ hfl).1
  obtain ⟨ι', hι', -, hroot⟩ := (Risch.GC.C6a.checkFlat_sound _ _ hfl).2
  have hιι : ι' = embOf _ _ hfl := RingHom.ext fun z => hι' z
  rw [hιι] at hroot
  dsimp only
  generalize embOf (fibFacNF (P := P) C (x : ℚ)) (Risch.GC.C6a.flattenNF (fibFacNF (P := P) C (x : ℚ))) hfl = ι
    at hroot ⊢
  generalize NF.ofCPoly (Risch.GC.C6a.flattenNF (fibFacNF (P := P) C (x : ℚ))).α = α at hroot ⊢
  exact BaseNF.baseCheck_of_root C hA ι x α hdvd hroot (hR ι (x : NF P) hx).1 (hR ι (x : NF P) hx).2

/-- **C6c-4-D7e `xASearch`.** The least such `x` (D-C6c-2: `Nat.find`, no fuel). -/
def xASearch (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) : ℕ :=
  Nat.find (exists_baseOKNF (P := P) C hn hl hA)

/-- **C6c-4-S10 `xASearch_spec`** (proved): the found `x` passes, the flattening check holds there (so `K′`, `ι`
and the checked base point exist), and no smaller `x` passes. -/
theorem xASearch_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    baseOKNF (P := P) C B mc δ (xASearch (P := P) C hn hl hA) = true ∧
      Risch.GC.C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
        (Risch.GC.C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true ∧
      ∀ x < xASearch (P := P) C hn hl hA, baseOKNF (P := P) C B mc δ x = false := by
  have h1 := Nat.find_spec (exists_baseOKNF (P := P) C hn hl hA)
  refine ⟨h1, ?_, fun x hx => by simpa using Nat.find_min (exists_baseOKNF (P := P) C hn hl hA) hx⟩
  by_contra hc
  simp only [Bool.not_eq_true] at hc
  have : baseOKNF (P := P) C B mc δ (xASearch (P := P) C hn hl hA) = false := by
    unfold baseOKNF; simp [hc]
  exact absurd h1 (by simp [xASearch] at this ⊢; exact this)

end BaseNF

end Risch.GC.C6c.Srch
