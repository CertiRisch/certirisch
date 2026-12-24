import Risch.GK.C6c5.RatK1
import Risch.GK.M4.P8.RemBlocksP
import Risch.Algebraic.Generic.AlgC.M4.P2.Taylor
import Risch.Algebraic.Generic.AlgC.M4.TopDefs
import Risch.Algebraic.Generic.GC.C6c4.BaseNF

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the base point's fibre and its checks

The parts of the genus ≥ 1 run's base-point search over `K` (port of `Risch/GC/C6c4/BaseNF.lean`) that do not depend
on how the residue field of a `K`-linear first factor at `d = 1` is presented (a question for the lead):

* `fibreK`, `fibFacK` (the fibre `F(x₀, y)` over `K` and its first monic irreducible factor from `factorK`, i.e. the
  run's service `ClassCBase.fs`), `fibFacK_spec`;
* `baseCheck_of_rootK` (C6c-4's `baseCheck_of_root` with the curve over `K` itself, no `curveNF`);
* `exists_baseRootK`: off the roots of one nonzero `Rp ∈ K[x]` (L8-C over `K`, `nonWeierCK'`), **every** root of the
  first factor at `x ∈ ℕ`, in **every** extension `ι : K →+* K′` of characteristic `0`, passes `baseCheckC`;
* `checkPres_fibFacK`, `exists_basePres`: when `d ≥ 2` the first factor's residue field is presented by
  `ClassCBase.pres` (`PresComplete`), and its root `θ` passes `baseCheckC` over `NF M`.

The generic helpers (`checkPtAK_aOfY`, `checkYA_aOfY`, `exists_nat_eval_ne_zero`, `nonWeierCK'`) are already
generic in the field (`Risch.GC.C6c.Srch.BaseNF`) and are reused, not copied. Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Polynomial Risch.NumField
open Risch.GC.C5b.OverK (discBK checkPtAK taylorCK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Srch (baseCheckC aOfY)
open Risch.GK.M4.P8 (factorK)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **The fibre** `F(x₀, y) = yⁿ + Σ lowᵢ(x₀)·yⁱ` over `K` (port of `fibreNF`, the curve over `K` itself). -/
def fibreK (C : Curve K) (x0 : K) : Poly K :=
  CPolynomial.X ^ C.n +
    ((List.range C.n).map fun i => CPolynomial.C ((lget C.low i).eval x0) * CPolynomial.X ^ i).sum

/-- **The fibre's first monic irreducible factor** over `K` (port of `fibFacNF`; `factorK`, the run's service). -/
def fibFacK [ClassCBase K] (C : Curve K) (x0 : K) : Poly K :=
  ((factorK (fibreK C x0)).headD (CPolynomial.X, 1)).1

lemma tp_fibreK (C : Curve K) (x0 : K) :
    tp (fibreK C x0) = X ^ C.n + ∑ i ∈ Finset.range C.n, Polynomial.C ((tp (lget C.low i)).eval x0) * X ^ i := by
  simp only [fibreK, ← CPolynomial.toPolyRingHom_apply, map_add, map_pow, map_list_sum, List.map_map]
  simp [Risch.GC.list_sum_range, CPolynomial.eval_toPoly]

/-- The mapped curve at `x` is the mapped fibre. -/
lemma fibreK_eq {K' : Type} [Field K'] [DecidableEq K'] (ι : K →+* K') (C : Curve K) (x : ℕ) :
    (CM.mapC ι C).toPoly.map (evalRingHom (x : K')) = (tp (fibreK C (x : K))).map ι := by
  rw [AC.toPoly_mapC, tp_fibreK, Polynomial.map_map]
  have hx : (x : K') = ι (x : K) := by simp
  simp only [Curve.toPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, hx, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rfl

lemma tp_fibreK_monic (C : Curve K) (x0 : K) :
    (tp (fibreK C x0)).Monic ∧ (tp (fibreK C x0)).natDegree = C.n := by
  have hlt : (∑ i ∈ Finset.range C.n,
      Polynomial.C ((tp (lget C.low i)).eval x0) * X ^ i).degree < (C.n : WithBot ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((tp (lget C.low i)).eval x0) * X ^ i) C.n]
    exact Polynomial.degree_sum_fin_lt _
  rw [tp_fibreK]
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), natDegree_X_pow]

/-- `factorK`'s specification (as `Risch.GK.C6c.factorK_spec`, without that file's derivation section variables). -/
lemma factorK_specB [ClassCBase K] (g : Poly K) (hg : g ≠ 0) :
    CPolynomial.C g.leadingCoeff * ((factorK g).map fun qe => qe.1 ^ qe.2).prod = g ∧
      ((factorK g).map (·.1)).Nodup ∧
      ∀ qe ∈ factorK g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧ 1 ≤ qe.2 := by
  unfold factorK; simp only [hg, ↓reduceIte]; exact (ClassCBase.fs (K₀ := K)).spec g hg

/-- **`fibFacK_spec`.** The fibre's first factor is monic, irreducible, and divides the fibre (`n ≥ 2`). -/
lemma fibFacK_spec [ClassCBase K] (C : Curve K) (hn : 2 ≤ C.n) (x0 : K) :
    (fibFacK C x0).leadingCoeff = 1 ∧ Irreducible (tp (fibFacK C x0)) ∧ tp (fibFacK C x0) ∣ tp (fibreK C x0) := by
  set g := fibreK C x0 with hgdef
  obtain ⟨hmon, hdeg⟩ := tp_fibreK_monic C x0
  have hg : g ≠ 0 := fun h => hmon.ne_zero (by rw [← hgdef, h, CPolynomial.toPoly_zero])
  obtain ⟨hprod, -, hall⟩ := factorK_specB g hg
  unfold fibFacK
  rw [← hgdef]
  cases hl : factorK g with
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
      have h2 : qe.1 ^ qe.2 ∣ ((factorK g).map fun qe => qe.1 ^ qe.2).prod :=
        List.dvd_prod (List.mem_map.2 ⟨qe, by rw [hl]; exact List.mem_cons_self, rfl⟩)
      exact (h1.trans h2).trans (Dvd.intro_left _ hprod)
    have := map_dvd CPolynomial.toPolyRingHom hd
    simpa only [CPolynomial.toPolyRingHom_apply] using this

/-- **`baseCheck_of_rootK`** (port of `baseCheck_of_root`, the curve over `K`): at a root `α ∈ K′` of the mapped first
factor, given L8-C's conclusions at `ι x`, the base point `(x, α)` passes `baseCheckC`. -/
theorem baseCheck_of_rootK [ClassCBase K] (C : Curve K) {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
    (ι : K →+* K') (x : ℕ) (α : K') (hdvd : tp (fibFacK C (x : K)) ∣ tp (fibreK C (x : K)))
    (hroot : ((tp (fibFacK C (x : K))).map ι).eval α = 0)
    (hden : ∀ j : Fin C.n, (tp (lget (CM.mapB ι B).den j)).eval (ι (x : K)) ≠ 0)
    (hrest : ∀ (a : List K') (y' : K'),
      checkPtAK C.n (CM.mapMC ι mc) (ι (x : K)) a = true →
      checkYA (CM.mapC ι C) (CM.mapB ι B) (ι (x : K)) a y' = true →
      (discBK C.n (CM.mapMC ι mc)).eval (ι (x : K)) ≠ 0 ∧
      Risch.AlgC.M4.evalAt (derivative (CM.mapC ι C).toPoly) (ι (x : K)) y' ≠ 0 ∧
      Risch.GC.K.detK (taylorCK C.n (CM.mapMC ι mc) (ι (x : K)) a δ (genusC δ)) ≠ 0) :
    baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ (x : K') α
      (aOfY (CM.mapC ι C) (CM.mapB ι B) (x : K') α) = true := by
  have hxι : ι (x : K) = (x : K') := map_natCast ι x
  rw [hxι] at hden hrest
  have hF : Risch.AlgC.M4.evalAt (CM.mapC ι C).toPoly (x : K') α = 0 := by
    rw [Risch.AlgC.M4.evalAt, fibreK_eq]
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, Polynomial.map_mul, eval_mul, hroot, zero_mul]
  have hAK : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ =
      true := by
    rw [AC.checkAccept_map]; exact hA
  have : Fact (Irreducible (CM.mapC ι C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
  have hPA := Risch.GC.C6c.Srch.BaseNF.checkPtAK_aOfY hAK hF hden
  have hy := Risch.GC.C6c.Srch.BaseNF.checkYA_aOfY _ _ hF hden
  obtain ⟨hD, hfy, hdet⟩ := hrest _ α hPA hy
  have hg : genericA (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (x : K') α = true := by
    simp only [genericA, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨fun j hj => ?_, hD⟩, ?_⟩
    · have := hden ⟨j, hj⟩; rwa [CPolynomial.eval_toPoly]
    · rw [Risch.AlgC.M4.P2.fy_eq]; exact hfy
  simp only [baseCheckC, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hPA, hy⟩, hg⟩, ?_⟩
  rw [Risch.GC.C6a.taylorCKc_eq hAK (x : K') _ hPA α hy hg]
  exact hdet

/-- **`exists_baseRootK`** (the core of `exists_baseOKNF` over `K`, the same for every presentation of the root):
there is `Rp ≠ 0` in `K[x]` such that at every `x ∈ ℕ` with `Rp(x) ≠ 0`, every root `α` of the first factor of the
fibre, in every `ι : K →+* K′` of characteristic `0`, gives a base point `(x, α)` passing `baseCheckC`. -/
theorem exists_baseRootK [ClassCBase K] (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rp : K[X], Rp ≠ 0 ∧ ∀ x : ℕ, Rp.eval (x : K) ≠ 0 →
      ∀ {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K') (α : K'),
        ((tp (fibFacK C (x : K))).map ι).eval α = 0 →
        baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ (x : K') α
          (aOfY (CM.mapC ι C) (CM.mapB ι B) (x : K') α) = true := by
  have : Fact (Irreducible C.toPolyK) := ⟨irr_of_accept hA⟩
  obtain ⟨Rp, hRp, hR⟩ := Risch.GC.C6c.Srch.BaseNF.nonWeierCK' C hn hl hA
  refine ⟨Rp, hRp, fun x hx {K'} _ _ _ ι α hroot => ?_⟩
  exact baseCheck_of_rootK C hA ι x α (fibFacK_spec C hn (x : K)).2.2 hroot (hR ι (x : K) hx).1
    (hR ι (x : K) hx).2

/-- Some `x ∈ ℕ` avoids the roots of a nonzero polynomial (`exists_nat_eval_ne_zero`, restated here for the search). -/
theorem exists_nat_eval_ne_zeroK (R : K[X]) (hR : R ≠ 0) : ∃ x : ℕ, R.eval (x : K) ≠ 0 :=
  Risch.GC.C6c.Srch.BaseNF.exists_nat_eval_ne_zero R hR

/-! ## `d ≥ 2`: the first factor's residue field is presented -/

variable [ClassCBase K] [PresComplete K]

/-- **`checkPres_fibFacK`.** When `[K : ℚ] ≥ 2`, the producer's presentation of the first factor's residue field
passes `checkPres` (`PresComplete`: the factor is monic and irreducible, of degree `≥ 1`). -/
theorem checkPres_fibFacK (hd : 2 ≤ ClassCBase.d K) (C : Curve K) (hn : 2 ≤ C.n) (x0 : K) :
    checkPres (fibFacK C x0) (ClassCBase.pres (fibFacK C x0)) = true := by
  obtain ⟨hlc, hirr, -⟩ := fibFacK_spec C hn x0
  refine PresComplete.complete _ hlc hirr ?_
  have h1 : 1 ≤ (fibFacK C x0).natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  calc 2 ≤ 1 * ClassCBase.d K := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- **`exists_basePres`** (`d ≥ 2`). Off the roots of one `Rp ≠ 0`, at every `x ∈ ℕ` the first factor's
presentation `w = ClassCBase.pres π` passes `checkPres`, and over `K′ = NF M` with `ι = ιOf w` (a ring hom by S-K6) the
root `θ` gives a base point `(x, θ)` passing `baseCheckC`. -/
theorem exists_basePres (hd : 2 ≤ ClassCBase.d K) (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rp : K[X], Rp ≠ 0 ∧ ∀ x : ℕ, Rp.eval (x : K) ≠ 0 →
      ∃ h : checkPres (fibFacK C (x : K)) (ClassCBase.pres (fibFacK C (x : K))) = true,
        haveI := (checkPres_sound _ _ h).1
        ∃ ι : K →+* NF (presField (ClassCBase.pres (fibFacK C (x : K)))),
          (∀ k, ι k = ιOf (ClassCBase.pres (fibFacK C (x : K))) k) ∧
          baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ (x : NF _)
            (NF.ofCPoly (ClassCBase.pres (fibFacK C (x : K))).θ)
            (aOfY (CM.mapC ι C) (CM.mapB ι B) (x : NF _)
              (NF.ofCPoly (ClassCBase.pres (fibFacK C (x : K))).θ)) = true := by
  obtain ⟨Rp, hRp, hR⟩ := exists_baseRootK C hn hl hA
  refine ⟨Rp, hRp, fun x hx => ?_⟩
  have h := checkPres_fibFacK hd C hn (x : K)
  refine ⟨h, ?_⟩
  have := (checkPres_sound _ _ h).1
  obtain ⟨ι, hι, hroot, -⟩ := (checkPres_sound _ _ h).2
  exact ⟨ι, hι, hR x hx ι _ hroot⟩

end Risch.GK.C6c
