import Risch.GK.C6c5.BaseK
import Risch.GK.C6c5.SemComp1
import Risch.GK.C6c5.SemSound1
import Risch.NumField.ServiceNF

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the genus ≥ 1 base-point search and its packaging

Port of `Risch/GC/C6c4/BaseNF.lean`'s `baseOKNF`, `exists_baseOKNF`, `xASearch`, `xASearch_spec` over `K`, by the
port rule of amendment A (§28.52): at `x ∈ ℕ` the fibre's first monic irreducible factor `π` over `K` (`fibFacK`) has
its residue field presented by the run's producer (`ClassCBase.pres`, used only after `checkPres` passes, i.e.
`presOf`), and the base point is `(x, θ)` over `K′ = NF M`.

**The `deg π · d < 2` case (lead, item 17, 2026-12-22, option (a)).** A presentation needs `deg M = deg π · d ≥ 2`, so
a linear `π` at `d = 1` has none. Exactly then (`useFallbackK`) the run presents `K[z]/(z² + 1)` instead (`qiK`,
irreducible over `K` because `d = 1` makes `K` the image of ℚ), and the base point is `(x, ι(−π₀))`, the root of `π`
read in `K(i)` (as the ℚ run takes its base point through `ℚ(i)`, C6c-4 departure 5). When `deg π · d ≥ 2` and the
presentation fails `checkPres`, the `x` is refused (`baseOKK = false`, as the ℚ code's `checkFlat` guard), **never**
the fallback; `PresComplete` makes that branch unreachable.

* `baseOKK`, `exists_baseOKK`, `xASearchK` (`Nat.find`, no fuel), `xASearchK_spec`;
* `BasePtK` (the base point with its field `K′ = NF M`), `baseSearchK`, `baseSearchK_spec` (it passes `baseCheckC`,
  and `K′` is finite-dimensional over ℚ);
* `ratBranchC1Ks` (`ratBranchC1K` at the search's base point with `degOnePrimeNF`), `ratBranchC1Ks_ne_refused`,
  `ratBranchC1Ks_holds`.

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Polynomial Risch.NumField
open Risch.GC.C6c.Srch (baseCheckC aOfY)
open Risch.GC.K (DegOnePrimeSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-! ## Definitions -/

/-- `z² + 1` over `K`: the fallback's polynomial. -/
def qiK : Poly K := CPolynomial.X ^ 2 + 1

/-- **The fallback's trigger: exactly `deg π · d < 2`** (no presentation of `K[z]/(π)` can exist). -/
def useFallbackK (π : Poly K) : Bool := decide (π.natDegree * ClassCBase.d K < 2)

/-- The polynomial whose residue field the run presents: `π`, or `z² + 1` when `useFallbackK π`. -/
def presPolyK (π : Poly K) : Poly K := if useFallbackK π then qiK else π

/-- `ιOf w` as a ring hom `K →+* NF M`, behind `checkPres` (S-K6). -/
def presHomK (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) : K →+* NF (presField w) where
  toFun := ιOf w
  map_one' := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, map_one]
  map_mul' x y := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, ← hι, ← hι, map_mul]
  map_zero' := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, map_zero]
  map_add' x y := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, ← hι, ← hι, map_add]

/-- The base point's `y`: `θ` (the presented root of `π`), or `ι(−π₀)` (the root of the linear `π`) under the
fallback. -/
def yAOfK (π : Poly K) (w : PresW) : NF (presField w) :=
  if useFallbackK π then ιOf w (-(π.coeff 0)) else NF.ofCPoly w.θ

/-- **`baseOKK`** (port of `baseOKNF`). At `x ∈ ℕ`: the first factor `π` of the fibre over `K`, the presentation of
`presPolyK π` (`presOf`: the producer's witness, checked), and `baseCheckC` at `(x, yAOfK π w)` on the curve mapped to
`K′ = NF M`. -/
def baseOKK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (x : ℕ) : Bool :=
  let π := fibFacK C (x : K)
  let ρ := presPolyK π
  if h : checkPres ρ (ClassCBase.pres ρ) = true then
    haveI := (checkPres_sound ρ _ h).1
    let ι := presHomK ρ _ h
    let yA := yAOfK π (ClassCBase.pres ρ)
    baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ (x : NF _) yA
      (aOfY (CM.mapC ι C) (CM.mapB ι B) (x : NF _) yA)
  else
    -- `presOf ρ = none`: this `x` is refused (as the ℚ code's `checkFlat` guard), never the fallback.
    -- Unreachable under `PresComplete` (`checkPres_presPolyK`).
    false

/-! ## The fallback field: `d ≤ 1` makes `K` the image of ℚ, and `z² + 1` irreducible -/

lemma classCBase_d_ne_zero : ClassCBase.d K ≠ 0 := by
  intro h0
  apply one_ne_zero (α := K)
  refine ClassCBase.coordQ_inj _ (funext fun i => ?_)
  exact absurd i.2 (by omega)

lemma exists_rat_of_d_le_one (hd : ClassCBase.d K ≤ 1) (k : K) : ∃ q : ℚ, k = q := by
  have hd1 : ClassCBase.d K = 1 := by have := classCBase_d_ne_zero (K := K); omega
  have hsub : ∀ a b : K, ClassCBase.coordQ (a - b) = ClassCBase.coordQ a - ClassCBase.coordQ b := fun a b => by
    have := ClassCBase.coordQ_add (a - b) b
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  let i0 : Fin (ClassCBase.d K) := ⟨0, by omega⟩
  have hall : ∀ i : Fin (ClassCBase.d K), i = i0 := fun i => Fin.ext (by have := i.2; simp [i0]; omega)
  -- every element is a rational multiple of `basis i0`
  have hmul : ∀ a : K, a = (ClassCBase.coordQ a i0 : K) * ClassCBase.basis i0 := fun a => by
    refine (sub_eq_zero.mp (ClassCBase.coordQ_inj _ (funext fun i => ?_)))
    rw [hsub, ClassCBase.coordQ_ratMul, ClassCBase.coordQ_basis, hall i]
    simp
  have h1 := hmul 1
  have hc : ClassCBase.coordQ (1 : K) i0 ≠ 0 := fun h => by rw [h, Rat.cast_zero, zero_mul] at h1; exact one_ne_zero h1
  refine ⟨ClassCBase.coordQ k i0 / ClassCBase.coordQ (1 : K) i0, ?_⟩
  have hb : ClassCBase.basis i0 = ((ClassCBase.coordQ (1 : K) i0)⁻¹ : ℚ) := by
    rw [Rat.cast_inv]
    exact eq_inv_of_mul_eq_one_right h1.symm
  conv_lhs => rw [hmul k]
  rw [hb, Rat.cast_div, div_eq_mul_inv, Rat.cast_inv]

omit [ClassCBase K] in
lemma tp_qiK : tp (qiK : Poly K) = X ^ 2 + 1 := by
  simp [qiK]

omit [ClassCBase K] in
lemma qiK_spec : (qiK : Poly K).leadingCoeff = 1 ∧ (qiK : Poly K).natDegree = 2 := by
  have hm : (X ^ 2 + 1 : K[X]).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (1 : K) (n := 2) (by norm_num)
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    simp
  rw [CPolynomial.natDegree_toPoly, CPolynomial.leadingCoeff_toPoly, tp_qiK]
  exact ⟨hm.leadingCoeff, hdeg⟩

lemma qiK_irreducible (hd : ClassCBase.d K ≤ 1) : Irreducible (tp (qiK : Poly K)) := by
  classical
  rw [tp_qiK]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun k hk => ?_
  · have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
      simp
    rw [hdeg]; decide
  · obtain ⟨q, rfl⟩ := exists_rat_of_d_le_one hd k
    have h0 : ((q ^ 2 + 1 : ℚ) : K) = 0 := by
      simpa [Polynomial.IsRoot] using hk
    have : q ^ 2 + 1 = 0 := by exact_mod_cast h0
    nlinarith [sq_nonneg q]

/-! ## The presented root -/

lemma natDegree_fibFacK_pos (C : Curve K) (hn : 2 ≤ C.n) (x0 : K) : 1 ≤ (fibFacK C x0).natDegree := by
  rw [CPolynomial.natDegree_toPoly]
  exact Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible (fibFacK_spec C hn x0).2.1)

/-- **The presentation passes** at every `x` (`PresComplete`; the fallback's `z² + 1` at `d = 1`). -/
lemma checkPres_presPolyK [PresComplete K] (C : Curve K) (hn : 2 ≤ C.n) (x0 : K) :
    checkPres (presPolyK (fibFacK C x0)) (ClassCBase.pres (presPolyK (fibFacK C x0))) = true := by
  have hpos := natDegree_fibFacK_pos C hn x0
  have hd0 := classCBase_d_ne_zero (K := K)
  unfold presPolyK useFallbackK
  split_ifs with hf
  · have hf' : (fibFacK C x0).natDegree * ClassCBase.d K < 2 := of_decide_eq_true hf
    have hd1 : ClassCBase.d K ≤ 1 := by
      by_contra h; push Not at h; nlinarith
    obtain ⟨hlc, hdeg⟩ := qiK_spec (K := K)
    refine PresComplete.complete _ hlc (qiK_irreducible hd1) ?_
    rw [hdeg]; omega
  · have hf' : ¬ (fibFacK C x0).natDegree * ClassCBase.d K < 2 := fun h => hf (decide_eq_true h)
    obtain ⟨hlc, hirr, -⟩ := fibFacK_spec C hn x0
    exact PresComplete.complete _ hlc hirr (by omega)

/-- `yAOfK` is a root of the mapped first factor (for any passing witness of `presPolyK π`). -/
lemma yAOfK_root (C : Curve K) (hn : 2 ≤ C.n) (x0 : K) (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true)
    (hρ : ρ = presPolyK (fibFacK C x0)) :
    haveI := (checkPres_sound _ _ h).1
    ((tp (fibFacK C x0)).map (presHomK ρ w h)).eval (yAOfK (fibFacK C x0) w) = 0 := by
  have := (checkPres_sound _ _ h).1
  have hpos := natDegree_fibFacK_pos C hn x0
  obtain ⟨hlc, -, -⟩ := fibFacK_spec C hn x0
  by_cases hf : useFallbackK (fibFacK C x0) = true
  · have hf' : (fibFacK C x0).natDegree * ClassCBase.d K < 2 := of_decide_eq_true hf
    have hd0 := classCBase_d_ne_zero (K := K)
    have h1 : (fibFacK C x0).natDegree = 1 := by
      have : (fibFacK C x0).natDegree < 2 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hf'
      omega
    have hmon : (tp (fibFacK C x0)).Monic := by
      rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hlc
    have hX := hmon.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly]; exact h1)
    have hι : ∀ k, presHomK ρ w h k = ιOf w k := fun _ => rfl
    have hy : yAOfK (fibFacK C x0) w = presHomK ρ w h (-(fibFacK C x0).coeff 0) := by
      rw [hι]; simp only [yAOfK, hf, ↓reduceIte]
    rw [hy, hX, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C,
      ← CPolynomial.coeff_toPoly, map_neg, neg_add_cancel]
  · have hρ' : ρ = fibFacK C x0 := by rw [hρ, presPolyK]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    subst hρ'
    obtain ⟨-, ι, hι, hroot, -⟩ := checkPres_sound _ _ h
    have he : ι = presHomK _ _ h := RingHom.ext fun k => hι k
    have hy : yAOfK (fibFacK C x0) w = NF.ofCPoly w.θ := by simp only [yAOfK, hf]; rfl
    rw [hy, ← he]; exact hroot

/-! ## Existence, the search -/

variable [PresComplete K]

/-- **`exists_baseOKK`** (port of S9 `exists_baseOKNF`): on an accepted curve over `K` with `n ≥ 2`, some `x ∈ ℕ`
passes (off the roots of `exists_baseRootK`'s `Rp`, at both `deg π · d ≥ 2` and the fallback). -/
theorem exists_baseOKK (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ x : ℕ, baseOKK C B mc δ x = true := by
  obtain ⟨Rp, hRp, hR⟩ := exists_baseRootK C hn hl hA
  obtain ⟨x, hx⟩ := exists_nat_eval_ne_zeroK Rp hRp
  refine ⟨x, ?_⟩
  have hc := checkPres_presPolyK C hn (x : K)
  unfold baseOKK
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  have := (checkPres_sound _ _ hc).1
  exact hR x hx (presHomK _ _ hc) _ (yAOfK_root C hn (x : K) _ _ hc rfl)

/-- **`xASearchK`** (port of D7e `xASearch`): the least `x ∈ ℕ` passing `baseOKK` (`Nat.find`, no fuel). -/
def xASearchK (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) : ℕ :=
  Nat.find (exists_baseOKK C hn hl hA)

/-- **`xASearchK_spec`** (port of S10): the found `x` passes, its presentation passes `checkPres` (so `K′`, `ι` and
the base point exist), and no smaller `x` passes. -/
theorem xASearchK_spec (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    baseOKK C B mc δ (xASearchK C hn hl hA) = true ∧
      checkPres (presPolyK (fibFacK C (xASearchK C hn hl hA : K)))
        (ClassCBase.pres (presPolyK (fibFacK C (xASearchK C hn hl hA : K)))) = true ∧
      ∀ x < xASearchK C hn hl hA, baseOKK C B mc δ x = false :=
  ⟨Nat.find_spec (exists_baseOKK C hn hl hA), checkPres_presPolyK C hn _,
    fun x hx => by simpa using Nat.find_min (exists_baseOKK C hn hl hA) hx⟩

/-! ## The packaging -/

omit [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] in
/-- **A base point over `K′ = NF M`**: the presentation witness, its field fact, `ι : K →+* K′`, `x_A`, `y_A`. -/
structure BasePtK (K : Type) [Field K] where
  w : PresW
  hw : Fact (Irreducible (presField w).poly)
  ι : K →+* NF (presField w)
  xA : NF (presField w)
  yA : NF (presField w)

omit [PresComplete K] in
/-- The base point at `x` (behind its `checkPres`). -/
def basePtOfK (C : Curve K) (x : ℕ)
    (h : checkPres (presPolyK (fibFacK C (x : K))) (ClassCBase.pres (presPolyK (fibFacK C (x : K)))) = true) :
    BasePtK K :=
  ⟨_, (checkPres_sound _ _ h).1, presHomK _ _ h, (x : NF _), yAOfK (fibFacK C (x : K)) _⟩

/-- **The search's base point** (at `xASearchK`). -/
def baseSearchK (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) : BasePtK K :=
  basePtOfK C (xASearchK C hn hl hA) (xASearchK_spec C hn hl hA).2.1

/-- **`baseSearchK_spec`**: the search's base point passes `baseCheckC` on the curve mapped to its field `K′`, and
`K′` is finite-dimensional over ℚ (what `ratBranchC1K_ne_refused` and `ratBranchC1K_holds` ask of a base point). -/
theorem baseSearchK_spec (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    haveI := (baseSearchK C hn hl hA).hw
    baseCheckC (CM.mapC (baseSearchK C hn hl hA).ι C) (CM.mapB (baseSearchK C hn hl hA).ι B)
      (CM.mapMC (baseSearchK C hn hl hA).ι mc) δ (baseSearchK C hn hl hA).xA (baseSearchK C hn hl hA).yA
      (aOfY (CM.mapC (baseSearchK C hn hl hA).ι C) (CM.mapB (baseSearchK C hn hl hA).ι B)
        (baseSearchK C hn hl hA).xA (baseSearchK C hn hl hA).yA) = true ∧
      FiniteDimensional ℚ (NF (presField (baseSearchK C hn hl hA).w)) := by
  have := (baseSearchK C hn hl hA).hw
  refine ⟨?_, inferInstance⟩
  have h := (xASearchK_spec C hn hl hA).1
  unfold baseOKK at h
  rw [dite_eq_left_of_eq_true (eq_true (xASearchK_spec C hn hl hA).2.1)] at h
  exact h

/-- **`ratBranchC1K` at the search's base point** (`D′ = degOnePrimeNF` of `K′ = NF M`): what the genus ≥ 1 run passes
to the rational branch. -/
def ratBranchC1Ks (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) : AlgResult2K K inp :=
  haveI := (baseSearchK inp.C hn hl hA).hw
  ratBranchC1K inp B mc Bi mci δ hA (Risch.GC.K.degOnePrimeNF (presField (baseSearchK inp.C hn hl hA).w))
    (baseSearchK inp.C hn hl hA).ι (baseSearchK inp.C hn hl hA).xA (baseSearchK inp.C hn hl hA).yA

/-- **`ratBranchC1Ks` never refuses** on the run's path (`ratBranchC1K_ne_refused` with `baseSearchK_spec`). -/
theorem ratBranchC1Ks_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hone : mc.one.length ≤ inp.C.n) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) (why : Risch.AlgC.AlgRefuse) :
    ratBranchC1Ks inp B mc Bi mci δ hA hn hl ≠ .refused why := by
  have := (baseSearchK inp.C hn hl hA).hw
  exact ratBranchC1K_ne_refused inp hA hn hl hone hd hrat _ _ _ _ (baseSearchK_spec inp.C hn hl hA).1 why

/-- **`ratBranchC1Ks` is sound** (`ratBranchC1K_holds`; `K′ = NF M` is finite-dimensional over ℚ). -/
theorem ratBranchC1Ks_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hone : mc.one.length ≤ inp.C.n) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L] [Differential L] [Algebra K L]
    [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L) :
    (ratBranchC1Ks inp B mc Bi mci δ hA hn hl).Holds R := by
  have := (baseSearchK inp.C hn hl hA).hw
  exact ratBranchC1K_holds inp hA hn hl hone hd hrat _ _ _ _ Ck L R

end Risch.GK.C6c
