import Risch.Analytic.Tau

/-!
# ADR 0069 §29: form (b) for the Sq route, and the hyp real-part corollary

The interval reading of Sq's `integral` answers (ADR 0016/0017), in complex form plus a real part, as A6e-1 for Hyp:
along branches `Yᵢ` of `yᵢ² = Pᵢ` continued over an open preconnected `J ⊆ ℝ`, a checked certificate's log form is
one antiderivative on all of `J` up to locally constant jumps in `span_ℤ {2πi·c}` (A6e-C, `LogForm.lean`). Genus-0
components are read through the τ step (`Tau.lean`).

* **D-SA … D-SX** (§29.2): `SqAlong`, `sqSrcFn`, `ySFn`, `tauFn`, `compV`, `compT`, `sqV`, `sqTerms`, `FormRe`,
  `SqEAlong`, `SqRAlong`, `RAlongRe`, `SibSq`.
* **Sq-Z** `sq_hnz`, **Sq-H** `sq_along`: the entry point, for any checked certificate.
* **Sq-X** `sq_bridge_evX`, **Sq-E′** `sq_e_along`, **Sq-RE** `sq_e_formB`: at `routeExpr6`'s Sq answer.
* **Re-B** `formRe_of_formB`, **Sq-Re** `sq_e_formRe`, **Hyp-Re** `rAlong_re` and the six Hyp corollaries.

Definitions and statements signed off by the lead (ADR 0069 §29.11, 2026-12-17).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.Sqrt Risch.Interval Risch.Analytic.Tau Risch.HypK Risch.G0K Risch.Trig

/-! ## Definitions (§29.2) -/

/-- **D-SA.** `Y i` is a branch of `yᵢ² = Pᵢ` continued along `J`, for every radicand. -/
def SqAlong (P : List (Lvl 0)) (J : Set ℝ) (Y : ℕ → ℂ → ℂ) : Prop :=
  ∀ i < P.length, HypAlong (P.getD i 1) J (Y i)

/-- **D-SS.** The source integrand along the branches (`SqRealization.srcVal`, read along `Y`). -/
def sqSrcFn (inp : SqInput) (Y : ℕ → ℂ → ℂ) (z : ℂ) : ℂ := inp.src.eval z (fun i => Y i z)

/-- **D-SY.** `y_S = ∏_{i ∈ S} yᵢ` along the branches (`SqRealization.yS`). -/
def ySFn (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ((List.range P.length).map fun i => if n.testBit i then Y i z else 1).prod

/-- **D-ST.** A genus-0 component's coordinate `τ = Σ coord[i]·y_Sⁱ` along the branches (`sqCoord`). -/
def tauFn (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (coord : List (Lvl 0)) (z : ℂ) : ℂ :=
  (coord.zipIdx.map fun p => lvlFn p.1 z * ySFn P Y n z ^ p.2).sum

/-- **D-SV.** A component's algebraic part along the branches. -/
def compV (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : CompCert → ℂ → ℂ
  | .zero => fun _ => 0
  | .rat v _ _ => lvlFn v
  | .log w _ => fun z => lvlFn w z * ySFn P Y n z
  | .g0 _ _ coord v _ _ => fun z => lvlFn v (tauFn P Y n coord z)

/-- **D-SL.** A component's log terms along the branches: v1's in `x` (`rat`), HypB's pairs on `y_S` (`log`, the
nondegenerate ones, `nzB`), v1's in `t` read at `τ` (`g0`, `termsComp`). -/
def compT (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : CompCert → LTerms
  | .zero => []
  | .rat v logs roots => baseTerms (g := 0) ⟨v, logs, roots⟩
  | .log _ logs => (nzB logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * ySFn P Y n z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * ySFn P Y n z)]
  | .g0 _ _ coord v logs roots => termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) (tauFn P Y n coord)

/-- **D-SF.** An Sq certificate's log form along the branches: the sum over its components. -/
def sqV (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (c.comps.zipIdx.map fun p => compV inp.P Y p.2 p.1 z).sum

def sqTerms (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) : LTerms :=
  c.comps.zipIdx.flatMap fun p => compT inp.P Y p.2 p.1

/-- **D-RE.** The real reading of A6e-C's conclusion: a real antiderivative `F` of `G` on `J`, with
`F − Re(antiLF)` locally constant off `Z` and its differences the real parts of `jumpLF T`. -/
def FormRe (J : Set ℝ) (G : ℝ → ℝ) (V : ℂ → ℂ) (T : LTerms) : Prop :=
  let Z := exclLF V T J
  (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
  ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧
    ∀ ℓ, ContLogLF T J Z ℓ →
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re = F t - (antiLF V T ℓ t).re) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ j ∈ jumpLF T,
        (F t₂ - (antiLF V T ℓ t₂).re) - (F t₁ - (antiLF V T ℓ t₁).re) = j.re

/-- **D-SE.** The common conclusion of Sq-E′ (as `EAlong`). -/
def SqEAlong (inp : SqInput) (e : Expr) (J : Set ℝ) : Prop :=
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    sqSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)

/-- **D-SR.** The common conclusion of Sq-RE (as `RAlong`). -/
def SqRAlong (inp : SqInput) (e : Expr) (J : Set ℝ) (c : SqCert) : Prop :=
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
    FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)

/-- **D-RR.** `RAlong`'s real reading (Hyp's six headlines). -/
def RAlongRe (inp : HypInput) (e : Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) : Prop :=
  ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ FormRe J (fun t => realValAt t e) (VT Y).1 (VT Y).2

/-- **D-SX.** The hypothesis Sq's bridge sibling meets (as `SibHyp`). -/
def SibSq (inp : SqInput) (e : Expr) : Prop :=
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp ℂ K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X

/-! ## Root indices below `k` (helpers) -/

/-- Every root index in `v` is below `k`. -/
def YBound (k : ℕ) : XYkExpr → Prop
  | .x => True
  | .y i => i < k
  | .rat _ => True
  | .add a b => YBound k a ∧ YBound k b
  | .neg a => YBound k a
  | .mul a b => YBound k a ∧ YBound k b
  | .inv a => YBound k a
  | .pow a _ => YBound k a

theorem eval_congr_yBound {L : Type*} [Field L] (x : L) {y y' : ℕ → L} {k : ℕ} (h : ∀ i < k, y i = y' i) :
    ∀ v : XYkExpr, YBound k v → v.eval x y = v.eval x y'
  | .x, _ => rfl
  | .y i, hv => h i hv
  | .rat _, _ => rfl
  | .add a b, hv => by
    simp only [XYkExpr.eval]; rw [eval_congr_yBound x h a hv.1, eval_congr_yBound x h b hv.2]
  | .neg a, hv => by simp only [XYkExpr.eval]; rw [eval_congr_yBound x h a hv]
  | .mul a b, hv => by
    simp only [XYkExpr.eval]; rw [eval_congr_yBound x h a hv.1, eval_congr_yBound x h b hv.2]
  | .inv a, hv => by simp only [XYkExpr.eval]; rw [eval_congr_yBound x h a hv]
  | .pow a _, hv => by simp only [XYkExpr.eval]; rw [eval_congr_yBound x h a hv]

theorem toMQ_yBound (P : List (Lvl 0)) : ∀ (v : XYkExpr) {u : List (Lvl 0)}, toMQ P v = some u → YBound P.length v
  | .x, _, _ => trivial
  | .y i, _, h => by
    simp only [toMQ] at h
    split_ifs at h with hi
    exact hi
  | .rat _, _, _ => trivial
  | .add a b, _, h => by
    simp only [toMQ, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, -⟩ := h
    exact ⟨toMQ_yBound P a hu, toMQ_yBound P b hv⟩
  | .neg a, _, h => by
    simp only [toMQ, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h
    exact toMQ_yBound P a hu
  | .mul a b, _, h => by
    simp only [toMQ, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, -⟩ := h
    exact ⟨toMQ_yBound P a hu, toMQ_yBound P b hv⟩
  | .inv a, _, h => by
    simp only [toMQ, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h
    exact toMQ_yBound P a hu
  | .pow a _, _, h => by
    simp only [toMQ, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h
    exact toMQ_yBound P a hu

theorem checkSrcQ_yBound {inp : SqInput} (h : checkSrcQ inp = true) : YBound inp.P.length inp.src := by
  simp only [checkSrcQ, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · exact toMQ_yBound _ _ (by assumption)
  · exact absurd h Bool.false_ne_true

/-! ## Germs along the branches -/

theorem GermOf.list_prod {z : ℂ} {α : Type*} (l : List α) {F : α → ℂ → ℂ} {A : α → M z}
    (h : ∀ x ∈ l, GermOf z (F x) (A x)) :
    GermOf z (fun w => (l.map fun x => F x w).prod) (l.map A).prod := by
  induction l with
  | nil =>
    refine (GermOf.const (z := z) 1).congr_val ?_ |>.congr fun _ => by simp
    simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The source expression along `Y`: its germ is the expression read at `(X, y)`. -/
theorem germ_srcK {z : ℂ} {Y : ℕ → ℂ → ℂ} {y : ℕ → M z} (hY : ∀ i, GermOf z (Y i) (y i)) (v : XYkExpr) :
    GermOf z (fun w => v.eval w (fun i => Y i w)) (v.eval (Analytic.X z) y) := by
  induction v with
  | x => exact GermOf.X
  | y i => exact hY i
  | rat q => exact GermOf.ratCast q
  | add a b iha ihb => exact iha.add ihb
  | neg a iha => exact iha.neg
  | mul a b iha ihb => exact iha.mul ihb
  | inv a iha => exact iha.inv
  | pow a n iha => exact iha.pow n

theorem germ_ySFn {z : ℂ} {P : List (Lvl 0)} {Y : ℕ → ℂ → ℂ} {y : ℕ → M z}
    (hY : ∀ i < P.length, GermOf z (Y i) (y i)) (n : ℕ) :
    GermOf z (ySFn P Y n) (((List.range P.length).map fun i => if n.testBit i then y i else 1).prod) :=
  GermOf.list_prod _ fun i hi => by
    by_cases hb : n.testBit i
    · simp only [hb, ite_true]; exact hY i (List.mem_range.1 hi)
    · simp only [hb]; exact GermOf.ratCast (z := z) 1 |>.congr_val (by simp) |>.congr fun _ => by simp

theorem germ_tauFn {z : ℂ} (φ : Lvl 0 →+* M z) (hx : φ (Lvl.x 0) = Analytic.X z) {P : List (Lvl 0)}
    {Y : ℕ → ℂ → ℂ} {n : ℕ} {yS : M z} (hyS : GermOf z (ySFn P Y n) yS) (coord : List (Lvl 0)) :
    GermOf z (tauFn P Y n coord) ((coord.zipIdx.map fun p => φ p.1 * yS ^ p.2).sum) :=
  GermOf.list_sum _ fun p _ => (germ_lvlFn φ hx p.1).mul (hyS.pow p.2)

/-! ## The realization `ℂ(X, y₀, …, y_{k−1})` -/

section Real

variable {L : Type} [Field L] [Differential L] [Algebra ℂ L]

set_option linter.unusedVariables false in
/-- **The realization** (`sq_bridge`'s construction, with `ev` and the `yᵢ` given): in any differential field over
`ℂ` with constants `ℂ`, a differential `ev` reading `x` as `X` (`X′ = 1`) and `yᵢ` with `yᵢ² = ev Pᵢ` give a
`D`-stable `K = ℂ(X, y₀, …, y_{k−1})` and an Sq realization in `K` with `ev` and the `yᵢ`. -/
theorem sqReal_of (inp : SqInput) (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) (ev : Lvl 0 →+* L)
    (hevD : ∀ a, ev ((Tower.base : Tower 0).D a) = (ev a)′) (X : L) (hevx : ev (Lvl.x 0) = X) (hX : X′ = 1)
    (y : ℕ → L) (hrad : ∀ i < inp.P.length, y i ^ 2 = ev (inp.P.getD i 1)) :
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp ℂ K, (∀ a, ((R.ev a : K) : L) = ev a) ∧
        (∀ i < inp.P.length, ((R.y i : K) : L) = y i) ∧ ∀ i, inp.P.length ≤ i → R.y i = 0 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  set k := inp.P.length with hkdef
  let _ : Differential ℂ := ⟨0⟩
  have : DifferentialAlgebra ℂ L := ⟨fun c => by
    change (algebraMap ℂ L c)′ = algebraMap ℂ L ((0 : Derivation ℤ ℂ ℂ) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  set K := IntermediateField.adjoin ℂ (insert X (y '' Set.Iio k)) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
  have hyK : ∀ i < k, y i ∈ K := fun i hi =>
    IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hy' : ∀ i < k, (y i)′ ∈ K := by
    intro i hi
    by_cases hy0 : y i = 0
    · rw [hy0, map_zero]; exact K.zero_mem
    have hyd : (y i)′ = ev (Tower.base.D (inp.P.getD i 1)) / (2 * y i) := by
      have hd := congrArg (fun z => z′) (hrad i hi)
      rw [pow_two, Derivation.leibniz, smul_eq_mul, ← hevD] at hd
      have h2 : (2 : L) * y i ≠ 0 := mul_ne_zero two_ne_zero hy0
      rw [eq_div_iff h2]
      linear_combination hd
    rw [hyd]
    exact K.div_mem (hevK _) (K.mul_mem (by simp) (hyK i hi))
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | ⟨i, hi, rfl⟩)
    · rw [hX]; exact K.one_mem
    · exact hy' i hi)
  let _ : Differential K := restrictDifferential K hK
  let evK : Lvl 0 →+* K := ev.codRestrict K hevK
  let yK : ℕ → K := fun i => if h : i < k then ⟨y i, hyK i h⟩ else 0
  have hyK' : ∀ i < k, ((yK i : K) : L) = y i := fun i hi => by simp [yK, hi]
  have hgenK : IntermediateField.adjoin ℂ (Set.range evK ∪ (fun i => yK i) '' {i | i < inp.P.length}) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin ℂ
        (Set.range evK ∪ (fun i => yK i) '' {i | i < inp.P.length})) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin ℂ (K.val '' (Set.range evK ∪ (fun i => yK i) ''
          {i | i < inp.P.length})) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro w (rfl | ⟨i, hi, rfl⟩)
        · exact IntermediateField.subset_adjoin ℂ _
            ⟨evK (Lvl.x 0), Or.inl ⟨_, rfl⟩, by simp [evK, hevx]⟩
        · exact IntermediateField.subset_adjoin ℂ _ ⟨yK i, Or.inr ⟨i, hi, rfl⟩, hyK' i hi⟩
      exact hsub z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw
  refine ⟨K, hK,
    { ev := evK
      y := yK
      x_deriv := Subtype.ext (by
        change (ev (Lvl.x 0))′ = 1
        rw [hevx, hX])
      rad := fun i hi => Subtype.ext (by
        change ((yK i : K) : L) ^ 2 = ev (inp.P.getD i 1)
        rw [hyK' i hi]; exact hrad i hi)
      const := fun c' => Subtype.ext (by
        change (algebraMap ℂ L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }, fun _ => rfl, hyK', fun i hi => by simp [yK, show ¬ i < k by omega]⟩

end Real

/-- **The realization along the branches, at a point.** -/
theorem sqReal_germ (inp : SqInput) {z : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) z ∧ ∀ᶠ w in 𝓝 z, Y i w ^ 2 = lvlFn (inp.P.getD i 1) w) :
    ∃ ev : Lvl 0 →+* M z, ev (Lvl.x 0) = Analytic.X z ∧
    ∃ (K : IntermediateField ℂ (M z)) (hK : ∀ w ∈ K, w′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp ℂ K, (∀ a, ((R.ev a : K) : M z) = ev a) ∧
        ∀ i < inp.P.length, GermOf z (Y i) ((R.y i : K) : M z) := by
  classical
  obtain ⟨ev, hevD, hevx⟩ := exists_base (Analytic.X z) (X_deriv z)
  let y : ℕ → M z := fun i => if h : i < inp.P.length then mk z (Y i) (hY i h).1.meromorphicAt else 0
  have hrad : ∀ i < inp.P.length, y i ^ 2 = ev (inp.P.getD i 1) := by
    intro i hi
    have h1 : GermOf z (fun w => Y i w ^ 2) (mk z (Y i) (hY i hi).1.meromorphicAt ^ 2) :=
      (GermOf.of_analytic (hY i hi).1).pow 2
    obtain ⟨hm, h2⟩ := germ_lvlFn ev hevx (inp.P.getD i 1)
    obtain ⟨hm1, h1⟩ := h1
    simp only [y, hi, dite_true]
    rw [h1, h2, mk_eq_mk]
    exact (hY i hi).2.filter_mono nhdsWithin_le_nhds
  obtain ⟨K, hK, R, hRev, hRy, -⟩ := sqReal_of inp (const_deriv z)
    (fun w hw => by obtain ⟨c, hc⟩ := constants z w hw; exact ⟨c, hc⟩) ev hevD (Analytic.X z) hevx
    (X_deriv z) y hrad
  refine ⟨ev, hevx, K, hK, R, hRev, fun i hi => ?_⟩
  rw [hRy i hi]
  simp only [y, hi, dite_true]
  exact GermOf.of_analytic (hY i hi).1

/-! ## A genus-0 component's coordinate is not constant (`checkParam`) -/

/-- `g0_identity`'s hom (ADR 0016 Q3): from `checkParam`, a ring hom `ψ : ℚ(x) → L` reading `x` as the coordinate
`τ = Σ coord[i]·y_Sⁱ` and `X` as the realization's `x`. -/
theorem param_hom {L : Type} [Field L] [Differential L] [Algebra ℂ L] {inp : SqInput} (R : SqRealization inp ℂ L)
    {n : ℕ} {X Y : Lvl 0} {coord : List (Lvl 0)} (hp : checkParam (compG0 inp n coord) ⟨X, Y⟩ = true) :
    ∃ ψ : Lvl 0 →+* L, ψ (Lvl.x 0) = (coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum ∧
      ψ X = R.ev (Lvl.x 0) := by
  classical
  obtain ⟨hu, hP⟩ := checkParam_isParam hp
  change IsParam 2 (toR0 (Risch.Sqrt.radProd inp.P n)) (coord.map toR0) (toR0 X) (toR0 Y) hu at hP
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have he : ∀ g, e g = toR0 g := fun _ => rfl
  let ev' : RatFunc ℚ →+* L := R.ev.comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toR0 g) = R.ev g := fun g => by simp [ev', ← he]
  have hy : R.yS n ^ 2 = ev' (toR0 (Risch.Sqrt.radProd inp.P n)) := by rw [hev']; exact R.yS_sq n
  let _ := Fact.mk hP.irreducible
  have hyev : (Polynomial.X ^ 2 - Polynomial.C (toR0 (Risch.Sqrt.radProd inp.P n)) : (RatFunc ℚ)[X]).eval₂ ev'
      (R.yS n) = 0 := by simp [hy]
  let χ := AdjoinRoot.lift ev' (R.yS n) hyev
  let ψ' : RatFunc ℚ →+* L := χ.comp hP.equiv.symm.toRingHom
  have hψX : ψ' RatFunc.X = coordVal ev' (coord.map toR0) (R.yS n) := by
    show χ (hP.equiv.symm RatFunc.X) = _
    rw [(RingEquiv.symm_apply_eq _).mpr hP.equiv_coord.symm, coordVal_map, AdjoinRoot.lift_root]
    congr 1
    ext z; simp [χ]
  have hC : ∀ c, ev' (RatFunc.C c) = ψ' (RatFunc.C c) := fun q =>
    congrArg (fun F : ℚ →+* L => F q) (RingHom.ext_rat (ev'.comp RatFunc.C) (ψ'.comp RatFunc.C))
  obtain ⟨hψu, -⟩ := hP.realize ev' ψ' (R.yS n) hC hy hψX
  refine ⟨ψ'.comp toR0, ?_, ?_⟩
  · show ψ' (toR0 (Lvl.x 0)) = _
    rw [toR0_x, hψX, coordVal, List.zipIdx_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => by simp [hev'])
  · show ψ' (toR0 X) = _
    rw [hψu, ← toR0_x, hev']

/-- A ring hom out of `ℚ(x)` reading some `X` as the germ `X` reads `x` as a non-constant germ. -/
theorem tau_not_const {z : ℂ} (ψ : Lvl 0 →+* M z) {X : Lvl 0} (hX : ψ X = Analytic.X z) :
    ψ (Lvl.x 0) ∉ (algebraMap ℂ (M z)).range := by
  rintro ⟨c, hc⟩
  apply Analytic.X_not_const z
  rw [← hX, hom_eq_eval₂ ψ X, ← hc]
  have hq : algebraMap ℚ (M z) = (algebraMap ℂ (M z)).comp (algebraMap ℚ ℂ) := RingHom.ext_rat _ _
  refine ⟨(eRF X).num.eval₂ (algebraMap ℚ ℂ) c / (eRF X).denom.eval₂ (algebraMap ℚ ℂ) c, ?_⟩
  rw [map_div₀, hq, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂]

/-! ## A component's germs along the branches -/

section Comp

variable {z : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z)
  (hι : ∀ a : K, ι a′ = (ι a)′)

include hι in
/-- `certValAt` commutes with an embedding commuting with `′`. -/
theorem certValAt_map (τ : K) (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) :
    ι (Risch.Sqrt.certValAt ℂ τ v logs roots) = Risch.Sqrt.certValAt ℂ (ι τ) v logs roots := by
  classical
  simp only [Risch.Sqrt.certValAt, map_add, hι, map_list_sum, List.map_map, Risch.Analytic.AC2.map_evalAt ι]
  congr 2
  · refine congrArg List.sum (List.map_congr_left fun cu _ => ?_)
    simp only [Function.comp_apply, map_mul, AlgHom.commutes, Risch.Analytic.Alg.map_logDeriv ι hι,
      Risch.Analytic.AC2.map_evalAt ι]
  · refine List.map_congr_left fun rs _ => ?_
    simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, Risch.Analytic.Alg.map_logDeriv ι hι,
      Polynomial.sum_def, map_pow, Risch.Analytic.AC2.map_evalAt ι]

/-- The pair terms' sum, as in `pair_sum_eq`, filtered by `nzB`. -/
theorem sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

variable {inp : SqInput} (R : SqRealization inp ℂ K) (ev : Lvl 0 →+* M z) (hevx : ev (Lvl.x 0) = Analytic.X z)
  (hRev : ∀ a, ι (R.ev a) = ev a) {Y : ℕ → ℂ → ℂ} (hY : ∀ i < inp.P.length, GermOf z (Y i) (ι (R.y i)))

include hY in
theorem germ_yS (n : ℕ) : GermOf z (ySFn inp.P Y n) (ι (R.yS n)) := by
  refine (germ_ySFn hY n).congr_val ?_
  simp only [SqRealization.yS, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => by by_cases hb : n.testBit i <;> simp [hb])

include hevx hRev hY in
/-- A genus-0 component's coordinate along the branches: its germ is `ι τ` (the realization's coordinate), which is
not constant (`param_hom`, `tau_not_const`). -/
theorem germ_tau {n : ℕ} {X Y' : Lvl 0} {coord : List (Lvl 0)}
    (hp : checkParam (compG0 inp n coord) ⟨X, Y'⟩ = true) :
    GermOf z (tauFn inp.P Y n coord) (ι (coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum) ∧
      ι (coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum ∉ (algebraMap ℂ (M z)).range := by
  obtain ⟨ψ, hψx, hψX⟩ := param_hom R hp
  refine ⟨(germ_tauFn ev hevx (germ_yS ι R hY n) coord).congr_val ?_, ?_⟩
  · simp only [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => by simp [hRev])
  · have h1 := tau_not_const (ι.toRingHom.comp ψ) (X := X) (by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψX, hRev, hevx])
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψx] using h1

include hι hevx hRev hY in
/-- **A component's germs.** For a checked component, its algebraic part has some germ `A`, and its log terms' sum
`Σ c·U′/U` has the germ `ι(compVal) − A′`. -/
theorem germ_comp {n : ℕ} {cc : CompCert} (hc : checkComp inp n cc = true) :
    ∃ A : M z, GermOf z (compV inp.P Y n cc) A ∧
      GermOf z (fun w => ((compT inp.P Y n cc).map fun cu => cu.1 * logDeriv cu.2 w).sum)
        (ι (R.compVal n cc) - A′) := by
  classical
  have hcomp : ι.toRingHom.comp R.ev = ev := RingHom.ext hRev
  have hyS := germ_yS ι R hY n
  cases cc with
  | zero =>
    refine ⟨0, GermOf.zero, (GermOf.zero (z := z)).congr (fun w => by simp [compT]) |>.congr_val ?_⟩
    simp [SqRealization.compVal]
  | rat v logs roots =>
    refine ⟨ev v, germ_lvlFn ev hevx v, (germ_certVal ev hevx (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0)).congr_val ?_⟩
    rw [SqRealization.compVal, certVal_map ι hι, hcomp]
  | log w logs =>
    refine ⟨ev w * ι (R.yS n), (germ_lvlFn ev hevx w).mul hyS, ?_⟩
    have hpair : GermOf z (fun u => ((nzB logs).map fun l => ((l.c : ℚ) : ℂ) *
          (logDeriv (fun z => lvlFn l.a z + lvlFn l.b z * ySFn inp.P Y n z) u -
            logDeriv (fun z => lvlFn l.a z - lvlFn l.b z * ySFn inp.P Y n z) u)).sum)
        ((nzB logs).map fun l => ((l.c : ℚ) : M z) *
          (Differential.logDeriv (ev l.a + ev l.b * ι (R.yS n)) -
            Differential.logDeriv (ev l.a - ev l.b * ι (R.yS n)))).sum :=
      GermOf.list_sum _ fun l _ => (GermOf.ratCast l.c).mul
        (((germ_lvlFn ev hevx l.a).add ((germ_lvlFn ev hevx l.b).mul hyS)).logDeriv.sub
          ((germ_lvlFn ev hevx l.a).sub ((germ_lvlFn ev hevx l.b).mul hyS)).logDeriv)
    refine (hpair.congr fun u => ?_).congr_val ?_
    · simp only [compT]
      rw [pair_sum_eq]
    · have hA : ev w * ι (R.yS n) = ι (R.ev w * R.yS n) := by rw [map_mul, hRev]
      rw [SqRealization.compVal, hA, map_add, hι, add_sub_cancel_left, map_list_sum, List.map_map,
        sum_map_filter_of_zero logs
          (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
          have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
          rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq])]
      simp only [nzB]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      simp only [Function.comp_apply, map_mul, map_ratCast, map_sub, Risch.Analytic.Alg.map_logDeriv ι hι,
        map_add, hRev]
  | g0 X Y' coord v logs roots =>
    simp only [checkComp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨-, -⟩, hp⟩, -⟩ := hc
    obtain ⟨hτ, ht⟩ := germ_tau ι R ev hevx hRev hY hp
    obtain ⟨φ, hφx, hev⟩ := evalAt_eq_hom ht
    have hτ' : GermOf z (tauFn inp.P Y n coord) (φ (Lvl.x 0)) := hφx ▸ hτ
    refine ⟨φ v, germ_lvlFn_comp φ hτ' v,
      (germ_certVal_comp φ hτ' (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0)).congr_val ?_⟩
    rw [SqRealization.compVal, certValAt_map ι hι, certValAt_eq_certVal φ hev]

end Comp

/-! ## The identity at a point -/

theorem sum_add_sub {α : Type*} {B : Type*} [AddCommGroup B] (l : List α) (f g : α → B) :
    (l.map f).sum + (l.map fun p => g p - f p).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; abel

/-- **The germs at a point.** For a checked certificate and branches at `z`: the log form's algebraic part has some
germ `A`, the log terms' sum the germ `s − A′`, and the source the germ `s` (`s` the source's value in the
realization along the branches). -/
theorem sq_germs {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {z : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) z ∧ ∀ᶠ w in 𝓝 z, Y i w ^ 2 = lvlFn (inp.P.getD i 1) w) :
    ∃ A s : M z, GermOf z (sqV inp c Y) A ∧
      GermOf z (fun w => ((sqTerms inp c Y).map fun cu => cu.1 * logDeriv cu.2 w).sum) (s - A′) ∧
      GermOf z (sqSrcFn inp Y) s := by
  classical
  obtain ⟨ev, hevx, Kf, hK, R, hRev, hRy⟩ := sqReal_germ inp hY
  let _ : Differential Kf := restrictDifferential Kf hK
  have hι : ∀ a : Kf, Kf.val a′ = (Kf.val a)′ := fun _ => rfl
  have h' := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨-, hs⟩, ha⟩ := h'
  simp only [checkAllComps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ha
  obtain ⟨-, hall⟩ := ha
  set l := c.comps.zipIdx
  have hcomp : ∀ p ∈ l, ∃ A : M z, GermOf z (compV inp.P Y p.2 p.1) A ∧
      GermOf z (fun w => ((compT inp.P Y p.2 p.1).map fun cu => cu.1 * logDeriv cu.2 w).sum)
        (Kf.val (R.compVal p.2 p.1) - A′) := fun p hp =>
    germ_comp Kf.val hι R ev hevx hRev hRy (hall p hp)
  let A : CompCert × ℕ → M z := fun p => (if hp : p ∈ l then (hcomp p hp).choose else 0)
  have hA : ∀ p ∈ l, GermOf z (compV inp.P Y p.2 p.1) (A p) ∧
      GermOf z (fun w => ((compT inp.P Y p.2 p.1).map fun cu => cu.1 * logDeriv cu.2 w).sum)
        (Kf.val (R.compVal p.2 p.1) - (A p)′) := fun p hp => by
    simp only [A, hp, dite_true]; exact (hcomp p hp).choose_spec
  refine ⟨(l.map A).sum, Kf.val R.srcVal, GermOf.list_sum l fun p hp => (hA p hp).1, ?_, ?_⟩
  · refine ((GermOf.list_sum l fun p hp => (hA p hp).2).congr fun w => ?_).congr_val ?_
    · simp only [sqTerms, sum_flatMap_map]; rfl
    · rw [rischSq_integral_holds h R, map_list_sum, List.map_map, map_list_sum, List.map_map]
      exact eq_sub_of_add_eq' (sum_add_sub l _ _)
  · -- the source, along the branches below `k`
    have hb := checkSrcQ_yBound hs
    let Y0 : ℕ → ℂ → ℂ := fun i => if i < inp.P.length then Y i else fun _ => 0
    let y0 : ℕ → M z := fun i => if i < inp.P.length then Kf.val (R.y i) else 0
    have hY0 : ∀ i, GermOf z (Y0 i) (y0 i) := fun i => by
      by_cases hi : i < inp.P.length
      · simp only [Y0, y0, hi, ite_true]; exact hRy i hi
      · simp only [Y0, y0, hi, ite_false]; exact GermOf.zero
    refine ((germ_srcK hY0 inp.src).congr fun w => ?_).congr_val ?_
    · exact eval_congr_yBound w (fun i hi => by simp [Y0, hi]) _ hb
    · have h1 := XYkExpr.eval_map Kf.val.toRingHom (R.ev (Lvl.x 0)) R.y inp.src
      have h2 : Kf.val.toRingHom (R.ev (Lvl.x 0)) = Analytic.X z := by
        exact (hRev _).trans hevx
      show inp.src.eval (Analytic.X z) y0 = Kf.val.toRingHom (inp.src.eval (R.ev (Lvl.x 0)) R.y)
      rw [h1, h2]
      exact eval_congr_yBound _ (fun i hi => by simp [y0, hi]) _ hb

/-- The identity at a point: `g = V′ + Σ c·U′/U` on a punctured neighbourhood. -/
theorem sq_hid {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {z : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) z ∧ ∀ᶠ w in 𝓝 z, Y i w ^ 2 = lvlFn (inp.P.getD i 1) w) :
    MeromorphicAt (sqV inp c Y) z ∧
      sqSrcFn inp Y =ᶠ[𝓝[≠] z] fun w => deriv (sqV inp c Y) w +
        ((sqTerms inp c Y).map fun cu => cu.1 * logDeriv cu.2 w).sum := by
  obtain ⟨A, s, hV, hT, hS⟩ := sq_germs h hY
  exact ⟨hV.mero, hS.eventuallyEq ((hV.deriv.add hT).congr_val (by abel))⟩

/-! ## Sq-Z and Sq-H -/

/-- A checked component's log terms, at a point where the `Yᵢ` are branches: meromorphic, not identically zero. -/
theorem comp_hnz_terms {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn : n < 2 ^ inp.P.length) {cc : CompCert} (hc : checkComp inp n cc = true) {z : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) z ∧ ∀ᶠ w in 𝓝 z, Y i w ^ 2 = lvlFn (inp.P.getD i 1) w) :
    ∀ cu ∈ compT inp.P Y n cc, MeromorphicAt cu.2 z ∧ ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 := by
  classical
  obtain ⟨ev, hevx, Kf, hK, R, hRev, hRy⟩ := sqReal_germ inp hY
  let _ : Differential Kf := restrictDifferential Kf hK
  have hyS := germ_yS Kf.val R hRy n
  intro cu hcu
  cases cc with
  | zero => simp [compT] at hcu
  | rat v logs roots =>
    simp only [checkComp, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨-, hct⟩ := hc
    refine ⟨baseTerms_mero _ cu hcu z, ?_⟩
    rcases mem_baseTerms.1 hcu with ⟨cv, hcv, rfl⟩ | ⟨rs, hrs, α, hα, rfl⟩
    · exact (germ_lvlFn ev hevx cv.2).frequently_ne (logArg_ne_zero _ hct ev cv hcv)
    · exact (germ_rootFn ev hevx rs α).frequently_ne (rootArg_ne_zero z _ hct ev rs hrs α hα)
  | log w logs =>
    simp only [checkComp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨hn0, -⟩ := hc
    obtain ⟨l, hl, hcu'⟩ := List.mem_flatMap.1 hcu
    have hab : ¬ (l.a = 0 ∧ l.b = 0) := by
      have := (List.mem_filter.mp hl).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact fun h => this.1.2 h.1
    have hnorm := R.norm_ne_zero hi hn0 hn hab
    have hp : Kf.val (R.ev l.a + R.ev l.b * R.yS n) ≠ 0 := (map_ne_zero Kf.val).2 (left_ne_zero_of_mul hnorm)
    have hm : Kf.val (R.ev l.a - R.ev l.b * R.yS n) ≠ 0 := (map_ne_zero Kf.val).2 (right_ne_zero_of_mul hnorm)
    have hRev' : ∀ a, Kf.val (R.ev a) = ev a := hRev
    rw [map_add, map_mul, hRev', hRev'] at hp
    rw [map_sub, map_mul, hRev', hRev'] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu'
    rcases hcu' with rfl | rfl
    · have hg := (germ_lvlFn ev hevx l.a).add ((germ_lvlFn ev hevx l.b).mul hyS)
      exact ⟨hg.mero, hg.frequently_ne hp⟩
    · have hg := (germ_lvlFn ev hevx l.a).sub ((germ_lvlFn ev hevx l.b).mul hyS)
      exact ⟨hg.mero, hg.frequently_ne hm⟩
  | g0 X Y' coord v logs roots =>
    simp only [checkComp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨-, -⟩, hp⟩, hct⟩ := hc
    obtain ⟨hτ, ht⟩ := germ_tau Kf.val R ev hevx hRev hRy hp
    have hτm := hτ.mero
    have hnc := nonConst_of_germ hτ ht
    refine ⟨baseTerms_comp_mero _ hτm cu hcu, ?_⟩
    obtain ⟨cv, hcv, rfl⟩ := mem_termsComp.1 hcu
    rcases mem_baseTerms.1 hcv with ⟨cw, hcw, rfl⟩ | ⟨rs, hrs, α, hα, rfl⟩
    · obtain ⟨p, q, hq, hpq⟩ := lvlFn_rational cw.2
      exact (comp_hnz' hτm hnc ⟨p, q, hq, fun z _ => hpq z⟩
        ⟨z, (germ_lvlFn ev hevx cw.2).frequently_ne (logArg_ne_zero _ hct ev cw hcw)⟩).frequently
    · exact (comp_hnz' hτm hnc (rootFn_rational' rs α)
        ⟨z, (germ_rootFn ev hevx rs α).frequently_ne (rootArg_ne_zero z _ hct ev rs hrs α hα)⟩).frequently

/-- **Sq-Z.** For a checked `integral` certificate, at any point where the `Yᵢ` are branches, no log term of the
form is identically zero nearby (discharges A6e-C's `hnz`; for `g0` components through τ-N). -/
theorem sq_hnz {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {t : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) t ∧ ∀ᶠ z in 𝓝 t, Y i z ^ 2 = lvlFn (inp.P.getD i 1) z) :
    ∀ cu ∈ sqTerms inp c Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, -⟩, ha⟩ := h
  simp only [checkAllComps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hlen, hall⟩ := ha
  intro cu hcu
  obtain ⟨p, hp, hcu⟩ := List.mem_flatMap.1 hcu
  have hpn : p.2 < c.comps.length := by
    have := List.mem_zipIdx hp
    omega
  exact comp_hnz_terms hi (hlen ▸ hpn) (hall p hp) hY cu hcu

/-- **Sq-H.** For a checked `integral` certificate, any open preconnected `J`, any branches continued along `J` on
which the source integrand is analytic: A6e-C's conclusion for `sqSrcFn inp Y` and the log form
`(sqV inp c Y, sqTerms inp c Y)`. -/
theorem sq_along {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℕ → ℂ → ℂ} (hY : SqAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (sqSrcFn inp Y) t) :
    FormB J (sqSrcFn inp Y) (sqV inp c Y) (sqTerms inp c Y) :=
  logForm_along hJo hJc hsrc (fun t ht => (sq_hid h fun i hi => hY i hi t ht).1)
    (fun cu hcu t ht => ⟨(sq_hnz h (fun i hi => hY i hi t ht) cu hcu).1,
      order_ne_top_of_frequently (sq_hnz h (fun i hi => hY i hi t ht) cu hcu).1
        (sq_hnz h (fun i hi => hY i hi t ht) cu hcu).2⟩)
    (fun t ht => (sq_hid h fun i hi => hY i hi t ht).2)

/-! ## Sq-X: the bridge sibling -/

theorem zpowXYk_yBound {k : ℕ} {v : XYkExpr} (hv : YBound k v) (n : ℤ) : YBound k (zpowXYk v n) := by
  unfold zpowXYk; split_ifs <;> exact hv

/-- `toXYk`'s source mentions only its own roots. -/
theorem trk_yBound (rads : List Expr) : ∀ (e : Expr) {v : XYkExpr}, trk rads e = some v → YBound rads.length v := by
  intro e
  induction e with
  | x => intro v h; simp only [trk, Option.some.injEq] at h; subst h; trivial
  | rat q => intro v h; simp only [trk, Option.some.injEq] at h; subst h; trivial
  | add a b iha ihb =>
    intro v h
    simp only [trk, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    exact ⟨iha hu, ihb hw⟩
  | mul a b iha ihb =>
    intro v h
    simp only [trk, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    exact ⟨iha hu, ihb hw⟩
  | neg a iha =>
    intro v h
    simp only [trk, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact iha (v := u) hu
  | inv a iha =>
    intro v h
    simp only [trk, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact iha (v := u) hu
  | zpow a k iha =>
    intro v h
    simp only [trk, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact zpowXYk_yBound (iha hu) k
  | exp a _ =>
    intro v h
    simp only [trk] at h
    split at h
    · simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, h⟩ := h
      split_ifs at h
      simp only [pure, Option.some.injEq] at h
      subst h
      exact zpowXYk_yBound (k := rads.length) (v := .y i) (idxOf?_spec hi).1 _
    · exact absurd h (by simp)
  | log a _ => intro v h; simp [trk] at h

theorem toXYk_yBound {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) : YBound p.P.length p.src := by
  unfold toXYk at hp
  simp only [Bind.bind, Option.bind_eq_some_iff] at hp
  obtain ⟨rads, -, hp⟩ := hp
  split_ifs at hp
  simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨P, hP, src, hsrc, rfl⟩ := hp
  rw [(mapM_getElem? _ rads P hP).1]
  exact trk_yBound rads e hsrc

/-- **Sq-X.** `sq_bridge`'s existence half, with the realization reading `x` as `X`. -/
theorem sq_bridge_evX {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored) :
    SibSq (p.toSq s) e := by
  intro L _ _ _ hconst hC S X hX _ hdef
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  obtain ⟨y, ℓ, hbeyond, hrad, -, -, hf, -, -⟩ := toXYk_sound_explicit e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  obtain ⟨K, hK, R, hRev, hRy, hR0⟩ :=
    sqReal_of (p.toSq s) hconst hC ev hevD X hevx hX y (fun i hi => hrad i hi ev hevx)
  let _ : Differential K := restrictDifferential K hK
  refine ⟨K, hK, R, by rw [hRev, hevx], ?_⟩
  have h1 := XYkExpr.eval_map K.val.toRingHom (R.ev (Lvl.x 0)) R.y (p.toSq s).src
  have hy : (fun i => K.val.toRingHom (R.y i)) = y := by
    funext i
    by_cases hi : i < p.P.length
    · exact hRy i hi
    · rw [hR0 i (by simp only [XYkProblem.toSq]; omega), map_zero, (hbeyond i (by omega)).1]
  calc ((R.srcVal : K) : L)
      = K.val.toRingHom ((p.toSq s).src.eval (R.ev (Lvl.x 0)) R.y) := rfl
    _ = (p.toSq s).src.eval (K.val.toRingHom (R.ev (Lvl.x 0))) (fun i => K.val.toRingHom (R.y i)) := h1
    _ = p.src.eval X y := by
        rw [hy, show K.val.toRingHom (R.ev (Lvl.x 0)) = X from (hRev _).trans hevx]; rfl
    _ = e.eval S X := hf

/-! ## Sq-E′: the sign, fixed at one point -/

/-- At a real point with `e`'s conditions, a sibling gives germs `yᵢ` with `yᵢ² = Pᵢ` whose source value is `e`'s. -/
theorem germ_y_of_sibSq {inp : SqInput} {e : Expr} (hsib : SibSq inp e) {t : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) :
    ∃ y : ℕ → M (t : ℂ), (∀ i < inp.P.length, GermOf t (lvlFn (inp.P.getD i 1)) (y i ^ 2)) ∧
      GermOf t (cval (toK e)) (inp.src.eval (Analytic.X (t : ℂ)) y) := by
  obtain ⟨-, -, hdef, hge⟩ := real_facts e hcond
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ e t (cSDom t).toExpLog hdef
  let _ := restrictDifferential (valField ℂ (cSDom t).toExpLog (Analytic.X (t : ℂ)) e) hFs
  obtain ⟨K', hK', R, hx, hval⟩ := hsib hcF hCF _ _ hXF hgenF hdefF
  let _ := restrictDifferential K' hK'
  set ι := embOf t (valField ℂ (cSDom t).toExpLog (Analytic.X (t : ℂ)) e) K'
  have hιx : ι (R.ev (Lvl.x 0)) = Analytic.X (t : ℂ) := congrArg Subtype.val hx
  have hφ := germ_lvlFn (ι.toRingHom.comp R.ev) hιx
  refine ⟨fun i => ι (R.y i), fun i hi => ?_, ?_⟩
  · have h := hφ (inp.P.getD i 1)
    rwa [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← R.rad i hi, map_pow] at h
  · have h1 := XYkExpr.eval_map ι.toRingHom (R.ev (Lvl.x 0)) R.y inp.src
    have h2 : ι R.srcVal = e.eval (cSDom t).toExpLog (Analytic.X (t : ℂ)) := by
      rw [← hevF]; exact congrArg Subtype.val hval
    refine hge.congr_val ?_
    rw [← h2]
    show ι.toRingHom (inp.src.eval (R.ev (Lvl.x 0)) R.y) = _
    rw [h1]
    show inp.src.eval (ι (R.ev (Lvl.x 0))) _ = _
    rw [hιx]
    rfl

/-- **The one-point argument** (§29.6, correction 1): two functions meromorphic at every point of a preconnected
`J`, equal on a punctured neighbourhood of one point of `J`, are equal on one of every point of `J`. -/
theorem punct_eq_of_one {J : Set ℝ} (hJc : IsPreconnected J) {f g : ℂ → ℂ}
    (hf : ∀ t ∈ J, MeromorphicAt f t) (hg : ∀ t ∈ J, MeromorphicAt g t) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (h0 : f =ᶠ[𝓝[≠] (t₀ : ℂ)] g) : ∀ t ∈ J, f =ᶠ[𝓝[≠] (t : ℂ)] g := by
  set A := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), (f - g) z = 0}
  set V := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), (f - g) z ≠ 0}
  have hcov : J ⊆ A ∪ V := fun t ht => ((hf t ht).sub (hg t ht)).eventually_eq_zero_or_eventually_ne_zero
  have hdisj : Disjoint A V := Set.disjoint_left.2 fun s h1 h2 => by
    have h1' : ∀ᶠ z in 𝓝[≠] (s : ℂ), (f - g) z = 0 := h1
    have h2' : ∀ᶠ z in 𝓝[≠] (s : ℂ), (f - g) z ≠ 0 := h2
    obtain ⟨z, hz1, hz2⟩ := (h1'.and h2').exists
    exact hz2 hz1
  have hA0 : (J ∩ A).Nonempty := ⟨t₀, ht₀, h0.mono fun z hz => by simp [hz]⟩
  have hJA := hJc.subset_left_of_subset_union (isOpen_punct _) (isOpen_punct _) hdisj hcov hA0
  intro t ht
  have h1 : ∀ᶠ z in 𝓝[≠] (t : ℂ), (f - g) z = 0 := hJA ht
  exact h1.mono fun z hz => sub_eq_zero.1 hz

/-- The source along branches is meromorphic wherever the branches are analytic (roots beyond `k` read as `0`). -/
theorem sqSrcFn_mero {inp : SqInput} {Y : ℕ → ℂ → ℂ} {z : ℂ} (hY : ∀ i, AnalyticAt ℂ (Y i) z) :
    MeromorphicAt (sqSrcFn inp Y) z :=
  (germ_srcK (fun i => GermOf.of_analytic (hY i)) inp.src).mero

/-- **Sq-E′'s core.** -/
theorem sq_e_along_core {inp : SqInput} {e : Expr} (hsib : SibSq inp e) (hb : YBound inp.P.length inp.src)
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < inp.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (inp.P.getD i 1)) t ∧ lvlFn (inp.P.getD i 1) t ≠ 0) :
    SqEAlong inp e J := by
  classical
  choose Y hY using fun i (hi : i < inp.P.length) => branch_exists hJc (hP i hi)
  rcases J.eq_empty_or_nonempty with hJe | ⟨t₀, ht₀⟩
  · refine ⟨fun i => if hi : i < inp.P.length then Y i hi else 0, fun i hi t ht => ?_, fun t ht => ?_⟩ <;>
      simp [hJe] at ht
  -- the signs at `t₀`
  obtain ⟨y, hy2, hysrc⟩ := germ_y_of_sibSq hsib (hcond t₀ ht₀)
  have hsign : ∀ i (hi : i < inp.P.length), ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      y i = algebraMap ℂ (M (t₀ : ℂ)) ε * mk (t₀ : ℂ) (Y i hi) (hY i hi t₀ ht₀).1.meromorphicAt := by
    intro i hi
    have hYg := GermOf.of_analytic (hY i hi t₀ ht₀).1
    have hY2 : GermOf t₀ (lvlFn (inp.P.getD i 1)) (mk (t₀ : ℂ) (Y i hi) (hY i hi t₀ ht₀).1.meromorphicAt ^ 2) := by
      obtain ⟨hm, h⟩ := hYg.pow 2
      exact ⟨lvlFn_mero _ _, h.trans ((mk_eq_mk _ _ _).2 ((hY i hi t₀ ht₀).2.filter_mono nhdsWithin_le_nhds))⟩
    have hsq := (hy2 i hi).unique hY2
    have hfac : (y i - mk (t₀ : ℂ) (Y i hi) (hY i hi t₀ ht₀).1.meromorphicAt) *
        (y i + mk (t₀ : ℂ) (Y i hi) (hY i hi t₀ ht₀).1.meromorphicAt) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 hfac with h | h
    · exact ⟨1, Or.inl rfl, by rw [map_one, one_mul]; linear_combination h⟩
    · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one, neg_one_mul]; linear_combination h⟩
  choose ε hε hεy using hsign
  let Y' : ℕ → ℂ → ℂ := fun i z => if hi : i < inp.P.length then ε i hi * Y i hi z else 0
  have hY' : SqAlong inp.P J Y' := fun i hi t ht => by
    have hf : Y' i = fun z => ε i hi * Y i hi z := funext fun z => by simp [Y', hi]
    rw [hf]
    refine ⟨analyticAt_const.mul (hY i hi t ht).1, (hY i hi t ht).2.mono fun z hz => ?_⟩
    rw [mul_pow, hz]
    rcases hε i hi with h | h <;> simp [h]
  have hY'a : ∀ t ∈ J, ∀ i, AnalyticAt ℂ (Y' i) t := fun t ht i => by
    by_cases hi : i < inp.P.length
    · exact (hY' i hi t ht).1
    · have : Y' i = fun _ => 0 := funext fun z => by simp [Y', hi]
      rw [this]; exact analyticAt_const
  -- at `t₀`: the germs of `Y'` are the `yᵢ`
  have h0 : sqSrcFn inp Y' =ᶠ[𝓝[≠] (t₀ : ℂ)] cval (toK e) := by
    let y' : ℕ → M (t₀ : ℂ) := fun i => if i < inp.P.length then y i else 0
    have hg : ∀ i, GermOf t₀ (Y' i) (y' i) := fun i => by
      by_cases hi : i < inp.P.length
      · simp only [y', hi, ite_true, hεy i hi]
        exact ((GermOf.const (ε i hi)).mul (GermOf.of_analytic (hY i hi t₀ ht₀).1)).congr fun z => by simp [Y', hi]
      · simp only [y', hi, ite_false]
        exact GermOf.zero.congr fun z => by simp [Y', hi]
    refine (germ_srcK hg inp.src).eventuallyEq (hysrc.congr_val ?_)
    exact eval_congr_yBound _ (fun i hi => by simp [y', hi]) _ hb
  have hall := punct_eq_of_one hJc (fun t ht => sqSrcFn_mero (hY'a t ht))
    (fun t ht => (real_facts e (hcond t ht)).1.meromorphicAt) ht₀ h0
  exact ⟨Y', hY', fun t ht => ⟨(real_facts e (hcond t ht)).1, hall t ht, (real_facts e (hcond t ht)).2.1⟩⟩

section ERoutes

open Risch.G0F.Route Risch.GCRoute

/-- **Sq-E′.** At `routeExpr6`'s Sq answer: on `J` preconnected, with `e`'s real conditions at every point and every
radicand analytic and nonzero on `J`, some branches continued along `J` carry the source to `cval (toK e)` on
punctured neighbourhoods, and `cval (toK e)` is `e`'s real value on `J`. -/
theorem sq_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s r)))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0) :
    SqEAlong (p.toSq s) e J :=
  have _hr := hr
  sq_e_along_core (sq_bridge_evX hp s) (toXYk_yBound hp) hJc hcond hP

/-- **Sq-RE.** At `routeExpr6`'s Sq `integral` answer: branches along `J`, `cval (toK e)` the real integrand on `J`,
and A6e-C's conclusion for it with the certificate's log form (`hnz` discharged). The checks `hc` are the answer's
own (`.integral c hc`). -/
theorem sq_e_formB (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0) :
    SqRAlong (p.toSq s) e J c := by
  obtain ⟨Y, hY, hE⟩ := sq_e_along pr pr2 prF prG e p hp s _ hr hJc hcond hP
  have hY' : ∀ t ∈ J, ∀ i < (p.toSq s).P.length, AnalyticAt ℂ (Y i) t ∧
      ∀ᶠ w in 𝓝 (t : ℂ), Y i w ^ 2 = lvlFn ((p.toSq s).P.getD i 1) w := fun t ht i hi => hY i hi t ht
  refine ⟨Y, hY, fun t ht => (hE t ht).2.2, ?_⟩
  exact logForm_along hJo hJc (fun t ht => (hE t ht).1) (fun t ht => (sq_hid hc (hY' t ht)).1)
    (fun cu hcu t ht => ⟨(sq_hnz hc (hY' t ht) cu hcu).1,
      order_ne_top_of_frequently (sq_hnz hc (hY' t ht) cu hcu).1 (sq_hnz hc (hY' t ht) cu hcu).2⟩)
    (fun t ht => (hE t ht).2.1.symm.trans (sq_hid hc (hY' t ht)).2)

end ERoutes

/-! ## The real part -/

/-- **Re-B.** A6e-C's conclusion for an integrand real on `J` gives its real reading. -/
theorem formRe_of_formB {J : Set ℝ} {g V : ℂ → ℂ} {T : LTerms} {G : ℝ → ℝ} (hB : FormB J g V T)
    (hg : ∀ t ∈ J, g t = (G t : ℂ)) : FormRe J G V T := by
  obtain ⟨hZ, F, hF, hrest⟩ := hB
  refine ⟨hZ, fun t => (F t).re, fun t ht => ?_, fun ℓ hℓ => ?_⟩
  · have h := (Complex.reCLM.hasFDerivAt (x := F t)).comp_hasDerivAt t (hF t ht)
    convert h using 1
    all_goals first | rfl | simp [hg t ht]
  · obtain ⟨h1, h2⟩ := hrest ℓ hℓ
    refine ⟨fun t ht => (h1 t ht).mono fun y hy => ?_, fun t₁ ht₁ t₂ ht₂ => ⟨_, h2 t₁ ht₁ t₂ ht₂, ?_⟩⟩
    · have := congrArg Complex.re hy
      simpa only [Complex.sub_re] using this
    · simp only [Complex.sub_re]

section ERoutesRe

open Risch.G0F.Route Risch.GCRoute

/-- **Sq-Re.** -/
theorem sq_e_formRe (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0) :
    ∃ Y : ℕ → ℂ → ℂ, SqAlong (p.toSq s).P J Y ∧
      FormRe J (fun t => realValAt t e) (sqV (p.toSq s) c Y) (sqTerms (p.toSq s) c Y) := by
  obtain ⟨Y, hY, hreal, hB⟩ := sq_e_formB pr pr2 prF prG e p hp s c hc hr hJo hJc hcond hP
  exact ⟨Y, hY, formRe_of_formB hB hreal⟩

/-- **Hyp-Re.** `RAlong` gives its real reading (the six A6e-RE headlines' corollary). -/
theorem rAlong_re {inp : HypInput} {e : Expr} {J : Set ℝ} {VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms}
    (h : RAlong inp e J VT) : RAlongRe inp e J VT := by
  obtain ⟨Y, hY, hreal, hB⟩ := h
  exact ⟨Y, hY, formRe_of_formB hB hreal⟩

/-- **Hyp-Re (Hyp, normalized).** -/
theorem hyp_e_formRe (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlongRe (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  rAlong_re (hyp_e_formB pr pr2 prF prG e p hp nq hq s r hr hf hJo hJc hcond hP)

/-- **Hyp-Re (HypB, normalized).** -/
theorem hypB_e_formRe (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlongRe (nq.q.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  rAlong_re (hypB_e_formB pr pr2 prF prG e p hp nq hq s r hr hf hJo hJc hcond hP)

/-- **Hyp-Re (HypK, normalized).** For every embedding `σ` of `ℚ(√d)`. -/
theorem hypK_e_formRe (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlongRe (nq.q.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  rAlong_re (hypK_e_formB pr pr2 prF prG e p hp nq hq s o r hr hf σ hJo hJc hcond hP)

/-- **Hyp-Re (Hyp, unnormalized).** -/
theorem hyp_e_formRe_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    RAlongRe (p.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  rAlong_re (hyp_e_formB_base pr pr2 prF prG e p hp hk' hn s r hr hf hJo hJc hcond hP)

/-- **Hyp-Re (HypB, unnormalized).** -/
theorem hypB_e_formRe_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    RAlongRe (p.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  rAlong_re (hypB_e_formB_base pr pr2 prF prG e p hp hk' hn s r hr hf hJo hJc hcond hP)

/-- **Hyp-Re (HypK, unnormalized).** For every embedding `σ`. -/
theorem hypK_e_formRe_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0) :
    RAlongRe (p.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  rAlong_re (hypK_e_formB_base pr pr2 prF prG e p hp hk' hn s o r hr hf σ hJo hJc hcond hP)

end ERoutesRe

end Risch.Analytic.A6e
