import Risch.Loc.Eval
import Risch.Analytic.Coverage3b

/-!
# Localization route, layers L and C: specialization of a tower at a parameter value (draft)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false



/-! # Layer L: the specialization through the tower's levels (statements for sign-off; proofs `sorry`) -/

namespace Risch.Loc
open Risch Risch.FF Risch.Analytic Risch.S2 Polynomial
open scoped Differential

/-- **LOC-D8. A partial ring hom**: the ring laws for `sp` on the elements satisfying `Reg`. -/
structure IsPHom {K L : Type*} [Field K] [Field L] (Reg : K → Prop) (sp : K → L) : Prop where
  zero : Reg 0 ∧ sp 0 = 0
  one : Reg 1 ∧ sp 1 = 1
  add : ∀ {x y}, Reg x → Reg y → Reg (x + y) ∧ sp (x + y) = sp x + sp y
  mul : ∀ {x y}, Reg x → Reg y → Reg (x * y) ∧ sp (x * y) = sp x * sp y
  neg : ∀ {x}, Reg x → Reg (-x) ∧ sp (-x) = -sp x
  inv : ∀ {x}, Reg x → sp x ≠ 0 → Reg x⁻¹ ∧ sp x⁻¹ = (sp x)⁻¹

section Frac
variable {K : Type} [Field K] [DecidableEq K] {L : Type*} [Field L]

/-- A polynomial over `K` read through `sp`, at `g`. -/
noncomputable def evalF (sp : K → L) (p : K[X]) (g : L) : L := p.sum fun i c => sp c * g ^ i

/-- **LOC-D9. One level.** `z` is regular if `z = p/q` with regular coefficients and `q` read at `g`
nonzero. -/
def fracReg (Reg : K → Prop) (sp : K → L) (g : L) (z : Frac K) : Prop :=
  ∃ p q : K[X], (∀ i, Reg (p.coeff i)) ∧ (∀ i, Reg (q.coeff i)) ∧ evalF sp q g ≠ 0 ∧
    Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q

open Classical in
/-- **LOC-D9.** Its value: `p(g)/q(g)` for any such representation (total, `0` off `fracReg`). -/
noncomputable def fracSp (Reg : K → Prop) (sp : K → L) (g : L) (z : Frac K) : L :=
  if h : fracReg Reg sp g z then evalF sp h.choose g / evalF sp h.choose_spec.choose g else 0

/-! ### LOC-L1's proof: the regular elements form a subring, `sp` a ring hom on it -/

/-- The subring of regular elements. -/
def IsPHom.sub {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) : Subring K where
  carrier := {x | Reg x}
  zero_mem' := h.zero.1
  one_mem' := h.one.1
  add_mem' := fun hx hy => (h.add hx hy).1
  mul_mem' := fun hx hy => (h.mul hx hy).1
  neg_mem' := fun hx => (h.neg hx).1

/-- `sp` on it, a ring hom. -/
def IsPHom.hom {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) : h.sub →+* L where
  toFun x := sp x
  map_zero' := h.zero.2
  map_one' := h.one.2
  map_add' x y := (h.add x.2 y.2).2
  map_mul' x y := (h.mul x.2 y.2).2

theorem IsPHom.lifts_iff {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (p : K[X]) :
    (∀ i, Reg (p.coeff i)) ↔ p ∈ lifts h.sub.subtype := by
  rw [lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun hi => ⟨⟨_, hi⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

theorem IsPHom.evalF_eq {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (q : h.sub[X]) (g : L) :
    evalF sp (q.map h.sub.subtype) g = q.eval₂ h.hom g := by
  have hinj : Function.Injective h.sub.subtype := Subtype.val_injective
  rw [evalF, sum_over_range _ (fun n => by rw [h.zero.2, zero_mul]), eval₂_eq_sum_range,
    natDegree_map_eq_of_injective hinj]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_map]; rfl

theorem IsPHom.lift {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {p : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) : ∃ q : h.sub[X], q.map h.sub.subtype = p :=
  (lifts_iff_set_range p).1 ((h.lifts_iff p).1 hp)

/-- Any two representations give the same value. -/
theorem IsPHom.frac_wd {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {p q p' q' : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) (hp' : ∀ i, Reg (p'.coeff i))
    (hq' : ∀ i, Reg (q'.coeff i)) (h0 : evalF sp q g ≠ 0) (h0' : evalF sp q' g ≠ 0)
    (he : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q =
      algebraMap K[X] (RatFunc K) p' / algebraMap K[X] (RatFunc K) q') :
    evalF sp p g / evalF sp q g = evalF sp p' g / evalF sp q' g := by
  obtain ⟨P, rfl⟩ := h.lift hp; obtain ⟨Q, rfl⟩ := h.lift hq
  obtain ⟨P', rfl⟩ := h.lift hp'; obtain ⟨Q', rfl⟩ := h.lift hq'
  rw [h.evalF_eq] at h0 h0' ⊢; rw [h.evalF_eq, h.evalF_eq, h.evalF_eq]
  have hinj : Function.Injective h.sub.subtype := Subtype.val_injective
  have hQ : Q.map h.sub.subtype ≠ 0 := fun e => h0 (by
    rw [(Polynomial.map_eq_zero_iff hinj).1 e, eval₂_zero])
  have hQ' : Q'.map h.sub.subtype ≠ 0 := fun e => h0' (by
    rw [(Polynomial.map_eq_zero_iff hinj).1 e, eval₂_zero])
  have hA := (RatFunc.algebraMap_ne_zero hQ); have hA' := (RatFunc.algebraMap_ne_zero hQ')
  rw [div_eq_div_iff hA hA', ← map_mul, ← map_mul] at he
  have he2 := IsFractionRing.injective K[X] (RatFunc K) he
  rw [← Polynomial.map_mul, ← Polynomial.map_mul] at he2
  have he3 := Polynomial.map_injective _ hinj he2
  rw [div_eq_div_iff h0 h0', ← eval₂_mul, ← eval₂_mul, he3]

theorem fracSp_eq {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {z : Frac K} {p q : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) (h0 : evalF sp q g ≠ 0)
    (hz : Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    fracReg Reg sp g z ∧ fracSp Reg sp g z = evalF sp p g / evalF sp q g := by
  have hr : fracReg Reg sp g z := ⟨p, q, hp, hq, h0, hz⟩
  refine ⟨hr, ?_⟩
  rw [fracSp, dite_eq_left_of_eq_true (eq_true hr)]
  obtain ⟨hp', hq', h0', hz'⟩ := hr.choose_spec.choose_spec
  exact h.frac_wd g hp' hq' hp hq h0' h0 (hz'.symm.trans hz)

theorem IsPHom.regP_mul {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {p q : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) : ∀ i, Reg ((p * q).coeff i) :=
  (h.lifts_iff _).2 (mul_mem ((h.lifts_iff p).1 hp) ((h.lifts_iff q).1 hq)) |> fun x => x
theorem IsPHom.regP_add {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {p q : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) : ∀ i, Reg ((p + q).coeff i) :=
  fun i => by rw [coeff_add]; exact (h.add (hp i) (hq i)).1
theorem IsPHom.regP_neg {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {p : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) : ∀ i, Reg ((-p).coeff i) :=
  fun i => by rw [coeff_neg]; exact (h.neg (hp i)).1
theorem IsPHom.regP_C {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {c : K} (hc : Reg c) :
    ∀ i, Reg ((Polynomial.C c).coeff i) :=
  fun i => by rw [coeff_C]; split_ifs; exacts [hc, h.zero.1]
theorem IsPHom.regP_X {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) :
    ∀ i, Reg ((Polynomial.X : K[X]).coeff i) :=
  fun i => by rw [coeff_X]; split_ifs; exacts [h.one.1, h.zero.1]

theorem IsPHom.evalF_mul {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {p q : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) :
    evalF sp (p * q) g = evalF sp p g * evalF sp q g := by
  obtain ⟨P, rfl⟩ := h.lift hp; obtain ⟨Q, rfl⟩ := h.lift hq
  rw [← Polynomial.map_mul, h.evalF_eq, h.evalF_eq, h.evalF_eq, eval₂_mul]
theorem IsPHom.evalF_add {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {p q : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) :
    evalF sp (p + q) g = evalF sp p g + evalF sp q g := by
  obtain ⟨P, rfl⟩ := h.lift hp; obtain ⟨Q, rfl⟩ := h.lift hq
  rw [← Polynomial.map_add, h.evalF_eq, h.evalF_eq, h.evalF_eq, eval₂_add]
theorem IsPHom.evalF_neg {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {p : K[X]}
    (hp : ∀ i, Reg (p.coeff i)) : evalF sp (-p) g = -evalF sp p g := by
  obtain ⟨P, rfl⟩ := h.lift hp
  rw [← Polynomial.map_neg, h.evalF_eq, h.evalF_eq, eval₂_neg]
theorem IsPHom.evalF_C {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {c : K}
    (hc : Reg c) : evalF sp (Polynomial.C c) g = sp c := by
  obtain ⟨P, hP⟩ := h.lift (h.regP_C hc)
  have : P = Polynomial.C ⟨c, hc⟩ := Polynomial.map_injective _ Subtype.val_injective (by rw [hP, Polynomial.map_C]; rfl)
  rw [← hP, h.evalF_eq, this, eval₂_C]; rfl
theorem IsPHom.evalF_X {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) :
    evalF sp (Polynomial.X : K[X]) g = g := by
  rw [← Polynomial.map_X h.sub.subtype, h.evalF_eq, eval₂_X]
theorem IsPHom.evalF_one {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) :
    evalF sp (1 : K[X]) g = 1 := by
  rw [← Polynomial.C_1, h.evalF_C g h.one.1, h.one.2]

theorem IsPHom.evalF_zero {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) :
    evalF sp (0 : K[X]) g = 0 := by
  rw [← Polynomial.C_0, h.evalF_C g h.zero.1, h.zero.2]

theorem IsPHom.ne_zero_of {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {g : L} {q : K[X]}
    (h0 : evalF sp q g ≠ 0) : algebraMap K[X] (RatFunc K) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun e => h0 (by rw [e, h.evalF_zero])

theorem fracReg.rep {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) {g : L} {z : Frac K}
    (hz : fracReg Reg sp g z) : ∃ p q : K[X], (∀ i, Reg (p.coeff i)) ∧ (∀ i, Reg (q.coeff i)) ∧
      evalF sp q g ≠ 0 ∧ Frac.toRF z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∧
      fracSp Reg sp g z = evalF sp p g / evalF sp q g := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hz
  exact ⟨p, q, hp, hq, h0, he, (fracSp_eq h g hp hq h0 he).2⟩

/-- **LOC-L1.** One level preserves partial ring homs; it extends `sp` and sends `X` to `g`. -/
theorem fracSp_isPHom {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) :
    IsPHom (fracReg Reg sp g) (fracSp Reg sp g) := by
  have e1 : evalF sp (1 : K[X]) g ≠ 0 := by rw [h.evalF_one]; exact one_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := fracSp_eq h g (p := 0) (q := 1) (fun i => by rw [coeff_zero]; exact h.zero.1)
      (fun i => by rw [← Polynomial.C_1]; exact h.regP_C h.one.1 i) e1
      (z := 0) (by rw [map_zero, map_one, zero_div, Frac.toRF_zero])
    rwa [h.evalF_zero, zero_div] at this
  · have := fracSp_eq h g (p := 1) (q := 1) (fun i => by rw [← Polynomial.C_1]; exact h.regP_C h.one.1 i)
      (fun i => by rw [← Polynomial.C_1]; exact h.regP_C h.one.1 i) e1
      (z := 1) (by rw [map_one, div_one, Frac.toRF_one])
    rwa [h.evalF_one, div_one] at this
  · intro z w hz hw
    obtain ⟨p, q, hp, hq, h0, he, hv⟩ := hz.rep h
    obtain ⟨p', q', hp', hq', h0', he', hv'⟩ := hw.rep h
    have hm := fracSp_eq h g (z := z + w) (h.regP_add (h.regP_mul hp hq') (h.regP_mul hp' hq))
      (h.regP_mul hq hq') (by rw [h.evalF_mul g hq hq']; exact mul_ne_zero h0 h0')
      (by rw [Frac.toRF_add, he, he', div_add_div _ _ (h.ne_zero_of h0) (h.ne_zero_of h0'),
        map_add, map_mul, map_mul, map_mul]; ring)
    refine ⟨hm.1, ?_⟩
    rw [hm.2, hv, hv', div_add_div _ _ h0 h0', h.evalF_add g (h.regP_mul hp hq') (h.regP_mul hp' hq),
      h.evalF_mul g hp hq', h.evalF_mul g hp' hq, h.evalF_mul g hq hq']; ring
  · intro z w hz hw
    obtain ⟨p, q, hp, hq, h0, he, hv⟩ := hz.rep h
    obtain ⟨p', q', hp', hq', h0', he', hv'⟩ := hw.rep h
    have hm := fracSp_eq h g (z := z * w) (h.regP_mul hp hp') (h.regP_mul hq hq')
      (by rw [h.evalF_mul g hq hq']; exact mul_ne_zero h0 h0')
      (by rw [Frac.toRF_mul, he, he', div_mul_div_comm, map_mul, map_mul])
    refine ⟨hm.1, ?_⟩
    rw [hm.2, hv, hv', div_mul_div_comm, h.evalF_mul g hp hp', h.evalF_mul g hq hq']
  · intro z hz
    obtain ⟨p, q, hp, hq, h0, he, hv⟩ := hz.rep h
    have hm := fracSp_eq h g (z := -z) (h.regP_neg hp) hq h0
      (by rw [Frac.toRF_neg, he, map_neg, neg_div])
    refine ⟨hm.1, ?_⟩
    rw [hm.2, hv, h.evalF_neg g hp, neg_div]
  · intro z hz hnz
    obtain ⟨p, q, hp, hq, h0, he, hv⟩ := hz.rep h
    have hP : evalF sp p g ≠ 0 := fun e => hnz (by rw [hv, e, zero_div])
    have hm := fracSp_eq h g (z := z⁻¹) hq hp hP (by rw [Frac.toRF_inv, he, inv_div])
    refine ⟨hm.1, ?_⟩
    rw [hm.2, hv, inv_div]

theorem fracSp_C {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) {c : K} (hc : Reg c) :
    fracReg Reg sp g (Frac.C c) ∧ fracSp Reg sp g (Frac.C c) = sp c := by
  have e1 : evalF sp (1 : K[X]) g ≠ 0 := by rw [h.evalF_one]; exact one_ne_zero
  have := fracSp_eq h g (z := Frac.C c) (h.regP_C hc)
    (fun i => by rw [← Polynomial.C_1]; exact h.regP_C h.one.1 i) e1
    (by rw [Frac.toRF_C, map_one, div_one, RatFunc.algebraMap_C])
  rwa [h.evalF_C g hc, h.evalF_one, div_one] at this

theorem fracSp_X {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) :
    fracReg Reg sp g Frac.X ∧ fracSp Reg sp g Frac.X = g := by
  have e1 : evalF sp (1 : K[X]) g ≠ 0 := by rw [h.evalF_one]; exact one_ne_zero
  have := fracSp_eq h g (z := Frac.X) h.regP_X
    (fun i => by rw [← Polynomial.C_1]; exact h.regP_C h.one.1 i) e1
    (by rw [Frac.toRF_X, map_one, div_one, RatFunc.algebraMap_X])
  rwa [h.evalF_X, h.evalF_one, div_one] at this

/-! ### LOC-L3's core: one level commutes with the derivation -/

section DerivCore
open scoped Differential
variable [Differential K] [Differential L]

/-- The polynomial part of `Frac.derivation tp`: `p ↦ p^δ + tp·p'`. -/
noncomputable def polyDer (tp : K[X]) (p : K[X]) : K[X] :=
  Differential.mapCoeffs p + tp * derivative p

theorem polyDer_add (tp p q : K[X]) : polyDer tp (p + q) = polyDer tp p + polyDer tp q := by
  simp only [polyDer, map_add]; ring

omit [Differential K] [Differential L] in
theorem IsPHom.regP_monomial {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (n : ℕ) {c : K}
    (hc : Reg c) : ∀ i, Reg ((monomial n c).coeff i) :=
  fun i => by rw [coeff_monomial]; split_ifs; exacts [hc, h.zero.1]

omit [Differential K] [Differential L] in
theorem IsPHom.evalF_monomial {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (g : L) (n : ℕ)
    {c : K} (hc : Reg c) : evalF sp (monomial n c) g = sp c * g ^ n := by
  rw [show monomial n c = (monomial n (⟨c, hc⟩ : h.sub)).map h.sub.subtype by
    rw [Polynomial.map_monomial]; rfl, h.evalF_eq, eval₂_monomial]; rfl

omit [Differential K] [Differential L] in
theorem IsPHom.reg_natCast {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (n : ℕ) :
    Reg (n : K) ∧ sp (n : K) = n :=
  ⟨natCast_mem h.sub n, map_natCast h.hom n⟩

/-- **The chain rule on the regular subring.** -/
theorem IsPHom.polyDer_eval {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp)
    (hδ : ∀ c, Reg c → Reg c′ ∧ sp c′ = (sp c)′) {tp : K[X]} (htp : ∀ i, Reg (tp.coeff i))
    (g : L) (hg : g′ = evalF sp tp g) (P : h.sub[X]) :
    (∀ i, Reg ((polyDer tp (P.map h.sub.subtype)).coeff i)) ∧
      evalF sp (polyDer tp (P.map h.sub.subtype)) g = (P.eval₂ h.hom g)′ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.map_add, polyDer_add, eval₂_add, map_add]
    exact ⟨h.regP_add hP.1 hQ.1, by rw [h.evalF_add g hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial n a =>
    have ha : Reg (a : K) := a.2
    have hm : (monomial n a).map h.sub.subtype = monomial n (a : K) := by
      rw [Polynomial.map_monomial]; rfl
    have hD : polyDer tp (monomial n (a : K)) = monomial n (a : K)′ + tp * monomial (n - 1) ((a : K) * n) := by
      rw [polyDer, Differential.mapCoeffs_monomial, derivative_monomial]
    have hr1 := hδ _ ha
    have hn := h.reg_natCast n
    have han : Reg ((a : K) * n) := (h.mul ha hn.1).1
    rw [hm, hD]
    refine ⟨h.regP_add (h.regP_monomial n hr1.1) (h.regP_mul htp (h.regP_monomial _ han)), ?_⟩
    rw [h.evalF_add g (h.regP_monomial n hr1.1) (h.regP_mul htp (h.regP_monomial _ han)),
      h.evalF_mul g htp (h.regP_monomial _ han), h.evalF_monomial g n hr1.1,
      h.evalF_monomial g _ han, ← hg, hr1.2, (h.mul ha hn.1).2, hn.2, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    change _ = (sp (a : K)) • _ + g ^ n • (sp (a : K))′
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem IsPHom.polyDer_evalF {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp)
    (hδ : ∀ c, Reg c → Reg c′ ∧ sp c′ = (sp c)′) {tp : K[X]} (htp : ∀ i, Reg (tp.coeff i))
    (g : L) (hg : g′ = evalF sp tp g) {p : K[X]} (hp : ∀ i, Reg (p.coeff i)) :
    (∀ i, Reg ((polyDer tp p).coeff i)) ∧ evalF sp (polyDer tp p) g = (evalF sp p g)′ := by
  obtain ⟨P, rfl⟩ := h.lift hp
  rw [h.evalF_eq]
  exact h.polyDer_eval hδ htp g hg P

/-- **One level commutes with the derivation** (`Frac.derivation tp`, `t′ = tp`), given the
derivation on the coefficients commutes and `g′ = tp(g)`. -/
theorem fracSp_deriv {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp)
    (hδ : ∀ c, Reg c → Reg c′ ∧ sp c′ = (sp c)′) (tp : Poly K)
    (htp : ∀ i, Reg (tp.toPoly.coeff i)) (g : L) (hg : g′ = evalF sp tp.toPoly g) {z : Frac K}
    (hz : fracReg Reg sp g z) :
    fracReg Reg sp g (Frac.derivation tp z) ∧
      fracSp Reg sp g (Frac.derivation tp z) = (fracSp Reg sp g z)′ := by
  obtain ⟨p, q, hp, hq, h0, he, hv⟩ := hz.rep h
  obtain ⟨hDp, eDp⟩ := h.polyDer_evalF hδ htp g hg hp
  obtain ⟨hDq, eDq⟩ := h.polyDer_evalF hδ htp g hg hq
  have hA := h.ne_zero_of h0
  have hnum := h.regP_add (h.regP_mul hDp hq) (h.regP_neg (h.regP_mul hp hDq))
  have hm := fracSp_eq h g (z := Frac.derivation tp z) hnum (h.regP_mul hq hq)
    (by rw [h.evalF_mul g hq hq]; exact mul_ne_zero h0 h0)
    (by
      rw [Frac.toRF_derivation, he, ← RatFunc.mk_eq_div, monomialDeriv_mk, monomialDerivAux,
        monomialPolyDeriv, monomialPolyDeriv, Frac.tpRF]
      simp only [polyDer, map_add, map_mul, map_neg, sq]
      ring)
  refine ⟨hm.1, ?_⟩
  rw [hm.2, hv, h.evalF_add g (h.regP_mul hDp hq) (h.regP_neg (h.regP_mul hp hDq)),
    h.evalF_neg g (h.regP_mul hp hDq), h.evalF_mul g hDp hq, h.evalF_mul g hp hDq,
    h.evalF_mul g hq hq, eDp, eDq, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

end DerivCore

end Frac

/-! ### Values through a partial hom (`RV x y`: `x` regular with value `y`) -/

section RV
variable {K : Type} [Field K] {L : Type*} [Field L] {Reg : K → Prop} {sp : K → L}

/-- `x` is regular with value `y`. -/
def RV (Reg : K → Prop) (sp : K → L) (x : K) (y : L) : Prop := Reg x ∧ sp x = y

variable (h : IsPHom Reg sp)
include h

theorem RV.add {x x' : K} {y y' : L} (a : RV Reg sp x y) (b : RV Reg sp x' y') :
    RV Reg sp (x + x') (y + y') := ⟨(h.add a.1 b.1).1, by rw [(h.add a.1 b.1).2, a.2, b.2]⟩
theorem RV.mul {x x' : K} {y y' : L} (a : RV Reg sp x y) (b : RV Reg sp x' y') :
    RV Reg sp (x * x') (y * y') := ⟨(h.mul a.1 b.1).1, by rw [(h.mul a.1 b.1).2, a.2, b.2]⟩
theorem RV.neg {x : K} {y : L} (a : RV Reg sp x y) : RV Reg sp (-x) (-y) :=
  ⟨(h.neg a.1).1, by rw [(h.neg a.1).2, a.2]⟩
theorem RV.sub {x x' : K} {y y' : L} (a : RV Reg sp x y) (b : RV Reg sp x' y') :
    RV Reg sp (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact RV.add h a (RV.neg h b)
theorem RV.zero : RV Reg sp 0 0 := h.zero
theorem RV.one : RV Reg sp 1 1 := h.one
theorem RV.natCast (n : ℕ) : RV Reg sp (n : K) (n : L) := by
  induction n with
  | zero => simpa using RV.zero h
  | succ n ih => simpa using RV.add h ih (RV.one h)
theorem RV.pow {x : K} {y : L} (a : RV Reg sp x y) (n : ℕ) : RV Reg sp (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using RV.one h
  | succ n ih => simpa [pow_succ] using RV.mul h ih a
theorem RV.inv {x : K} {y : L} (a : RV Reg sp x y) (hy : y ≠ 0) : RV Reg sp x⁻¹ y⁻¹ :=
  ⟨(h.inv a.1 (a.2 ▸ hy)).1, by rw [(h.inv a.1 (a.2 ▸ hy)).2, a.2]⟩
theorem RV.div {x x' : K} {y y' : L} (a : RV Reg sp x y) (b : RV Reg sp x' y') (hy : y' ≠ 0) :
    RV Reg sp (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact RV.mul h a (RV.inv h b hy)
theorem RV.sum {ι : Type*} (s : Finset ι) {f : ι → K} {g : ι → L}
    (hf : ∀ i ∈ s, RV Reg sp (f i) (g i)) : RV Reg sp (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RV.zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact RV.add h (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem RV.ite (c : Prop) [Decidable c] {x : K} {y : L} (a : c → RV Reg sp x y) :
    RV Reg sp (if c then x else 0) (if c then y else 0) := by
  split_ifs with hc; exacts [a hc, RV.zero h]

end RV

/-! ### Newton's identities and Vieta through a partial hom (`psListK_spec`, `esymmK_eq` with a
partial `κ`) -/

section PSP
open Risch.S2 Risch.Run
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] {C : Type*} [Field C]
  {Reg : K₀ → Prop} {κ : K₀ → C}

theorem psListK_specP (h : IsPHom Reg κ) (s : Multiset C) (e : ℕ → K₀) (n : ℕ)
    (hn : s.card = n) (he : ∀ i, RV Reg κ (e i) (s.esymm i)) :
    ∀ k j, j < k → RV Reg κ ((psListK e n k).getD j 0) (mpsum s j)
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    have ih := psListK_specP h s e n hn he k
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · rw [psListK, List.getD_append _ _ 0 j (by rw [length_psListK]; exact hjk)]
      exact ih j hjk
    · rw [psListK, List.getD_append_right _ _ 0 j (by rw [length_psListK]), length_psListK,
        Nat.sub_self, List.getD_cons_zero, psNextK]
      by_cases hk : j = 0
      · subst hk
        rw [if_pos rfl]
        have : mpsum s 0 = (n : C) := by simp [mpsum, hn]
        rw [this]; exact RV.natCast h n
      · rw [if_neg hk, mpsum_newton s j (Nat.pos_of_ne_zero hk)]
        refine RV.sub h (RV.mul h (RV.mul h (RV.pow h (RV.neg h (RV.one h)) _) (RV.natCast h j))
          (he j)) (RV.sum h _ fun i _ => RV.ite h _ fun hi => ?_)
        exact RV.mul h (RV.mul h (RV.pow h (RV.neg h (RV.one h)) _) (he i)) (ih (j - i) (by omega))

end PSP

section PSP2
open Risch.S2 Risch.Run
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] {C : Type*} [Field C] [IsAlgClosed C]
  {Reg : K₀ → Prop} {κ : K₀ → C}

/-- A polynomial over `C` read from `r` through `κ`, with the leading coefficient surviving, has
`r`'s degree. -/
theorem natDegree_read (h : IsPHom Reg κ) (r : Poly K₀) (rC : C[X])
    (hrC : ∀ i, rC.coeff i = κ ((CompPoly.CPolynomial.toPoly r).coeff i))
    (hlc : κ (CompPoly.CPolynomial.toPoly r).leadingCoeff ≠ 0) : rC.natDegree = r.natDegree := by
  have hnd : (CompPoly.CPolynomial.toPoly r).natDegree = r.natDegree :=
    (CompPoly.CPolynomial.natDegree_toPoly _).symm
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [hrC, coeff_eq_zero_of_natDegree_lt (by rw [hnd]; exact_mod_cast hi), h.zero.2]
  · rw [hrC, ← hnd]; exact hlc

theorem esymmK_eqP (h : IsPHom Reg κ) (r : Poly K₀)
    (hr : ∀ i, Reg ((CompPoly.CPolynomial.toPoly r).coeff i)) (rC : C[X])
    (hrC : ∀ i, rC.coeff i = κ ((CompPoly.CPolynomial.toPoly r).coeff i))
    (hlc : κ (CompPoly.CPolynomial.toPoly r).leadingCoeff ≠ 0) (i : ℕ) :
    RV Reg κ (esymmK r i) (rC.roots.esymm i) := by
  have hnd : (CompPoly.CPolynomial.toPoly r).natDegree = r.natDegree :=
    (CompPoly.CPolynomial.natDegree_toPoly _).symm
  have hdeg := natDegree_read h r rC hrC hlc
  by_cases hi : i ≤ r.natDegree
  · have hcard : rC.roots.card = rC.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits rC)
    have hv := coeff_eq_esymm_roots_of_card hcard (k := rC.natDegree - i) (by omega)
    rw [hdeg, show r.natDegree - (r.natDegree - i) = i by omega] at hv
    have hci : r.coeff (r.natDegree - i) = (CompPoly.CPolynomial.toPoly r).coeff (r.natDegree - i) := by
      rw [CompPoly.CPolynomial.coeff_toPoly]
    have hlc' : r.leadingCoeff = (CompPoly.CPolynomial.toPoly r).leadingCoeff := by
      rw [CompPoly.CPolynomial.leadingCoeff_toPoly]
    rw [esymmK, if_pos hi, hci, hlc']
    have hrv := RV.div h (RV.mul h (RV.pow h (RV.neg h (RV.one h)) i) ⟨hr (r.natDegree - i), rfl⟩)
      ⟨hr (CompPoly.CPolynomial.toPoly r).natDegree, rfl⟩ hlc
    have hl2 : rC.coeff (CompPoly.CPolynomial.toPoly r).natDegree = rC.leadingCoeff := by
      rw [leadingCoeff, hdeg, hnd]
    have hl0 : rC.leadingCoeff ≠ 0 := by rw [← hl2, hrC]; exact hlc
    refine ⟨hrv.1, hrv.2.trans ?_⟩
    rw [← hrC, ← hrC, hl2, hv, div_eq_iff hl0]
    have h1 : ((-1 : C) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination (rC.roots.esymm i * rC.leadingCoeff) * h1
  · rw [esymmK, if_neg hi, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by
      rw [splits_iff_card_roots.mp (IsAlgClosed.splits rC), hdeg]; omega)]
    simpa using RV.zero h

theorem powerSumsK_specP (h : IsPHom Reg κ) (r : Poly K₀)
    (hr : ∀ i, Reg ((CompPoly.CPolynomial.toPoly r).coeff i)) (rC : C[X])
    (hrC : ∀ i, rC.coeff i = κ ((CompPoly.CPolynomial.toPoly r).coeff i))
    (hlc : κ (CompPoly.CPolynomial.toPoly r).leadingCoeff ≠ 0) (j : ℕ) (hj : j < r.natDegree) :
    RV Reg κ ((powerSumsK r).getD j 0) (mpsum rC.roots j) := by
  have hcard : rC.roots.card = r.natDegree := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_read h r rC hrC hlc]
  exact psListK_specP h _ _ _ hcard (fun i => esymmK_eqP h r hr rC hrC hlc i) _ _ hj

end PSP2

/-! ### The per-root-sum lemma through partial homs (`contribK_sound` with partial `κ`, `ψ`) -/

section RootP
open Risch.S2 Risch.Run
open scoped Differential
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {L : Type*} [Field L] [CharZero L] [Differential L]
  {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [DecidableEq C]

theorem toPoly_eq_pm {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    CompPoly.CPolynomial.toPoly p = pm (RingHom.id F) p := by
  rw [pm, Polynomial.map_id]

theorem IsPHom.regP_sub {F : Type} [Field F] [DecidableEq F] {M : Type*} [Field M] {Reg : F → Prop} {sp : F → M}
    (h : IsPHom Reg sp) {p q : F[X]} (hp : ∀ i, Reg (p.coeff i)) (hq : ∀ i, Reg (q.coeff i)) :
    ∀ i, Reg ((p - q).coeff i) := by
  rw [sub_eq_add_neg]; exact h.regP_add hp (h.regP_neg hq)
theorem IsPHom.evalF_sub {F : Type} [Field F] [DecidableEq F] {M : Type*} [Field M] {Reg : F → Prop}
    {sp : F → M} (h : IsPHom Reg sp) (g : M) {p q : F[X]} (hp : ∀ i, Reg (p.coeff i))
    (hq : ∀ i, Reg (q.coeff i)) : evalF sp (p - q) g = evalF sp p g - evalF sp q g := by
  rw [sub_eq_add_neg, h.evalF_add g hp (h.regP_neg hq), h.evalF_neg g hq, ← sub_eq_add_neg]

theorem IsPHom.evalF_range {F : Type} [Field F] [DecidableEq F] {M : Type*} [Field M] {Reg : F → Prop}
    {sp : F → M} (h : IsPHom Reg sp) (g : M) {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    evalF sp p g = ∑ i ∈ Finset.range N, sp (p.coeff i) * g ^ i := by
  rw [evalF, sum_over_range' _ (fun n => by rw [h.zero.2, zero_mul]) N hN]

/-- A polynomial whose coefficients read as `pC`'s, at a constant point, reads as `pC` there. -/
theorem IsPHom.evalF_read {F : Type} [Field F] [DecidableEq F] {Reg : F → Prop} {sp : F → L} (h : IsPHom Reg sp)
    {p : F[X]} {pC : C[X]} (hp : ∀ i, sp (p.coeff i) = algebraMap C L (pC.coeff i)) (α : C) :
    evalF sp p (algebraMap C L α) = algebraMap C L (pC.eval α) := by
  set N := max p.natDegree pC.natDegree + 1
  rw [h.evalF_range _ (show p.natDegree < N by omega),
    eval_eq_sum_range' (show pC.natDegree < N by omega), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hp, map_mul, map_pow]

/-- A polynomial over `K₀` with regular coefficients, read through `κ` (via the subring). -/
theorem IsPHom.read {F : Type} [Field F] [DecidableEq F] {M : Type*} [Field M] {Reg : F → Prop} {sp : F → M}
    (h : IsPHom Reg sp) {p : F[X]} (hp : ∀ i, Reg (p.coeff i)) :
    ∃ P : h.sub[X], P.map h.sub.subtype = p ∧ ∀ i, (P.map h.hom).coeff i = sp (p.coeff i) := by
  obtain ⟨P, rfl⟩ := h.lift hp
  exact ⟨P, rfl, fun i => by rw [coeff_map, coeff_map]; rfl⟩

theorem contribK_soundP {Reg₀ : K₀ → Prop} {κ : K₀ → C} (h₀ : IsPHom Reg₀ κ)
    {Reg : K → Prop} {sp : K → L} (h : IsPHom Reg sp) (ι : K₀ →+* K)
    (hcst : ∀ c, Reg₀ c → RV Reg sp (ι c) (algebraMap C L (κ c)))
    (hD : ∀ z, Reg z → RV Reg sp z′ (sp z)′)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (rs : RootSumC K₀ K) (hok : rootOkC ι rs = true)
    (hR : ∀ i, Reg₀ ((CompPoly.CPolynomial.toPoly rs.R).coeff i))
    (hu : ∀ i, Reg₀ ((CompPoly.CPolynomial.toPoly rs.u).coeff i))
    (hv : ∀ i, Reg₀ ((CompPoly.CPolynomial.toPoly rs.v).coeff i))
    (hlc : κ (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ≠ 0) (he : Reg₀ rs.e) (he0 : κ rs.e ≠ 0)
    (hB : Reg rs.B) (hB0 : sp rs.B ≠ 0)
    (hS : ∀ i, Reg ((CompPoly.CPolynomial.toPoly rs.S).coeff i))
    (hA : ∀ i, Reg ((CompPoly.CPolynomial.toPoly rs.A).coeff i))
    (hQ : ∀ i, Reg ((CompPoly.CPolynomial.toPoly rs.Q).coeff i))
    (hg : ∀ i, Reg ((CompPoly.CPolynomial.toPoly rs.g).coeff i))
    (hH : ∀ i, Reg ((CompPoly.CPolynomial.toPoly rs.H).coeff i))
    (RC : C[X]) (hRC : ∀ i, RC.coeff i = κ ((CompPoly.CPolynomial.toPoly rs.R).coeff i)) :
    RV Reg sp (contribK ι rs) (∑ α ∈ RC.roots.toFinset, algebraMap C L α *
      Differential.logDeriv (evalF sp (CompPoly.CPolynomial.toPoly rs.S) (algebraMap C L α))) := by
  simp only [rootOkC, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR0, hdeg⟩, -⟩, hsq⟩, -⟩, -⟩, hgd⟩, hinv⟩, hred⟩ := hok
  set n := rs.R.natDegree with hn
  have hnd := natDegree_read h₀ rs.R RC hRC hlc
  -- `R` read through `ι`
  have hιR : ∀ i, RV Reg sp ((pm (RingHom.id K) (CompPoly.CPolynomial.mapRingHom ι rs.R)).coeff i)
      (algebraMap C L (RC.coeff i)) := fun i => by
    rw [coeff_pm, hRC]
    have : (CompPoly.CPolynomial.mapRingHom ι rs.R).coeff i = ι ((CompPoly.CPolynomial.toPoly rs.R).coeff i) := by
      rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.toPoly_mapRingHom, coeff_map]
    rw [RingHom.id_apply, this]; exact hcst _ (hR i)
  -- separability of `RC`, from `u·R + v·R′ = 1` read through `κ`
  have hsep : RC.Separable := by
    obtain ⟨Rt, hRt, hRt'⟩ := h₀.read hR
    obtain ⟨ut, hut, -⟩ := h₀.read hu
    obtain ⟨vt, hvt, -⟩ := h₀.read hv
    have hRCe : RC = Rt.map h₀.hom := Polynomial.ext fun i => by rw [hRC, hRt']
    refine ⟨ut.map h₀.hom, vt.map h₀.hom, ?_⟩
    have := congrArg CompPoly.CPolynomial.toPoly hsq
    rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.derivative_toPoly,
      CompPoly.CPolynomial.toPoly_one, ← hRt, ← hut, ← hvt, derivative_map, ← Polynomial.map_mul,
      ← Polynomial.map_mul, ← Polynomial.map_add, ← Polynomial.map_one h₀.sub.subtype] at this
    have h1 := congrArg (Polynomial.map h₀.hom) (Polynomial.map_injective _ Subtype.val_injective this)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one] at h1
    rw [hRCe]; exact h1
  have hnodup := nodup_roots hsep
  have hRC0 : RC ≠ 0 := fun h0 => by
    have := hRC (CompPoly.CPolynomial.toPoly rs.R).natDegree
    rw [h0, coeff_zero] at this; exact hlc this.symm
  -- write every `toPoly` as `pm id`, to use `pm`'s lemmas
  simp only [toPoly_eq_pm] at hS hA hQ hg hH hR ⊢
  set P : Poly K → K[X] := pm (RingHom.id K) with hP
  have hdz : P (dz rs.S) = Differential.mapCoeffs (P rs.S) := by
    rw [hP, dz, pm_polyDM (RingHom.id K) (fun _ => rfl), pm_zero]
    ext i
    simp [Differential.implicitDeriv, Differential.coeff_mapCoeffs]
  have hδ : ∀ c, Reg c → Reg c′ ∧ sp c′ = (sp c)′ := fun c hc => hD c hc
  have h0p : ∀ i, Reg ((0 : K[X]).coeff i) := fun i => by rw [coeff_zero]; exact h.zero.1
  have hdzD : ∀ a : L, a′ = 0 →
      (∀ i, Reg ((P (dz rs.S)).coeff i)) ∧ evalF sp (P (dz rs.S)) a = (evalF sp (P rs.S) a)′ := by
    intro a ha
    have := h.polyDer_evalF hδ h0p a (by rw [h.evalF_zero, ha]) hS
    simpa [polyDer, hdz] using this
  have hιe := hcst _ he
  have heL : sp (ι rs.e) ≠ 0 := by
    rw [hιe.2]; exact (_root_.map_ne_zero _).mpr he0
  have hιRr : ∀ i, Reg ((P (CompPoly.CPolynomial.mapRingHom ι rs.R)).coeff i) := fun i => (hιR i).1
  have hpt : ∀ α ∈ RC.roots,
      algebraMap C L α * Differential.logDeriv (evalF sp (P rs.S) (algebraMap C L α)) =
        evalF sp (P rs.g) (algebraMap C L α) / (sp (ι rs.e) * sp rs.B) := by
    intro α hα
    set a := algebraMap C L α
    have hr : evalF sp (P (CompPoly.CPolynomial.mapRingHom ι rs.R)) a = 0 := by
      rw [h.evalF_read (fun i => (hιR i).2) α, ((mem_roots hRC0).mp hα).eq_zero, map_zero]
    have h1 := congrArg (fun p => evalF sp (P p) a) hinv
    simp only [hP, pm_sub, pm_mul, pm_C, RingHom.id_apply] at h1
    rw [h.evalF_sub a (h.regP_mul hS hA) (h.regP_C hB), h.evalF_mul a hS hA, h.evalF_C a hB,
      h.evalF_mul a hιRr hQ, hr, zero_mul] at h1
    have hSA : evalF sp (P rs.S) a * evalF sp (P rs.A) a = sp rs.B := sub_eq_zero.mp h1
    have hSn : evalF sp (P rs.S) a ≠ 0 := fun h0 => hB0 (by rw [← hSA, h0, zero_mul])
    obtain ⟨hdzr, hd⟩ := hdzD a (hconst α)
    have h2 := congrArg (fun p => evalF sp (P p) a) hred
    simp only [hP, pm_mul, pm_add, pm_C, pm_X, RingHom.id_apply] at h2
    rw [h.evalF_mul a (h.regP_mul (h.regP_mul (h.regP_C hιe.1) h.regP_X) hdzr) hA,
      h.evalF_mul a (h.regP_mul (h.regP_C hιe.1) h.regP_X) hdzr,
      h.evalF_mul a (h.regP_C hιe.1) h.regP_X, h.evalF_C a hιe.1, h.evalF_X,
      h.evalF_add a hg (h.regP_mul hιRr hH), h.evalF_mul a hιRr hH, hr, zero_mul, add_zero] at h2
    rw [Differential.logDeriv, ← hd, mul_div_assoc', div_eq_div_iff hSn (mul_ne_zero heL hB0),
      ← hSA, ← h2]
    ring
  -- the value of the contribution
  have hgdeg : (P rs.g).natDegree < n := by
    rw [hP, natDegree_pm]
    rcases hgd with h0 | h0
    · rw [h0]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg
    · exact h0
  have hps : ∀ j < n, RV Reg sp (ι ((powerSumsK rs.R).getD j 0))
      (algebraMap C L (mpsum RC.roots j)) := fun j hj => by
    have := powerSumsK_specP h₀ rs.R (by simpa [toPoly_eq_pm] using hR) RC
      (by simpa [toPoly_eq_pm] using hRC) hlc j hj
    rw [← this.2]; exact hcst _ this.1
  have hgc : ∀ j, rs.g.coeff j = (P rs.g).coeff j := fun j => by
    rw [hP, coeff_pm, RingHom.id_apply]
  have hnum := RV.sum h (Finset.range n) (f := fun j => ι ((powerSumsK rs.R).getD j 0) * rs.g.coeff j)
    (g := fun j => algebraMap C L (mpsum RC.roots j) * sp ((P rs.g).coeff j))
    (fun j hj => by rw [hgc]; exact RV.mul h (hps j (Finset.mem_range.1 hj)) ⟨hg j, rfl⟩)
  have hcv := RV.div h hnum (RV.mul h hιe ⟨hB, rfl⟩) (by rw [← hιe.2]; exact mul_ne_zero heL hB0)
  refine ⟨hcv.1, hcv.2.trans ?_⟩
  rw [Finset.sum_eq_multiset_sum (s := RC.roots.toFinset), Multiset.toFinset_val, hnodup.dedup,
    Multiset.map_congr rfl hpt, Multiset.sum_map_div, ← hιe.2]
  congr 1
  have hsum : ∀ α, evalF sp (P rs.g) (algebraMap C L α) =
      ∑ j ∈ Finset.range n, sp ((P rs.g).coeff j) * algebraMap C L α ^ j := fun α =>
    h.evalF_range _ hgdeg
  rw [Multiset.map_congr rfl fun α _ => hsum α, Multiset.sum_map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.sum_map_mul_left, mul_comm, mpsum, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, map_pow]

end RootP

variable {k : ℕ} (a₀ : Fin (k + 1) → ℂ) (z₀ : ℂ)

/-- **LOC-D10. The specialization of a tower's levels** at `a₀`, with generator germs `g`
(`g 0` for `x`, `g (i+1)` for `tᵢ₊₁`): the regular elements and their germs. -/
noncomputable def specT : {n : ℕ} → TowerK (FQ k) n → (Fin (n + 1) → M z₀) →
    (LvlK (FQ k) n → Prop) × (LvlK (FQ k) n → M z₀)
  | 0, .base, g =>
    (fracReg (RegAt a₀) (fun c => algebraMap ℂ (M z₀) (evalAt a₀ c)) (g 0),
     fracSp (RegAt a₀) (fun c => algebraMap ℂ (M z₀) (evalAt a₀ c)) (g 0))
  | _ + 1, .snoc T _, g =>
    (fracReg (specT T (Fin.init g)).1 (specT T (Fin.init g)).2 (g (Fin.last _)),
     fracSp (specT T (Fin.init g)).1 (specT T (Fin.init g)).2 (g (Fin.last _)))

/-- **LOC-D11. The generator germs realize the tower at `a₀`**: `g 0 = x`, each exp generator is a
nonzero germ with `g′ = b′·g`, each log generator has `g′ = u′/u`, with `b`, `u` regular and `u`'s germ
nonzero. -/
def GensOK : {n : ℕ} → TowerK (FQ k) n → (Fin (n + 1) → M z₀) → Prop
  | 0, .base, g => g 0 = X z₀
  | _ + 1, .snoc T (.exp b), g =>
    GensOK T (Fin.init g) ∧ (specT a₀ z₀ T (Fin.init g)).1 b ∧ g (Fin.last _) ≠ 0 ∧
      (g (Fin.last _))′ = ((specT a₀ z₀ T (Fin.init g)).2 b)′ * g (Fin.last _)
  | _ + 1, .snoc T (.log u _), g =>
    GensOK T (Fin.init g) ∧ (specT a₀ z₀ T (Fin.init g)).1 u ∧
      (specT a₀ z₀ T (Fin.init g)).2 u ≠ 0 ∧
      (g (Fin.last _))′ = ((specT a₀ z₀ T (Fin.init g)).2 u)′ / (specT a₀ z₀ T (Fin.init g)).2 u

variable {n : ℕ}

/-- Level `0`'s constants: `RegAt a₀` with `evalAt a₀`, a partial ring hom into the germs. -/
theorem base_isPHom : IsPHom (RegAt a₀) (fun c : FQ k => algebraMap ℂ (M z₀) (evalAt a₀ c)) := by
  have e0 : evalAt a₀ (0 : FQ k) = 0 := by simpa using evalAt_intCast a₀ (k := k) 0
  have e1 : evalAt a₀ (1 : FQ k) = 1 := by simpa using evalAt_intCast a₀ (k := k) 1
  refine ⟨⟨by simpa using regAt_intCast a₀ (k := k) 0, by simp [e0]⟩,
    ⟨by simpa using regAt_intCast a₀ (k := k) 1, by simp [e1]⟩, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy; exact ⟨hx.add hy, by rw [evalAt_add hx hy, map_add]⟩
  · intro x y hx hy; exact ⟨hx.mul hy, by rw [evalAt_mul hx hy, map_mul]⟩
  · intro x hx; exact ⟨hx.neg, by rw [evalAt_neg hx, map_neg]⟩
  · intro x hx h0
    have h0' : evalAt a₀ x ≠ 0 := fun e => h0 (by rw [e, map_zero])
    exact ⟨hx.inv h0', by rw [evalAt_inv hx h0', map_inv₀]⟩

variable {a₀ z₀}

/-- **LOC-L2.** Every level's specialization is a partial ring hom, reading constants by `evalAt a₀`. -/
theorem specT_isPHom (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) :
    IsPHom (specT a₀ z₀ T g).1 (specT a₀ z₀ T g).2 := by
  induction T with
  | base => exact fracSp_isPHom (base_isPHom a₀ z₀) (g 0)
  | snoc T s ih => exact fracSp_isPHom (ih (Fin.init g)) _
theorem specT_cst (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {c : FQ k} (hc : RegAt a₀ c) :
    (specT a₀ z₀ T g).1 (LvlK.cst n c) ∧
      (specT a₀ z₀ T g).2 (LvlK.cst n c) = algebraMap ℂ (M z₀) (evalAt a₀ c) := by
  induction T with
  | base => exact fracSp_C (base_isPHom a₀ z₀) (g 0) hc
  | snoc T s ih =>
    obtain ⟨h1, h2⟩ := ih (Fin.init g)
    have := fracSp_C (specT_isPHom T (Fin.init g)) (g (Fin.last _)) h1
    rw [h2] at this
    exact this

/-- **LOC-L3. The specialization commutes with the derivation** on regular elements. -/
theorem specT_D (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g)
    {z : LvlK (FQ k) n} (hz : (specT a₀ z₀ T g).1 z) :
    (specT a₀ z₀ T g).1 (T.D z) ∧ (specT a₀ z₀ T g).2 (T.D z) = ((specT a₀ z₀ T g).2 z)′ := by
  induction T with
  | base =>
    let _ : Differential (FQ k) := ⟨0⟩
    have hδ : ∀ c, RegAt a₀ c → RegAt a₀ c′ ∧
        algebraMap ℂ (M z₀) (evalAt a₀ c′) = (algebraMap ℂ (M z₀) (evalAt a₀ c))′ := fun c _ => by
      have h0 : (c′ : FQ k) = 0 := rfl
      rw [h0, Risch.Analytic.const_deriv]
      exact (base_isPHom a₀ z₀).zero
    have hb := base_isPHom (k := k) a₀ z₀
    have hg' : (g 0)′ = evalF (fun c : FQ k => algebraMap ℂ (M z₀) (evalAt a₀ c))
        (CompPoly.CPolynomial.C (1 : FQ k)).toPoly (g 0) := by
      rw [CompPoly.CPolynomial.C_toPoly, hb.evalF_C _ hb.one.1, hb.one.2]
      exact (congrArg _ hg).trans (Risch.Analytic.X_deriv z₀)
    exact fracSp_deriv hb hδ _ (by rw [CompPoly.CPolynomial.C_toPoly]; exact hb.regP_C hb.one.1)
      (g 0) hg' hz
  | snoc T s ih =>
    let _ : Differential (LvlK (FQ k) _) := ⟨T.D⟩
    have hP := specT_isPHom (a₀ := a₀) T (Fin.init g)
    cases s with
    | log u hu =>
      obtain ⟨hgT, hu1, hu0, hgl⟩ := hg
      have hδ := fun c (hc : (specT a₀ z₀ T (Fin.init g)).1 c) => ih (Fin.init g) hgT hc
      obtain ⟨hDu1, hDu2⟩ := hδ u hu1
      have hq := (hP.mul hDu1 (hP.inv hu1 hu0).1)
      have hdiv : (specT a₀ z₀ T (Fin.init g)).1 (T.D u / u) ∧
          (specT a₀ z₀ T (Fin.init g)).2 (T.D u / u) =
            ((specT a₀ z₀ T (Fin.init g)).2 u)′ / (specT a₀ z₀ T (Fin.init g)).2 u := by
        rw [div_eq_mul_inv]
        refine ⟨hq.1, ?_⟩
        rw [hq.2, (hP.inv hu1 hu0).2, hDu2, div_eq_mul_inv]
      exact fracSp_deriv hP hδ _
        (by rw [CompPoly.CPolynomial.C_toPoly]; exact hP.regP_C hdiv.1) _
        (by rw [CompPoly.CPolynomial.C_toPoly, hP.evalF_C _ hdiv.1, hdiv.2]; exact hgl) hz
    | exp b =>
      obtain ⟨hgT, hb1, -, hgl⟩ := hg
      have hδ := fun c (hc : (specT a₀ z₀ T (Fin.init g)).1 c) => ih (Fin.init g) hgT hc
      obtain ⟨hDb1, hDb2⟩ := hδ b hb1
      exact fracSp_deriv hP hδ _
        (by rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
              CompPoly.CPolynomial.X_toPoly]
            exact hP.regP_mul (hP.regP_C hDb1) hP.regP_X) _
        (by rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
              CompPoly.CPolynomial.X_toPoly, hP.evalF_mul _ (hP.regP_C hDb1) hP.regP_X,
              hP.evalF_C _ hDb1, hP.evalF_X, hDb2]; exact hgl) hz

/-! # Layer C: the checked certificate at `a₀` -/

/-- A polynomial over `FQ k` read at `a₀`. -/
noncomputable def specPoly (a₀ : Fin (k + 1) → ℂ) (p : (FQ k)[X]) : ℂ[X] :=
  p.sum fun i c => Polynomial.C (evalAt a₀ c) * Polynomial.X ^ i

theorem specPoly_coeff (a₀ : Fin (k + 1) → ℂ) (p : (FQ k)[X]) (i : ℕ) :
    (specPoly a₀ p).coeff i = evalAt a₀ (p.coeff i) := by
  have e0 : evalAt a₀ (0 : FQ k) = 0 := by simpa using evalAt_intCast a₀ (k := k) 0
  rw [specPoly, Polynomial.sum, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [notMem_support_iff.1 hi, e0]

/-- Level `0`'s constants into `ℂ`. -/
theorem base_isPHomC (a₀ : Fin (k + 1) → ℂ) : IsPHom (RegAt a₀) (evalAt a₀) := by
  have e0 : evalAt a₀ (0 : FQ k) = 0 := by simpa using evalAt_intCast a₀ (k := k) 0
  have e1 : evalAt a₀ (1 : FQ k) = 1 := by simpa using evalAt_intCast a₀ (k := k) 1
  refine ⟨⟨by simpa using regAt_intCast a₀ (k := k) 0, e0⟩,
    ⟨by simpa using regAt_intCast a₀ (k := k) 1, e1⟩, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy; exact ⟨hx.add hy, evalAt_add hx hy⟩
  · intro x y hx hy; exact ⟨hx.mul hy, evalAt_mul hx hy⟩
  · intro x hx; exact ⟨hx.neg, evalAt_neg hx⟩
  · intro x hx h0; exact ⟨hx.inv h0, evalAt_inv hx h0⟩

theorem RV.listSum {K : Type} [Field K] {L : Type*} [Field L] {Reg : K → Prop} {sp : K → L}
    (h : IsPHom Reg sp) {ι : Type*} (l : List ι) {f : ι → K} {g : ι → L}
    (hf : ∀ i ∈ l, RV Reg sp (f i) (g i)) : RV Reg sp (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => simpa using RV.zero h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact RV.add h (hf a (List.mem_cons_self ..)) (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

/-- The roots of a root sum's `R` at `a₀`. -/
noncomputable def rootsAt (a₀ : Fin (k + 1) → ℂ) (rs : RootSumC (FQ k) (LvlK (FQ k) n)) : Finset ℂ :=
  open Classical in (specPoly a₀ (CompPoly.CPolynomial.toPoly rs.R)).roots.toFinset

/-- `S(α)` read at `a₀`. -/
noncomputable def rootArgAt (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
    (rs : RootSumC (FQ k) (LvlK (FQ k) n)) (α : ℂ) : M z₀ :=
  evalF (specT a₀ z₀ T g).2 (CompPoly.CPolynomial.toPoly rs.S) (algebraMap ℂ (M z₀) α)

/-- **LOC-D12. Every datum of the certificate is regular at `a₀`**, with the nonvanishing the
check's divisions need: log arguments' germs, `B`'s germ, `e` and `R`'s leading coefficient at `a₀`. -/
def AllReg (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (f : LvlK (FQ k) n)
    (c : TowerIntegralCertK T f) : Prop :=
  let Rg := (specT a₀ z₀ T g).1
  let sp := (specT a₀ z₀ T g).2
  let RP : CompPoly.CPolynomial (FQ k) → Prop := fun p =>
    ∀ i, RegAt a₀ ((CompPoly.CPolynomial.toPoly p).coeff i)
  let LP : CompPoly.CPolynomial (LvlK (FQ k) n) → Prop := fun p =>
    ∀ i, Rg ((CompPoly.CPolynomial.toPoly p).coeff i)
  Rg f ∧ Rg c.v ∧ (∀ cu ∈ c.logs, RegAt a₀ cu.1 ∧ Rg cu.2 ∧ sp cu.2 ≠ 0) ∧
  ∀ rs ∈ c.roots, RP rs.R ∧ RP rs.u ∧ RP rs.v ∧
    evalAt a₀ (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ≠ 0 ∧
    RegAt a₀ rs.e ∧ evalAt a₀ rs.e ≠ 0 ∧ Rg rs.B ∧ sp rs.B ≠ 0 ∧
    LP rs.S ∧ LP rs.A ∧ LP rs.Q ∧ LP rs.g ∧ LP rs.H

/-- **LOC-C. A checked certificate holds at `a₀`** (S14′ through the specialization): with
`checkTowerIntegralK`, realized generators and every datum regular. -/
theorem loc_sound (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hg : GensOK a₀ z₀ T g)
    (hr : AllReg (a₀ := a₀) (z₀ := z₀) T g f c) :
    (specT a₀ z₀ T g).2 f = ((specT a₀ z₀ T g).2 c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M z₀) (evalAt a₀ cu.1) *
        Differential.logDeriv ((specT a₀ z₀ T g).2 cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsAt a₀ rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArgAt (a₀ := a₀) T g rs α)).sum := by
  classical
  letI : Differential (LvlK (FQ k) n) := ⟨T.D⟩
  have h := specT_isPHom (a₀ := a₀) T g
  obtain ⟨hf, hv, hlogs, hroots⟩ := hr
  simp only [checkTowerIntegralK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨-, hok⟩, hfe⟩ := hc
  have hD : ∀ z, (specT a₀ z₀ T g).1 z → RV (specT a₀ z₀ T g).1 (specT a₀ z₀ T g).2 (T.D z)
      ((specT a₀ z₀ T g).2 z)′ := fun z hz => specT_D T g hg hz
  have hcst : ∀ c, RegAt a₀ c → RV (specT a₀ z₀ T g).1 (specT a₀ z₀ T g).2 (LvlK.cst n c)
      (algebraMap ℂ (M z₀) (evalAt a₀ c)) := fun c hc => specT_cst T g hc
  have hL := RV.listSum h c.logs (f := fun cu => LvlK.cst n cu.1 * (T.D cu.2 / cu.2))
    (g := fun cu => algebraMap ℂ (M z₀) (evalAt a₀ cu.1) *
        Differential.logDeriv ((specT a₀ z₀ T g).2 cu.2)) fun cu hcu => by
      obtain ⟨h1, h2, h3⟩ := hlogs cu hcu
      exact RV.mul h (hcst _ h1) (RV.div h (hD _ h2) ⟨h2, rfl⟩ h3)
  have hRt := RV.listSum h c.roots (f := contribK (LvlK.cst n))
    (g := fun rs => ∑ α ∈ rootsAt a₀ rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArgAt (a₀ := a₀) T g rs α)) fun rs hrs => by
      obtain ⟨hR, hu, hv', hlc, he, he0, hB, hB0, hS, hA, hQ, hg', hH⟩ := hroots rs hrs
      exact contribK_soundP (base_isPHomC a₀) h (LvlK.cst n) hcst hD
        (fun c => Risch.Analytic.const_deriv z₀ c) rs (hok rs hrs) hR hu hv' hlc he he0 hB hB0
        hS hA hQ hg' hH _ (specPoly_coeff a₀ _)
  have hall := RV.add h (RV.add h (hD _ hv) hL) hRt
  rw [← hfe] at hall
  exact hall.2

/-- **LOC-D13.** The antiderivative germ at `a₀` with chosen local logarithms (AC-3b's `antiGermK`
with `φ ↦ specT`, `κ' ↦ evalAt a₀`). -/
noncomputable def antiGermAt (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (ℓ : LvlK (FQ k) n → M z₀)
    (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀) : M z₀ :=
  (specT a₀ z₀ T g).2 c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (evalAt a₀ cu.1) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsAt a₀ rs, algebraMap ℂ (M z₀) α * ρ rs α).sum

/-- **LOC-C′. The germ claim at `a₀`**: for every choice of local logarithms of the log arguments and
root-sum arguments, the antiderivative germ differentiates to the specialized integrand. -/
theorem loc_germ (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {f : LvlK (FQ k) n}
    (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hg : GensOK a₀ z₀ T g)
    (hr : AllReg (a₀ := a₀) (z₀ := z₀) T g f c) (ℓ : LvlK (FQ k) n → M z₀)
    (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀)
    (hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = (specT a₀ z₀ T g).2 cu.2)
    (hρ : ∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs,
      ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgAt (a₀ := a₀) T g rs α) :
    (antiGermAt (a₀ := a₀) T g c ℓ ρ)′ = (specT a₀ z₀ T g).2 f := by
  rw [loc_sound T g c hc hg hr, antiGermAt, map_add, map_add, map_list_sum, map_list_sum,
    List.map_map, List.map_map]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu hcu => ?_
    obtain ⟨hA, hE⟩ := hℓ cu hcu
    simp only [Function.comp_apply, Derivation.leibniz, Risch.Analytic.const_deriv, smul_eq_mul,
      mul_zero, add_zero]
    rw [← hE, Risch.Analytic.logDeriv_expAn z₀ hA, mul_comm]
  · refine List.map_congr_left fun rs hrs => ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨hA, hE⟩ := hρ rs hrs α hα
    rw [Derivation.leibniz, Risch.Analytic.const_deriv, smul_zero, add_zero, smul_eq_mul, ← hE,
      Risch.Analytic.logDeriv_expAn z₀ hA, mul_comm]

end Risch.Loc
