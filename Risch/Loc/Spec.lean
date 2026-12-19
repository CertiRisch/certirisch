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

end Frac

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

variable {a₀ z₀} {n : ℕ}

/-- **LOC-L2.** Every level's specialization is a partial ring hom, reading constants by `evalAt a₀`. -/
theorem specT_isPHom (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) :
    IsPHom (specT a₀ z₀ T g).1 (specT a₀ z₀ T g).2 := by
  sorry
theorem specT_cst (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) {c : FQ k} (hc : RegAt a₀ c) :
    (specT a₀ z₀ T g).1 (LvlK.cst n c) ∧
      (specT a₀ z₀ T g).2 (LvlK.cst n c) = algebraMap ℂ (M z₀) (evalAt a₀ c) := by
  sorry

/-- **LOC-L3. The specialization commutes with the derivation** on regular elements. -/
theorem specT_D (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g)
    {z : LvlK (FQ k) n} (hz : (specT a₀ z₀ T g).1 z) :
    (specT a₀ z₀ T g).1 (T.D z) ∧ (specT a₀ z₀ T g).2 (T.D z) = ((specT a₀ z₀ T g).2 z)′ := by
  sorry

/-! # Layer C: the checked certificate at `a₀` -/

/-- A polynomial over `FQ k` read at `a₀`. -/
noncomputable def specPoly (a₀ : Fin (k + 1) → ℂ) (p : (FQ k)[X]) : ℂ[X] :=
  p.sum fun i c => Polynomial.C (evalAt a₀ c) * Polynomial.X ^ i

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
  sorry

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
  sorry

end Risch.Loc
