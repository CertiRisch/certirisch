import Risch.Route.Run3
import Risch.NLM.SoundNE
import Risch.G0K.Param

/-!
# ADR 0028, amendment R (signed off 2026-11-15 as draft v2): `routeExpr4`

`routeExpr4` calls ADR 0024's `routeExpr3` first and acts only where it has no verdict: there it
runs ADR 0028's `runG0X` on the same `e`, and returns its answer unless `runG0X` refuses.
`routeExpr3` is unchanged. Definitions RR1–RR4 and statements RR5–RR14 are the amendment's
Appendix A verbatim (only this module docstring differs, and RR13/RR14 carry their proofs, their
docstrings saying so).

RR13's proof (`Risch.Route.RR`): on a G0X input the radicand `a·e^{qx} + b` contains an `exp` (else
`nf`'s coefficient is killed by `d/dt`, so `a = 0`), and `toLvl0 none` fails on it (else the
coefficient is killed by `d/dx` coefficientwise, so `b` is a rational constant, which the guard
rejects); `sqRadicands` lists at most the one radicand. RR14: with `toXY = toXYk = none` every
router returns ADR 0008's answer, whatever the producers.
-/

namespace Risch.Route.RR

open Risch Risch.Build Risch.NLM Risch.Route CompPoly
open scoped Differential

/-! ## `nf`'s operations stay in any subfield containing the coefficients -/

section Closure

variable (K : Subfield (Lvl 1))

def AllIn (s : List Term) : Prop := ∀ p ∈ s, p.2 ∈ K

variable {K}

lemma allIn_addTerm {s : List Term} (hs : AllIn K s) {t : Term} (ht : t.2 ∈ K) :
    AllIn K (addTerm s t) := by
  intro p hp
  unfold addTerm at hp
  split_ifs at hp
  · exact hs p hp
  · split at hp
    · rename_i u hu
      have huK := hs u (List.mem_of_find?_eq_some hu)
      dsimp only at hp
      split_ifs at hp
      · exact hs p (List.mem_filter.mp hp).1
      · rcases List.mem_append.mp hp with h | h
        · exact hs p (List.mem_filter.mp h).1
        · rw [List.mem_singleton.mp h]; exact K.add_mem huK ht
    · rcases List.mem_append.mp hp with h | h
      · exact hs p h
      · rw [List.mem_singleton.mp h]; exact ht

lemma allIn_addSum : ∀ (t s : List Term), AllIn K s → AllIn K t → AllIn K (addSum s t) := by
  intro t
  induction t with
  | nil => intro s hs _; exact hs
  | cons a t ih =>
    intro s hs ht
    exact ih _ (allIn_addTerm hs (ht a (List.mem_cons_self ..)))
      (fun p hp => ht p (List.mem_cons_of_mem _ hp))

lemma allIn_mulSum (s t : List Term) (hs : AllIn K s) (ht : AllIn K t) : AllIn K (mulSum s t) := by
  unfold mulSum
  have inner : ∀ (a : Term), a.2 ∈ K → ∀ (t acc : List Term), AllIn K acc → AllIn K t →
      AllIn K (t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) := by
    intro a ha t
    induction t with
    | nil => intro acc hacc _; exact hacc
    | cons b t ih =>
      intro acc hacc ht
      exact ih _ (allIn_addTerm hacc (K.mul_mem ha (ht b (List.mem_cons_self ..))))
        (fun p hp => ht p (List.mem_cons_of_mem _ hp))
  have outer : ∀ (s acc : List Term), AllIn K acc → AllIn K s →
      AllIn K (s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc)
        acc) := by
    intro s
    induction s with
    | nil => intro acc hacc _; exact hacc
    | cons a s ih =>
      intro acc hacc hs
      exact ih _ (inner a (hs a (List.mem_cons_self ..)) t acc hacc ht)
        (fun p hp => hs p (List.mem_cons_of_mem _ hp))
  exact outer s [] (fun p hp => by simp at hp) hs

lemma allIn_powSum (s : List Term) (hs : AllIn K s) : ∀ k, AllIn K (powSum s k) := by
  intro k
  induction k with
  | zero => intro p hp; simp [powSum] at hp; rw [hp]; exact K.one_mem
  | succ k ih => exact allIn_mulSum _ _ ih hs

end Closure

/-! ## Kernels of derivations are subfields -/

def kerField (D : Derivation ℤ (Lvl 1) (Lvl 1)) : Subfield (Lvl 1) where
  carrier := {z | D z = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [D.map_add, ha, hb, add_zero]
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  neg_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at *; rw [D.map_neg, ha, neg_zero]
  inv_mem' := fun a ha => by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h0 : a = 0
    · rw [h0, inv_zero]; exact D.map_zero
    · rw [Derivation.leibniz_inv, ha, smul_zero]


lemma mem_kerField {D : Derivation ℤ (Lvl 1) (Lvl 1)} {z : Lvl 1} : z ∈ kerField D ↔ D z = 0 :=
  Iff.rfl

/-! ## `nf`'s coefficients -/

section NF

variable {K : Subfield (Lvl 1)} (q : ℚ) (rad : Expr)

lemma sub_add {s a b : Expr} (h : s ∈ a.subterms ∨ s ∈ b.subterms) : s ∈ (Expr.add a b).subterms :=
  Expr.mem_subterms_add.mpr (.inr h)
lemma sub_mul {s a b : Expr} (h : s ∈ a.subterms ∨ s ∈ b.subterms) : s ∈ (Expr.mul a b).subterms :=
  Expr.mem_subterms_mul.mpr (.inr h)
lemma sub_un {s a : Expr} {f : Expr → Expr} (hf : (f a).allSub = a.allSub ++ [f a])
    (h : s ∈ a.subterms) : s ∈ (f a).subterms :=
  (Expr.mem_subterms_unary hf).mpr (.inr h)

/-- **No `exp`:** `nf`'s coefficients lie in any subfield containing `x`. -/
lemma nf_allIn_noExp (hx : Lvl.x 1 ∈ K) : ∀ (a : Expr) (s : List Term), nf q rad a = some s →
    (∀ sub ∈ a.subterms, ∀ y, sub ≠ .exp y) → AllIn K s := by
  intro a
  induction a with
  | x => intro s h _; simp only [nf, Option.some.injEq] at h; subst h; intro p hp; simp at hp; rw [hp]; exact hx
  | rat r =>
    intro s h _; simp only [nf, Option.some.injEq] at h; subst h
    exact allIn_addTerm (fun p hp => by simp at hp) (SubfieldClass.ratCast_mem K r)
  | log a _ => intro s h _; simp [nf] at h
  | exp a _ => intro s _ hne; exact absurd rfl (hne _ (Risch.NLM.Core.self_mem_subterms _) a)
  | add a b iha ihb =>
    intro s h hne
    rcases ha : nf q rad a with _ | sa <;> rcases hb : nf q rad b with _ | sb <;> simp [nf, ha, hb] at h
    subst h
    exact allIn_addSum _ _ (iha sa ha fun x hx => hne x (sub_add (.inl hx)))
      (ihb sb hb fun x hx => hne x (sub_add (.inr hx)))
  | mul a b iha ihb =>
    intro s h hne
    rcases ha : nf q rad a with _ | sa <;> rcases hb : nf q rad b with _ | sb <;> simp [nf, ha, hb] at h
    subst h
    exact allIn_mulSum _ _ (iha sa ha fun x hx => hne x (sub_mul (.inl hx)))
      (ihb sb hb fun x hx => hne x (sub_mul (.inr hx)))
  | neg a iha =>
    intro s h hne
    rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at h
    subst h
    have := iha sa ha fun x hx => hne x (sub_un (f := Expr.neg) rfl hx)
    intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    exact K.neg_mem (this u hu)
  | inv a iha =>
    intro s h hne
    rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at h
    have := iha sa ha fun x hx => hne x (sub_un (f := Expr.inv) rfl hx)
    rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
    · simp at h
    swap
    · simp at h
    · simp only [Option.some.injEq] at h; subst h
      intro p hp; simp at hp; rw [hp]
      exact K.inv_mem (this _ (List.mem_singleton_self _))
  | zpow a k iha =>
    intro s h hne
    rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at h
    have := iha sa ha fun x hx => hne x (sub_un (f := fun a => Expr.zpow a k) rfl hx)
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h; subst h; exact allIn_powSum _ this _
    · simp only [hk, ↓reduceIte] at h
      rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
      · simp at h
      swap
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        intro p hp; simp at hp; rw [hp]
        exact zpow_mem (this _ (List.mem_singleton_self _)) _

/-- `toXY`'s atom map on the route `sub (exp q₀)`. -/
def atomL (q₀ : ℚ) (s : Expr) : Option (Lvl 0) := (linExp? s).map fun r => (Lvl.x 0) ^ (r / q₀).num

/-- **No bare `x`:** where `toLvl0 none` succeeds and every `exp`/`log` is a linear exponential,
`nf`'s coefficients lie in any subfield containing `t`. -/
lemma nf_allIn_noX (ht : (Lvl.t 0 : Lvl 1) ∈ K) (q₀ : ℚ) : ∀ (a : Expr) (v : Lvl 0) (s : List Term),
    toLvl0 none (atomL q₀) a = some v → nf q rad a = some s →
    (∀ sub ∈ a.subterms, isExpLog sub = true → (linExp? sub).isSome) → AllIn K s := by
  intro a
  induction a with
  | x => intro v s hv _ _; simp [toLvl0, atomL, linExp?] at hv
  | rat r =>
    intro v s _ h _; simp only [nf, Option.some.injEq] at h; subst h
    exact allIn_addTerm (fun p hp => by simp at hp) (SubfieldClass.ratCast_mem K r)
  | log a _ =>
    intro v s _ _ hl
    have := hl _ (Risch.NLM.Core.self_mem_subterms _) rfl
    simp [linExp?] at this
  | exp a _ =>
    intro v s _ h hl
    rw [nf] at h
    rcases hle : linExp? (Expr.exp a) with _ | r
    · have := hl _ (Risch.NLM.Core.self_mem_subterms _) rfl
      rw [hle] at this; simp at this
    · simp only [hle] at h
      split_ifs at h
      simp only [Option.some.injEq] at h; subst h
      intro p hp; simp at hp; rw [hp]; exact zpow_mem ht _
  | add a b iha ihb =>
    intro v s hv h hl
    simp only [toLvl0, atomL, linExp?, Option.map_none, Option.orElse_none] at hv
    rcases hva : toLvl0 none (atomL q₀) a with _ | va <;> rcases hvb : toLvl0 none (atomL q₀) b with _ | vb <;>
      simp [hva, hvb] at hv
    rcases ha : nf q rad a with _ | sa <;> rcases hb : nf q rad b with _ | sb <;> simp [nf, ha, hb] at h
    subst h
    exact allIn_addSum _ _ (iha va sa hva ha fun x hx => hl x (sub_add (.inl hx)))
      (ihb vb sb hvb hb fun x hx => hl x (sub_add (.inr hx)))
  | mul a b iha ihb =>
    intro v s hv h hl
    simp only [toLvl0, atomL, linExp?, Option.map_none, Option.orElse_none] at hv
    rcases hva : toLvl0 none (atomL q₀) a with _ | va <;> rcases hvb : toLvl0 none (atomL q₀) b with _ | vb <;>
      simp [hva, hvb] at hv
    rcases ha : nf q rad a with _ | sa <;> rcases hb : nf q rad b with _ | sb <;> simp [nf, ha, hb] at h
    subst h
    exact allIn_mulSum _ _ (iha va sa hva ha fun x hx => hl x (sub_mul (.inl hx)))
      (ihb vb sb hvb hb fun x hx => hl x (sub_mul (.inr hx)))
  | neg a iha =>
    intro v s hv h hl
    simp only [toLvl0, atomL, linExp?, Option.map_none, Option.orElse_none] at hv
    rcases hva : toLvl0 none (atomL q₀) a with _ | va <;> simp [hva] at hv
    rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at h
    subst h
    have := iha va sa hva ha fun x hx => hl x (sub_un (f := Expr.neg) rfl hx)
    intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    exact K.neg_mem (this u hu)
  | inv a iha =>
    intro v s hv h hl
    simp only [toLvl0, atomL, linExp?, Option.map_none, Option.orElse_none] at hv
    rcases hva : toLvl0 none (atomL q₀) a with _ | va <;> simp [hva] at hv
    rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at h
    have := iha va sa hva ha fun x hx => hl x (sub_un (f := Expr.inv) rfl hx)
    rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
    · simp at h
    swap
    · simp at h
    · simp only [Option.some.injEq] at h; subst h
      intro p hp; simp at hp; rw [hp]
      exact K.inv_mem (this _ (List.mem_singleton_self _))
  | zpow a k iha =>
    intro v s hv h hl
    simp only [toLvl0, atomL, linExp?, Option.map_none, Option.orElse_none] at hv
    rcases hva : toLvl0 none (atomL q₀) a with _ | va <;> simp [hva] at hv
    rcases ha : nf q rad a with _ | sa <;> simp [nf, ha] at h
    have := iha va sa hva ha fun x hx => hl x (sub_un (f := fun a => Expr.zpow a k) rfl hx)
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h; subst h; exact allIn_powSum _ this _
    · simp only [hk, ↓reduceIte] at h
      rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
      · simp at h
      swap
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        intro p hp; simp at hp; rw [hp]
        exact zpow_mem (this _ (List.mem_singleton_self _)) _

end NF

/-! ## The two derivations: `d/dt` (with `x′ = 0`) and `d/dx` (with `t′ = 0`) -/

section Derivs

/-- `d/dt` on `ℚ(x)(t)`: the zero derivation on `ℚ(x)`, `t′ = 1`. -/
noncomputable def Dt : Derivation ℤ (Lvl 1) (Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨0⟩
  Frac.derivation (CPolynomial.C 1)

/-- `d/dx` coefficientwise on `ℚ(x)(t)`: `t′ = 0`. -/
noncomputable def Dx : Derivation ℤ (Lvl 1) (Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  Frac.derivation 0

lemma Dt_up (c : Lvl 0) : Dt (Lvl.up c) = 0 := by
  letI : Differential (Lvl 0) := ⟨0⟩
  have := Frac.derivation_C (K := Lvl 0) (CPolynomial.C 1) c
  exact this.trans (by rw [show c′ = (0 : Derivation ℤ (Lvl 0) (Lvl 0)) c from rfl,
    Derivation.zero_apply, map_zero]; rfl)

lemma Dt_t : Dt (Lvl.t 0) = 1 := by
  letI : Differential (Lvl 0) := ⟨0⟩
  have := Frac.derivation_X_of_C (K := Lvl 0) (1 : Lvl 0)
  exact this.trans (map_one _)

lemma Dx_up (c : Lvl 0) : Dx (Lvl.up c) = Lvl.up (Tower.base.D c) := by
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  exact Frac.derivation_C (K := Lvl 0) 0 c

lemma Dx_t : Dx (Lvl.t 0) = 0 := by
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  have := Frac.derivation_X (K := Lvl 0) 0
  rw [← Frac.ofP_eq_mk] at this
  exact this.trans (by
    apply Frac.toRF_injective
    simp [RatFn.toRatFunc, RatFn.ofPoly]
    exact (Frac.toRF_zero (K := Lvl 0)).symm)

/-- `a·t + b` killed by `d/dt` has `a = 0`. -/
lemma a_zero_of_Dt {a b : Lvl 0} (h : Dt (Lvl.up a * Lvl.t 0 + Lvl.up b) = 0) : a = 0 := by
  rw [Derivation.map_add, Derivation.leibniz, Dt_t, Dt_up, Dt_up] at h
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h
  exact Lvl.up_injective (h.trans (map_zero _).symm)

/-- `a·t + b` killed by `d/dx` (coefficientwise) has `b` a rational constant. -/
lemma b_const_of_Dx {a b : Lvl 0} (h : Dx (Lvl.up a * Lvl.t 0 + Lvl.up b) = 0) :
    ∃ q : ℚ, b = (q : Lvl 0) := by
  rw [Derivation.map_add, Derivation.leibniz, Dx_t, Dx_up, Dx_up] at h
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  have hDa : Tower.base.D a = 0 := by
    by_contra hne
    apply Lvl.t_ne_up (-(Tower.base.D b) / Tower.base.D a)
    have hu : Lvl.up (Tower.base.D a) ≠ 0 := (map_ne_zero _).mpr hne
    rw [map_div₀, map_neg]
    field_simp
    linear_combination h
  rw [hDa, map_zero, mul_zero, zero_add] at h
  exact IsRegularTower.base b (Lvl.up_injective (h.trans (map_zero _).symm))

end Derivs

/-! ## The guard rejects a constant `b` -/

section Guard

open Polynomial

/-- A constant polynomial's validated factorization has no non-constant factor. -/
lemma sqfMults_const {p : Poly ℚ} (hp : (p : ℚ[X]).natDegree = 0) :
    sqfMults p = none ∨ sqfMults p = some [] := by
  unfold sqfMults
  cases hl : Poly.squarefreeFactor p with
  | none => left; simp
  | some l =>
    right
    simp only [Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq]
    rw [List.filterMap_eq_nil_iff]
    rintro ⟨f, i⟩ hfi
    obtain ⟨-, hi, hf⟩ := List.mem_zipIdx hfi
    simp only [Nat.sub_zero, zero_add] at hi hf ⊢
    rw [hf]
    obtain ⟨hprod, hsq, -⟩ := Poly.squarefreeFactor_spec hl
    have hp0 : p ≠ 0 := by intro h0; rw [h0] at hl; simp [Poly.squarefreeFactor] at hl
    have hp0' : (p : ℚ[X]) ≠ 0 := fun h0 => hp0 ((CompPoly.CPolynomial.toPoly_eq_zero_iff _).mp h0)
    have hmem : CompPoly.CPolynomial.toPoly l[i] ^ (i + 1) ∈
        l.mapIdx (fun j (a : Poly ℚ) => CompPoly.CPolynomial.toPoly a ^ (j + 1)) :=
      List.mem_mapIdx.mpr ⟨i, hi, rfl⟩
    have hdvd : CompPoly.CPolynomial.toPoly l[i] ∣ (p : ℚ[X]) := by
      rw [hprod]
      exact (dvd_pow_self _ (Nat.succ_ne_zero i)).trans ((List.dvd_prod hmem).mul_left _)
    have := natDegree_le_of_dvd hdvd hp0'
    rw [hp, Nat.le_zero, ← CompPoly.CPolynomial.natDegree_toPoly] at this
    simp [this]

lemma guard_const (q : ℚ) {n : ℕ} (hn : 2 ≤ n) : notPowerGuard (q : Lvl 0) n = false := by
  have hnum := (Risch.G0K.toRK_num_denom (K := ℚ) (q : Lvl 0)).1
  have hden := (Risch.G0K.toRK_num_denom (K := ℚ) (q : Lvl 0)).2
  have hq : Risch.G0K.toRK (K := ℚ) (q : Lvl 0) = RatFunc.C q := by
    rw [map_ratCast]; exact (eq_ratCast RatFunc.C q).symm
  rw [hq, RatFunc.num_C] at hnum
  rw [hq, RatFunc.denom_C] at hden
  have h1 := sqfMults_const (p := (q : Lvl 0).1.num) (by rw [← hnum, natDegree_C])
  have h2 := sqfMults_const (p := (q : Lvl 0).1.den) (by rw [← hden, natDegree_one])
  have hne : (n.primeFactorsList.dedup) ≠ [] := by
    rw [Ne, List.dedup_eq_nil, Nat.primeFactorsList_eq_nil]; omega
  unfold notPowerGuard
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [h1, h2, Bool.and_false]
  simp only [List.append_nil, List.any_nil, Bool.and_eq_false_iff]
  right
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  exact List.all_eq_false.mpr ⟨d, hd, by simp⟩

end Guard

/-! ## `radicand` on a G0X input -/

section Rad

/-- Folding `radStep` when every non-integer radical node has radicand `rad`. -/
lemma radFold (rad : Expr) : ∀ (l : List Expr) (acc : Option (Option (Expr × ℕ))),
    (∀ s ∈ l, ∀ c a, radNode? s = some (c, a) → c.den ≠ 1 → a = rad) →
    (acc = some none ∨ ∃ N, acc = some (some (rad, N))) →
    ((∃ s ∈ l, ∃ c, radNode? s = some (c, rad) ∧ c.den ≠ 1) ∨ ∃ N, acc = some (some (rad, N))) →
    ∃ N, l.foldl radStep acc = some (some (rad, N)) := by
  intro l
  induction l with
  | nil =>
    intro acc _ _ hex
    rcases hex with ⟨s, hs, -⟩ | h
    · simp at hs
    · exact h
  | cons s l ih =>
    intro acc hall hacc hex
    rw [List.foldl_cons]
    have hall' := fun s' hs' => hall s' (List.mem_cons_of_mem _ hs')
    rcases hr : radNode? s with _ | ⟨c, a⟩
    · have hstep : radStep acc s = acc := by
        rcases hacc with rfl | ⟨N, rfl⟩ <;> simp [radStep, hr]
      rw [hstep]
      refine ih acc hall' hacc ?_
      rcases hex with ⟨s', hs', c', hc', hd⟩ | h
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · rw [hr] at hc'; cases hc'
        · exact .inl ⟨s', hs', c', hc', hd⟩
      · exact .inr h
    · by_cases hd : c.den = 1
      · have hstep : radStep acc s = acc := by
          rcases hacc with rfl | ⟨N, rfl⟩ <;> simp [radStep, hr, hd]
        rw [hstep]
        refine ih acc hall' hacc ?_
        rcases hex with ⟨s', hs', c', hc', hd'⟩ | h
        · rcases List.mem_cons.mp hs' with rfl | hs'
          · rw [hr] at hc'; cases hc'; exact absurd hd hd'
          · exact .inl ⟨s', hs', c', hc', hd'⟩
        · exact .inr h
      · have ha : a = rad := hall s (List.mem_cons_self ..) c a hr hd
        subst ha
        rcases hacc with rfl | ⟨N, rfl⟩
        · have hstep : radStep (some none) s = some (some (a, c.den)) := by
            simp [radStep, hr, hd]
          rw [hstep]; exact ih _ hall' (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩)
        · have hstep : radStep (some (some (a, N))) s = some (some (a, Nat.lcm N c.den)) := by
            simp [radStep, hr, hd]
          rw [hstep]; exact ih _ hall' (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩)

/-- On a G0X input, `radicand e` is `some (some (rad, N))`. -/
lemma radicand_of_toG0X {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    ∃ N, radicand e = some (some (P.rad, N)) := by
  obtain ⟨-, ⟨c0, hhead⟩, hall, -⟩ := Risch.NLM.Core.toG0X_facts h
  have hmem : (c0, P.rad) ∈ radNodes e := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hhead
    rw [hys]; exact List.mem_cons_self ..
  rw [radicand_eq]
  refine radFold P.rad e.subterms (some none) (fun s hs c a hr hd => ?_) (.inl rfl) ?_
  · have : (c, a) ∈ radNodes e := by
      simp only [radNodes, List.mem_filterMap]
      exact ⟨s, hs, by simp [hr, hd]⟩
    exact hall _ this
  · left
    simp only [radNodes, List.mem_filterMap] at hmem
    obtain ⟨s, hs, hm⟩ := hmem
    split at hm
    · rename_i c a hr
      split_ifs at hm with hd
      cases hm
      exact ⟨s, hs, c0, hr, hd⟩
    · cases hm

end Rad


/-! ## RR13 -/

/-- What `toG0X` computed for the radicand. -/
lemma toG0X_rad {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    ∃ cA, nf P.q P.rad P.rad = some [(0, cA)] ∧ linTheta cA = some (P.a, P.b) := by
  simp only [toG0X, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨q, hq, A, hA, hall, hn, hrest⟩ := h
  split at hrest
  swap
  · cases hrest
  rename_i cA hcA
  simp only [Option.bind_eq_some_iff, Option.ite_none_left_eq_some, not_or] at hrest
  obtain ⟨ab, hab, -, -, s, -, F, -, -, hPeq⟩ := hrest
  simp only [pure, Option.some.injEq] at hPeq
  subst hPeq
  exact ⟨cA, hcA, hab⟩

/-- On a G0X input, `toXY` refuses: the radicand contains `exp` (else `a = 0`), and `toLvl0 none`
fails on it (else `b` is a rational constant, which the guard rejects). -/
lemma toXY_none_of_toG0X {e : Expr} {P : G0XProblem} (h : toG0X e = some P) : toXY e = none := by
  obtain ⟨N, hrad⟩ := radicand_of_toG0X h
  obtain ⟨cA, hnf, hab⟩ := toG0X_rad h
  obtain ⟨-, hn2, ha0, -⟩ := Risch.NLM.toG0X_spec h
  obtain ⟨-, -, -, -, -, -, hguard⟩ := Risch.NLM.Core.toG0X_facts h
  have hcA : cA = Lvl.up P.a * Lvl.t 0 + Lvl.up P.b := by
    simpa using Risch.NLM.Core.linTheta_spec hab (RingHom.id (Lvl 1))
  -- an `exp`-free radicand would give `a = 0`
  have noExp : (∀ sub ∈ P.rad.subterms, ∀ y, sub ≠ .exp y) → False := by
    intro hne
    have hx : Lvl.x 1 ∈ kerField Dt := mem_kerField.mpr (Dt_up (Lvl.x 0))
    have hK := nf_allIn_noExp (K := kerField Dt) P.q P.rad hx P.rad _ hnf hne
    have hmem : Dt cA = 0 := mem_kerField.mp (hK ((0 : ℚ), cA) (List.mem_singleton_self _))
    rw [hcA] at hmem
    exact ha0 (a_zero_of_Dt hmem)
  unfold toXY
  rw [hrad]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split_ifs with h1 h2 h3
  · exfalso
    refine noExp fun sub hsub y hy => ?_
    subst hy
    have : Expr.exp y ∈ List.filter isExpLog P.rad.subterms := List.mem_filter.mpr ⟨hsub, rfl⟩
    rw [List.isEmpty_iff.mp h1] at this
    simp at this
  · cases hv : toLvl0 none (fun s => Option.map (fun q => Lvl.x 0 ^ (q / ratGcd
        (List.filterMap linExp? e.subterms)).num) (linExp? s)) P.rad with
    | none => rfl
    | some v =>
      exfalso
      have hall : ∀ sub ∈ P.rad.subterms, isExpLog sub = true → (linExp? sub).isSome := by
        intro sub hsub hel
        exact List.all_eq_true.mp h2 sub (List.mem_filter.mpr ⟨hsub, hel⟩)
      have ht : (Lvl.t 0 : Lvl 1) ∈ kerField Dx := mem_kerField.mpr Dx_t
      have hK := nf_allIn_noX (K := kerField Dx) P.q P.rad ht _ P.rad v _ hv hnf hall
      have hmem : Dx cA = 0 := mem_kerField.mp (hK ((0 : ℚ), cA) (List.mem_singleton_self _))
      rw [hcA] at hmem
      obtain ⟨q, hq⟩ := b_const_of_Dx hmem
      rw [hq, guard_const q hn2] at hguard
      cases hguard
  · exfalso
    refine noExp fun sub hsub y hy => ?_
    subst hy
    have : Expr.exp y ∈ List.filter isExpLog P.rad.subterms := List.mem_filter.mpr ⟨hsub, rfl⟩
    rw [h3] at this
    simp at this
  · rfl


/-- `sqRadicands`'s step. -/
def sqStep (acc : Option (List Expr)) (s : Expr) : Option (List Expr) := do
  let cur ← acc
  match radNode? s with
  | some (c, a) =>
    if c.den = 1 then pure cur
    else if c.den = 2 then pure (if cur.contains a then cur else cur ++ [a])
    else none
  | none => pure cur

lemma sqRadicands_eq (e : Expr) : sqRadicands e = e.subterms.foldl sqStep (some []) := rfl

lemma sqFold (rad : Expr) : ∀ (l : List Expr) (acc : Option (List Expr)),
    (∀ s ∈ l, ∀ c a, radNode? s = some (c, a) → c.den ≠ 1 → a = rad) →
    (acc = none ∨ acc = some [] ∨ acc = some [rad]) →
    (l.foldl sqStep acc = none ∨ l.foldl sqStep acc = some [] ∨
      l.foldl sqStep acc = some [rad]) := by
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons s l ih =>
    intro acc hall hacc
    rw [List.foldl_cons]
    refine ih _ (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs')) ?_
    rcases hacc with rfl | rfl | rfl
    · left; simp [sqStep]
    · rcases hr : radNode? s with _ | ⟨c, a⟩
      · right; left; simp [sqStep, hr]
      · by_cases h1 : c.den = 1
        · right; left; simp [sqStep, hr, h1]
        · have ha := hall s (List.mem_cons_self ..) c a hr h1
          subst ha
          by_cases h2 : c.den = 2
          · right; right; simp [sqStep, hr, h1, h2]
          · left; simp [sqStep, hr, h1, h2]
    · rcases hr : radNode? s with _ | ⟨c, a⟩
      · right; right; simp [sqStep, hr]
      · by_cases h1 : c.den = 1
        · right; right; simp [sqStep, hr, h1]
        · have ha := hall s (List.mem_cons_self ..) c a hr h1
          subst ha
          by_cases h2 : c.den = 2
          · right; right; simp [sqStep, hr, h1, h2]
          · left; simp [sqStep, hr, h1, h2]

/-- On a G0X input, `toXYk` refuses: at most one square-root radicand. -/
lemma toXYk_none_of_toG0X {e : Expr} {P : G0XProblem} (h : toG0X e = some P) : toXYk e = none := by
  obtain ⟨-, -, hall, -⟩ := Risch.NLM.Core.toG0X_facts h
  have hsq := sqFold P.rad e.subterms (some []) (fun s hs c a hr hd => by
    have : (c, a) ∈ radNodes e := by
      simp only [radNodes, List.mem_filterMap]
      exact ⟨s, hs, by simp [hr, hd]⟩
    exact hall _ this) (.inr (.inl rfl))
  rw [← sqRadicands_eq] at hsq
  unfold toXYk
  rcases hsq with h0 | h0 | h0 <;> simp [h0]

/-- **RR13.** -/
theorem toG0X_toXY {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    toXY e = none ∧ toXYk e = none :=
  ⟨toXY_none_of_toG0X h, toXYk_none_of_toG0X h⟩


lemma routeExpr_of_none {e : Expr} (h : toXY e = none) (pr : Producers) :
    routeExpr pr e = .direct (integrateExpr e) := by
  unfold routeExpr
  dsimp only
  split_ifs
  · split
    · rfl
    · rename_i p hp; rw [h] at hp; cases hp
  · rfl

lemma routeExpr2_of_none {e : Expr} (h : toXY e = none) (hk : toXYk e = none) (pr : Producers)
    (pr2 : Producers2) : routeExpr2 pr pr2 e = .base (.direct (integrateExpr e)) := by
  unfold routeExpr2
  rw [routeExpr_of_none h pr]
  dsimp only
  split_ifs
  · split
    · rename_i p hp; rw [h] at hp; cases hp
    · split
      · rename_i q hq; rw [hk] at hq; cases hq
      · rfl
  · rfl

lemma routeExpr3_of_none {e : Expr} (h : toXY e = none) (hk : toXYk e = none) (pr : Producers)
    (pr2 : Producers2) : routeExpr3 pr pr2 e = .base (.base (.direct (integrateExpr e))) := by
  unfold routeExpr3
  rw [routeExpr2_of_none h hk pr pr2]
  dsimp only
  split_ifs
  · split
    · rename_i p hp; rw [h] at hp; cases hp
    · rfl
  · rfl

end Risch.Route.RR

universe u

namespace Risch.Route

open Risch Risch.Build Risch.NLM
open scoped Differential

/-- **RR1.** The answer of the extended run: `routeExpr3`'s (`base`), or `runG0X`'s on `e`. -/
inductive Routed4 (e : Expr) where
  | base (r : Routed3 e)
  | g0x (r : G0XResult e)

/-- **RR2′ (amendment R2, signed off 2026-11-16): the trigger, an allowlist.** `runG0X` may answer
only where `routeExpr3` gave ADR 0008's checked report back **of kind `rootOverLog`**. Every other
answer without a verdict (a report of another kind, `undefined` among them; `unknown` with cited
questions; `invalidTower`; `failed`) is kept (ADR 0031 amendment R's review H-1, applied here). -/
def g0xTrigger {e : Expr} : Routed3 e → Bool
  | .base (.base (.direct (.report _ o _))) => o.kind == .rootOverLog
  | _ => false

/-- **RR2′. The run.** `routeExpr3` first; only where `g0xTrigger` holds of its answer, `runG0X e`;
a refusal of `runG0X` gives `routeExpr3`'s answer back. (Amendment R's RR2 asked `runG0X` wherever
`routeExpr3` had no verdict.) -/
def routeExpr4 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed4 e :=
  if g0xTrigger (routeExpr3 pr pr2 e) then
    match runG0X e with
    | .refused _ => .base (routeExpr3 pr pr2 e)
    | r => .g0x r
  else .base (routeExpr3 pr pr2 e)

/-- The trigger's answers are the `rootOverLog` reports (the allowlist, unfolded). -/
lemma g0xTrigger_iff {e : Expr} (r : Routed3 e) :
    g0xTrigger r = true ↔ ∃ w o h, r = .base (.base (.direct (.report w o h))) ∧
      o.kind = .rootOverLog := by
  constructor
  · intro hT
    unfold g0xTrigger at hT
    split at hT
    · next w o h => exact ⟨w, o, h, rfl, by simpa using hT⟩
    · cases hT
  · rintro ⟨w, o, h, rfl, hk⟩
    simp [g0xTrigger, hk]

/-- A report has no verdict, so the trigger only fires where `routeExpr3` has none. -/
lemma verdict_of_g0xTrigger {e : Expr} {r : Routed3 e} (hT : g0xTrigger r = true) :
    r.verdict = none := by
  obtain ⟨w, o, h, rfl, -⟩ := (g0xTrigger_iff r).1 hT
  rfl

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **RR3. The meaning**: `routeExpr3`'s on `base`, ADR 0028's X9 on `g0x` (X9 as amended by ADR
0011 amendment B, which takes `C`). -/
def Routed4.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed4 e → Prop
  | .base r => r.Holds C S X
  | .g0x r => r.Holds C S X

end Meaning

/-- **RR4. The verdict.** -/
def Routed4.verdict {e : Expr} : Routed4 e → Option Bool
  | .base r => r.verdict
  | .g0x (.integral ..) => some true
  | .g0x (.notElementary ..) => some false
  | .g0x (.refused _) => none

/-- **RR5 (conservativity).** Where `routeExpr3` has a verdict, the extended run is `routeExpr3`'s
answer. **Proved.** -/
theorem routeExpr4_base_of_verdict (pr : Producers) (pr2 : Producers2) (e : Expr) {b : Bool}
    (h : (routeExpr3 pr pr2 e).verdict = some b) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  have hT : g0xTrigger (routeExpr3 pr pr2 e) = false := by
    cases hc : g0xTrigger (routeExpr3 pr pr2 e)
    · rfl
    · rw [verdict_of_g0xTrigger hc] at h; cases h
  unfold routeExpr4; rw [hT]; rfl

/-- **RR6 (no answer lost, no flip).** A verdict of `routeExpr3` is `routeExpr4`'s. **Proved.** -/
theorem routeExpr4_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr3 pr pr2 e).verdict = some b) : (routeExpr4 pr pr2 e).verdict = some b := by
  rw [routeExpr4_base_of_verdict pr pr2 e h]; exact h

/-- **RR7 (where it acts).** Where `routeExpr3` has no verdict and `runG0X` refuses, the extended
run is `routeExpr3`'s answer. **Proved.** -/
theorem routeExpr4_base_of_refused (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : (routeExpr3 pr pr2 e).verdict = none) {msg : String} (hr : runG0X e = .refused msg) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  unfold routeExpr4
  split
  · rw [hr]
  · rfl

/-- **RR8 (provenance, rule 9c).** A `g0x` answer is `runG0X e`, computed from `e` alone, after
`routeExpr3` had no verdict; never a refusal. **Proved.** -/
theorem routeExpr4_g0x (pr : Producers) (pr2 : Producers2) (e : Expr) (r : G0XResult e)
    (h : routeExpr4 pr pr2 e = .g0x r) :
    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e ∧ ∀ msg, r ≠ .refused msg := by
  unfold routeExpr4 at h
  split at h
  · rename_i hT
    refine ⟨verdict_of_g0xTrigger hT, ?_⟩
    revert h
    cases hrun : runG0X e with
    | refused m => intro h; cases h
    | integral P hP v c₀ w => intro h; cases h; exact ⟨rfl, fun msg h' => by cases h'⟩
    | notElementary P hP j m => intro h; cases h; exact ⟨rfl, fun msg h' => by cases h'⟩
  · cases h

/-- **RR15 (amendment R2: the allowlist).** A `g0x` answer replaces exactly a checked
`report rootOverLog` of `routeExpr3`: never a report of another kind (`undefined` among them),
`unknown` with cited questions, `invalidTower` or `failed`. **Proved.** -/
theorem routeExpr4_g0x_trigger (pr : Producers) (pr2 : Producers2) (e : Expr) (r : G0XResult e)
    (h : routeExpr4 pr pr2 e = .g0x r) :
    ∃ w o h, routeExpr3 pr pr2 e = .base (.base (.direct (.report w o h))) ∧
      o.kind = .rootOverLog := by
  unfold routeExpr4 at h
  split at h
  · rename_i hT; exact (g0xTrigger_iff _).1 hT
  · cases h

/-- **RR16 (amendment R2).** Wherever the trigger does not hold, the extended run is
`routeExpr3`'s answer. **Proved.** -/
theorem routeExpr4_base_of_not_trigger (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : g0xTrigger (routeExpr3 pr pr2 e) = false) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  unfold routeExpr4; rw [h]; rfl

/-- **RR17 (amendment R2, RR16's case of ADR 0031 R's H-1).** A checked `undefined` report of
`routeExpr3` is kept. **Proved.** -/
theorem routeExpr4_base_of_undefined (pr : Producers) (pr2 : Producers2) (e : Expr)
    {w : ReportCert} {o : ReportOut} {h : checkReport e w = .ok o}
    (h3 : routeExpr3 pr pr2 e = .base (.base (.direct (.report w o h))))
    (hk : o.kind = .undefined) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  apply routeExpr4_base_of_not_trigger
  rw [h3]; simp [g0xTrigger, hk]

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **RR9 (soundness).** Under E2E's hypotheses every answer of the extended run holds (RR3): ADR
0024's W8a on `base`, ADR 0028's X-S7 on `g0x`. **Proved.** -/
theorem routeExpr4_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr4 pr pr2 e).Holds C S X := by
  generalize hr : routeExpr4 pr pr2 e = r
  cases r with
  | base r =>
    have : r = routeExpr3 pr pr2 e := by
      unfold routeExpr4 at hr
      split at hr
      · split at hr
        · injection hr with h; exact h.symm
        · cases hr
      · injection hr with h; exact h.symm
    subst this
    exact routeExpr3_sound pr pr2 e hconst hC S X hX hgen hdef
  | g0x r =>
    obtain ⟨-, rfl, -⟩ := routeExpr4_g0x pr pr2 e r hr
    exact runG0X_sound e hconst hC S X hX hgen hdef

/-- **RR10 (W8b's form).** A `true` verdict is an elementary integral (any constants). **Proved.** -/
theorem routeExpr4_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr4 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have hH := routeExpr4_sound pr pr2 e hconst hC S X hX hgen hdef
  generalize hr : routeExpr4 pr pr2 e = r at h hH
  cases r with
  | base r =>
    have : r = routeExpr3 pr pr2 e := by
      unfold routeExpr4 at hr
      split at hr
      · split at hr
        · injection hr with h'; exact h'.symm
        · cases hr
      · injection hr with h'; exact h'.symm
    subst this
    exact routeExpr3_integral pr pr2 e hconst hC S X hX hgen hdef h
  | g0x r =>
    cases r with
    | integral P hP v c₀ w => exact hH.1.anyConstants
    | notElementary P hP j m => simp [Routed4.verdict] at h
    | refused msg => simp [Routed4.verdict] at h

/-- **RR11 (W8c's form).** A `false` verdict that holds means no elementary integral. **Proved.** -/
theorem verdict4_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed4 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict3_false_holds r h hH
  | g0x r =>
    cases r with
    | integral P hP v c₀ w => simp [Routed4.verdict] at h
    | notElementary P hP j m => exact hH
    | refused msg => simp [Routed4.verdict] at h

end Sound

/-- **RR12 (W8d's form, no flip).** No `true`/`false` pair from two runs (any producers) on one
`e` with a model of E2E's hypotheses; with RR6, also a `routeExpr3` run against a `routeExpr4`
run. **Proved.** (Its `hmod` on the 16 G0X entries: ADR 0030's follow-up F5.) -/
theorem routed4_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr4 pr pr2 e).verdict = some true ∧ (routeExpr4 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  exact verdict4_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr4_sound pr' pr2' e hconst hC S X hX hgen hdef)
    (routeExpr4_integral pr pr2 e hconst hC S X hX hgen hdef h₁)

/-- **RR13 (review L-3).** On an input in G0X, neither of ADR 0014/0017's radical problems exists:
`toG0X` forces one radicand `a·e^{qx} + b` with `b` non-constant (`notPowerGuard`), so `toXY`'s
radical branch meets a bare `x` (`toLvl0 none` fails) and `toXYk` needs a rational radicand.
**Proved** (stage R1). -/
theorem toG0X_toXY {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    toXY e = none ∧ toXYk e = none := by
  exact RR.toG0X_toXY h

/-- **RR14 (the corollary).** On an input in G0X, `routeExpr4` does not depend on the producers:
every producer call of `routeExpr`, `routeExpr2`, `routeExpr3` sits behind `toXY`/`toXYk`.
**Proved** (stage R1). -/
theorem routeExpr4_producers {e : Expr} {P : G0XProblem} (h : toG0X e = some P)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    routeExpr4 pr pr2 e = routeExpr4 pr' pr2' e := by
  obtain ⟨h1, h2⟩ := toG0X_toXY h
  unfold routeExpr4
  rw [RR.routeExpr3_of_none h1 h2 pr pr2, RR.routeExpr3_of_none h1 h2 pr' pr2']

end Risch.Route
