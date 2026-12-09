import Risch.FF.Field

/-!
# Known debt 27, step 1: re-basing a parameter of `FQ k` (`cᵥ ↦ cᵥᵈ`)

For the in-pass re-basing amendment (ADR 0051, known debt 27's scoping, step 2), the builder maps
its whole state through `ψ : σⱼ ↦ σⱼᵈ`. Over `FQ k` the symbols are parameters `c_w`, so `ψ` is the
substitution `c_w ↦ c_wᵈ`: an injective ring hom fixing every element in the variables below `w`.

- `SP.powVar w d`: the substitution on sparse polynomials. In `p v ts` the coefficients use only
  variables below `v`, so the three cases are: `v = w` (multiply the exponents by `d`), `v < w`
  (unchanged), `v > w` (recurse into the coefficients).
- `FQpair.rebase`, `FQ.rebase`: the substitution on pairs and on `FQ k` (`Quotient.map`), with
  `toFrac (rebase x) = Φ (toFrac x)` for the field map `Φ` of the injective substitution.
- `FQ.rebaseHom`: the ring hom; `rebase_injective`, `rebase_fvar_self`, `rebase_fvar_ne`.
-/

namespace Risch.FF

open MvPolynomial

namespace SP

mutual
/-- `c_w ↦ c_wᵈ` on a sparse polynomial. -/
def powVar (w d : ℕ) : SP → SP
  | c a => c a
  | p v ts => if v = w then p v (ts.map fun t => (t.1 * d, t.2))
    else if v < w then p v ts else p v (powVarT w d ts)
/-- `powVar` on the coefficients of a term list. -/
def powVarT (w d : ℕ) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, powVar w d a) :: powVarT w d ts
end

theorem powVar_of_varsBelow {w d : ℕ} : ∀ {x : SP}, varsBelow w x → powVar w d x = x
  | c _, _ => by simp [powVar]
  | p v ts, h => by
    have h' : v < w := h
    simp [powVar, h', Nat.ne_of_lt h']

theorem isZero_powVar (w d : ℕ) : ∀ x : SP, (powVar w d x).isZero = x.isZero
  | c a => by simp [powVar]
  | p v ts => by
    unfold powVar
    split_ifs <;> simp [isZero]

theorem varsBelow_powVar {b w d : ℕ} : ∀ {x : SP}, varsBelow b x → varsBelow b (powVar w d x)
  | c _, _ => trivial
  | p v ts, h => by
    unfold powVar
    split_ifs <;> exact h

theorem fst_powVarT (w d : ℕ) : ∀ ts : List (ℕ × SP), (powVarT w d ts).map (·.1) = ts.map (·.1)
  | [] => rfl
  | (e, a) :: ts => by simp [powVarT, fst_powVarT w d ts]

theorem mem_powVarT_fst {w d : ℕ} {ts : List (ℕ × SP)} {t : ℕ × SP} (h : t ∈ powVarT w d ts) :
    t.1 ∈ ts.map (·.1) := by
  rw [← fst_powVarT w d ts]; exact List.mem_map_of_mem h

mutual
theorem wf_powVar {w d : ℕ} (hd : 0 < d) : ∀ x : SP, WF x → WF (powVar w d x)
  | c _, _ => trivial
  | p v ts, ⟨hts, e, a, ts', hcons, he⟩ => by
    unfold powVar
    split_ifs with h1 h2
    · refine ⟨wfT_mul hd v ts hts, e * d, a, ts'.map fun t => (t.1 * d, t.2), by simp [hcons],
        Nat.mul_pos he hd⟩
    · exact ⟨hts, e, a, ts', hcons, he⟩
    · refine ⟨wfT_powVarT hd v ts hts, e, powVar w d a, powVarT w d ts', by simp [hcons, powVarT], he⟩
theorem wfT_powVarT {w d : ℕ} (hd : 0 < d) (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts → WFT v (powVarT w d ts)
  | [], _ => trivial
  | (e, a) :: ts, ⟨h0, h1, h2, h3, h4⟩ => by
    refine ⟨by rw [isZero_powVar]; exact h0, wf_powVar hd a h1, varsBelow_powVar h2, ?_,
      wfT_powVarT hd v ts h4⟩
    intro t ht
    obtain ⟨u, hu, hut⟩ := List.mem_map.1 (mem_powVarT_fst ht)
    rw [← hut]; exact h3 u hu
theorem wfT_mul {d : ℕ} (hd : 0 < d) (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts →
    WFT v (ts.map fun t => (t.1 * d, t.2))
  | [], _ => trivial
  | (e, a) :: ts, ⟨h0, h1, h2, h3, h4⟩ => by
    refine ⟨h0, h1, h2, ?_, wfT_mul hd v ts h4⟩
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact Nat.mul_lt_mul_of_pos_right (h3 u hu) hd
end

/-- The substitution `X_w ↦ X_wᵈ` on `MvPolynomial σ ℤ`. -/
noncomputable def substPow {σ : Type*} [DecidableEq σ] (w : σ) (d : ℕ) :
    MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ :=
  aeval fun i => if i = w then X i ^ d else X i

/-- `substPow w d` fixes a polynomial in which `w` does not occur. -/
theorem substPow_fix {w d : ℕ} {x : SP} (hx : WF x) (hb : varsBelow w x) :
    substPow w d (den x) = den x := by
  have := MvPolynomial.hom_congr_vars (f₁ := (substPow w d).toRingHom) (f₂ := RingHom.id _)
    (p₁ := den x) (p₂ := den x) (RingHom.ext_int _ _) (fun i hi _ => by
      have hiw : i ≠ w := by
        rintro rfl
        rw [MvPolynomial.mem_vars_iff_mem_support] at hi
        obtain ⟨m, hm, him⟩ := hi
        exact (Finsupp.mem_support_iff.mp him) (den_vars x hx i hb m (mem_support_iff.mp hm))
      simp [substPow, hiw]) rfl
  simpa using this

theorem denT_mul (w d : ℕ) : ∀ ts : List (ℕ × SP), WFT w ts →
    den.denT w (ts.map fun t => (t.1 * d, t.2)) = substPow w d (den.denT w ts)
  | [], _ => by simp [den.denT]
  | (e, a) :: ts, ⟨_, h1, h2, _, h4⟩ => by
    simp only [List.map_cons, den.denT, map_add, map_mul, map_pow, denT_mul w d ts h4,
      substPow_fix h1 h2]
    simp [substPow, ← pow_mul, mul_comm]

mutual
theorem den_powVar (w d : ℕ) : ∀ x : SP, WF x → den (powVar w d x) = substPow w d (den x)
  | c a, _ => by simp [powVar, den, substPow]
  | p v ts, hx => by
    unfold powVar
    split_ifs with h1 h2
    · subst h1; simp only [den]; exact denT_mul v d ts hx.1
    · exact (substPow_fix hx h2).symm
    · simp only [den]; exact denT_powVarT w d v (by omega) ts hx.1
theorem denT_powVarT (w d v : ℕ) (hv : v ≠ w) : ∀ ts : List (ℕ × SP), WFT v ts →
    den.denT v (powVarT w d ts) = substPow w d (den.denT v ts)
  | [], _ => by simp [powVarT, den.denT]
  | (e, a) :: ts, ⟨_, h1, _, _, h4⟩ => by
    simp only [powVarT, den.denT, map_add, map_mul, map_pow, den_powVar w d a h1,
      denT_powVarT w d v hv ts h4]
    simp [substPow, hv]
end

end SP

/-! ## The meaning in `k + 1` variables, and injectivity -/

section Fin

open SP

variable {k : ℕ}

/-- `denK` commutes with the substitution, for a parameter `w ≤ k`. -/
theorem denK_powVar (w : Fin (k + 1)) (d : ℕ) {x : SP} (hx : WF x) :
    denK k (powVar w d x) = substPow w d (denK k x) := by
  rw [denK, den_powVar _ _ _ hx, denK]
  show ((aeval fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0).comp
      (substPow (w : ℕ) d)) (den x) =
    ((substPow w d).comp (aeval fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0))
      (den x)
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = (w : ℕ)
  · subst hi
    have hw : (w : ℕ) ≤ k := Nat.lt_succ_iff.mp w.isLt
    simp [substPow, hw]
  · by_cases hk : i ≤ k
    · have : (⟨i, by omega⟩ : Fin (k + 1)) ≠ w := fun h => hi (by rw [← h])
      simp [substPow, hi, hk, this]
    · simp [substPow, hi, hk]

/-- `X_w` isolated: `ℤ[X_σ] ≃ (ℤ[X_{≠w}])[X]` (as route A's `ψ`, over any variable type). -/
noncomputable def isoW {σ : Type*} [DecidableEq σ] (w : σ) :
    MvPolynomial σ ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {b // b ≠ w} ℤ) :=
  (renameEquiv ℤ (Equiv.optionSubtypeNe w).symm).trans (optionEquivLeft ℤ _)

/-- Under `isoW w`, the substitution is `Polynomial.expand d`. -/
theorem isoW_substPow {σ : Type*} [DecidableEq σ] (w : σ) (d : ℕ) (q : MvPolynomial σ ℤ) :
    isoW w (substPow w d q) = Polynomial.expand _ d (isoW w q) := by
  have h : ((isoW w).toAlgHom.comp (substPow w d)) =
      ((Polynomial.expand (MvPolynomial {b // b ≠ w} ℤ) d).restrictScalars ℤ).comp
        (isoW w).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = w
    · subst hi
      have : (Equiv.optionSubtypeNe i).symm i = none := by
        rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_none]
      simp [substPow, isoW, renameEquiv, this, optionEquivLeft_X_none]
    · have : (Equiv.optionSubtypeNe w).symm i = some ⟨i, hi⟩ := by
        rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_some]
      simp [substPow, hi, isoW, renameEquiv, this, optionEquivLeft_X_some]
  exact congrArg (fun f : MvPolynomial σ ℤ →ₐ[ℤ] _ => f q) h

/-- **The substitution is injective** (`0 < d`). -/
theorem substPow_injective {σ : Type*} [DecidableEq σ] (w : σ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (substPow (σ := σ) w d) := by
  intro p q h
  have := congrArg (isoW w) h
  rw [isoW_substPow, isoW_substPow] at this
  exact (isoW w).injective (Polynomial.expand_injective hd this)

end Fin



/-! ## On pairs and on `FQ k` -/

open SP FQpair

/-- The field map of the substitution (`0 < d`): `Fk k → Fk k`. -/
noncomputable def rebaseFrac {k : ℕ} (w : Fin (k + 1)) (d : ℕ) : Fk k →+* Fk k :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin (k + 1)) ℤ) (Fk k)).comp
    (substPow w (max d 1)).toRingHom)
    ((IsFractionRing.injective _ _).comp (substPow_injective w (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right d 1))))

theorem rebaseFrac_algebraMap {k : ℕ} (w : Fin (k + 1)) (d : ℕ) (q : MvPolynomial (Fin (k + 1)) ℤ) :
    rebaseFrac w d (algebraMap _ (Fk k) q) = algebraMap _ (Fk k) (substPow w (max d 1) q) := by
  simp [rebaseFrac, IsFractionRing.lift_algebraMap]

namespace FQpair

variable {k : ℕ}

/-- The substitution on a polynomial of `FQ k`'s ring (exponent `max d 1`, so always injective). -/
def rebaseP (w : Fin (k + 1)) (d : ℕ) (a : PolyK k) : PolyK k :=
  ⟨SP.powVar w (max d 1) a.val, SP.wf_powVar (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right d 1)) _ a.wf,
    SP.varsBelow_powVar a.bd⟩

/-- **The substitution `c_w ↦ c_w^{max d 1}` on a pair.** -/
def rebase (w : Fin (k + 1)) (d : ℕ) (x : FQpair k) : FQpair k :=
  ⟨rebaseP w d x.n, rebaseP w d x.d, by simp [rebaseP, SP.isZero_powVar, x.hd]⟩

theorem ι_rebaseP (w : Fin (k + 1)) (d : ℕ) (a : PolyK k) :
    ι (rebaseP w d a) = rebaseFrac w d (ι a) := by
  simp only [ι, rebaseP, rebaseFrac_algebraMap, denK_powVar w _ a.wf]

theorem value_rebase (w : Fin (k + 1)) (d : ℕ) (x : FQpair k) :
    value (rebase w d x) = rebaseFrac w d (value x) := by
  simp only [value, rebase, ι_rebaseP, map_div₀]

theorem rebase_resp (w : Fin (k + 1)) (d : ℕ) {x y : FQpair k} (h : (FQpair.setoid k).r x y) :
    (FQpair.setoid k).r (rebase w d x) (rebase w d y) := by
  rw [r_iff] at h ⊢
  rw [value_rebase, value_rebase, h]

/-- A pair in the variables below `w` is fixed (syntactically). -/
theorem rebase_of_varsBelow (w : Fin (k + 1)) (d : ℕ) {x : FQpair k}
    (hn : SP.varsBelow w x.n.val) (hd : SP.varsBelow w x.d.val) : rebase w d x = x := by
  obtain ⟨⟨n, _, _⟩, ⟨dd, _, _⟩, _⟩ := x
  simp only [rebase, rebaseP] at hn hd ⊢
  simp [SP.powVar_of_varsBelow hn, SP.powVar_of_varsBelow hd]

end FQpair

namespace FQ

variable {k : ℕ}

/-- **Known debt 27 step 1. `c_w ↦ c_w^{max d 1}` on `FQ k`.** Computable (`Quotient.map`). -/
def rebase (w : Fin (k + 1)) (d : ℕ) : FQ k → FQ k :=
  Quotient.map (FQpair.rebase w d) (fun _ _ h => FQpair.rebase_resp w d h)

theorem toFrac_rebase (w : Fin (k + 1)) (d : ℕ) (x : FQ k) :
    toFrac (rebase w d x) = rebaseFrac w d (toFrac x) := by
  induction x using Quotient.ind
  exact FQpair.value_rebase w d _

/-- **`rebase` is a ring hom.** -/
def rebaseHom (w : Fin (k + 1)) (d : ℕ) : FQ k →+* FQ k where
  toFun := rebase w d
  map_one' := toFrac_injective (by rw [toFrac_rebase, toFrac_one, map_one])
  map_mul' x y := toFrac_injective (by
    rw [toFrac_rebase, toFrac_mul, toFrac_mul, map_mul, toFrac_rebase, toFrac_rebase])
  map_zero' := toFrac_injective (by rw [toFrac_rebase, toFrac_zero, map_zero])
  map_add' x y := toFrac_injective (by
    rw [toFrac_rebase, toFrac_add, toFrac_add, map_add, toFrac_rebase, toFrac_rebase])

theorem rebaseHom_apply (w : Fin (k + 1)) (d : ℕ) (x : FQ k) : rebaseHom w d x = rebase w d x := rfl

/-- **`rebase` is injective.** -/
theorem rebase_injective (w : Fin (k + 1)) (d : ℕ) : Function.Injective (rebase (k := k) w d) :=
  fun x y h => toFrac_injective ((rebaseFrac w d).injective (by
    rw [← toFrac_rebase, ← toFrac_rebase, h]))

/-- `c_i`'s image in the fraction field. -/
theorem toFrac_fvar (i : Fin (k + 1)) :
    toFrac (fvar k i) = algebraMap (MvPolynomial (Fin (k + 1)) ℤ) (Fk k) (X i) := by
  rw [fvar, toFrac_mk]
  simp [FQpair.value, ι, denK, den, den.denT, FQpair.pone]
  intro h; exact absurd i.isLt (by omega)

/-- **`c_w ↦ c_wᵈ`** (`0 < d`). -/
theorem rebase_fvar_self (w : Fin (k + 1)) {d : ℕ} (hd : 0 < d) :
    rebase w d (fvar k w) = fvar k w ^ d := by
  apply toFrac_injective
  rw [toFrac_rebase, toFrac_npow, toFrac_fvar, rebaseFrac_algebraMap, max_eq_left hd, ← map_pow]
  simp [substPow]

/-- **The other parameters are fixed.** -/
theorem rebase_fvar_ne (w : Fin (k + 1)) (d : ℕ) {i : Fin (k + 1)} (hi : i ≠ w) :
    rebase w d (fvar k i) = fvar k i := by
  apply toFrac_injective
  rw [toFrac_rebase, toFrac_fvar, rebaseFrac_algebraMap]
  simp [substPow, hi]

end FQ

end Risch.FF
