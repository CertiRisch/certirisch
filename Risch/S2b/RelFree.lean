import Risch.S2b.Rel

/-!
# ADR 0051 S2b-R: C-D16's lemma (a `σ_j`-free tower gives a differential subfield `F₀ ∌ σ_j`)

**New statement, for the lead's sign-off** (`towerFreeOfVar_sub`; the draft has none). `FQ m`'s
elements free of the variable `v` (semantically: fixed by the shift `c_v ↦ c_v + 1` on the
meanings, `FQ.freeSub`) form a subfield `K_v`; `freeOfVar` certifies membership
(`freeOfVar_mem`), and `c_v ∉ K_v` (`fvar_not_mem_freeSub`). A tower whose data pass
`towerFreeOfVar` is the coefficient image of a tower `T₀` over `K_v` (`towerFreeOfVar_descend`), so
`F₀ = LvlK K_v n` with `T₀.D` maps into `LvlK (FQ m) n` differentially (`TowerK.mapRH_D`), contains
every element whose coefficients pass `freeOfVar` (`mem_fieldRange_of_coeffsF`), and does not
contain the symbol `σ_v`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.FF Risch.TB
open scoped Differential

section Shift

open MvPolynomial

variable (m v : ℕ)

/-- The shift `c_v ↦ c_v + s` on `ℤ[c₀, …, c_m]`. -/
noncomputable def shiftP (s : ℤ) : MvPolynomial (Fin (m + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (m + 1)) ℤ :=
  aeval fun i => if (i : ℕ) = v then X i + C s else X i

theorem shiftP_comp (s t : ℤ) : (shiftP m v s).comp (shiftP m v t) = shiftP m v (s + t) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [shiftP, AlgHom.comp_apply, aeval_X]
  split_ifs with h
  · simp [h, add_assoc]
  · simp [h]

theorem shiftP_injective : Function.Injective (shiftP m v 1) := by
  intro a b h
  have h' := congrArg (shiftP m v (-1)) h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, shiftP_comp, neg_add_cancel] at h'
  have h0 : shiftP m v 0 = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [shiftP, aeval_X, AlgHom.coe_id, id_eq, map_zero, add_zero, ite_self]
  rwa [h0, AlgHom.id_apply, AlgHom.id_apply] at h'

/-- The shift on the meanings `Fk m = Frac ℤ[c₀, …, c_m]`. -/
noncomputable def shiftF : FQpair.Fk m →+* FQpair.Fk m :=
  IsFractionRing.lift (K := FQpair.Fk m)
    (g := (algebraMap (MvPolynomial (Fin (m + 1)) ℤ) (FQpair.Fk m)).comp (shiftP m v 1).toRingHom)
    ((IsFractionRing.injective _ (FQpair.Fk m)).comp (shiftP_injective m v))

theorem shiftF_algebraMap (a : MvPolynomial (Fin (m + 1)) ℤ) :
    shiftF m v (algebraMap _ (FQpair.Fk m) a) = algebraMap _ (FQpair.Fk m) (shiftP m v 1 a) :=
  IsFractionRing.lift_algebraMap _ a

/-- `FQ.toFrac` as a ring hom. -/
noncomputable def toFracRH : FQ m →+* FQpair.Fk m where
  toFun := FQ.toFrac
  map_one' := FQ.toFrac_one
  map_mul' := FQ.toFrac_mul
  map_zero' := FQ.toFrac_zero
  map_add' := FQ.toFrac_add

/-- **The elements of `FQ m` free of `c_v`** (semantically): fixed by the shift `c_v ↦ c_v + 1`. -/
noncomputable def FQ.freeSub : Subfield (FQ m) :=
  ((shiftF m v).comp (toFracRH m)).eqLocusField (toFracRH m)

/-- The variable map of `denK`. -/
noncomputable def varsK (w : ℕ) : MvPolynomial (Fin (m + 1)) ℤ :=
  if h : w < m + 1 then X (⟨w, h⟩ : Fin (m + 1)) else 0

theorem shiftP_varsK {w : ℕ} (hw : w ≠ v) : shiftP m v 1 (varsK m w) = varsK m w := by
  unfold varsK
  split_ifs with h
  · simp only [shiftP, aeval_X]
    split_ifs with hv
    · exact absurd hv hw
    · rfl
  · exact map_zero _

mutual
/-- The shift fixes the meaning of a sparse polynomial that does not mention `v`. -/
theorem shift_den : ∀ s : SP, spMentions v s = false →
    aeval (fun w => shiftP m v 1 (varsK m w)) (SP.den s) = aeval (varsK m) (SP.den s)
  | .c z, _ => by simp [SP.den]
  | .p w ts, h => by
    simp only [spMentions, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [SP.den]
    exact shift_denT w h.1 ts h.2
theorem shift_denT (w : ℕ) (hw : ¬ w = v) : ∀ ts : List (ℕ × SP), spMentionsTs v ts = false →
    aeval (fun w => shiftP m v 1 (varsK m w)) (SP.den.denT w ts) =
      aeval (varsK m) (SP.den.denT w ts)
  | [], _ => by simp [SP.den.denT]
  | (e, a) :: ts, h => by
    simp only [spMentionsTs, Bool.or_eq_false_iff] at h
    simp only [SP.den.denT, map_add, map_mul, map_pow, aeval_X]
    rw [shift_den a h.1, shift_denT w hw ts h.2, shiftP_varsK m v hw]
end

theorem denK_eq (s : SP) : denK m s = aeval (varsK m) (SP.den s) := rfl

theorem shiftP_denK {s : SP} (h : spMentions v s = false) :
    shiftP m v 1 (denK m s) = denK m s := by
  have hc := congrArg
    (fun φ : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (Fin (m + 1)) ℤ => φ (SP.den s))
    (MvPolynomial.comp_aeval (R := ℤ) (varsK m) (shiftP m v 1))
  simp only [AlgHom.comp_apply] at hc
  rw [denK_eq, hc, shift_den m v s h]

end Shift

/-- **`freeOfVar` certifies membership in `K_v`.** -/
theorem freeOfVar_mem (rep : FQRep) {m : ℕ} (v : ℕ) {x : FQ m} (h : freeOfVar rep v x = true) :
    x ∈ FQ.freeSub m v := by
  unfold freeOfVar at h
  cases hr : FQOps.rep? rep x with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some r =>
    rw [hr] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hx : FQ.mk r = x := by
      unfold FQOps.rep? at hr
      dsimp only at hr
      split_ifs at hr with hc
      cases hr
      exact hc
    show shiftF m v (FQ.toFrac x) = FQ.toFrac x
    rw [← hx, FQ.toFrac_mk, FQpair.value, FQpair.ι, FQpair.ι, map_div₀, shiftF_algebraMap,
      shiftF_algebraMap, shiftP_denK m v h.1, shiftP_denK m v h.2]

/-- **`c_v ∉ K_v`.** -/
theorem fvar_not_mem_freeSub {m v : ℕ} (hv : v < m + 1) : FQ.fvar m ⟨v, hv⟩ ∉ FQ.freeSub m v := by
  intro h
  have h' : shiftF m v (FQ.toFrac (FQ.fvar m ⟨v, hv⟩)) = FQ.toFrac (FQ.fvar m ⟨v, hv⟩) := h
  have hX : FQ.toFrac (FQ.fvar m ⟨v, hv⟩) =
      algebraMap (MvPolynomial (Fin (m + 1)) ℤ) (FQpair.Fk m)
        (MvPolynomial.X (⟨v, hv⟩ : Fin (m + 1))) := by
    rw [FQ.fvar, FQ.toFrac_mk, FQpair.value, FQpair.ι, FQpair.ι]
    have hi : v ≤ m := Nat.lt_succ_iff.mp hv
    simp [denK, SP.den, SP.den.denT, FQpair.pone, hi]
  rw [hX, shiftF_algebraMap] at h'
  simp only [shiftP, MvPolynomial.aeval_X, ite_true, map_add] at h'
  simp at h'

section Coeffs

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

/-- A reduced fraction whose coefficients lie in the image of `ψ` is in `Frac.mapRingHom ψ`'s
range. -/
theorem Frac.mem_fieldRange {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (ψ : A →+* B) (f : Frac B)
    (h : ∀ i ≤ f.1.num.natDegree, f.1.num.coeff i ∈ ψ.fieldRange)
    (h' : ∀ i ≤ f.1.den.natDegree, f.1.den.coeff i ∈ ψ.fieldRange) :
    f ∈ (Frac.mapRingHom ψ).fieldRange := by
  have hP : ∀ P : Poly B, (∀ i ≤ P.natDegree, P.coeff i ∈ ψ.fieldRange) →
      Frac.ofP P ∈ (Frac.mapRingHom ψ).fieldRange := by
    intro P hc
    rw [Frac.ofP_eval₂, Polynomial.eval₂_eq_sum_range]
    refine Subfield.sum_mem _ fun i hi => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ ?_ _)
    · rw [← CompPoly.CPolynomial.coeff_toPoly]
      rw [Finset.mem_range, ← CompPoly.CPolynomial.natDegree_toPoly] at hi
      obtain ⟨a, ha⟩ := hc i (Nat.lt_succ_iff.mp hi)
      exact ⟨Frac.C a, by rw [← ha]; exact Frac.mapF_C ψ a⟩
    · exact ⟨Frac.X, Frac.mapF_X ψ⟩
  rw [Frac.eq_ofP_div f]
  exact Subfield.div_mem _ (hP _ h) (hP _ h')

/-- **An element whose coefficients lie in `φ`'s image is in `LvlK.mapRH φ`'s image.** -/
theorem mem_fieldRange_of_coeffsF (φ : K →+* K') :
    ∀ (n : ℕ) (x : LvlK K' n), (∀ c ∈ coeffsF n x, c ∈ φ.fieldRange) →
      x ∈ (LvlK.mapRH φ n).fieldRange
  | 0, x, h => by
    refine Frac.mem_fieldRange φ x (fun i hi => h _ ?_) (fun i hi => h _ ?_)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  | n + 1, x, h => by
    have hc : ∀ c, c ∈ (List.range (x.1.num.natDegree + 1)).map x.1.num.coeff ++
        (List.range (x.1.den.natDegree + 1)).map x.1.den.coeff →
        c ∈ (LvlK.mapRH φ n).fieldRange := fun c hc =>
      mem_fieldRange_of_coeffsF φ n c fun d hd => h d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
    exact Frac.mem_fieldRange (LvlK.mapRH φ n) x
      (fun i hi => hc _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)))
      (fun i hi => hc _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)))

theorem LvlK.mapRH_cst (φ : K →+* K') : ∀ (n : ℕ) (c : K),
    LvlK.mapRH φ n (LvlK.cst n c) = LvlK.cst n (φ c)
  | 0, c => Frac.mapF_C φ c
  | n + 1, c => by
    show LvlK.mapRH φ (n + 1) (LvlK.up (LvlK.cst n c)) = LvlK.up (LvlK.cst n (φ c))
    rw [LvlK.mapRH_coe, LvlK.mapF_up, ← LvlK.mapRH_coe, LvlK.mapRH_cst φ n c]

theorem ratFuncMap_ratFuncMap {A B D : Type*} [Field A] [Field B] [Field D] (f : A →+* B)
    (g : B →+* D) (r : RatFunc A) : ratFuncMap g (ratFuncMap f r) = ratFuncMap (g.comp f) r := by
  rw [← RatFunc.num_div_denom r]
  simp only [map_div₀, ratFuncMap_algebraMap, Polynomial.map_map]

theorem Frac.mapF_mapF {A B D : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    [Field D] [DecidableEq D] (f : A →+* B) (g : B →+* D) (x : Frac A) :
    Frac.mapF g (Frac.mapF f x) = Frac.mapF (g.comp f) x :=
  Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_mapF, Frac.toRF_mapF, ratFuncMap_ratFuncMap])

theorem LvlK.mapRH_mapRH {K'' : Type} [Field K''] [DecidableEq K''] [CharZero K'']
    (f : K →+* K') (g : K' →+* K'') :
    ∀ (n : ℕ) (x : LvlK K n), LvlK.mapRH g n (LvlK.mapRH f n x) = LvlK.mapRH (g.comp f) n x
  | 0, x => Frac.mapF_mapF f g x
  | n + 1, x => by
    have h := Frac.mapF_mapF (LvlK.mapRH f n) (LvlK.mapRH g n) (x : Frac (LvlK K n))
    have he : (LvlK.mapRH g n).comp (LvlK.mapRH f n) = LvlK.mapRH (g.comp f) n :=
      RingHom.ext fun y => LvlK.mapRH_mapRH f g n y
    rw [he] at h
    exact h

end Coeffs

/-- **The tower descends to `K_v`:** a tower whose data pass `towerFreeOfVar` is the coefficient
image of a tower over `K_v`. -/
theorem towerFreeOfVar_descend (rep : FQRep) {m : ℕ} (v : ℕ) :
    ∀ {n : ℕ} (T : TowerK (FQ m) n), towerFreeOfVar rep v T = true →
      ∃ T₀ : TowerK (FQ.freeSub m v) n, TowerK.mapF (FQ.freeSub m v).subtype T₀ = T
  | 0, .base, _ => ⟨.base, rfl⟩
  | n + 1, .snoc T (.log u hu), h => by
    simp only [towerFreeOfVar, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨T₀, rfl⟩ := towerFreeOfVar_descend rep v T h.1
    obtain ⟨u₀, hu₀⟩ := mem_fieldRange_of_coeffsF (FQ.freeSub m v).subtype n u fun c hc =>
      ⟨⟨c, freeOfVar_mem rep v (h.2 c hc)⟩, rfl⟩
    have hu₀0 : u₀ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hu₀
      exact hu hu₀.symm
    refine ⟨T₀.snoc (.log u₀ hu₀0), ?_⟩
    rw [TowerK.mapF_log]
    have hm : LvlK.mapF (FQ.freeSub m v).subtype n u₀ = u := by
      rw [← LvlK.mapRH_coe]; exact hu₀
    subst hm
    rfl
  | n + 1, .snoc T (.exp b), h => by
    simp only [towerFreeOfVar, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨T₀, rfl⟩ := towerFreeOfVar_descend rep v T h.1
    obtain ⟨b₀, hb₀⟩ := mem_fieldRange_of_coeffsF (FQ.freeSub m v).subtype n b fun c hc =>
      ⟨⟨c, freeOfVar_mem rep v (h.2 c hc)⟩, rfl⟩
    refine ⟨T₀.snoc (.exp b₀), ?_⟩
    have hm : LvlK.mapF (FQ.freeSub m v).subtype n b₀ = b := by
      rw [← LvlK.mapRH_coe]; exact hb₀
    subst hm
    rfl

/-- **C-D16's lemma (new statement, for the lead's sign-off). A tower free of `σ_v` gives a
differential subfield `F₀ ∌ σ_v`:** `F₀ = LvlK K_v n`, `K_v = FQ.freeSub m v`, with the descended
tower's derivation `T₀.D`, maps into `LvlK (FQ m) n` along the coefficient inclusion as a
differential ring map (so its image is a differential subfield); the image contains every element
whose coefficients pass `freeOfVar` (the split's parts `fᵢ` and `β`, by `SplitCert.check` and
`RelCert.check`) and not the symbol `σ_v` (`v < m + 1`). -/
theorem towerFreeOfVar_sub (rep : FQRep) {m n : ℕ} {v : ℕ} (hv : v < m + 1)
    (T : TowerK (FQ m) n) (hT : towerFreeOfVar rep v T = true) :
    ∃ T₀ : TowerK (FQ.freeSub m v) n,
      TowerK.mapF (FQ.freeSub m v).subtype T₀ = T ∧
      (∀ y, LvlK.mapRH (FQ.freeSub m v).subtype n (T₀.D y) =
        T.D (LvlK.mapRH (FQ.freeSub m v).subtype n y)) ∧
      (∀ x : LvlK (FQ m) n, (coeffsF n x).all (freeOfVar rep v) = true →
        x ∈ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange) ∧
      LvlK.cst n (FQ.fvar m ⟨v, hv⟩) ∉ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange := by
  classical
  obtain ⟨T₀, hT₀⟩ := towerFreeOfVar_descend rep v T hT
  refine ⟨T₀, hT₀, fun y => ?_, fun x hx => ?_, ?_⟩
  · rw [TowerK.mapRH_D, hT₀]
  · rw [List.all_eq_true] at hx
    exact mem_fieldRange_of_coeffsF _ n x fun c hc =>
      ⟨⟨c, freeOfVar_mem rep v (hx c hc)⟩, rfl⟩
  · rintro ⟨y, hy⟩
    -- the shift fixes `K_v`'s image and moves `σ_v`
    have hfix : ((shiftF m v).comp (toFracRH m)).comp (FQ.freeSub m v).subtype =
        (toFracRH m).comp (FQ.freeSub m v).subtype := RingHom.ext fun c => c.2
    have h1 := congrArg (LvlK.mapRH ((shiftF m v).comp (toFracRH m)) n) hy
    have h2 := congrArg (LvlK.mapRH (toFracRH m) n) hy
    rw [LvlK.mapRH_mapRH, hfix, ← LvlK.mapRH_mapRH, h2, LvlK.mapRH_cst, LvlK.mapRH_cst] at h1
    exact fvar_not_mem_freeSub hv ((LvlK.cst n).injective h1).symm
