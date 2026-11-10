import Risch.Sqrt.Lift

/-!
# ADR 0016 S3: the sign changes `σ_J` and Q5 (Lemma A)

`σ_J : yᵢ ↦ ±yᵢ` (the sign `−` for the bits of `J`) is a differential automorphism of `L` fixing
`F = ψ(C(x))` (`liftHom` with `zᵢ = ±yᵢ`). **Q5** (`split_iff`): with independence, the source
`Σ c_S·y_S` has an elementary integral (any constants) iff every component does. A Liouville
form of `h` gives one of `(h ± σ_{2ⁱ} h)/2`, which keeps the terms with bit `i` of `S` fixed;
`k` such steps isolate one component (H4's argument, one root at a time).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

/-- The constants of a realization are `C`, so they are algebraically closed (ADR 0011's
`HypRealization.constantsAlgClosed`, copied). -/
lemma SqRealization.constantsAlgClosed (R : SqRealization inp C L) : ConstantsAlgClosed L := by
  have hmem : ∀ c : C, algebraMap C L c ∈ Risch.Constants L := fun c => by
    rw [Risch.mem_constants_iff]; exact R.const c
  let φ : C →+* Risch.Constants L := (algebraMap C L).codRestrict _ hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C L).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨c, hc⟩ := R.constants z.1 z.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Risch.Constants L) (RingEquiv.ofBijective φ hbij)

/-! ## Signs -/

/-- `−1` on the bits of `J`, `1` elsewhere. -/
def sg (L : Type*) [Ring L] (J i : ℕ) : L := if J.testBit i then -1 else 1

lemma sg_mul_self (J i : ℕ) : sg L J i * sg L J i = 1 := by unfold sg; split_ifs <;> simp

lemma sg_xor (J J' i : ℕ) : sg L J i * sg L J' i = sg L (J ^^^ J') i := by
  unfold sg; rw [Nat.testBit_xor]
  cases J.testBit i <;> cases J'.testBit i <;> simp

lemma sg_deriv (J i : ℕ) : (sg L J i)′ = 0 := by
  unfold sg; split_ifs <;> simp

lemma sg_map {M : Type*} [Ring M] (f : L →+* M) (J i : ℕ) : f (sg L J i) = sg M J i := by
  unfold sg; split_ifs <;> simp

lemma sg_zero (i : ℕ) : sg L 0 i = 1 := by simp [sg]

lemma sg_two_pow_ne {m j : ℕ} (h : j ≠ m) : sg L (2 ^ m) j = 1 := by
  simp [sg, Ne.symm h]

lemma sg_two_pow_self (m : ℕ) : sg L (2 ^ m) m = -1 := by simp [sg]

/-- The sign of `y_n` under `σ_J`. -/
def sgnS (L : Type*) [CommRing L] (k J n : ℕ) : L := bitProd k (sg L J) n

lemma sgnS_xor (k J J' n : ℕ) : sgnS L k J n * sgnS L k J' n = sgnS L k (J ^^^ J') n := by
  unfold sgnS; rw [← bitProd_fun_mul]; simp only [sg_xor]

lemma sgnS_two_pow {k m : ℕ} (hm : m < k) (n : ℕ) :
    sgnS L k (2 ^ m) n = if n.testBit m then -1 else 1 := by
  unfold sgnS
  rw [bitProd_single hm _ (fun j hj => sg_two_pow_ne hj), sg_two_pow_self]

/-! ## `σ_J` -/

variable (hq : NoSq C inp.P)

lemma SqRealization.sg_y_sq (J : ℕ) :
    ∀ i < inp.P.length, sg L J i * R.y i * (sg L J i * R.y i) = R.psi (iota (inp.P.getD i 1)) :=
  fun i hi => by
    rw [← R.ev_eq, ← R.y_mul_self hi]
    linear_combination (R.y i * R.y i) * sg_mul_self (L := L) J i

/-- `σ_J`. -/
noncomputable def SqRealization.sigma (J : ℕ) : L →+* L :=
  R.liftHom R.psi (fun i => sg L J i * R.y i) hq (R.sg_y_sq J)

lemma SqRealization.sigma_psi (J : ℕ) (r : RatFunc C) : R.sigma hq J (R.psi r) = R.psi r :=
  R.liftHom_psi _ _ hq _ r

lemma SqRealization.sigma_algebraMap (J : ℕ) (c : C) :
    R.sigma hq J (algebraMap C L c) = algebraMap C L c := by
  rw [← R.psi_C, R.sigma_psi]

lemma SqRealization.sigma_ev (J : ℕ) (g : Lvl 0) : R.sigma hq J (R.ev g) = R.ev g := by
  rw [R.ev_eq, R.sigma_psi]

lemma SqRealization.sigma_y (J : ℕ) {i : ℕ} (hi : i < inp.P.length) :
    R.sigma hq J (R.y i) = sg L J i * R.y i := R.liftHom_y _ _ hq _ hi

lemma SqRealization.sigma_yS (J : ℕ) {n : ℕ} (hn : n < 2 ^ inp.P.length) :
    R.sigma hq J (R.yS n) = sgnS L inp.P.length J n * R.yS n := by
  rw [SqRealization.sigma, R.liftHom_yS _ _ hq _ hn, bitProd_fun_mul]; rfl

lemma SqRealization.sigma_comb (J : ℕ) (r : ℕ → RatFunc C) :
    R.sigma hq J (∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (r n) * R.yS n) =
      ∑ n ∈ Finset.range (2 ^ inp.P.length), sgnS L inp.P.length J n * (R.psi (r n) * R.yS n) := by
  rw [map_sum]
  apply Finset.sum_congr rfl; intro n hn
  rw [map_mul, R.sigma_psi, R.sigma_yS hq J (Finset.mem_range.mp hn)]; ring

lemma SqRealization.sigma_deriv (J : ℕ) (w : L) : R.sigma hq J (w′) = (R.sigma hq J w)′ := by
  apply R.liftHom_deriv
  · intro g; rw [← R.ev_eq, ← R.ev_eq, R.ev_deriv]
  · intro c; rw [R.psi_C, R.const]
  · intro i hi
    rw [Derivation.leibniz, sg_deriv, smul_zero, add_zero, smul_eq_mul, R.y_deriv hq hi, R.ev_eq]
    ring

lemma SqRealization.sigma_comp (J J' : ℕ) (w : L) :
    R.sigma hq J (R.sigma hq J' w) = R.sigma hq (J ^^^ J') w := by
  have h := ringHom_eq_of_adjoin (F := C) R.gen ((R.sigma hq J).comp (R.sigma hq J'))
    (R.sigma hq (J ^^^ J')) (fun c => by simp only [RingHom.comp_apply, R.sigma_algebraMap])
    (by
      rintro s (⟨g, rfl⟩ | ⟨i, hi, rfl⟩)
      · simp only [RingHom.comp_apply, R.sigma_ev]
      · simp only [RingHom.comp_apply, R.sigma_y hq _ hi, map_mul, sg_map, ← sg_xor (L := L) J J' i]
        ring)
  exact congrArg (fun f => f w) h

lemma SqRealization.sigma_zero (w : L) : R.sigma hq 0 w = w := by
  have h := ringHom_eq_of_adjoin (F := C) R.gen (R.sigma hq 0) (RingHom.id L)
    (fun c => by simp only [RingHom.id_apply, R.sigma_algebraMap])
    (by
      rintro s (⟨g, rfl⟩ | ⟨i, hi, rfl⟩)
      · simp only [RingHom.id_apply, R.sigma_ev]
      · simp only [RingHom.id_apply, R.sigma_y hq _ hi, sg_zero, one_mul])
  exact congrArg (fun f => f w) h

/-- `σ_J` as a ring automorphism (an involution). -/
noncomputable def SqRealization.sigmaEquiv (J : ℕ) : L ≃+* L where
  toFun := R.sigma hq J
  invFun := R.sigma hq J
  left_inv w := by simp only [R.sigma_comp, Nat.xor_self, R.sigma_zero]
  right_inv w := by simp only [R.sigma_comp, Nat.xor_self, R.sigma_zero]
  map_mul' := map_mul _
  map_add' := map_add _

/-! ## Q5 -/

/-- One component of a combination with a Liouville form has one. -/
theorem SqRealization.hasLF_component (hq : NoSq C inp.P) (r : ℕ → RatFunc C)
    (h : HasLF L (∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (r n) * R.yS n))
    {T : ℕ} (hT : T < 2 ^ inp.P.length) : HasLF L (R.psi (r T) * R.yS T) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  set k := inp.P.length
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (2 ^ k)).filter fun n => ∀ j < m, n.testBit j = T.testBit j
  have claim : ∀ m ≤ k, HasLF L (∑ n ∈ S m, R.psi (r n) * R.yS n) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : S 0 = Finset.range (2 ^ k) :=
        Finset.filter_true_of_mem fun n _ j hj => absurd hj (Nat.not_lt_zero _)
      rw [this]; exact h
    | succ m ih =>
      intro hm
      have hmk : m < k := hm
      have ih' := ih hmk.le
      set hm' := ∑ n ∈ S m, R.psi (r n) * R.yS n
      have hσ : HasLF L (R.sigmaEquiv hq (2 ^ m) hm') :=
        liouvilleForm_map (R.sigmaEquiv hq (2 ^ m)) (fun w => R.sigma_deriv hq _ w) ih'
      set ε : C := if T.testBit m then -1 else 1
      have hcomb := (ih'.add (hσ.const_mul (k := algebraMap C L ε) (R.const _))).const_mul
        (k := algebraMap C L (1 / 2)) (R.const _)
      convert hcomb using 1
      change _ = _ * (_ + _ * R.sigma hq (2 ^ m) _)
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      have hS : S (m + 1) = (S m).filter fun n => n.testBit m = T.testBit m := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro n _
        constructor
        · intro hn; exact ⟨fun j hj => hn j (by omega), hn m (by omega)⟩
        · rintro ⟨hn, hnm⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hn j hj
          · exact hnm
      rw [hS, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      rw [map_mul, R.sigma_psi, R.sigma_yS hq _ hn', sgnS_two_pow hmk]
      simp only [ε, map_div₀, map_one, map_ofNat]
      cases hb : n.testBit m <;> cases hT' : T.testBit m <;> simp <;> field_simp <;> ring
  have hk := claim k le_rfl
  rwa [Finset.sum_eq_single T] at hk
  · intro n hn hnT
    exfalso; apply hnT
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < k
    · exact hn2 j hj
    · have hkj : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Finset.mem_range.mp hn1) hkj),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hT hkj)]
  · intro hTS; exfalso; exact hTS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hT, fun _ _ => rfl⟩)

/-- **Q5 (Lemma A, splitting)** (ADR 0016, signed off). With independence, the source has an
elementary integral (any constants) iff every component does. -/
theorem split_iff {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    (R : SqRealization inp C L) :
    HasElementaryIntegralAnyConstants L
        (((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet inp.comps n) * R.yS n).sum) ↔
      ∀ n < 2 ^ inp.P.length,
        HasElementaryIntegralAnyConstants L (R.ev (mqGet inp.comps n) * R.yS n) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hC := R.constantsAlgClosed
  constructor
  · intro h n hn
    have hLF : HasLF L _ := liouville_anyConstants hC h
    rw [list_sum_range] at hLF
    simp only [R.ev_eq] at hLF ⊢
    exact (hasElementaryIntegral_of_hasLF
      (R.hasLF_component (noSq_of_checkIndep hi) (fun n => iota (mqGet inp.comps n)) hLF hn)).anyConstants
  · intro h
    refine (hasElementaryIntegral_of_hasLF (hasLF_list_sum _ _ fun n hn => ?_)).anyConstants
    exact liouville_anyConstants hC (h n (List.mem_range.mp hn))

end Risch.Sqrt
