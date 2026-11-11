import Risch.Sqrt.Basis

/-!
# ADR 0016 S3: coordinates and lifts

With `NoSq` (Q1's conclusion), every `w ∈ L` has unique coordinates `r : ℕ → C(X)` with
`w = Σ_{n < 2ᵏ} ψ(rₙ)·y_n`. Given a ring hom `χ : C(X) → M` and `zᵢ ∈ M` with `zᵢ² = χ(Pᵢ)`,
`Σ ψ(rₙ)·y_n ↦ Σ χ(rₙ)·z_n` is a ring hom `L → M` (`liftHom`); it commutes with the derivations
when `χ` and the `zᵢ` do (`liftHom_deriv`, by `deriv_eq_of_adjoin` on `L`'s generators).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

/-! ## Products over bitmasks -/

/-- `z_n = Π_{i < k, bit i of n} zᵢ`. -/
def bitProd {M : Type*} [CommMonoid M] (k : ℕ) (z : ℕ → M) (n : ℕ) : M :=
  ((List.range k).map fun i => if n.testBit i then z i else 1).prod

lemma bitProd_eq_prod {M : Type*} [CommMonoid M] (k : ℕ) (z : ℕ → M) (n : ℕ) :
    bitProd k z n = ∏ i ∈ Finset.range k, if n.testBit i then z i else 1 := by
  unfold bitProd; exact list_prod_range k _

lemma radProd_eq_bitProd (P : List (Lvl 0)) (n : ℕ) :
    radProd P n = bitProd P.length (fun i => P.getD i 1) n := rfl

lemma bitProd_zero {M : Type*} [CommMonoid M] (k : ℕ) (z : ℕ → M) : bitProd k z 0 = 1 := by
  simp [bitProd]

/-- A family that is `1` off `i`. -/
lemma bitProd_single {M : Type*} [CommMonoid M] {k i : ℕ} (hi : i < k) (z : ℕ → M)
    (hz : ∀ j, j ≠ i → z j = 1) (n : ℕ) : bitProd k z n = if n.testBit i then z i else 1 := by
  rw [bitProd_eq_prod, Finset.prod_eq_single i]
  · intro j _ hj; split_ifs <;> simp [hz j hj]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

lemma bitProd_two_pow {M : Type*} [CommMonoid M] {k i : ℕ} (hi : i < k) (z : ℕ → M) :
    bitProd k z (2 ^ i) = z i := by
  rw [bitProd_eq_prod, Finset.prod_eq_single i]
  · simp [Nat.testBit_two_pow_self]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

lemma bitProd_fun_mul {M : Type*} [CommMonoid M] (k : ℕ) (f g : ℕ → M) (n : ℕ) :
    bitProd k (fun i => f i * g i) n = bitProd k f n * bitProd k g n := by
  simp only [bitProd_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _; split_ifs <;> simp

lemma bitProd_mul_bitProd {M : Type*} [CommRing M] (e : Lvl 0 →+* M) (P : List (Lvl 0))
    (z : ℕ → M) (hz : ∀ i < P.length, z i * z i = e (P.getD i 1)) (a b : ℕ) :
    bitProd P.length z a * bitProd P.length z b =
      e (radProd P (a &&& b)) * bitProd P.length z (a ^^^ b) := by
  unfold bitProd radProd
  rw [← List.prod_map_mul, map_list_prod, List.map_map, ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hr := hz i (List.mem_range.mp hi)
  simp only [Function.comp_apply, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [hr]

lemma sum_mul_sum_bit {M : Type*} [CommRing M] (e : Lvl 0 →+* M) (P : List (Lvl 0))
    (z : ℕ → M) (hz : ∀ i < P.length, z i * z i = e (P.getD i 1)) (m : ℕ) (f g : ℕ → M) :
    (∑ a ∈ Finset.range (2 ^ m), f a * bitProd P.length z a) *
        (∑ b ∈ Finset.range (2 ^ m), g b * bitProd P.length z b) =
      ∑ n ∈ Finset.range (2 ^ m), (∑ a ∈ Finset.range (2 ^ m),
        f a * g (a ^^^ n) * e (radProd P (a &&& (a ^^^ n)))) * bitProd P.length z n := by
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have haN : a < 2 ^ m := Finset.mem_range.mp ha
  refine Finset.sum_nbij' (fun n => a ^^^ n) (fun b => a ^^^ b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow haN (Finset.mem_range.mp hn))
  · intro b hb
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow haN (Finset.mem_range.mp hb))
  · intro n _; simp [← Nat.xor_assoc]
  · intro b _; simp [← Nat.xor_assoc]
  · intro b _
    have h := bitProd_mul_bitProd e P z hz a b
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    linear_combination (f a * g b) * h

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

lemma SqRealization.yS_eq_bitProd (n : ℕ) : R.yS n = bitProd inp.P.length R.y n := rfl

lemma SqRealization.y_mul_self {i : ℕ} (hi : i < inp.P.length) :
    R.y i * R.y i = R.ev (inp.P.getD i 1) := by rw [← sq, R.rad i hi]

/-! ## Coordinates -/

lemma SqRealization.psi_mem_F (r : RatFunc C) : R.psi r ∈ R.F := RingHom.mem_fieldRange.mpr ⟨r, rfl⟩

lemma SqRealization.exists_coord (w : L) :
    ∃ r : ℕ → RatFunc C, w = ∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (r n) * R.yS n := by
  obtain ⟨f, hf, h⟩ := R.isComb_all w
  choose r hr using fun n => RingHom.mem_fieldRange.mp (hf n)
  exact ⟨r, by rw [h]; simp [hr]⟩

/-- The coordinates of `w`. -/
noncomputable def SqRealization.coord (w : L) : ℕ → RatFunc C := Classical.choose (R.exists_coord w)

lemma SqRealization.coord_spec (w : L) :
    w = ∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (R.coord w n) * R.yS n :=
  Classical.choose_spec (R.exists_coord w)

lemma SqRealization.coord_unique (hq : NoSq C inp.P) {w : L} (r : ℕ → RatFunc C)
    (h : w = ∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (r n) * R.yS n) :
    ∀ n < 2 ^ inp.P.length, R.coord w n = r n := by
  intro n hn
  have := (R.indep_and_square hq _ le_rfl).1 (fun n => R.psi (R.coord w n) - R.psi (r n))
    (fun n => sub_mem (R.psi_mem_F _) (R.psi_mem_F _)) (by
      simp only [sub_mul, Finset.sum_sub_distrib, ← R.coord_spec, ← h, sub_self]) n hn
  exact R.psi.injective (sub_eq_zero.mp this)

/-- `ψ(r)·y_T` as a combination. -/
lemma SqRealization.single_eq {T : ℕ} (hT : T < 2 ^ inp.P.length) (r : RatFunc C) :
    R.psi r * R.yS T = ∑ n ∈ Finset.range (2 ^ inp.P.length),
      R.psi (if n = T then r else 0) * R.yS n := by
  rw [Finset.sum_eq_single T]
  · simp
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hT) h

/-! ## The lift -/

variable {M : Type*} [Field M] (χ : RatFunc C →+* M) (z : ℕ → M)

/-- `Σ ψ(rₙ)·y_n ↦ Σ χ(rₙ)·z_n`. -/
noncomputable def SqRealization.liftF (w : L) : M :=
  ∑ n ∈ Finset.range (2 ^ inp.P.length), χ (R.coord w n) * bitProd inp.P.length z n

lemma SqRealization.liftF_comb (hq : NoSq C inp.P) (r : ℕ → RatFunc C) :
    R.liftF χ z (∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (r n) * R.yS n) =
      ∑ n ∈ Finset.range (2 ^ inp.P.length), χ (r n) * bitProd inp.P.length z n :=
  Finset.sum_congr rfl fun n hn => by rw [R.coord_unique hq r rfl n (Finset.mem_range.mp hn)]

lemma SqRealization.liftF_single (hq : NoSq C inp.P) {T : ℕ} (hT : T < 2 ^ inp.P.length)
    (r : RatFunc C) : R.liftF χ z (R.psi r * R.yS T) = χ r * bitProd inp.P.length z T := by
  rw [R.single_eq hT, R.liftF_comb χ z hq, Finset.sum_eq_single T]
  · simp
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hT) h

/-- The lift, as a ring hom. -/
noncomputable def SqRealization.liftHom (hq : NoSq C inp.P)
    (hz : ∀ i < inp.P.length, z i * z i = χ (iota (inp.P.getD i 1))) : L →+* M where
  toFun := R.liftF χ z
  map_one' := by
    have h1 : (1 : L) = R.psi 1 * R.yS 0 := by rw [map_one, R.yS_zero, one_mul]
    rw [h1, R.liftF_single χ z hq (Nat.two_pow_pos _), map_one, bitProd_zero, one_mul]
  map_zero' := by
    have h0 : (0 : L) = ∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi 0 * R.yS n := by simp
    rw [h0, R.liftF_comb χ z hq]; simp
  map_add' a b := by
    have h : a + b = ∑ n ∈ Finset.range (2 ^ inp.P.length),
        R.psi (R.coord a n + R.coord b n) * R.yS n := by
      simp only [map_add, add_mul, Finset.sum_add_distrib, ← R.coord_spec]
    rw [h, R.liftF_comb χ z hq]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rfl
  map_mul' a b := by
    have hL : ∀ i < inp.P.length, R.y i * R.y i = R.ev (inp.P.getD i 1) := fun i hi =>
      R.y_mul_self hi
    have h : a * b = ∑ n ∈ Finset.range (2 ^ inp.P.length), R.psi (∑ c ∈ Finset.range
        (2 ^ inp.P.length), R.coord a c * R.coord b (c ^^^ n) *
          iota (radProd inp.P (c &&& (c ^^^ n)))) * R.yS n := by
      conv_lhs => rw [R.coord_spec a, R.coord_spec b]
      simp only [SqRealization.yS_eq_bitProd]
      rw [sum_mul_sum_bit R.ev inp.P R.y hL]
      apply Finset.sum_congr rfl; intro n _
      simp only [map_sum, map_mul, ← R.ev_eq]
    rw [h, R.liftF_comb χ z hq]
    change _ = (∑ n ∈ _, _) * (∑ n ∈ _, _)
    rw [sum_mul_sum_bit (χ.comp iota) inp.P z hz]
    apply Finset.sum_congr rfl; intro n _
    simp only [map_sum, map_mul, RingHom.comp_apply]

variable (hq : NoSq C inp.P) (hz : ∀ i < inp.P.length, z i * z i = χ (iota (inp.P.getD i 1)))

lemma SqRealization.liftHom_psi (r : RatFunc C) : R.liftHom χ z hq hz (R.psi r) = χ r := by
  have : R.psi r = R.psi r * R.yS 0 := by rw [R.yS_zero, mul_one]
  change R.liftF χ z _ = _
  rw [this, R.liftF_single χ z hq (Nat.two_pow_pos _), bitProd_zero, mul_one]

lemma SqRealization.liftHom_ev (g : Lvl 0) : R.liftHom χ z hq hz (R.ev g) = χ (iota g) := by
  rw [R.ev_eq, R.liftHom_psi]

lemma SqRealization.liftHom_algebraMap (c : C) :
    R.liftHom χ z hq hz (algebraMap C L c) = χ (RatFunc.C c) := by
  rw [← R.psi_C, R.liftHom_psi]

lemma SqRealization.liftHom_yS {T : ℕ} (hT : T < 2 ^ inp.P.length) :
    R.liftHom χ z hq hz (R.yS T) = bitProd inp.P.length z T := by
  have : R.yS T = R.psi 1 * R.yS T := by rw [map_one, one_mul]
  change R.liftF χ z _ = _
  rw [this, R.liftF_single χ z hq hT, map_one, one_mul]

lemma SqRealization.liftHom_y {i : ℕ} (hi : i < inp.P.length) : R.liftHom χ z hq hz (R.y i) = z i := by
  rw [← R.yS_two_pow hi, R.liftHom_yS χ z hq hz (Nat.pow_lt_pow_right (by norm_num) hi),
    bitProd_two_pow hi]

/-- `yᵢ′ = ev(Pᵢ′/(2Pᵢ))·yᵢ`. -/
lemma SqRealization.y_deriv (hq : NoSq C inp.P) {i : ℕ} (hi : i < inp.P.length) :
    (R.y i)′ = R.ev (D0 (inp.P.getD i 1) / (2 * inp.P.getD i 1)) * R.y i := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hP : inp.P.getD i 1 ≠ 0 := by
    intro h0
    apply hq (2 ^ i) (by positivity) (Nat.pow_lt_pow_right (by norm_num) hi) 0
    rw [radProd_eq_bitProd, bitProd_two_pow hi, h0]; simp
  have hy : R.y i ≠ 0 := by
    intro h0
    have := R.rad i hi
    rw [h0, zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ R.ev.injective] at this
    exact hP this
  have h2 : (2 : L) * R.y i * (R.y i)′ = R.ev (D0 (inp.P.getD i 1)) := by
    rw [← R.ev_deriv, ← R.rad i hi, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have hPe : R.ev (inp.P.getD i 1) ≠ 0 := (map_ne_zero R.ev).mpr hP
  rw [map_div₀, map_mul, map_ofNat, ← h2, ← R.rad i hi]
  field_simp

/-- **The lift commutes with the derivations** when `χ` and the `zᵢ` do. -/
lemma SqRealization.liftHom_deriv [Differential M]
    (hχ : ∀ g : Lvl 0, (χ (iota g))′ = χ (iota (D0 g)))
    (hχC : ∀ c : C, (χ (RatFunc.C c))′ = 0)
    (hz' : ∀ i < inp.P.length,
      (z i)′ = χ (iota (D0 (inp.P.getD i 1) / (2 * inp.P.getD i 1))) * z i) (w : L) :
    R.liftHom χ z hq hz (w′) = (R.liftHom χ z hq hz w)′ := by
  set f := R.liftHom χ z hq hz
  have h := deriv_eq_of_adjoin (F := C) R.gen f (fun w => f (w′)) (fun w => (f w)′)
    (fun a b => by simp only [map_add])
    (fun a b => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul])
    (fun a b => by simp only [map_add])
    (fun a b => by simp only [map_mul, Derivation.leibniz, smul_eq_mul])
    (fun c => by simp only [R.const, map_zero])
    (fun c => by simp only [f, R.liftHom_algebraMap, hχC])
    (by
      rintro s (⟨g, rfl⟩ | ⟨i, hi, rfl⟩)
      · simp only [f, R.ev_deriv, R.liftHom_ev, hχ]
      · simp only [f, R.y_deriv hq hi, map_mul, R.liftHom_ev, R.liftHom_y χ z hq hz hi, hz' i hi])
  exact congrFun h w

end Risch.Sqrt
