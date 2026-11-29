import Risch.TB.Real4

/-!
# ADR 0055 stage 2b-ii-a: argument (i), the shape of log arguments in class

In class (`sfIn`), every `P`-value of the builder is a level-0 element lifted, and every `F`-value
(so every log argument) is a **monomial**: a level-0 element times a product of powers of the exp
generators (`MonL`). `decompLv` of a monomial has, above level 0, only the pieces `X` at exp levels
(`decomp_hi`). So the split's witnesses are level-0 pieces or `X` at an exp level, which is covered.
-/

namespace Risch.TB.AI

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

section Mon

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The level-0 elements lifted to level `n`. -/
def upZ : (n : ℕ) → LvlK K 0 →+* LvlK K n
  | 0 => RingHom.id _
  | n + 1 => LvlK.up.comp (upZ n)

theorem upZ_succ (n : ℕ) (a : LvlK K 0) : upZ (n + 1) a = LvlK.up (upZ n a) := rfl

theorem cst_eq_upZ : ∀ (n : ℕ) (c : K), LvlK.cst n c = upZ n (LvlK.cst 0 c)
  | 0, _ => rfl
  | n + 1, c => by rw [upZ_succ, ← cst_eq_upZ n c]; rfl

theorem x_eq_upZ : ∀ n : ℕ, LvlK.x (K := K) n = upZ n (LvlK.x 0)
  | 0 => rfl
  | n + 1 => by rw [upZ_succ, ← x_eq_upZ n]; rfl

/-- **Monomials**: a nonzero level-0 element times powers of the exp generators. -/
def MonL : {n : ℕ} → TowerK K n → LvlK K n → Prop
  | _, .base, v => v ≠ 0
  | _, .snoc T (.log _ _), v => ∃ A, MonL T A ∧ v = LvlK.up A
  | _, .snoc (n := m) T (.exp _), v => ∃ A, ∃ k : ℤ, MonL T A ∧ v = LvlK.up A * LvlK.t m ^ k

theorem MonL.ne_zero {n : ℕ} {T : TowerK K n} {v : LvlK K n} (h : MonL T v) : v ≠ 0 := by
  induction T with
  | base => exact h
  | snoc T st ih =>
    cases st with
    | log u hu => unfold MonL at h; obtain ⟨A, hA, rfl⟩ := h; exact (_root_.map_ne_zero _).mpr (ih hA)
    | exp b =>
      unfold MonL at h; obtain ⟨A, k, hA, rfl⟩ := h
      exact mul_ne_zero ((_root_.map_ne_zero _).mpr (ih hA)) (zpow_ne_zero _ (LvlK.t_ne_zero _))

theorem monL_mul {n : ℕ} {T : TowerK K n} {a b : LvlK K n} (ha : MonL T a) (hb : MonL T b) :
    MonL T (a * b) := by
  induction T with
  | base => exact mul_ne_zero ha hb
  | snoc T st ih =>
    cases st with
    | log u hu =>
      unfold MonL at ha hb ⊢; obtain ⟨A, hA, rfl⟩ := ha; obtain ⟨B, hB, rfl⟩ := hb
      exact ⟨A * B, ih hA hB, (map_mul _ _ _).symm⟩
    | exp c =>
      unfold MonL at ha hb ⊢; obtain ⟨A, k, hA, rfl⟩ := ha; obtain ⟨B, l, hB, rfl⟩ := hb
      exact ⟨A * B, k + l, ih hA hB, by rw [map_mul, zpow_add₀ (LvlK.t_ne_zero _)]; ring⟩

theorem monL_inv {n : ℕ} {T : TowerK K n} {a : LvlK K n} (ha : MonL T a) : MonL T a⁻¹ := by
  induction T with
  | base => exact inv_ne_zero ha
  | snoc T st ih =>
    cases st with
    | log u hu =>
      unfold MonL at ha ⊢; obtain ⟨A, hA, rfl⟩ := ha
      exact ⟨A⁻¹, ih hA, (map_inv₀ _ _).symm⟩
    | exp c =>
      unfold MonL at ha ⊢; obtain ⟨A, k, hA, rfl⟩ := ha
      exact ⟨A⁻¹, -k, ih hA, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem monL_upZ : ∀ {n : ℕ} (T : TowerK K n) {R : LvlK K 0}, R ≠ 0 → MonL T (upZ n R)
  | _, .base, _, hR => hR
  | _, .snoc T (.log _ _), _, hR => by unfold MonL; exact ⟨_, monL_upZ T hR, rfl⟩
  | _, .snoc T (.exp _), _, hR => by unfold MonL; exact ⟨_, 0, monL_upZ T hR, by rw [zpow_zero, mul_one]; rfl⟩

theorem monL_one {n : ℕ} (T : TowerK K n) : MonL T 1 := by
  simpa using monL_upZ T (one_ne_zero (α := LvlK K 0))

theorem monL_cst {n : ℕ} (T : TowerK K n) {c : K} (hc : c ≠ 0) : MonL T (LvlK.cst n c) := by
  rw [cst_eq_upZ]; exact monL_upZ T ((_root_.map_ne_zero _).mpr hc)

theorem monL_npow {n : ℕ} {T : TowerK K n} {a : LvlK K n} (ha : MonL T a) : ∀ m : ℕ, MonL T (a ^ m)
  | 0 => by simpa using monL_one T
  | m + 1 => by rw [pow_succ]; exact monL_mul (monL_npow ha m) ha

theorem monL_zpow {n : ℕ} {T : TowerK K n} {a : LvlK K n} (ha : MonL T a) : ∀ z : ℤ, MonL T (a ^ z)
  | (m : ℕ) => by simpa using monL_npow ha m
  | .negSucc m => by rw [zpow_negSucc]; exact monL_inv (monL_npow ha _)

theorem monL_neg {n : ℕ} {T : TowerK K n} {a : LvlK K n} (ha : MonL T a) : MonL T (-a) := by
  have := monL_mul (monL_cst T (neg_ne_zero.mpr (one_ne_zero (α := K)))) ha
  simpa using this

theorem monL_up {n : ℕ} {T : TowerK K n} {a : LvlK K n} (st : StepK K n) (ha : MonL T a) :
    MonL (T.snoc st) (LvlK.up a) := by
  cases st with
  | log u hu => unfold MonL; exact ⟨a, ha, rfl⟩
  | exp b => unfold MonL; exact ⟨a, 0, ha, by rw [zpow_zero, mul_one]⟩

theorem monL_t {n : ℕ} (T : TowerK K n) (b : LvlK K n) : MonL (T.snoc (.exp b)) (LvlK.t n) :=
  by unfold MonL; exact ⟨1, 1, monL_one T, by rw [map_one, one_mul, zpow_one]⟩

/-- Every radical of the tower is a monomial (the log radicals; the exp radicals are the `t`'s). -/
def TMon {n : ℕ} (T : TowerK K n) : Prop := ∀ j, MonL T (T.rad j)

theorem TMon.base : TMon (TowerK.base (K := K)) := fun j => Fin.elim0 j

theorem TMon.log {n : ℕ} {T : TowerK K n} (h : TMon T) {u : LvlK K n} (hu0 : u ≠ 0) (hu : MonL T u) :
    TMon (T.snoc (.log u hu0)) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [TowerK.rad, Fin.lastCases_last]; exact monL_up _ hu
  · simp only [TowerK.rad, Fin.lastCases_castSucc]; exact monL_up _ (h i)

theorem TMon.exp {n : ℕ} {T : TowerK K n} (h : TMon T) (b : LvlK K n) : TMon (T.snoc (.exp b)) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [TowerK.rad, Fin.lastCases_last]; exact monL_t T b
  · simp only [TowerK.rad, Fin.lastCases_castSucc]; exact monL_up _ (h i)

theorem monL_radProd {n : ℕ} {T : TowerK K n} (h : TMon T) (k : Fin n → ℤ) :
    MonL T (radProdK k T.rad) := by
  unfold radProdK
  refine Finset.prod_induction _ (MonL T) (fun a b => monL_mul) (monL_one T) fun j _ => ?_
  exact monL_zpow (h j) _

end Mon

/-! ## The pieces of a monomial -/

section Pieces

open Polynomial

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F]

/-- A monic squarefree nonconstant divisor of `X^m` is `X`. -/
theorem eq_X_of_dvd_X_pow {p : F[X]} (hm : p.Monic) (hs : Squarefree p) (hd : 0 < p.natDegree)
    {m : ℕ} (h : p ∣ X ^ m) : p = X := by
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X m).mp h
  have hpi : p = X ^ i := eq_of_monic_of_associated hm (monic_X_pow i) hi
  subst hpi
  rcases i with _ | _ | i
  · simp at hd
  · simp
  · exfalso
    have : (X : F[X]) * X ∣ X ^ (i + 2) := ⟨X ^ i, by ring⟩
    exact not_isUnit_X (hs X this)

/-- A reduced fraction equal to `C a · X^k`. -/
theorem num_den_of_eq {n d : F[X]} (hd : d.Monic) (hco : IsCoprime n d) {a : F} (ha : a ≠ 0) {k : ℤ}
    (h : algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d = RatFunc.C a * RatFunc.X ^ k) :
    (0 ≤ k → d = 1 ∧ n = C a * X ^ k.toNat) ∧ (k < 0 → n = C a ∧ d = X ^ (-k).toNat) := by
  have hd0 : algebraMap F[X] (RatFunc F) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hd.ne_zero
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have h1 : n = C a * X ^ m * d := by
      apply hinj
      rw [div_eq_iff hd0] at h
      rw [h, map_mul, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, zpow_natCast]
    have hu : IsUnit d := hco.isUnit_of_dvd' (h1 ▸ dvd_mul_left _ _) dvd_rfl
    have hd1 : d = 1 := hd.eq_one_of_isUnit hu
    refine ⟨hd1, ?_⟩
    rw [h1, hd1, mul_one]; rfl
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
    subst hm
    have h1 : n * X ^ m = C a * d := by
      apply hinj
      rw [div_eq_iff hd0] at h
      have hX : (RatFunc.X : RatFunc F) ^ m ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      rw [map_mul, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, h, zpow_neg,
        zpow_natCast]
      field_simp
    have hnd : n ∣ C a * d := ⟨X ^ m, h1.symm⟩
    have hn1 : n ∣ C a := hco.dvd_of_dvd_mul_right hnd
    have hu : IsUnit n := isUnit_of_dvd_unit hn1 (isUnit_C.mpr (Ne.isUnit ha))
    have hc : n = C (n.coeff 0) := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    generalize n.coeff 0 = c at hc
    subst hc
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero, zero_mul] at h1
      exact hd.ne_zero (by simpa [ha] using h1.symm)
    have hdX : d = C (c / a) * X ^ m := by
      have : C a * d = C a * (C (c / a) * X ^ m) := by
        rw [← h1, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha]
      exact mul_left_cancel₀ (by simpa using ha) this
    have hlc : c / a = 1 := by
      have := hd.leadingCoeff
      rwa [hdX, leadingCoeff_C_mul_X_pow] at this
    have hca : c = a := by field_simp at hlc; exact hlc
    refine ⟨by rw [hca], ?_⟩
    rw [hdX, hlc, map_one, one_mul]; simp

end Pieces


/-! ## `decompLv` of a monomial -/

section Decomp

open Polynomial

local notation "tp" => CPolynomial.toPoly

theorem dvd_of_mem_sqfPieces {F : Type} [Field F] [DecidableEq F] [CharZero F] {A : Poly F}
    (hA : A ≠ 0) (hm : (tp A).Monic) {x : Poly F × ℕ} (hx : x ∈ sqfPieces A) : tp x.1 ∣ tp A := by
  rw [sqfPieces_prod hA hm]
  have h1 : 1 ≤ x.2 := by
    unfold sqfPieces at hx
    obtain ⟨⟨ai, -, rfl⟩, -⟩ := List.mem_filter.mp hx |>.imp_left List.mem_map.mp
    simp
  exact (dvd_pow_self _ (by omega)).trans (List.dvd_prod (List.mem_map_of_mem hx))

/-- The pieces of a squarefree-decomposed polynomial dividing `X^m` are `X`. -/
theorem sqfPieces_X {F : Type} [Field F] [DecidableEq F] [CharZero F] {A : Poly F} (hA : A ≠ 0)
    (hm : (tp A).Monic) {m : ℕ} (hX : tp A = X ^ m) {x : Poly F × ℕ} (hx : x ∈ sqfPieces A) :
    tp x.1 = X ∧ m ≠ 0 := by
  obtain ⟨g1, g2, g3⟩ := sqfPieces_good hA x hx
  have hd := dvd_of_mem_sqfPieces hA hm hx
  rw [hX] at hd
  have he := eq_X_of_dvd_X_pow g1 g3 g2 hd
  refine ⟨he, fun h0 => ?_⟩
  rw [he, h0, pow_zero] at hd
  exact not_isUnit_X (isUnit_of_dvd_one hd)

/-- **One level of a monomial**: `C a · X^k` has leading coefficient `a` and only the piece `X`
(and none when `k = 0`). -/
theorem frac_mon {F : Type} [Field F] [DecidableEq F] [CharZero F] {a : F} (ha : a ≠ 0) (k : ℤ) :
    (Frac.C a * Frac.X ^ k : Frac F).1.num.leadingCoeff = a ∧
    ∀ x ∈ sqfPieces (CPolynomial.C (Frac.C a * Frac.X ^ k : Frac F).1.num.leadingCoeff⁻¹ *
        (Frac.C a * Frac.X ^ k : Frac F).1.num) ++ sqfPieces (Frac.C a * Frac.X ^ k : Frac F).1.den,
      tp x.1 = X ∧ k ≠ 0 := by
  set f : Frac F := Frac.C a * Frac.X ^ k with hf
  have hrf : algebraMap F[X] (RatFunc F) (tp f.1.num) / algebraMap F[X] (RatFunc F) (tp f.1.den) =
      RatFunc.C a * RatFunc.X ^ k := by
    change Frac.toRF f = _
    rw [hf, ← Frac.toRFHom_apply, map_mul, map_zpow₀, Frac.toRFHom_apply, Frac.toRFHom_apply,
      Frac.toRF_C, Frac.toRF_X]
  have hdm : (tp f.1.den).Monic := monic_of_bool f.2.1
  have hco : IsCoprime (tp f.1.num) (tp f.1.den) := Risch.Poly.isCoprime_of_gcdMonic_eq_one f.2.2
  obtain ⟨hpos, hneg⟩ := num_den_of_eq hdm hco ha hrf
  have hnum0 : f.1.num ≠ 0 := by
    intro h0
    have : tp f.1.num = 0 := by rw [h0, CPolynomial.toPoly_zero]
    rcases le_or_gt 0 k with hk | hk
    · rw [(hpos hk).2] at this; simp [ha] at this
    · rw [(hneg hk).1] at this; simp [ha] at this
  have hlc : f.1.num.leadingCoeff = a := by
    rw [CPolynomial.leadingCoeff_toPoly]
    rcases le_or_gt 0 k with hk | hk
    · rw [(hpos hk).2, leadingCoeff_C_mul_X_pow]
    · rw [(hneg hk).1, leadingCoeff_C]
  refine ⟨hlc, fun x hx => ?_⟩
  set M := CPolynomial.C f.1.num.leadingCoeff⁻¹ * f.1.num with hM
  have hMp : tp M = Polynomial.C a⁻¹ * tp f.1.num := by
    rw [hM, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hlc]
  rcases List.mem_append.mp hx with hx | hx
  · rcases le_or_gt 0 k with hk | hk
    · have hX : tp M = X ^ k.toNat := by
        rw [hMp, (hpos hk).2, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      have hMm : (tp M).Monic := by rw [hX]; exact monic_X_pow _
      obtain ⟨h1, h2⟩ := sqfPieces_X (Risch.Poly.ne_zero_of_toPoly_ne_zero hMm.ne_zero) hMm hX hx
      exact ⟨h1, fun h0 => h2 (by rw [h0]; rfl)⟩
    · have hX : tp M = X ^ 0 := by
        rw [hMp, (hneg hk).1, ← Polynomial.C_mul, inv_mul_cancel₀ ha, map_one, pow_zero]
      have hMm : (tp M).Monic := by rw [hX]; exact monic_X_pow _
      exact ((sqfPieces_X (Risch.Poly.ne_zero_of_toPoly_ne_zero hMm.ne_zero) hMm hX hx).2 rfl).elim
  · have hd0 : f.1.den ≠ 0 := f.1.den_ne_zero
    rcases le_or_gt 0 k with hk | hk
    · have hX : tp f.1.den = X ^ 0 := by rw [(hpos hk).1, pow_zero]
      exact ((sqfPieces_X hd0 hdm hX hx).2 rfl).elim
    · obtain ⟨h1, -⟩ := sqfPieces_X hd0 hdm (hneg hk).2 hx
      exact ⟨h1, hk.ne⟩

end Decomp

section MonDecomp

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

/-- A piece of the monomial shape: level 0, or `X` at an exp level. -/
def HiOK {n : ℕ} (T : TowerK K n) : Piece K → Prop
  | ⟨0, _⟩ => False
  | ⟨j + 1, a⟩ => IsExpAt T j ∧ tp (show Poly (LvlK K j) from a) = Polynomial.X

theorem HiOK.snoc {n : ℕ} {T : TowerK K n} (st : StepK K n) {pc : Piece K} (h : HiOK T pc) :
    HiOK (T.snoc st) pc := by
  rcases pc with ⟨_ | j, a⟩
  · exact h.elim
  · exact ⟨isExpAt_snoc st h.1, h.2⟩

theorem monL_snoc {n : ℕ} {T : TowerK K n} {st : StepK K n} {v : LvlK K (n + 1)}
    (h : MonL (T.snoc st) v) :
    ∃ A, ∃ k : ℤ, MonL T A ∧ v = LvlK.up A * LvlK.t n ^ k ∧ (k ≠ 0 → IsExpAt (T.snoc st) n) := by
  cases st with
  | log u hu =>
    unfold MonL at h; obtain ⟨A, hA, rfl⟩ := h
    exact ⟨A, 0, hA, by simp, fun h => (h rfl).elim⟩
  | exp b =>
    unfold MonL at h; obtain ⟨A, k, hA, rfl⟩ := h
    exact ⟨A, k, hA, rfl, fun _ => Or.inl rfl⟩

/-- **The shape of a monomial's decomposition**: a level-0 part `R`, exp exponents, and pieces that
are `X` at exp levels or `R`'s level-0 pieces. -/
theorem monL_decomp : ∀ {n : ℕ} {T : TowerK K n} {v : LvlK K n}, MonL T v →
    ∃ R : LvlK K 0, R ≠ 0 ∧ ∃ k : Fin n → ℤ, (∀ j, k j ≠ 0 → IsExpAt T j) ∧
      v = upZ n R * radProdK k T.rad ∧
      ∀ x ∈ (decompLv n v).1, HiOK T x.1 ∨ x ∈ (decompLv 0 R).1
  | 0, .base, v, h => ⟨v, h, Fin.elim0, fun j => Fin.elim0 j, by simp [radProdK]; rfl,
      fun x hx => Or.inr hx⟩
  | n + 1, .snoc T st, v, h => by
    obtain ⟨A, k, hA, rfl, hk⟩ := monL_snoc h
    obtain ⟨R, hR, k', hk', hAe, hdec⟩ := monL_decomp hA
    have hA0 := hA.ne_zero
    obtain ⟨hlc, hpc⟩ := frac_mon (F := LvlK K n) hA0 k
    refine ⟨R, hR, Fin.snoc k' k, fun j hj => ?_, ?_, fun x hx => ?_⟩
    · refine Fin.lastCases (motive := fun j => (Fin.snoc k' k : Fin (n + 1) → ℤ) j ≠ 0 →
        IsExpAt (T.snoc st) j) (fun h' => ?_) (fun i h' => ?_) j hj
      · simp only [Fin.snoc_last] at h'; exact hk h'
      · simp only [Fin.snoc_castSucc] at h'; exact isExpAt_snoc st (hk' i h')
    · unfold radProdK
      rw [Fin.prod_univ_castSucc, hAe, map_mul, upZ_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hrl : (T.snoc st).rad (Fin.last n) ^ k = LvlK.t n ^ k := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · cases st with
          | log u hu => exact absurd (isExpAt_lt (T := T) (hk hk0)) (Nat.lt_irrefl _)
          | exp b => simp [TowerK.rad]
      have hrc : ∀ i : Fin n, (T.snoc st).rad i.castSucc = LvlK.up (T.rad i) := by
        intro i; cases st <;> simp [TowerK.rad]
      simp only [hrc, hrl, radProdK, map_prod, map_zpow₀]
      ring
    · simp only [decompLv, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨ae, hae, rfl⟩ | ⟨ae, hae, rfl⟩) | hx
      · obtain ⟨h1, h2⟩ := hpc ae (List.mem_append_left _ hae)
        exact Or.inl ⟨hk h2, h1⟩
      · obtain ⟨h1, h2⟩ := hpc ae (List.mem_append_right _ hae)
        exact Or.inl ⟨hk h2, h1⟩
      · change x ∈ (decompLv n (Frac.C A * Frac.X ^ k : Frac (LvlK K n)).1.num.leadingCoeff).1 at hx
        erw [hlc] at hx
        rcases hdec x hx with h' | h'
        · exact Or.inl (h'.snoc st)
        · exact Or.inr h'

end MonDecomp

/-! ## Analytic and nonzero at the point -/

section Ana

open Risch.Analytic Polynomial

variable {z₀ : ℂ}

/-- A germ analytic and nonzero at `z₀`. -/
def ANZ (y : M z₀) : Prop :=
  ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, f z₀ ≠ 0 ∧ y = mk z₀ f hf.meromorphicAt

theorem ANZ.mul {a b : M z₀} (ha : ANZ a) (hb : ANZ b) : ANZ (a * b) := by
  obtain ⟨f, hf, hf0, rfl⟩ := ha
  obtain ⟨g, hg, hg0, rfl⟩ := hb
  exact ⟨f * g, hf.mul hg, mul_ne_zero hf0 hg0, rfl⟩

theorem ANZ.inv {a : M z₀} (ha : ANZ a) : ANZ a⁻¹ := by
  obtain ⟨f, hf, hf0, rfl⟩ := ha
  exact ⟨f⁻¹, hf.inv hf0, inv_ne_zero hf0, mk_inv z₀ hf hf0⟩

theorem ANZ.ne_zero {a : M z₀} (ha : ANZ a) : a ≠ 0 := by
  obtain ⟨f, hf, hf0, rfl⟩ := ha
  exact mk_ne_zero z₀ hf hf0

theorem ANZ.one : ANZ (1 : M z₀) := ⟨fun _ => 1, analyticAt_const, one_ne_zero, rfl⟩

theorem ANZ.npow {a : M z₀} (ha : ANZ a) : ∀ m : ℕ, ANZ (a ^ m)
  | 0 => by simpa using ANZ.one
  | m + 1 => by rw [pow_succ]; exact (ha.npow m).mul ha

theorem ANZ.zpow {a : M z₀} (ha : ANZ a) : ∀ z : ℤ, ANZ (a ^ z)
  | (m : ℕ) => by simpa using ha.npow m
  | .negSucc m => by rw [zpow_negSucc]; exact (ha.npow _).inv

theorem ANZ.cc {γ : ℂ} (hγ : γ ≠ 0) : ANZ (algebraMap ℂ (M z₀) γ) :=
  ⟨fun _ => γ, analyticAt_const, hγ, rfl⟩

/-- `cS`'s log domain is analytic and nonzero. -/
theorem ANZ.of_Pc {r : ℝ} {y : M (r : ℂ)} (hy : y ∈ Pc r) : ANZ y := by
  obtain ⟨_, ⟨f, hf, u, hu, hfu, rfl⟩, rfl⟩ := hy
  rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩]
  exact ⟨_, hf.cexp, Complex.exp_ne_zero _, rfl⟩

theorem analyticAt_eval (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => P.eval w) z :=
  (Polynomial.differentiable P).analyticAt z

/-- A polynomial in `X` is its evaluation germ. -/
theorem eval₂_X_germ (P : ℂ[X]) :
    P.eval₂ (algebraMap ℂ (M z₀)) (X z₀) = mk z₀ (fun w => P.eval w) (analyticAt_eval P z₀).meromorphicAt := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, hp, hq, mk_add]; simp only [eval_add]; rfl
  | monomial n a =>
    rw [eval₂_monomial, Risch.Analytic.X, mk_pow]
    show algebraMap ℂ (M z₀) a * _ = _
    simp only [eval_monomial]
    rfl

/-- A realization of level 0 sends a polynomial to its evaluation germ (after `κ`). -/
theorem ofP_realize {K₀ : Type} [Field K₀] [DecidableEq K₀] (κ : K₀ →+* ℂ)
    (ψ : Frac K₀ →+* M z₀) (hc : ∀ c, ψ (Frac.C c) = algebraMap ℂ (M z₀) (κ c))
    (hx : ψ Frac.X = Risch.Analytic.X z₀) (p : Poly K₀) :
    ψ (Frac.ofP p) = mk z₀ (fun w => ((CPolynomial.toPoly p).map κ).eval w)
      (analyticAt_eval _ z₀).meromorphicAt := by
  rw [ofP_eq_ofPH, ← eval₂_X_germ, eval₂_map]
  show (ψ.comp (Polynomial.eval₂RingHom Frac.C Frac.X)) _ =
    (Polynomial.eval₂RingHom ((algebraMap ℂ (M z₀)).comp κ) (Risch.Analytic.X z₀)) _
  congr 1
  apply Polynomial.ringHom_ext
  · intro c; simp [hc]
  · simp [hx]

/-- **A level-0 element with an analytic nonzero realization** has numerator and denominator
nonzero at `z₀` (after `κ`). -/
theorem num_den_ne_zero {K₀ : Type} [Field K₀] [DecidableEq K₀] (κ : K₀ →+* ℂ)
    (ψ : Frac K₀ →+* M z₀) (hc : ∀ c, ψ (Frac.C c) = algebraMap ℂ (M z₀) (κ c)) (hx : ψ Frac.X = Risch.Analytic.X z₀)
    (R : Frac K₀) (hR : ANZ (ψ R)) :
    ((CPolynomial.toPoly R.1.num).map κ).eval z₀ ≠ 0 ∧ ((CPolynomial.toPoly R.1.den).map κ).eval z₀ ≠ 0 := by
  have hof := ofP_realize κ ψ hc hx
  set Pn := (CPolynomial.toPoly R.1.num).map κ
  set Pd := (CPolynomial.toPoly R.1.den).map κ
  have hco : IsCoprime Pn Pd :=
    (Risch.Poly.isCoprime_of_gcdMonic_eq_one R.2.2).map (Polynomial.mapRingHom κ)
  have hboth : ¬ (Pn.eval z₀ = 0 ∧ Pd.eval z₀ = 0) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, v, huv⟩ := hco
    have := congrArg (Polynomial.eval z₀) huv
    simp [h1, h2] at this
  have hRe : ψ R = mk z₀ (fun w => Pn.eval w) (analyticAt_eval _ z₀).meromorphicAt *
      (mk z₀ (fun w => Pd.eval w) (analyticAt_eval _ z₀).meromorphicAt)⁻¹ := by
    conv_lhs => rw [Frac.eq_num_div_den R]
    rw [map_div₀, hof, hof, div_eq_mul_inv]
  obtain ⟨f, hf, hf0, hfe⟩ := hR
  by_cases hd : Pd.eval z₀ = 0
  · exfalso
    have hn : Pn.eval z₀ ≠ 0 := fun h => hboth ⟨h, hd⟩
    have h2 : (ψ R)⁻¹ = mk z₀ (fun w => Pd.eval w / Pn.eval w)
        ((analyticAt_eval _ z₀).div (analyticAt_eval _ z₀) hn).meromorphicAt := by
      rw [hRe, mul_inv, inv_inv, mk_inv z₀ (analyticAt_eval _ z₀) hn, mk_mul]
      congr 1; ext w; simp [div_eq_mul_inv, mul_comm]
    rw [hfe, mk_inv z₀ hf hf0, mk_eq_mk] at h2
    have := eq_of_punctured z₀ (hf.inv hf0).continuousAt
      ((analyticAt_eval _ z₀).div (analyticAt_eval _ z₀) hn).continuousAt h2
    simp [hd] at this
    exact hf0 this
  · refine ⟨fun hn => ?_, hd⟩
    rw [mk_inv z₀ (analyticAt_eval _ z₀) hd, mk_mul, hfe, mk_eq_mk] at hRe
    have := eq_of_punctured z₀ hf.continuousAt
      ((analyticAt_eval _ z₀).mul ((analyticAt_eval _ z₀).inv hd)).continuousAt hRe
    simp [hn] at this
    exact hf0 this

end Ana

/-! ## Descent of the monomial shape to `K₀` -/

section Descent

open Polynomial

local notation "tp" => CPolynomial.toPoly

variable {A B : Type} [Field A] [DecidableEq A] [CharZero A] [Field B] [DecidableEq B] [CharZero B]

theorem map_eq_C_mul_X_pow {ψ : A →+* B} {p : A[X]} {a : B} {m : ℕ} (h : p.map ψ = C a * X ^ m) :
    p = C (p.coeff m) * X ^ m ∧ ψ (p.coeff m) = a := by
  have hc : ψ (p.coeff m) = a := by
    have := congrArg (fun q => q.coeff m) h
    simpa [Polynomial.coeff_map] using this
  refine ⟨Polynomial.map_injective ψ ψ.injective ?_, hc⟩
  rw [h, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hc]

/-- A fraction whose image is `C a · X^k` is `C a₀ · X^k` with `ψ a₀ = a`. -/
theorem frac_desc {ψ : A →+* B} (f : Frac A) {a : B} (ha : a ≠ 0) {k : ℤ}
    (h : Frac.mapF ψ f = Frac.C a * Frac.X ^ k) : ∃ a₀, f = Frac.C a₀ * Frac.X ^ k ∧ ψ a₀ = a := by
  have hrf : algebraMap B[X] (RatFunc B) (tp (Frac.mapF ψ f).1.num) /
      algebraMap B[X] (RatFunc B) (tp (Frac.mapF ψ f).1.den) = RatFunc.C a * RatFunc.X ^ k := by
    change Frac.toRF (Frac.mapF ψ f) = _
    rw [h, ← Frac.toRFHom_apply, map_mul, map_zpow₀, Frac.toRFHom_apply, Frac.toRFHom_apply,
      Frac.toRF_C, Frac.toRF_X]
  have hdm : (tp (Frac.mapF ψ f).1.den).Monic := monic_of_bool (Frac.mapF ψ f).2.1
  have hco := Risch.Poly.isCoprime_of_gcdMonic_eq_one (Frac.mapF ψ f).2.2
  obtain ⟨hpos, hneg⟩ := num_den_of_eq hdm hco ha hrf
  rw [BC.frac_mapF_num, BC.frac_mapF_den, polyMapF_toPoly, polyMapF_toPoly] at hpos hneg
  have hrep : f = Frac.ofP f.1.num / Frac.ofP f.1.den := Frac.eq_num_div_den f
  rw [ofP_eq_ofPH, ofP_eq_ofPH] at hrep
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨hd, hn⟩ := hpos hk
    obtain ⟨hn₀, hc⟩ := map_eq_C_mul_X_pow hn
    have hd₀ : tp f.1.den = 1 := Polynomial.map_injective ψ ψ.injective (by rw [hd, Polynomial.map_one])
    generalize (tp f.1.num).coeff k.toNat = c at hn₀ hc
    refine ⟨c, ?_, hc⟩
    conv_lhs => rw [hrep, hd₀, hn₀]
    simp only [ofPH, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_one, div_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · obtain ⟨hn, hd⟩ := hneg hk
    obtain ⟨hn₀, hc⟩ := map_eq_C_mul_X_pow (ψ := ψ) (p := tp f.1.num) (m := 0) (by rw [hn, pow_zero, mul_one])
    obtain ⟨hd₀, hdc'⟩ := map_eq_C_mul_X_pow (ψ := ψ) (p := tp f.1.den) (m := (-k).toNat) (a := 1)
      (by rw [hd, map_one, one_mul])
    have hdc : (tp f.1.den).coeff (-k).toNat = 1 := ψ.injective (by rw [hdc', map_one])
    rw [hdc, map_one, one_mul] at hd₀
    generalize (tp f.1.num).coeff 0 = c at hn₀ hc
    refine ⟨c, ?_, hc⟩
    conv_lhs => rw [hrep, hd₀, hn₀]
    simp only [ofPH, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      pow_zero, mul_one]
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

end Descent

section DescentL

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] {φ : K₀ →+* K}

/-- **The monomial shape descends along `TLift`.** -/
theorem monL_descent : ∀ {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n}, TLift φ T₀ T →
    ∀ {v₀ : LvlK K₀ n}, MonL T (LvlK.mapRH φ n v₀) → MonL T₀ v₀
  | _, _, _, .base, v₀, h => fun h0 => h (by rw [h0, map_zero])
  | n + 1, _, _, .log (T₀ := T₀) (T := T) hu₀ hu k hT hk, v₀, h => by
    obtain ⟨A, k', hA, he, h3⟩ := monL_snoc h
    have hk' : k' = 0 := by
      by_contra hne
      exact not_isExpAt_log _ _ _ (h3 hne)
    subst hk'
    obtain ⟨a₀, rfl, ha⟩ := frac_desc (ψ := LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from v₀)
      hA.ne_zero he
    rw [← ha] at hA
    show ∃ A, MonL T₀ A ∧ _ = LvlK.up A
    exact ⟨a₀, monL_descent hT hA, by rw [zpow_zero, mul_one]; rfl⟩
  | n + 1, _, _, .exp (T₀ := T₀) (T := T) c hT hb, v₀, h => by
    obtain ⟨A, k', hA, he, -⟩ := monL_snoc h
    obtain ⟨a₀, rfl, ha⟩ := frac_desc (ψ := LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from v₀) hA.ne_zero he
    rw [← ha] at hA
    show ∃ A, ∃ k : ℤ, MonL T₀ A ∧ _ = LvlK.up A * LvlK.t n ^ k
    exact ⟨a₀, k', monL_descent hT hA, rfl⟩

theorem monL_descent_cst {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (hT : TLift φ T₀ T)
    {v₀ : LvlK K₀ n} {c : K} (h : MonL T (LvlK.cst n c * LvlK.mapRH φ n v₀)) : MonL T₀ v₀ := by
  have hc : c ≠ 0 := fun h0 => h.ne_zero (by rw [h0, map_zero, zero_mul])
  refine monL_descent hT ?_
  have := monL_mul (monL_cst T (inv_ne_zero hc)) h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this

end DescentL

/-! ## The pieces of a log argument in class -/

section PiecesNV

open Risch.Analytic Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

theorem isExpAt_lift : ∀ {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n}, TLift φ T₀ T →
    ∀ {j : ℕ}, IsExpAt T₀ j → IsExpAt T j
  | _, _, _, .base, _, h => h
  | _, _, _, .log _ _ _ hT _, _, h => isExpAt_lift hT h
  | _, _, _, .exp _ hT _, _, h => by
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (isExpAt_lift hT h)

/-- A level-0 piece over `K` nonzero at `z₀`: the image of a `K₀`-polynomial whose `κ`-image does
not vanish there. -/
def NV (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (z₀ : ℂ) (a : Poly K) : Prop :=
  ∃ a₀ : Poly K₀, polyMapF φ a₀ = a ∧ ((tp a₀).map κ).eval z₀ ≠ 0

theorem eval_ne_zero_of_dvd {p q : ℂ[X]} (h : q ∣ p) (hp : p.eval z₀ ≠ 0) : q.eval z₀ ≠ 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [eval_mul] at hp
  exact left_ne_zero_of_mul hp

/-- **Argument (i)'s pieces**: in class, a log argument's pieces are `X` at exp levels or level-0
pieces nonzero at `z₀`, given its descended value is realized analytic and nonzero. -/
theorem pieces_NV (κ : K₀ →+* ℂ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hSP : ∀ y ∈ S.P, ANZ y) {s : StC K} (I : RI φ κ'' S e₀ s) {v : LvlK K s.n} (hv : MonL s.T v)
    {v₀ : LvlK K₀ s.n} {c : K} (hvc : v = LvlK.cst s.n c * LvlK.mapRH φ s.n v₀) (hA : ANZ (I.φ₀ v₀)) :
    ∀ x ∈ (decompLv s.n v).1, HiOK s.T x.1 ∨
      ∃ a : Poly K, x.1 = ⟨0, a⟩ ∧ NV φ κ z₀ a := by
  have hc : c ≠ 0 := fun h0 => hv.ne_zero (by rw [hvc, h0, map_zero, zero_mul])
  have h₀ := monL_descent_cst I.lift (hvc ▸ hv)
  obtain ⟨R₀, hR₀, k, hk, hve, hdec⟩ := monL_decomp h₀
  -- the level-0 part is realized analytic and nonzero
  have hprod : ANZ (I.φ₀ (radProdK k I.T₀.rad)) := by
    unfold radProdK
    rw [map_prod]
    refine Finset.prod_induction _ ANZ (fun a b => ANZ.mul) ANZ.one fun j _ => ?_
    by_cases hj : k j = 0
    · rw [hj, zpow_zero, map_one]; exact ANZ.one
    · rw [map_zpow₀]; exact (hSP _ (I.hexp j (hk j hj))).zpow _
  have hR : ANZ ((I.φ₀.comp (upZ s.n)) R₀) := by
    have : (I.φ₀.comp (upZ s.n)) R₀ = I.φ₀ v₀ * (I.φ₀ (radProdK k I.T₀.rad))⁻¹ := by
      rw [hve, map_mul, RingHom.comp_apply, mul_assoc, mul_inv_cancel₀ hprod.ne_zero, mul_one]
    rw [this]; exact hA.mul hprod.inv
  have hψc : ∀ c', (I.φ₀.comp (upZ s.n)) (Frac.C c') = algebraMap ℂ (M z₀) (κ c') := by
    intro c'
    show I.φ₀ (upZ s.n (LvlK.cst 0 c')) = _
    rw [← cst_eq_upZ, I.hc, hκ]
  have hψx : (I.φ₀.comp (upZ s.n)) Frac.X = Risch.Analytic.X z₀ := by
    show I.φ₀ (upZ s.n (LvlK.x 0)) = _
    rw [← x_eq_upZ, I.hx]
  obtain ⟨hn0, hd0⟩ := num_den_ne_zero κ _ hψc hψx R₀ hR
  obtain ⟨hlc, -, -, -⟩ := frac_decomp (show Frac K₀ from R₀) hR₀
  intro x hx
  rw [hvc, BC.decompLv_cst_mul s.n c hc, LvlK.mapRH_coe, BC.decompLv_mapF] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
  rcases hdec x₀ hx₀ with h | h
  · left
    rcases x₀ with ⟨⟨_ | j, a⟩, e⟩
    · exact h.elim
    · refine ⟨isExpAt_lift I.lift h.1, ?_⟩
      show tp (polyMapF (LvlK.mapF φ j) a) = Polynomial.X
      have h2 : tp (show Poly (LvlK K₀ j) from a) = Polynomial.X := h.2
      rw [← LvlK.mapRH_coe]
      erw [polyMapF_toPoly, h2, Polynomial.map_X]
  · right
    set f : Frac K₀ := R₀
    have hnum : f.1.num ≠ 0 := fun h0 => hlc (by rw [h0]; rfl)
    set Mn := CPolynomial.C f.1.num.leadingCoeff⁻¹ * f.1.num with hMn
    have hMp : tp Mn = Polynomial.C f.1.num.leadingCoeff⁻¹ * tp f.1.num := by
      rw [hMn, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
    have hMm : (tp Mn).Monic := by
      rw [hMp]; exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
        (by rw [← CPolynomial.leadingCoeff_toPoly]; exact inv_mul_cancel₀ hlc)
    have hM0 : Mn ≠ 0 := Risch.Poly.ne_zero_of_toPoly_ne_zero hMm.ne_zero
    have key : ∀ (a : Poly K₀) (P : Poly K₀), tp a ∣ tp P → ((tp P).map κ).eval z₀ ≠ 0 →
        NV φ κ z₀ (polyMapF φ a) := fun a P hd hP =>
      ⟨a, rfl, eval_ne_zero_of_dvd (Polynomial.map_dvd κ hd) hP⟩
    simp only [decompLv, List.mem_append, List.mem_map] at h
    rcases h with ⟨ae, hae, rfl⟩ | ⟨ae, hae, rfl⟩
    · refine ⟨_, rfl, key ae.1 f.1.num ?_ hn0⟩
      have hd := dvd_of_mem_sqfPieces hM0 hMm hae
      have he : tp f.1.num = Polynomial.C f.1.num.leadingCoeff * tp Mn := by
        rw [hMp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1, one_mul]
      exact hd.trans (Dvd.intro_left _ he.symm)
    · exact ⟨_, rfl, key ae.1 f.1.den
        (dvd_of_mem_sqfPieces f.1.den_ne_zero (monic_of_bool f.2.1) hae) hd0⟩

end PiecesNV

/-! ## `insertF` keeps a property closed under gcds and exact monic divisions -/

section InsClosed

open Polynomial

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F]

theorem gcd_facts (q p : Poly F) (h : (CPolynomial.gcdMonic q p).natDegree ≠ 0) :
    (tp (CPolynomial.gcdMonic q p)).Monic ∧ tp (CPolynomial.gcdMonic q p) ∣ tp q ∧
      tp (CPolynomial.gcdMonic q p) ∣ tp p := by
  have h' : (tp (CPolynomial.gcdMonic q p)).natDegree ≠ 0 := by
    simpa [CPolynomial.natDegree_toPoly] using h
  rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd] at h' ⊢
  have hg0 : EuclideanDomain.gcd (tp q) (tp p) ≠ 0 := fun h0 => h' (by rw [h0, normalize_zero, natDegree_zero])
  exact ⟨Polynomial.monic_normalize hg0, normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _),
    normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)⟩

/-- **`insertF` keeps `Q`** when `Q` is closed under nonconstant gcds and exact monic divisions (up
to constants); every output piece is nonconstant. -/
theorem insertF_closed' (Q : Poly F → Prop)
    (hg : ∀ a b, Q a → Q b → (CPolynomial.gcdMonic a b).natDegree ≠ 0 → Q (CPolynomial.gcdMonic a b))
    (hd : ∀ a g, Q a → Q g → (tp g).Monic → tp g ∣ tp a → Q (a / g) ∨ (a / g).natDegree = 0) :
    ∀ (B : List (Poly F × Bool)) (p : Poly F), (∀ e ∈ B, Q e.1 ∧ e.1.natDegree ≠ 0) →
      (Q p ∨ p.natDegree = 0) →
      (∀ e ∈ (insertF B p).1, Q e.1 ∧ e.1.natDegree ≠ 0) ∧
        (∀ x ∈ (insertF B p).2.1, Q x ∧ x.natDegree ≠ 0) ∧
        (∀ x ∈ (insertF B p).2.2, Q x ∧ x.natDegree ≠ 0)
  | [], p, _, hp => by
    unfold insertF
    split_ifs with h0
    · simp
    · refine ⟨fun e he => ?_, fun x hx => by simp at hx, fun x hx => ?_⟩
      · simp only [List.mem_singleton] at he; subst he; exact ⟨hp.resolve_right h0, h0⟩
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hp.resolve_right h0, h0⟩
  | (q, cv) :: B, p, hB, hp => by
    have hq := hB _ (List.mem_cons_self ..)
    have hB' : ∀ e ∈ B, Q e.1 ∧ e.1.natDegree ≠ 0 := fun e he => hB e (List.mem_cons_of_mem _ he)
    unfold insertF
    dsimp only
    by_cases h0 : p.natDegree = 0
    · rw [if_pos h0]; simpa using hB
    rw [if_neg h0]
    have hpQ := hp.resolve_right h0
    by_cases h1 : (CPolynomial.gcdMonic q p).natDegree = 0
    · rw [if_pos h1]
      obtain ⟨r1, r2, r3⟩ := insertF_closed' Q hg hd B p hB' hp
      refine ⟨?_, r2, r3⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hq
      · exact r1 e he
    rw [if_neg h1]
    obtain ⟨gm, gq, gp⟩ := gcd_facts q p h1
    have hgq := hg q p hq.1 hpQ h1
    obtain ⟨r1, r2, r3⟩ := insertF_closed' Q hg hd B (p / CPolynomial.gcdMonic q p) hB'
      (hd p _ hpQ hgq gm gp)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [List.cons_append, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact ⟨hgq, h1⟩
      · split_ifs at he with h2
        · simp at he
        · simp only [List.mem_singleton] at he; rw [he]
          exact ⟨(hd q _ hq.1 hgq gm gq).resolve_right h2, h2⟩
      · exact r1 e he
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · split_ifs at hx
        · simp only [List.mem_singleton] at hx; rw [hx]; exact ⟨hgq, h1⟩
        · simp at hx
      · exact r2 x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hgq, h1⟩
      · exact r3 x hx

end InsClosed

/-! ## The base in class: level-0 pieces nonzero at the point, `X` at exp levels -/

section BaseQ

open Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (z₀ : ℂ)

/-- A base piece in class (nonconstant): level 0 nonzero at `z₀`, or `X` at an exp level. -/
def PQ {n : ℕ} (T : TowerK K n) : (j : ℕ) → PolyLv K j → Prop
  | 0, a => NV φ κ z₀ (show Poly K from a) ∧ (show Poly K from a).natDegree ≠ 0
  | j + 1, a => (tp (show Poly (LvlK K j) from a) = Polynomial.X ∧ IsExpAt T j) ∧
      (show Poly (LvlK K j) from a).natDegree ≠ 0

variable {φ κ z₀}

theorem PQ.snoc {n : ℕ} {T : TowerK K n} (st : StepK K n) {j : ℕ} {a : PolyLv K j} (h : PQ φ κ z₀ T j a) :
    PQ φ κ z₀ (T.snoc st) j a := by
  cases j with
  | zero => exact h
  | succ j => exact ⟨⟨h.1.1, isExpAt_snoc st h.1.2⟩, h.2⟩

theorem nv_gcd {a b : Poly K} (ha : NV φ κ z₀ a) (hb : NV φ κ z₀ b) :
    NV φ κ z₀ (CPolynomial.gcdMonic a b) := by
  obtain ⟨a₀, rfl, ha₀⟩ := ha
  obtain ⟨b₀, rfl, -⟩ := hb
  refine ⟨CPolynomial.gcdMonic a₀ b₀, (BC.gcdMonic_polyMapF φ a₀ b₀).symm, ?_⟩
  refine eval_ne_zero_of_dvd (Polynomial.map_dvd κ ?_) ha₀
  rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
  exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)

theorem nv_div {a g : Poly K} (ha : NV φ κ z₀ a) (hg : NV φ κ z₀ g) (hm : (tp g).Monic)
    (hd : tp g ∣ tp a) : NV φ κ z₀ (a / g) := by
  obtain ⟨a₀, rfl, ha₀⟩ := ha
  obtain ⟨g₀, rfl, -⟩ := hg
  rw [polyMapF_toPoly] at hm
  rw [polyMapF_toPoly, polyMapF_toPoly] at hd
  have hm₀ : (tp g₀).Monic := by
    have := hm.leadingCoeff
    rw [Polynomial.leadingCoeff_map] at this
    exact φ.injective (by rw [this, map_one])
  have hd₀ : tp g₀ ∣ tp a₀ := (Polynomial.map_dvd_map φ φ.injective hm₀).mp hd
  refine ⟨a₀ / g₀, BC.polyMapF_div φ a₀ g₀, ?_⟩
  rw [Risch.Poly.toPoly_div']
  have he : tp a₀ = tp g₀ * (tp a₀ / tp g₀) := (EuclideanDomain.mul_div_cancel' hm₀.ne_zero hd₀).symm
  rw [he, Polynomial.map_mul, eval_mul] at ha₀
  exact right_ne_zero_of_mul ha₀

theorem insertLv_PQ {n : ℕ} (T : TowerK K n) (j : ℕ) (B : List (PolyLv K j × Bool)) (p : PolyLv K j)
    (hB : ∀ e ∈ B, PQ φ κ z₀ T j e.1) (hp : PQ φ κ z₀ T j p) :
    (∀ e ∈ (insertLv j B p).1, PQ φ κ z₀ T j e.1) ∧ (∀ x ∈ (insertLv j B p).2.1, PQ φ κ z₀ T j x) ∧
      (∀ x ∈ (insertLv j B p).2.2, PQ φ κ z₀ T j x) := by
  cases j with
  | zero =>
    obtain ⟨g1, g2, g3⟩ := insertF_closed' (F := K) (NV φ κ z₀)
      (fun a b ha hb _ => nv_gcd ha hb) (fun a g ha hg hm hd => Or.inl (nv_div ha hg hm hd))
      B p (fun e he => hB e he) (Or.inl hp.1)
    exact ⟨g1, g2, g3⟩
  | succ j =>
    have hE := hp.1.2
    obtain ⟨g1, g2, g3⟩ := insertF_closed' (F := LvlK K j) (fun a => tp a = Polynomial.X)
      (fun a b ha hb _ => by
        rw [CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, ha, hb, EuclideanDomain.gcd_self,
          normalize_eq_self_iff_monic X_ne_zero |>.mpr monic_X])
      (fun a g ha hg _ _ => Or.inr (by
        have : (tp (a / g)).natDegree = 0 := by
          rw [Risch.Poly.toPoly_div', ha, hg, EuclideanDomain.div_self X_ne_zero, natDegree_one]
        simpa [CPolynomial.natDegree_toPoly] using this))
      B p (fun e he => ⟨(hB e he).1.1, (hB e he).2⟩) (Or.inl hp.1.1)
    exact ⟨fun e he => ⟨⟨(g1 e he).1, hE⟩, (g1 e he).2⟩, fun x hx => ⟨⟨(g2 x hx).1, hE⟩, (g2 x hx).2⟩,
      fun x hx => ⟨⟨(g3 x hx).1, hE⟩, (g3 x hx).2⟩⟩

end BaseQ

/-! ## `WitOK` for a level-0 piece nonzero at the point -/

section WitNV

open Risch.Analytic Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

theorem pv_zero_upZ (a : Poly K) : ∀ n, pv n (⟨0, a⟩ : Piece K) = upZ n (Frac.ofP a)
  | 0 => pv_self_zero a
  | n + 1 => by rw [pv_up _ (Nat.zero_le n), pv_zero_upZ a n]; rfl

theorem mapRH_upZ (R : LvlK K₀ 0) : ∀ n, LvlK.mapRH φ n (upZ n R) = upZ n (LvlK.mapRH φ 0 R)
  | 0 => rfl
  | n + 1 => by rw [upZ_succ, mapRH_up, mapRH_upZ R n]; rfl

theorem eval₂_mem_adjoin {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Set L} (hx : x ∈ T)
    (P : ℂ[X]) : P.eval₂ (algebraMap ℂ L) x ∈ IntermediateField.adjoin ℂ T := by
  induction P using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact mul_mem (IntermediateField.algebraMap_mem _ a)
      (pow_mem (IntermediateField.subset_adjoin _ _ hx) _)

/-- **Argument (i)'s conclusion for a level-0 piece nonzero at `z₀`.** -/
theorem witOK_of_NV (κ : K₀ →+* ℂ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) {a : Poly K}
    (ha : NV φ κ z₀ a) : WitOK φ κ'' S e₀ (pieceLW 0 a) := by
  obtain ⟨a₀, rfl, ha₀⟩ := ha
  intro s I _
  refine ⟨upZ s.n (Frac.ofP a₀), 1, ?_, ?_⟩
  · change pv s.n ⟨0, polyMapF φ a₀⟩ = _
    rw [pv_zero_upZ, map_one, one_mul]
    erw [mapRH_upZ]
    congr 1
    exact (frac_mapF_ofP φ a₀).symm
  have hψc : ∀ c', (I.φ₀.comp (upZ s.n)) (Frac.C c') = algebraMap ℂ (M z₀) (κ c') := by
    intro c'
    show I.φ₀ (upZ s.n (LvlK.cst 0 c')) = _
    rw [← cst_eq_upZ, I.hc, hκ]
  have hψx : (I.φ₀.comp (upZ s.n)) Frac.X = Risch.Analytic.X z₀ := by
    show I.φ₀ (upZ s.n (LvlK.x 0)) = _
    rw [← x_eq_upZ, I.hx]
  have hr : I.φ₀ (upZ s.n (Frac.ofP a₀)) = mk z₀ (fun w => ((tp a₀).map κ).eval w)
      (analyticAt_eval _ z₀).meromorphicAt := ofP_realize κ _ hψc hψx a₀
  set P := (tp a₀).map κ
  refine ⟨?_, ?_⟩
  · rw [hr, ← eval₂_X_germ]
    exact eval₂_mem_adjoin (Set.mem_insert _ _) P
  · rw [I.hD, hr, deriv_mk]
    have hd : deriv (fun w => P.eval w) = fun w => P.derivative.eval w := by
      ext w; exact Polynomial.deriv P
    have hfa : AnalyticAt ℂ (fun w => P.derivative.eval w / P.eval w) z₀ :=
      (analyticAt_eval _ z₀).div (analyticAt_eval _ z₀) ha₀
    obtain ⟨y, hy⟩ := exists_primitive_germ z₀ hfa
    refine ⟨y, ?_⟩
    rw [hy, div_eq_mul_inv, mk_inv z₀ (analyticAt_eval _ z₀) ha₀, mk_mul, mk_eq_mk]
    simp only [hd]
    exact Filter.Eventually.of_forall fun w => by simp [div_eq_mul_inv]

end WitNV

/-! ## The monomial shape along the walk -/

section ShapeWalk

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}

/-- A visited value's monomial shape by its class (`x`-dependent positions). -/
def VSh (e : ExprK K) {n : ℕ} (T : TowerK K n) (v : LvlK K n) : Prop :=
  ((sfShape e).1 = .P → ∃ R, v = upZ n R) ∧ ((sfShape e).1 = .F → v = 0 ∨ MonL T v)

/-- **The shape invariant**: the tower's radicals are monomials, and every `x`-dependent visited
value has its class's shape. -/
def ShOK (sub : List (ExprK K)) (s : StC K) : Prop :=
  TMon s.T ∧ ∀ pv ∈ s.val, xFreeE (sub.getD pv.1 .x) = false → VSh (sub.getD pv.1 .x) s.T pv.2

theorem VSh.up {e : ExprK K} {n : ℕ} {T : TowerK K n} {v : LvlK K n} (st : StepK K n)
    (h : VSh e T v) : VSh e (T.snoc st) (LvlK.up v) := by
  refine ⟨fun hP => ?_, fun hF => ?_⟩
  · obtain ⟨R, rfl⟩ := h.1 hP; exact ⟨R, rfl⟩
  · rcases h.2 hF with h0 | hm
    · left; rw [h0, map_zero]
    · exact Or.inr (monL_up st hm)

theorem ShOK.init (sub : List (ExprK K)) : ShOK sub StC.init :=
  ⟨TMon.base, fun pv h => by cases h⟩

theorem ShOK.set {sub : List (ExprK K)} {s : StC K} (h : ShOK sub s) {p : ℕ} {v : LvlK K s.n}
    (hv : xFreeE (sub.getD p .x) = false → VSh (sub.getD p .x) s.T v) : ShOK sub (s.set p v) := by
  refine ⟨h.1, fun pv hpv => ?_⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2 pv hpv
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem ShOK.push {sub : List (ExprK K)} {s : StC K} (h : ShOK sub s) {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hT : TMon (s.T.snoc st))
    (hv : xFreeE (sub.getD p .x) = false → VSh (sub.getD p .x) (s.T.snoc st) (f (LvlK.t s.n))) :
    ShOK sub (s.push st p hh f) := by
  refine ⟨hT, fun pv hpv => ?_⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact fun hx => (h.2 pv' hpv' hx).up st
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem ShOK.pushW {sub : List (ExprK K)} {s : StC K} (h : ShOK sub s) {st : StepK K s.n} {hh : K}
    (hT : TMon (s.T.snoc st)) : ShOK sub (s.pushW st hh) := by
  refine ⟨hT, fun pv hpv => ?_⟩
  obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
  exact fun hx => (h.2 pv' hpv' hx).up st

theorem sfShape_C_xfree : ∀ e : ExprK K, (sfShape e).1 = .C → xFreeE e = true := by
  intro e
  induction e with
  | x => simp [sfShape]
  | cst c => simp [xFreeE]
  | add a b iha ihb =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp only [sfShape, hx, Bool.false_eq_true, if_false] at h; split_ifs at h
  | mul a b iha ihb =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp only [sfShape, hx, Bool.false_eq_true, if_false] at h; split_ifs at h
  | neg a ih =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp only [sfShape, hx, Bool.false_eq_true, if_false] at h
    exact absurd (ih h) (by simpa [xFreeE] using hx)
  | inv a ih =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp only [sfShape, hx, Bool.false_eq_true, if_false] at h
    split_ifs at h with h1 h2 h3
    exact absurd (ih h3) (by simpa [xFreeE] using hx)
  | zpow a z ih =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp only [sfShape, hx, Bool.false_eq_true, if_false] at h
    split_ifs at h with h1 h2 h3
    exact absurd (ih h3) (by simpa [xFreeE] using hx)
  | exp a ih =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp [sfShape, hx] at h
  | log a ih =>
    intro h; by_contra hx; simp only [Bool.not_eq_true] at hx
    simp [sfShape, hx] at h

theorem StC.mem_of_get {s : StC K} {q : ℕ} {v : LvlK K s.n} (hg : s.get q = some v) :
    (q, v) ∈ s.val := by
  unfold StC.get at hg
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hq : pv.1 = q := by simpa using List.find?_some hpv
  rw [← hq]; exact List.mem_of_find?_eq_some hpv

/-- **A child's shape**, from the shape invariant and TB-S8a's (for `x`-free children). -/
theorem child_sh {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {s : StC K}
    (hS : SInv φ sub s) (h : ShOK sub s) {p : ℕ} {node c : ExprK K} (hn : sub[p]? = some node)
    (hc : c ∈ node.children) {v : LvlK K s.n} (hg : s.get (posOf sub c) = some v) :
    ((sfShape c).1 = .P → ∃ R, v = upZ s.n R) ∧
      ((sfShape c).1 = .P ∨ (sfShape c).1 = .F ∨ (sfShape c).1 = .C → v = 0 ∨ MonL s.T v) := by
  have hmem : c ∈ sub := by
    subst hsub
    exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc
  by_cases hx : xFreeE c = true
  · obtain ⟨k, rfl⟩ := (hS.child hsub hn hc hg).const hx
    refine ⟨fun _ => ⟨_, cst_eq_upZ s.n k⟩, fun _ => ?_⟩
    by_cases hk : k = 0
    · left; rw [hk, map_zero]
    · exact Or.inr (monL_cst s.T hk)
  simp only [Bool.not_eq_true] at hx
  have hV : VSh c s.T v := by
    have := h.2 _ (StC.mem_of_get hg)
    rw [getD_posOf hmem] at this
    exact this hx
  refine ⟨hV.1, fun hc' => ?_⟩
  rcases hc' with hP | hF | hC
  · obtain ⟨R, rfl⟩ := hV.1 hP
    by_cases hR : R = 0
    · left; rw [hR, map_zero]
    · exact Or.inr (monL_upZ s.T hR)
  · exact hV.2 hF
  · exact absurd (sfShape_C_xfree c hC) (by simp [hx])

theorem or_monL_mul {n : ℕ} {T : TowerK K n} {a b : LvlK K n} (ha : a = 0 ∨ MonL T a)
    (hb : b = 0 ∨ MonL T b) : a * b = 0 ∨ MonL T (a * b) := by
  rcases ha with rfl | ha
  · left; rw [zero_mul]
  rcases hb with rfl | hb
  · left; rw [mul_zero]
  exact Or.inr (monL_mul ha hb)

end ShapeWalk

section VisitSh

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}

/-- **One checker visit keeps the shape invariant**, given `sfIn`'s shapes and, for a witness
generator, a monomial piece. -/
theorem visit_ShOK {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) {σ : List K} {L : List (LedgerE K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hS : SInv φ sub s) (h : ShOK sub s) (hv : visitC σ L sub s p a = .ok s')
    (hxf : ∀ node, sub[p]? = some node → xFreeE node = true → AnnXF a)
    (hW : ∀ u hh, a = .genW u hh → MonL s.T (u.eval s.n)) : ShOK sub s' := by
  have cstm : ∀ k : K, LvlK.cst s.n k = 0 ∨ MonL s.T (LvlK.cst s.n k) := fun k => by
    by_cases hk : k = 0
    · left; rw [hk, map_zero]
    · exact Or.inr (monL_cst s.T hk)
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨h0, rfl⟩ := visitC_genW_step hv
    exact h.pushW (h.1.log h0 (hW u hh rfl))
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  have ch := fun {node c : ExprK K} (hn : sub[p]? = some node) (hc : c ∈ node.children)
    {v : LvlK K s.n} (hg : s.get (posOf sub c) = some v) => child_sh hsub hS h hn hc hg
  cases hV with
  | x hn =>
    refine h.set fun _ => ⟨fun _ => ⟨_, x_eq_upZ s.n⟩, fun hF => ?_⟩
    rw [getD_of_get hn] at hF; simp [sfShape] at hF
  | cst c hn => exact h.set fun hx => by rw [getD_of_get hn] at hx; simp [xFreeE] at hx
  | add b c vb vc hn hb hc =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    have hb' := ch hn (by simp [ExprK.children]) hb
    have hc' := ch hn (by simp [ExprK.children]) hc
    refine ⟨fun hP => ?_, fun hF => ?_⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hP
      split_ifs at hP with h1
      obtain ⟨R1, rfl⟩ := hb'.1 h1.1
      obtain ⟨R2, rfl⟩ := hc'.1 h1.2
      exact ⟨R1 + R2, (map_add _ _ _).symm⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hF
      split_ifs at hF
  | mul b c vb vc hn hb hc =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    have hb' := ch hn (by simp [ExprK.children]) hb
    have hc' := ch hn (by simp [ExprK.children]) hc
    refine ⟨fun hP => ?_, fun hF => ?_⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hP
      split_ifs at hP with h1
      obtain ⟨R1, rfl⟩ := hb'.1 h1.1
      obtain ⟨R2, rfl⟩ := hc'.1 h1.2
      exact ⟨R1 * R2, (map_mul _ _ _).symm⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hF
      split_ifs at hF with h1 h2
      exact or_monL_mul (hb'.2 h2.1) (hc'.2 h2.2)
  | neg b vb hn hb =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    have hb' := ch hn (by simp [ExprK.children]) hb
    have hs : sfShape (ExprK.neg b) = sfShape b := by simp [sfShape, hx]
    unfold VSh; rw [hs]
    refine ⟨fun hP => ?_, fun hF => ?_⟩
    · obtain ⟨R, rfl⟩ := hb'.1 hP; exact ⟨-R, (map_neg _ _).symm⟩
    · rcases hb'.2 (Or.inr (Or.inl hF)) with h0 | hm
      · left; rw [h0, neg_zero]
      · exact Or.inr (monL_neg hm)
  | inv b vb hn hb _ =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    have hb' := ch hn (by simp [ExprK.children]) hb
    refine ⟨fun hP => ?_, fun hF => ?_⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hP
      split_ifs at hP with h1
      obtain ⟨R, rfl⟩ := hb'.1 h1; exact ⟨R⁻¹, (map_inv₀ _ _).symm⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hF
      split_ifs at hF with h1 h2
      rcases hb'.2 (Or.inr (Or.inl h2)) with h0 | hm
      · left; rw [h0, inv_zero]
      · exact Or.inr (monL_inv hm)
  | zpow b z vb hn hb _ =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    have hb' := ch hn (by simp [ExprK.children]) hb
    refine ⟨fun hP => ?_, fun hF => ?_⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hP
      split_ifs at hP with h1
      obtain ⟨R, rfl⟩ := hb'.1 h1; exact ⟨R ^ z, (map_zpow₀ _ _ _).symm⟩
    · simp only [sfShape, hx, Bool.false_eq_true, if_false] at hF
      split_ifs at hF with h1 h2
      rcases hb'.2 (Or.inr (Or.inl h2)) with h0 | hm
      · by_cases hz : z = 0
        · exact Or.inr (by rw [hz, zpow_zero]; exact monL_one _)
        · left; rw [h0, zero_zpow z hz]
      · exact Or.inr (monL_zpow hm z)
  | genL b vb hv0 hh hn hb =>
    by_cases hx : xFreeE (ExprK.log b) = true
    · exact (hxf _ hn hx).elim
    simp only [Bool.not_eq_true] at hx
    have hsh := shape_log hx
    have hcb := hsh.2 (hsf _ (List.mem_of_getElem? hn))
    have hm := ((ch hn (by simp [ExprK.children]) hb).2 hcb).resolve_left hv0
    refine h.push (h.1.log hv0 hm) fun _ => ?_
    rw [getD_of_get hn]
    exact ⟨(fun hP => by rw [hsh.1] at hP; cases hP), (fun hF => by rw [hsh.1] at hF; cases hF)⟩
  | genE b vb d c q m hn hb hd _ _ =>
    by_cases hx : xFreeE (ExprK.exp b) = true
    · exact (hxf _ hn hx).elim
    simp only [Bool.not_eq_true] at hx
    have hsh := shape_exp hx
    refine h.push (h.1.exp _) fun _ => ?_
    rw [getD_of_get hn]
    refine ⟨(fun hP => by rw [hsh.1] at hP; cases hP), fun _ => ?_⟩
    rw [npowB_eq]
    refine or_monL_mul (Or.inr (monL_npow (monL_t _ _) d)) ?_
    rw [map_mul]
    refine or_monL_mul (Or.inr (monL_up _ (monL_radProd h.1 _))) ?_
    rcases cstm (combB σ L m) with h0 | hm
    · left; rw [h0, map_zero]
    · exact Or.inr (monL_up _ hm)
  | rwE b vb k m q hn hb _ _ _ =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    refine ⟨(fun hP => by rw [(shape_exp hx).1] at hP; cases hP), fun _ => ?_⟩
    exact or_monL_mul (Or.inr (monL_radProd h.1 _)) (cstm _)
  | rwL b vb N k m hn hb _ _ _ _ =>
    refine h.set fun hx => ?_
    rw [getD_of_get hn] at hx ⊢
    refine ⟨fun hP => ?_, fun hF => ?_⟩ <;> simp [sfShape, hx] at *

end VisitSh

/-! ## Argument (i) at a split -/

section SplitArg

open Risch.Analytic

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- **Argument (i)**: in class, at a split, the new base stays in class and every witness is a
level-0 piece with `WitOK` or `X` at an exp level (covered). -/
theorem split_arg (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {b : BSt K₀ K} (I : RI φ κ'' S e₀ b.s) (hS : SInv φ (e₀.mapC φ).subterms b.s)
    (hSh : ShOK (e₀.mapC φ).subterms b.s) (hB : ∀ e ∈ b.base, PQ φ κ z₀ b.s.T e.1.1 e.1.2)
    {p : ℕ} {c : ExprK K} {v : LvlK K b.s.n} (hn : (e₀.mapC φ).subterms[p]? = some (.log c))
    (hg : b.s.get (posOf (e₀.mapC φ).subterms c) = some v) (hv0 : v ≠ 0)
    (hsp : spanQS b.s.T.w (b.s.T.D v / v) = none) :
    (∀ e ∈ (splitIn b.base (decompLv b.s.n v).1).1, PQ φ κ z₀ b.s.T e.1.1 e.1.2) ∧
      (∀ u ∈ (splitIn b.base (decompLv b.s.n v).1).2,
        (∃ a, u = pieceLW 0 a ∧ NV φ κ z₀ a) ∨ CovX b.s.T u) ∧
      ∀ x ∈ (decompLv b.s.n v).1, PQ φ κ z₀ b.s.T x.1.1 x.1.2 := by
  have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hx : xFreeE (ExprK.log (b₀.mapC φ)) = false := by
    by_contra hx; simp only [Bool.not_eq_false] at hx
    exact xf_log_none rfl hS hn hg hsp _ hn hx
  have hcb := (shape_log hx).2 (hsf' _ (List.mem_of_getElem? hn))
  have hm := ((child_sh rfl hS hSh hn (by simp [ExprK.children]) hg).2 hcb).resolve_left hv0
  obtain ⟨hact, -, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hg
  rw [sfShape_mapC] at hcb
  obtain ⟨v₀, c', γ, hvc, hev⟩ := hact.Fv hcb
  have hdP : b₀.eval κ'' S (X z₀) ∈ S.P := (defined_of_mem hdef (List.mem_of_getElem? hn₀)).2
  have hAN := hSP _ hdP
  have hγ : γ ≠ 0 := fun h0 => hAN.ne_zero (by rw [hev, h0]; simp [cc])
  have hA : ANZ (I.φ₀ v₀) := by
    have : I.φ₀ v₀ = algebraMap ℂ (M z₀) γ⁻¹ * b₀.eval κ'' S (X z₀) := by
      rw [hev, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hγ, map_one, one_mul]
    rw [this]; exact (ANZ.cc (inv_ne_zero hγ)).mul hAN
  have hpc := pieces_NV κ hκ hSP I hm hvc hA
  have hspec := (decompLv_spec b.s.n v hv0).1
  have hpq : ∀ x ∈ (decompLv b.s.n v).1, PQ φ κ z₀ b.s.T x.1.1 x.1.2 := by
    intro x hx
    have hgood := (hspec x hx).2
    rcases hpc x hx with h1 | ⟨a, ha, hnv⟩
    · rcases x with ⟨⟨_ | j, a⟩, e⟩
      · exact h1.elim
      · have h2 : (tp (show Poly (LvlK K j) from a)).natDegree ≠ 0 := Nat.pos_iff_ne_zero.mp hgood.2.1
        exact ⟨⟨h1.2, h1.1⟩, by rwa [← CPolynomial.natDegree_toPoly] at h2⟩
    · rcases x with ⟨⟨j, a'⟩, e⟩
      simp only at ha
      cases ha
      have h2 : (tp (show Poly K from a)).natDegree ≠ 0 := Nat.pos_iff_ne_zero.mp hgood.2.1
      exact ⟨hnv, by rwa [← CPolynomial.natDegree_toPoly] at h2⟩
  obtain ⟨hB', wsP, hws, hwP⟩ := BC.splitIn_closed (PQ φ κ z₀ b.s.T) (insertLv_PQ b.s.T) _ _ hB hpq
  refine ⟨hB', fun u hu => ?_, hpq⟩
  rw [hws] at hu
  obtain ⟨⟨_ | j, a⟩, hpc', rfl⟩ := List.mem_map.mp hu
  · exact Or.inl ⟨a, rfl, (hwP _ hpc').1⟩
  · exact Or.inr ⟨j, a, rfl, (hwP _ hpc').1.1, (hwP _ hpc').1.2⟩

end SplitArg

/-! ## The walk predicate of argument (i) -/

section StepQ

open Risch.Analytic

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀} {κ : K₀ →+* ℂ}

theorem PQ.mono {n m : ℕ} {T : TowerK K n} {T' : TowerK K m} (hT : ∀ j, IsExpAt T j → IsExpAt T' j)
    {j : ℕ} {a : PolyLv K j} (h : PQ φ κ z₀ T j a) : PQ φ κ z₀ T' j a := by
  cases j with
  | zero => exact h
  | succ j => exact ⟨⟨h.1.1, hT j h.1.2⟩, h.2⟩

theorem visit_isExp {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (h : visitC σ L sub s p a = .ok s') {j : ℕ} (hj : IsExpAt s.T j) : IsExpAt s'.T j := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨_, rfl⟩ := visitC_genW_step h
    exact isExpAt_snoc _ hj
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha h
  cases hV <;> first | exact hj | exact isExpAt_snoc _ hj

theorem visit_genE_exp {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {d : ℕ} {c : List ℤ} {q : K} {m : List ℤ} (h : visitC σ L sub s p (.genE d c q m) = .ok s') :
    ∃ hn : s'.n = s.n + 1, IsExpAt s'.T s.n := by
  obtain ⟨-, hV⟩ := visitC_ok (fun u hh h' => by cases h') h
  cases hV
  exact ⟨rfl, Or.inl rfl⟩

/-- Argument (i)'s walk predicate: the shape invariant, the base in class, TB-S8a's base lift. -/
def QA (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (z₀ : ℂ) (e₀ : ExprK K₀) (b : BSt K₀ K) : Prop :=
  ShOK (e₀.mapC φ).subterms b.s ∧ (∀ e ∈ b.base, PQ φ κ z₀ b.s.T e.1.1 e.1.2) ∧ BL φ b

theorem apply_QA {cf : BCfg K₀ K} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K}
    {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true)
    (hS : SInv φ (e₀.mapC φ).subterms b.s) (hSh : ShOK (e₀.mapC φ).subterms b.s)
    (hB : ∀ e ∈ base, PQ φ κ z₀ b.s.T e.1.1 e.1.2)
    (h : b.apply cf (e₀.mapC φ).subterms sub0 p a L a0 gen ev epos base = .go b')
    (hxf : ∀ node, (e₀.mapC φ).subterms[p]? = some node → xFreeE node = true → AnnXF a)
    (hW : ∀ u hh, a = .genW u hh → MonL b.s.T (u.eval b.s.n)) :
    ShOK (e₀.mapC φ).subterms b'.s ∧ ∀ e ∈ b'.base, PQ φ κ z₀ b'.s.T e.1.1 e.1.2 := by
  have hv := (apply_fields h).1
  refine ⟨visit_ShOK rfl hsf' hS hSh hv hxf hW, fun e he => ?_⟩
  rw [apply_base h] at he
  exact (hB e he).mono fun j hj => visit_isExp hv hj

/-- The split's pushes keep the shape invariant and the exp levels. -/
theorem pushF_fold_sh {cf : BCfg K₀ K} {sub0 : List (ExprK K₀)} {p : ℕ} {rn : BRun K} :
    ∀ (ws : List (LW K)) (bb0 bb : BSt K₀ K),
      (∀ u ∈ ws, (∃ a, u = pieceLW 0 a) ∨ CovX bb0.s.T u) → ShOK (e₀.mapC φ).subterms bb0.s →
      ws.foldl (pushF cf (e₀.mapC φ).subterms sub0 p rn) (.go bb0) = .go bb →
      ShOK (e₀.mapC φ).subterms bb.s ∧ ∀ j, IsExpAt bb0.s.T j → IsExpAt bb.s.T j
  | [], bb0, bb, _, hSh, h => by cases h; exact ⟨hSh, fun _ h => h⟩
  | u :: ws, bb0, bb, hws, hSh, h => by
    rw [List.foldl_cons] at h
    cases hst : pushF cf (e₀.mapC φ).subterms sub0 p rn (.go bb0) u with
    | go bb1 =>
      rw [hst] at h
      have hSh1 : ShOK (e₀.mapC φ).subterms bb1.s := by
        have hst' := hst
        unfold pushF at hst'
        dsimp only at hst'
        split_ifs at hst' with h0
        · cases hst'; exact hSh
        split at hst'
        · cases hst'; exact hSh
        rename_i hsp
        split at hst'
        · rename_i s' hv
          cases hst'
          obtain ⟨h0', rfl⟩ := visitC_genW_step hv
          refine hSh.pushW (hSh.1.log h0' ?_)
          rcases hws u (List.mem_cons_self ..) with ⟨a, rfl⟩ | ⟨j, a, rfl, ha, hj⟩
          · change pv bb0.s.n ⟨0, a⟩ ≠ 0 at h0'
            change MonL bb0.s.T (pv bb0.s.n ⟨0, a⟩)
            erw [pv_zero_upZ] at h0' ⊢
            exact monL_upZ _ fun h00 => h0' (by rw [h00, map_zero])
          · exfalso
            have hin := cov_X bb0.s.T hj a ha
            rw [← InSp_iff] at hin
            change (spanQS bb0.s.T.w (bb0.s.T.D (pv bb0.s.n ⟨j + 1, a⟩) /
              pv bb0.s.n ⟨j + 1, a⟩)).isSome at hin
            unfold pv at hin
            rw [hsp] at hin
            cases hin
        · cases hst'
      obtain ⟨g1, g2⟩ := pushF_fold_sh ws bb1 bb
        (fun u' hu' => (hws u' (List.mem_cons_of_mem _ hu')).imp id (CovX.mono hst)) hSh1 h
      exact ⟨g1, fun j hj => g2 j (pushF_tower hst hj)⟩
    | _ =>
      rw [hst, pushF_fold_nongo cf _ _ p rn ws _ (fun bb h' => by cases h')] at h
      cases h

end StepQ

section StepQ2

open Risch.Analytic

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀} {κ : K₀ →+* ℂ}

theorem logRw_QA {cf : BCfg K₀ K} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true)
    (hn : (e₀.mapC φ).subterms[p]? = some (.log c)) (hS : SInv φ (e₀.mapC φ).subterms b.s)
    (hSh : ShOK (e₀.mapC φ).subterms b.s) (hB : ∀ e ∈ b.base, PQ φ κ z₀ b.s.T e.1.1 e.1.2)
    (h : bstep.logRw cf (e₀.mapC φ).subterms sub0 b p c = .go b') :
    ShOK (e₀.mapC φ).subterms b'.s ∧ ∀ e ∈ b'.base, PQ φ κ z₀ b'.s.T e.1.1 e.1.2 := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    exact apply_QA hsf' hS hSh hB h
      (xf_logRw rfl hS hn ‹b.s.get (posOf _ c) = some _› ‹spanQS _ (_ / _) = some _›
        ‹logConstAnn _ _ _ _ _ = Except.ok _›)
      (fun u hh ha => by
        obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
        rw [hrw] at ha
        cases ha)

/-- **Every builder step of a pass keeps argument (i)'s walk predicate** (in class, at a real point
where `S.P` is analytic and nonzero). -/
theorem bstep_QA (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hSP : ∀ y ∈ S.P, ANZ y) (hdef : e₀.Defined κ'' S (X z₀))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {rn : BRun K} {b b' : BSt K₀ K} {p : ℕ} (I : RI φ κ'' S e₀ b.s)
    (hS : SInv φ (e₀.mapC φ).subterms b.s) (hQ : QA φ κ z₀ e₀ b)
    (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b') : QA φ κ z₀ e₀ b' := by
  obtain ⟨hSh, hB, hBL⟩ := hQ
  have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  have hBL' := (Risch.TB.SF.bstep_go_sinv (φ := φ) rfl hsf' hcst hS hBL h).2
  suffices ShOK (e₀.mapC φ).subterms b'.s ∧ ∀ e ∈ b'.base, PQ φ κ z₀ b'.s.T e.1.1 e.1.2 from
    ⟨this.1, this.2, hBL'⟩
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact apply_QA hsf' hS hSh hB h (fun _ _ _ => trivial) (fun _ _ ha => nomatch ha)
    | exact logRw_QA hsf' ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)› hS hSh hB h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact apply_QA hsf' hS hSh hB h
        (fun nd hn hx => (xf_log_none rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)›
          ‹b.s.get (posOf _ _) = some _› ‹spanQS _ (_ / _) = none› nd hn hx).elim)
        (fun _ _ ha => nomatch ha)
    | exact apply_QA hsf' hS hSh hB h
        (xf_exp_some rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.exp _)› ‹b.s.get (posOf _ _) = some _›
          ‹spanQS _ (b.s.T.D _) = some _› _) (fun _ _ ha => nomatch ha)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       obtain ⟨g1, g2⟩ := apply_QA hsf' hS hSh hB hap
          (fun nd hn hx => (xf_exp_none rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.exp _)›
            ‹b.s.get (posOf _ _) = some _› ‹spanQS _ _ = none› nd hn hx).elim)
          (fun u hh ha => by
            rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha))
       refine ⟨g1, fun x hx => ?_⟩
       rcases List.mem_append.mp hx with hx | hx
       · exact g2 x hx
       · rw [List.mem_singleton] at hx
         subst hx
         have hv := (apply_fields hap).1
         refine ⟨⟨CPolynomial.X_toPoly, ?_⟩, ?_⟩
         · rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
             (rw [hm] at hv; exact (visit_genE_exp hv).2)
         show (CPolynomial.X : Poly (LvlK K b.s.n)).natDegree ≠ 0
         rw [CPolynomial.natDegree_toPoly, CPolynomial.X_toPoly, Polynomial.natDegree_X]
         exact one_ne_zero)
    | skip
  -- the single-piece split
  all_goals first
    | (obtain ⟨g1, -⟩ := split_arg hι κ hκ hSP hdef hsf I hS hSh hB
         ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)› ‹b.s.get (posOf _ _) = some _›
         (by assumption) ‹spanQS _ (_ / _) = none›
       exact apply_QA hsf' hS hSh g1 h
          (fun nd hn hx => (xf_log_none rfl hS ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)›
            ‹b.s.get (posOf _ _) = some _› ‹spanQS _ (_ / _) = none› nd hn hx).elim)
          (fun _ _ ha => nomatch ha))
    | skip
  -- the split's pushes, then the rewrite
  all_goals
    have hn := ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)›
    have hg := ‹b.s.get (posOf _ _) = some _›
    obtain ⟨g1, g2, -⟩ := split_arg hι κ hκ hSP hdef hsf I hS hSh hB hn hg (by assumption)
      ‹spanQS _ (_ / _) = none›
    obtain ⟨v₀, k, hk, hvk⟩ := log_arg_F (φ := φ) rfl hsf' hS hn hg ‹spanQS _ (_ / _) = none›
      (by assumption)
    obtain ⟨-, wsP, hws, gl⟩ := split_lifts hBL (by assumption) hk hvk
    have hfold' : List.foldl (pushF cf _ _ p rn) _ _ = _ := hfold
    obtain ⟨f1, f2⟩ := pushF_fold_sh _ _ _
      (by exact fun u hu => (g2 u hu).imp (fun ⟨a, ha, _⟩ => ⟨a, ha⟩) id) (by exact hSh) hfold'
    rw [hws] at hfold'
    obtain ⟨s1, s2, -⟩ := pushF_fold_sinv rfl hsf' hcst b.s.n _ _ _
      (fun u hu => by
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hu
        exact ⟨pc.1, pc.2, rfl, (gl pc hpc).1, (gl pc hpc).2⟩) (by exact le_rfl) (by exact hS) hfold'
    refine logRw_QA hsf' hn s1 f1 (fun e he => ?_) h
    rw [s2] at he
    exact (g1 e he).mono f2

end StepQ2

section WalkA

open Risch.Analytic

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- **L3 with argument (i) discharged**: in class, at a point where `S.P` is analytic and nonzero,
pass 1 (no tower rescale) is realized up to its last `go` state, from any initial state of a pass. -/
theorem walk_riA (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) (ps : List ℕ)
    (b : BSt K₀ K) (hs : b.s = StC.init) (hb : b.base = []) :
    Nonempty (RI φ κ'' S e₀ (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s) := by
  have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
  obtain ⟨b0, a0, L0, ep0, ie0, gp0, ev0, m00, bs0⟩ := b
  simp only at hs hb
  subst hs hb
  obtain ⟨I⟩ := RI.init (φ := φ) (S := S) (e₀ := e₀) hκ'
  exact walk_ri hι hκ' hdef hsf hcst hscale hlc (QA φ κ z₀ e₀)
    (fun b b' p I hS hQ h => bstep_QA hι hκ hSP hdef hsf hcst I hS hQ h)
    (fun b I hS hQ p c v hn hg h0 hsp u hu =>
      ((split_arg hι κ hκ hSP hdef hsf I hS hQ.1 hQ.2.1 hn hg h0 hsp).2.1 u hu).imp
        (fun ⟨a, ha, hnv⟩ => ha ▸ witOK_of_NV κ hκ hnv) id)
    ps _ I ⟨⟨_, TLift.base⟩, fun pv h => by cases h⟩ (fun e he => by cases he) IsRegularTowerK.base
    ⟨ShOK.init _, ⟨fun e he => by simp at he, fun e he => by simp at he⟩⟩

end WalkA

end Risch.TB.AI
