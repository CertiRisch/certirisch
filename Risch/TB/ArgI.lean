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
  | ⟨0, _⟩ => True
  | ⟨j + 1, a⟩ => IsExpAt T j ∧ tp (show Poly (LvlK K j) from a) = Polynomial.X

theorem HiOK.snoc {n : ℕ} {T : TowerK K n} (st : StepK K n) {pc : Piece K} (h : HiOK T pc) :
    HiOK (T.snoc st) pc := by
  rcases pc with ⟨_ | j, a⟩
  · trivial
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

end Risch.TB.AI
