import Risch.TB.Builder
import Risch.TB.Walk
import Risch.AlgC.F2.Factor

/-!
# ADR 0055, stage 2a: L6 (the coprime squarefree base of the log arguments)

The facts behind the split (`decompLv`, `splitIn`, `insertF`), proved so that stage 2b's L2 (purity
over the coprime base) can reuse them:

* **Evaluation.** A piece at level `j` evaluates at every level `n ≥ j` through a ring hom of its
  value at level `j` (`pieceLW_eval`); witnesses whose generator indices are below `n` lift along
  `LvlK.up` (`LW.eval_up`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Linear CompPoly

section Eval

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Every generator index of a witness is below `n`. -/
def LW.TLt (n : ℕ) : LW K → Prop
  | .x => True
  | .t i => i < n
  | .cst _ => True
  | .add a b => a.TLt n ∧ b.TLt n
  | .mul a b => a.TLt n ∧ b.TLt n
  | .inv a => a.TLt n

theorem LW.TLt.mono {n m : ℕ} (h : n ≤ m) {u : LW K} (hu : u.TLt n) : u.TLt m := by
  induction u with
  | x => trivial
  | t i => exact lt_of_lt_of_le (show i < n from hu) h
  | cst _ => trivial
  | add a b iha ihb => exact ⟨iha hu.1, ihb hu.2⟩
  | mul a b iha ihb => exact ⟨iha hu.1, ihb hu.2⟩
  | inv a iha => exact iha hu

theorem LvlK.genAt_succ {n i : ℕ} (hi : i < n) :
    LvlK.genAt (K := K) (n + 1) i = LvlK.up (LvlK.genAt n i) := by
  unfold LvlK.genAt
  rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
  have : (⟨i + 1, by omega⟩ : Fin (n + 1 + 1)) = Fin.castSucc ⟨i + 1, by omega⟩ := rfl
  rw [this]
  simp only [LvlK.gens, Fin.lastCases_castSucc]

theorem LvlK.genAt_self (n : ℕ) : LvlK.genAt (K := K) (n + 1) n = LvlK.t n := by
  unfold LvlK.genAt
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  have : (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) := rfl
  rw [this]
  simp only [LvlK.gens, Fin.lastCases_last]

/-- A witness whose generator indices are below `n` lifts along `LvlK.up`. -/
theorem LW.eval_up {n : ℕ} (u : LW K) (hu : u.TLt n) :
    u.eval (n + 1) = LvlK.up (u.eval n) := by
  induction u with
  | x => rfl
  | t i => exact LvlK.genAt_succ hu
  | cst c => rfl
  | add a b iha ihb => simp only [LW.eval, iha hu.1, ihb hu.2, map_add]
  | mul a b iha ihb => simp only [LW.eval, iha hu.1, ihb hu.2, map_mul]
  | inv a iha => simp only [LW.eval, iha hu, map_inv₀]

theorem LW.pow_eval (n : ℕ) (v : LW K) (i : ℕ) : (v.pow i).eval n = v.eval n ^ i := by
  unfold LW.pow
  induction i with
  | zero => simp [LW.eval]
  | succ i ih => simp only [List.replicate_succ, List.foldr_cons, LW.eval, ih, pow_succ, mul_comm]

theorem LW.pow_TLt {n : ℕ} {v : LW K} (hv : v.TLt n) (i : ℕ) : (v.pow i).TLt n := by
  unfold LW.pow
  induction i with
  | zero => trivial
  | succ i ih => exact ⟨hv, ih⟩

theorem LW.ofPolyWith_TLt {R : Type} [Zero R] {n : ℕ} {f : R → LW K} {v : LW K}
    (hf : ∀ c, (f c).TLt n) (hv : v.TLt n) (p : Poly R) : (LW.ofPolyWith f v p).TLt n := by
  unfold LW.ofPolyWith
  induction List.range (p.natDegree + 1) with
  | nil => trivial
  | cons i l ih => exact ⟨⟨hf _, LW.pow_TLt hv i⟩, ih⟩

theorem LW.ofPolyWith_eval {R : Type} [CommRing R] [IsDomain R] [BEq R] [LawfulBEq R] (n : ℕ)
    (f : R → LW K) (v : LW K) (φ : R →+* LvlK K n) (hf : ∀ c, (f c).eval n = φ c) (p : Poly R) :
    (LW.ofPolyWith f v p).eval n = Polynomial.eval₂ φ (v.eval n) (CPolynomial.toPoly p) := by
  rw [Polynomial.eval₂_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  unfold LW.ofPolyWith
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]
  induction List.range (p.natDegree + 1) with
  | nil => simp [LW.eval]
  | cons i l ih =>
    simp only [CPolynomial.coeff_toPoly] at ih
    simp only [List.foldr_cons, LW.eval, List.map_cons, List.sum_cons, hf, LW.pow_eval,
      CPolynomial.coeff_toPoly, ih]

/-- `ofP` is evaluation at `X`. -/
theorem Frac.ofP_eq_eval₂ {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    Frac.ofP p = Polynomial.eval₂ Frac.C Frac.X (CPolynomial.toPoly p) := by
  apply Frac.toRF_injective
  rw [← Frac.toRFHom_apply (Polynomial.eval₂ _ _ _), Polynomial.hom_eval₂, Frac.toRFHom_apply,
    Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, Frac.toRF_X]
  have hC : (Frac.toRFHom (K := F)).comp Frac.C = RatFunc.C := by
    ext c; simp
  rw [hC]
  conv_lhs => rw [← Polynomial.eval₂_C_X (p := CPolynomial.toPoly p)]
  rw [Polynomial.hom_eval₂, RatFunc.algebraMap_X]
  congr 1

theorem Frac.ofP_mul {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    Frac.ofP (p * q) = Frac.ofP p * Frac.ofP q := by
  rw [Frac.ofP_eq_eval₂, Frac.ofP_eq_eval₂, Frac.ofP_eq_eval₂, CPolynomial.toPoly_mul,
    Polynomial.eval₂_mul]

theorem Frac.ofP_one {F : Type} [Field F] [DecidableEq F] : Frac.ofP (1 : Poly F) = 1 := by
  rw [Frac.ofP_eq_eval₂, CPolynomial.toPoly_one, Polynomial.eval₂_one]

theorem Frac.ofP_C {F : Type} [Field F] [DecidableEq F] (c : F) :
    Frac.ofP (CPolynomial.C c) = Frac.C c := by
  rw [Frac.ofP_eq_eval₂, CPolynomial.C_toPoly, Polynomial.eval₂_C]

theorem Frac.ofP_ne_zero {F : Type} [Field F] [DecidableEq F] {p : Poly F} (hp : p ≠ 0) :
    Frac.ofP p ≠ 0 := by
  intro h
  have := congrArg Frac.toRF h
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, Frac.toRF_zero] at this
  exact RatFn.ι_ne_zero hp this

/-- A reduced fraction is its numerator over its denominator. -/
theorem Frac.eq_num_div_den {F : Type} [Field F] [DecidableEq F] (v : Frac F) :
    v = Frac.ofP v.1.num / Frac.ofP v.1.den := by
  apply Frac.toRF_injective
  rw [Frac.toRF_div, Frac.toRF_ofP, Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, RatFn.toRatFunc_ofPoly]
  rfl

theorem Frac.num_mul_inv_den {F : Type} [Field F] [DecidableEq F] (v : Frac F) :
    Frac.ofP v.1.num * (Frac.ofP v.1.den)⁻¹ = v := by
  rw [← div_eq_mul_inv]; exact (Frac.eq_num_div_den v).symm

/-- **The round trip.** A level element's witness evaluates back to it at its own level. -/
theorem LW.ofLvl_TLt : ∀ (j : ℕ) (v : LvlK K j), (LW.ofLvl j v).TLt j
  | 0, _ => ⟨LW.ofPolyWith_TLt (f := LW.cst) (v := LW.x) (fun _ => trivial) trivial _,
      LW.ofPolyWith_TLt (f := LW.cst) (v := LW.x) (fun _ => trivial) trivial _⟩
  | j + 1, _ =>
    ⟨LW.ofPolyWith_TLt (fun c => (LW.ofLvl_TLt j c).mono (Nat.le_succ j))
      (show (LW.t j : LW K).TLt (j + 1) from Nat.lt_succ_self j) _,
      LW.ofPolyWith_TLt (fun c => (LW.ofLvl_TLt j c).mono (Nat.le_succ j))
      (show (LW.t j : LW K).TLt (j + 1) from Nat.lt_succ_self j) _⟩

theorem LW.ofLvl_eval_self : ∀ (j : ℕ) (v : LvlK K j), (LW.ofLvl j v).eval j = v
  | 0, v => by
    have hf : ∀ c : K, (LW.cst c : LW K).eval 0 = (Frac.C : K →+* Frac K) c := fun _ => rfl
    change (LW.ofPolyWith .cst .x (show Frac K from v).1.num).eval 0 *
      ((LW.ofPolyWith .cst .x (show Frac K from v).1.den).eval 0)⁻¹ = v
    rw [LW.ofPolyWith_eval 0 _ _ Frac.C hf, LW.ofPolyWith_eval 0 _ _ Frac.C hf]
    change Polynomial.eval₂ Frac.C Frac.X _ * (Polynomial.eval₂ Frac.C Frac.X _)⁻¹ = (v : Frac K)
    rw [← Frac.ofP_eq_eval₂, ← Frac.ofP_eq_eval₂]
    exact Frac.num_mul_inv_den _
  | j + 1, v => by
    have hf : ∀ c : LvlK K j, (LW.ofLvl j c).eval (j + 1) = (LvlK.up : LvlK K j →+* _) c := by
      intro c
      rw [LW.eval_up _ (LW.ofLvl_TLt j c), LW.ofLvl_eval_self j c]
    change (LW.ofPolyWith (LW.ofLvl j) (.t j) (show Frac (LvlK K j) from v).1.num).eval (j + 1) *
      ((LW.ofPolyWith (LW.ofLvl j) (.t j) (show Frac (LvlK K j) from v).1.den).eval (j + 1))⁻¹ = v
    rw [LW.ofPolyWith_eval (j + 1) _ _ LvlK.up hf, LW.ofPolyWith_eval (j + 1) _ _ LvlK.up hf]
    change Polynomial.eval₂ Frac.C (LvlK.genAt (j + 1) j) _ *
      (Polynomial.eval₂ Frac.C (LvlK.genAt (j + 1) j) _)⁻¹ = (v : Frac (LvlK K j))
    rw [LvlK.genAt_self]
    change Polynomial.eval₂ Frac.C Frac.X _ * (Polynomial.eval₂ Frac.C Frac.X _)⁻¹ = _
    rw [← Frac.ofP_eq_eval₂, ← Frac.ofP_eq_eval₂]
    exact Frac.num_mul_inv_den _

/-- **The evaluation.** At every level `n ≥ j`, a level-`j` element's witness evaluates through a
ring hom (the lift). -/
theorem LW.ofLvl_eval_hom (j : ℕ) : ∀ n, j ≤ n →
    ∃ φ : LvlK K j →+* LvlK K n, ∀ v, (LW.ofLvl j v).eval n = φ v := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact ⟨RingHom.id _, LW.ofLvl_eval_self j⟩
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih (by omega)
    refine ⟨LvlK.up.comp φ, fun v => ?_⟩
    change (LW.ofLvl j v).eval (j + k + 1) = _
    rw [LW.eval_up _ ((LW.ofLvl_TLt j v).mono (by omega)), hφ]
    rfl

/-- A piece's value at its own level. -/
def PolyLv.val : (j : ℕ) → PolyLv K j → LvlK K j
  | 0, a => Frac.ofP (show Poly K from a)
  | j + 1, a => Frac.ofP (show Poly (LvlK K j) from a)

theorem pieceLW_eq (j : ℕ) (a : PolyLv K j) : pieceLW j a = LW.ofLvl j (PolyLv.val j a) := by
  cases j <;> rfl

theorem pieceLW_TLt (j : ℕ) (a : PolyLv K j) : (pieceLW j a).TLt j := by
  rw [pieceLW_eq]; exact LW.ofLvl_TLt j _

theorem pieceLW_eval_self (j : ℕ) (a : PolyLv K j) : (pieceLW j a).eval j = PolyLv.val j a := by
  rw [pieceLW_eq]; exact LW.ofLvl_eval_self j _

theorem pieceLW_eval_up {j n : ℕ} (h : j ≤ n) (a : PolyLv K j) :
    (pieceLW j a).eval (n + 1) = LvlK.up ((pieceLW j a).eval n) :=
  LW.eval_up _ ((pieceLW_TLt j a).mono h)

theorem pieceLW_eval {j n : ℕ} (h : j ≤ n) :
    ∃ φ : LvlK K j →+* LvlK K n, ∀ a, (pieceLW j a).eval n = φ (PolyLv.val j a) := by
  obtain ⟨φ, hφ⟩ := LW.ofLvl_eval_hom (K := K) j n h
  exact ⟨φ, fun a => by rw [pieceLW_eq, hφ]⟩

/-- A piece's value at level `n`. -/
def pv (n : ℕ) (pc : Piece K) : LvlK K n := (pieceLW pc.1 pc.2).eval n

theorem pv_up {n : ℕ} (pc : Piece K) (h : pc.1 ≤ n) : pv (n + 1) pc = LvlK.up (pv n pc) :=
  pieceLW_eval_up h pc.2

end Eval

/-! ## `insertF`: the coprime refinement -/

section Insert

variable {F : Type} [Field F] [DecidableEq F]

local notation "tp" => CPolynomial.toPoly

/-- A base element: monic, nonconstant, squarefree. -/
def GoodP (p : Poly F) : Prop :=
  (tp p).Monic ∧ 0 < (tp p).natDegree ∧ Squarefree (tp p)

theorem GoodP.ne_zero {p : Poly F} (h : GoodP p) : tp p ≠ 0 := h.1.ne_zero

theorem GoodP.not_unit {p : Poly F} (h : GoodP p) : ¬IsUnit (tp p) := fun hu =>
  absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (Nat.pos_iff_ne_zero.mp h.2.1)

theorem not_coprime_self {p : Poly F} (h : GoodP p) : ¬IsCoprime (tp p) (tp p) := fun hc =>
  h.not_unit (hc.isUnit_of_dvd' dvd_rfl dvd_rfl)

theorem monic_one_of_natDegree {p : Poly F} (hm : (tp p).Monic) (h : p.natDegree = 0) : tp p = 1 :=
  hm.natDegree_eq_zero.mp (by rwa [CPolynomial.natDegree_toPoly] at h)

theorem coprime_of_relPrime {a b : Polynomial F} (h : ∀ d, d ∣ a → d ∣ b → IsUnit d) :
    IsCoprime a b :=
  isRelPrime_iff_isCoprime.mp h

/-- What `insertF` returns (`r = (base, split parts of covered pieces, parts of the argument)`). -/
def InsOK (B : List (Poly F × Bool)) (p : Poly F)
    (r : List (Poly F × Bool) × List (Poly F) × List (Poly F)) : Prop :=
  (∀ e ∈ r.1, GoodP e.1) ∧
  r.1.Pairwise (fun a b => IsCoprime (tp a.1) (tp b.1)) ∧
  (∀ e ∈ r.1, (∃ e' ∈ B, tp e.1 ∣ tp e'.1) ∨ tp e.1 ∣ tp p) ∧
  tp p = (r.2.2.map tp).prod ∧
  (∀ x ∈ r.2.1, x ∈ r.2.2) ∧
  (∀ x ∈ r.2.2, ∃ e ∈ r.1, e.1 = x) ∧
  (∀ x ∈ r.2.2, x ∈ r.2.1 ∨ (x, true) ∈ B ∨ (∀ e ∈ r.1, e.1 = x → e.2 = false)) ∧
  (∀ e ∈ r.1, e.2 = true → e.1 ∈ r.2.1 ∨ (e.1, true) ∈ B ∨
      ∃ q g, (q, true) ∈ B ∧ g ∈ r.2.1 ∧ tp q = tp g * tp e.1)

theorem dvd_prod_of_mem {l : List (Poly F)} {x : Poly F} (h : x ∈ l) : tp x ∣ (l.map tp).prod :=
  List.dvd_prod (List.mem_map_of_mem h)

/-- **`insertF` refines a coprime squarefree base.** -/
theorem insertF_ok : ∀ (B : List (Poly F × Bool)) (p : Poly F), (∀ e ∈ B, GoodP e.1) →
    B.Pairwise (fun a b => IsCoprime (tp a.1) (tp b.1)) → (tp p).Monic → Squarefree (tp p) →
    InsOK B p (insertF B p)
  | [], p, _, _, hpm, hps => by
    unfold insertF
    split_ifs with h0
    · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp⟩
      simp [monic_one_of_natDegree hpm h0]
    · have hgood : GoodP p := ⟨hpm, by rw [← CPolynomial.natDegree_toPoly]; omega, hps⟩
      refine ⟨by simp [hgood], by simp, by simp, by simp, by simp, by simp, ?_, by simp⟩
      simp
  | (q, cv) :: B, p, hB, hC, hpm, hps => by
    have hq : GoodP q := hB _ (List.mem_cons_self ..)
    have hB' : ∀ e ∈ B, GoodP e.1 := fun e he => hB e (List.mem_cons_of_mem _ he)
    rw [List.pairwise_cons] at hC
    obtain ⟨hqB, hC'⟩ := hC
    unfold insertF
    dsimp only
    by_cases h0 : p.natDegree = 0
    · -- `p` is constant
      rw [if_pos h0]
      refine ⟨hB, List.pairwise_cons.mpr ⟨hqB, hC'⟩, fun e he => .inl ⟨e, he, dvd_rfl⟩, ?_, by simp,
        by simp, by simp, fun e he het => .inr (.inl ?_)⟩
      · simp [monic_one_of_natDegree hpm h0]
      · rw [← het]; exact he
    rw [if_neg h0]
    by_cases hg : (CPolynomial.gcdMonic q p).natDegree = 0
    · -- `q` coprime to `p`
      rw [if_pos hg]
      have hg1 : CPolynomial.gcdMonic q p = 1 := by
        apply CPolynomial.toPoly_injective
        rw [CPolynomial.toPoly_one]
        have hG : EuclideanDomain.gcd (tp q) (tp p) ≠ 0 :=
          fun h => hq.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).1
        have hm : (tp (CPolynomial.gcdMonic q p)).Monic := by
          rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]; exact Polynomial.monic_normalize hG
        exact monic_one_of_natDegree hm hg
      have hqp : IsCoprime (tp q) (tp p) := Risch.Poly.isCoprime_of_gcdMonic_eq_one hg1
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := insertF_ok B p hB' hC' hpm hps
      have hqr : ∀ e ∈ (insertF B p).1, IsCoprime (tp q) (tp e.1) := by
        intro e he
        rcases r3 e he with ⟨e', he', hd⟩ | hd
        · exact (hqB e' he').of_isCoprime_of_dvd_right hd
        · exact hqp.of_isCoprime_of_dvd_right hd
      refine ⟨?_, ?_, ?_, r4, r5, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hq
        · exact r1 e he
      · exact List.pairwise_cons.mpr ⟨hqr, r2⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact .inl ⟨_, List.mem_cons_self .., dvd_rfl⟩
        · rcases r3 e he with ⟨e', he', hd⟩ | hd
          · exact .inl ⟨e', List.mem_cons_of_mem _ he', hd⟩
          · exact .inr hd
      · intro x hx
        obtain ⟨e, he, hex⟩ := r6 x hx
        exact ⟨e, List.mem_cons_of_mem _ he, hex⟩
      · intro x hx
        rcases r7 x hx with h | h | h
        · exact .inl h
        · exact .inr (.inl (List.mem_cons_of_mem _ h))
        · refine .inr (.inr fun e he hex => ?_)
          rcases List.mem_cons.mp he with rfl | he
          · exfalso
            have hxp : tp x ∣ tp p := r4 ▸ dvd_prod_of_mem hx
            subst hex
            exact hq.not_unit (hqp.isUnit_of_dvd' dvd_rfl hxp)
          · exact h e he hex
      · intro e he het
        rcases List.mem_cons.mp he with rfl | he
        · exact .inr (.inl (by rw [show cv = true from het]; exact List.mem_cons_self ..))
        · rcases r8 e he het with h | h | ⟨q2, g2, hq2, hg2, hqg⟩
          · exact .inl h
          · exact .inr (.inl (List.mem_cons_of_mem _ h))
          · exact .inr (.inr ⟨q2, g2, List.mem_cons_of_mem _ hq2, hg2, hqg⟩)
    · -- a common factor `g`
      rw [if_neg hg]
      have hgq : tp (CPolynomial.gcdMonic q p) ∣ tp q := Risch.Poly.gcdMonic_dvd_left q p
      have hgp : tp (CPolynomial.gcdMonic q p) ∣ tp p := Risch.Poly.gcdMonic_dvd_right q p
      have hgn := CPolynomial.gcdMonic_toPoly_eq_normalize_gcd q p
      generalize CPolynomial.gcdMonic q p = g at hg hgq hgp hgn ⊢
      have hG : EuclideanDomain.gcd (tp q) (tp p) ≠ 0 :=
        fun h => hq.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).1
      have hgm : (tp g).Monic := by
        rw [hgn]; exact Polynomial.monic_normalize hG
      have hg0 : tp g ≠ 0 := hgm.ne_zero
      have hqe : tp q = tp g * tp (q / g) := by
        rw [Risch.Poly.toPoly_div', EuclideanDomain.mul_div_cancel' hg0 hgq]
      have hpe : tp p = tp g * tp (p / g) := by
        rw [Risch.Poly.toPoly_div', EuclideanDomain.mul_div_cancel' hg0 hgp]
      have hgpos : 0 < (tp g).natDegree := by rw [← CPolynomial.natDegree_toPoly]; omega
      have hgood : GoodP g := ⟨hgm, hgpos, hq.2.2.squarefree_of_dvd hgq⟩
      have hq'm : (tp (q / g)).Monic := hgm.of_mul_monic_left (hqe ▸ hq.1)
      have hq's : Squarefree (tp (q / g)) := hq.2.2.squarefree_of_dvd ⟨tp g, by rw [hqe, mul_comm]⟩
      have hp'm : (tp (p / g)).Monic := hgm.of_mul_monic_left (hpe ▸ hpm)
      have hp's : Squarefree (tp (p / g)) := hps.squarefree_of_dvd ⟨tp g, by rw [hpe, mul_comm]⟩
      have hq'd : tp (q / g) ∣ tp q := ⟨tp g, by rw [hqe, mul_comm]⟩
      have hp'd : tp (p / g) ∣ tp p := ⟨tp g, by rw [hpe, mul_comm]⟩
      have hgq' : IsCoprime (tp g) (tp (q / g)) := coprime_of_relPrime fun d h1 h2 =>
        hq.2.2 d (hqe ▸ mul_dvd_mul h1 h2)
      have hqp' : IsCoprime (tp q) (tp (p / g)) := coprime_of_relPrime fun d h1 h2 => by
        have hdg : d ∣ tp g := by
          rw [hgn, dvd_normalize_iff]
          exact EuclideanDomain.dvd_gcd h1 (h2.trans hp'd)
        exact hps d (hpe ▸ mul_dvd_mul hdg h2)
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := insertF_ok B (p / g) hB' hC' hp'm hp's
      set r' := insertF B (p / g) with hr'
      have hqr : ∀ e ∈ r'.1, IsCoprime (tp q) (tp e.1) := by
        intro e he
        rcases r3 e he with ⟨e', he', hd⟩ | hd
        · exact (hqB e' he').of_isCoprime_of_dvd_right hd
        · exact hqp'.of_isCoprime_of_dvd_right hd
      have hpart : ∀ x ∈ r'.2.2, IsCoprime (tp q) (tp x) := fun x hx =>
        hqp'.of_isCoprime_of_dvd_right (r4 ▸ dvd_prod_of_mem hx)
      have hpartG : ∀ x ∈ r'.2.2, GoodP x := fun x hx => by
        obtain ⟨e, he, rfl⟩ := r6 x hx; exact r1 e he
      -- the shape of the result
      have hkeep : ∀ e, e ∈ (if (q / g).natDegree = 0 then [] else [(q / g, cv)]) ↔
          0 < (q / g).natDegree ∧ e = (q / g, cv) := by
        intro e; split_ifs with h <;> simp [h, Nat.pos_iff_ne_zero]
      have hsp : ∀ x, x ∈ (if cv && decide (0 < (q / g).natDegree) then [g] else []) ↔
          cv = true ∧ 0 < (q / g).natDegree ∧ x = g := by
        intro x
        by_cases h : cv = true ∧ 0 < (q / g).natDegree
        · rw [if_pos (by simp [h.1, h.2])]; simp [h.1, h.2]
        · rw [if_neg (by simpa using h)]
          simp only [List.not_mem_nil, false_iff]
          exact fun h' => h ⟨h'.1, h'.2.1⟩
      have hq'pos : 0 < (q / g).natDegree → GoodP (q / g) := fun h =>
        ⟨hq'm, by rwa [← CPolynomial.natDegree_toPoly], hq's⟩
      have hqg1 : (q / g).natDegree = 0 → q = g := fun h => by
        apply CPolynomial.toPoly_injective
        rw [hqe, monic_one_of_natDegree hq'm h, mul_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.mem_append, hkeep] at he
        rcases he with (rfl | ⟨hpos, rfl⟩) | he
        · exact hgood
        · exact hq'pos hpos
        · exact r1 e he
      · refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨fun e he => ?_, ?_⟩, r2, ?_⟩
        · rw [hkeep] at he
          obtain ⟨_, rfl⟩ := he
          exact hgq'
        · split_ifs <;> simp
        · intro a ha b hb
          rw [List.mem_cons, hkeep] at ha
          rcases ha with rfl | ⟨_, rfl⟩
          · exact (hqr b hb).of_isCoprime_of_dvd_left hgq
          · exact (hqr b hb).of_isCoprime_of_dvd_left hq'd
      · intro e he
        simp only [List.mem_cons, List.mem_append, hkeep] at he
        rcases he with (rfl | ⟨_, rfl⟩) | he
        · exact .inl ⟨_, List.mem_cons_self .., hgq⟩
        · exact .inl ⟨_, List.mem_cons_self .., hq'd⟩
        · rcases r3 e he with ⟨e', he', hd⟩ | hd
          · exact .inl ⟨e', List.mem_cons_of_mem _ he', hd⟩
          · exact .inr (hd.trans hp'd)
      · simp only [List.map_cons, List.prod_cons, ← r4, ← hpe]
      · intro x hx
        simp only [List.mem_append, hsp] at hx
        rcases hx with ⟨_, _, rfl⟩ | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (r5 x hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · obtain ⟨e, he, hex⟩ := r6 x hx
          exact ⟨e, by simp [he], hex⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hxg | hx
        · subst x
          cases cv
          · refine .inr (.inr fun e he hex => ?_)
            simp only [List.mem_cons, List.mem_append, hkeep] at he
            rcases he with (rfl | ⟨_, rfl⟩) | he
            · rfl
            · rfl
            · exfalso
              have := (hqr e he).of_isCoprime_of_dvd_left hgq
              rw [hex] at this
              exact not_coprime_self hgood this
          · by_cases hpos : 0 < (q / g).natDegree
            · exact .inl (by simp [hsp, hpos])
            · exact .inr (.inl (by rw [← hqg1 (by omega)]; exact List.mem_cons_self ..))
        · rcases r7 x hx with h | h | h
          · exact .inl (by simp [h])
          · exact .inr (.inl (List.mem_cons_of_mem _ h))
          · refine .inr (.inr fun e he hex => ?_)
            simp only [List.mem_cons, List.mem_append, hkeep] at he
            rcases he with (rfl | ⟨_, rfl⟩) | he
            · exfalso
              have := (hpart x hx).of_isCoprime_of_dvd_left hgq
              rw [← hex] at this
              exact not_coprime_self hgood this
            · exfalso
              have := (hpart x hx).of_isCoprime_of_dvd_left hq'd
              rw [← hex] at this
              have hG' : GoodP (q / g) := by have := hpartG x hx; rwa [← hex] at this
              exact not_coprime_self hG' this
            · exact h e he hex
      · intro e he het
        simp only [List.mem_cons, List.mem_append, hkeep] at he
        rcases he with (rfl | ⟨hpos, rfl⟩) | he
        · by_cases hpos : 0 < (q / g).natDegree
          · exact .inl (by simp [hsp, hpos, show cv = true from het])
          · refine .inr (.inl ?_)
            rw [← hqg1 (by omega), show cv = true from het]
            exact List.mem_cons_self ..
        · refine .inr (.inr ⟨q, g, ?_, by simp [hsp, hpos, show cv = true from het], hqe⟩)
          rw [show cv = true from het]; exact List.mem_cons_self ..
        · rcases r8 e he het with h | h | ⟨q2, g2, hq2, hg2, hqg⟩
          · exact .inl (by simp [h])
          · exact .inr (.inl (List.mem_cons_of_mem _ h))
          · exact .inr (.inr ⟨q2, g2, List.mem_cons_of_mem _ hq2, by simp [hg2], hqg⟩)

end Insert

section PGoodS
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- A base element at its level: monic, nonconstant, squarefree. -/
def PGood : (j : ℕ) → PolyLv K j → Prop
  | 0, a => GoodP (F := K) a
  | j + 1, a => GoodP (F := LvlK K j) a

end PGoodS

/-! ## The span, and states that extend one another -/

section Span

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- `a` is a `ℚ`-combination of the tower's `wⱼ`. -/
def InSp {n : ℕ} (T : TowerK K n) (a : LvlK K n) : Prop := ∃ r : Fin n → ℚ, combQK r T.w = a

theorem InSp_iff {n : ℕ} (T : TowerK K n) (a : LvlK K n) : (spanQS T.w a).isSome ↔ InSp T a := by
  obtain ⟨h1, h2⟩ := spanQS_spec T.w a
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨r, h1 r hr⟩
  · rintro ⟨r, hr⟩
    cases hs : spanQS T.w a with
    | none => exact absurd hr (h2 hs r)
    | some _ => rfl

theorem InSp.zero {n : ℕ} (T : TowerK K n) : InSp T 0 := ⟨0, by simp [combQK]⟩

theorem InSp.add {n : ℕ} {T : TowerK K n} {a b : LvlK K n} (ha : InSp T a) (hb : InSp T b) :
    InSp T (a + b) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨r', rfl⟩ := hb
  exact ⟨r + r', by simp [combQK, add_mul, Finset.sum_add_distrib]⟩

theorem InSp.qmul {n : ℕ} {T : TowerK K n} {a : LvlK K n} (q : ℚ) (ha : InSp T a) :
    InSp T ((q : LvlK K n) * a) := by
  obtain ⟨r, rfl⟩ := ha
  exact ⟨q • r, by simp [combQK, Finset.mul_sum, mul_assoc]⟩

theorem InSp.neg {n : ℕ} {T : TowerK K n} {a : LvlK K n} (ha : InSp T a) : InSp T (-a) := by
  have := ha.qmul (-1); simpa using this

theorem InSp.sub {n : ℕ} {T : TowerK K n} {a b : LvlK K n} (ha : InSp T a) (hb : InSp T b) :
    InSp T (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem InSp.zmul {n : ℕ} {T : TowerK K n} {a : LvlK K n} (z : ℤ) (ha : InSp T a) :
    InSp T ((z : LvlK K n) * a) := by
  have := ha.qmul (z : ℚ); simpa using this

theorem InSp.of_nmul {n : ℕ} {T : TowerK K n} {a : LvlK K n} {k : ℕ} (hk : 0 < k)
    (ha : InSp T ((k : LvlK K n) * a)) : InSp T a := by
  have := ha.qmul (1 / (k : ℚ))
  have hk' : (k : LvlK K n) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc] at this
  simpa [hk'] using this

theorem InSp.sum {n : ℕ} {T : TowerK K n} {ι : Type} (l : List ι) (f : ι → LvlK K n)
    (h : ∀ i ∈ l, InSp T (f i)) : InSp T (l.map f).sum := by
  induction l with
  | nil => exact InSp.zero T
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (List.mem_cons_self ..)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem combQK_up {n : ℕ} (T : TowerK K n) (st : StepK K n) (r : Fin n → ℚ) :
    combQK (Fin.lastCases 0 r : Fin (n + 1) → ℚ) (T.snoc st).w = LvlK.up (combQK r T.w) := by
  unfold combQK
  rw [Fin.sum_univ_castSucc, map_sum]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Rat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast]
  congr 1
  cases st <;> simp [TowerK.w, Fin.lastCases_castSucc]

theorem InSp.up {n : ℕ} {T : TowerK K n} (st : StepK K n) {a : LvlK K n} (ha : InSp T a) :
    InSp (T.snoc st) (LvlK.up a) := by
  obtain ⟨r, rfl⟩ := ha
  exact ⟨_, combQK_up T st r⟩

theorem InSp.log_last {n : ℕ} (T : TowerK K n) (u : LvlK K n) (hu : u ≠ 0) :
    InSp (T.snoc (.log u hu)) (LvlK.up (T.D u / u)) := by
  refine ⟨Fin.lastCases 1 0, ?_⟩
  unfold combQK
  rw [Fin.sum_univ_castSucc]
  simp [TowerK.w, Fin.lastCases_castSucc, Fin.lastCases_last]

theorem InSp.exp_last {n : ℕ} (T : TowerK K n) (b : LvlK K n) :
    InSp (T.snoc (.exp b)) (LvlK.up (T.D b)) := by
  refine ⟨Fin.lastCases 1 0, ?_⟩
  unfold combQK
  rw [Fin.sum_univ_castSucc]
  simp [TowerK.w, Fin.lastCases_castSucc, Fin.lastCases_last]

/-- **Coverage.** A piece's log-derivative is in the span (at the state's level). -/
def Cov (s : StC K) (pc : Piece K) : Prop := InSp s.T (s.T.D (pv s.n pc) / pv s.n pc)

/-- `s'` extends `s`: a lift that commutes with the derivations, keeps the span, the pieces and the
values already set. -/
def Ext (s s' : StC K) : Prop :=
  s.n ≤ s'.n ∧ ∃ ψ : LvlK K s.n →+* LvlK K s'.n, (∀ a, s'.T.D (ψ a) = ψ (s.T.D a)) ∧
    (∀ a, InSp s.T a → InSp s'.T (ψ a)) ∧
    (∀ pc : Piece K, pc.1 ≤ s.n → pv s'.n pc = ψ (pv s.n pc)) ∧
    (∀ p v, s.get p = some v → s'.get p = some (ψ v))

theorem Ext.refl (s : StC K) : Ext s s :=
  ⟨le_rfl, RingHom.id _, fun _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ h => h⟩

theorem Ext.trans {s s' s'' : StC K} (h : Ext s s') (h' : Ext s' s'') : Ext s s'' := by
  obtain ⟨hn, ψ, h1, h2, h3, h4⟩ := h
  obtain ⟨hn', ψ', h1', h2', h3', h4'⟩ := h'
  refine ⟨hn.trans hn', ψ'.comp ψ, fun a => ?_, fun a ha => h2' _ (h2 a ha), fun pc hpc => ?_,
    fun p v hv => h4' _ _ (h4 p v hv)⟩
  · simp [h1', h1]
  · rw [h3' pc (hpc.trans hn), h3 pc hpc]; rfl

theorem Ext.cov {s s' : StC K} (h : Ext s s') {pc : Piece K} (hpc : pc.1 ≤ s.n) (hc : Cov s pc) :
    Cov s' pc := by
  obtain ⟨-, ψ, h1, h2, h3, -⟩ := h
  unfold Cov
  rw [h3 pc hpc, h1, ← map_div₀]
  exact h2 _ hc

theorem StC.get_set_of {s : StC K} {p q : ℕ} {v w : LvlK K s.n} (h : s.get q = some w) :
    (s.set p v).get q = some w := by
  unfold StC.get StC.set at *
  simp only [List.find?_append]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some x => rw [hf] at h; simpa using h

theorem Ext.set (s : StC K) (p : ℕ) (v : LvlK K s.n) : Ext s (s.set p v) :=
  ⟨le_rfl, RingHom.id _, fun _ => rfl, fun _ h => h, fun _ _ => rfl,
    fun _ _ h => StC.get_set_of h⟩

theorem StC.get_push_of {s : StC K} (st : StepK K s.n) (p : ℕ) (hh : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) {q : ℕ} {w : LvlK K s.n} (h : s.get q = some w) :
    (s.push st p hh f).get q = some (LvlK.up w) := by
  unfold StC.get StC.push at *
  simp only [List.find?_append, List.find?_map]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have : (List.find? ((fun x => decide (x.1 = q)) ∘ fun pv => (pv.1, LvlK.up pv.2)) s.val) =
        s.val.find? (·.1 = q) := by congr
    simp [Function.comp_def, hf, h]

theorem StC.get_pushW_of {s : StC K} (st : StepK K s.n) (hh : K) {q : ℕ} {w : LvlK K s.n}
    (h : s.get q = some w) : (s.pushW st hh).get q = some (LvlK.up w) := by
  unfold StC.get StC.pushW at *
  simp only [List.find?_map]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [Function.comp_def, hf, h]

theorem Ext.push (s : StC K) (st : StepK K s.n) (p : ℕ) (hh : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) : Ext s (s.push st p hh f) :=
  ⟨Nat.le_succ _, LvlK.up, fun a => TowerK.D_up s.T st a, fun _ h => h.up st,
    fun pc hpc => pv_up pc hpc, fun _ _ h => StC.get_push_of st p hh f h⟩

theorem Ext.pushW (s : StC K) (st : StepK K s.n) (hh : K) : Ext s (s.pushW st hh) :=
  ⟨Nat.le_succ _, LvlK.up, fun a => TowerK.D_up s.T st a, fun _ h => h.up st,
    fun pc hpc => pv_up pc hpc, fun _ _ h => StC.get_pushW_of st hh h⟩

/-- **A visit extends the state.** -/
theorem visitC_ext {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (h : visitC σ L sub s p a = .ok s') : Ext s s' := by
  cases a with
  | genW u hh =>
    simp only [visitC] at h
    by_cases h0 : LW.eval s.n u = 0
    · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [h0, pure, Except.pure] at h; subst h
      exact Ext.pushW _ _ _
  | _ =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv <;> first | exact Ext.set _ _ _ | exact Ext.push _ _ _ _ _

/-- The new log generator's argument is covered. -/
theorem cov_pushW (s : StC K) (pc : Piece K) (hpc : pc.1 ≤ s.n) (hu : pv s.n pc ≠ 0) (hh : K) :
    Cov (s.pushW (.log (pv s.n pc) hu) hh) pc := by
  unfold Cov
  change InSp (s.T.snoc (.log (pv s.n pc) hu))
    ((s.T.snoc (.log (pv s.n pc) hu)).D (pv (s.n + 1) pc) / pv (s.n + 1) pc)
  rw [pv_up pc hpc, TowerK.D_up, ← map_div₀]
  exact InSp.log_last _ _ _

end Span

/-! ## Log-derivatives -/

section LD

variable {M : Type} [Field M] (D : Derivation ℤ M M)

theorem ld_mul {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) : D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem ld_one : D 1 / 1 = 0 := by simp

theorem ld_pow {a : M} (ha : a ≠ 0) (n : ℕ) : D (a ^ n) / a ^ n = (n : M) * (D a / a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ld_mul D (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem ld_inv {a : M} (ha : a ≠ 0) : D a⁻¹ / a⁻¹ = -(D a / a) := by
  have h := ld_mul D ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, Derivation.map_one_eq_zero, zero_div] at h
  linear_combination -h

theorem ld_zpow {a : M} (ha : a ≠ 0) (z : ℤ) : D (a ^ z) / a ^ z = (z : M) * (D a / a) := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ld_pow D ha]; push_cast; ring
  | negSucc n =>
    rw [zpow_negSucc, ld_inv D (pow_ne_zero _ ha), ld_pow D ha]
    push_cast; ring

theorem ld_prod (l : List (M × ℤ)) (h : ∀ x ∈ l, x.1 ≠ 0) :
    D (l.map fun x => x.1 ^ x.2).prod / (l.map fun x => x.1 ^ x.2).prod =
      (l.map fun x => (x.2 : M) * (D x.1 / x.1)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have hl : ∀ y ∈ l, y.1 ≠ 0 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hp : (l.map fun x => x.1 ^ x.2).prod ≠ 0 := by
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨y, hy, hy0⟩ := List.mem_map.mp h0
      exact zpow_ne_zero _ (hl y hy) hy0
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ld_mul D (zpow_ne_zero _ hx) hp, ld_zpow D hx, ih hl]

end LD

/-! ## `decompLv`: the factorization -/

section Decomp

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

theorem yun_isSqf {F : Type} [Field F] [DecidableEq F] [CharZero F] {A : Poly F} (hA : A ≠ 0) :
    Risch.Poly.IsSquarefreeFactorization A (Risch.Poly.yun A) := by
  have h := Risch.Poly.squarefreeFactor_eq_some hA
  unfold Risch.Poly.squarefreeFactor at h
  simp only [hA, ↓reduceIte] at h
  by_contra hn
  simp [hn] at h

theorem sqfPieces_good {F : Type} [Field F] [DecidableEq F] [CharZero F] {A : Poly F} (hA : A ≠ 0) :
    ∀ x ∈ sqfPieces A, GoodP x.1 := by
  intro x hx
  unfold sqfPieces at hx
  rw [List.mem_filter, List.mem_map] at hx
  obtain ⟨⟨ai, hai, rfl⟩, hpos⟩ := hx
  have ha : ai.1 ∈ Risch.Poly.yun A := List.fst_mem_of_mem_zipIdx hai
  obtain ⟨-, hsq, -⟩ := yun_isSqf hA
  refine ⟨Risch.AlgC.F2.yun_monic_gen A hA _ ha, ?_, ?_⟩
  · simpa [CPolynomial.natDegree_toPoly] using hpos
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_def, ← CPolynomial.derivative_toPoly]
    exact Risch.Poly.isCoprime_of_gcdMonic_eq_one (hsq _ ha)

theorem prod_filter_one {α M : Type} [CommMonoid M] (P : α → Bool) (h : α → M) :
    ∀ L : List α, (∀ x ∈ L, P x = false → h x = 1) → ((L.filter P).map h).prod = (L.map h).prod
  | [], _ => rfl
  | x :: L, hL => by
    have ih := prod_filter_one P h L fun y hy => hL y (List.mem_cons_of_mem _ hy)
    by_cases hx : P x = true
    · simp [List.filter_cons, hx, ih]
    · simp [List.filter_cons, hx, ih, hL x (List.mem_cons_self ..) (by simpa using hx)]

theorem prod_map_inv' {α M : Type} [Field M] (f : α → M) (L : List α) :
    (L.map fun x => (f x)⁻¹).prod = (L.map f).prod⁻¹ := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, mul_comm]

theorem monic_of_bool {F : Type} [Field F] [DecidableEq F] {p : Poly F} (h : p.monic = true) :
    (tp p).Monic := by
  unfold CPolynomial.monic at h
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]
  exact beq_iff_eq.mp h

/-- **Yun's pieces multiply back** to a monic polynomial. -/
theorem sqfPieces_prod {F : Type} [Field F] [DecidableEq F] [CharZero F] {A : Poly F} (hA : A ≠ 0)
    (hm : (tp A).Monic) : tp A = ((sqfPieces A).map fun x => tp x.1 ^ x.2).prod := by
  obtain ⟨hex, -, -⟩ := yun_isSqf hA
  have hlc : A.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hm
  have h1 := congrArg CPolynomial.toPoly hex
  rw [Risch.Poly.toPoly_expand, hlc, map_one, one_mul, List.mapIdx_eq_zipIdx_map] at h1
  rw [← h1]
  unfold sqfPieces
  rw [prod_filter_one, List.map_map]
  · rfl
  · intro x hx hP
    obtain ⟨ai, hai, rfl⟩ := List.mem_map.mp hx
    have ha : ai.1 ∈ Risch.Poly.yun A := List.fst_mem_of_mem_zipIdx hai
    have hmon := Risch.AlgC.F2.yun_monic_gen A hA _ ha
    have h0 : ai.1.natDegree = 0 := by simpa using hP
    simp [monic_one_of_natDegree hmon h0]

/-- `ofP` as a ring hom of `toPoly`. -/
noncomputable def ofPH (F : Type) [Field F] [DecidableEq F] : Polynomial F →+* Frac F :=
  Polynomial.eval₂RingHom Frac.C Frac.X

theorem ofP_eq_ofPH {F : Type} [Field F] [DecidableEq F] (p : Poly F) : Frac.ofP p = ofPH F (tp p) :=
  Frac.ofP_eq_eval₂ p

theorem ofP_sqfPieces {F : Type} [Field F] [DecidableEq F] [CharZero F] {A : Poly F} (hA : A ≠ 0)
    (hm : (tp A).Monic) : Frac.ofP A = ((sqfPieces A).map fun x => Frac.ofP x.1 ^ x.2).prod := by
  rw [ofP_eq_ofPH, sqfPieces_prod hA hm, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [ofP_eq_ofPH]

/-- **One level of `decompLv`**: a nonzero reduced fraction is its numerator's leading coefficient
times the numerator's monic Yun pieces over the denominator's. -/
theorem frac_decomp {F : Type} [Field F] [DecidableEq F] [CharZero F] (v : Frac F) (hv : v ≠ 0) :
    v.1.num.leadingCoeff ≠ 0 ∧
    (∀ x ∈ sqfPieces (CPolynomial.C v.1.num.leadingCoeff⁻¹ * v.1.num), GoodP x.1) ∧
    (∀ x ∈ sqfPieces v.1.den, GoodP x.1) ∧
    v = Frac.C v.1.num.leadingCoeff *
      ((sqfPieces (CPolynomial.C v.1.num.leadingCoeff⁻¹ * v.1.num)).map
        fun x => Frac.ofP x.1 ^ x.2).prod *
      ((sqfPieces v.1.den).map fun x => Frac.ofP x.1 ^ x.2).prod⁻¹ := by
  have hnum : v.1.num ≠ 0 := by
    intro h0
    apply hv
    rw [Frac.eq_num_div_den v, h0]
    simp [show Frac.ofP (0 : Poly F) = 0 from rfl]
  have hnum' : tp v.1.num ≠ 0 := Risch.Poly.toPoly_ne_zero hnum
  have hlc : v.1.num.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hnum'
  set M := CPolynomial.C v.1.num.leadingCoeff⁻¹ * v.1.num with hM
  have hMp : tp M = Polynomial.C v.1.num.leadingCoeff⁻¹ * tp v.1.num := by
    rw [hM, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  have hMm : (tp M).Monic := by
    rw [hMp]; exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [← CPolynomial.leadingCoeff_toPoly]; exact inv_mul_cancel₀ hlc)
  have hM0 : M ≠ 0 := Risch.Poly.ne_zero_of_toPoly_ne_zero hMm.ne_zero
  have hden : v.1.den ≠ 0 := v.1.den_ne_zero
  have hdm : (tp v.1.den).Monic := monic_of_bool v.2.1
  refine ⟨hlc, sqfPieces_good hM0, sqfPieces_good hden, ?_⟩
  rw [← ofP_sqfPieces hM0 hMm, ← ofP_sqfPieces hden hdm, ← Frac.ofP_C, ← Frac.ofP_mul]
  have : CPolynomial.C v.1.num.leadingCoeff * M = v.1.num := by
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hMp, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hlc, map_one, one_mul]
  rw [this, ← div_eq_mul_inv]
  exact Frac.eq_num_div_den v

theorem pv_self_zero (a : Poly K) : pv 0 (⟨0, a⟩ : Piece K) = Frac.ofP a := pieceLW_eval_self 0 a

theorem pv_self_succ (n : ℕ) (a : Poly (LvlK K n)) :
    pv (n + 1) (⟨n + 1, a⟩ : Piece K) = Frac.ofP a := pieceLW_eval_self (n + 1) a

/-- `frac_decomp` through a ring hom. -/
theorem frac_decomp_hom {F : Type} [Field F] [DecidableEq F] [CharZero F] (v : Frac F) (hv : v ≠ 0)
    {L : Type} [Field L] (ι : Frac F →+* L) :
    ι v = ι (Frac.C v.1.num.leadingCoeff) *
      (((sqfPieces (CPolynomial.C v.1.num.leadingCoeff⁻¹ * v.1.num)).map
        fun x => ι (Frac.ofP x.1) ^ (x.2 : ℤ)).prod *
      ((sqfPieces v.1.den).map fun x => ι (Frac.ofP x.1) ^ (-(x.2 : ℤ))).prod) := by
  obtain ⟨-, -, -, he⟩ := frac_decomp v hv
  conv_lhs => rw [he]
  simp only [map_mul, map_inv₀, map_list_prod, List.map_map, Function.comp_def, map_pow,
    zpow_neg, zpow_natCast]
  rw [prod_map_inv', mul_assoc]

/-- The identity, from fractions over level `n` to level `n + 1`. -/
def toLvlS (n : ℕ) : Frac (LvlK K n) →+* LvlK K (n + 1) := RingHom.id _

/-- The identity, from fractions over `K` to level `0`. -/
def toLvl0 : Frac K →+* LvlK K 0 := RingHom.id _

theorem pv_self_succ' (n : ℕ) (a : Poly (LvlK K n)) :
    pv (n + 1) (⟨n + 1, a⟩ : Piece K) = toLvlS n (Frac.ofP a) := pieceLW_eval_self (n + 1) a

theorem pv_self_zero' (a : Poly K) : pv 0 (⟨0, a⟩ : Piece K) = toLvl0 (Frac.ofP a) :=
  pieceLW_eval_self 0 a

/-- The conclusion of `decompLv_spec` at one level. -/
def DecompOK (n : ℕ) (v : LvlK K n) : Prop :=
  (∀ x ∈ (decompLv n v).1, x.1.1 ≤ n ∧ PGood x.1.1 x.1.2) ∧
    v = LvlK.cst n (decompLv n v).2 * ((decompLv n v).1.map fun x => pv n x.1 ^ x.2).prod

theorem decompLv_zero (f : Frac K) (hf : f ≠ 0) : DecompOK (K := K) 0 f := by
  obtain ⟨hlc, hgA, hgD, -⟩ := frac_decomp (F := K) f hf
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [decompLv, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨ae, hae, rfl⟩ | ⟨ae, hae, rfl⟩
    exacts [⟨le_rfl, hgA ae hae⟩, ⟨le_rfl, hgD ae hae⟩]
  · have he := frac_decomp_hom f hf (toLvl0 (K := K))
    simp only [decompLv, List.map_append, List.prod_append, List.map_map, Function.comp_def,
      pv_self_zero']
    exact he

theorem decompLv_succ (n : ℕ) (f : Frac (LvlK K n)) (hf : f ≠ 0)
    (ih : ∀ v : LvlK K n, v ≠ 0 → DecompOK n v) : DecompOK (K := K) (n + 1) f := by
  obtain ⟨hlc, hgA, hgD, -⟩ := frac_decomp (F := LvlK K n) f hf
  obtain ⟨ihg, ihe⟩ := ih _ hlc
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [decompLv, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨ae, hae, rfl⟩ | ⟨ae, hae, rfl⟩) | hx
    · exact ⟨le_rfl, hgA ae hae⟩
    · exact ⟨le_rfl, hgD ae hae⟩
    · exact ⟨(ihg x hx).1.trans (Nat.le_succ n), (ihg x hx).2⟩
  · have hr : ∀ x ∈ (decompLv n f.1.num.leadingCoeff).1,
        pv (n + 1) x.1 ^ x.2 = LvlK.up (pv n x.1 ^ x.2) := by
      intro x hx
      rw [pv_up x.1 (ihg x hx).1, map_zpow₀]
    have he := frac_decomp_hom f hf (toLvlS (K := K) n)
    have hC : toLvlS (K := K) n (Frac.C f.1.num.leadingCoeff) =
        LvlK.cst (n + 1) (decompLv n f.1.num.leadingCoeff).2 *
          LvlK.up ((decompLv n f.1.num.leadingCoeff).1.map fun x => pv n x.1 ^ x.2).prod := by
      change LvlK.up f.1.num.leadingCoeff = _
      conv_lhs => rw [ihe]
      rw [map_mul, LvlK.up_cst]
    rw [hC] at he
    simp only [decompLv, List.map_append, List.prod_append, List.map_map, Function.comp_def,
      pv_self_succ']
    rw [List.map_congr_left hr]
    have hup : ((decompLv n f.1.num.leadingCoeff).1.map fun a => LvlK.up (pv n a.1 ^ a.2)).prod =
        LvlK.up ((decompLv n f.1.num.leadingCoeff).1.map fun a => pv n a.1 ^ a.2).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [hup]
    change toLvlS n f = _
    rw [he]
    ring

/-- **TB-D5's factorization (L6).** `v = c · Π pᵢ^{eᵢ}` over `decompLv`'s pieces, each monic,
nonconstant and squarefree at a level `≤ n`. -/
theorem decompLv_spec : ∀ (n : ℕ) (v : LvlK K n), v ≠ 0 → DecompOK n v
  | 0, v, hv => decompLv_zero v hv
  | n + 1, v, hv => decompLv_succ n v hv (decompLv_spec n)

end Decomp

/-! ## One insertion: what the pushes cover -/

section Step

variable {F : Type} [Field F] [DecidableEq F]

local notation "tp" => CPolynomial.toPoly

theorem ld_listprod {M : Type} [Field M] (D : Derivation ℤ M M) {α : Type} (f : α → M) :
    ∀ l : List α, (∀ x ∈ l, f x ≠ 0) → D (l.map f).prod / (l.map f).prod = (l.map fun x => D (f x) / f x).sum
  | [], _ => by simp
  | x :: l, h => by
    have hl : ∀ y ∈ l, f y ≠ 0 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hp : (l.map f).prod ≠ 0 := List.prod_ne_zero fun h0 => by
      obtain ⟨y, hy, hy0⟩ := List.mem_map.mp h0; exact hl y hy hy0
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ld_mul D (h x (List.mem_cons_self ..)) hp, ld_listprod D f l hl]

theorem sum_sub_count {M : Type} [Field M] {α : Type} [BEq α] [LawfulBEq α] (S : M → Prop) (hS0 : S 0)
    (hSadd : ∀ a b, S a → S b → S (a + b)) (f : α → M) (w0 : α) :
    ∀ l : List α, (∀ x ∈ l, x = w0 ∨ S (f x)) → S ((l.map f).sum - (l.count w0 : M) * f w0)
  | [], _ => by simpa using hS0
  | x :: l, h => by
    have ih := sum_sub_count S hS0 hSadd f w0 l fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h x (List.mem_cons_self ..) with rfl | hx
    · simp only [List.map_cons, List.sum_cons, List.count_cons_self]
      push_cast
      convert ih using 1; ring
    · by_cases hxw : x = w0
      · subst hxw
        simp only [List.map_cons, List.sum_cons, List.count_cons_self]
        push_cast
        convert ih using 1; ring
      · rw [List.count_cons_of_ne hxw]
        simp only [List.map_cons, List.sum_cons]
        convert hSadd _ _ hx ih using 1; ring

variable (beq : Poly F → Poly F → Bool) (hbeq : ∀ a b, beq a b = true ↔ a = b)
include hbeq

/-- `splitIn`'s use of one insertion: the parts not covered, the witnesses, and the new level. -/
theorem step_struct (B : List (Poly F × Bool)) (p : Poly F) (hB : ∀ e ∈ B, GoodP e.1)
    (hC : B.Pairwise (fun a b => IsCoprime (tp a.1) (tp b.1))) (hpm : (tp p).Monic)
    (hps : Squarefree (tp p)) :
    let r := insertF B p
    let unc := r.2.2.filter fun q => (r.1.find? fun bc => beq bc.1 q).any (!·.2)
    let Bj := r.1.map fun bc =>
      if (r.2.2.any fun q => beq bc.1 q) || (r.2.1.any fun q => beq bc.1 q) then (bc.1, true) else bc
    (∀ e ∈ Bj, GoodP e.1) ∧ Bj.Pairwise (fun a b => IsCoprime (tp a.1) (tp b.1)) ∧
      (∀ w ∈ r.2.1 ++ unc, GoodP w) ∧ (∀ w ∈ r.2.1 ++ unc, w ∈ r.2.2) := by
  intro r unc Bj
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := insertF_ok B p hB hC hpm hps
  have hfst : ∀ bc : Poly F × Bool, (if (r.2.2.any fun q => beq bc.1 q) || (r.2.1.any fun q => beq bc.1 q)
      then (bc.1, true) else bc).1 = bc.1 := fun bc => by split_ifs <;> rfl
  have hsub : ∀ w ∈ r.2.1 ++ unc, w ∈ r.2.2 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact r5 w hw
    · exact (List.mem_filter.mp hw).1
  refine ⟨fun e he => ?_, ?_, fun w hw => ?_, hsub⟩
  · obtain ⟨bc, hbc, rfl⟩ := List.mem_map.mp he
    rw [hfst]; exact r1 bc hbc
  · rw [List.pairwise_map]
    exact r2.imp fun {a b} h => by rw [hfst, hfst]; exact h
  · obtain ⟨e, he, rfl⟩ := r6 w (hsub w hw)
    exact r1 e he

variable {M : Type} [Field M] (D : Derivation ℤ M M) (S : M → Prop) (hS0 : S 0)
  (hSadd : ∀ a b, S a → S b → S (a + b)) (hSneg : ∀ a, S a → S (-a))
  (hSdiv : ∀ (k : ℕ) a, 0 < k → S ((k : M) * a) → S a) (V : Polynomial F →+* M)
  (hV : ∀ a : Poly F, tp a ≠ 0 → V (tp a) ≠ 0)
include hS0 hSadd hSneg hSdiv hV

/-- **One insertion covers.** If the old covered entries and the pushed witnesses are covered, the
argument and every newly covered entry are; with one witness, the argument's coverage covers it. -/
theorem step_cover (B : List (Poly F × Bool)) (p : Poly F) (hB : ∀ e ∈ B, GoodP e.1)
    (hC : B.Pairwise (fun a b => IsCoprime (tp a.1) (tp b.1))) (hpm : (tp p).Monic)
    (hps : Squarefree (tp p))
    (hold : ∀ e ∈ B, e.2 = true → S (D (V (tp e.1)) / V (tp e.1))) :
    let r := insertF B p
    let unc := r.2.2.filter fun q => (r.1.find? fun bc => beq bc.1 q).any (!·.2)
    let Bj := r.1.map fun bc =>
      if (r.2.2.any fun q => beq bc.1 q) || (r.2.1.any fun q => beq bc.1 q) then (bc.1, true) else bc
    ((∀ w ∈ r.2.1 ++ unc, S (D (V (tp w)) / V (tp w))) →
        S (D (V (tp p)) / V (tp p)) ∧ ∀ e ∈ Bj, e.2 = true → S (D (V (tp e.1)) / V (tp e.1))) ∧
      (∀ w0, r.2.1 ++ unc = [w0] → S (D (V (tp p)) / V (tp p)) → S (D (V (tp w0)) / V (tp w0))) := by
  intro r unc Bj
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ : InsOK B p r := insertF_ok B p hB hC hpm hps
  obtain ⟨-, -, hwsG, hsub⟩ := step_struct beq hbeq B p hB hC hpm hps
  set Λ : Poly F → M := fun a => D (V (tp a)) / V (tp a) with hΛ
  have hSsub : ∀ a b, S a → S b → S (a - b) := fun a b ha hb => by
    rw [sub_eq_add_neg]; exact hSadd _ _ ha (hSneg _ hb)
  -- every part is pushed or was covered
  have hpart : ∀ x ∈ r.2.2, x ∈ r.2.1 ++ unc ∨ (x, true) ∈ B := by
    intro x hx
    rcases r7 x hx with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr h
    · refine .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, ?_⟩))
      obtain ⟨e, he, hex⟩ := r6 x hx
      cases hf : r.1.find? (fun bc => beq bc.1 x) with
      | none =>
        exact absurd hf (List.find?_isSome.mpr ⟨e, he, (hbeq _ _).mpr hex⟩ |> Option.isSome_iff_ne_none.mp)
      | some e' =>
        have he' := List.mem_of_find?_eq_some hf
        have hb := List.find?_some hf
        rw [hbeq] at hb
        simp [h e' he' hb]
  have hgoodp : ∀ x ∈ r.2.2, GoodP x := fun x hx => by
    obtain ⟨e, he, rfl⟩ := r6 x hx; exact r1 e he
  have hVp : ∀ x ∈ r.2.2, V (tp x) ≠ 0 := fun x hx => hV x (hgoodp x hx).ne_zero
  -- the argument's log-derivative is the sum over its parts
  have hsum : Λ p = (r.2.2.map Λ).sum := by
    have h1 : V (tp p) = (r.2.2.map fun x => V (tp x)).prod := by
      rw [r4, map_list_prod, List.map_map]; rfl
    simp only [hΛ]
    rw [h1, ld_listprod D (fun x => V (tp x)) _ hVp]
  refine ⟨fun hws => ⟨?_, ?_⟩, fun w0 hw0 hp => ?_⟩
  · change S (Λ p)
    rw [hsum]
    refine List.rec (motive := fun l => (∀ x ∈ l, x ∈ r.2.2) → S (l.map Λ).sum) (fun _ => hS0) ?_
      r.2.2 (fun x hx => hx)
    intro x l ih hl
    simp only [List.map_cons, List.sum_cons]
    refine hSadd _ _ ?_ (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rcases hpart x (hl x (List.mem_cons_self ..)) with h | h
    · exact hws x h
    · exact hold _ h rfl
  · intro e he het
    obtain ⟨bc, hbc, rfl⟩ := List.mem_map.mp he
    by_cases hm : ((r.2.2.any fun q => beq bc.1 q) || (r.2.1.any fun q => beq bc.1 q)) = true
    · rw [if_pos hm]
      simp only [Bool.or_eq_true, List.any_eq_true, hbeq] at hm
      rcases hm with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases hpart _ hx with h | h
        · exact hws _ h
        · exact hold (bc.1, true) h rfl
      · exact hws _ (List.mem_append_left _ hx)
    · rw [if_neg hm] at het ⊢
      rcases r8 bc hbc het with h | h | ⟨q, g, hq, hg, hqg⟩
      · exact hws _ (List.mem_append_left _ h)
      · exact hold (bc.1, true) h rfl
      · have hqG : GoodP q := hB _ hq
        have hgG : GoodP g := hgoodp g (r5 g hg)
        have hbG : GoodP bc.1 := r1 bc hbc
        have hl : Λ q = Λ g + Λ bc.1 := by
          simp only [hΛ]
          rw [hqg, map_mul, ld_mul D (hV g hgG.ne_zero) (hV _ hbG.ne_zero)]
        have : Λ bc.1 = Λ q - Λ g := by rw [hl]; ring
        change S (Λ bc.1)
        rw [this]
        exact hSsub _ _ (hold _ hq rfl) (hws g (List.mem_append_left _ hg))
  · -- one witness: it is a part, every other part was covered
    have hw0m : w0 ∈ r.2.2 := hsub w0 (by rw [hw0]; exact List.mem_singleton_self _)
    have hcnt := sum_sub_count S hS0 hSadd Λ w0 r.2.2 fun x hx => by
      rcases hpart x hx with h | h
      · rw [hw0] at h; exact .inl (List.mem_singleton.mp h)
      · exact .inr (hold _ h rfl)
    rw [← hsum] at hcnt
    have hk : 0 < r.2.2.count w0 := List.count_pos_iff.mpr hw0m
    refine hSdiv _ _ hk ?_
    have := hSsub _ _ hp hcnt
    change S (Λ p - _) at this
    convert this using 1
    simp only [hΛ, sub_sub_cancel]

end Step

/-! ## Levels: the base at one level, and `splitIn` -/

section Levels

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

local notation "tp" => CPolynomial.toPoly

/-- The base at one level is pairwise coprime. -/
def PPair : (j : ℕ) → List (PolyLv K j × Bool) → Prop
  | 0, L => L.Pairwise fun a b => IsCoprime (tp (show Poly K from a.1)) (tp (show Poly K from b.1))
  | j + 1, L => L.Pairwise fun a b =>
      IsCoprime (tp (show Poly (LvlK K j) from a.1)) (tp (show Poly (LvlK K j) from b.1))

/-- Monic and squarefree (an argument piece; nonconstant is not needed). -/
def PMS : (j : ℕ) → PolyLv K j → Prop
  | 0, a => (tp (show Poly K from a)).Monic ∧ Squarefree (tp (show Poly K from a))
  | j + 1, a => (tp (show Poly (LvlK K j) from a)).Monic ∧ Squarefree (tp (show Poly (LvlK K j) from a))

theorem PGood.pms : ∀ {j : ℕ} {a : PolyLv K j}, PGood j a → PMS j a
  | 0, _, h => ⟨h.1, h.2.2⟩
  | _ + 1, _, h => ⟨h.1, h.2.2⟩

theorem PolyLv.beq_iff : ∀ (j : ℕ) (a b : PolyLv K j), PolyLv.beq j a b = true ↔ a = b
  | 0, a, b => by unfold PolyLv.beq; exact decide_eq_true_iff
  | _ + 1, a, b => by unfold PolyLv.beq; exact decide_eq_true_iff

theorem levelV0 (n : ℕ) : ∃ V : Polynomial K →+* LvlK K n,
    (∀ a : Poly K, pv n (⟨0, a⟩ : Piece K) = V (tp a)) ∧ ∀ a : Poly K, tp a ≠ 0 → V (tp a) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := pieceLW_eval (K := K) (j := 0) (Nat.zero_le n)
  refine ⟨φ.comp (toLvl0.comp (ofPH K)), fun a => ?_, fun a ha => ?_⟩
  · exact (hφ a).trans (by simp only [RingHom.comp_apply, ← ofP_eq_ofPH]; rfl)
  · simp only [RingHom.comp_apply, ← ofP_eq_ofPH]
    rw [map_ne_zero]
    exact Frac.ofP_ne_zero (Risch.Poly.ne_zero_of_toPoly_ne_zero ha)

theorem levelVS (j n : ℕ) (h : j + 1 ≤ n) : ∃ V : Polynomial (LvlK K j) →+* LvlK K n,
    (∀ a : Poly (LvlK K j), pv n (⟨j + 1, a⟩ : Piece K) = V (tp a)) ∧
      ∀ a : Poly (LvlK K j), tp a ≠ 0 → V (tp a) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := pieceLW_eval (K := K) (j := j + 1) h
  refine ⟨φ.comp ((toLvlS j).comp (ofPH (LvlK K j))), fun a => ?_, fun a ha => ?_⟩
  · exact (hφ a).trans (by simp only [RingHom.comp_apply, ← ofP_eq_ofPH]; rfl)
  · simp only [RingHom.comp_apply, ← ofP_eq_ofPH]
    rw [map_ne_zero]
    exact Frac.ofP_ne_zero (Risch.Poly.ne_zero_of_toPoly_ne_zero ha)

/-- **One insertion at level `j`.** -/
theorem stepLv (j : ℕ) (L : List (PolyLv K j × Bool)) (a : PolyLv K j) (hL : ∀ e ∈ L, PGood j e.1)
    (hC : PPair j L) (ha : PMS j a) :
    let r := insertLv j L a
    let unc := r.2.2.filter fun q => (r.1.find? fun bc => PolyLv.beq j bc.1 q).any (!·.2)
    let Bj := r.1.map fun bc =>
      if (r.2.2.any fun q => PolyLv.beq j bc.1 q) || (r.2.1.any fun q => PolyLv.beq j bc.1 q)
      then (bc.1, true) else bc
    (∀ e ∈ Bj, PGood j e.1) ∧ PPair j Bj ∧ (∀ w ∈ r.2.1 ++ unc, PGood j w) ∧
    ∀ s : StC K, j ≤ s.n → (∀ e ∈ L, e.2 = true → Cov s ⟨j, e.1⟩) →
      ((∀ w ∈ r.2.1 ++ unc, Cov s ⟨j, w⟩) →
          Cov s ⟨j, a⟩ ∧ ∀ e ∈ Bj, e.2 = true → Cov s ⟨j, e.1⟩) ∧
        (∀ w0, r.2.1 ++ unc = [w0] → Cov s ⟨j, a⟩ → Cov s ⟨j, w0⟩) := by
  intro r unc Bj
  have hS0 := fun s : StC K => InSp.zero s.T
  cases j with
  | zero =>
    obtain ⟨g1, g2, g3, -⟩ := step_struct (F := K) (PolyLv.beq 0) (PolyLv.beq_iff 0) L a hL hC ha.1 ha.2
    refine ⟨g1, g2, g3, fun s hj hold => ?_⟩
    obtain ⟨V, hpv, hV⟩ := levelV0 (K := K) s.n
    have hcov : ∀ x : Poly K, Cov s ⟨0, x⟩ ↔ InSp s.T (s.T.D (V (tp x)) / V (tp x)) := fun x => by
      unfold Cov; rw [hpv]
    obtain ⟨c1, c2⟩ := step_cover (F := K) (PolyLv.beq 0) (PolyLv.beq_iff 0) s.T.D (InSp s.T)
      (InSp.zero s.T) (fun _ _ => InSp.add) (fun _ => InSp.neg) (fun _ _ hk => InSp.of_nmul hk) V hV
      L a hL hC ha.1 ha.2 (fun e he het => (hcov e.1).mp (hold e he het))
    refine ⟨fun hws => ?_, fun w0 hw0 hc => (hcov w0).mpr (c2 w0 hw0 ((hcov a).mp hc))⟩
    obtain ⟨d1, d2⟩ := c1 fun w hw => (hcov w).mp (hws w hw)
    exact ⟨(hcov a).mpr d1, fun e he het => (hcov e.1).mpr (d2 e he het)⟩
  | succ j =>
    obtain ⟨g1, g2, g3, -⟩ := step_struct (F := LvlK K j) (PolyLv.beq (j + 1)) (PolyLv.beq_iff (j + 1))
      L a hL hC ha.1 ha.2
    refine ⟨g1, g2, g3, fun s hj hold => ?_⟩
    obtain ⟨V, hpv, hV⟩ := levelVS (K := K) j s.n hj
    have hcov : ∀ x : Poly (LvlK K j), Cov s ⟨j + 1, x⟩ ↔
        InSp s.T (s.T.D (V (tp x)) / V (tp x)) := fun x => by
      unfold Cov; rw [hpv]
    obtain ⟨c1, c2⟩ := step_cover (F := LvlK K j) (PolyLv.beq (j + 1)) (PolyLv.beq_iff (j + 1))
      s.T.D (InSp s.T) (InSp.zero s.T) (fun _ _ => InSp.add) (fun _ => InSp.neg)
      (fun _ _ hk => InSp.of_nmul hk) V hV L a hL hC ha.1 ha.2
      (fun e he het => (hcov e.1).mp (hold e he het))
    refine ⟨fun hws => ?_, fun w0 hw0 hc => (hcov w0).mpr (c2 w0 hw0 ((hcov a).mp hc))⟩
    obtain ⟨d1, d2⟩ := c1 fun w hw => (hcov w).mp (hws w hw)
    exact ⟨(hcov a).mpr d1, fun e he het => (hcov e.1).mpr (d2 e he het)⟩

theorem mem_baseAt {B : List (Piece K × Bool)} {j : ℕ} {a : PolyLv K j} {f : Bool} :
    (a, f) ∈ baseAt B j ↔ ((⟨j, a⟩ : Piece K), f) ∈ B := by
  unfold baseAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨j', a'⟩, f'⟩, hpc, hs⟩
    by_cases h : j' = j
    · subst h
      simp only [dite_true, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact hpc
    · simp [h] at hs
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_setAt {B : List (Piece K × Bool)} {j : ℕ} {L : List (PolyLv K j × Bool)}
    {pc : Piece K × Bool} :
    pc ∈ setAt B j L ↔ (pc ∈ B ∧ pc.1.1 ≠ j) ∨ ∃ e ∈ L, pc = ((⟨j, e.1⟩ : Piece K), e.2) := by
  unfold setAt
  simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq, ne_eq]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · exact .inl h
    · exact .inr ⟨e, he, rfl⟩
  · rintro (h | ⟨e, he, rfl⟩)
    · exact .inl h
    · exact .inr ⟨e, he, rfl⟩

theorem baseAt_map_self (j : ℕ) (L : List (PolyLv K j × Bool)) :
    baseAt (L.map fun ac => ((⟨j, ac.1⟩ : Piece K), ac.2)) j = L := by
  unfold baseAt
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.filterMap_cons, ih]

theorem baseAt_map_ne {i j : ℕ} (h : i ≠ j) (L : List (PolyLv K j × Bool)) :
    baseAt (L.map fun ac => ((⟨j, ac.1⟩ : Piece K), ac.2)) i = [] := by
  unfold baseAt
  rw [List.filterMap_map, List.filterMap_eq_nil_iff]
  intro a _
  simp [Ne.symm h]

theorem baseAt_filter_ne (B : List (Piece K × Bool)) (j : ℕ) :
    baseAt (B.filter fun pc => pc.1.1 ≠ j) j = [] := by
  unfold baseAt
  rw [List.filterMap_eq_nil_iff]
  intro pc hpc
  have := (List.mem_filter.mp hpc).2
  simp only [ne_eq, decide_eq_true_eq] at this
  simp [this]

theorem baseAt_filter_of_ne {i j : ℕ} (h : i ≠ j) (B : List (Piece K × Bool)) :
    baseAt (B.filter fun pc => pc.1.1 ≠ j) i = baseAt B i := by
  unfold baseAt
  induction B with
  | nil => rfl
  | cons pc B ih =>
    by_cases hj : pc.1.1 = j
    · have : pc.1.1 ≠ i := by rw [hj]; exact Ne.symm h
      rw [List.filter_cons_of_neg (by simp [hj]), ih, List.filterMap_cons, dif_neg this]
    · rw [List.filter_cons_of_pos (by simp [hj]), List.filterMap_cons, List.filterMap_cons, ih]

theorem baseAt_setAt_self (B : List (Piece K × Bool)) (j : ℕ) (L : List (PolyLv K j × Bool)) :
    baseAt (setAt B j L) j = L := by
  unfold setAt
  rw [show ∀ X Y : List (Piece K × Bool), baseAt (X ++ Y) j = baseAt X j ++ baseAt Y j from
    fun X Y => List.filterMap_append, baseAt_filter_ne, baseAt_map_self, List.nil_append]

theorem baseAt_setAt_ne {i j : ℕ} (h : i ≠ j) (B : List (Piece K × Bool)) (L : List (PolyLv K j × Bool)) :
    baseAt (setAt B j L) i = baseAt B i := by
  unfold setAt
  rw [show ∀ X Y : List (Piece K × Bool), baseAt (X ++ Y) i = baseAt X i ++ baseAt Y i from
    fun X Y => List.filterMap_append, baseAt_filter_of_ne h, baseAt_map_ne h, List.append_nil]

/-- **The base invariant's shape**: every piece at a level `≤ N`, monic, nonconstant and
squarefree; each level pairwise coprime. -/
def BaseOK (N : ℕ) (B : List (Piece K × Bool)) : Prop :=
  (∀ pc ∈ B, pc.1.1 ≤ N ∧ PGood pc.1.1 pc.1.2) ∧ ∀ j, PPair j (baseAt B j)

/-- **The base invariant's coverage**: every piece flagged covered is covered. -/
def BCov (s : StC K) (B : List (Piece K × Bool)) : Prop := ∀ pc ∈ B, pc.2 = true → Cov s pc.1

theorem BaseOK.nil (N : ℕ) : BaseOK N ([] : List (Piece K × Bool)) :=
  ⟨by simp, fun j => by cases j <;> exact List.Pairwise.nil⟩

theorem BCov.nil (s : StC K) : BCov s ([] : List (Piece K × Bool)) := fun _ h => absurd h (List.not_mem_nil)

theorem BaseOK.mono {N N' : ℕ} (h : N ≤ N') {B : List (Piece K × Bool)} (hB : BaseOK N B) :
    BaseOK N' B :=
  ⟨fun pc hpc => ⟨(hB.1 pc hpc).1.trans h, (hB.1 pc hpc).2⟩, hB.2⟩

theorem BCov.ext {s s' : StC K} (h : Ext s s') {B : List (Piece K × Bool)} (hB : BaseOK s.n B)
    (hc : BCov s B) : BCov s' B :=
  fun pc hpc het => h.cov (hB.1 pc hpc).1 (hc pc hpc het)

/-- **`splitIn` (L6).** The new base keeps the invariant's shape; the witnesses are pieces; if the
witnesses are covered, so are the new base's covered pieces and every inserted piece; with one
piece and one witness, the piece's coverage covers the witness. -/
theorem splitIn_ok (N : ℕ) : ∀ (ps : List (Piece K × ℤ)) (B : List (Piece K × Bool)),
    BaseOK N B → (∀ x ∈ ps, x.1.1 ≤ N ∧ PGood x.1.1 x.1.2) →
    BaseOK N (splitIn B ps).1 ∧ ∃ wsP : List (Piece K),
      (splitIn B ps).2 = wsP.map (fun pc => pieceLW pc.1 pc.2) ∧
      (∀ pc ∈ wsP, pc.1 ≤ N ∧ PGood pc.1 pc.2) ∧
      ∀ s : StC K, N ≤ s.n → BCov s B →
        ((∀ pc ∈ wsP, Cov s pc) → BCov s (splitIn B ps).1 ∧ ∀ x ∈ ps, Cov s x.1) ∧
        (∀ x w0, ps = [x] → wsP = [w0] → Cov s x.1 → Cov s w0)
  | [], B, hB, _ => ⟨hB, [], rfl, by simp, fun s _ hc => ⟨fun _ => ⟨hc, by simp⟩, by simp⟩⟩
  | (⟨j, a⟩, e) :: ps, B, hB, hps => by
    obtain ⟨hpj, hpg⟩ := hps _ (List.mem_cons_self ..)
    have hps' : ∀ x ∈ ps, x.1.1 ≤ N ∧ PGood x.1.1 x.1.2 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hL : ∀ e ∈ baseAt B j, PGood j e.1 := fun e he =>
      (hB.1 _ (mem_baseAt.mp (show (e.1, e.2) ∈ baseAt B j from he))).2
    have hstep := stepLv j (baseAt B j) a hL (hB.2 j) hpg.pms
    dsimp only at hstep
    simp only [splitIn]
    generalize insertLv j (baseAt B j) a = r at hstep ⊢
    obtain ⟨g1, g2, g3, gc⟩ := hstep
    generalize hBj : (List.map (fun bc => if ((r.2.2.any fun q => PolyLv.beq j bc.1 q) ||
      r.2.1.any fun q => PolyLv.beq j bc.1 q) = true then (bc.1, true) else bc) r.1) = Bj at g1 g2 gc ⊢
    generalize hws : r.2.1 ++ List.filter (fun q => Option.any (fun x => !x.2)
      (List.find? (fun bc => PolyLv.beq j bc.1 q) r.1)) r.2.2 = ws at g3 gc ⊢
    have hB' : BaseOK N (setAt B j Bj) := by
      refine ⟨fun pc hpc => ?_, fun i => ?_⟩
      · rcases mem_setAt.mp hpc with ⟨h, -⟩ | ⟨e', he', rfl⟩
        · exact hB.1 pc h
        · exact ⟨hpj, g1 e' he'⟩
      · by_cases hij : i = j
        · subst hij; rw [baseAt_setAt_self]; exact g2
        · rw [baseAt_setAt_ne hij]; exact hB.2 i
    obtain ⟨hBr, wsP', hws', hgood', hcov'⟩ := splitIn_ok N ps (setAt B j Bj) hB' hps'
    refine ⟨hBr, ws.map (fun w => (⟨j, w⟩ : Piece K)) ++ wsP', ?_, ?_, ?_⟩
    · rw [hws', List.map_append, List.map_map]; rfl
    · intro pc hpc
      rcases List.mem_append.mp hpc with hpc | hpc
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpc
        exact ⟨hpj, g3 w hw⟩
      · exact hgood' pc hpc
    · intro s hN hc
      have hold : ∀ e ∈ baseAt B j, e.2 = true → Cov s ⟨j, e.1⟩ := fun e he het =>
        hc _ (mem_baseAt.mp (show (e.1, e.2) ∈ baseAt B j from he)) het
      obtain ⟨gcA, gcB⟩ := gc s (hpj.trans hN) hold
      have hcS : (∀ w ∈ ws, Cov s ⟨j, w⟩) → BCov s (setAt B j Bj) := fun hw pc hpc het => by
        rcases mem_setAt.mp hpc with ⟨h, -⟩ | ⟨e', he', rfl⟩
        · exact hc pc h het
        · exact (gcA hw).2 e' he' het
      refine ⟨fun hall => ?_, fun x w0 hx hw0 hcx => ?_⟩
      · have hw : ∀ w ∈ ws, Cov s ⟨j, w⟩ := fun w hw =>
          hall _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
        obtain ⟨h1, h2⟩ := (hcov' s hN (hcS hw)).1 fun pc hpc => hall pc (List.mem_append_right _ hpc)
        refine ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (gcA hw).1
        · exact h2 x hx
      · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hx
        have hP : wsP' = [] := by
          have : (splitIn (setAt B j Bj) []).2 = [] := rfl
          rw [hws'] at this; exact List.map_eq_nil_iff.mp this
        subst hP
        rw [List.append_nil] at hw0
        obtain ⟨w, rfl⟩ : ∃ w, ws = [w] := by
          rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩
          · simp at hw0
          · exact ⟨w, rfl⟩
          · simp at hw0
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw0
        subst hw0
        exact gcB w rfl hcx

end Levels

/-! ## The split's witness pushes, and L6 -/

section Push

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

local notation "tp" => CPolynomial.toPoly

theorem pv_ne_zero {n : ℕ} {pc : Piece K} (h : pc.1 ≤ n) (hg : PGood pc.1 pc.2) : pv n pc ≠ 0 := by
  obtain ⟨j, a⟩ := pc
  cases j with
  | zero =>
    obtain ⟨V, hpv, hV⟩ := levelV0 (K := K) n
    exact fun h0 => hV a (GoodP.ne_zero hg) ((hpv a).symm.trans h0)
  | succ j =>
    obtain ⟨V, hpv, hV⟩ := levelVS (K := K) j n h
    exact fun h0 => hV a (GoodP.ne_zero hg) ((hpv a).symm.trans h0)

/-- The split's witness push (`bstep`'s fold step, verbatim). -/
def pushF (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ) (rn : BRun K) :
    BR K₀ K → LW K → BR K₀ K := fun acc u => match acc with
  | .go bb =>
    let uv : LvlK K bb.s.n := u.eval bb.s.n
    if uv = 0 then acc else
    match spanQS bb.s.T.w (bb.s.T.D uv / uv) with
    | some _ => acc
    | none =>
      let a0 := (u.mapO cf.ops.back).map fun u0 => (AnnC.genW u0 0)
      match visitC cf.σ bb.L sub bb.s p (.genW u (lookD rn.shift p 0)) with
      | .ok s' =>
        let m0' : Option (Mirror K₀) := do
          let (s0, an0, L0) ← bb.m0
          let a0 ← a0
          match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
          | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
          | .error _ => none
        .go ⟨s', bb.anns ++ [(p, AnnC.genW u (lookD rn.shift p 0))], bb.L, bb.epos,
          bb.isExp ++ [false], bb.gpos ++ [p], bb.ev, m0', bb.base⟩
      | .error m => .fail (.internal m) bb
  | r => r

/-- A fold whose steps extend the state and cover their piece covers every piece. -/
theorem fold_cov (f : BR K₀ K → LW K → BR K₀ K)
    (hstep : ∀ (bb : BSt K₀ K) (pc : Piece K), pc.1 ≤ bb.s.n → PGood pc.1 pc.2 →
      ∃ bb', f (.go bb) (pieceLW pc.1 pc.2) = .go bb' ∧ Ext bb.s bb'.s ∧ bb'.base = bb.base ∧
        bb'.L = bb.L ∧ Cov bb'.s pc) :
    ∀ (wsP : List (Piece K)) (b0 : BSt K₀ K), (∀ pc ∈ wsP, pc.1 ≤ b0.s.n ∧ PGood pc.1 pc.2) →
      ∃ bb, (wsP.map fun pc => pieceLW pc.1 pc.2).foldl f (.go b0) = .go bb ∧ Ext b0.s bb.s ∧
        bb.base = b0.base ∧ bb.L = b0.L ∧ ∀ pc ∈ wsP, Cov bb.s pc
  | [], b0, _ => ⟨b0, rfl, Ext.refl _, rfl, rfl, by simp⟩
  | pc :: ws, b0, hw => by
    obtain ⟨hl, hg⟩ := hw pc (List.mem_cons_self ..)
    obtain ⟨b1, hb1, hext, hbase, hL, hcov⟩ := hstep b0 pc hl hg
    obtain ⟨bb, hbb, hext', hbase', hL', hcov'⟩ := fold_cov f hstep ws b1 fun pc' h' =>
      ⟨((hw pc' (List.mem_cons_of_mem _ h')).1).trans hext.1, (hw pc' (List.mem_cons_of_mem _ h')).2⟩
    refine ⟨bb, ?_, hext.trans hext', hbase'.trans hbase, hL'.trans hL, fun pc' h' => ?_⟩
    · simp only [List.map_cons, List.foldl_cons, hb1, hbb]
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact hext'.cov (hl.trans hext.1) hcov
      · exact hcov' pc' h'

theorem pushF_step (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ)
    (rn : BRun K) (bb : BSt K₀ K) (pc : Piece K) (hl : pc.1 ≤ bb.s.n) (hg : PGood pc.1 pc.2) :
    ∃ bb', pushF cf sub sub0 p rn (.go bb) (pieceLW pc.1 pc.2) = .go bb' ∧ Ext bb.s bb'.s ∧
      bb'.base = bb.base ∧ bb'.L = bb.L ∧ Cov bb'.s pc := by
  have hne : (pieceLW pc.1 pc.2).eval bb.s.n ≠ 0 := pv_ne_zero hl hg
  unfold pushF
  dsimp only
  rw [if_neg hne]
  cases hs : spanQS bb.s.T.w (bb.s.T.D ((pieceLW pc.1 pc.2).eval bb.s.n) /
      (pieceLW pc.1 pc.2).eval bb.s.n) with
  | some r =>
    refine ⟨bb, rfl, Ext.refl _, rfl, rfl, ?_⟩
    exact (InSp_iff _ _).mp (by unfold pv; rw [hs]; rfl)
  | none =>
    dsimp only
    have hvis : visitC cf.σ bb.L sub bb.s p (.genW (pieceLW pc.1 pc.2) (lookD rn.shift p 0)) =
        .ok (bb.s.pushW (.log (pv bb.s.n pc) hne) (lookD rn.shift p 0)) := by
      simp only [visitC, hne, pure, Except.pure, dite_false]
      rfl
    rw [hvis]
    exact ⟨_, rfl, Ext.pushW _ _ _, rfl, rfl, cov_pushW _ _ hl hne _⟩

theorem push_fold (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ)
    (rn : BRun K) (wsP : List (Piece K)) (b0 : BSt K₀ K)
    (hw : ∀ pc ∈ wsP, pc.1 ≤ b0.s.n ∧ PGood pc.1 pc.2) :
    ∃ bb, (wsP.map fun pc => pieceLW pc.1 pc.2).foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb ∧
      Ext b0.s bb.s ∧ bb.base = b0.base ∧ bb.L = b0.L ∧ ∀ pc ∈ wsP, Cov bb.s pc :=
  fold_cov _ (pushF_step cf sub sub0 p rn) wsP b0 hw

/-- **L6.** After the split's witness pushes, the log argument's log-derivative is in the span,
and the base invariant holds at the new state. -/
theorem split_cover (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ)
    (rn : BRun K) (b : BSt K₀ K) (hB : BaseOK b.s.n b.base) (hc : BCov b.s b.base)
    (v : LvlK K b.s.n) (hv0 : v ≠ 0) (q : ℕ) (hq : b.s.get q = some v) :
    ∃ bb, ((splitIn b.base (decompLv b.s.n v).1).2).foldl (pushF cf sub sub0 p rn)
        (.go ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0,
          (splitIn b.base (decompLv b.s.n v).1).1⟩) = .go bb ∧
      Ext b.s bb.s ∧ bb.base = (splitIn b.base (decompLv b.s.n v).1).1 ∧ bb.L = b.L ∧
      BaseOK bb.s.n bb.base ∧ BCov bb.s bb.base ∧
      ∃ v', bb.s.get q = some v' ∧ v' ≠ 0 ∧ InSp bb.s.T (bb.s.T.D v' / v') := by
  obtain ⟨hpcs, hveq⟩ := decompLv_spec b.s.n v hv0
  obtain ⟨hBs, wsP, hwsP, hgood, hcovS⟩ := splitIn_ok b.s.n _ b.base hB hpcs
  rw [hwsP]
  obtain ⟨bb, hbb, hext, hbase, hL, hcovW⟩ := push_fold cf sub sub0 p rn wsP
    ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0, (splitIn b.base (decompLv b.s.n v).1).1⟩
    hgood
  change Ext b.s bb.s at hext
  have hcov2 := (hcovS bb.s hext.1 (hc.ext hext hB)).1 hcovW
  refine ⟨bb, hbb, hext, hbase, hL, ?_, ?_, ?_⟩
  · rw [hbase]; exact hBs.mono hext.1
  · rw [hbase]; exact hcov2.1
  · obtain ⟨hn, ψ, h1, -, h3, h4⟩ := hext
    refine ⟨ψ v, h4 q v hq, (map_ne_zero ψ).mpr hv0, ?_⟩
    set dc := decompLv b.s.n v with hdc
    have hpv : ∀ x ∈ dc.1, ψ (pv b.s.n x.1 ^ x.2) = pv bb.s.n x.1 ^ x.2 := fun x hx => by
      rw [map_zpow₀, h3 x.1 (hpcs x hx).1]
    have hψv : ψ v = ψ (LvlK.cst b.s.n dc.2) *
        ((dc.1.map fun x => (pv bb.s.n x.1, x.2)).map fun y => y.1 ^ y.2).prod := by
      conv_lhs => rw [hveq]
      rw [map_mul, map_list_prod, List.map_map, List.map_map]
      congr 2
      exact List.map_congr_left hpv
    have hA : ψ (LvlK.cst b.s.n dc.2) ≠ 0 := by
      intro h0
      apply (map_ne_zero ψ).mpr hv0
      rw [hψv, h0, zero_mul]
    have hnz : ∀ y ∈ dc.1.map fun x => (pv bb.s.n x.1, x.2), y.1 ≠ 0 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact pv_ne_zero ((hpcs x hx).1.trans hn) (hpcs x hx).2
    have hP : ((dc.1.map fun x => (pv bb.s.n x.1, x.2)).map fun y => y.1 ^ y.2).prod ≠ 0 :=
      List.prod_ne_zero fun h0 => by
        obtain ⟨y, hy, hy0⟩ := List.mem_map.mp h0
        exact zpow_ne_zero _ (hnz y hy) hy0
    rw [hψv, ld_mul _ hA hP, h1, Risch.StructureK.D_cst, map_zero, zero_div, zero_add,
      ld_prod _ _ hnz, List.map_map]
    refine InSp.sum _ _ fun x hx => ?_
    exact (hcov2.2 x hx).zmul x.2

theorem baseAt_append (B B' : List (Piece K × Bool)) (j : ℕ) :
    baseAt (B ++ B') j = baseAt B j ++ baseAt B' j := List.filterMap_append

theorem baseAt_of_lt {B : List (Piece K × Bool)} {j : ℕ} (h : ∀ pc ∈ B, pc.1.1 < j) :
    baseAt B j = [] := by
  unfold baseAt
  rw [List.filterMap_eq_nil_iff]
  intro pc hpc
  have := h pc hpc
  simp [Nat.ne_of_lt this]

theorem baseAt_single_ne {i j : ℕ} (h : i ≠ j) (a : PolyLv K j) (f : Bool) :
    baseAt [((⟨j, a⟩ : Piece K), f)] i = [] := by
  simp [baseAt, Ne.symm h]

/-- (the exp branch) The new exp generator's radical `t` is a covered piece of the new level. -/
theorem exp_X_ok (s : StC K) (B : List (Piece K × Bool)) (hB : BaseOK s.n B) (hc : BCov s B)
    (arg : LvlK K s.n) (p : ℕ) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) :
    BaseOK (s.push (.exp arg) p 0 f).n (B ++ [((⟨s.n + 1, (CPolynomial.X : Poly (LvlK K s.n))⟩ : Piece K), true)]) ∧
      BCov (s.push (.exp arg) p 0 f) (B ++ [((⟨s.n + 1, (CPolynomial.X : Poly (LvlK K s.n))⟩ : Piece K), true)]) := by
  have hext := Ext.push s (.exp arg) p 0 f
  have hX : PGood (s.n + 1) (CPolynomial.X : Poly (LvlK K s.n)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [CPolynomial.X_toPoly]; exact Polynomial.monic_X
    · rw [CPolynomial.X_toPoly, Polynomial.natDegree_X]; exact Nat.one_pos
    · rw [CPolynomial.X_toPoly]; exact Polynomial.irreducible_X.squarefree
  refine ⟨⟨fun pc hpc => ?_, fun j => ?_⟩, fun pc hpc het => ?_⟩
  · rcases List.mem_append.mp hpc with hpc | hpc
    · exact ⟨(hB.1 pc hpc).1.trans hext.1, (hB.1 pc hpc).2⟩
    · rw [List.mem_singleton.mp hpc]; exact ⟨le_rfl, hX⟩
  · rw [baseAt_append]
    by_cases hj : j = s.n + 1
    · subst hj
      rw [baseAt_of_lt fun pc hpc => Nat.lt_succ_of_le (hB.1 pc hpc).1, List.nil_append]
      change PPair (s.n + 1) (baseAt [((⟨s.n + 1, (CPolynomial.X : Poly (LvlK K s.n))⟩ : Piece K), true)] (s.n + 1))
      rw [show baseAt [((⟨s.n + 1, (CPolynomial.X : Poly (LvlK K s.n))⟩ : Piece K), true)] (s.n + 1) =
          [((CPolynomial.X : Poly (LvlK K s.n)), true)] from by simp [baseAt]; rfl]
      exact List.pairwise_singleton _ _
    · have h0 : baseAt [((⟨s.n + 1, (CPolynomial.X : Poly (LvlK K s.n))⟩ : Piece K), true)] j = [] := by
        simp [baseAt, Ne.symm hj]
      rw [h0, List.append_nil]; exact hB.2 j
  · rcases List.mem_append.mp hpc with hpc | hpc
    · exact hext.cov (hB.1 pc hpc).1 (hc pc hpc het)
    · rw [List.mem_singleton.mp hpc]
      unfold Cov
      change InSp (s.T.snoc (.exp arg))
        ((s.T.snoc (.exp arg)).D (pv (s.n + 1) ⟨s.n + 1, CPolynomial.X⟩) / pv (s.n + 1) ⟨s.n + 1, CPolynomial.X⟩)
      rw [show pv (s.n + 1) (⟨s.n + 1, CPolynomial.X⟩ : Piece K) = LvlK.t s.n from pieceLW_eval_self _ _,
        TowerK.D_exp_t]
      convert InSp.exp_last s.T arg using 1
      have ht : (LvlK.t s.n : LvlK K (s.n + 1)) ≠ 0 := LvlK.t_ne_zero s.n
      have key : ∀ A : LvlK K (s.n + 1), A * LvlK.t s.n / LvlK.t s.n = A := fun A =>
        mul_div_cancel_right₀ A ht
      exact key _

/-- (the single-piece split) The argument itself is the new log generator. -/
theorem single_cover (s : StC K) (B : List (Piece K × Bool)) (hB : BaseOK s.n B) (hc : BCov s B)
    (v : LvlK K s.n) (hv0 : v ≠ 0) (pc : Piece K) (hdc : (decompLv s.n v).1 = [(pc, 1)])
    (w : LW K) (hsp : (splitIn B (decompLv s.n v).1).2 = [w]) (p : ℕ) (hh : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) :
    BaseOK (s.push (.log v hv0) p hh f).n (splitIn B (decompLv s.n v).1).1 ∧
      BCov (s.push (.log v hv0) p hh f) (splitIn B (decompLv s.n v).1).1 := by
  have hext := Ext.push s (.log v hv0) p hh f
  obtain ⟨hpcs, hveq⟩ := decompLv_spec s.n v hv0
  obtain ⟨hBs, wsP, hwsP, hgood, hcovS⟩ := splitIn_ok s.n _ B hB hpcs
  obtain ⟨hcov1, hcov2⟩ := hcovS _ hext.1 (hc.ext hext hB)
  have hpc : pc.1 ≤ s.n ∧ PGood pc.1 pc.2 := hpcs (pc, 1) (by rw [hdc]; exact List.mem_singleton_self _)
  -- the piece is covered: its log-derivative is the argument's
  have hcpc : Cov (s.push (.log v hv0) p hh f) pc := by
    unfold Cov
    change InSp (s.T.snoc (.log v hv0))
      ((s.T.snoc (.log v hv0)).D (pv (s.n + 1) pc) / pv (s.n + 1) pc)
    rw [pv_up pc hpc.1, TowerK.D_up, ← map_div₀]
    have hld : s.T.D (pv s.n pc) / pv s.n pc = s.T.D v / v := by
      have hne := pv_ne_zero hpc.1 hpc.2
      have hA : LvlK.cst s.n (decompLv s.n v).2 ≠ 0 := by
        intro h0; apply hv0; rw [hveq, h0, zero_mul]
      conv_rhs => rw [hveq]
      rw [hdc]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one]
      rw [ld_mul _ hA hne, Risch.StructureK.D_cst, zero_div, zero_add]
    rw [hld]
    exact InSp.log_last _ _ _
  obtain ⟨w0, rfl⟩ : ∃ w0, wsP = [w0] := by
    rw [hwsP] at hsp
    rcases wsP with _ | ⟨w0, _ | ⟨w1, ws⟩⟩
    · simp at hsp
    · exact ⟨w0, rfl⟩
    · simp at hsp
  have hw0 := hcov2 (pc, 1) w0 hdc rfl hcpc
  refine ⟨hBs.mono hext.1, (hcov1 fun x hx => ?_).1⟩
  rw [List.mem_singleton.mp hx]; exact hw0

end Push

end Risch.TB
