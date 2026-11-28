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

end Risch.TB
