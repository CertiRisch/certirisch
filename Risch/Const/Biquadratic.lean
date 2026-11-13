import Risch.Const.Quadratic
import Risch.TowerK.Algebraic
import Risch.Tor.Embed

/-!
# Biquadratic constant fields `ℚ(√a, √b)` (ADR 0021, signed off 2026-11-11 as draft v2; stage S1)

Appendix A of ADR 0021, verbatim below this header (definitions B1–B5, the proved lemmas), with
the statements Q1–Q8 and Q6a proved.

* **B1** `BQ a b = ℚ(√a)(√b)`: Mathlib's computable `QuadraticAlgebra (QF a) b 0`, a field under
  `Fact (¬ IsSquare a)` and `Fact (¬ IsSquare (b : QF a))` (`QuadraticAlgebra.instField`).
* **B2** `ratNonSquareB`, `checkBQ`: `a`, `b` and `a·b` non-squares in `ℚ` (decided on numerator
  and denominator, as `QF.fact_not_isSquare`). `checkBQ` is the non-square check (`a`, `b`) and
  the independence check (`a·b`: `ℚ(√a) ≠ ℚ(√b)`).
* **B3** `ConstCoords (BQ a b)`: four `ℚ`-coordinates `(re.re, re.im, im.re, im.im)`.
* **B4** `BQ.lift`: the embedding `√a ↦ ra`, `√b ↦ rb` into any field of characteristic 0 with
  `ra² = a`, `rb² = b`.
* **B5** `pIntBQ`, `redBQ`, `checkSplit`: a degree-1 prime `𝔭 = (p, √a − sa, √b − sb)`: `p` an
  odd prime, `a`, `b` `p`-adic units, `sa² ≡ a`, `sb² ≡ b (mod p)`; the reduction of an element
  with `p`-integral coordinates, `u₀ + u₁sa + u₂sb + u₃sa·sb (mod p)`.

The draft imported `Risch.M2I.Run` for Appendix B's path test; the library file does not need it
(`Test/BQChecks.lean` imports it).
-/

namespace Risch

open Risch.Tor

/-! ## B1: the field -/

/-- **B1.** `ℚ(√a, √b)` as `ℚ(√a)[ω]/(ω² − b)`. -/
abbrev BQ (a b : ℚ) : Type := QuadraticAlgebra (QF a) ⟨b, 0⟩ 0

variable {a b : ℚ}

/-- `√a` and `√b` in `BQ a b`. -/
def BQ.ωa : BQ a b := ⟨QF.ω a, 0⟩
def BQ.ωb : BQ a b := ⟨0, 1⟩

/-- The element `u₀ + u₁√a + u₂√b + u₃√a√b`. -/
def BQ.mk4 (u₀ u₁ u₂ u₃ : ℚ) : BQ a b := ⟨⟨u₀, u₁⟩, ⟨u₂, u₃⟩⟩

/-- Its four rational coordinates in the basis `(1, √a, √b, √a√b)`. -/
def BQ.coords4 (z : BQ a b) : Fin 4 → ℚ := ![z.re.re, z.re.im, z.im.re, z.im.im]

/-! ## B2: the non-square and independence checks -/

/-- **B2.** `q` is not a square in `ℚ`, decided on numerator and denominator. -/
def ratNonSquareB (q : ℚ) : Bool := !(decide (IsSquare q.num) && decide (IsSquare (q.den : ℤ)))

/-- **B2.** `a`, `b`, `a·b` are non-squares: `ℚ(√a, √b)` has degree 4. -/
def checkBQ (a b : ℚ) : Bool := ratNonSquareB a && ratNonSquareB b && ratNonSquareB (a * b)

/-! ## B3: rational coordinates -/

/-- **B3.** The coordinates are additive (proved; review L-3). -/
theorem BQ.coords4_add (x y : BQ a b) : BQ.coords4 (x + y) = BQ.coords4 x + BQ.coords4 y := by
  funext i; fin_cases i <;> simp [BQ.coords4]

/-- **B3.** The coordinates are `ℚ`-linear (proved; review L-3). -/
theorem BQ.coords4_ratMul [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] (q : ℚ)
    (x : BQ a b) : BQ.coords4 ((q : BQ a b) * x) = q • BQ.coords4 x := by
  have h1 : ((q : BQ a b)) = ⟨⟨q, 0⟩, 0⟩ := by ext <;> rfl
  have h2 : (q : BQ a b) * x = ⟨⟨q * x.re.re, q * x.re.im⟩, ⟨q * x.im.re, q * x.im.im⟩⟩ := by
    rw [h1]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring_nf <;> simp
  funext i
  rw [h2]
  fin_cases i <;> rfl

/-- **B3.** The coordinates are injective (proved; review L-3). -/
theorem BQ.coords4_eq_zero (x : BQ a b) (h : BQ.coords4 x = 0) : x = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [BQ.coords4] at h0 h1 h2 h3
  exact QuadraticAlgebra.ext (QuadraticAlgebra.ext h0 h1) (QuadraticAlgebra.ext h2 h3)

/-- **B3.** Four coordinates (ADR 0018's Tc2 class). -/
instance [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] : ConstCoords (BQ a b) where
  dim := 4
  coords := BQ.coords4
  coords_add := BQ.coords4_add
  coords_ratMul := BQ.coords4_ratMul
  coords_eq_zero := BQ.coords4_eq_zero

/-! ## B4: embeddings into fields with square roots of `a` and `b` -/

section Lift

variable {A : Type} [Field A] [CharZero A]

/-- `√a ↦ ra` on `ℚ(√a)`. -/
def QF.liftF (ra : A) (ha : ra * ra = (a : A)) : QF a →ₐ[ℚ] A :=
  QuadraticAlgebra.lift ⟨ra, by rw [ha, Rat.smul_def, Rat.smul_def, mul_one]; simp⟩

/-- **B4.** `√a ↦ ra`, `√b ↦ rb`. -/
def BQ.lift (ra rb : A) (ha : ra * ra = (a : A)) (hb : rb * rb = (b : A)) : BQ a b →+* A :=
  letI : Algebra (QF a) A := (QF.liftF ra ha).toRingHom.toAlgebra
  (QuadraticAlgebra.lift (R := QF a) (a := ⟨b, 0⟩) (b := 0) ⟨rb, by
    rw [hb, Algebra.smul_def, Algebra.smul_def, mul_one, map_zero, zero_mul, add_zero]
    show _ = QF.liftF ra ha ⟨b, 0⟩
    rw [show (⟨b, 0⟩ : QF a) = algebraMap ℚ (QF a) b from by ext <;> simp, AlgHom.commutes]
    simp⟩).toRingHom

end Lift

/-! ## B5: degree-1 primes and reduction -/

/-- **B5.** All four coordinates are `p`-integral (ADR 0020's `pInt`). -/
def pIntBQ (p : ℕ) (z : BQ a b) : Bool :=
  pInt p z.re.re && pInt p z.re.im && pInt p z.im.re && pInt p z.im.im

/-- **B5.** The reduction at `𝔭 = (p, √a − sa, √b − sb)`: `u₀ + u₁sa + u₂sb + u₃sa·sb (mod p)`. -/
def redBQ (p : ℕ) (sa sb : ℕ) (z : BQ a b) : ZMod p :=
  modP p z.re.re + modP p z.re.im * sa + modP p z.im.re * sb + modP p z.im.im * sa * sb

/-- **B5.** `𝔭` is a degree-1 prime of `BQ a b` above an odd prime `p` at which `a`, `b` are units
and squares: `sa² ≡ a`, `sb² ≡ b (mod p)`. -/
def checkSplit (p : ℕ) (a b : ℚ) (sa sb : ℕ) : Bool :=
  p != 2 && decide p.Prime && pInt p a && pInt p b && modP p a != 0 && modP p b != 0 &&
    decide ((sa : ZMod p) ^ 2 = modP p a) && decide ((sb : ZMod p) ^ 2 = modP p b)

/-! ## The review's equivalence proof for mutant M7 (L-4) -/

/-- `p ∣ den q` makes `modP p q = 0` (`(0 : ZMod p)⁻¹ = 0`), for every `p`. *From the ADR 0021
review (`~/scratch/review-adr21/lean/probe/M7.lean`), adopted verbatim.* -/
theorem modP_of_pInt_false {p : ℕ} {q : ℚ} (h : pInt p q = false) : modP p q = 0 := by
  simp only [pInt, bne_eq_false_iff_eq] at h
  have h0 : ((q.den : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
  rw [modP, h0, ZMod.inv_zero, mul_zero]

/-- The mutant M7 (`pInt p a && pInt p b` dropped) is `checkSplit` itself, for every `p`. *From
the ADR 0021 review, adopted verbatim.* -/
theorem checkSplit_eq_M7 (p : ℕ) (a b : ℚ) (sa sb : ℕ) :
    checkSplit p a b sa sb =
      (p != 2 && decide p.Prime && modP p a != 0 && modP p b != 0 &&
        decide ((sa : ZMod p) ^ 2 = modP p a) && decide ((sb : ZMod p) ^ 2 = modP p b)) := by
  unfold checkSplit
  cases ha : pInt p a <;> cases hb : pInt p b <;>
    simp [modP_of_pInt_false, ha, hb]

/-! ## Helpers (S1; not signed-off statements) -/

/-- `BQ.lift` on coordinates: `z ↦ (u₀ + u₁ra) + (u₂ + u₃ra)·rb`. -/
theorem BQ.lift_apply {A : Type} [Field A] [CharZero A] (ra rb : A) (ha : ra * ra = (a : A))
    (hb : rb * rb = (b : A)) (z : BQ a b) :
    BQ.lift ra rb ha hb z =
      ((z.re.re : A) + (z.re.im : A) * ra) + ((z.im.re : A) + (z.im.im : A) * ra) * rb := by
  let _ : Algebra (QF a) A := (QF.liftF ra ha).toRingHom.toAlgebra
  have h1 : ∀ w : QF a, (QF.liftF ra ha w : A) = (w.re : A) + (w.im : A) * ra := by
    intro w
    simp [QF.liftF, QuadraticAlgebra.lift_apply_apply, Rat.smul_def]
  change (z.re • (1 : A) + z.im • rb) = _
  rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, mul_one]

/-- Under `√a ↦ ta`, `√b ↦ tb` (`ta`, `tb ∈ ℤ_p`), an element with `p`-integral coordinates lands
in `ℤ_p`, and its image mod `p` is the reduction at `(toZMod ta, toZMod tb)`. -/
theorem BQ.lift_pInt {p : ℕ} [Fact p.Prime] (ta tb : ℤ_[p]) (ha : (ta : ℚ_[p]) * ta = (a : ℚ_[p]))
    (hb : (tb : ℚ_[p]) * tb = (b : ℚ_[p])) (z : BQ a b) (hz : pIntBQ p z = true) :
    ∃ w : ℤ_[p], BQ.lift (ta : ℚ_[p]) (tb : ℚ_[p]) ha hb z = w ∧
      PadicInt.toZMod w = modP p z.re.re + modP p z.re.im * PadicInt.toZMod ta +
        modP p z.im.re * PadicInt.toZMod tb + modP p z.im.im * PadicInt.toZMod ta *
          PadicInt.toZMod tb := by
  simp only [pIntBQ, Bool.and_eq_true] at hz
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hz
  have d0 := not_dvd_den_of_pInt h0
  have d1 := not_dvd_den_of_pInt h1
  have d2 := not_dvd_den_of_pInt h2
  have d3 := not_dvd_den_of_pInt h3
  refine ⟨(toZp z.re.re d0 + toZp z.re.im d1 * ta) + (toZp z.im.re d2 + toZp z.im.im d3 * ta) * tb,
    ?_, ?_⟩
  · rw [BQ.lift_apply]
    simp only [PadicInt.coe_add, PadicInt.coe_mul]
    rfl
  · simp only [map_add, map_mul, toZMod_toZp]
    ring

/-- `p`-integral rationals (`p` prime) are closed under `+` and `*`. -/
theorem pInt_add {p : ℕ} [hp : Fact p.Prime] {x y : ℚ} (hx : pInt p x = true) (hy : pInt p y = true) :
    pInt p (x + y) = true := by
  have hx' := not_dvd_den_of_pInt hx
  have hy' := not_dvd_den_of_pInt hy
  simp only [pInt, bne_iff_ne, ne_eq]
  intro h0
  have hd : p ∣ (x + y).den := Nat.dvd_of_mod_eq_zero h0
  rcases hp.out.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) with h | h
  · exact hx' h
  · exact hy' h

theorem pInt_mul {p : ℕ} [hp : Fact p.Prime] {x y : ℚ} (hx : pInt p x = true) (hy : pInt p y = true) :
    pInt p (x * y) = true := by
  have hx' := not_dvd_den_of_pInt hx
  have hy' := not_dvd_den_of_pInt hy
  simp only [pInt, bne_iff_ne, ne_eq]
  intro h0
  have hd : p ∣ (x * y).den := Nat.dvd_of_mod_eq_zero h0
  rcases hp.out.dvd_mul.mp (hd.trans (Rat.mul_den_dvd x y)) with h | h
  · exact hx' h
  · exact hy' h

/-- The forward half of Q2's criterion: `(u + v√a)² = b` forces `uv = 0`. -/
theorem isSquare_cast_cases (h : IsSquare (⟨b, 0⟩ : QF a)) : IsSquare b ∨ IsSquare (a * b) := by
  obtain ⟨r, hr⟩ := h
  have hre := congrArg QuadraticAlgebra.re hr
  have him := congrArg QuadraticAlgebra.im hr
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
  -- `b = u² + a v²`, `0 = 2uv`
  have huv : r.re * r.im = 0 := by linarith
  rcases mul_eq_zero.mp huv with hu | hv
  · right
    refine ⟨a * r.im, ?_⟩
    rw [hre, hu]; ring
  · left
    refine ⟨r.re, ?_⟩
    rw [hre, hv]; ring

/-- `ratNonSquareB` decides non-squares (`Rat.isSquare_iff`). -/
theorem ratNonSquareB_iff (q : ℚ) : ratNonSquareB q = true ↔ ¬ IsSquare q := by
  rw [Rat.isSquare_iff]
  simp only [ratNonSquareB, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · exact h h1
    · exact h (by exact_mod_cast h2)
  · intro h
    by_cases h1 : IsSquare q.num
    · right; intro h2; exact h ⟨h1, by exact_mod_cast h2⟩
    · left; exact h1


/-! ## Statements for sign-off (ADR 0021 Q1–Q8 and Q6a; proved in S1) -/

/-- **Q1 (the checks give the fields).** -/
theorem checkBQ_fact_a (h : checkBQ a b = true) : Fact (¬ IsSquare a) := by
  simp only [checkBQ, Bool.and_eq_true] at h
  exact ⟨(ratNonSquareB_iff a).mp h.1.1⟩

/-- **Q1.** -/
theorem checkBQ_fact_b [Fact (¬ IsSquare a)] (h : checkBQ a b = true) :
    Fact (¬ IsSquare (⟨b, 0⟩ : QF a)) := by
  simp only [checkBQ, Bool.and_eq_true, ratNonSquareB_iff] at h
  exact ⟨fun hsq => (isSquare_cast_cases hsq).elim h.1.2 h.2⟩

/-- **Q2 (the checks are exact).** `checkBQ` holds iff `a`, `b`, `a·b` are non-squares, and then
`b` is a non-square in `ℚ(√a)`: a rational `b` is a square in `ℚ(√a)` iff `b` or `a·b` is a
square in `ℚ`. -/
theorem checkBQ_iff : checkBQ a b = true ↔ ¬ IsSquare a ∧ ¬ IsSquare b ∧ ¬ IsSquare (a * b) := by
  simp only [checkBQ, Bool.and_eq_true, ratNonSquareB_iff, and_assoc]

theorem isSquare_cast_iff [Fact (¬ IsSquare a)] :
    IsSquare (⟨b, 0⟩ : QF a) ↔ IsSquare b ∨ IsSquare (a * b) := by
  constructor
  · exact isSquare_cast_cases
  · rintro (⟨c, hc⟩ | ⟨w, hw⟩)
    · refine ⟨⟨c, 0⟩, ?_⟩
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hc]
    · have ha : a ≠ 0 := by
        rintro rfl
        exact (Fact.out : ¬ IsSquare (0 : ℚ)) ⟨0, by ring⟩
      refine ⟨⟨0, w / a⟩, ?_⟩
      ext
      · simp only [QuadraticAlgebra.re_mul]
        field_simp
        linear_combination hw
      · simp [QuadraticAlgebra.im_mul]

/-- **Q3 (degree 4).** -/
theorem BQ.finrank [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] :
    Module.finrank ℚ (BQ a b) = 4 := by
  let e : BQ a b ≃ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := BQ.coords4
      invFun := fun v => BQ.mk4 (v 0) (v 1) (v 2) (v 3)
      map_add' := BQ.coords4_add
      map_smul' := by
        intro q x
        funext i
        fin_cases i <;> simp [BQ.coords4]
      left_inv := by
        intro x
        simp [BQ.coords4, BQ.mk4]
        rfl
      right_inv := by
        intro v
        funext i
        fin_cases i <;> simp [BQ.coords4, BQ.mk4] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- **Q4 (the lift).** `BQ.lift` sends `√a ↦ ra`, `√b ↦ rb` and is injective. -/
theorem BQ.lift_spec [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    {A : Type} [Field A] [CharZero A] (ra rb : A) (ha : ra * ra = (a : A))
    (hb : rb * rb = (b : A)) :
    BQ.lift ra rb ha hb BQ.ωa = ra ∧ BQ.lift ra rb ha hb BQ.ωb = rb ∧
      Function.Injective (BQ.lift ra rb ha hb) := by
  refine ⟨?_, ?_, (BQ.lift ra rb ha hb).injective⟩
  · rw [BQ.lift_apply]; simp [BQ.ωa, QF.ω]
  · rw [BQ.lift_apply]
    simp [BQ.ωb, show (1 : QF a).re = 1 from rfl, show (1 : QF a).im = 0 from rfl]

/-- **Q5 (embeddings into `C`).** Every algebraically closed field of characteristic 0 receives
`BQ a b`. -/
theorem BQ.exists_embed [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] : Nonempty (BQ a b →+* C) := by
  obtain ⟨ra, hra⟩ := IsAlgClosed.isSquare (a : C)
  obtain ⟨rb, hrb⟩ := IsAlgClosed.isSquare (b : C)
  exact ⟨BQ.lift ra rb hra.symm hrb.symm⟩

/-- **Q6 (embeddings into `ℚ_p` at a degree-1 prime).** A checked split prime gives a ring hom
`ι : ℚ(√a, √b) → ℚ_p` with `ι(√a) ≡ sa`, `ι(√b) ≡ sb`, under which an element with `p`-integral
coordinates has `‖ι z‖ ≤ 1`, and `‖ι z‖ < 1` exactly when its reduction is 0. -/
theorem checkSplit_spec [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    {p : ℕ} [Fact p.Prime] {sa sb : ℕ} (h : checkSplit p a b sa sb = true) :
    ∃ ι : BQ a b →+* ℚ_[p], ∃ ta tb : ℤ_[p],
      ι BQ.ωa = ta ∧ ι BQ.ωb = tb ∧ PadicInt.toZMod ta = sa ∧ PadicInt.toZMod tb = sb ∧
      ∀ z : BQ a b, pIntBQ p z = true →
        ‖ι z‖ ≤ 1 ∧ (‖ι z‖ < 1 ↔ redBQ p sa sb z = 0) := by
  have hs := h
  simp only [checkSplit, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hp2, -⟩, hpa⟩, hpb⟩, ha0⟩, hb0⟩, hsa⟩, hsb⟩ := hs
  obtain ⟨ta, hta, htas⟩ := sqrt_d hp2 (not_dvd_den_of_pInt hpa) ha0 hsa
  obtain ⟨tb, htb, htbs⟩ := sqrt_d hp2 (not_dvd_den_of_pInt hpb) hb0 hsb
  have ha' : (ta : ℚ_[p]) * ta = (a : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hta
    simpa [toZp] using this
  have hb' : (tb : ℚ_[p]) * tb = (b : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) htb
    simpa [toZp] using this
  refine ⟨BQ.lift (ta : ℚ_[p]) (tb : ℚ_[p]) ha' hb', ta, tb, ?_, ?_, htas, htbs, ?_⟩
  · exact (BQ.lift_spec _ _ ha' hb').1
  · exact (BQ.lift_spec _ _ ha' hb').2.1
  · intro z hz
    obtain ⟨w, hw, hred⟩ := BQ.lift_pInt ta tb ha' hb' z hz
    have hr : PadicInt.toZMod w = redBQ p sa sb z := by
      rw [hred, htas, htbs, redBQ]
    rw [hw, ← PadicInt.norm_def]
    refine ⟨PadicInt.norm_le_one w, ⟨fun hlt => ?_, fun h0 => ?_⟩⟩
    · by_contra hne
      rw [← hr] at hne
      exact absurd (norm_eq_one_of_toZMod hne) (ne_of_lt hlt)
    · exact norm_lt_one_of_toZMod (hr.trans h0)

/-- **Q6a (the check gives the prime; v2, review L-1).** `checkSplit` supplies the `Fact p.Prime`
that Q6 and Q7 take as an instance, as Q1 supplies the field's. -/
theorem checkSplit_prime {p : ℕ} {sa sb : ℕ} (h : checkSplit p a b sa sb = true) :
    Fact p.Prime := by
  simp only [checkSplit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.2⟩

/-- **Q7 (reduction is a ring hom on `p`-integral elements).** -/
theorem redBQ_mul {p : ℕ} [Fact p.Prime] {sa sb : ℕ} (h : checkSplit p a b sa sb = true)
    {y z : BQ a b} (hy : pIntBQ p y = true) (hz : pIntBQ p z = true) :
    pIntBQ p (y * z) = true ∧ redBQ p sa sb (y * z) = redBQ p sa sb y * redBQ p sa sb z := by
  have hs := h
  simp only [checkSplit, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hp2, -⟩, hpa⟩, hpb⟩, ha0⟩, hb0⟩, hsa⟩, hsb⟩ := hs
  -- closure: the coordinates of `y * z` are sums of products of `p`-integral rationals
  have hyz : pIntBQ p (y * z) = true := by
    simp only [pIntBQ, Bool.and_eq_true] at hy hz ⊢
    obtain ⟨⟨⟨y0, y1⟩, y2⟩, y3⟩ := hy
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := hz
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, zero_mul, add_zero, mul_zero]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      repeat' (first | assumption | apply pInt_add | apply pInt_mul)
  refine ⟨hyz, ?_⟩
  obtain ⟨ta, hta, htas⟩ := sqrt_d hp2 (not_dvd_den_of_pInt hpa) ha0 hsa
  obtain ⟨tb, htb, htbs⟩ := sqrt_d hp2 (not_dvd_den_of_pInt hpb) hb0 hsb
  have ha' : (ta : ℚ_[p]) * ta = (a : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hta
    simpa [toZp] using this
  have hb' : (tb : ℚ_[p]) * tb = (b : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) htb
    simpa [toZp] using this
  obtain ⟨wy, hwy, ry⟩ := BQ.lift_pInt ta tb ha' hb' y hy
  obtain ⟨wz, hwz, rz⟩ := BQ.lift_pInt ta tb ha' hb' z hz
  obtain ⟨wyz, hwyz, ryz⟩ := BQ.lift_pInt ta tb ha' hb' (y * z) hyz
  have hw : wyz = wy * wz := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, ← hwyz, ← hwy, ← hwz, map_mul]
  have red : ∀ x : BQ a b, ∀ w : ℤ_[p], PadicInt.toZMod w = modP p x.re.re +
      modP p x.re.im * PadicInt.toZMod ta + modP p x.im.re * PadicInt.toZMod tb +
        modP p x.im.im * PadicInt.toZMod ta * PadicInt.toZMod tb →
      redBQ p sa sb x = PadicInt.toZMod w := by
    intro x w hx
    rw [hx, htas, htbs, redBQ]
  rw [red _ _ ryz, red _ _ ry, red _ _ rz, hw, map_mul]

/-- **Q8 (M2-I over `BQ`).** ADR 0018's `ConstCoords` gives `Algebra.IsAlgebraic ℚ (BQ a b)`
(its instance `constCoords_isAlgebraic`), so K17 applies with `K = BQ a b`. -/
theorem BQ.isAlgebraic [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] :
    Algebra.IsAlgebraic ℚ (BQ a b) := by
  infer_instance

end Risch
