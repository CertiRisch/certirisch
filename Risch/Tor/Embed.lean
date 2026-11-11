import Risch.Tor.Kernel
import Risch.Tor.Model
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Infinite order from the certificate (ADR 0020, U4)

A checked certificate names an odd prime `p ∤ d` and `s` with `s² ≡ d (mod p)`. Then:

* Hensel's lemma gives `t ∈ ℤ_p` with `t² = d` and `t ≡ s (mod p)` (`sqrt_d`), so
  `ι : ℚ(√d) → ℚ_p`, `√d ↦ t` is a `ℚ`-algebra map (`iota`, Mathlib's `QuadraticAlgebra.lift`);
* `inE1` at `(p, s)` makes `ι(x) ` have `‖ι(x)‖ > 1` (`inE1_norm`): `ι(1/x) = u + v t` with
  `u + v s ≡ 0`;
* `m·S` (computed) is Mathlib's `m • S` (U2's corollaries), and `ι` maps it into `E₁(ℚ_p) \ {O}`
  (`Point.map`, injective). By U3 it has infinite order, so `S` has too.
-/

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK WeierstrassCurve

section Padic

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma not_dvd_den_of_pInt {q : ℚ} (h : pInt p q = true) : ¬ p ∣ q.den := by
  simp only [pInt, bne_iff_ne, ne_eq] at h
  exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

/-- A `p`-integral rational as an element of `ℤ_p`. -/
noncomputable def toZp (q : ℚ) (h : ¬ p ∣ q.den) : ℤ_[p] :=
  ⟨q, (PadicInt.mem_subring_iff p).mpr (Padic.norm_rat_le_one h)⟩

lemma toZMod_toZp {q : ℚ} (h : ¬ p ∣ q.den) : PadicInt.toZMod (toZp q h) = modP p q := by
  have hden : ((q.den : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact h
  have e : toZp q h * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply Subtype.ext
    have := congrArg (fun r : ℚ => (r : ℚ_[p])) (Rat.mul_den_eq_num q)
    push_cast at this
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast]
    exact this
  have := congrArg PadicInt.toZMod e
  rw [map_mul, map_natCast, map_intCast] at this
  rw [modP, ← this, mul_assoc, mul_inv_cancel₀ hden, mul_one]

lemma norm_lt_one_of_toZMod {z : ℤ_[p]} (h : PadicInt.toZMod z = 0) : ‖z‖ < 1 := by
  rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod]
  exact h

lemma norm_eq_one_of_toZMod {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) : ‖z‖ = 1 := by
  rw [← PadicInt.isUnit_iff]
  by_contra hu
  apply h
  have : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := hu
  rw [← PadicInt.ker_toZMod] at this
  exact this

/-- **Hensel.** For `p` odd, `p ∤ d` (`p`-integral `d`) and `s² ≡ d (mod p)`: some `t ∈ ℤ_p` has
`t² = d` and `t ≡ s (mod p)`. -/
theorem sqrt_d (hp : p ≠ 2) {d : ℚ} (hd : ¬ p ∣ d.den) (hd0 : modP p d ≠ 0) {s : ℕ}
    (hs : (s : ZMod p) ^ 2 = modP p d) :
    ∃ t : ℤ_[p], t * t = toZp d hd ∧ PadicInt.toZMod t = s := by
  set D := toZp d hd
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C D
  have hF : Polynomial.aeval (s : ℤ_[p]) F = (s : ℤ_[p]) ^ 2 - D := by simp [F]
  have hF' : Polynomial.aeval (s : ℤ_[p]) (Polynomial.derivative F) = 2 * (s : ℤ_[p]) := by
    simp [F]; left; norm_num
  have h2s : PadicInt.toZMod (2 * (s : ℤ_[p])) ≠ 0 := by
    rw [map_mul, map_natCast, map_ofNat]
    refine mul_ne_zero ?_ ?_
    · intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
    · intro h0; rw [h0, zero_pow two_ne_zero] at hs; exact hd0 hs.symm
  have hn1 : ‖Polynomial.aeval (s : ℤ_[p]) (Polynomial.derivative F)‖ = 1 := by
    rw [hF']; exact norm_eq_one_of_toZMod h2s
  have hlt : ‖Polynomial.aeval (s : ℤ_[p]) F‖ < 1 := by
    rw [hF]; apply norm_lt_one_of_toZMod
    rw [map_sub, map_pow, map_natCast, toZMod_toZp, hs, sub_self]
  obtain ⟨t, ht, htn, -, -⟩ := hensels_lemma (F := F) (a := (s : ℤ_[p])) (by rw [hn1]; simpa using hlt)
  refine ⟨t, ?_, ?_⟩
  · simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero] at ht
    rw [← ht, sq]
  · rw [hn1] at htn
    have : PadicInt.toZMod (t - (s : ℤ_[p])) = 0 := by
      by_contra h
      have := norm_eq_one_of_toZMod h
      linarith
    rw [map_sub, map_natCast, sub_eq_zero] at this
    exact this

end Padic

/-! ## The embedding `ι : ℚ(√d) → ℚ_p` -/

section Iota

variable {p : ℕ} [Fact p.Prime] {d : ℚ} [Fact (¬ IsSquare d)]

/-- `ι : ℚ(√d) → ℚ_p`, `√d ↦ t` (for `t² = d`). -/
noncomputable def iota {hd : ¬ p ∣ d.den} (t : ℤ_[p]) (ht : t * t = toZp d hd) :
    QF d →ₐ[ℚ] ℚ_[p] :=
  QuadraticAlgebra.lift ⟨(t : ℚ_[p]), by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ht
    simp only [PadicInt.coe_mul, toZp] at this
    rw [this, Rat.smul_def, Rat.smul_def, mul_one, Rat.cast_zero, zero_mul, add_zero]⟩

lemma iota_apply {hd : ¬ p ∣ d.den} (t : ℤ_[p]) (ht : t * t = toZp d hd) (z : QF d) :
    iota t ht z = (z.re : ℚ_[p]) + (z.im : ℚ_[p]) * (t : ℚ_[p]) := by
  simp only [iota, QuadraticAlgebra.lift_apply_apply, Rat.smul_def, mul_one]

/-- **`inE1` gives `‖ι(x)‖ > 1`.** -/
theorem inE1_norm {hd : ¬ p ∣ d.den} (t : ℤ_[p]) (ht : t * t = toZp d hd) {s : ℕ}
    (hts : PadicInt.toZMod t = s) {x : QF d} (hx : x ≠ 0)
    (hre : pInt p x⁻¹.re = true) (him : pInt p x⁻¹.im = true)
    (hmod : modP p x⁻¹.re + modP p x⁻¹.im * (s : ZMod p) = 0) :
    1 < ‖iota t ht x‖ := by
  set z := x⁻¹
  have hre' := not_dvd_den_of_pInt hre
  have him' := not_dvd_den_of_pInt him
  have hz : iota t ht z = ((toZp z.re hre' + toZp z.im him' * t : ℤ_[p]) : ℚ_[p]) := by
    rw [iota_apply, PadicInt.coe_add, PadicInt.coe_mul]; rfl
  have hzn : ‖iota t ht z‖ < 1 := by
    rw [hz, ← PadicInt.norm_def]
    apply norm_lt_one_of_toZMod
    rw [map_add, map_mul, toZMod_toZp, toZMod_toZp, hts, hmod]
  have hz0 : iota t ht z ≠ 0 := by
    exact (map_ne_zero (iota t ht)).mpr (inv_ne_zero hx)
  have hxz : iota t ht x = (iota t ht z)⁻¹ := by
    rw [← map_inv₀, inv_inv]
  rw [hxz, norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hzn

end Iota

/-! ## U4 -/

open Classical in
/-- **U4 (infinite order from the certificate).** If the certificate checks, the divisor's point
`S` has infinite order in the model's group over the field `ℚ(√d)` (its `Fact` from the check). -/
theorem checkTor_infinite_order {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (N : ℕ) (hN : 1 ≤ N) :
    haveI := checkTor_fact h
    N • toPoint (model inp.P) (pointS inp c) ≠ 0 := by
  have := checkTor_fact h
  intro hNS
  set M := model inp.P
  obtain ⟨hSv, -⟩ := pointS_valid h
  have hpr : checkPrime inp c c.pr = true := by
    simp only [checkTor, Bool.and_eq_true] at h; exact h.2
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq] at hpr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hprime, hp2⟩, hdI⟩, hd0⟩, hs⟩, h2⟩, h4⟩, h6⟩, -⟩, hE⟩ := hpr
  have : Fact c.pr.p.Prime := ⟨hprime⟩
  obtain ⟨t, ht, hts⟩ := sqrt_d hp2 (not_dvd_den_of_pInt hdI) hd0 hs
  obtain ⟨hmv, hme⟩ := nsmulPt_valid M c.pr.m (pointS inp c) hSv
  rcases hmS : nsmulPt M (pointS inp c) c.pr.m with _ | ⟨x, y⟩
  · rw [hmS] at hE; simp [inE1] at hE
  rw [hmS] at hE hmv hme
  have hn := hmv x y rfl
  rw [toPoint_some M hn] at hme
  simp only [inE1, Bool.and_eq_true, decide_eq_true_eq] at hE
  obtain ⟨⟨⟨hx0, hre⟩, him⟩, hmod⟩ := hE
  have hx := inE1_norm t ht hts hx0 hre him hmod
  set ι := iota t ht
  -- `N • ι(m•S) = 0`
  have hz : N • (Affine.Point.some x y hn : (M.toW.baseChange (QF c.d)).toAffine.Point) = 0 := by
    rw [hme, smul_comm, hNS, nsmul_zero]
  have hz' := congrArg (Affine.Point.map (W' := M.toW) ι) hz
  rw [map_nsmul, map_zero, Affine.Point.map_some] at hz'
  -- the model over `ℚ_p` is `p`-integral with `a₁ = a₃ = 0`
  have hint : ∀ q : ℚ, pInt c.pr.p q = true → ‖algebraMap ℚ ℚ_[c.pr.p] q‖ ≤ 1 := fun q hq => by
    rw [eq_ratCast]; exact Padic.norm_rat_le_one (not_dvd_den_of_pInt hq)
  refine kernel_torsion_free hp2 (M.toW.baseChange ℚ_[c.pr.p]) ⟨?_, ?_, hint _ h2, hint _ h4, hint _ h6⟩
    _ hx hN hz'
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW]
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW]

end Risch.Tor
