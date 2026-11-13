import Risch.Jac.Disc.DerivRec
import Risch.Jac.Kernel
import Risch.Jac.Descent
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.FieldTheory.Separable

/-!
# The divisor facts (ADR 0023 V8, `divisor_facts`; stages J5c–J5h)

Part 1, over `ℤ_p`: lifting the simple roots of `ū_B` (Hensel), and the norms of reductions.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma red_eq_zero_iff (z : ℤ_[p]) : red z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma norm_eq_one_of_red_ne_zero {z : ℤ_[p]} (h : red z ≠ 0) : ‖z‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one z) (not_lt.1 fun h' => h ((red_eq_zero_iff z).2 h'))

lemma red_eq_of_norm_sub_lt {z w : ℤ_[p]} (h : ‖z - w‖ < 1) : red z = red w := by
  rw [← sub_eq_zero, ← map_sub]; exact (red_eq_zero_iff _).2 h

/-- **Hensel**: a simple root mod `p` lifts. -/
theorem lift_root {F : ℤ_[p][X]} {a : ZMod p} (ha : (F.map red).eval a = 0)
    (hd : (derivative (F.map red)).eval a ≠ 0) : ∃ z : ℤ_[p], F.eval z = 0 ∧ red z = a := by
  set a₀ : ℤ_[p] := ((a.val : ℕ) : ℤ_[p])
  have ha₀ : red a₀ = a := by simp [a₀]
  have h1 : ‖F.eval a₀‖ < 1 := by
    rw [← red_eq_zero_iff, ← eval_map_apply, ha₀, ha]
  have h2 : ‖(derivative F).eval a₀‖ = 1 := by
    refine norm_eq_one_of_red_ne_zero ?_
    rw [← eval_map_apply, ← derivative_map, ha₀]; exact hd
  have hnorm : ‖F.aeval a₀‖ < ‖F.derivative.aeval a₀‖ ^ 2 := by
    rw [aeval_def, aeval_def, Algebra.algebraMap_self, eval₂_id, eval₂_id, h2, one_pow]; exact h1
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hnorm
  refine ⟨z, by rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at hz, ?_⟩
  rw [aeval_def, Algebra.algebraMap_self, eval₂_id, h2] at hza
  rw [red_eq_of_norm_sub_lt hza, ha₀]

/-- A monic `u` of degree `d` over a domain with `d` distinct roots is `∏ (X − rᵢ)`. -/
lemma split_of_distinct {k : Type*} [CommRing k] [IsDomain k] {u : k[X]} (hu : u.Monic) {d : ℕ}
    (hdeg : u.natDegree = d) {r : Fin d → k} (hr : Function.Injective r)
    (hroot : ∀ i, u.eval (r i) = 0) : u = ∏ j, (X - C (r j)) := by
  classical
  have hdvd : (∏ j, (X - C (r j))) ∣ u := by
    have : (Finset.univ.val.map r).Nodup := (Finset.univ.nodup).map hr
    rw [← Finset.prod_map_val (s := Finset.univ) (f := fun j => X - C (r j))]
    have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hu.ne_zero (Finset.univ.val.map r)).2 (by
      rw [Multiset.le_iff_subset this]
      intro x hx
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (mem_roots hu.ne_zero).2 (hroot j))
    simpa [Multiset.map_map, Function.comp_def] using this
  obtain ⟨q, hq⟩ := hdvd
  have hmon : (∏ j, (X - C (r j))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hdegp : (∏ j, (X - C (r j))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hu.ne_zero hq
  have hqd : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hmon.ne_zero hq0, hdegp, hdeg] at this; omega
  have hqm : q.Monic := by
    have := congrArg leadingCoeff hq
    rw [leadingCoeff_mul, hmon.leadingCoeff, one_mul, hu.leadingCoeff] at this
    exact this.symm
  rw [hq, eq_one_of_monic_natDegree_zero hqm hqd, mul_one]

/-- …and its roots are simple. -/
lemma simple_of_distinct {k : Type*} [Field k] {u : k[X]} (hu : u.Monic) {d : ℕ}
    (hdeg : u.natDegree = d) {r : Fin d → k} (hr : Function.Injective r) (hroot : ∀ i, u.eval (r i) = 0)
    (i : Fin d) : (derivative u).eval (r i) ≠ 0 := by
  have hsep : u.Separable := by
    rw [split_of_distinct hu hdeg hr hroot]; exact separable_prod_X_sub_C_iff.2 hr
  have := hsep.aeval_derivative_ne_zero (x := r i) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hroot i)
  rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this

/-- **Hensel, for all roots:** a monic `u` over `ℤ_p` whose reduction has `d` distinct roots `x̄ᵢ`
(`d = deg u`) is `∏ (X − xᵢ)` with `xᵢ` lifting `x̄ᵢ`. -/
theorem lift_roots {u : ℤ_[p][X]} (hu : u.Monic) {d : ℕ} (hdeg : u.natDegree = d)
    {xb : Fin d → ZMod p} (hinj : Function.Injective xb) (hr : ∀ i, (u.map red).eval (xb i) = 0) :
    ∃ x : Fin d → ℤ_[p], (∀ i, red (x i) = xb i) ∧ u = ∏ j, (X - C (x j)) := by
  have humap : (u.map red).Monic := hu.map red
  have hdmap : (u.map red).natDegree = d := by rw [hu.natDegree_map, hdeg]
  have hsimple := simple_of_distinct humap hdmap hinj hr
  choose x hx hxr using fun i => lift_root (hr i) (hsimple i)
  have hxinj : Function.Injective x := fun i j h => hinj (by rw [← hxr i, ← hxr j, h])
  exact ⟨x, hxr, split_of_distinct hu hdeg hxinj hx⟩


/-! ### Units from the degree count mod `p` -/

lemma map_sh {S : Type*} [CommRing S] (φ : ℤ_[p] →+* S) (x : ℤ_[p]) (q : ℤ_[p][X]) :
    PowerSeries.map φ (sh x q) = sh (φ x) (q.map φ) := by
  rw [sh, sh, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C]

/-- `Xⁿ ∣ q(x + t)` gives `n ≤ mult_x(q)`. -/
lemma le_mult_of_dvd_sh {k : Type*} [Field k] {q : k[X]} (hq : q ≠ 0) {x : k} {n : ℕ}
    (h : PowerSeries.X ^ n ∣ sh x q) : n ≤ rootMultiplicity x q := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  have ht : q.comp (X + C x) ≠ 0 := by
    rw [← taylor_apply]; intro h0; exact hq ((taylor_injective x) (by rw [h0, map_zero]))
  refine le_natTrailingDegree ht fun m hm => ?_
  rw [PowerSeries.X_pow_dvd_iff] at h
  have := h m hm
  rwa [sh, Polynomial.coeff_coe] at this

/-- **The units** `uᵢ`: if `A`, `B` are not both `0` mod `p`, `deg (A² − B²f) ≤ 2dN`, and
`A ± B·Yᵢ` vanish to order `N` at the `d` discs (`τᵢ ≡ 0`), then each `uᵢ` is a unit. -/
theorem units_of_count {f A B : ℤ_[p][X]} {d₀ N : ℕ} (hfo : Odd (f.map red).natDegree)
    (hprim : A.map red ≠ 0 ∨ B.map red ≠ 0) (hdeg : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d₀ * N))
    (x : Fin d₀ → ℤ_[p]) (hx : Function.Injective fun i => red (x i))
    (Y : Fin d₀ → PowerSeries ℤ_[p]) (hY : ∀ i, Y i ^ 2 = sh (x i) f) (τ : Fin d₀ → ℤ_[p])
    (hτ : ∀ i, red (τ i) = 0) (u u' : Fin d₀ → PowerSeries ℤ_[p])
    (hU : ∀ i, sh (x i) A + sh (x i) B * Y i =
      ((X - C (τ i) : ℤ_[p][X]) : PowerSeries ℤ_[p]) ^ N * u i)
    (hι : ∀ i, sh (x i) A - sh (x i) B * Y i = PowerSeries.X ^ N * u' i) :
    ∀ i, IsUnit (u i) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  set Nm := A ^ 2 - B ^ 2 * f
  set Nb := Nm.map red
  -- the reduced norm is nonzero
  have hNb : Nb ≠ 0 := by
    have hNbe : Nb = (A.map red) ^ 2 - (B.map red) ^ 2 * f.map red := by
      simp only [Nb, Nm, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
    rw [hNbe]
    intro h0
    have hf0 : f.map red ≠ 0 := fun h => by rw [h, natDegree_zero] at hfo; exact absurd hfo (by decide)
    by_cases hB : B.map red = 0
    · rw [hB, zero_pow two_ne_zero, zero_mul, sub_zero] at h0
      exact (hprim.resolve_right (not_not.2 hB)) (pow_eq_zero_iff two_ne_zero |>.1 h0)
    · have h1 := congrArg natDegree (sub_eq_zero.1 h0)
      rw [natDegree_pow, natDegree_mul (pow_ne_zero _ hB) hf0, natDegree_pow] at h1
      obtain ⟨k, hk⟩ := hfo; omega
  -- at each disc: `t^{2N}` divides `Nb(x̄ᵢ + t)`, and `t^{2N+1}` at `i₀`
  have hdisc : ∀ i, PowerSeries.X ^ (2 * N) * (PowerSeries.map red (u i) * PowerSeries.map red (u' i)) =
      sh (red (x i)) Nb := by
    intro i
    have hprod : sh (x i) Nm = ((X - C (τ i) : ℤ_[p][X]) : PowerSeries ℤ_[p]) ^ N *
        PowerSeries.X ^ N * (u i * u' i) := by
      have : sh (x i) Nm = (sh (x i) A + sh (x i) B * Y i) * (sh (x i) A - sh (x i) B * Y i) := by
        simp only [Nm, pow_two, sh_sub, sh_mul]; rw [← hY i]; ring
      rw [this, hU i, hι i]; ring
    have := congrArg (PowerSeries.map red) hprod
    rw [map_sh] at this
    rw [this]
    simp only [map_mul, map_pow, PowerSeries.map_X, ← Polynomial.polynomial_map_coe,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hτ i, map_zero, sub_zero,
      Polynomial.coe_X]
    ring
  have hmult : ∀ i, 2 * N + (if i = i₀ then 1 else 0) ≤ rootMultiplicity (red (x i)) Nb := by
    intro i
    refine le_mult_of_dvd_sh hNb ?_
    rw [← hdisc i]
    split_ifs with h
    · subst h
      have hc : PowerSeries.constantCoeff (PowerSeries.map red (u i)) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, red_eq_zero_iff,
          ← PadicInt.not_isUnit_iff, ← PowerSeries.isUnit_iff_constantCoeff]
        exact hi₀
      obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.2 hc
      exact ⟨w * PowerSeries.map red (u' i), by rw [hw, pow_succ]; ring⟩
    · exact ⟨_, by rw [add_zero]⟩
  -- the product of the factors divides `Nb`
  have hdvd : (∏ i, (X - C (red (x i))) ^ (2 * N + if i = i₀ then 1 else 0)) ∣ Nb :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij =>
      ((pairwise_coprime_X_sub_C hx) hij).pow)
      (fun i _ => (le_rootMultiplicity_iff hNb).1 (hmult i))
  have hle := natDegree_le_of_dvd hdvd hNb
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hle
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq' Finset.univ i₀, ite_eq_left_iff.2 (fun h => absurd (Finset.mem_univ _) h), smul_eq_mul] at hle
  have := (natDegree_map_le (f := red) (p := Nm)).trans hdeg
  have : Nb.natDegree ≤ 2 * (d₀ * N) := this
  nlinarith


/-! ### Values of a disc series -/

lemma evz_decomp {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (G : PowerSeries ℤ_[p]) :
    evz τ hτ G = PowerSeries.constantCoeff G +
      τ * evz τ hτ (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) G) := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
  rw [map_add, map_mul, ← Polynomial.coe_X, evz_coe, eval_X, ← Polynomial.coe_C, evz_coe, eval_C]
  ring

lemma red_evz {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (hτ0 : red τ = 0) (G : PowerSeries ℤ_[p]) :
    red (evz τ hτ G) = red (PowerSeries.constantCoeff G) := by
  rw [evz_decomp, map_add, map_mul, hτ0, zero_mul, add_zero]

lemma evz_zero (G : PowerSeries ℤ_[p]) :
    evz 0 (Ideal.zero_mem _) G = PowerSeries.constantCoeff G := by
  rw [evz_decomp, zero_mul, add_zero]

lemma red_ne_zero_iff_isUnit (z : ℤ_[p]) : red z ≠ 0 ↔ IsUnit z := by
  rw [PadicInt.isUnit_iff, ne_eq, red_eq_zero_iff, not_lt]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one z) h, fun h => h.ge⟩

/-- Two square roots of the same unit, congruent mod `p` (odd), are equal. -/
lemma sqrt_eq_of_red (hp2 : p ≠ 2) {a b : ℤ_[p]} (h2 : a ^ 2 = b ^ 2) (hr : red a = red b)
    (hb : red b ≠ 0) : a = b := by
  have : (a - b) * (a + b) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h' := congrArg red h
    rw [map_add, map_zero, hr, ← two_mul] at h'
    have h2p : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
    exact hb ((mul_eq_zero.1 h').resolve_left h2p)

end Risch.Jac.Padic

namespace Risch.Jac

open Risch Risch.Hyp Risch.Tor.AJ HahnSeries Kinds Places CompPoly Risch.Jac.Padic

local notation "tp" => CompPoly.CPolynomial.toPoly

section PlacesK

open Classical

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Differential L]
  [Algebra K L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp K L)

/-- The divisor of a Mumford pair over `K` itself. -/
noncomputable def mpDivC (u v : K[X]) : Option (K × K) → ℤ
  | none => -(u.natDegree : ℤ)
  | some (a, b) => if u.eval a = 0 ∧ v.eval a = b then (rootMultiplicity a u : ℤ) else 0

omit [IsAlgClosed K] [CharZero K] in
lemma mpDiv_eq_mpDivC {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* K) (D : MP (QF d)) :
    mpDiv σ D = mpDivC ((tp D.u).map σ) ((tp D.v).map σ) := by
  funext q
  rcases q with _ | ⟨a, b⟩
  · simp only [mpDiv, mpDivC, CPolynomial.natDegree_toPoly,
      natDegree_map_eq_of_injective σ.injective]
  · rfl

include hc in
/-- A used place over any non-Weierstrass point `(a, b)`. -/
lemma exists_ord_place {a b : K} (ha : (Pk (C := K) inp).eval a ≠ 0)
    (hb : b ^ 2 = (Pk (C := K) inp).eval a) :
    ∃ (q : Place inp K) (G : PowerSeries K), IsUsed hc q ∧ KOrd inp q a G ∧
      PowerSeries.constantCoeff G = b := by
  have hK : KOrd inp (place1 hc a ha) a _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _, sqrtPS_sq _ _⟩
  set G := sqrtPS ((taylor a (Pk (C := K) inp) : K[X]) : PowerSeries K) _
  have hG2 : PowerSeries.constantCoeff G ^ 2 = (Pk (C := K) inp).eval a := by
    have := congrArg PowerSeries.constantCoeff hK.2.2.2
    rwa [map_pow, ofPS_coe_constantCoeff, taylor_coeff_zero] at this
  by_cases h : PowerSeries.constantCoeff G = b
  · exact ⟨_, G, Or.inl (Or.inl ⟨a, ha, rfl⟩), hK, h⟩
  · refine ⟨_, -G, Or.inr ⟨_, Or.inl ⟨a, ha, rfl⟩, rfl⟩, kord_neg hK, ?_⟩
    have : (PowerSeries.constantCoeff G - b) * (PowerSeries.constantCoeff G + b) = 0 := by
      linear_combination hG2 - hb
    rw [map_neg]
    linear_combination -((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h))

include hc in
/-- The expansion of `A + B·y` at an ordinary place over `a`. -/
lemma phi_AB {q : Place inp K} {a : K} {G : PowerSeries K} (hK : KOrd inp q a G) (A B : K[X]) :
    q.phi hc R (xr R A + xr R B * R.y) = ofPowerSeries ℤ K (sh a A + sh a B * G) := by
  rw [map_add, map_mul, phi_xr, phi_xr, Place.phi_y, hK.1, hK.2.1, aeval_shift, aeval_shift,
    kap_eq, kap_eq, map_add, map_mul, sh, sh, taylor_apply, taylor_apply]

omit [IsAlgClosed K] [CharZero K] in
lemma X_pow_dvd_of_order {H : PowerSeries K} {N : ℕ}
    (h : (N : ℤ) ≤ (ofPowerSeries ℤ K H).order) : PowerSeries.X ^ N ∣ H := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [← ofPowerSeries_apply_coeff (Γ := ℤ) H m]
  exact coeff_eq_zero_of_lt_order (lt_of_lt_of_le (show (m : ℤ) < N by exact_mod_cast hm) h)

include hc in
/-- **The order at `∞` of `A + B·y`** (`deg P` odd) is `−deg(A² − B²·P)`. -/
lemma order_inf_AB (hoddk : Odd (Pk (C := K) inp).natDegree) {A B : K[X]} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ((place3 (C := K) hc).phi hc R (xr R A + xr R B * R.y)).order =
      -((A ^ 2 - B ^ 2 * Pk (C := K) inp).natDegree : ℤ) := by
  have hK3 : KInf inp (place3 (C := K) hc) _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _⟩
  set n := (Pk (C := K) inp).natDegree with hn
  set G := sqrtPS _ (revG_constantCoeff (C := K) hc)
  have hG0 : PowerSeries.constantCoeff G ≠ 0 := sqrtPS_constantCoeff _ _
  have hinv : ∀ {q : K[X]}, q ≠ 0 →
      (Polynomial.aeval (T⁻¹ : LaurentSeries K) q).order = -(q.natDegree : ℤ) := by
    intro q hq
    have := order_expand_inv_poly (C := K) hq
    rwa [expand_algebraMap] at this
  have hinv0 : ∀ {q : K[X]}, q ≠ 0 → Polynomial.aeval (T⁻¹ : LaurentSeries K) q ≠ 0 := by
    intro q hq h0; exact isTransc_inv q hq h0
  have ephi : (place3 (C := K) hc).phi hc R (xr R A + xr R B * R.y) =
      sq2 (Polynomial.aeval (T⁻¹ : LaurentSeries K) A) +
        sq2 (Polynomial.aeval (T⁻¹ : LaurentSeries K) B) * (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ K G)) := by
    rw [map_add, map_mul, phi_xr, phi_xr, Place.phi_y, hK3.1, hK3.2.1, aeval_sq2, aeval_sq2]
  have hYo : (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ K G)).order = -(n : ℤ) := by
    rw [HahnSeries.order_mul (pow_ne_zero _ (inv_ne_zero T_ne_zero))
      ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0)), order_T_inv_pow,
      order_sq2 (ofPS_ne_zero hG0), order_ofPS_unit hG0]; simp
  have hY0 : T⁻¹ ^ n * sq2 (ofPowerSeries ℤ K G) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero T_ne_zero)) ((_root_.map_ne_zero _).mpr (ofPS_ne_zero hG0))
  have hP0 : Pk (C := K) inp ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hn; rw [hn] at hoddk; exact absurd hoddk (by decide)
  have hBo : ∀ hB : B ≠ 0, (sq2 (Polynomial.aeval (T⁻¹ : LaurentSeries K) B) *
      (T⁻¹ ^ n * sq2 (ofPowerSeries ℤ K G))).order = -2 * (B.natDegree : ℤ) - n := fun hB => by
    rw [HahnSeries.order_mul ((_root_.map_ne_zero _).mpr (hinv0 hB)) hY0, order_sq2 (hinv0 hB),
      hinv hB, hYo]; ring
  have hAo : ∀ hA : A ≠ 0, (sq2 (Polynomial.aeval (T⁻¹ : LaurentSeries K) A)).order =
      -2 * (A.natDegree : ℤ) := fun hA => by rw [order_sq2 (hinv0 hA), hinv hA]; ring
  have hdA : (A ^ 2).natDegree = 2 * A.natDegree := by rw [natDegree_pow]
  have hdB : ∀ hB : B ≠ 0, (B ^ 2 * Pk (C := K) inp).natDegree = 2 * B.natDegree + n := fun hB => by
    rw [natDegree_mul (pow_ne_zero _ hB) hP0, natDegree_pow]
  rw [ephi]
  by_cases hB : B = 0
  · have hA : A ≠ 0 := hAB.resolve_right (not_not.2 hB)
    simp only [hB, map_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
    rw [hAo hA, hdA]; push_cast; ring
  by_cases hA : A = 0
  · simp only [hA, map_zero, zero_add, zero_pow two_ne_zero, zero_sub, natDegree_neg]
    rw [hBo hB, hdB hB]; push_cast; ring
  have hne : (2 * A.natDegree : ℕ) ≠ 2 * B.natDegree + n := by
    intro h; obtain ⟨k, hk⟩ := hoddk; omega
  rw [order_add_of_ne ((_root_.map_ne_zero _).mpr (hinv0 hA))
    (mul_ne_zero ((_root_.map_ne_zero _).mpr (hinv0 hB)) hY0) (by
      rw [hAo hA, hBo hB]; intro h; apply hne; omega), hAo hA, hBo hB]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hdA, hdB hB]; exact hlt), hdB hB]
    push_cast; rw [min_eq_right (by omega)]; ring
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hdA, hdB hB]; exact hlt), hdA]
    push_cast; rw [min_eq_left (by omega)]; ring

include hc in
/-- The orders of the numerator `A + B·y` of `F = (A + B·y)/u^N`. -/
lemma order_num {N : ℕ} {A B u : K[X]} {D : Option (K × K) → ℤ} (hu : u ≠ 0)
    (hdiv : HasDivG hc R ((xr R A + xr R B * R.y) / xr R u ^ N) D) {q : Place inp K}
    (hq : IsUsed hc q) :
    (q.phi hc R (xr R A + xr R B * R.y)).order = D (ptcG q) + N • (q.phi hc R (xr R u)).order := by
  have hu' : xr R u ≠ 0 := fun h0 => hu ((xr_injective R) (h0.trans (map_zero _).symm))
  have e : xr R A + xr R B * R.y = (xr R A + xr R B * R.y) / xr R u ^ N * xr R u ^ N :=
    (div_mul_cancel₀ _ (pow_ne_zero _ hu')).symm
  rw [e, map_mul, map_pow, HahnSeries.order_mul ((_root_.map_ne_zero _).2 hdiv.1)
    (pow_ne_zero _ ((_root_.map_ne_zero _).2 hu')), HahnSeries.order_pow, hdiv.2 q hq]

include hc in
lemma order_xr_ord {q : Place inp K} {a : K} {G : PowerSeries K} (hK : KOrd inp q a G) {u : K[X]}
    (hu : u ≠ 0) : (q.phi hc R (xr R u)).order = rootMultiplicity a u := by
  rw [phi_xr, hK.1, aeval_shift, order_kap_taylor hu]

include hc in
/-- **The core of V8** (over `ℤ_p`, read in one realization over `K ⊇ ℤ_p`): no `A`, `B` (not both
`0` mod `p`) give `(A + B·y)/u_B^N` the divisor `N·(E − B)` for the run's data. -/
theorem divisor_core {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ψ : ℤ_[p] →+* K)
    (hψ : Function.Injective ψ) {g N : ℕ} (hN : 1 ≤ N) {f uB vB uE vE A B : ℤ_[p][X]}
    (hf : f.natDegree = 2 * g + 1) (hfo : Odd (f.map (PadicInt.toZMod (p := p))).natDegree)
    (hPk : f.map ψ = Pk (C := K) inp)
    (huB : uB.Monic) (huE : uE.Monic) (hdE : uE.natDegree = uB.natDegree) (hdg : uB.natDegree ≤ g)
    (hvB : vB = 0 ∨ vB.natDegree < uB.natDegree) (hvE : vE = 0 ∨ vE.natDegree < uE.natDegree)
    (hB : uB ∣ f - vB ^ 2) (hE : uE ∣ f - vE ^ 2)
    (xb : Fin uB.natDegree → ZMod p) (hxb : Function.Injective xb)
    (hrt : ∀ i, (uB.map (PadicInt.toZMod (p := p))).eval (xb i) = 0)
    (hfx : ∀ i, (f.map (PadicInt.toZMod (p := p))).eval (xb i) ≠ 0)
    (hEB : uE.map (PadicInt.toZMod (p := p)) = uB.map PadicInt.toZMod)
    (hvEB : vE.map (PadicInt.toZMod (p := p)) = vB.map PadicInt.toZMod)
    (hne : ¬(uE = uB ∧ vE = vB))
    (hprim : A.map (PadicInt.toZMod (p := p)) ≠ 0 ∨ B.map PadicInt.toZMod ≠ 0)
    (hdiv : HasDivG hc R ((xr R (A.map ψ) + xr R (B.map ψ) * R.y) / xr R (uB.map ψ) ^ N)
      ((N : ℤ) • (mpDivC (uE.map ψ) (vE.map ψ) - mpDivC (uB.map ψ) (vB.map ψ)))) : False := by
  set d₀ := uB.natDegree with hd₀
  -- the centres and `E`'s points
  obtain ⟨x, hxr, hsplitB⟩ := lift_roots huB rfl hxb hrt
  obtain ⟨e, her, hsplitE⟩ := lift_roots huE hdE hxb (fun i => by rw [hEB]; exact hrt i)
  have hxroot : ∀ i, uB.eval (x i) = 0 := fun i => by
    rw [hsplitB, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have heroot : ∀ i, uE.eval (e i) = 0 := fun i => by
    rw [hsplitE, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hxinj : Function.Injective fun i => PadicInt.toZMod (x i) := by
    intro i j h; exact hxb (by rw [← hxr i, ← hxr j]; exact h)
  set τ : Fin d₀ → ℤ_[p] := fun i => e i - x i with hτdef
  have hτ : ∀ i, PadicInt.toZMod (τ i) = 0 := fun i => by simp only [τ, map_sub, her, hxr, sub_self]
  have hτI : ∀ i, τ i ∈ Ip p := fun i => mem_Ip_of_toZMod (hτ i)
  have hxτ : ∀ i, x i + τ i = e i := fun i => by simp only [τ]; ring
  -- values
  have hsq : ∀ {u v : ℤ_[p][X]} {z : ℤ_[p]}, u ∣ f - v ^ 2 → u.eval z = 0 →
      v.eval z ^ 2 = f.eval z := fun {u v z} hd hz => by
    obtain ⟨w, hw⟩ := hd
    have := congrArg (eval z) hw
    rw [eval_sub, eval_pow, eval_mul, hz, zero_mul, sub_eq_zero] at this
    exact this.symm
  have hfxu : ∀ i, PadicInt.toZMod (f.eval (x i)) ≠ 0 := fun i => by
    rw [← eval_map_apply, hxr]; exact hfx i
  have hfeu : ∀ i, PadicInt.toZMod (f.eval (e i)) ≠ 0 := fun i => by
    rw [← eval_map_apply, her]; exact hfx i
  have hvBu : ∀ i, PadicInt.toZMod (vB.eval (x i)) ≠ 0 := fun i => by
    intro h0; apply hfxu i; rw [← hsq hB (hxroot i), map_pow, h0, zero_pow two_ne_zero]
  -- the branches through `B`'s points
  choose Y hY hY0 using fun i => exists_branch hp2 (sh (x i) f) (y₀ := vB.eval (x i))
    ((red_ne_zero_iff_isUnit _).1 (hvBu i)) (by rw [constantCoeff_sh, hsq hB (hxroot i)])
  have hredvE : ∀ i, PadicInt.toZMod (vE.eval (e i)) = PadicInt.toZMod (vB.eval (x i)) := fun i => by
    rw [← eval_map_apply, ← eval_map_apply, hvEB, her, hxr]
  have hev : ∀ i, evz (τ i) (hτI i) (Y i) = vE.eval (e i) := fun i => by
    refine sqrt_eq_of_red hp2 ?_ ?_ (by rw [hredvE]; exact hvBu i)
    · rw [← map_pow, hY i, evz_sh, hxτ, hsq hE (heroot i)]
    · rw [red_evz _ (hτ i), hY0 i, hredvE]
  -- the realization side
  have hPkA : ∀ z : ℤ_[p], (Pk (C := K) inp).eval (ψ z) = ψ (f.eval z) := fun z => by
    rw [← hPk, eval_map_apply]
  have hψ0 : ∀ {z : ℤ_[p]}, PadicInt.toZMod z ≠ 0 → ψ z ≠ 0 := fun {z} hz h0 =>
    hz (by rw [hψ (h0.trans (map_zero ψ).symm), map_zero])
  have huB0 : uB.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).2 huB.ne_zero
  have huE0 : uE.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).2 huE.ne_zero
  have hord := fun (q : Place inp K) (hq : IsUsed hc q) => order_num hc R (N := N) huB0 hdiv hq
  have hmnn : ∀ (u v : K[X]) (a b : K), 0 ≤ mpDivC u v (some (a, b)) := fun u v a b => by
    simp only [mpDivC]; split_ifs <;> positivity
  -- `A + B·Yᵢ` vanishes to order `N` at `τᵢ` (`E`'s point)
  have hU : ∀ i, ∃ w, sh (x i) A + sh (x i) B * Y i =
      ((X - Polynomial.C (τ i) : ℤ_[p][X]) : PowerSeries ℤ_[p]) ^ N * w := by
    intro i
    have hfe0 : f.eval (e i) ≠ 0 := fun h0 => hfeu i (by rw [h0, map_zero])
    have ha : (Pk (C := K) inp).eval (ψ (e i)) ≠ 0 := by rw [hPkA]; exact hψ0 (hfeu i)
    have hb : ψ (vE.eval (e i)) ^ 2 = (Pk (C := K) inp).eval (ψ (e i)) := by
      rw [hPkA, ← map_pow, hsq hE (heroot i)]
    obtain ⟨q, G, hqu, hK, hG0⟩ := exists_ord_place hc ha hb
    have ho := hord q hqu
    rw [ptcG_ord hK, hG0, order_xr_ord hc R hK huB0, phi_AB hc R hK] at ho
    have hmE : 1 ≤ mpDivC (uE.map ψ) (vE.map ψ) (some (ψ (e i), ψ (vE.eval (e i)))) := by
      simp only [mpDivC]
      rw [ite_eq_left_iff.2 (fun h => absurd ⟨by rw [eval_map_apply, heroot, map_zero],
        by rw [eval_map_apply]⟩ h)]
      exact_mod_cast (rootMultiplicity_pos huE0).2 (by
        rw [IsRoot, eval_map_apply, heroot, map_zero])
    have hmB : mpDivC (uB.map ψ) (vB.map ψ) (some (ψ (e i), ψ (vE.eval (e i)))) ≤
        rootMultiplicity (ψ (e i)) (uB.map ψ) := by
      simp only [mpDivC]; split_ifs <;> simp
    have hle : (N : ℤ) ≤ (ofPowerSeries ℤ K
        (sh (ψ (e i)) (A.map ψ) + sh (ψ (e i)) (B.map ψ) * G)).order := by
      rw [ho]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul]
      have : (0 : ℤ) ≤ N := by positivity
      nlinarith
    have hdvd := X_pow_dvd_of_order hle
    have hG : G ^ 2 = sh (ψ (x i + τ i)) (f.map ψ) := by
      rw [hxτ, hPk, hK.2.2.2, sh, taylor_apply]
    rw [← hxτ i] at hdvd
    exact transport ψ hψ (hτI i) (hY i) hG (by rw [hG0, hev]) (by rw [hxτ]; exact hfe0) N hdvd
  -- `A − B·Yᵢ` vanishes to order `N` at `0` (`ιB`'s point)
  have hι : ∀ i, ∃ w, sh (x i) A - sh (x i) B * Y i = PowerSeries.X ^ N * w := by
    intro i
    have hfx0 : f.eval (x i) ≠ 0 := fun h0 => hfxu i (by rw [h0, map_zero])
    have ha : (Pk (C := K) inp).eval (ψ (x i)) ≠ 0 := by rw [hPkA]; exact hψ0 (hfxu i)
    have hb : (-ψ (vB.eval (x i))) ^ 2 = (Pk (C := K) inp).eval (ψ (x i)) := by
      rw [neg_sq, hPkA, ← map_pow, hsq hB (hxroot i)]
    obtain ⟨q, G, hqu, hK, hG0⟩ := exists_ord_place hc ha hb
    have ho := hord q hqu
    rw [ptcG_ord hK, hG0, order_xr_ord hc R hK huB0, phi_AB hc R hK] at ho
    have hv0 : ψ (vB.eval (x i)) ≠ 0 := hψ0 (hvBu i)
    have hmB : mpDivC (uB.map ψ) (vB.map ψ) (some (ψ (x i), -ψ (vB.eval (x i)))) = 0 := by
      simp only [mpDivC]
      refine ite_eq_right_iff.2 fun h => absurd h.2 ?_
      rw [eval_map_apply]; intro h'; exact hv0 (by linear_combination h' / 2)
    have hmu : 1 ≤ rootMultiplicity (ψ (x i)) (uB.map ψ) :=
      (rootMultiplicity_pos huB0).2 (by rw [IsRoot, eval_map_apply, hxroot, map_zero])
    have hle : (N : ℤ) ≤ (ofPowerSeries ℤ K
        (sh (ψ (x i)) (A.map ψ) + sh (ψ (x i)) (B.map ψ) * G)).order := by
      rw [ho]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul, hmB, sub_zero]
      have := hmnn (uE.map ψ) (vE.map ψ) (ψ (x i)) (-ψ (vB.eval (x i)))
      have h1 : (1 : ℤ) ≤ rootMultiplicity (ψ (x i)) (uB.map ψ) := by exact_mod_cast hmu
      have : (0 : ℤ) ≤ N := by positivity
      nlinarith
    have hdvd := X_pow_dvd_of_order hle
    have hG : G ^ 2 = sh (ψ (x i + 0)) (f.map ψ) := by
      rw [add_zero, hPk, hK.2.2.2, sh, taylor_apply]
    rw [← add_zero (x i)] at hdvd
    have hYn : (-Y i) ^ 2 = sh (x i) f := by rw [neg_sq, hY i]
    obtain ⟨w, hw⟩ := transport ψ hψ (Ideal.zero_mem _) hYn hG
      (by rw [hG0, evz_zero, map_neg, hY0, map_neg]) (by rw [add_zero]; exact hfx0) N hdvd
    refine ⟨w, ?_⟩
    rw [sub_eq_add_neg, ← mul_neg, hw, map_zero, sub_zero, Polynomial.coe_X]
  choose u hu using hU
  choose u' hu' using hι
  -- the degree bound, at `∞`
  have hoddk : Odd (Pk (C := K) inp).natDegree := by
    rw [← hPk, natDegree_map_eq_of_injective hψ, hf]; exact ⟨g, rfl⟩
  have hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d₀ * N) := by
    have hK3 : KInf inp (place3 (C := K) hc) _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _⟩
    have hu3 : IsUsed hc (place3 (C := K) hc) := Or.inl (Or.inr (Or.inr (Or.inl ⟨hoddk, rfl⟩)))
    have ho := hord _ hu3
    have hAB : A.map ψ ≠ 0 ∨ B.map ψ ≠ 0 := by
      rcases hprim with h | h
      · left; intro h0; apply h; rw [(Polynomial.map_eq_zero_iff hψ).1 h0, Polynomial.map_zero]
      · right; intro h0; apply h; rw [(Polynomial.map_eq_zero_iff hψ).1 h0, Polynomial.map_zero]
    rw [order_inf_AB hc R hoddk hAB, ptcG_inf hK3, phi_xr, hK3.1, aeval_sq2,
      order_sq2 (isTransc_inv _ huB0 |> fun h => by intro h0; exact h h0)] at ho
    have hinv := order_expand_inv_poly (C := K) huB0
    rw [expand_algebraMap] at hinv
    rw [hinv] at ho
    simp only [Pi.smul_apply, Pi.sub_apply, mpDivC, smul_eq_mul, nsmul_eq_mul,
      natDegree_map_eq_of_injective hψ, hdE] at ho
    have hmap : A.map ψ ^ 2 - B.map ψ ^ 2 * Pk (C := K) inp = (A ^ 2 - B ^ 2 * f).map ψ := by
      rw [← hPk]; simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
    rw [hmap, natDegree_map_eq_of_injective hψ] at ho
    have : ((A ^ 2 - B ^ 2 * f).natDegree : ℤ) = 2 * (d₀ * N) := by
      rw [← hd₀] at ho; linarith
    omega
  have hunit := units_of_count hfo hprim hinf x hxinj Y hY τ hτ u u' hu hu'
  -- `τ ≠ 0`, from `E ≠ B`
  have hτ0 : τ ≠ 0 := by
    intro h0
    have hτi : ∀ i, τ i = 0 := fun i => congrFun h0 i
    have hex : ∀ i, e i = x i := fun i => by
      have := hτi i; simp only [τ] at this; exact sub_eq_zero.1 this
    have huEB : uE = uB := by
      rw [hsplitE, hsplitB]; exact Finset.prod_congr rfl (fun i _ => by rw [hex i])
    have hvv : ∀ i, vE.eval (x i) = vB.eval (x i) := fun i => by
      have key : ∀ (t : ℤ_[p]) (ht : t ∈ Ip p), t = 0 →
          evz t ht (Y i) = PowerSeries.constantCoeff (Y i) := by
        intro t ht h; subst h; exact evz_zero _
      have := hev i
      rw [key _ _ (hτi i), hY0 i, hex] at this
      exact this.symm
    have hxinj' : Function.Injective x := fun i j h => hxinj (by simp only [h])
    have hvEB' : vE = vB := by
      by_cases hd0 : d₀ = 0
      · have h1 : vB = 0 := hvB.resolve_right (by omega)
        have h2 : vE = 0 := hvE.resolve_right (by rw [hdE]; omega)
        rw [h1, h2]
      have hlt : (vE - vB).natDegree < Fintype.card (Fin d₀) := by
        rw [Fintype.card_fin]
        refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rcases hvE with h | h
          · rw [h, natDegree_zero]; omega
          · rw [hdE] at h; exact h
        · rcases hvB with h | h
          · rw [h, natDegree_zero]; omega
          · exact h
      exact sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hxinj'
        (fun i => by rw [eval_sub, hvv, sub_self]) hlt)
    exact hne ⟨huEB, hvEB'⟩
  -- the kernel theorem
  refine kernel_padic hp2 hdg hN hf hfo x hxinj Y hY ?_ τ hτ hτ0 u u' hunit ?_ ?_ hinf
  · intro i; rw [hY0 i]; exact hvBu i
  · intro i; rw [Polynomial.coe_pow]; exact hu i
  · intro i; rw [Polynomial.coe_pow, Polynomial.coe_X]; exact hu' i

end PlacesK

end Risch.Jac
