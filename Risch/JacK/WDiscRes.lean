import Risch.JacK.ResChange
import Risch.JacK.FixedPoint
import Risch.Jac.Disc.ResidueMulti
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# ADR 0027 K3: the local residue at a Weierstrass disc

At a Weierstrass centre `r` (`s = y`, `x(s) = r + S(s²)`, `S(w) = w·U₀(w)`), the disc's residue
`res_{s^{2ej}}(ω·φ^j)` (`ω = 2H(x)S′(s²) ds`, `φ = (a + s·b)(x)/(s^{2e}·unit)`) equals the `x`-line
residue at `r` of `2H·Q_j/Den^j` (`(a + by)^j = P_j + Q_j·y`, `Den = (x − r)^e·Wo`), i.e.
`resP((X − r)^{ej}, rr)` for the partial-fraction numerator `rr` (`wdisc_local_res`). The even part
`2H·P_j·(…)(s²)` has no odd coefficient; the odd part `s·O(s²)` gives `coeff_{ej−1} O`, which
`res_change` identifies with the `x`-line coefficient.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

/-- The `y`-split of `(a + b·y)^j` (`tr`) in any commutative ring with `y₀² = f(x₀)`. -/
lemma pow_branch_gen {S : Type*} [CommRing S] {R : Type*} [CommRing R] [Algebra R S]
    (a b f : R[X]) (x₀ y₀ : S) (hy : y₀ ^ 2 = aeval x₀ f) (j : ℕ) :
    (aeval x₀ a + aeval x₀ b * y₀) ^ j = aeval x₀ (tr a b f j).1 + aeval x₀ (tr a b f j).2 * y₀ := by
  induction j with
  | zero => simp [tr]
  | succ j ih =>
    rw [pow_succ, ih]
    simp only [tr, map_add, map_mul]
    linear_combination (aeval x₀ (tr a b f j).2 * aeval x₀ b) * hy

variable {p : ℕ} [hp : Fact p.Prime]

lemma cf_X_pow (m n : ℕ) (hm : 1 ≤ m) :
    cf ((X : ℤ_[p][X]) ^ m) n = if n = m - 1 then 1 else 0 := by
  rw [cf, resP_def, natDegree_X_pow]
  split_ifs with h
  · subst h
    rw [(modByMonic_eq_self_iff (monic_X_pow m)).2 (by
      rw [degree_X_pow, degree_X_pow]; exact_mod_cast Nat.sub_lt hm one_pos), coeff_X_pow,
      if_pos rfl]; simp
  · rcases lt_or_ge n m with hlt | hge
    · rw [(modByMonic_eq_self_iff (monic_X_pow m)).2 (by
        rw [degree_X_pow, degree_X_pow]; exact_mod_cast hlt), coeff_X_pow, if_neg (Ne.symm h)]
      simp
    · have : (X : ℤ_[p][X]) ^ m ∣ X ^ n := pow_dvd_pow X hge
      rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow m)).2 this, coeff_zero]; simp

/-- `res` at `Xᵐ` reads the coefficient `m − 1`. -/
lemma res_X_pow (m : ℕ) (hm : 1 ≤ m) (A : PowerSeries ℚ_[p]) :
    res ((X : ℤ_[p][X]) ^ m) A = PowerSeries.coeff (m - 1) A := by
  rw [res]
  simp_rw [cf_X_pow m _ hm, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq (m - 1) _

/-- `resP` at `(X − r)ᵐ` reads the coefficient `m − 1` of the shift. -/
lemma resP_X_sub_C_pow {R : Type*} [CommRing R] [IsDomain R] (r : R) (m : ℕ) (hm : 1 ≤ m)
    (N : R[X]) : resP ((X - C r) ^ m) N = (N.comp (X + C r)).coeff (m - 1) := by
  rw [← resP_comp_X_add_C ((monic_X_sub_C r).pow m) N r, pow_comp, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, resP_def, natDegree_X_pow]
  set M := N.comp (X + C r)
  have h := modByMonic_add_div M (X ^ m)
  have := congrArg (coeff · (m - 1)) h
  simp only [coeff_add, coeff_X_pow_mul', if_neg (by omega : ¬ m ≤ m - 1), add_zero] at this
  exact this

local notation "ddz" => PowerSeries.derivative (R := ℤ_[p])
local notation "ddq" => PowerSeries.derivative (R := ℚ_[p])

lemma toQ_dd (G : PowerSeries ℤ_[p]) : toQ (ddz G) = ddq (toQ G) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_map, map_mul]
  congr 1

lemma toQ_aeval (S : PowerSeries ℤ_[p]) (N : ℤ_[p][X]) :
    toQ (aeval S N) = aeval (toQ S) (N.map (PadicInt.Coe.ringHom (p := p))) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext c n
  simp [PowerSeries.coeff_C]

/-- `res_change` over `ℤ_p`. -/
lemma res_change_zp {U Uinv : PowerSeries ℤ_[p]} (hUi : U * Uinv = 1) (N : ℤ_[p][X]) (m : ℕ)
    (hm : 1 ≤ m) :
    PowerSeries.coeff (m - 1) (aeval (PowerSeries.X * U) N * ddz (PowerSeries.X * U) * Uinv ^ m) =
      N.coeff (m - 1) := by
  apply Subtype.ext
  have hU0 : PowerSeries.constantCoeff (toQ U) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.constantCoeff ∘ toQ) hUi
    simp only [Function.comp_apply, map_mul, map_one, h0, zero_mul] at this
    exact zero_ne_one this
  have hinv : toQ Uinv = (toQ U)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hU0, mul_comm, ← map_mul, hUi, map_one]
  have h := res_change hU0 (N.map (PadicInt.Coe.ringHom (p := p))) m hm
  rw [coeff_map] at h
  have e : toQ (aeval (PowerSeries.X * U) N * ddz (PowerSeries.X * U) * Uinv ^ m) =
      aeval (PowerSeries.X * toQ U) (N.map (PadicInt.Coe.ringHom (p := p))) *
        ddq (PowerSeries.X * toQ U) * (toQ U)⁻¹ ^ m := by
    rw [map_mul, map_mul, map_pow, toQ_aeval, toQ_dd, hinv, map_mul, PowerSeries.map_X]
  have := congrArg (PowerSeries.coeff (m - 1)) e
  rw [PowerSeries.coeff_map, h] at this
  exact this

local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero

lemma coeff_expand_two_odd (A : PowerSeries ℤ_[p]) (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff (2 * m - 1) (E2 A) = 0 :=
  PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)

lemma coeff_X_expand_two (B : PowerSeries ℤ_[p]) (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff (2 * m - 1) (PowerSeries.X * E2 B) = PowerSeries.coeff (m - 1) B := by
  rw [show 2 * m - 1 = (2 * (m - 1)) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_expand_mul]

/-- **The local residue at a Weierstrass disc.** -/
theorem wdisc_local_res {f a b H rr T Wo : ℤ_[p][X]} {r : ℤ_[p]} {U0 U0inv Woinv : PowerSeries ℤ_[p]}
    (hU0 : aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X)
    (hU0i : U0 * U0inv = 1)
    (hWo : aeval (PowerSeries.C r + PowerSeries.X * U0) Wo * Woinv = 1)
    {e j : ℕ} (hej : 1 ≤ e * j)
    (hdec : C 2 * H * (tr a b f j).2 = rr * Wo ^ j + (X - C r) ^ (e * j) * T) :
    res ((X : ℤ_[p][X]) ^ (2 * (e * j)))
      (toQ (E2 (PowerSeries.C 2 * aeval (PowerSeries.C r + PowerSeries.X * U0) H *
          ddz (PowerSeries.X * U0))) *
        toQ ((aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) a +
            PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) b) *
          E2 (U0inv ^ e * Woinv)) ^ j) =
      ((resP ((X - C r) ^ (e * j)) rr : ℤ_[p]) : ℚ_[p]) := by
  set xw := PowerSeries.C r + PowerSeries.X * U0 with hxw
  set xs := E2 xw
  have hxs : aeval xs f = PowerSeries.X ^ 2 := by
    rw [show xs = E2 xw from rfl, Polynomial.aeval_algHom_apply, hU0, PowerSeries.expand_X]
  -- the `y`-split at `s`
  have hsplit := pow_branch_gen a b f xs PowerSeries.X hxs.symm j
  have hE : ∀ P : ℤ_[p][X], aeval xs P = E2 (aeval xw P) := fun P =>
    Polynomial.aeval_algHom_apply _ _ _
  set Pj := (tr a b f j).1
  set Qj := (tr a b f j).2
  set ωw := PowerSeries.C 2 * aeval xw H * ddz (PowerSeries.X * U0)
  set Iw := U0inv ^ e * Woinv
  have hint : E2 ωw * ((aeval xs a + PowerSeries.X * aeval xs b) * E2 Iw) ^ j =
      E2 (ωw * Iw ^ j * aeval xw Pj) + PowerSeries.X * E2 (ωw * Iw ^ j * aeval xw Qj) := by
    rw [mul_pow, show aeval xs a + PowerSeries.X * aeval xs b =
      aeval xs a + aeval xs b * PowerSeries.X by ring, hsplit, hE, hE]
    simp only [map_mul (PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero),
      map_pow (PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero)]
    ring
  rw [← map_pow, ← map_mul, hint, res_X_pow _ (by omega), PowerSeries.coeff_map, map_add,
    coeff_expand_two_odd _ _ hej, zero_add, coeff_X_expand_two _ _ hej]
  have hX : aeval xw (X - C r : ℤ_[p][X]) = PowerSeries.X * U0 := by
    rw [map_sub, aeval_X, aeval_C, hxw, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]; ring
  have h2HQ : PowerSeries.C 2 * aeval xw H * aeval xw Qj =
      aeval xw rr * aeval xw Wo ^ j + (PowerSeries.X * U0) ^ (e * j) * aeval xw T := by
    have := congrArg (aeval xw) hdec
    rw [map_mul, map_mul, aeval_C, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, map_add, map_mul, map_mul, map_pow, map_pow, hX] at this
    rw [← this]
  have hprod : ωw * Iw ^ j * aeval xw Qj =
      aeval xw rr * ddz (PowerSeries.X * U0) * U0inv ^ (e * j) +
        PowerSeries.X ^ (e * j) * (U0 ^ (e * j) * aeval xw T * ddz (PowerSeries.X * U0) *
          U0inv ^ (e * j) * Woinv ^ j) := by
    have hWoj : aeval xw Wo ^ j * Woinv ^ j = 1 := by rw [← mul_pow, hWo, one_pow]
    calc ωw * Iw ^ j * aeval xw Qj
        = (PowerSeries.C 2 * aeval xw H * aeval xw Qj) * ddz (PowerSeries.X * U0) *
            (U0inv ^ e * Woinv) ^ j := by simp only [ωw, Iw]; ring
      _ = _ := by
        rw [h2HQ, mul_pow, mul_pow, ← pow_mul]
        linear_combination (aeval xw rr * ddz (PowerSeries.X * U0) * U0inv ^ (e * j)) * hWoj
  rw [hprod, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hrr : aeval xw rr = aeval (PowerSeries.X * U0) (rr.comp (X + C r)) := by
    rw [aeval_comp, map_add, aeval_X, aeval_C, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, hxw, add_comm]
  rw [hrr, res_change_zp hU0i _ _ hej, resP_X_sub_C_pow r _ hej]
  rfl

/-! ## The residue at `∞` (polynomial form) -/

section ResInf

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Finite residues = coefficient at `∞`.** For monic `G` of degree `m ≥ 1` and `N` of degree
`≤ n` (`m ≤ n + 1`): `resP G N` (the sum of the finite residues of `N/G`) is the coefficient of
`z^{n+1−m}` in `N*/G*` (`N* = zⁿN(1/z)`, `G* = zᵐG(1/z)`, `G*(0) = 1`): with `N = ρ + Gq`,
`N* = ρ* + G*·q*`, `deg q* ≤ n − m`, and `ρ*` is `z^{n+1−m}` times a series with constant term
`ρ_{m−1}`. -/
theorem resP_eq_coeff_reflect {G N : R[X]} (hG : G.Monic) {m n : ℕ} (hm : G.natDegree = m)
    (hm1 : 1 ≤ m) (hn : N.natDegree ≤ n) (hnm : m ≤ n + 1) {Ginv : PowerSeries R}
    (hGi : ((G.reflect m : R[X]) : PowerSeries R) * Ginv = 1) :
    resP G N =
      PowerSeries.coeff (n + 1 - m) (((N.reflect n : R[X]) : PowerSeries R) * Ginv) := by
  set ρ := N %ₘ G
  set q := N /ₘ G
  have hdec : N = ρ + G * q := (modByMonic_add_div N G).symm
  have hρdeg : ρ.natDegree < m ∨ ρ = 0 := by
    by_cases h0 : ρ = 0
    · exact Or.inr h0
    · left
      have := degree_modByMonic_lt N hG
      rw [degree_eq_natDegree h0, degree_eq_natDegree hG.ne_zero, hm] at this
      exact_mod_cast this
  have hqdeg : q.natDegree ≤ n - m := by
    by_cases hq0 : q = 0
    · rw [hq0, natDegree_zero]; exact Nat.zero_le _
    rw [natDegree_divByMonic N hG, hm]
    have := hn
    omega
  have hG0 : PowerSeries.constantCoeff Ginv = 1 := by
    have := congrArg PowerSeries.constantCoeff hGi
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, ← hm, hG.coeff_natDegree, one_mul,
      map_one] at this
    exact this
  -- `reflect n (G q) = reflect m G * reflect (n − m) q`
  have hGq : (G * q).reflect n = G.reflect m * q.reflect (n - m) := by
    by_cases hmn : m ≤ n
    · have := reflect_mul G q (by rw [hm]) hqdeg
      rwa [show m + (n - m) = n by omega] at this
    · have hq0 : q = 0 := by
        rw [show q = N /ₘ G from rfl, divByMonic_eq_zero_iff hG, degree_eq_natDegree hG.ne_zero, hm]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : N.natDegree < m))
      rw [hq0]; simp
  -- `X^{n+1−m} ∣ reflect n ρ`
  set M := n + 1 - m
  have hρX : X ^ M ∣ ρ.reflect n := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_reflect, revAt_le (by omega)]
    rcases hρdeg with h | h
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, coeff_zero]
  obtain ⟨T, hT⟩ := hρX
  have hT0 : T.coeff 0 = ρ.coeff (m - 1) := by
    have := congrArg (coeff · M) hT
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at this
    rw [← this, coeff_reflect, revAt_le (by omega), show n - M = m - 1 by omega]
  have hNr : N.reflect n = X ^ M * T + G.reflect m * q.reflect (n - m) := by
    conv_lhs => rw [hdec]
    rw [reflect_add, hGq, hT]
  have hq' : PowerSeries.coeff M ((q.reflect (n - m) : R[X]) : PowerSeries R) = 0 := by
    rw [Polynomial.coeff_coe]
    by_cases hmn : m ≤ n
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (natDegree_reflect_le.trans (max_le le_rfl hqdeg)) (by show n - m < n + 1 - m; omega))
    · have hq0 : q = 0 := by
        rw [show q = N /ₘ G from rfl, divByMonic_eq_zero_iff hG, degree_eq_natDegree hG.ne_zero, hm]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : N.natDegree < m))
      rw [hq0]; simp
  have e : ((N.reflect n : R[X]) : PowerSeries R) * Ginv =
      PowerSeries.X ^ M * ((T : PowerSeries R) * Ginv) + ((q.reflect (n - m) : R[X]) : PowerSeries R) := by
    rw [hNr, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, add_mul]
    have : ((G.reflect m : R[X]) : PowerSeries R) * ((q.reflect (n - m) : R[X]) : PowerSeries R) * Ginv =
        ((q.reflect (n - m) : R[X]) : PowerSeries R) := by
      rw [mul_comm (↑(G.reflect m) : PowerSeries R), mul_assoc, hGi, mul_one]
    rw [this, mul_assoc]
  rw [e, map_add, hq', add_zero, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hG0, mul_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hT0, resP_def, hm]

end ResInf

end Risch.JacK

/-! ## The trace at `∞`: reflected -/

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {R : Type*} [CommRing R]

/-- **The reflected trace.** With `A^# = reflect K A`, `B^# = reflect (K − g − 1) B`,
`F* = reflect (2g + 2) f` (`deg A ≤ K`, `deg B ≤ K − g − 1`, `deg f ≤ 2g + 2`, `K ≥ g + 1`),
`(A^# + B^#η)^j = P^#_j + Q^#_j η` (`η² = F*`) has `P^#_j = reflect (jK) P_j`,
`Q^#_j = reflect (jK − g − 1) Q_j`, and the degree bounds propagate. -/
theorem tr_reflect {A B f : R[X]} {g K : ℕ} (hK : g + 1 ≤ K) (hA : A.natDegree ≤ K)
    (hB : B.natDegree ≤ K - (g + 1)) (hf : f.natDegree ≤ 2 * g + 2) (j : ℕ) :
    (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1)).1 =
        (tr A B f (j + 1)).1.reflect ((j + 1) * K) ∧
      (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1)).2 =
        (tr A B f (j + 1)).2.reflect ((j + 1) * K - (g + 1)) ∧
      (tr A B f (j + 1)).1.natDegree ≤ (j + 1) * K ∧
      (tr A B f (j + 1)).2.natDegree ≤ (j + 1) * K - (g + 1) := by
  induction j with
  | zero =>
    simp only [tr, mul_one, mul_zero, add_zero, zero_add, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa using hA
    · simpa using hB
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set P := (tr A B f (j + 1)).1
    set Q := (tr A B f (j + 1)).2
    have e1 : (tr A B f (j + 1 + 1)).1 = A * P + B * Q * f := rfl
    have e2 : (tr A B f (j + 1 + 1)).2 = A * Q + B * P := rfl
    have e1' : (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1 + 1)).1 =
        A.reflect K * (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1)).1 +
        B.reflect (K - (g + 1)) *
          (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1)).2 *
          f.reflect (2 * g + 2) := rfl
    have e2' : (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1 + 1)).2 =
        A.reflect K * (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1)).2 +
        B.reflect (K - (g + 1)) *
          (tr (A.reflect K) (B.reflect (K - (g + 1))) (f.reflect (2 * g + 2)) (j + 1)).1 := rfl
    have hidx1 : (j + 1 + 1) * K = K + (j + 1) * K := by ring
    have hidx2 : (j + 1 + 1) * K = K - (g + 1) + ((j + 1) * K - (g + 1)) + (2 * g + 2) := by
      have : g + 1 ≤ (j + 1) * K := le_trans hK (by nlinarith)
      zify [hK, this]; ring
    have hidx3 : (j + 1 + 1) * K - (g + 1) = K + ((j + 1) * K - (g + 1)) := by
      have : g + 1 ≤ (j + 1) * K := le_trans hK (by nlinarith)
      omega
    have hidx4 : (j + 1 + 1) * K - (g + 1) = K - (g + 1) + (j + 1) * K := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1', h1, h2, e1, reflect_add, hidx1, reflect_mul _ _ hA h3, ← hidx1, hidx2,
        reflect_mul _ _ (natDegree_mul_le.trans (add_le_add hB h4)) hf, reflect_mul _ _ hB h4]
    · rw [e2', h1, h2, e2, reflect_add, hidx3, reflect_mul _ _ hA h4, ← hidx3, hidx4,
        reflect_mul _ _ hB h3]
    · rw [e1]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by rw [hidx1]; exact add_le_add hA h3)
      · refine natDegree_mul_le.trans ((add_le_add (natDegree_mul_le.trans (add_le_add hB h4))
          hf).trans ?_)
        rw [hidx2]
    · rw [e2]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by rw [hidx3]; exact add_le_add hA h4)
      · exact natDegree_mul_le.trans (by rw [hidx4]; exact add_le_add hB h3)

end Risch.JacK

/-! ## Splitting off a unit modulo `X^E` -/

namespace Risch.JacK

open Polynomial

variable {R : Type*} [CommRing R]

/-- For `G` with `G·Ginv = 1` (series), `M = rr·G + X^E·T` with `rr = trunc_E (M·Ginv)`. -/
theorem exists_dec_unit (M G : R[X]) {Ginv : PowerSeries R} (hG : (G : PowerSeries R) * Ginv = 1)
    (E : ℕ) :
    ∃ T : R[X], M = PowerSeries.trunc E ((M : PowerSeries R) * Ginv) * G + X ^ E * T := by
  set rr := PowerSeries.trunc E ((M : PowerSeries R) * Ginv)
  suffices h : X ^ E ∣ M - rr * G by
    obtain ⟨T, hT⟩ := h; exact ⟨T, by linear_combination hT⟩
  rw [X_pow_dvd_iff]
  intro d hd
  -- as series: `M − rr·G = (M·Ginv − rr)·G`, and `M·Ginv − rr ≡ 0` below `E`
  have hs : ((M - rr * G : R[X]) : PowerSeries R) =
      ((M : PowerSeries R) * Ginv - (rr : PowerSeries R)) * G := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, sub_mul, mul_assoc, mul_comm Ginv, hG, mul_one]
  have hlow : ∀ i < E, PowerSeries.coeff i ((M : PowerSeries R) * Ginv - (rr : PowerSeries R)) = 0 := by
    intro i hi
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hi, sub_self]
  rw [← Polynomial.coeff_coe, hs]
  have hX : PowerSeries.X ^ E ∣ (M : PowerSeries R) * Ginv - (rr : PowerSeries R) :=
    PowerSeries.X_pow_dvd_iff.2 hlow
  obtain ⟨Z, hZ⟩ := hX
  rw [hZ, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

end Risch.JacK

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {R : Type*} [CommRing R]

lemma reflect_pow_of_le {D : R[X]} {m : ℕ} (hD : D.natDegree ≤ m) (j : ℕ) :
    (D ^ j).reflect (j * m) = D.reflect m ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, zero_mul, ← C_1, reflect_C, pow_zero, mul_one]
  | succ j ih =>
    have hdeg : (D ^ j).natDegree ≤ j * m :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left j hD)
    rw [pow_succ, show (j + 1) * m = j * m + m by ring, reflect_mul _ _ hdeg hD, ih, pow_succ]

end Risch.JacK

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ddz" => PowerSeries.derivative (R := ℤ_[p])
local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero

/-- **The residue at the disc of `∞`** (the Weierstrass disc `z = 0` of the reflected model
`η² = F*(z)`): it is minus the sum of the finite residues, `−resP(Den^j, 2H·Q_j)`. -/
theorem infdisc_res {f A B H Den : ℤ_[p][X]} {g K j : ℕ} (hg : 1 ≤ g)
    (hf : f.natDegree ≤ 2 * g + 2) (hK : g + 1 ≤ K) (hA : A.natDegree ≤ K)
    (hB : B.natDegree ≤ K - (g + 1)) (hH : H.natDegree ≤ g - 1) (hDen : Den.Monic)
    (hKD : Den.natDegree < K) (hj : 1 ≤ j) {U U' Wi : PowerSeries ℤ_[p]}
    (hU : aeval (PowerSeries.C 0 + PowerSeries.X * U) (f.reflect (2 * g + 2)) = PowerSeries.X)
    (hUi : U * U' = 1)
    (hWo : aeval (PowerSeries.C 0 + PowerSeries.X * U) (Den.reflect Den.natDegree) * Wi = 1) :
    res ((X : ℤ_[p][X]) ^ (2 * ((K - Den.natDegree) * j)))
      (toQ (E2 (PowerSeries.C 2 * aeval (PowerSeries.C 0 + PowerSeries.X * U) (-H.reflect (g - 1)) *
          ddz (PowerSeries.X * U))) *
        toQ ((aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (A.reflect K) +
            PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (B.reflect (K - (g + 1)))) *
          E2 (U' ^ (K - Den.natDegree) * Wi)) ^ j) =
      -((resP (Den ^ j) (C 2 * H * (tr A B f j).2) : ℤ_[p]) : ℚ_[p]) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  set m := Den.natDegree with hm
  set e := K - m
  set Dst := Den.reflect m
  obtain ⟨hP, hQ, hPd, hQd⟩ := tr_reflect (A := A) (B := B) (f := f) hK hA hB hf j'
  set Qj := (tr A B f (j' + 1)).2
  -- the inverse of `Den*`
  have hD0 : IsUnit (PowerSeries.constantCoeff (Dst : PowerSeries ℤ_[p])) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_reflect,
      revAt_le (Nat.zero_le _), Nat.sub_zero, hm, hDen.coeff_natDegree]
    exact isUnit_one
  obtain ⟨Du, hDu⟩ := PowerSeries.isUnit_iff_constantCoeff.2 hD0
  set Ginv := (↑Du⁻¹ : PowerSeries ℤ_[p]) ^ (j' + 1)
  have hGinv : ((Dst ^ (j' + 1) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Ginv = 1 := by
    rw [Polynomial.coe_pow, ← mul_pow, ← hDu, Units.mul_inv, one_pow]
  -- the decomposition for `wdisc_local_res`
  set M := C 2 * (-H.reflect (g - 1)) * (tr (A.reflect K) (B.reflect (K - (g + 1)))
    (f.reflect (2 * g + 2)) (j' + 1)).2
  obtain ⟨T, hT⟩ := exists_dec_unit M (Dst ^ (j' + 1)) hGinv (e * (j' + 1))
  have hej : 1 ≤ e * (j' + 1) := Nat.mul_pos (by omega) (by omega)
  have hloc := wdisc_local_res (r := 0) (rr := PowerSeries.trunc (e * (j' + 1))
    ((M : PowerSeries ℤ_[p]) * Ginv)) (T := T) (Wo := Dst) hU hUi hWo hej
    (by rw [map_zero, sub_zero]; exact hT)
  rw [hloc, resP_X_sub_C_pow 0 _ hej, map_zero, add_zero, comp_X, PowerSeries.coeff_trunc,
    if_pos (by omega)]
  -- `M = −reflect n (2·H·Q_j)`
  set n := (g - 1) + ((j' + 1) * K - (g + 1)) with hn
  set N := C 2 * H * Qj with hN
  have hHQ : H.reflect (g - 1) * (tr (A.reflect K) (B.reflect (K - (g + 1)))
      (f.reflect (2 * g + 2)) (j' + 1)).2 = (H * Qj).reflect n := by
    rw [hQ, reflect_mul _ _ hH hQd]
  have hM : M = -(N.reflect n) := by
    rw [show M = -(C 2 * (H.reflect (g - 1) * (tr (A.reflect K) (B.reflect (K - (g + 1)))
      (f.reflect (2 * g + 2)) (j' + 1)).2)) by simp only [M]; ring, hHQ, hN, mul_assoc,
      reflect_C_mul]
  have hNdeg : N.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add hH hQd)) |>.trans_eq'
      (by rw [hN, mul_assoc])
  rw [hM, Polynomial.coe_neg, neg_mul, map_neg]
  -- the residue at `∞`
  have hjK : g + 1 ≤ (j' + 1) * K := le_trans hK (by nlinarith)
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- no finite discs: `Den = 1`
    have hD1 : Den = 1 := eq_one_of_monic_natDegree_zero hDen (by rw [← hm]; exact hm0)
    have hDst : Dst = 1 := by simp only [Dst, hD1, hm0]; rw [← C_1, reflect_C]; simp
    have hG1 : Ginv = 1 := by
      have := hGinv; rw [hDst, one_pow, Polynomial.coe_one, one_mul] at this; exact this
    rw [hD1, one_pow, resP_one_left, hG1, mul_one, Polynomial.coeff_coe,
      coeff_eq_zero_of_natDegree_lt]
    · rfl
    · refine lt_of_le_of_lt (natDegree_reflect_le.trans (max_le le_rfl hNdeg)) ?_
      rw [show e * (j' + 1) = (j' + 1) * K by simp only [e, hm0, Nat.sub_zero]; ring]
      simp only [n]
      generalize (j' + 1) * K = b at hjK ⊢
      omega
  · have hGm : (Den ^ (j' + 1)).Monic := hDen.pow _
    have hGdeg : (Den ^ (j' + 1)).natDegree = (j' + 1) * m := by rw [hDen.natDegree_pow, hm]
    have hGi' : (((Den ^ (j' + 1)).reflect ((j' + 1) * m) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Ginv = 1 := by
      rw [reflect_pow_of_le (le_of_eq hm.symm) (j' + 1)]; exact hGinv
    have hmK : (j' + 1) * m + (j' + 1) ≤ (j' + 1) * K := by nlinarith
    have heq : e * (j' + 1) = (j' + 1) * K - (j' + 1) * m := by
      simp only [e]; rw [Nat.sub_mul, mul_comm K, mul_comm m]
    have hres := resP_eq_coeff_reflect hGm hGdeg (Nat.mul_pos (by omega) hmpos) hNdeg
      (by simp only [n]; generalize (j' + 1) * m = a at hmK ⊢
          generalize (j' + 1) * K = b at hmK hjK ⊢; omega) hGi'
    rw [hres, heq, show n + 1 - (j' + 1) * m = (j' + 1) * K - (j' + 1) * m - 1 by
      simp only [n]; generalize (j' + 1) * m = a at hmK ⊢
      generalize (j' + 1) * K = b at hmK hjK ⊢; omega]
    rfl

end Risch.JacK
