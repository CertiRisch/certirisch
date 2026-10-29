import Risch.Rational.RothsteinTrager
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The logarithmic part in the rational-residue case (task 4b)

Bronstein, *Symbolic Integration I* (2nd ed.), Thm 2.4.1, p.47 (Rothstein,
Trager): let `D` be squarefree, `deg A < deg D`, and
`R(z) = res_x(D, A − z·D′)`. If every root of `R` (in an algebraic closure)
lies in a finite set `s` of constants, then
`A/D = Σ_{a∈s} a·Gₐ′/Gₐ` with `Gₐ = gcd(D, A − a·D′)` (`rt_identity`).

Proof: at a root `β` of `D`, the residue `A(β)/D′(β)` is a root of `R`
(a common root of `D` and `A − r·D′` makes the resultant vanish), hence some
`a ∈ s`, and `x − β` divides `Gₐ`; so `D ∣ ∏ Gₐ` (`dvd_prod_logArg`). The `Gₐ`
are pairwise coprime because `D` is squarefree, so `∏ Gₐ ∣ D` and
`D = c·∏ Gₐ`. Finally `A − c·Σ a·Gₐ′·∏_{b≠a} G_b` is divisible by every `Gₐ`
and has degree `< deg D`, so it is `0` (`rt_numerator`).

The hypothesis on `s` is what the executable integrator checks: the
Rothstein–Trager resultant deflates to a constant over the listed roots.
-/

namespace Risch.RT

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- `Gₐ = gcd(D, A − a·D′)`, normalized. -/
noncomputable def logArg (A D : K[X]) (a : K) : K[X] :=
  normalize (EuclideanDomain.gcd D (A - C a * derivative D))

lemma logArg_dvd_left (A D : K[X]) (a : K) : logArg A D a ∣ D :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)

lemma logArg_dvd_right (A D : K[X]) (a : K) : logArg A D a ∣ A - C a * derivative D :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)

lemma gcd_ne_zero {A D : K[X]} (hD : D ≠ 0) (a : K) :
    EuclideanDomain.gcd D (A - C a * derivative D) ≠ 0 :=
  fun h => hD (EuclideanDomain.gcd_eq_zero_iff.mp h).1

lemma logArg_monic {A D : K[X]} (hD : D ≠ 0) (a : K) : (logArg A D a).Monic :=
  monic_normalize (gcd_ne_zero hD a)

lemma logArg_ne_zero {A D : K[X]} (hD : D ≠ 0) (a : K) : logArg A D a ≠ 0 :=
  (logArg_monic hD a).ne_zero

/-- Over any field, a common root makes the resultant vanish (at any sizes
bounding the degrees). -/
lemma resultant_eq_zero_of_eval {L : Type*} [Field L] {f g : L[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : m ≠ 0) {β : L}
    (h1 : f.eval β = 0) (h2 : g.eval β = 0) : resultant f g m n = 0 := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hm)
  have := congrArg (eval β) h
  simpa [h1, h2] using this.symm

omit [DecidableEq K] in
lemma rtResultantMath_map {L : Type*} [Field L] (φ : K →+* L) (A D : K[X]) :
    (rtResultantMath A D).map φ = rtResultantMath (A.map φ) (D.map φ) := by
  have hC : (mapRingHom φ).comp (C : K →+* K[X]) = (C : L →+* L[X]).comp φ := by
    ext; simp
  rw [rtResultantMath, rtResultantMath, natDegree_map, ← coe_mapRingHom, ← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, hC, coe_mapRingHom, Polynomial.map_map]
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map,
      Polynomial.map_C, coe_mapRingHom, map_X, hC, derivative_map, Polynomial.map_map,
      Polynomial.map_map]

variable [CharZero K]

lemma isCoprime_logArg {A D : K[X]} (hD : D ≠ 0) (hsq : Squarefree D) {a b : K} (hab : a ≠ b) :
    IsCoprime (logArg A D a) (logArg A D b) := by
  have hsep : IsCoprime D (derivative D) := PerfectField.separable_iff_squarefree.mpr hsq
  refine isCoprime_of_dvd _ _ (fun h => logArg_ne_zero hD a h.1) fun z hz _ hza hzb => ?_
  have h1 : z ∣ D := hza.trans (logArg_dvd_left A D a)
  have h2 : z ∣ C (b - a) * derivative D := by
    have := dvd_sub (hza.trans (logArg_dvd_right A D a)) (hzb.trans (logArg_dvd_right A D b))
    convert this using 1; rw [map_sub]; ring
  have h3 : z ∣ derivative D :=
    (IsUnit.dvd_mul_left (isUnit_C.mpr (sub_ne_zero.mpr hab.symm).isUnit)).mp h2
  exact (mem_nonunits_iff.mp hz) (hsep.isUnit_of_dvd' h1 h3)

/-- **Every root of `D` lies on some `Gₐ`**, if every root of `R` (in an
algebraic closure) is one of the `a ∈ s`: at a root `β` of `D` the residue
`A(β)/D′(β)` is a root of `R` (Bronstein SI-I Thm 2.4.1, p.47). -/
lemma dvd_prod_logArg {A D : K[X]} (hD : D ≠ 0) (hsq : Squarefree D)
    (hdeg : A.natDegree < D.natDegree) (s : Finset K)
    (hR : ∀ r : AlgebraicClosure K,
      ((rtResultantMath A D).map (algebraMap K (AlgebraicClosure K))).eval r = 0 →
        ∃ a ∈ s, r = algebraMap K (AlgebraicClosure K) a) :
    D ∣ ∏ a ∈ s, logArg A D a := by
  classical
  set L := AlgebraicClosure K
  set φ := algebraMap K L
  rw [← map_dvd_map' φ]
  set D' := D.map φ with hD'def
  have hD' : D' ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hD
  have hsep : D'.Separable := (PerfectField.separable_iff_squarefree.mpr hsq).map
  have hP : (∏ a ∈ s, logArg A D a).map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr
      (Finset.prod_ne_zero_iff.mpr fun a _ => logArg_ne_zero hD a)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits D').natDegree_eq_card_roots.symm]
  rw [C_mul_dvd (leadingCoeff_ne_zero.mpr hD'), Multiset.prod_X_sub_C_dvd_iff_le_roots hP,
    Multiset.le_iff_subset (nodup_roots hsep)]
  intro β hβ
  have hDβ : D'.eval β = 0 := (mem_roots hD').mp hβ
  have hD'β : (derivative D').eval β ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hsep
    intro h0
    have := congrArg (eval β) huv
    simp [hDβ, h0] at this
  set r := (A.map φ).eval β / (derivative D').eval β
  have hdegm : D'.natDegree = D.natDegree := natDegree_map φ
  obtain ⟨a, ha, hra⟩ := hR r (by
    rw [rtResultantMath_map, eval_rtResultantMath]
    refine resultant_eq_zero_of_eval le_rfl ?_ (by rw [natDegree_map]; omega) hDβ ?_
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_map, natDegree_map]; omega
      · exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans le_rfl)
    · rw [eval_sub, eval_mul, eval_C]
      simp only [r]
      rw [div_mul_cancel₀ _ hD'β, sub_self])
  rw [mem_roots hP, IsRoot, Polynomial.map_prod, eval_prod]
  refine Finset.prod_eq_zero ha ?_
  rw [logArg, normalize_apply, Polynomial.map_mul, eval_mul, ← gcd_map,
    EuclideanDomain.gcd_eq_gcd_ab, eval_add, eval_mul, eval_mul]
  have hX : ((A - C a * derivative D).map φ).eval β = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, ← derivative_map, eval_sub,
      eval_mul, eval_C, ← hra]
    simp only [r]
    rw [div_mul_cancel₀ _ hD'β, sub_self]
  rw [← hD'def, hDβ, hX]; ring

lemma prod_logArg_dvd {A D : K[X]} (hD : D ≠ 0) (hsq : Squarefree D) (s : Finset K) :
    ∏ a ∈ s, logArg A D a ∣ D :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hab => isCoprime_logArg hD hsq hab)
    fun a _ => logArg_dvd_left A D a


/-- **The Rothstein–Trager identity** (Bronstein SI-I Thm 2.4.1, p.47): if
`D` is squarefree, `deg A < deg D`, and every root of `R = res_x(D, A − z·D′)`
is in `s`, then `A = c·Σ_{a∈s} a·Gₐ′·∏_{b≠a} G_b` with `D = c·∏ Gₐ`. -/
lemma rt_numerator {A D : K[X]} (hD : D ≠ 0) (hsq : Squarefree D)
    (hdeg : A.natDegree < D.natDegree) (s : Finset K)
    (hR : ∀ r : AlgebraicClosure K,
      ((rtResultantMath A D).map (algebraMap K (AlgebraicClosure K))).eval r = 0 →
        ∃ a ∈ s, r = algebraMap K (AlgebraicClosure K) a) :
    ∃ c : K, c ≠ 0 ∧ D = (∏ a ∈ s, logArg A D a) * C c ∧
      A = C c * ∑ a ∈ s, C a * (derivative (logArg A D a) *
        ∏ b ∈ s.erase a, logArg A D b) := by
  set G := logArg A D
  set P := ∏ a ∈ s, G a
  have hPm : P.Monic := monic_prod_of_monic _ _ fun a _ => logArg_monic hD a
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (prod_logArg_dvd hD hsq s)
    (dvd_prod_logArg hD hsq hdeg s hR)
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc0 : c ≠ 0 := hc.ne_zero
  have hDP : D = P * C c := by rw [hcu]; exact hu.symm
  refine ⟨c, hc0, hDP, ?_⟩
  set N := ∑ a ∈ s, C a * (derivative (G a) * ∏ b ∈ s.erase a, G b)
  have hdegP : P.natDegree = D.natDegree := by rw [hDP, natDegree_mul_C hc0]
  -- `P ∣ A − c·N`, checked factor by factor
  have hdvd : P ∣ A - C c * N := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab => isCoprime_logArg hD hsq hab)
      fun a ha => ?_
    have hD' : derivative D = C c * ∑ b ∈ s, (∏ x ∈ s.erase b, G x) * derivative (G b) := by
      rw [hDP, derivative_mul, derivative_C, MulZeroClass.mul_zero, add_zero,
        derivative_prod_finset, mul_comm]
    have hdiff : C a * derivative D - C c * N =
        C c * ∑ b ∈ s, (C a - C b) * (derivative (G b) * ∏ x ∈ s.erase b, G x) := by
      simp only [N]
      rw [hD', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hsplit : A - C c * N = (A - C a * derivative D) +
        C c * ∑ b ∈ s.erase a, (C a - C b) * (derivative (G b) * ∏ x ∈ s.erase b, G x) := by
      rw [Finset.sum_erase s (f := fun b => (C a - C b) * (derivative (G b) *
        ∏ x ∈ s.erase b, G x)) (by simp), ← hdiff]
      ring
    rw [hsplit]
    refine dvd_add (logArg_dvd_right A D a) (dvd_mul_of_dvd_right (Finset.dvd_sum fun b hb => ?_) _)
    have hab : a ∈ s.erase b := Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) h.symm, ha⟩
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem G hab) _) _
  -- degrees: `deg (A − c·N) < deg P`
  have hN : N.natDegree ≤ P.natDegree - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun b hb => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    by_cases h0 : (G b).natDegree = 0
    · rw [derivative_of_natDegree_zero h0, MulZeroClass.zero_mul, natDegree_zero]
      exact Nat.zero_le _
    have hprod : P.natDegree = (G b).natDegree + (∏ x ∈ s.erase b, G x).natDegree := by
      rw [← natDegree_mul (logArg_ne_zero hD b)
        (Finset.prod_ne_zero_iff.mpr fun x _ => logArg_ne_zero hD x), Finset.mul_prod_erase s G hb]
    refine natDegree_mul_le.trans ?_
    have := natDegree_derivative_le (G b)
    omega
  have hlt : (A - C c * N).natDegree < P.natDegree := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) ?_)
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    omega
  exact (sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdvd hlt))

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- The identity in `K(x)`: `A/D = Σ_{a∈s} a·Gₐ′/Gₐ`. -/
theorem rt_identity {A D : K[X]} (hD : D ≠ 0) (hsq : Squarefree D)
    (hdeg : A.natDegree < D.natDegree) (s : Finset K)
    (hR : ∀ r : AlgebraicClosure K,
      ((rtResultantMath A D).map (algebraMap K (AlgebraicClosure K))).eval r = 0 →
        ∃ a ∈ s, r = algebraMap K (AlgebraicClosure K) a) :
    ι A / ι D = ∑ a ∈ s, RatFunc.C a * (ι (derivative (logArg A D a)) / ι (logArg A D a)) := by
  obtain ⟨c, hc0, hDP, hA⟩ := rt_numerator hD hsq hdeg s hR
  set G := logArg A D with hGdef
  have hι : ∀ {p : K[X]}, p ≠ 0 → ι p ≠ 0 := fun h => RatFunc.algebraMap_ne_zero h
  have hG : ∀ a, ι (logArg A D a) ≠ 0 := fun a => hι (logArg_ne_zero hD a)
  have hP : ι (∏ a ∈ s, logArg A D a) ≠ 0 :=
    hι (Finset.prod_ne_zero_iff.mpr fun a _ => logArg_ne_zero hD a)
  have hCc : ι (C c) ≠ 0 := hι (C_ne_zero.mpr hc0)
  rw [hA, hDP, map_mul, map_mul, mul_comm (ι (C c)), mul_div_mul_right _ _ hCc, map_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hE : ι (∏ b ∈ s.erase a, logArg A D b) ≠ 0 :=
    hι (Finset.prod_ne_zero_iff.mpr fun b _ => logArg_ne_zero hD b)
  have hE' : ι (∏ b ∈ s.erase a, G b) ≠ 0 := hE
  have hGa : ι (G a) ≠ 0 := hG a
  rw [← Finset.mul_prod_erase s G ha, map_mul, map_mul, map_mul, RatFunc.algebraMap_C]
  field_simp

end Risch.RT
