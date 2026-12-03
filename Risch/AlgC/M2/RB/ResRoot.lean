import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M1.ResZeroIff
import Risch.AlgC.M1.TragerSuper

/-!
# ADR 0058 part B, B3: M2-S21′ `res_root` (the residues are `e·z`, `z` zero or a root of `R`)

M2-S21 as signed was false (T7; `Test/Adr58BB3S21Counter.lean`); M2-S21′ (ADR §11h, signed off
2026-11-30): at a `DPlace` the residue of the `y^{≥1}` part is `e·z` with `1 ≤ e` and `z = 0` or a root
of `resPoly (upper (red inp))`. M1-S13's argument on `red inp` without its rationality step:
`up_decomp`, `DPlace.cases`, `DPlace.res_fin`, `res_inf_y`, and `rMath_map`'s factorization.
-/

open Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Polynomial CompPoly

namespace Risch.AlgC.M2

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- A point value `G(α, β)/D′(α)` over a root of `D` is a root of `resPoly (upper J)`. -/
lemma cval_resPoly_pt_of {J : AlgInput} {T : PQ} (hT : superF J.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) [Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) {α β : Ck} (hα : α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots)
    (hβ : β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots)) :
    cval (gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
      (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α) (resPoly (upper J)) = 0 := by
  have hn2 : 2 ≤ J.C.n := two_le_n_of_superF hT
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hres : resPoly (upper J) = rPoly J.C.n T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c := by
    simp only [resPoly, show (upper J).C = J.C from rfl, hT, gOf_upper]
  have hP := toPoly_rPoly J.C.n (by omega) T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c
  have hmap := rMath_map (algebraMap ℚ Ck) J.C.n (by omega) (tp T) (tp (hermOf J.C (gOf J)).r.d)
    (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
  have hD' : (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α ≠ 0 := by
    have := hDs.aeval_derivative_ne_zero (x := α)
      (by rw [coe_aeval_eq_eval]; exact (mem_roots hDs.ne_zero).1 hα)
    rwa [coe_aeval_eq_eval] at this
  rw [cval, hres, eval₂_eq_eval_map, hP]
  erw [hmap]
  rw [eval_mul, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero]
  · exact mul_zero _
  rw [Multiset.map_map]
  refine Multiset.mem_map.2 ⟨(-gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β,
    -(derivative (mC (tp (hermOf J.C (gOf J)).r.d))).eval α), ?_, ?_⟩
  · simp only [ptsPairs, Multiset.mem_bind, Multiset.mem_map]
    exact ⟨α, hα, β, hβ, rfl⟩
  · simp only [Function.comp, eval_sub, eval_C, eval_mul, eval_X]
    field_simp
    ring

/-- A point value `G(α, β)/D′(α)` over a root of `D` is a root of `resPoly (upper J)`. -/
lemma cval_resPoly_pt {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {T : PQ}
    (hT : superF J.C = some T) {α β : Ck} (hα : α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots)
    (hβ : β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots)) :
    cval (gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
      (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval α) (resPoly (upper J)) = 0 := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T', hT', hsq⟩ := squarefree_of_superM1 hS
  obtain ⟨T'', hT'', -, hd2, -⟩ := infData_facts hS
  rw [hT] at hT' hT''; obtain rfl := Option.some.inj hT'; obtain rfl := Option.some.inj hT''
  exact cval_resPoly_pt_of hT hsq (by omega) hd hα hβ

/-- M2-S21′, in the section variables' binder order (`res_root` below has the signed one). -/
theorem res_root_aux {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ∃ (e : ℕ) (z : Ck), 1 ≤ e ∧ p.res (R.gVal - g0Val R) = (e : Ck) * z ∧
      (z = 0 ∨ cval z (resPoly (upper (red inp))) = 0) := by
  classical
  obtain ⟨hsup, hd⟩ := hS
  set J := red inp with hJ
  have hSJ : superM1 J.C = true := hsup
  have hdJ : J.den ≠ 0 := hd
  have hlenJ : J.num.length ≤ J.C.n := length_red inp
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hSJ)⟩
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hSJ
  -- the residue of `inp` is that of `red inp`
  have hg0 : g0Val R.toRed = g0Val R := by
    show R.vx ((yreduce inp.C.n inp.C.low inp.num).getD 0 0) / R.vx inp.den =
      R.vx (inp.num.getD 0 0) / R.vx inp.den
    congr 2
    have h0 : inp.num.length - inp.C.n = 0 := by omega
    simp only [yreduce, h0, List.range_zero, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by have : 2 ≤ inp.C.n := hn2; omega)]
    rfl
  have hval : R.gVal - g0Val R = R.toRed.gVal - g0Val R.toRed := by rw [gVal_red hsup, hg0]
  rw [hval]
  set R' := R.toRed
  have hh := checkHerm_hermOf J.C hSJ (gOf J) hdJ
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  obtain ⟨hup, hr0⟩ := up_decomp hSJ hdJ hlenJ R'
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add]
  rcases DPlace.cases R' p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · obtain ⟨-, hYn⟩ := DPlace.y_reg hSJ R' p hT hx
    rw [DPlace.res_fin hSJ R' p hT hx he hse _ _ hDrs]
    lift e to ℕ using (by omega)
    split_ifs with hroot
    · refine ⟨e, gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
        ((p.φ R'.x).coeff 0) ((p.φ R'.y).coeff 0) / (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval
        ((p.φ R'.x).coeff 0), by exact_mod_cast he, by rw [Int.cast_natCast, mul_div_assoc]; rfl, Or.inr ?_⟩
      have hmem : (p.φ R'.y).coeff 0 ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval
          ((p.φ R'.x).coeff 0)) : Ck[X]).roots) := by
        rw [mem_roots (X_pow_sub_C_ne_zero (by omega) _)]
        simp [hYn]
      exact cval_resPoly_pt hSJ hdJ hT ((mem_roots hDrs.ne_zero).2 hroot) hmem
    · exact ⟨1, 0, le_rfl, by simp, Or.inl rfl⟩
  · refine ⟨1, 0, le_rfl, ?_, Or.inl rfl⟩
    rw [mul_zero, Finset.sum_div, DPlace.res_sum, Finset.sum_eq_zero]
    intro k hk
    rw [mul_div_right_comm, ← map_div₀]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
        DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
    · exact res_inf_y hSJ R' p he hx hk1 (Finset.mem_range.1 hk) _

/-- **M2-S21′ (ADR §11h; amended 2026-11-30).** -/
theorem res_root {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ∃ (e : ℕ) (z : Ck), 1 ≤ e ∧ p.res (R.gVal - g0Val R) = (e : Ck) * z ∧
      (z = 0 ∨ cval z (resPoly (upper (red inp))) = 0) :=
  res_root_aux hS hlen R p

end Risch.AlgC.M2
