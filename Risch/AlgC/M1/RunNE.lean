import Risch.AlgC.M1.RunM1Total
import Risch.AlgC.M1.DPlaceOver

/-!
# ADR 0054 stage M1g-b: the `notElementary` answers (M1-S25a and the remainder)

* `embR_poly`: `embR` of a polynomial in `x` is its value at `R.x`.
* **M1-S25a `res_unseen`** (amendment F v3): at a place of `L` that sees no nonzero element of
  `FF C`, the `y^{≥1}` part has residue `0`.
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Risch.Hyp.Laurent Polynomial CompPoly
open scoped Differential

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `embR` of `g(x)` is `g(R.x)` (the review's `embR_poly`, `~/scratch/review-m1s25/Cex.lean`). -/
lemma embR_poly (R : AlgReal inp Ck L) (g : ℚ[X]) :
    embR R (algebraMap ℚ[X] (FF inp.C) g) = aeval R.x g := by
  have : (embR R).comp (algebraMap ℚ[X] (FF inp.C)) = (aeval R.x : ℚ[X] →ₐ[ℚ] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show algebraMap ℚ[X] (FF inp.C) (Polynomial.C q) = (q : FF inp.C) from
        algebraMap_C_eq_ratCast q, map_ratCast, eq_ratCast]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [← xF_eq_algebraMap, embR_x]
  exact congrArg (· g) this

/-- The `y^{≥1}` part is `embR` of an element of `FF C`. -/
lemma exists_embR_upper (R : AlgReal inp Ck L) :
    ∃ a : FF inp.C, embR R a = R.gVal - g0Val R := by
  set ιA := algebraMap ℚ[X] (FF inp.C)
  refine ⟨((∑ i ∈ Finset.range inp.num.length, ιA (CPolynomial.toPoly (inp.num.getD i 0)) * yF inp.C ^ i) -
    ιA (CPolynomial.toPoly (inp.num.getD 0 0))) / ιA (CPolynomial.toPoly inp.den), ?_⟩
  have hv : ∀ p : PQ, embR R (ιA (CPolynomial.toPoly p)) = R.vx p := fun p => by
    rw [embR_poly, aeval_def]; rfl
  rw [map_div₀, map_sub, map_sum, hv, hv, AlgReal.gVal, g0Val, sub_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hv, map_pow, embR_y]

/-- **The proof of M1-S25a** (`res_unseen` below has the signed-off binders). At a place of `L`
that sees no nonzero element of `FF C`, the `y^{≥1}` part has residue `0`: `x` has order `0`
there, so `w = ld(φ x)` and `φ(g − g₀)` have no negative terms. -/
theorem res_unseen₀ (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) :
    q.res (R.gVal - g0Val R) = 0 := by
  have hx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxF0 : xF inp.C ≠ 0 := fun h => hx0 (by rw [← embR_x R, h, map_zero])
  have hNNx : NN (q.φ R.x) := Or.inr (by rw [← embR_x R, hq _ hxF0])
  have hw : q.w = ld (q.φ R.x) := by
    have := q.deriv R.x
    rw [R.x_deriv, map_one, one_mul] at this
    exact this.symm
  have hNNw : NN q.w := by
    rw [hw]
    by_cases h : ld (q.φ R.x) = 0
    · exact Or.inl h
    · exact Or.inr (order_ld_nonneg hNNx h)
  have hNNg : NN (q.φ (R.gVal - g0Val R)) := by
    obtain ⟨a, ha⟩ := exists_embR_upper R
    rw [← ha]
    by_cases h : a = 0
    · left; rw [h, map_zero, map_zero]
    · right; rw [hq a h]
  rw [DPlace.res]
  exact res_eq_zero_of_NN (NN_mul hNNg hNNw)

open Risch.GCInt in
/-- **M1-S25a (discharges `hunseen` from M1-S9).** At a place of `L` that sees no nonzero element of
`FF C`, the `y^{≥1}` part has residue `0` (`x` and every element of `embR (FF C)` have order `0`, so
`ld(φ x)` and `φ(g − g₀)` are power series). With `trager_super`'s `ord u = m·res`, `ord u = 0`. -/
theorem res_unseen {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) :
    q.res (R.gVal - g0Val R) = 0 :=
  res_unseen₀ R q hq

/-- **M1g-b. An inconsistent linear system on a residue-free input means no elementary integral**
(M1⁰'s argument, `completeOn_M10`, for any `J` in `S₁⁰` whose `g₀` has an antiderivative in `L`). -/
theorem notElem_of_incons {J : AlgInput} (hJ : S10 J) (lam : List (List ℚ))
    (hl : (gcertOf J).lin = .incons lam) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L)
    (h0 : ∃ w : L, w′ = g0Val R) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  intro he
  obtain ⟨v, hv⟩ := (elementary_iff_of_residueFree hJ.1 Ck L R (hJ.2.2 Ck L R)).1 he
  obtain ⟨w, hw⟩ := h0
  obtain ⟨cs, hcs⟩ := (linOf_iff hJ Ck L R).2 ⟨v - w, by rw [map_sub, hv, hw]⟩
  have hcs' : (gcertOf J).lin = .sol cs := hcs
  rw [hl] at hcs'
  cases hcs'

section Upper

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- A realization of `J` is one of `upper J` (same curve). -/
def _root_.Risch.AlgC.AlgReal.toUpper {J : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) : AlgReal (upper J) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

/-- **`upper J`'s integrand is `J`'s `y^{≥1}` part.** -/
lemma gVal_toUpper {J : AlgInput} (hS : superM1 J.C = true) (R : AlgReal J Ck L) :
    R.toUpper.gVal = R.gVal - g0Val R := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible J.C.toPolyK) := ‹_›
  have hS' : superM1 (upper J).C = true := hS
  haveI : Fact (Irreducible (gin (upper J)).C.toPolyK) := ‹_›
  haveI : Fact (Irreducible (upper J).C.toPolyK) := ‹_›
  have h1 : (R.toG hS).eVal (powB J.C.n) (gOf J) = R.gVal - g0Val R := by
    rw [eVal_gOf (low_length_of_superM1 hS) (R.toG hS), AlgReal.gVal, g0Val]; rfl
  have h2 : (R.toUpper.toG hS').eVal (powB (upper J).C.n) (gOf (upper J)) =
      R.toUpper.gVal - g0Val R.toUpper := by
    rw [eVal_gOf (low_length_of_superM1 hS') (R.toUpper.toG hS'), AlgReal.gVal, g0Val]; rfl
  have h0 : g0Val R.toUpper = 0 := by
    simp [g0Val, upper, AlgReal.vx]
  rw [← h1, ← sub_zero R.toUpper.gVal, ← h0, ← h2, gOf_upper]
  rfl

/-- **The `y^{≥1}` part has no residue** when `resPoly (upper J)`'s root condition holds (the
`hU` half of `res_zero_of_roots`, M1-S13⁰). -/
theorem res_up_zero {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L)
    (hU : ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0)
    (p : DPlace Ck L) : p.res (R.gVal - g0Val R) = 0 := by
  classical
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  have hh := checkHerm_hermOf J.C hS (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hDr' : mC (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDrs.ne_zero
  obtain ⟨hup, hr0⟩ := up_decomp hS hd hlen R
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add]
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · obtain ⟨hY0, hYn⟩ := DPlace.y_reg hS R p hT hx
    rw [DPlace.res_fin hS R p hT hx he hse _ _ hDrs]
    have hG : ∀ hroot : (mC (tp (hermOf J.C (gOf J)).r.d)).eval ((p.φ R.x).coeff 0) = 0,
        ∑ k ∈ Finset.range J.C.n, (mC (tp (lget (hermOf J.C (gOf J)).r.c k))).eval ((p.φ R.x).coeff 0) *
          (p.φ R.y).coeff 0 ^ k = 0 := fun hroot => by
      have hmem : (p.φ R.y).coeff 0 ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval ((p.φ R.x).coeff 0)) :
          Ck[X]).roots) := by
        rw [mem_roots (X_pow_sub_C_ne_zero (by obtain ⟨_, _, hn2, _⟩ := infData_facts hS; omega) _)]
        simp [hYn]
      exact hU _ ((mem_roots hDr').2 hroot) _ hmem
    split_ifs with h2
    · rw [hG h2]; simp
    · rfl
  · rw [Finset.sum_div, DPlace.res_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [mul_div_right_comm, ← map_div₀]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
        DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
    · exact res_inf_y hS R p he hx hk1 (Finset.mem_range.1 hk) _

/-- **M1g-b, the residue-free branch's `notElementary`** (`integrateM1`'s
`solveRest (red inp) []` with an inconsistent system): when `resPoly (upper J)` is a monomial, the
`y^{≥1}` part is residue-free, so (M1-S21, M1-S16/S17, M1-S24) an elementary integral would make
the system consistent. The rational part may have logs; it is split off by M1-S21. -/
theorem notElem_upper {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (hU : isMonoZ (resPoly (upper J)) = true) (lam : List (List ℚ))
    (hl : (gcertOf J).lin = .incons lam) (R : AlgReal J Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  obtain ⟨T, hT, -⟩ := infData_facts hS
  rw [elementary_iff_upper hS hd Ck L R, ← gVal_toUpper hS R]
  intro he
  have hS' : superM1 (upper J).C = true := hS
  obtain ⟨v, hv⟩ := (elementary_iff_of_residueFree hS' Ck L R.toUpper (fun p => by
    rw [gVal_toUpper hS R]
    exact res_up_zero hS hd hlen hT R ((resPoly_iff hS hd hT).1 hU) p)).1 he
  rw [gVal_toUpper hS R] at hv
  obtain ⟨cs, hcs⟩ := (linOf_iff₀ hS hd Ck L R).2 ⟨v, hv⟩
  have hcs' : (gcertOf J).lin = .sol cs := hcs
  rw [hl] at hcs'
  cases hcs'

end Upper

end Risch.AlgC.M1
