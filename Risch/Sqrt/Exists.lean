import Risch.Sqrt.Refute
import Risch.G0K.Exists

/-!
# ADR 0016 S3: Q7 (non-vacuity), realizations exist

The model is built one root at a time: `K₀ = C(X)` with `d/dX`, and `K_{m+1} = K_m[Y]/(Y² − Pₘ)`
with Mathlib's derivation on `AdjoinRoot` (the unique extension; `Y′ = (Pₘ′/(2Pₘ))·Y` follows from
`Y² = Pₘ`). Each `K_m` is a realization of the first `m` radicands (`inpTake`), so the square
lemma there makes `Y² − Pₘ` irreducible (otherwise `R_{S ∪ {m}}` would be a square in `C(x)`,
against Q1), and the constants stay `C`: for `z = u + v·Y`, `z′ = 0` gives `u′ = 0` and
`(v²Pₘ)′ = 0`, so `v²Pₘ ∈ C`, and `v ≠ 0` would make `Pₘ` a square (`C` is algebraically closed).
-/

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential Risch

/-! ## One step: adjoining `√a` -/

section Step

variable {K : Type} [Field K] [Differential K] [CharZero K]

/-- `Y² − a`. -/
noncomputable def sqPol (a : K) : K[X] := X ^ 2 - Polynomial.C a

lemma sqPol_monic (a : K) : (sqPol a).Monic := monic_X_pow_sub_C _ (by norm_num)

lemma sqPol_irreducible {a : K} (h : ∀ f : K, f ^ 2 ≠ a) : Irreducible (sqPol a) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two h

lemma sqPol_root_sq (a : K) : AdjoinRoot.root (sqPol a) ^ 2 = AdjoinRoot.of (sqPol a) a := by
  have := AdjoinRoot.mk_self (f := sqPol a)
  conv at this => lhs; arg 2; rw [sqPol]
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma sqPol_decomp (a : K) (z : AdjoinRoot (sqPol a)) :
    ∃ u v : K, z = AdjoinRoot.of (sqPol a) u + AdjoinRoot.of (sqPol a) v * AdjoinRoot.root (sqPol a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hm := sqPol_monic a
  have hdeg : (sqPol a).natDegree = 2 := by rw [sqPol, natDegree_X_pow_sub_C]
  have hne : sqPol a ≠ 1 := by
    intro h; rw [h, natDegree_one] at hdeg; omega
  have hr : (p %ₘ sqPol a).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm hne
    omega
  have hp : AdjoinRoot.mk (sqPol a) p = AdjoinRoot.mk (sqPol a) (p %ₘ sqPol a) := by
    conv_lhs => rw [← modByMonic_add_div p (sqPol a)]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  refine ⟨(p %ₘ sqPol a).coeff 0, (p %ₘ sqPol a).coeff 1, ?_⟩
  rw [hp]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hr]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

variable {a : K} [Fact (Irreducible (sqPol a))] [Fact (sqPol a).Monic]

lemma sqPol_decomp_unique (h : ∀ f : K, f ^ 2 ≠ a) {u v u' v' : K}
    (he : AdjoinRoot.of (sqPol a) u + AdjoinRoot.of (sqPol a) v * AdjoinRoot.root (sqPol a) =
      AdjoinRoot.of (sqPol a) u' + AdjoinRoot.of (sqPol a) v' * AdjoinRoot.root (sqPol a)) :
    u = u' ∧ v = v' := by
  have hinj := (AdjoinRoot.of (sqPol a)).injective
  by_cases hv : v = v'
  · subst hv
    exact ⟨hinj (by linear_combination he), rfl⟩
  · exfalso
    have hv' : AdjoinRoot.of (sqPol a) v - AdjoinRoot.of (sqPol a) v' ≠ 0 := by
      rw [← map_sub]; exact (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hv)
    have hr : AdjoinRoot.root (sqPol a) = AdjoinRoot.of (sqPol a) ((u' - u) / (v - v')) := by
      rw [map_div₀, map_sub, map_sub, eq_div_iff hv']
      linear_combination he
    apply h ((u' - u) / (v - v'))
    apply hinj
    rw [map_pow, ← hr, sqPol_root_sq]

lemma sqPol_of_deriv (u : K) :
    (AdjoinRoot.of (sqPol a) u)′ = AdjoinRoot.of (sqPol a) (u′) := by
  rw [← AdjoinRoot.algebraMap_eq]; exact DifferentialAlgebra.deriv_algebraMap u

lemma sqPol_root_deriv (ha : a ≠ 0) :
    (AdjoinRoot.root (sqPol a))′ =
      AdjoinRoot.of (sqPol a) (a′ / (2 * a)) * AdjoinRoot.root (sqPol a) := by
  set r := AdjoinRoot.root (sqPol a)
  set of := AdjoinRoot.of (sqPol a)
  have hr : r ^ 2 = of a := sqPol_root_sq a
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ of.injective] at hr
    exact ha hr
  have ha' : of a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have h2 : (2 : AdjoinRoot (sqPol a)) * r * r′ = of (a′) := by
    rw [← sqPol_of_deriv, ← hr, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have h2ne : (2 : AdjoinRoot (sqPol a)) ≠ 0 := by
    rw [← map_ofNat of 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  rw [map_div₀, map_mul, map_ofNat, ← h2, ← hr]
  field_simp

/-- The constants stay `C`. -/
lemma sqPol_constants {C : Type} [Field C] [IsAlgClosed C] [Algebra C K]
    (hC : ∀ z : K, z′ = 0 → ∃ c : C, algebraMap C K c = z) (h : ∀ f : K, f ^ 2 ≠ a) (ha : a ≠ 0)
    (z : AdjoinRoot (sqPol a)) (hz : z′ = 0) :
    ∃ c : C, algebraMap C (AdjoinRoot (sqPol a)) c = z := by
  obtain ⟨u, v, rfl⟩ := sqPol_decomp a z
  set of := AdjoinRoot.of (sqPol a)
  set r := AdjoinRoot.root (sqPol a)
  have hD : (of u + of v * r)′ = of (u′) + of (v′ + v * (a′ / (2 * a))) * r := by
    rw [Derivation.map_add, Derivation.leibniz, sqPol_of_deriv, sqPol_of_deriv,
      sqPol_root_deriv ha, smul_eq_mul, smul_eq_mul, map_add, map_mul]
    ring
  have hz' : of (u′) + of (v′ + v * (a′ / (2 * a))) * r = of 0 + of 0 * r := by
    rw [← hD, hz, map_zero, zero_mul, add_zero]
  obtain ⟨hu, hv⟩ := sqPol_decomp_unique h hz'
  have hvP : (v ^ 2 * a)′ = 0 := by
    have : (v ^ 2 * a)′ = 2 * v * a * (v′ + v * (a′ / (2 * a))) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      field_simp; ring
    rw [this, hv, mul_zero]
  have hv0 : v = 0 := by
    by_contra hv0
    obtain ⟨c, hc⟩ := hC _ hvP
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare c
    apply h (algebraMap C K s / v)
    rw [div_pow, ← map_pow, sq, ← hs, hc]
    field_simp
  obtain ⟨c, hc⟩ := hC u hu
  refine ⟨c, ?_⟩
  rw [hv0, map_zero, zero_mul, add_zero, IsScalarTower.algebraMap_apply C K, AdjoinRoot.algebraMap_eq,
    hc]

end Step

/-! ## The stages -/

/-- The first `m` radicands. -/
def inpTake (inp : SqInput) (m : ℕ) : SqInput := ⟨inp.P.take m, inp.src, inp.comps⟩

/-- A realization of the first `m` radicands, with its field. -/
structure Stage (C : Type) [Field C] (inp : SqInput) (m : ℕ) : Type 1 where
  K : Type
  [fld : Field K]
  [dif : Differential K]
  [alg : Algebra C K]
  R : SqRealization (inpTake inp m) C K

lemma getD_take {l : List (Lvl 0)} {i m : ℕ} (h : i < m) : (l.take m).getD i 1 = l.getD i 1 := by
  simp [List.getD_eq_getElem?_getD, h]

lemma radProd_take {P : List (Lvl 0)} {m T : ℕ} (hm : m ≤ P.length) (hT : T < 2 ^ m) :
    radProd (P.take m) T = radProd P T := by
  rw [radProd_eq_bitProd, radProd_eq_bitProd, bitProd_eq_prod, bitProd_eq_prod, List.length_take,
    min_eq_left hm, ← Finset.prod_range_mul_prod_Ico _ hm]
  have h1 : ∏ i ∈ Finset.Ico m P.length, (if T.testBit i then P.getD i 1 else 1) = 1 := by
    apply Finset.prod_eq_one; intro i hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num)
      (Finset.mem_Ico.mp hi).1))]; rfl
  rw [h1, mul_one]
  apply Finset.prod_congr rfl; intro i hi
  rw [getD_take (Finset.mem_range.mp hi)]

lemma testBit_two_pow_add_of_lt {m T : ℕ} (hT : T < 2 ^ m) (j : ℕ) :
    (2 ^ m + T).testBit j = (T.testBit j || decide (j = m)) := by
  rcases lt_trichotomy j m with hj | rfl | hj
  · rw [Nat.testBit_two_pow_add_gt hj]; simp [Nat.ne_of_lt hj]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hT]; simp
  · have h1 : 2 ^ m + T < 2 ^ j := by
      calc 2 ^ m + T < 2 ^ m + 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    rw [Nat.testBit_lt_two_pow h1,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num) hj.le))]
    simp [Nat.ne_of_gt hj]

lemma radProd_two_pow_add {P : List (Lvl 0)} {m T : ℕ} (hm : m < P.length) (hT : T < 2 ^ m) :
    radProd P (2 ^ m + T) = P.getD m 1 * radProd P T := by
  rw [radProd_eq_bitProd, radProd_eq_bitProd, bitProd_eq_prod, bitProd_eq_prod]
  have hTm : T.testBit m = false := Nat.testBit_lt_two_pow hT
  rw [Finset.prod_congr rfl (g := fun i => (if i = m then P.getD i 1 else 1) *
      (if T.testBit i then P.getD i 1 else 1)) (fun i _ => by
    rw [testBit_two_pow_add_of_lt hT]
    by_cases him : i = m
    · subst him; simp [hTm]
    · simp [him]), Finset.prod_mul_distrib, Finset.prod_ite_eq' (Finset.range P.length) m,
    ite_eq_left (Finset.mem_range.mpr hm)]

lemma noSq_take {C : Type} [Field C] [CharZero C] {P : List (Lvl 0)} (hq : NoSq C P) {m : ℕ}
    (hm : m ≤ P.length) : NoSq C (P.take m) := by
  intro n hn0 hn f
  have hlen : (P.take m).length = m := by rw [List.length_take, min_eq_left hm]
  rw [hlen] at hn
  rw [radProd_take hm hn]
  exact hq n hn0 (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hm)) f

variable (C : Type) [Field C] [IsAlgClosed C] [CharZero C]

/-- `K₀ = C(X)`, a realization of no radicands. -/
noncomputable def stage0 (inp : SqInput) : Stage C inp 0 := by
  let _ : Differential C := ⟨0⟩
  have : Fact (∀ c : C, c′ = 0) := ⟨fun _ => rfl⟩
  have hd : ∀ f : RatFunc C, f′ = ratDeriv f := fun _ => rfl
  have halg : ∀ c : C, algebraMap C (RatFunc C) c = RatFunc.C c := fun c => by
    rw [RatFunc.algebraMap_eq_C]
  exact
  { K := RatFunc C
    R :=
    { ev := iota
      y := fun _ => 0
      x_deriv := by
        rw [hd, iota_x, ← RatFunc.algebraMap_X, ratDeriv_algebraMap, derivative_X, map_one]
      rad := fun i hi => by simp [inpTake] at hi
      const := fun c => by
        rw [hd, halg, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C, map_zero]
      constants := fun z hz => by
        obtain ⟨c, hc⟩ := Risch.G0K.ratFunc_constants C z (by rw [← hd]; exact hz)
        exact ⟨c, by rw [halg]; exact hc⟩
      gen := by
        set S := IntermediateField.adjoin C (Set.range (iota (C := C)) ∪
          (fun _ => (0 : RatFunc C)) '' {i | i < (inpTake inp 0).P.length})
        have hT := Risch.G0.subfield_top S.toSubfield
          (fun c => by rw [← halg]; exact S.algebraMap_mem c)
          (by
            rw [← iota_x (C := C)]
            exact IntermediateField.subset_adjoin C _ (Or.inl ⟨Lvl.x 0, rfl⟩))
        rw [eq_top_iff]; intro z _
        have : z ∈ S.toSubfield := hT ▸ Subfield.mem_top z
        exact this } }

variable {C}

/-- `K_{m+1} = K_m[Y]/(Y² − Pₘ)`. -/
theorem stage_succ {inp : SqInput} (hq : NoSq C inp.P) {m : ℕ} (hm : m < inp.P.length)
    (S : Stage C inp m) : Nonempty (Stage C inp (m + 1)) := by
  let _ := S.fld; let _ := S.dif; let _ := S.alg
  set R := S.R
  have : CharZero S.K := charZero_of_injective_algebraMap (R := C) (algebraMap C S.K).injective
  set a := R.ev (inp.P.getD m 1)
  have hlen : (inpTake inp m).P.length = m := by
    simp only [inpTake, List.length_take]; omega
  have hqm : NoSq C (inpTake inp m).P := noSq_take hq hm.le
  -- `Pₘ` is not a square in `K_m`
  have hsq : ∀ f : S.K, f ^ 2 ≠ a := by
    intro f hf
    obtain ⟨c, hc, T, hT, hcT⟩ := (R.indep_and_square hqm _ le_rfl).2 f
      (R.mem_V_of_isComb (R.isComb_all f)) (by rw [hf]; exact R.ev_mem_F _)
    rw [hlen] at hT
    obtain ⟨g, rfl⟩ := RingHom.mem_fieldRange.mp hc
    have hnT : 2 ^ m + T < 2 ^ inp.P.length := by
      calc 2 ^ m + T < 2 ^ m + 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring
        _ ≤ 2 ^ inp.P.length := Nat.pow_le_pow_right (by norm_num) hm
    apply hq _ (by omega) hnT (g * iota (radProd inp.P T))
    apply R.psi.injective
    have key : R.ev (radProd inp.P (2 ^ m + T)) = (R.psi g * R.ev (radProd inp.P T)) ^ 2 := by
      rw [radProd_two_pow_add hm hT, map_mul, show R.ev (inp.P.getD m 1) = a from rfl, ← hf, hcT,
        mul_pow, R.yS_sq, show (inpTake inp m).P = inp.P.take m from rfl, radProd_take hm.le hT]
      ring
    simp only [map_pow, map_mul, ← R.ev_eq]
    exact key.symm
  have ha : a ≠ 0 := fun h0 => hsq 0 (by rw [h0]; ring)
  have : Fact (Irreducible (sqPol a)) := ⟨sqPol_irreducible hsq⟩
  have : Fact (sqPol a).Monic := ⟨sqPol_monic a⟩
  set of := AdjoinRoot.of (sqPol a)
  set r := AdjoinRoot.root (sqPol a)
  have halg : ∀ c : C, algebraMap C (AdjoinRoot (sqPol a)) c = of (algebraMap C S.K c) := fun c => by
    rw [IsScalarTower.algebraMap_apply C S.K, AdjoinRoot.algebraMap_eq]
  have hlen1 : (inpTake inp (m + 1)).P.length = m + 1 := by
    simp only [inpTake, List.length_take]; omega
  refine ⟨{ K := AdjoinRoot (sqPol a), R := {
    ev := of.comp R.ev
    y := fun i => if i < m then of (R.y i) else r
    x_deriv := by
      rw [RingHom.comp_apply, sqPol_of_deriv, R.x_deriv, map_one]
    rad := fun i hi => by
      rw [hlen1] at hi
      rw [RingHom.comp_apply, show (inpTake inp (m + 1)).P = inp.P.take (m + 1) from rfl,
        getD_take hi]
      split_ifs with him
      · rw [← map_pow, R.rad i (by rw [hlen]; exact him),
          show (inpTake inp m).P = inp.P.take m from rfl, getD_take him]
      · rw [show i = m by omega]; exact sqPol_root_sq a
    const := fun c => by rw [halg, sqPol_of_deriv, R.const, map_zero]
    constants := fun z hz => by
      obtain ⟨c, hc⟩ := sqPol_constants (C := C) (fun z hz => by
        obtain ⟨c, hc⟩ := R.constants z hz; exact ⟨c, hc⟩) hsq ha z hz
      exact ⟨c, hc⟩
    gen := by
      set T := IntermediateField.adjoin C (Set.range (of.comp R.ev) ∪
        (fun i => if i < m then of (R.y i) else r) '' {i | i < (inpTake inp (m + 1)).P.length})
      have hof : ∀ u : S.K, of u ∈ T := by
        have hle : IntermediateField.adjoin C (Set.range R.ev ∪ (fun i => R.y i) ''
            {i | i < (inpTake inp m).P.length}) ≤
            T.comap (IsScalarTower.toAlgHom C S.K (AdjoinRoot (sqPol a))) := by
          rw [IntermediateField.adjoin_le_iff]
          rintro s (⟨g, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact IntermediateField.subset_adjoin C _ (Or.inl ⟨g, rfl⟩)
          · have hi' : i < m := by rw [hlen] at hi; exact hi
            refine IntermediateField.subset_adjoin C _ (Or.inr ⟨i, ?_, ?_⟩)
            · show i < _; rw [hlen1]; omega
            · simp only [hi', ite_true]; rfl
        intro u
        have := hle (R.gen ▸ (IntermediateField.mem_top : u ∈ ⊤))
        exact this
      have hr : r ∈ T := IntermediateField.subset_adjoin C _ (Or.inr ⟨m, by
        show m < _; rw [hlen1]; omega, by simp⟩)
      rw [eq_top_iff]; intro z _
      obtain ⟨u, v, rfl⟩ := sqPol_decomp a z
      exact T.add_mem (hof u) (T.mul_mem (hof v) hr) } }⟩

/-- **Q7 (non-vacuity)** (ADR 0016, signed off). Checked independence gives realizations over every
algebraically closed `C` of characteristic 0. -/
theorem exists_sqRealization {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SqRealization inp C L) := by
  have hq := noSq_of_checkIndep (C := C) hi
  have hst : ∀ m ≤ inp.P.length, Nonempty (Stage C inp m) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨stage0 C inp⟩
    | succ m ih => exact fun hm => stage_succ hq hm (ih (by omega)).some
  obtain ⟨S⟩ := hst _ le_rfl
  have he : inpTake inp inp.P.length = inp := by
    cases inp; simp [inpTake]
  exact ⟨S.K, S.fld, S.dif, S.alg, ⟨cast (by rw [he]) S.R⟩⟩

/-- **Q9 (no contradictory certificates)** (ADR 0016, signed off). Certified components and a
checked refutation never coexist for one input: in a realization (Q7, over the algebraic closure
of `ℚ`) the first gives the source an elementary integral (Q4's `integral` case) and the second
says it has none (Q4's `notElementary` case). -/
theorem sq_consistent {inp : SqInput} {c₁ c₂ : SqCert} {r : ℕ × HypCert}
    (h₁ : checkIndep inp.P c₁.indep && checkSrcQ inp && checkAllComps inp c₁ = true)
    (h₂ : checkIndep inp.P c₂.indep && checkSrcQ inp && checkRefute inp r = true) : False := by
  have hi : checkIndep inp.P c₁.indep = true := by
    simp only [Bool.and_eq_true] at h₁; exact h₁.1.1
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_sqRealization hi (AlgebraicClosure ℚ)
  have : CharZero L :=
    charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) L).injective
  have hE : HasElementaryIntegral L R.srcVal := by
    rw [rischSq_integral_holds h₁ R]
    exact hasElementaryIntegral_of_hasLF (hasLF_list_sum' _ _ fun p _ => R.hasLF_compVal p.2 p.1)
  exact rischSq_notElementary_holds h₂ R hE.anyConstants

end Risch.Sqrt
