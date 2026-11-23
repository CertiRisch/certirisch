import Risch.AlgC.M1.OrdRedQ

/-!
# ADR 0054 `ordRed`: soundness (M1-S10s), the assembly

Helpers: `denExp_ge`, `ceilPos_mul_ge`, `rows_sub`.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued IsDedekindDomain

/-- `b·⌈a/b⌉ ≥ a` (and `≥ 0`). -/
lemma ceilPos_mul_ge (a : ℤ) (b : ℕ) (hb : 0 < b) : a ≤ (b : ℤ) * ceilPos a b ∧ 0 ≤ (ceilPos a b : ℤ) := by
  unfold ceilPos
  split_ifs with h
  · simp; omega
  · push Not at h
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have hq : 0 ≤ (a + b - 1) / b := Int.ediv_nonneg (by omega) hb'.le
    rw [Int.toNat_of_nonneg hq]
    refine ⟨?_, hq⟩
    have := Int.lt_ediv_add_one_mul_self (a + b - 1) hb'
    nlinarith

lemma oLeFoldlMax : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a
  | [], _ => le_rfl
  | y :: l, a => le_trans (le_max_left a y) (oLeFoldlMax l (max a y))

lemma oMemLeFoldlMax : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
  | [], _, _, hx => absurd hx (by simp)
  | y :: l, a, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (oLeFoldlMax l _)
    · exact oMemLeFoldlMax l _ x hx

/-- The denominator exponent dominates each place's need. -/
lemma denExp_ge (s : WSupp) (m : Mults) (N : ℕ) (k : ℕ) (hk : k < s.fins.length) (j : ℕ)
    (hj : j < (s.fins[k]).places.length) :
    ceilPos (-(N : ℤ) * ((m.fin.getD k []).getD j 0)) ((s.fins[k]).places[j]).e ≤
      (denExp s m N).getD k 0 := by
  unfold denExp
  conv_rhs => rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ hk]
  apply oMemLeFoldlMax
  refine List.mem_map.2 ⟨j, List.mem_range.2 hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hj]

/-- The rows of one place are rows of the whole system. -/
lemma rows_sub {p : ℕ} [Fact p.Prime] (n : ℕ) (F : PF p) (s : WSupp) (m : Mults) (N : ℕ)
    (U : List (ℕ × ℕ)) (k : ℕ) (hk : k < s.fins.length) (j : ℕ) (hj : j < (s.fins[k]).places.length)
    (ρ : List (ZMod p))
    (hρ : ρ ∈ (if ((s.fins[k]).places[j]).e = 1 then
        rowsUnram p n F ((s.fins[k]).places[j])
          ((denExp s m N).getD k 0 + N * ((m.fin.getD k []).getD j 0)).toNat U
      else rowsRam p n (oRedP p (s.fins[k]).π)
        (n * (denExp s m N).getD k 0 + N * ((m.fin.getD k []).getD j 0)) U)) :
    ρ ∈ rowsAll p n F s m N U := by
  unfold rowsAll
  refine List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_flatMap.2 ⟨j, List.mem_range.2 ?_, ?_⟩⟩
  · rw [List.getD_eq_getElem _ _ hk]; exact hj
  · simp only [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
    exact hρ

section Main

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgM : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

/-- The polynomial vector of a solution, over `𝓀[𝕂]`. -/
noncomputable def bK (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p) : Fin n → (𝓀[𝕂])[X] :=
  fun k => (bVec n U v k).map (algebraMap (ZMod p) 𝓀[𝕂])

lemma natDegree_bK (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p) (k : Fin n) :
    (bK n U v k).natDegree = (bVec n U v k).natDegree :=
  natDegree_map_eq_of_injective (algebraMap (ZMod p) 𝓀[𝕂]).injective _

/-- **At `∞`.** -/
theorem hge_inf (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true) (hsep : SepRed p s f)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ)
    (v : Fin (ordUnknowns C.n f.natDegree s m N).length → ZMod p) (hv0 : v ≠ 0) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (cstK C.n (qBar (p := p) s m N)) none +
        (((N • redDiv (p := p) C f D) none : ℤ) : WithTop ℤ) ≤
      ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
        (bK C.n (ordUnknowns C.n f.natDegree s m N) v) none := by
  classical
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpack hp5
  have hn2 := two_le_n_of_superF hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hlc' : pUnit p ((CompPoly.CPolynomial.toPoly f).coeff (CompPoly.CPolynomial.toPoly f).natDegree) = true := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.coeff_toPoly]; exact hlc
  have hFdeg : (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)).natDegree = f.natDegree := by
    rw [natDegree_redPoly_eq _ hlc', CompPoly.CPolynomial.natDegree_toPoly]
  have hF0 : redPoly (p := p) (CompPoly.CPolynomial.toPoly f) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hFdeg
    rw [← hFdeg, Nat.gcd_zero_right] at hgcd
    omega
  have hπm : ∀ k : Fin s.fins.length, (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irr C h s hs _ (List.getElem_mem k.2)).1
  -- `topW ≥ 0`: some unknown carries a nonzero coefficient
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv0
  have hmem₀ := (mem_ordUnknowns C.n f.natDegree hn s m N _ _).1 (show (((ordUnknowns C.n f.natDegree s m N).get j₀).1, ((ordUnknowns C.n f.natDegree s m N).get j₀).2) ∈ (ordUnknowns C.n f.natDegree s m N) from
    List.get_mem _ _)
  have htop : 0 ≤ topW C.n s m N := by
    obtain ⟨-, h0, -⟩ := hmem₀
    have : (0 : ℤ) ≤ ((ordUnknowns C.n f.natDegree s m N).get j₀).1 * f.natDegree := by positivity
    linarith
  set M := (topW C.n s m N).toNat with hM
  have hMeq : (M : ℤ) = topW C.n s m N := Int.toNat_of_nonneg htop
  have hw : ∀ k : Fin C.n, bK C.n (ordUnknowns C.n f.natDegree s m N) v k ≠ 0 →
      C.n * (bK C.n (ordUnknowns C.n f.natDegree s m N) v k).natDegree + (k : ℕ) * (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)).natDegree ≤ M := by
    intro k hk
    rw [natDegree_bK, hFdeg]
    have hb0 : bVec C.n (ordUnknowns C.n f.natDegree s m N) v k ≠ 0 := fun h0 => hk (by simp [bK, h0])
    have hmem := mem_of_coeff_bVec_ne C.n (ordUnknowns C.n f.natDegree s m N) v k _ (by
      rw [Ne, ← leadingCoeff_eq_zero] at hb0; exact hb0)
    obtain ⟨-, -, hle⟩ := (mem_ordUnknowns C.n f.natDegree hn s m N _ _).1 hmem
    have : ((C.n * (bVec C.n (ordUnknowns C.n f.natDegree s m N) v k).natDegree + (k : ℕ) * f.natDegree : ℕ) : ℤ) ≤ M := by
      push_cast; rw [hMeq]; linarith
    exact_mod_cast this
  have hge := ordK_inf_ge_of_weight C.n hnK _ hF0 (by rw [hFdeg]; exact hgcd) (bK C.n (ordUnknowns C.n f.natDegree s m N) v) M hw
  set S : ℕ := ((List.range s.fins.length).map fun i =>
      ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum with hS
  have hSz : (S : ℤ) = ((List.range s.fins.length).map fun i =>
      (((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ) : ℤ)).sum := by
    rw [hS, Nat.cast_list_sum, List.map_map]; rfl
  have htopW : topW C.n s m N = (C.n : ℤ) * S - N * m.inf.getD 0 0 := by
    rw [topW, hSz]
  have key : -((C.n * S : ℕ) : ℤ) + (N : ℤ) * m.inf.getD 0 0 = -(M : ℤ) := by
    rw [hMeq, htopW]; push_cast; ring
  rw [ordK_cstK_inf _ _ _ (qBar_monic s f hsep hπm m N).ne_zero, natDegree_qBar s f hsep hπm m N,
    Finsupp.smul_apply, redDiv_none C h f hf gw hp5 s hs m hm hsep D hD, nsmul_eq_mul, ← hS]
  refine le_trans (le_of_eq ?_) hge
  rw [← WithTop.coe_add]
  exact congrArg _ (by push_cast at key ⊢; linarith)

/-- **Off the fibres.** -/
theorem hge_off (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true) (m : Mults) (hsep : SepRed p s f)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ)
    (v : Fin (ordUnknowns C.n f.natDegree s m N).length → ZMod p) (x y : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (cstK C.n (qBar (p := p) s m N))
        (some (x, y)) + (((N • redDiv (p := p) C f D) (some (x, y)) : ℤ) : WithTop ℤ) ≤
      ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
        (bK C.n (ordUnknowns C.n f.natDegree s m N) v) (some (x, y)) := by
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hπm : ∀ k : Fin s.fins.length, (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irr C h s hs _ (List.getElem_mem k.2)).1
  rw [Finsupp.smul_apply, redDiv_off C h f hf gw hp5 s hs m hsep D hD x y hx, smul_zero,
    ordK_cstK_aff _ hn _ _ (qBar_monic s f hsep hπm m N).ne_zero, oqZ,
    rootMult_qBar_off s m N x hx]
  simp only [mul_zero, ite_self, Nat.cast_zero, Int.cast_zero, WithTop.coe_zero, add_zero]
  exact ordK_aff_nonneg _ _ _ _ _

end Main

end Risch.AlgC.M1
