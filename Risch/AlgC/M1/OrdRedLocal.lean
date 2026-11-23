import Risch.AlgC.M1.OrdRedSound

/-!
# ADR 0054 `ordRed`: the local order bounds of a solution

* `ord_ram_ge`: at a branch point, the divisibility rows give `ordK b ≥ c`.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued

variable {L : Type*} [Field L]

/-- `(x − ξ)ᵉ ∣ P` kills the first `e` Taylor coefficients at `ξ`. -/
lemma shiftK_coeff_zero_of_dvd (P : L[X]) (ξ : L) (e : ℕ) (h : (X - C ξ) ^ e ∣ P) :
    ∀ i < e, PowerSeries.coeff i (shiftK P ξ) = 0 := by
  obtain ⟨Q, rfl⟩ := h
  intro i hi
  rw [shiftK, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X, mul_comm, PowerSeries.coeff_mul_X_pow', if_neg (by omega)]

lemma ceilPos_eq (c : ℕ) (n j : ℕ) (hn : 0 < n) (hj : j < n) :
    ceilPos ((c : ℤ) - j) n = (c + n - 1 - j) / n := by
  unfold ceilPos
  split_ifs with h
  · have : c ≤ j := by omega
    rw [Nat.div_eq_of_lt (by omega)]
  · have h1 : ((c : ℤ) - j + n - 1) / n = ((c + n - 1 - j : ℕ) : ℤ) / (n : ℤ) := by
      congr 1; push_cast [show j ≤ c + n - 1 by omega, show 1 ≤ c + n by omega]; ring
    rw [h1, ← Int.natCast_div, Int.toNat_natCast]


/-- **At a branch point.** If `v` satisfies the rows of a ramified place for `c`, then at every root
`ξ` of `π̄` with `F(ξ) = 0`, `ordK b ≥ c`. -/
theorem ord_ram_ge {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) L] (n : ℕ) (hn : 0 < n) (π : PF p)
    (hπ : (CPolynomial.toPoly π).Monic) (c : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p)
    (hv : ∀ ρ ∈ rowsRam p n π (c : ℤ) U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (F : L[X]) (ξ : L) (hπξ : ((CPolynomial.toPoly π).map (algebraMap (ZMod p) L)).eval ξ = 0)
    (hF : F.eval ξ = 0) :
    ((c : ℤ) : WithTop ℤ) ≤ ordK n F (fun k => (bVec n U v k).map (algebraMap (ZMod p) L)) (some (ξ, 0)) := by
  apply ordK_branch_ge n hn F _ ξ hF c
  intro j i hi
  apply shiftK_coeff_zero_of_dvd _ ξ ((c + n - 1 - j) / n) _ i hi
  have hd := ram_dvd n π hπ (c : ℤ) U v hv j
  rw [ceilPos_eq c n j hn j.2] at hd
  have hX : (X - C ξ) ∣ (CPolynomial.toPoly π).map (algebraMap (ZMod p) L) :=
    dvd_iff_isRoot.2 hπξ
  exact (pow_dvd_pow_of_dvd hX _).trans (by
    rw [← Polynomial.map_pow]; exact Polynomial.map_dvd _ hd)

/-- **At an unramified point.** -/
theorem ord_unram_ge {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) L] (n : ℕ) (hn : ((n : ℕ) : L) ≠ 0)
    (F : PF p) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ)) (hU : ∀ j : Fin U.length, (U.get j).1 < n)
    (v : Fin U.length → ZMod p)
    (hv : ∀ ρ ∈ rowsUnram p n F w c U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (θ : L) (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic) (hφ : oEv θ (oRedP p w.μ) = 0)
    (hη : oEv θ (oRedP p (lget w.ys 0)) ≠ 0)
    (hP : oEv θ (oRedP p (lget w.ys 0)) ^ n = ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L)).eval
      (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ))))
    (hinv : oEv θ (oInv p n (oRedP p w.μ) (oRedP p (lget w.ys 0))) *
      (n * oEv θ (oRedP p (lget w.ys 0)) ^ (n - 1)) = 1) :
    ((c : ℤ) : WithTop ℤ) ≤ ordK n ((CPolynomial.toPoly F).map (algebraMap (ZMod p) L))
      (fun k => (bVec n U v k).map (algebraMap (ZMod p) L))
      (some (oEv θ ((oRedP p w.α).modByMonic (oRedP p w.μ)), oEv θ (oRedP p (lget w.ys 0)))) :=
  ordK_nonbranch_ge n _ _ _ _ hη c (unram_coeff n hn F w c U hU v hv θ hμ hφ hη hP hinv)

/-! ### The unknowns -/

/-- The top weight `n·deg q − N·m_∞` of the degree bound at `∞`. -/
def topW (n : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : ℤ :=
  n * (((List.range s.fins.length).map fun i =>
    ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum : ℤ) -
    N * (m.inf.getD 0 0)

lemma ordUnknowns_top (n d : ℕ) (s : WSupp) (m : Mults) (N : ℕ) :
    ordUnknowns n d s m N = (List.range n).flatMap fun (k : ℕ) =>
      if topW n s m N - (k : ℤ) * d < 0 then [] else
        (List.range ((topW n s m N - (k : ℤ) * d) / n).toNat.succ).map fun (l : ℕ) => ((k, l) : ℕ × ℕ) :=
  rfl

lemma mem_ordUnknowns (n d : ℕ) (hn : 0 < n) (s : WSupp) (m : Mults) (N k l : ℕ) :
    (k, l) ∈ ordUnknowns n d s m N ↔
      k < n ∧ 0 ≤ topW n s m N - k * d ∧ (n : ℤ) * l + k * d ≤ topW n s m N := by
  rw [ordUnknowns_top]
  set T := topW n s m N with hT
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k', hk', hmem⟩
    split_ifs at hmem with h
    · simp at hmem
    · obtain ⟨l', hl', he⟩ := List.mem_map.1 hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      subst h1 h2
      rw [List.mem_range] at hl'
      have h0 : 0 ≤ T - k' * d := by push Not at h; exact h
      refine ⟨hk', h0, ?_⟩
      have hq := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hn'.le)
      have hl2 : (l' : ℤ) ≤ (T - k' * d) / n := by omega
      have h3 := Int.ediv_mul_le (T - k' * d) (show (n : ℤ) ≠ 0 by omega)
      nlinarith
  · rintro ⟨hk, h0, hl⟩
    refine ⟨k, hk, ?_⟩
    rw [if_neg (by push Not; exact h0)]
    refine List.mem_map.2 ⟨l, List.mem_range.2 ?_, rfl⟩
    have hle : (l : ℤ) ≤ (T - k * d) / n := by
      rw [Int.le_ediv_iff_mul_le hn']
      linarith
    have hq := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hn'.le)
    omega

lemma ordUnknowns_nodup (n d : ℕ) (s : WSupp) (m : Mults) (N : ℕ) :
    (ordUnknowns n d s m N).Nodup := by
  rw [ordUnknowns_top]
  refine List.nodup_flatMap.2 ⟨fun k _ => ?_, ?_⟩
  · split_ifs
    · exact List.nodup_nil
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
  · refine List.Nodup.pairwise_of_forall_ne (List.nodup_range) fun k _ k' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x h1 h2
    have e : ∀ (k₀ : ℕ), x ∈ (if topW n s m N - (k₀ : ℤ) * d < 0 then [] else
        (List.range ((topW n s m N - (k₀ : ℤ) * d) / n).toNat.succ).map fun (l : ℕ) =>
          ((k₀, l) : ℕ × ℕ)) → x.1 = k₀ := by
      intro k₀ hx
      split_ifs at hx
      · simp at hx
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl
    exact hne ((e k h1).symm.trans (e k' h2))

/-! ### The solution's polynomial vector -/

section BVec

variable {p : ℕ} [Fact p.Prime]

lemma coeff_bVec (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p) (k : Fin n) (l : ℕ) :
    (bVec n U v k).coeff l =
      ∑ j : Fin U.length, if (U.get j).1 = k.1 ∧ (U.get j).2 = l then v j else 0 := by
  rw [bVec, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : (U.get j).1 = k.1
  · rw [if_pos h1, coeff_C_mul, coeff_X_pow]
    by_cases h2 : (U.get j).2 = l
    · rw [if_pos h2.symm, if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_neg (Ne.symm h2), if_neg (fun h => h2 h.2), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), coeff_zero]

/-- A nonzero coefficient of `b_k` at `xˡ` is an unknown. -/
lemma mem_of_coeff_bVec_ne (n : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p) (k : Fin n) (l : ℕ)
    (h : (bVec n U v k).coeff l ≠ 0) : ((k : ℕ), l) ∈ U := by
  rw [coeff_bVec] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hj with hkl
  · rw [← hkl.1, ← hkl.2]; exact List.get_mem _ _
  · exact absurd rfl hj

/-- With distinct unknowns, `v ≠ 0` gives `b ≠ 0`. -/
lemma bVec_ne_zero (n : ℕ) (U : List (ℕ × ℕ)) (hU : U.Nodup) (hUn : ∀ j : Fin U.length, (U.get j).1 < n)
    (v : Fin U.length → ZMod p) (hv : v ≠ 0) : bVec n U v ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  intro h0
  have := congrArg (fun b => (b ⟨(U.get j).1, hUn j⟩).coeff (U.get j).2) h0
  simp only [Pi.zero_apply, coeff_zero] at this
  rw [coeff_bVec, Finset.sum_eq_single j] at this
  · rw [if_pos ⟨rfl, rfl⟩] at this; exact hj this
  · intro j' _ hj'
    rw [if_neg]
    intro hc
    apply hj'
    exact (hU.get_inj_iff).1 (Prod.ext hc.1 hc.2)
  · simp

end BVec

end Risch.AlgC.M1
