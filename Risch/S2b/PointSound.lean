import Risch.TB.Instance

/-!
# ADR 0051 S2b-C2: the point checks' soundness (C-S9a′, the prefix induction)

Moved verbatim from the signed draft `notes/decisions/0051-draft/v3.4/Draft.lean` (its `Risch.TB`
block: `last_zero_of_not_span`, C-S9a′ `outSpanAt_sound`, `indep_of_prefixes`), the lemmas under
C-S9b `ledgerFreeAt_sound` (`Risch/S2b/IntegrateE.lean`).
-/

namespace Risch.TB

open Risch Risch.FF LocalSpecF

/-! **C-D17c′ (v3.3, R-2; v3.4: moved to ADR 0055 amendment S′, `Risch/TB/Point.lean`).** `κ` outside
the span of `bs` at a point: every value defined and nonzero, the exponent vectors exist, and `κ`'s
vector is outside the `ℚ`-span of `bs`'s. The builder's second search stage uses it, so it is ADR
0055's definition now (pinned by its statement check); the draft uses it by this alias. -/
export FQOps (outSpanAt)

section LastSpan
variable {V : Type} [Field V] [CharZero V]

/-- A vector outside the span of the earlier ones has coefficient `0` in every vanishing
combination. -/
theorem last_zero_of_not_span (n : ℕ) (g : Fin (n + 1) → V)
    (hg : ∀ r : Fin n → ℚ, (∑ j, (r j : V) * g j.castSucc) ≠ g (Fin.last n))
    (m : Fin (n + 1) → ℚ) (hm : ∑ i, (m i : V) * g i = 0) : m (Fin.last n) = 0 := by
  by_contra hl
  rw [Fin.sum_univ_castSucc] at hm
  apply hg (fun j => - m j.castSucc / m (Fin.last n))
  have hl' : ((m (Fin.last n) : ℚ) : V) ≠ 0 := by exact_mod_cast hl
  have e : g (Fin.last n) = - (∑ i : Fin n, (m i.castSucc : V) * g i.castSucc) /
      (m (Fin.last n) : V) := by
    field_simp
    linear_combination hm
  rw [e, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; field_simp

end LastSpan

/-- **C-S9a′ (v3.3, R-2; proved).** `outSpanAt` is sound for every representative and point: in every
multiplicative relation modulo `±1` among `bs ++ [κ]`, `κ`'s exponent is `0`. -/
theorem outSpanAt_sound (rep : FQRep) (k J : ℕ) (pt : ℕ → ℚ) (bs : List (FQ (k + J)))
    (κ : FQ (k + J)) (hpt : outSpanAt rep pt bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0 := by
  intro m hm
  unfold outSpanAt at hpt
  split at hpt
  · cases hpt
  rename_i qs hqs
  split_ifs at hpt with hz
  split at hpt
  · cases hpt
  rename_i vs hvs
  obtain ⟨hl, hev⟩ := mapM_some _ (bs ++ [κ]) qs hqs
  have hq0 : ∀ q ∈ qs, q ≠ 0 := fun q hq h0 => hz (List.any_eq_true.mpr ⟨q, hq, by simp [h0]⟩)
  -- the point's specialization of the fraction field
  obtain ⟨P, hP⟩ := exists_evalSpec (R := MvPolynomial (Fin (k + J + 1)) ℤ) (Fr := FQpair.Fk (k + J))
    (evPt pt)
  have hval : ∀ i : Fin (bs ++ [κ]).length, FQ.toFrac ((bs ++ [κ]).get i) ∈ P.A ∧
      F P (FQ.toFrac ((bs ++ [κ]).get i)) = qs.get (Fin.cast hl.symm i) :=
    fun i => evalAt_spec rep pt FQ.toFrac (fun r => rfl) P hP (hev i)
  -- the relation survives: `(Π qᵢ^{mᵢ})² = 1`
  have hrelq : (∏ i : Fin (bs ++ [κ]).length, qs.get (Fin.cast hl.symm i) ^ m i) ^ 2 = 1 := by
    have hzp : ∀ i : Fin (bs ++ [κ]).length, FQ.toFrac ((bs ++ [κ]).get i) ^ m i ∈ P.A ∧
        F P (FQ.toFrac ((bs ++ [κ]).get i) ^ m i) = qs.get (Fin.cast hl.symm i) ^ m i := fun i => by
      obtain ⟨h1, h2⟩ := hval i
      obtain ⟨h3, h4⟩ := zpow_mem h1 (m i) (fun _ => by rw [h2]; exact hq0 _ (List.get_mem _ _))
      exact ⟨h3, by rw [h4, h2]⟩
    obtain ⟨hpA, hpF⟩ := prod_mem (P := P) (fun i => (hzp i).1)
    have e1 : (∏ i, FQ.toFrac ((bs ++ [κ]).get i) ^ m i) ^ 2 = 1 := by
      have := congrArg FQ.toFracHom hm
      rw [map_one, map_pow, map_prod] at this
      have h' : ∀ i, FQ.toFracHom ((bs ++ [κ]).get i ^ m i) = FQ.toFrac ((bs ++ [κ]).get i) ^ m i :=
        fun i => FQ.toFrac_zpow _ _
      simp only [h'] at this
      exact this
    have e2 := congrArg (F P) e1
    rw [(LocalSpecF.pow_mem hpA 2).2, hpF, F_one, Finset.prod_congr rfl (fun i _ => (hzp i).2)] at e2
    exact e2
  -- absolute values, then the coprime base
  have habs : ∏ i : Fin (bs ++ [κ]).length, |qs.get (Fin.cast hl.symm i)| ^ m i = 1 := by
    have h1 : |∏ i : Fin (bs ++ [κ]).length, qs.get (Fin.cast hl.symm i) ^ m i| ^ 2 = 1 := by
      rw [sq_abs]; exact hrelq
    rw [pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, Finset.abs_prod] at h1
    simpa [abs_zpow] using h1
  obtain ⟨ps, hcop, hgt, E, hE, hvsEq⟩ := expVecs_spec hvs
  have hpos : ∀ j : Fin ps.length, ((ps.get j : ℕ) : ℚ) ≠ 0 := fun j => by
    have := hgt (ps.get j) (List.get_mem ps j); exact_mod_cast (by omega : ps.get j ≠ 0)
  have hsum0 : ∀ (a : ℚ) (ha : a ≠ 0) (c : Fin (bs ++ [κ]).length → ℤ),
      ∏ i, a ^ c i = a ^ (∑ i, c i) := by
    intro a ha c
    induction (Finset.univ : Finset (Fin (bs ++ [κ]).length)) using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]
  set c : Fin ps.length → ℤ := fun j => ∑ i : Fin (bs ++ [κ]).length, E (qs.get (Fin.cast hl.symm i)) j * m i
  have hc : c = 0 := by
    refine coprime_zpow_eq_one hcop hgt c ?_
    rw [← habs]
    simp_rw [fun i : Fin (bs ++ [κ]).length => hE _ (List.get_mem qs (Fin.cast hl.symm i)), ← Finset.prod_zpow,
      ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => (hsum0 _ (hpos j) _).symm
  -- the vectors' combination vanishes
  have hlv : vs.length = (bs ++ [κ]).length := by rw [hvsEq, List.length_map, hl]
  have hget : ∀ i : Fin vs.length, vs.get i = ∑ j : Fin ps.length,
      LvlK.cst 0 ((E (qs.get (Fin.cast (hlv.trans hl.symm) i)) j : ℤ) : ℚ) * LvlK.x 0 ^ (j : ℕ) := by
    intro i
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq hvsEq, List.getElem_map]
    rfl
  have hcomb : ∑ i : Fin vs.length, ((m (Fin.cast hlv i) : ℚ) : LvlK ℚ 0) * vs.get i = 0 := by
    simp_rw [hget, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hcj := congrFun hc j
    simp only [c, Pi.zero_apply] at hcj
    have : ∑ i : Fin vs.length, ((m (Fin.cast hlv i) : ℚ) : LvlK ℚ 0) *
        LvlK.cst 0 ((E (qs.get (Fin.cast (hlv.trans hl.symm) i)) j : ℤ) : ℚ) =
        LvlK.cst 0 ((∑ i : Fin (bs ++ [κ]).length, E (qs.get (Fin.cast hl.symm i)) j * m i : ℤ) : ℚ) := by
      rw [← Fin.sum_congr' _ hlv]
      push_cast
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, show Fin.cast (hlv.trans hl.symm) i = Fin.cast hl.symm (Fin.cast hlv i) from
        Fin.ext rfl, map_intCast, map_intCast]
      ring
    rw [this, hcj]; simp
  -- the last vector is outside the span of the earlier ones
  have hn : vs.length = bs.length + 1 := by rw [hlv]; simp
  have hlt : (vs.take bs.length).length = bs.length := by simp only [List.length_take]; omega
  have hz := last_zero_of_not_span bs.length (fun i => vs.get (Fin.cast hn.symm i)) (fun r hr => by
    rw [Option.isNone_iff_eq_none] at hpt
    apply (Risch.S2.spanQS_spec _ _).2 hpt (fun j => r (Fin.cast hlt j))
    rw [List.getD_eq_getElem _ _ (by omega)]
    show _ = vs.get (Fin.cast hn.symm (Fin.last bs.length))
    rw [← hr, combQK, ← Fin.sum_congr' _ hlt.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.get_eq_getElem, List.getElem_take]
    rfl)
    (fun i => (m (Fin.cast (hn.symm.trans hlv) i) : ℚ)) (by
      rw [← hcomb, ← Fin.sum_congr' _ hn.symm]
      rfl)
  have he : (Fin.cast (hn.symm.trans hlv) (Fin.last bs.length)) = ⟨bs.length, by simp⟩ := Fin.ext rfl
  rw [he] at hz
  exact_mod_cast hz

/-- **(v3.3, R-2; proved) Induction over prefixes**: if in every relation among `bs`'s first `i + 1`
entries the `i`-th exponent is `0`, for every `i`, then `bs` is multiplicatively independent modulo
`±1`. -/
theorem indep_of_prefixes {K : Type*} [Field K] (bs : List K)
    (h : ∀ i (hi : i < bs.length), ∀ m : Fin (bs.take i ++ [bs.getD i 0]).length → ℤ,
      (∏ j, (bs.take i ++ [bs.getD i 0]).get j ^ m j) ^ 2 = 1 → m ⟨i, by simp; omega⟩ = 0) :
    ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0 := by
  intro m hm
  let M : ℕ → ℤ := fun j => if hj : j < bs.length then m ⟨j, hj⟩ else 0
  let f : ℕ → K := fun j => bs.getD j 0 ^ M j
  have hprod : ∏ j : Fin bs.length, bs.get j ^ m j = ∏ j ∈ Finset.range bs.length, f j := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [f, M, j.isLt]
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  have key : ∀ t, ∀ i (hi : i < bs.length), bs.length - 1 - i < t → m ⟨i, hi⟩ = 0 := by
    intro t
    induction t with
    | zero => intro i hi h0; omega
    | succ t ih =>
      intro i hi hit
      have hup : ∀ j, i < j → (hjn : j < bs.length) → M j = 0 := fun j hij hjn => by
        simp only [M, hjn]; exact ih j hjn (by omega)
      have hlen : (bs.take i ++ [bs.getD i 0]).length = i + 1 := by simp; omega
      have hget : ∀ j : Fin (bs.take i ++ [bs.getD i 0]).length,
          (bs.take i ++ [bs.getD i 0]).get j = bs.getD j 0 := by
        intro j
        have hj : (j : ℕ) < i + 1 := by have := j.isLt; omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · rw [List.get_eq_getElem, List.getElem_append_left (by simp; omega), List.getElem_take]
          exact (List.getD_eq_getElem _ _ (by omega)).symm
        · simp [hj, show (bs.take i).length = i by simp; omega]
      have hsub : Finset.range (i + 1) ⊆ Finset.range bs.length := fun x hx =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
      have hrel := h i hi (fun j => M j) (by
        have e : ∏ j : Fin (bs.take i ++ [bs.getD i 0]).length,
            (bs.take i ++ [bs.getD i 0]).get j ^ M j = ∏ j ∈ Finset.range (i + 1), f j := by
          rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_congr' _ hlen.symm]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hget]; rfl
        rw [e, Finset.prod_subset hsub, ← hprod]
        · exact hm
        · intro j hj hj'
          simp only [Finset.mem_range] at hj hj'
          simp [f, hup j (by omega) hj])
      simpa [M, hi] using hrel
  funext i
  exact key bs.length i i.isLt (by omega)

end Risch.TB
