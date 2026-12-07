import Risch.TB.Spec2

/-!
# ADR 0055, stage 1: TB-S10a, the FQ independence check is sound

`indepAt` evaluates `bs ++ [κ]` at a rational point (through representatives, each checked), splits
the values over a base it checks to be pairwise coprime (amendment, decision 2), and certifies the
exponent vectors independent (`spanQS`, exact). A relation `(Π xᵢ^{mᵢ})² = 1` in `FQ` survives the
evaluation (a local specialization of the polynomial ring at the point), gives `Π |qᵢ|^{mᵢ} = 1`,
hence (coprime base) `Σ mᵢ vᵢ = 0`, hence `m = 0`.
-/

namespace Risch.TB

open Risch Risch.FF

/-- The zero derivation on `ℚ` (a local instance for the point's specialization). -/
@[reducible] def zeroDiffQ : Differential ℚ := ⟨0⟩

section EvalPt

open MvPolynomial

variable {k : ℕ} (pt : ℕ → ℚ)

attribute [local instance] Risch.TB.zeroDiffQ in
/-- **A point's local specialization** of a fraction field: the ring's elements go to their values. -/
theorem exists_evalSpec {R Fr : Type} [CommRing R] [IsDomain R] [Field Fr] [Algebra R Fr]
    [IsFractionRing R Fr] (ev : R →+* ℚ) :
    ∃ P : Const.LocalSpec (0 : Derivation ℤ Fr Fr) ℚ,
      ∀ a : R, algebraMap R Fr a ∈ P.A ∧ LocalSpecF.F P (algebraMap R Fr a) = ev a := by
  let f := algebraMap R Fr
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let e := RingEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf (congrArg Subtype.val h),
    f.rangeRestrict_surjective⟩
  let ψ : f.range →+* ℚ := ev.comp e.symm.toRingHom
  obtain ⟨P, hP, -⟩ := exists_locSpec f.range ψ (fun a => rfl) ⊤ (fun _ => Subfield.mem_top _)
  refine ⟨P, fun a => ?_⟩
  obtain ⟨h, hv⟩ := hP (f a) ⟨a, rfl⟩
  refine ⟨h, ?_⟩
  rw [LocalSpecF.F_of h, hv]
  change ev (e.symm ⟨f a, _⟩) = _
  congr 1
  apply e.injective
  rw [RingEquiv.apply_symm_apply]
  rfl

end EvalPt

section Span

variable {V : Type} [Field V] [CharZero V]

/-- Vectors each outside the span of the earlier ones are linearly independent. -/
theorem indep_of_not_span : ∀ (n : ℕ) (g : Fin n → V),
    (∀ i : Fin n, ∀ r : Fin i → ℚ, (∑ j, (r j : V) * g (Fin.castLE i.isLt.le j)) ≠ g i) →
    ∀ m : Fin n → ℚ, ∑ i, (m i : V) * g i = 0 → m = 0
  | 0, _, _, m, _ => funext fun i => Fin.elim0 i
  | n + 1, g, hg, m, hm => by
    rw [Fin.sum_univ_castSucc] at hm
    by_cases hl : m (Fin.last n) = 0
    · have ih := indep_of_not_span n (fun i => g i.castSucc) (fun i r h => hg i.castSucc r (by
        rw [← h]; rfl)) (fun i => m i.castSucc) (by rw [hl] at hm; simpa using hm)
      funext i
      refine Fin.lastCases hl (fun i => congrFun ih i) i
    · exfalso
      apply hg (Fin.last n) (fun j => - m j.castSucc / m (Fin.last n))
      have hl' : ((m (Fin.last n) : ℚ) : V) ≠ 0 := by exact_mod_cast hl
      have e : g (Fin.last n) = - (∑ i : Fin n, (m i.castSucc : V) * g i.castSucc) /
          (m (Fin.last n) : V) := by
        field_simp
        linear_combination hm
      rw [e, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : Fin.castLE (Fin.last n).isLt.le j = j.castSucc := Fin.ext rfl
      rw [this]; push_cast; field_simp

end Span

section Assemble

open LocalSpecF

variable {k : ℕ}

/-- `evalAt`'s value is the point's specialization of the element (for any field `Fr` receiving
`FQ k` by fractions of the representatives' meanings). -/
theorem evalAt_spec {Fr : Type} [Field Fr] [Algebra (MvPolynomial (Fin (k + 1)) ℤ) Fr]
    {D : Derivation ℤ Fr Fr} (rep : FQRep) (pt : ℕ → ℚ) (toF : FQ k → Fr)
    (htoF : ∀ r : FQpair k, toF (FQ.mk r) =
      algebraMap (MvPolynomial (Fin (k + 1)) ℤ) Fr (denK k r.n.val) / algebraMap (MvPolynomial (Fin (k + 1)) ℤ) Fr (denK k r.d.val))
    (P : Const.LocalSpec D ℚ)
    (hP : ∀ a, algebraMap (MvPolynomial (Fin (k + 1)) ℤ) Fr a ∈ P.A ∧ F P (algebraMap (MvPolynomial (Fin (k + 1)) ℤ) Fr a) = evPt pt a)
    {x : FQ k} {q : ℚ} (h : FQOps.evalAt rep pt x = some q) :
    toF x ∈ P.A ∧ F P (toF x) = q := by
  unfold FQOps.evalAt at h
  cases hr : FQOps.rep? rep x with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, bind, Option.bind_some] at h
    have hmk : FQ.mk r = x := by
      unfold FQOps.rep? at hr
      simp only at hr
      split_ifs at hr with hh
      cases hr; exact hh
    split_ifs at h with hd
    cases h
    rw [← hmk, htoF]
    obtain ⟨hn, hnv⟩ := hP (denK k r.n.val)
    obtain ⟨hdA, hdv⟩ := hP (denK k r.d.val)
    rw [evPt_denK] at hnv hdv
    obtain ⟨hi, hiv⟩ := inv_mem hdA (by rw [hdv]; exact hd)
    rw [div_eq_mul_inv]
    exact ⟨P.A.mul_mem hn hi, by rw [F_mul hn hi, hiv, hnv, hdv, div_eq_mul_inv]⟩

end Assemble

section S10a

open LocalSpecF

/-- **TB-S10a (v3).** The FQ independence check is sound, for every representative: at a point
where every value is defined and nonzero, independent exponent vectors give multiplicative
independence modulo `±1`. -/
theorem logIndepFQ_sound (rep : FQRep) (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J))
    (h : (FQOps.opsFQ rep k J).logIndep bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 → m = 0 := by
  intro m hm
  -- a point that certifies (amendment F: the lazy field reads `pointsFor`)
  rw [FQOps.logIndep_eq_pointsFor] at h
  obtain ⟨pt, -, hpt⟩ := List.any_eq_true.mp h
  unfold FQOps.indepAt at hpt
  split at hpt
  · cases hpt
  rename_i qs hqs
  split_ifs at hpt with hz
  split at hpt
  · cases hpt
  rename_i vs hvs
  simp only [List.all_eq_true, List.mem_range] at hpt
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
  -- independence
  have hind := indep_of_not_span vs.length vs.get (fun i r hr => by
    have h1 := hpt i i.isLt
    rw [Option.isNone_iff_eq_none] at h1
    have hlt : (vs.take i).length = i := by simp only [List.length_take]; omega
    apply (Risch.S2.spanQS_spec _ _).2 h1 (fun j => r (Fin.cast hlt j))
    rw [List.getD_eq_getElem _ _ i.isLt, ← List.get_eq_getElem, ← hr, combQK,
      ← Fin.sum_congr' _ hlt.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.get_eq_getElem, List.getElem_take]
    rfl) (fun i => (m (Fin.cast hlv i) : ℚ)) hcomb
  funext i
  have := congrFun hind (Fin.cast hlv.symm i)
  simpa using this

end S10a

end Risch.TB
