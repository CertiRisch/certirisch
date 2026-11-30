import Risch.GCInt5.Log

/-!
# ADR 0035 (GI5a): soundness (GI5-S3, GI5-S3b, GI5-S8)

The base path is ADR 0032's GI-S7. On the log path the run's remainder `g₁ = remG …` is ADR 0032's
input `toInput C B g₁` over the same curve, so every realization `R` of `inp` is one of it
(`GReal.toRem`, the same `x`, `y`); its source check gives `R.gVal(inp₁) = eVal g₁`, and `remG`'s
algebra with GI5-S2 gives `eVal g₁ = gVal − logPart`. Then GI-S7 on `inp₁`, and for
`notElementary` `hasElemAny_sub_list` (rational coefficients are constants).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-! ## The remainder's realization -/

/-- A realization of `inp` is one of any input over the same curve. -/
def GReal.toRem (R : GReal inp Ck L) (B : OrderBasis) (g : BElt) :
    GReal (toInput inp.C B g) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen, R.deg⟩

lemma GReal.toRem_eVal (R : GReal inp Ck L) (B : OrderBasis) (g : BElt) (B' : OrderBasis) (e : BElt) :
    (R.toRem B g).eVal B' e = R.eVal B' e := rfl

lemma GReal.toRem_antider (R : GReal inp Ck L) (B : OrderBasis) (g : BElt) (c : GCert) :
    (R.toRem B g).antider c = R.antider c := rfl

/-! ## Values -/

lemma GReal.vx_add (R : GReal inp Ck L) (p q : PQ) : R.vx (p + q) = R.vx p + R.vx q := by
  simp [GReal.vx, CPolynomial.toPoly_add]

lemma GReal.vx_sub (R : GReal inp Ck L) (p q : PQ) : R.vx (p - q) = R.vx p - R.vx q := by
  simp [GReal.vx, CPolynomial.toPoly_sub]

lemma GReal.vx_pC (R : GReal inp Ck L) (a : ℚ) : R.vx (pC a) = algebraMap ℚ L a := by
  simp [GReal.vx, pC, CPolynomial.C_toPoly]

lemma GReal.vx_ne (R : GReal inp Ck L) {p : PQ} (hp : p ≠ 0) : R.vx p ≠ 0 := by
  have : tp p ≠ 0 := fun h0 => hp (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  simpa [GReal.vx, ← Polynomial.aeval_def] using R.aeval_x_ne_zero this

/-- `bsub`'s value: `g − a·e`. -/
lemma GReal.eVal_bsub (R : GReal inp Ck L) (B : OrderBasis) (g e : BElt) (a : ℚ) (hg : g.d ≠ 0)
    (he : e.d ≠ 0) :
    R.eVal B (bsub inp.C.n g e a) = R.eVal B g - algebraMap ℚ L a * R.eVal B e := by
  have hg' := R.vx_ne hg
  have he' := R.vx_ne he
  simp only [GReal.eVal, bsub]
  have hl : ∀ k ∈ Finset.range inp.C.n,
      R.vx (lget ((List.range inp.C.n).map fun k => lget g.c k * e.d - pC a * lget e.c k * g.d) k) *
        R.bL B k = (R.vx (lget g.c k) * R.vx e.d - algebraMap ℚ L a * R.vx (lget e.c k) * R.vx g.d) *
          R.bL B k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [lget_map_range _ hk, R.vx_sub, R.vx_mul, R.vx_mul, R.vx_mul, R.vx_pC]
  rw [R.vx_mul, Finset.sum_congr rfl hl]
  have e1 : ∀ k ∈ Finset.range inp.C.n, (R.vx (lget g.c k) * R.vx e.d -
      algebraMap ℚ L a * R.vx (lget e.c k) * R.vx g.d) * R.bL B k =
      R.vx e.d * (R.vx (lget g.c k) * R.bL B k) -
        (algebraMap ℚ L a * R.vx g.d) * (R.vx (lget e.c k) * R.bL B k) := fun k _ => by ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp

lemma pq_mul_ne {p q : PQ} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro h0
  have h1 := congrArg CPolynomial.toPoly h0
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h1
  have tp_ne : ∀ {r : PQ}, r ≠ 0 → tp r ≠ 0 := fun hr h =>
    hr (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  exact mul_ne_zero (tp_ne hp) (tp_ne hq) h1

/-- `remG`'s fold, from any start. -/
lemma GReal.eVal_foldl_bsub (R : GReal inp Ck L) (c : GCert) (ts : List LogTerm)
    (hts : ∀ t ∈ ts, (ldElt inp.C.n c t.pc).d ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    (ts.foldl (fun g t => bsub inp.C.n g (ldElt inp.C.n c t.pc) t.a) g).d ≠ 0 ∧
    R.eVal c.B (ts.foldl (fun g t => bsub inp.C.n g (ldElt inp.C.n c t.pc) t.a) g) =
      R.eVal c.B g - (ts.map fun t => algebraMap ℚ L t.a * R.eVal c.B (ldElt inp.C.n c t.pc)).sum := by
  induction ts generalizing g with
  | nil => simp [hg]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hg' : (bsub inp.C.n g (ldElt inp.C.n c t.pc) t.a).d ≠ 0 := by
      show g.d * (ldElt inp.C.n c t.pc).d ≠ 0
      exact pq_mul_ne hg ht
    obtain ⟨h1, h2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) _ hg'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, R.eVal_bsub c.B _ _ _ hg ht, List.map_cons, List.sum_cons]
    ring

/-- The denominator of `ldElt` is nonzero once the inverse and the derivative matrix check. -/
lemma ldElt_d_ne {C : Curve} [Fact (Irreducible C.toPolyK)] {c : GCert}
    (hmax : BasisFacts C c.B c.mc) (hd : checkDeriv C c.B c.dw = true) {pc : PCert}
    (hp : checkInv C c pc = true) : (ldElt C.n c pc).d ≠ 0 := by
  unfold checkInv at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, -⟩ := hp
  obtain ⟨-, -, hfib, -⟩ := checkSupp_spec C hs
  have hδ := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp
  have hδ' := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp'
  have hE := checkDeriv_E hd
  have hE' : tp c.dw.E ≠ 0 := fun h0 =>
    hE (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  intro h0
  have h1 := congrArg CPolynomial.toPoly h0
  simp only [ldElt, CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hδ hδ) hE') hδ' h1

/-- ADR 0032's run answers with the producer's certificate, after its first three checks. -/
lemma rischGC_answer {i : GInput} {d c' : GCert}
    (h : rischGC (fun _ => d) i = .integral c' ∨ rischGC (fun _ => d) i = .notElementary c') :
    c' = d ∧ checkCurveG i d = true ∧ checkSrcG i d = true ∧
      checkHerm i.C d.B d.dw d.g d.hw = true := by
  unfold rischGC at h
  by_cases h1 : checkCurveG i d = true <;> simp only [h1, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h2 : checkSrcG i d = true <;> simp only [h2, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h3 : checkHerm i.C d.B d.dw d.g d.hw = true <;> simp only [h3, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  refine ⟨?_, h1, h2, h3⟩
  by_cases h4 : checkNil i.C d.mc d.hw.r d.k d.Q = true <;> simp only [h4, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h5 : checkResInf i.C d = true <;> simp only [h5, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  rcases hD : dInf i.C d with _ | mD <;> simp only [hD, reduceCtorEq, or_self] at h
  by_cases hl : checkL i.C d.B d.mc d.Bi d.mci d.s mD d.lc = true <;> simp only [hl, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases hg : checkLinG i.C.n d = true <;> simp only [hg, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  rcases hlin : d.lin with cs | lam <;> simp only [hlin, GResult.integral.injEq,
    GResult.notElementary.injEq, reduceCtorEq, or_false, false_or] at h <;> exact h.symm

/-- A residue refusal of ADR 0032's run comes after its first three checks. -/
lemma rischGC_resid {i : GInput} {d : GCert}
    (h : rischGC (fun _ => d) i = .refused .residueFinite ∨
      rischGC (fun _ => d) i = .refused .residueAtInfinity) :
    checkCurveG i d = true ∧ checkSrcG i d = true ∧ checkHerm i.C d.B d.dw d.g d.hw = true := by
  unfold rischGC at h
  by_cases h1 : checkCurveG i d = true <;> simp only [h1, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self, GResult.refused.injEq] at h
  by_cases h2 : checkSrcG i d = true <;> simp only [h2, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self, GResult.refused.injEq] at h
  by_cases h3 : checkHerm i.C d.B d.dw d.g d.hw = true <;> simp only [h3, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self,
    GResult.refused.injEq] at h
  exact ⟨h1, h2, h3⟩

lemma checkDeriv_of_checkHerm {C : Curve} {B : OrderBasis} {w : DerivW} {g : BElt} {hw : HermW}
    (h : checkHerm C B w g hw = true) : checkDeriv C B w = true := by
  simp only [checkHerm, Bool.and_eq_true] at h; exact h.1.1.1.1.1

/-- The source check: `g` is the certificate's `g` in every realization. -/
lemma GReal.gVal_eq (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :
    R.gVal = R.eVal c.B c.g := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hdn : ∀ j < inp.C.n, lget c.B.den j ≠ 0 := by
    simp only [checkHerm, checkDeriv, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      List.mem_range] at h
    exact fun j hj => (h.1.1.1.1.1.1.2 j hj).1
  have hsrc := src_val c (checkCurveG_valid hc) hdn hs
  rw [← R.toFF_val, hsrc, map_mul, map_inv₀, R.toFF_yval, R.toFF_ιA, GReal.gVal, div_eq_mul_inv]

lemma checkSrcG_gd {i : GInput} {c : GCert} (hs : checkSrcG i c = true) : c.g.d ≠ 0 := by
  simp only [checkSrcG, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs; exact hs.1.1

/-- **The log path's identity:** with the inverses checked, the computed remainder is
`gVal − logPart` in every realization, and every `u ≠ 0`. -/
lemma GReal.eVal_remG (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (ts : List LogTerm) (hinv : (ts.all fun t => checkInv inp.C c t.pc) = true) :
    (∀ t ∈ ts, R.uVal c.B c.s t.pc ≠ 0) ∧
      R.eVal c.B (remG inp.C.n c ts) = R.gVal - R.logPart c (ts.map LogTerm.out) := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hd := checkDeriv_of_checkHerm hh
  rw [List.all_eq_true] at hinv
  have hS2 := fun t ht => R.ldElt_eval c hc hd (hinv t ht)
  refine ⟨fun t ht => (hS2 t ht).1, ?_⟩
  obtain ⟨-, h2⟩ := R.eVal_foldl_bsub c ts
    (fun t ht => ldElt_d_ne (checkMaxAt_basis (checkCurveG_max hc)) hd (hinv t ht)) c.g (checkSrcG_gd hs)
  rw [remG, h2, ← R.gVal_eq c hc hs hh, GReal.logPart, List.map_map]
  congr 2
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply, LogTerm.out]
  rw [(hS2 t ht).2]

/-- Subtracting a log part (rational coefficients) does not change elementary integrability. -/
lemma GReal.hasElemAny_sub_logPart (R : GReal inp Ck L) (c : GCert) (ts : List (ℚ × PCert)) (f : L) :
    HasElementaryIntegralAnyConstants L (f - R.logPart c ts) ↔
      HasElementaryIntegralAnyConstants L f := by
  have e : R.logPart c ts = ((ts.map fun t => (algebraMap ℚ L t.1, R.uVal c.B c.s t.2)).map
      fun p => p.1 * Differential.logDeriv p.2).sum := by
    rw [GReal.logPart, List.map_map]; rfl
  rw [e]
  refine Risch.Run.hasElemAny_sub_list f _ fun p hp => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact deriv_algebraMap_rat_L t.1

/-- **GI5-S3. Soundness:** every answer holds in every realization, for every producer. -/
theorem rischGC5_sound (prod : GInput → GCert5) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC5 prod inp).Holds R := by
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  obtain ⟨-, -, -, -, -, hI, hN⟩ := hiff
  set c := (prod inp).base with hcdef
  set g₁ := remG inp.C.n c (prod inp).logs with hg₁def
  rcases h5 : rischGC5 prod inp with ⟨c', ts⟩ | ⟨c', ts⟩ | r
  · rcases (hI c' ts).1 h5 with ⟨rfl, hb⟩ | ⟨rfl, hres, -, hinv, h1⟩
    · have := rischGC_sound (fun _ => c) inp R
      rw [hb] at this
      simp only [GResult.Holds] at this
      exact ⟨by simp, by simpa [GReal.logPart] using this⟩
    · obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
      obtain ⟨hu, hrem⟩ := R.eVal_remG c hc hs hh (prod inp).logs hinv
      obtain ⟨rfl, hc₁, hs₁, hh₁⟩ := rischGC_answer (Or.inl h1)
      have hsound := rischGC_sound (fun _ => c.withRem g₁ (prod inp).rem) _ (R.toRem c.B g₁)
      rw [h1] at hsound
      simp only [GResult.Holds] at hsound
      have key := (R.toRem c.B g₁).gVal_eq _ hc₁ hs₁ hh₁
      rw [R.toRem_eVal, show (c.withRem g₁ (prod inp).rem).B = c.B from rfl,
        show (c.withRem g₁ (prod inp).rem).g = g₁ from rfl, hsound, R.toRem_antider, hrem] at key
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        exact hu t' ht'
      · change R.gVal = _ + R.logPart c _
        rw [key]; ring
  · rcases (hN c' ts).1 h5 with ⟨rfl, hb⟩ | ⟨rfl, hres, -, hinv, h1⟩
    · have := rischGC_sound (fun _ => c) inp R
      rw [hb] at this
      exact this
    · obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
      obtain ⟨hu, hrem⟩ := R.eVal_remG c hc hs hh (prod inp).logs hinv
      obtain ⟨rfl, hc₁, hs₁, hh₁⟩ := rischGC_answer (Or.inr h1)
      have hsound := rischGC_sound (fun _ => c.withRem g₁ (prod inp).rem) _ (R.toRem c.B g₁)
      rw [h1] at hsound
      simp only [GResult.Holds] at hsound
      have key := (R.toRem c.B g₁).gVal_eq _ hc₁ hs₁ hh₁
      rw [R.toRem_eVal, show (c.withRem g₁ (prod inp).rem).B = c.B from rfl,
        show (c.withRem g₁ (prod inp).rem).g = g₁ from rfl, hrem] at key
      show ¬ HasElementaryIntegralAnyConstants L R.gVal
      rw [← R.hasElemAny_sub_logPart c ((prod inp).logs.map LogTerm.out), ← key]
      exact hsound
  · trivial

/-- **GI5-S3b. An `integral` answer is an elementary integral** (new constants allowed): the
meaning's identity with `u ≠ 0` and `a ∈ ℚ` (for S3's `pos`, and GI5-S8's proof; v2, review M-2). -/
theorem GResult5.Holds.elementary (R : GReal inp Ck L) {c : GCert} {ts : List (ℚ × PCert)}
    (h : (GResult5.integral (inp := inp) c ts).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  obtain ⟨-, h⟩ := h
  rw [← R.hasElemAny_sub_logPart c ts, h, add_sub_cancel_right]
  exact (hasElementaryIntegral_of_eq_deriv rfl).anyConstants

/-- **GI5-S8. Consistency:** two producers never give `integral` and `notElementary` on one input. -/
theorem rischGC5_consistent (p₁ p₂ : GInput → GCert5) (inp : GInput) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .integral c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) : False := by
  have hc : checkCurveG inp (p₁ inp).base = true := by
    have hiff := rischGC5_iff p₁ inp
    simp only at hiff
    rcases (hiff.2.2.2.2.2.1 c₁ t₁).1 h₁ with ⟨-, hb⟩ | ⟨-, hres, -⟩
    · exact (rischGC_answer (Or.inl hb)).2.1
    · exact (rischGC_resid hres).1
  obtain ⟨L', _, _, _, _, ⟨R'⟩⟩ := exists_gReal (p₁ inp).base hc
  have e₁ := rischGC5_sound p₁ inp R'
  have e₂ := rischGC5_sound p₂ inp R'
  rw [h₁] at e₁
  rw [h₂] at e₂
  exact e₂ (GResult5.Holds.elementary R' e₁)

end Risch.GCInt
