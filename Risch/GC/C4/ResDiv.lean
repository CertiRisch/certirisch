import Risch.GC.C4.ResInf
import Risch.AlgC.M1.ResDivAll
import Risch.AlgC.M4.P7.ResDivFinThm

/-!
# ADR 0065 C4-D5 and C4-S6: the residue divisor (signed off 2026-12-14, ADR §15.11)

* **C4-D5a `resSuppC`**: C2's fibres over the factors of `V` and over `x` on `C.atInf`;
* **C4-D5b `resDivC`**: the readings' constant terms, their common denominator `m`, entries `m·q`;
* **C4-S6 `resDivC_spec`** (algebraic): `checkSuppK` accepts the support, and at each listed place `wdivFun` is `m`
  times the reading (with S3, `m·res_P`). Every finite place containing `V` is listed.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.GC.C3 IsDedekindDomain

namespace Risch.GC.C4

local notation "tp" => CPolynomial.toPoly
local notation "WQ" => (IrrCert × Option Risch.NumField.ZCert)

/-- **C4-D5a. The residue support:** C2's fibres over the factors of `V` (computed by `factorQ` from the run's `r`),
and over `x` on `C.atInf` with C1's basis `Bi`. -/
def resSuppC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : Option (Risch.GC.K.WSuppK ℚ WQ) :=
  match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => some ⟨(Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
      fibreC2 F S C.atInf Bi mci pX⟩

/-- **C4-D5b. The residue divisor** (M4's shape `ℕ × WSuppK × Mults`): the readings' constant terms `q`, their common
denominator `m`, and the entries `m·q`, at every place of `resSuppC`. -/
def resDivC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) :
    Option (ℕ × Risch.GC.K.WSuppK ℚ WQ × Mults) := do
  let s ← resSuppC C B mc R
  let qs ← s.fins.mapM fun fw => fw.places.mapM fun w => (readFinC C B R (ofK w)).map (·.coeff 0)
  let qi ← s.inf.places.mapM fun w => (readInfC C B R (ofK w)).map (·.coeff 0)
  let m := Risch.AlgC.M1.denLcmL (qs.flatten ++ qi)
  pure (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩)

/-! ## Helpers -/

lemma mapM_getElem {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i]
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hlen, hget⟩ := mapM_getElem f l bs hbs
    refine ⟨by simp [hlen], fun i hi hr => ?_⟩
    rcases i with _ | i
    · simpa using hb
    · simpa using hget i (by simpa using hi) (by simpa using hr)

lemma coeff_pC_zero (q : ℚ) : (pC q).coeff 0 = q := by
  rw [CPolynomial.coeff_toPoly, tp_pC, Polynomial.coeff_C_zero]

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- `checkSuppK` accepts the residue support. -/
lemma checkSupp_resSupp (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hd : R.d ≠ 0) {Bi : OrderBasis} {mci : MaxCert} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    Risch.GC.K.checkSuppK S C B mc Bi mci
      ⟨(Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1), fibreC2 F S C.atInf Bi mci pX⟩ = true := by
  classical
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi', mci', hfin', hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
  obtain ⟨hB1, hB2⟩ := Prod.mk.inj hBB
  subst hB1 hB2
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  obtain ⟨-, hnd, hfac⟩ := Risch.AlgC.factorQ_spec _ hd
  have hπs : ((Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1)).map (·.π) =
      (Risch.AlgC.factorQ R.d).map (·.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun qe _ => fibreC2_π F S C B mc qe.1
  simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.mem_range]
  refine ⟨⟨⟨⟨⟨hB, Risch.GC.K.checkMaxAt_of_checkMax hBi⟩, (fun fw hfw => ?_)⟩, ?_⟩, fibreC2_π F S _ _ _ _⟩, ?_⟩
  · obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hfw
    obtain ⟨hlc, hirr, -⟩ := hfac qe hqe
    exact checkFibre_fibreC2 F S hB hmax hspan qe.1 hlc hirr
  · exact checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
      (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  · intro i hi j hj
    rw [hπs] at hi hj ⊢
    by_cases hij : i = j
    · left; simp [hij]
    · right
      simp only [lget, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro h
      exact hij ((List.Nodup.getElem_inj_iff hnd).1 h)

/-- **Every finite place containing `V` is listed** (C2's fibre over the factor of `V` it lies over). -/
lemma listed_of_mem (hB : checkMax C B mc = true) (R : BElt) (hd : R.d ≠ 0) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal) :
    ∃ k, ∃ hk : k < ((Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1)).length, ∃ i,
      ∃ hi : i < ((Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1))[k].places.length,
        Risch.GC.K.PlaceIs C ((Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1))[k].places[i]
          v.asIdeal := by
  classical
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  haveI := v.isMaximal
  letI : Field (Risch.GC.K.OC C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  set ψ : Polynomial ℚ →+* (Risch.GC.K.OC C ⧸ v.asIdeal) :=
    (Ideal.Quotient.mk v.asIdeal).comp (algebraMap (Polynomial ℚ) (Risch.GC.K.OC C))
  letI : Algebra ℚ (Risch.GC.K.OC C ⧸ v.asIdeal) := (ψ.comp Polynomial.C).toAlgebra
  have hψ : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ Polynomial.X) p = ψ p := fun p => by
    have : (Polynomial.aeval (ψ Polynomial.X) : Polynomial ℚ →ₐ[ℚ] _).toRingHom = ψ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, RingHom.algebraMap_toAlgebra,
          RingHom.coe_comp, Function.comp_apply]) (by simp)
    exact congrArg (· p) this
  have hV : Polynomial.aeval (ψ Polynomial.X) (tp R.d) = 0 := by
    rw [hψ]; exact Ideal.Quotient.eq_zero_iff_mem.2 hv
  obtain ⟨qe, hqe, hqz⟩ := exists_factor_root hd hV
  rw [hψ] at hqz
  have hmem : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp qe.1) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.1 hqz
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  set fw := fibreC2 F S C B mc qe.1
  have hfw := checkFibre_fibreC2 F S hB hmax hspan qe.1 hlc hirr
  have hlo : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    rw [fibreC2_π F S C B mc qe.1]
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le
      (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  obtain ⟨Pf, -, hexp, -, hcover⟩ := Risch.GC.K.fibre_complete (S := S) C B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcover _ v.isPrime hlo
  obtain ⟨ε, hε, hPV⟩ := hexp i
  obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hqe
  have hfk : ((Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1))[k]'(by simpa using hk) = fw := by
    simp [hkq, fw]
  refine ⟨k, by simpa using hk, i.1, by rw [hfk]; exact i.2, ?_⟩
  have : ((Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1))[k]'(by simpa using hk) |>.places[i.1]'
      (by rw [hfk]; exact i.2) = fw.places.get i := by simp [hfk]
  rw [this]
  exact ⟨ε, hε, hi ▸ hPV⟩

/-- **C4-S6 `resDivC_spec`** (algebraic; with S3, `m·res_P = wdivFun(P)` at every place). When `resRatC` holds,
`resDivC` returns `(m, s, mD)` with: `s` the fibres over `V`'s factors and at infinity, a support `checkSuppK` accepts;
`mD` of `s`'s shape; at each listed place, `wdivFun` is `m` times the (rational) reading; and every finite place over a
root of `V` is listed (every infinite place is, by `inf_listed_of`). -/
theorem resDivC_spec (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic)
    (hrat : resRatC C B mc R = true) :
    ∃ m s mD Bi mci, resDivC C B mc R = some (m, s, mD) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      s.fins = (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧
      s.inf = fibreC2 F S C.atInf Bi mci pX ∧
      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →
          ∃ q : ℚ, readFinC C B R (ofK s.fins[k].places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧
      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →
          ∃ q : ℚ, readInfC C B R (ofK s.inf.places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →
          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) := by
  classical
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨hfinR, Bi, mci, hfin, hinfR⟩ := (resRatC_iff hB hn hl R hR hVm).1 hrat
  set fins := (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) with hfins
  set s : Risch.GC.K.WSuppK ℚ WQ := ⟨fins, fibreC2 F S C.atInf Bi mci pX⟩
  have hsupp : resSuppC C B mc R = some s := by unfold resSuppC; rw [hfin]
  -- the finite readings at the listed places
  have hrf : ∀ k (hk : k < fins.length) i (hi : i < fins[k].places.length),
      ∃ q : ℚ, readFinC C B R (ofK fins[k].places[i]) = some (pC q) := fun k hk i hi => by
    have hk' : k < (Risch.AlgC.factorQ R.d).length := by simpa [fins] using hk
    have hfk : fins[k] = fibreC2 F S C B mc ((Risch.AlgC.factorQ R.d)[k]).1 := by simp [fins]
    refine hfinR _ (List.mem_map.2 ⟨_, List.getElem_mem hk', rfl⟩) _ ?_
    rw [← hfk]; exact List.getElem_mem hi
  set ff := fun fw : Risch.GC.K.FibreWK ℚ WQ =>
    fw.places.mapM fun w => (readFinC C B R (ofK w)).map (·.coeff 0)
  set fi := fun w : Risch.GC.K.PlaceWK ℚ WQ => (readInfC C B R (ofK w)).map (·.coeff 0)
  obtain ⟨qs, hqs⟩ := mapM_some_of ff fins fun fw hfw => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
    obtain ⟨r, hr⟩ := mapM_some_of (fun w => (readFinC C B R (ofK w)).map (·.coeff 0)) (fins[k]).places
      fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        obtain ⟨q, hq⟩ := hrf k hk i hi
        simp [hq]
    show (ff fins[k]).isSome = true
    rw [show ff fins[k] = some r from hr]; rfl
  obtain ⟨qi, hqi⟩ := mapM_some_of fi (fibreC2 F S C.atInf Bi mci pX).places fun w hw => by
    obtain ⟨q, hq⟩ := hinfR w hw
    simp [fi, hq]
  set m := Risch.AlgC.M1.denLcmL (qs.flatten ++ qi)
  set mD : Mults := ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩
  have hres : resDivC C B mc R = some (m, s, mD) := by
    unfold resDivC
    rw [hsupp]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change (fins.mapM ff).bind _ = _
    rw [hqs]
    simp only [Option.bind_some]
    change ((fibreC2 F S C.atInf Bi mci pX).places.mapM fi).bind _ = _
    rw [hqi]
    rfl
  obtain ⟨hql, hqget⟩ := mapM_getElem ff fins qs hqs
  obtain ⟨hil, higet⟩ := mapM_getElem fi _ qi hqi
  have hinner : ∀ k (hk : k < fins.length) (hk' : k < qs.length),
      qs[k].length = fins[k].places.length ∧ ∀ i (hi : i < fins[k].places.length) (hi' : i < qs[k].length),
        (readFinC C B R (ofK fins[k].places[i])).map (·.coeff 0) = some qs[k][i] := fun k hk hk' =>
    mapM_getElem _ _ _ (hqget k hk hk')
  have hm : Risch.GC.K.checkMults s mD = true := by
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, mD, List.length_map]
    refine ⟨⟨hql, fun fm hfm => ?_⟩, hil⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hfm
    simp only [List.length_zip, List.length_map] at hj
    rw [← hjeq]
    simp only [List.getElem_zip, List.getElem_map, List.length_map]
    exact (hinner j (by omega) (by omega)).1
  have hs := checkSupp_resSupp hB hn hl R hd hfin
  have hden : ∀ q ∈ qs.flatten ++ qi, (((q * m).num : ℤ) : ℚ) = q * m := fun q hq =>
    Risch.AlgC.M4.P7.num_mul_of_den_dvd q m (Risch.AlgC.M1.den_dvd_denLcmL _ hq)
  refine ⟨m, s, mD, Bi, mci, hres, hfin, rfl, rfl, Risch.AlgC.M1.denLcmL_pos _, hs, hm, ?_, ?_, ?_⟩
  · intro k hk i hi v hv
    change k < fins.length at hk
    change i < fins[k].places.length at hi
    obtain ⟨q, hq⟩ := hrf k hk i hi
    have hk' : k < qs.length := by omega
    obtain ⟨hil', hget⟩ := hinner k hk hk'
    have hi' : i < qs[k].length := by omega
    have hqk := hget i hi hi'
    rw [hq, Option.map_some, coeff_pC_zero, Option.some.injEq] at hqk
    refine ⟨q, hq, ?_⟩
    rw [Risch.GC.K.wdivFun_inl C hs hm k hk i hi v hv]
    simp only [mD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some,
      Option.getD_some, List.getElem?_eq_getElem hi']
    rw [hden _ (List.mem_append_left _ (List.mem_flatten.2 ⟨qs[k], List.getElem_mem hk', List.getElem_mem hi'⟩)),
      ← hqk, mul_comm]
  · intro i hi w hw
    change i < (fibreC2 F S C.atInf Bi mci pX).places.length at hi
    obtain ⟨q, hq⟩ := hinfR _ (List.getElem_mem hi)
    have hi' : i < qi.length := by omega
    have hqk := higet i hi hi'
    simp only [fi] at hqk
    rw [hq, Option.map_some, coeff_pC_zero, Option.some.injEq] at hqk
    refine ⟨q, hq, ?_⟩
    rw [Risch.GC.K.wdivFun_inr C hs hm i hi w hw]
    simp only [mD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
      Option.getD_some]
    rw [hden _ (List.mem_append_right _ (List.getElem_mem hi')), ← hqk, mul_comm]
  · exact listed_of_mem hB R hd

/-- **C4-S6 on `hermC`'s remainder** (no hypothesis on `V` left). -/
theorem resDivC_spec_hermC (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt)
    (hg : g.d ≠ 0) (hrat : resRatC C B mc (hermC C B g).r = true) :
    ∃ m s mD Bi mci, resDivC C B mc (hermC C B g).r = some (m, s, mD) ∧
      Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      s.fins = (Risch.AlgC.factorQ (hermC C B g).r.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧
      s.inf = fibreC2 F S C.atInf Bi mci pX ∧
      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →
          ∃ q : ℚ, readFinC C B (hermC C B g).r (ofK s.fins[k].places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧
      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →
          ∃ q : ℚ, readInfC C B (hermC C B g).r (ofK s.inf.places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp (hermC C B g).r.d) ∈ v.asIdeal →
          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) :=
  resDivC_spec hB hn hl _ (hermC_V hB g hg).2 (hermC_V hB g hg).1 hrat

end Risch.GC.C4
