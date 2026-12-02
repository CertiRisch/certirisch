import Risch.Const.DynSpecK
import Risch.Const.ModelK
import Risch.Run.LogStageBase
import Risch.Const.SoundK

/-!
# ADR 0039 M1: `dyn`'s log stage is total on regular log levels over `K₀`

`logStageK_dyn_ok` and `logStageK0_dyn_ok` (M1 goals; option (a), the lead, 2026-11-18), from the
`K₀` copy of today's totality chain (`DynSpecK`: dynamic evaluation never fails and its root sums
pass `rootOkC`) and the model over `K₀` (`ModelK`: the remainder is a polynomial in the model,
whose constants are `C`).
-/

namespace Risch.S2

open Risch Risch.Run Polynomial CompPoly
open Risch.S2b (rootSumsBTK)
open Risch.Exp (xI xI_R_ne xI_deg_zero)
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## The reader: `readMonicK` under a lawful `ToConst` -/

section Reader

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [ToConst K₀ K] {ι : K₀ →+* K}

/-- **With a lawful reader, `readMonicK` reads the monic part** (`readMonic_spec` over `K₀`). -/
theorem readMonicK_spec (hl : ToConstLawful K₀ K ι) (R : Poly K) (Rm : Poly K₀)
    (h : readMonicK R = some Rm) :
    CompPoly.CPolynomial.mapRingHom ι Rm = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R := by
  unfold readMonicK at h
  simp only at h
  split_ifs at h with hn
  cases h
  rw [Bool.not_eq_true, List.any_eq_false] at hn
  apply CompPoly.CPolynomial.toPoly_injective
  ext i
  rw [CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.coeff_map,
    ← CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.coeff_ofArray,
    CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, Polynomial.coeff_C_mul,
    ← CompPoly.CPolynomial.coeff_toPoly]
  by_cases hi : i < R.natDegree + 1
  · have hmem : (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀) ∈
        (List.range (R.natDegree + 1)).map fun i =>
          (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hsome : (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀).isSome := by
      have h' := hn _ hmem
      cases hc : (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀) with
      | none => rw [hc] at h'; exact absurd rfl h'
      | some _ => rfl
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
    have hent : ((((List.range (R.natDegree + 1)).map fun i =>
        (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀)).map
          fun c => c.getD 0).toArray.getD i 0) = q := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.map_some, hq]
      rfl
    rw [hent, ← hl.sound _ q hq, div_eq_inv_mul]
  · have hz : R.coeff i = 0 := by
      rw [CompPoly.CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega)
    have hent : ((((List.range (R.natDegree + 1)).map fun i =>
        (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀)).map
          fun c => c.getD 0).toArray.getD i 0) = 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_none
        (by simp only [List.length_map, List.length_range]; omega)]
      rfl
    rw [hent, map_zero, hz, mul_zero]

/-- `readMonicK` succeeds when every ratio `coeff i / lc` is a read constant. -/
theorem readMonicK_isSome_of (hl : ToConstLawful K₀ K ι) (R : Poly K)
    (h : ∀ i < R.natDegree + 1, ∃ c : K₀, R.coeff i / R.leadingCoeff = ι c) :
    (readMonicK (K₀ := K₀) R).isSome := by
  unfold readMonicK
  simp only
  rw [ite_eq_right]
  · rfl
  · rw [Bool.not_eq_true, List.any_eq_false]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c, hc⟩ := h i (List.mem_range.mp hi)
    rw [hc, hl.complete]
    simp

/-- **`readMonicK` reads every `ι`-image** (`readMonic_toK_isSome` over `K₀`). -/
theorem readMonicK_map_isSome (hl : ToConstLawful K₀ K ι) (Gq : Poly K₀) :
    (readMonicK (K₀ := K₀) (CompPoly.CPolynomial.mapRingHom ι Gq)).isSome := by
  refine readMonicK_isSome_of hl _ fun i _ => ⟨Gq.coeff i / Gq.leadingCoeff, ?_⟩
  rw [map_div₀, CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.coeff_toPoly,
    CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.leadingCoeff_toPoly,
    CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.coeff_map,
    Polynomial.leadingCoeff_map_of_injective ι.injective]

end Reader

/-! ## The squarefree part over `K₀` (`sqfreeQ_spec` over a field of characteristic `0`) -/

section Sqfree

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **`dyn`'s squarefree part** (`sqfreeQ_spec` with `ℚ ↦ K₀`). -/
theorem sqfreeK_spec (R : Poly K₀) (hR : R ≠ 0) :
    let Rq := CompPoly.CPolynomial.divR R
      (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R))
    Squarefree (CompPoly.CPolynomial.toPoly Rq) ∧ (R.leadingCoeff = 1 → Rq.leadingCoeff = 1) ∧
      (R.eval 0 ≠ 0 → Rq.eval 0 ≠ 0) ∧ Rq ∣ R ∧
      CompPoly.CPolynomial.toPoly R ∣ (CompPoly.CPolynomial.toPoly Rq) ^ R.natDegree := by
  intro Rq
  set g := CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R) with hgdef
  have hR' : R.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR
  have hgP : g.toPoly = normalize (EuclideanDomain.gcd R.toPoly (derivative R.toPoly)) := by
    rw [hgdef, CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
      CompPoly.CPolynomial.derivative_toPoly]
  have hga : Associated g.toPoly (EuclideanDomain.gcd R.toPoly (derivative R.toPoly)) := by
    rw [hgP]; exact normalize_associated _
  have hsP : Rq.toPoly = R.toPoly / g.toPoly := toPoly_divR _ _
  have hg0 : g.toPoly ≠ 0 := fun h => hR' (EuclideanDomain.gcd_eq_zero_iff.mp
    ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
  have hgR : g.toPoly ∣ R.toPoly := hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hRsg : R.toPoly = Rq.toPoly * g.toPoly := by
    rw [hsP, mul_comm, EuclideanDomain.mul_div_cancel' hg0 hgR]
  have hsq : Squarefree Rq.toPoly := hsP ▸ squarefree_div_gcd_derivative _ hR' hga
  have hs0 : Rq.toPoly ≠ 0 := hsq.ne_zero
  refine ⟨hsq, fun hm => ?_, fun h0 => ?_, ⟨g, CompPoly.CPolynomial.toPoly_injective (by
    rw [CompPoly.CPolynomial.toPoly_mul]; exact hRsg)⟩, ?_⟩
  · have hgm : g.toPoly.Monic := by
      rw [hgP]; exact Polynomial.monic_normalize (fun h => hg0 (by rw [hgP, h, normalize_zero]))
    have hRm : R.toPoly.Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hm
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]
    have := congrArg Polynomial.leadingCoeff hRsg
    rw [Polynomial.leadingCoeff_mul, hgm.leadingCoeff, mul_one, hRm.leadingCoeff] at this
    exact this.symm
  · intro hs
    apply h0
    rw [CompPoly.CPolynomial.eval_toPoly] at hs ⊢
    rw [hRsg, Polynomial.eval_mul, hs, zero_mul]
  · rw [CompPoly.CPolynomial.natDegree_toPoly]
    exact dvd_pow_natDegree_of_forall_dvd hR' hs0 fun π hπ hπd =>
      hsP ▸ dvd_div_gcd_derivative _ hR' hga hπ hπd

/-- With no explicit roots, the rest is the squarefree part itself. -/
theorem divR_linK_nil (Rq : Poly K₀) : CompPoly.CPolynomial.divR Rq (linK []) = Rq := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [toPoly_divR, show linK ([] : List K₀) = 1 from rfl, CompPoly.CPolynomial.toPoly_one,
    EuclideanDomain.div_one]

end Sqfree

/-! ## `dyn`-like producers -/

section DynLike

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- What the totality proof uses of a producer: its reader is sound along `ι` and reads every
`ι`-image, it proposes **no explicit roots**, and its squarefree part is `R / gcd(R, R′)`. `dyn`
and `dyn0` are such (`dynLike_dyn`, `dynLike_dyn0`). -/
structure DynLike (ι : K₀ →+* K) (fp : FactorProducer K₀ K) : Prop where
  sound : ReadSound ι fp
  readQ : ∀ Gq : Poly K₀, (fp.read (CompPoly.CPolynomial.mapRingHom ι Gq)).isSome
  roots : ∀ p, fp.roots p = []
  sqfree : ∀ R, fp.sqfree R = CompPoly.CPolynomial.divR R
    (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R))

/-- `dyn` over a lawful reader is `dyn`-like. -/
theorem dynLike_dyn [ToConst K₀ K] {ι : K₀ →+* K} (hl : ToConstLawful K₀ K ι) :
    DynLike ι (FactorProducer.dyn K₀ K) :=
  ⟨fun G Gm h => readMonicK_spec hl G Gm h, fun Gq => readMonicK_map_isSome hl Gq,
    fun _ => rfl, fun _ => rfl⟩

/-- `dyn0` is `dyn`-like along `id`. -/
theorem dynLike_dyn0 : DynLike (RingHom.id K₀) (FactorProducer.dyn0 K₀) :=
  @dynLike_dyn K₀ _ _ _ K₀ _ _ _ (selfConst K₀) (RingHom.id K₀) selfConst_lawful

end DynLike

/-! ## The log part of a `dyn`-like producer -/

/-- A reader that reads nothing: only to instantiate the `[ToRat K]` that today's generic stage lemmas
carry as an unused section instance (their statements and proofs never call it). -/
@[instance_reducible] def dumToRat (K : Type) : ToRat K := ⟨fun _ => none⟩

/-- The generic resultant (`Poly.resultantMN`): the `FastResultant` instance under which
`logInputsK = logInputs` (`logInputsK_eq`). -/
@[instance_reducible] def genFastRes (K : Type) [Field K] [DecidableEq K] : FastResultant K :=
  ⟨Poly.resultantMN, fun _ _ _ _ _ _ => rfl⟩

section LogPart

attribute [local instance] dumToRat genFastRes

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable {ι : K₀ →+* K} {fp : FactorProducer K₀ K}

/-- `logStageK`'s inputs are today's (`logInputsK_eq`). -/
theorem logInputsK_hermite (η₀ : K) (f : Frac K) :
    logInputsK η₀ (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1) = logInputs η₀ f :=
  logInputsK_eq η₀ _

/-- **The data of the log part** (`logPart_data` for a `dyn`-like producer), for the
derivation `tp` (`xI tp f` are the stage's inputs; the log stage's are `xI (C η₀) f`). -/
theorem logPart_dataTK (h : DynLike ι fp) (tp : Poly K) (f : Frac K) (Rm : Poly K₀)
    (hRm : fp.read (xI tp f).2.2.2 = some Rm) :
    Rm ≠ 0 ∧ Rm.leadingCoeff = 1 ∧
      (CompPoly.CPolynomial.toPoly Rm).map ι = Polynomial.C (xI tp f).2.2.2.leadingCoeff⁻¹ *
        CompPoly.CPolynomial.toPoly (xI tp f).2.2.2 ∧
      (fp.sqfree Rm).leadingCoeff = 1 ∧ Squarefree (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ∧
      (fp.sqfree Rm).eval 0 ≠ 0 ∧
      CompPoly.CPolynomial.toPoly Rm ∣ (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ^ Rm.natDegree ∧
      (1 ≤ (fp.sqfree Rm).natDegree → 1 ≤ (xI tp f).2.2.1.natDegree) := by
  set R := (xI tp f).2.2.2
  obtain ⟨hR0, hR00⟩ := xI_R_ne tp f
  have hspec := h.sound R Rm hRm
  have hRP : (CompPoly.CPolynomial.toPoly Rm).map ι =
      Polynomial.C R.leadingCoeff⁻¹ * CompPoly.CPolynomial.toPoly R := by
    rw [← CompPoly.CPolynomial.toPoly_mapRingHom, hspec, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.C_toPoly]
  have hRP0 : CompPoly.CPolynomial.toPoly R ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR0
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hRP0
  have hRmlc : Rm.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hRP
    rw [Polynomial.leadingCoeff_map_of_injective ι.injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly R, inv_mul_cancel₀ hlc,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly Rm] at this
    exact ι.injective (this.trans (map_one _).symm)
  have hRmdeg : Rm.natDegree = R.natDegree := by
    have := congrArg Polynomial.natDegree hRP
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc), ← CompPoly.CPolynomial.natDegree_toPoly,
      ← CompPoly.CPolynomial.natDegree_toPoly] at this
    exact this
  have hRm0 : Rm.eval 0 ≠ 0 := by
    intro h0
    apply hR00
    have hc := congrArg (fun p => p.coeff 0) hRP
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
    rw [CompPoly.CPolynomial.eval_toPoly, ← Polynomial.coeff_zero_eq_eval_zero] at h0 ⊢
    rw [h0, map_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (inv_ne_zero hlc)
  have hRm0' : Rm ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at hRmlc
    exact zero_ne_one hRmlc
  obtain ⟨hsq, hsqm, hsq0, ⟨c, hc⟩, hpow⟩ := sqfreeK_spec Rm hRm0'
  rw [← h.sqfree Rm] at hsq hsqm hsq0 hc hpow
  refine ⟨hRm0', hRmlc, hRP, hsqm hRmlc, hsq, hsq0 hRm0, hpow, fun h1 => ?_⟩
  by_contra hd
  have hRdeg := (xI_deg_zero tp f (by omega)).2
  have hRmP0 : (CompPoly.CPolynomial.toPoly Rm) ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff Rm).not.mpr hRm0'
  have hle1 : (fp.sqfree Rm).natDegree ≤ Rm.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly Rm]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly c, by
      rw [← CompPoly.CPolynomial.toPoly_mul, ← hc]⟩ hRmP0
  have hR0deg : R.natDegree = 0 := hRdeg
  rw [hRmdeg, hR0deg] at hle1
  omega

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem logPart_dataK (h : DynLike ι fp) (η₀ : K) (f : Frac K) (Rm : Poly K₀)
    (hRm : fp.read (logInputs η₀ f).2.2.2 = some Rm) :
    Rm ≠ 0 ∧ Rm.leadingCoeff = 1 ∧
      (CompPoly.CPolynomial.toPoly Rm).map ι = Polynomial.C (logInputs η₀ f).2.2.2.leadingCoeff⁻¹ *
        CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.2 ∧
      (fp.sqfree Rm).leadingCoeff = 1 ∧ Squarefree (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ∧
      (fp.sqfree Rm).eval 0 ≠ 0 ∧
      CompPoly.CPolynomial.toPoly Rm ∣ (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ^ Rm.natDegree ∧
      (1 ≤ (fp.sqfree Rm).natDegree → 1 ≤ (logInputs η₀ f).2.2.1.natDegree) :=
  logPart_dataTK h (CompPoly.CPolynomial.C η₀) f Rm hRm

/-- A checked factor divides `rest` (`factorsOf_dvd` over `K₀`). -/
theorem factorsOfK_dvd (rest : Poly K₀) (hm : rest.leadingCoeff = 1) (h1 : 1 ≤ rest.natDegree)
    (Rs : List (Poly K₀)) (Ri : Poly K₀) (hRi : Ri ∈ factorsOfK rest Rs) :
    CompPoly.CPolynomial.toPoly Ri ∣ CompPoly.CPolynomial.toPoly rest := by
  obtain ⟨-, hprod⟩ := factorsOf_specK rest hm h1 Rs
  obtain ⟨c, hc⟩ := List.dvd_prod hRi
  rw [hprod] at hc
  exact ⟨CompPoly.CPolynomial.toPoly c, by rw [← CompPoly.CPolynomial.toPoly_mul, ← hc]⟩

/-- The log part of a `dyn`-like producer after its read: no logs, and no root sums for a constant
squarefree part, else the leaves of the factor loop on it. -/
theorem logPartBodyBK_eq (h : DynLike ι fp) (η₀ : K) (a B d : Poly K) (Rm : Poly K₀) :
    logPartBodyBK ι fp η₀ a B d Rm =
      if (fp.sqfree Rm).natDegree = 0 then some ([], []) else
      ((factorsOfK (fp.sqfree Rm) (fp.factors (fp.sqfree Rm))).mapM
        fun Ri => rootSumsBK ι fp η₀ a B d Ri.natDegree Ri).map fun rss => ([], rss.flatten) := by
  simp only [logPartBodyBK, h.roots, List.map_nil, divR_linK_nil]

/-- **The log part succeeds** once the residue test passed (`logPartB_isSome_gen` for a `dyn`-like
producer). -/
theorem logPartBK_isSomeK (h : DynLike ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    (η₀ : K) (f : Frac K) :
    (0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true) →
      (logPartBK ι fp η₀ (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2).isSome := by
  intro hres
  obtain ⟨hR0, -⟩ := logInputs_R_ne η₀ f
  have hmc : monicConstB (logInputs η₀ f).2.2.2 = true := by
    by_cases hd : 0 < (logInputs η₀ f).2.2.1.natDegree
    · exact hres hd
    · obtain ⟨h0, hdeg⟩ := rtResultantM_deg_zero η₀ f (by omega)
      exact monicConstB_of_natDegree_eq_zero _ h0 hdeg
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp (hreadM _ hR0 hmc)
  obtain ⟨-, -, -, hrm, hrsq, hr0, -, hdeg⟩ := logPart_dataK h η₀ f Rm hRm
  unfold logPartBK
  rw [hRm, Option.bind_some, logPartBodyBK_eq h]
  split_ifs with hrest
  · rfl
  rw [Option.isSome_map]
  have h1 : 1 ≤ (fp.sqfree Rm).natDegree := by omega
  obtain ⟨ha, hB⟩ := logInputs_deg_lt η₀ f (hdeg h1)
  refine List.mapM_isSome_of_forall _ _ fun Ri hRi => ?_
  obtain ⟨hall, -⟩ := factorsOf_specK _ hrm h1 (fp.factors (fp.sqfree Rm))
  obtain ⟨hRim, hRi1⟩ := hall Ri hRi
  exact rootSumsB_isSome_genK hrat h.readQ h.sound η₀ _ _ _ (logInputs_den_monic η₀ f) (hdeg h1)
    ha hB Ri hRim hRi1 (hrsq.squarefree_of_dvd (factorsOfK_dvd _ hrm h1 _ Ri hRi)) _ le_rfl

/-- **The log part's root sums pass `rootOkC`** (`logPartB_roots_ok` for a `dyn`-like producer). -/
theorem logPartBK_roots_okK (h : DynLike ι fp) (η₀ : K) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hp : logPartBK ι fp η₀ (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    logs = [] ∧ ∀ r ∈ roots, rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true := by
  unfold logPartBK at hp
  cases hRm : fp.read (logInputs η₀ f).2.2.2 with
  | none => rw [hRm] at hp; cases hp
  | some Rm =>
    rw [hRm, Option.bind_some, logPartBodyBK_eq h] at hp
    obtain ⟨-, -, -, hrm, hrsq, hr0, -, hdeg⟩ := logPart_dataK h η₀ f Rm hRm
    split_ifs at hp with hrest
    · cases hp; exact ⟨rfl, fun r hr => by cases hr⟩
    · obtain ⟨rss, hmap, hpair⟩ := Option.map_eq_some_iff.mp hp
      cases hpair
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp hr
      obtain ⟨Ri, hRi, hRil⟩ := List.mem_of_mapM_eq_some _ _ rss hmap l hl
      have h1 : 1 ≤ (fp.sqfree Rm).natDegree := by omega
      obtain ⟨hall, -⟩ := factorsOf_specK _ hrm h1 (fp.factors (fp.sqfree Rm))
      obtain ⟨hRim, hRi1⟩ := hall Ri hRi
      have hdvd := factorsOfK_dvd _ hrm h1 _ Ri hRi
      have hRi0 : Ri.eval 0 ≠ 0 := fun h0 => hr0 (by
        obtain ⟨c, hc⟩ := hdvd
        rw [CompPoly.CPolynomial.eval_toPoly] at h0 ⊢
        rw [hc, Polynomial.eval_mul, h0, zero_mul])
      exact rootSumsB_rootOkK η₀ _ _ _ (logInputs_den_monic η₀ f) (hdeg h1) _ Ri hRim hRi1 hRi0
        (hrsq.squarefree_of_dvd hdvd) l hRil r hrl

end LogPart

/-! ## The remainder is a polynomial in the model (`logRem_mem_range_gen` over `K₀`) -/

section RootsK

variable {K₀ : Type} [Field K₀] [CharZero K₀] {E : Type*} [Field E] [CharZero E] [DecidableEq E]
  {M : Type*} [AddCommMonoid M]

/-- **A sum over the roots of a squarefree product splits over the factors** (`sum_roots_prod`
with `algebraMap ℚ E ↦ κ`). -/
theorem sum_roots_prodK (κ : K₀ →+* E) (F : E → M) :
    ∀ Ps : List K₀[X], Squarefree Ps.prod →
      ∑ γ ∈ (Ps.prod.map κ).roots.toFinset, F γ =
        (Ps.map fun P => ∑ γ ∈ (P.map κ).roots.toFinset, F γ).sum
  | [], _ => by simp
  | P :: Ps, hsq => by
    rw [List.prod_cons] at hsq
    have hP0 : P ≠ 0 := fun h => hsq.ne_zero (by rw [h, zero_mul])
    have hQ0 : Ps.prod ≠ 0 := fun h => hsq.ne_zero (by rw [h, mul_zero])
    have hsqE : Squarefree ((P * Ps.prod).map κ) :=
      (PerfectField.separable_iff_squarefree.mpr hsq).map.squarefree
    have hPE : P.map κ ≠ 0 := Polynomial.map_ne_zero hP0
    have hQE : Ps.prod.map κ ≠ 0 := Polynomial.map_ne_zero hQ0
    rw [List.prod_cons, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hPE hQE),
      Multiset.toFinset_add, Finset.sum_union, List.map_cons, List.sum_cons,
      sum_roots_prodK κ F Ps (hsq.squarefree_of_dvd (dvd_mul_left _ _))]
    rw [Finset.disjoint_left]
    intro γ hγP hγQ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPE] at hγP
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQE] at hγQ
    rw [Polynomial.map_mul] at hsqE
    have h := hsqE (X - Polynomial.C γ) (mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr hγP)
      (Polynomial.dvd_iff_isRoot.mpr hγQ))
    exact Polynomial.not_isUnit_X_sub_C γ h

end RootsK

/-- `toPoly` of a list product (over `K₀`). -/
theorem toPoly_list_prodK {K₀ : Type} [Field K₀] [DecidableEq K₀] (l : List (Poly K₀)) :
    CompPoly.CPolynomial.toPoly l.prod = (l.map CompPoly.CPolynomial.toPoly).prod := by
  induction l with
  | nil => simp [CompPoly.CPolynomial.toPoly_one]
  | cons a l ih =>
    rw [List.prod_cons, CompPoly.CPolynomial.toPoly_mul, ih, List.map_cons, List.prod_cons]

section RemPoly

attribute [local instance] dumToRat genFastRes

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable {ι : K₀ →+* K} {fp : FactorProducer K₀ K}
variable {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **The leaves of the factor loop** multiply to the product of the factors, and each comes from a
successful `rootSumsBK` (`mapM_rootSumsB_spec` over `K₀`). -/
theorem mapM_rootSumsBT_specK (tp : Poly K) (a B d : Poly K) (Fs : List (Poly K₀))
    (rss : List (List (RootSumC K₀ (Frac K)))) (hm : ∀ Ri ∈ Fs, Ri.leadingCoeff = 1)
    (h : Fs.mapM (fun Ri => rootSumsBTK ι fp tp a B d Ri.natDegree Ri) = some rss) :
    (rss.flatten.map (·.R)).prod = Fs.prod ∧
      ∀ r ∈ rss.flatten, ∃ fuel R rs, rootSumsBTK ι fp tp a B d fuel R = some rs ∧ r ∈ rs := by
  have h2 := List.forall₂_of_mapM_eq_some _ Fs rss h
  clear h
  induction h2 with
  | nil => simp
  | @cons Ri rs Fs rss hRi _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun R hR => hm R (List.mem_cons_of_mem _ hR))
    obtain ⟨p, -⟩ := rootSumsBT_prodK tp a B d _ Ri (hm Ri List.mem_cons_self) rs hRi
    refine ⟨by rw [List.flatten_cons, List.map_append, List.prod_append, ih1, p, List.prod_cons],
      fun r hr => ?_⟩
    rw [List.flatten_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨_, _, _, hRi, hr⟩
    · exact ih2 r hr

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem mapM_rootSumsB_specK (η₀ : K) (a B d : Poly K) (Fs : List (Poly K₀))
    (rss : List (List (RootSumC K₀ (Frac K)))) (hm : ∀ Ri ∈ Fs, Ri.leadingCoeff = 1)
    (h : Fs.mapM (fun Ri => rootSumsBK ι fp η₀ a B d Ri.natDegree Ri) = some rss) :
    (rss.flatten.map (·.R)).prod = Fs.prod ∧
      ∀ r ∈ rss.flatten, ∃ fuel R rs, rootSumsBK ι fp η₀ a B d fuel R = some rs ∧ r ∈ rs := by
  rw [Risch.S2b.rootSumsBK_eq_T'] at h
  rw [Risch.S2b.rootSumsBK_eq_T']
  exact mapM_rootSumsBT_specK (CompPoly.CPolynomial.C η₀) a B d Fs rss hm h

/-- The constants map `K₀ → Constants k` through `φ ∘ ι`. -/
def constMapK (φ : K →+* k) (ι : K₀ →+* K) (hιc : ∀ c, (φ (ι c))′ = 0) : K₀ →+* Constants k :=
  (φ.comp ι).codRestrict (Constants k) fun c => mem_constants_iff.mpr (hιc c)

theorem constMapK_val (φ : K →+* k) (ι : K₀ →+* K) (hιc : ∀ c, (φ (ι c))′ = 0) :
    (Constants k).subtype.comp (constMapK φ ι hιc) = φ.comp ι :=
  RingHom.ext fun _ => rfl

/-- **A leaf's contribution** in the model is the sum of the Rothstein–Trager terms over the roots
of its modulus in the constants (`psiF_contribG_leaf` over `K₀`, through `contribK_sound`). -/
theorem psiF_contribTK_leaf (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (hιc : ∀ c, (φ (ι c))′ = 0)
    (tp : Poly K) (a B d : Poly K) (hB : pm φ B = (𝒟 (pm φ tp)) (pm φ d))
    (fuel : ℕ) (R : Poly K₀) (rs : List (RootSumC K₀ (Frac K)))
    (h : rootSumsBTK ι fp tp a B d fuel R = some rs) (r : RootSumC K₀ (Frac K)) (hr : r ∈ rs)
    (hok : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    psiF φ (contribK ((Frac.C : K →+* Frac K).comp ι) r) =
      ∑ γ ∈ ((CompPoly.CPolynomial.toPoly r.R).map (constMapK φ ι hιc)).roots.toFinset,
        rtTerm (pm φ tp) (pm φ a) (pm φ d) (γ : k) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp))⟩
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have : IsAlgClosed (Constants k) := hC
  have hψ : ∀ x : Frac K, psiF φ (x′) = (psiF φ x)′ := fun x => Risch.Exp.psiF_derivT φ hD tp x
  have hconst : ∀ c : Constants k, (algebraMap (Constants k) (RatFunc k) c)′ = 0 := fun c => by
    change monomialDerivation _ (algebraMap k (RatFunc k) (c : k)) = 0
    rw [monomialDerivation_algebraMap, mem_constants_iff.mp c.2, map_zero]
  have hcomp : ∀ c, psiF φ (((Frac.C : K →+* Frac K).comp ι) c) =
      algebraMap (Constants k) (RatFunc k) (constMapK φ ι hιc c) := fun c =>
    (psiF_C φ (ι c)).trans rfl
  rw [contribK_sound _ (constMapK φ ι hιc) (psiF φ) hψ hcomp hconst r hok]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hα : ((CompPoly.CPolynomial.toPoly r.R).map (φ.comp ι)).IsRoot (γ : k) := by
    have h1 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hγ)).2
    have h2 := h1.map (f := (Constants k).subtype)
    rwa [Polynomial.map_map, constMapK_val] at h2
  obtain ⟨G, hGm, hGd, hGa, hGu, hev⟩ := rootSumsBT_root_gcdK φ tp a B d fuel R rs h r hr (γ : k) hα
  rw [hB] at hGa hGu
  have hGN := eq_normalize_gcd hGm hGd hGa hGu
  change RatFunc.C (γ : k) * Differential.logDeriv
    (((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) (γ : k))) = _
  rw [hev, Differential.logDeriv, hGN, rtTerm]
  rfl

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem psiF_contribK_leaf (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (hιc : ∀ c, (φ (ι c))′ = 0)
    (η₀ : K) (a B d : Poly K) (hB : pm φ B = (𝒟 (Polynomial.C (φ η₀))) (pm φ d))
    (fuel : ℕ) (R : Poly K₀) (rs : List (RootSumC K₀ (Frac K)))
    (h : rootSumsBK ι fp η₀ a B d fuel R = some rs) (r : RootSumC K₀ (Frac K)) (hr : r ∈ rs)
    (hok : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    psiF φ (contribK ((Frac.C : K →+* Frac K).comp ι) r) =
      ∑ γ ∈ ((CompPoly.CPolynomial.toPoly r.R).map (constMapK φ ι hιc)).roots.toFinset,
        rtTerm (Polynomial.C (φ η₀)) (pm φ a) (pm φ d) (γ : k) := by
  rw [Risch.S2b.rootSumsBK_eq_T] at h
  have := psiF_contribTK_leaf φ hD hC hιc (CompPoly.CPolynomial.C η₀) a B d (by rw [pm_C]; exact hB)
    fuel R rs h r hr hok
  rwa [pm_C] at this

/-- The root sums of a successful log part of a `dyn`-like producer: none for a constant squarefree
part, else the leaves of the factor loop on it. -/
theorem logPartBK_shape (h : DynLike ι fp) (η₀ : K) (a B d R : Poly K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hp : logPartBK ι fp η₀ a B d R = some (logs, roots)) (Rm : Poly K₀)
    (hRm : fp.read R = some Rm) :
    ((fp.sqfree Rm).natDegree = 0 ∧ roots = []) ∨
      (fp.sqfree Rm).natDegree ≠ 0 ∧ ∃ rss, (factorsOfK (fp.sqfree Rm)
        (fp.factors (fp.sqfree Rm))).mapM (fun Ri => rootSumsBK ι fp η₀ a B d Ri.natDegree Ri) =
          some rss ∧ roots = rss.flatten := by
  unfold logPartBK at hp
  rw [hRm, Option.bind_some, logPartBodyBK_eq h] at hp
  split_ifs at hp with h0
  · cases hp; exact Or.inl ⟨h0, rfl⟩
  · obtain ⟨rss, hrss, hr⟩ := Option.map_eq_some_iff.mp hp
    cases hr
    exact Or.inr ⟨h0, rss, hrss, rfl⟩

/-- **M-3 (a) over `K₀`, generic model**: for a `dyn`-like producer and a differential embedding
`φ` into a field `k` with algebraically closed constants, `φ ∘ ι` landing in the constants and no
new constants in `k(t)`, the remainder after the log part is a polynomial. -/
theorem remK_mem_range_gen (h : DynLike ι fp) (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′)
    (hC : ConstantsAlgClosed k) (hιc : ∀ c, (φ (ι c))′ = 0) (η₀ : K)
    (hnc : ModelNoNewConstants (Polynomial.C (φ η₀))) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hmon : 0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true)
    (hp : logPartBK ι fp η₀ (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    psiF φ (remK ι η₀ f (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1).1) logs
      roots) ∈ (algebraMap k[X] (RatFunc k)).range := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have : IsAlgClosed (Constants k) := hC
  obtain ⟨hlogs, hroots⟩ := logPartBK_roots_okK h η₀ f logs roots hp
  subst hlogs
  have hRm' : (fp.read (logInputs η₀ f).2.2.2).isSome := by
    unfold logPartBK at hp
    cases hr : fp.read (logInputs η₀ f).2.2.2 with
    | none => rw [hr] at hp; cases hp
    | some _ => rfl
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp hRm'
  obtain ⟨-, -, hRP, hrm, hRqsq, -, hRmdvd, -⟩ := logPart_dataK h η₀ f Rm hRm
  obtain ⟨hR0, -⟩ := logInputs_R_ne η₀ f
  set η : Poly K := CompPoly.CPolynomial.C η₀ with hη
  have hpmη : pm φ η = Polynomial.C (φ η₀) := pm_C φ η₀
  obtain ⟨hf, -, hred⟩ := hermiteReduceM_map φ hD η f.1
  obtain ⟨hh, hdn, -, -⟩ := residueInputsX_spec φ hD η f.1
  rw [hpmη, RatFunc.algebraMap_C] at hf
  rw [hpmη] at hdn hred
  replace hdn : IsNormalPoly (Polynomial.C (φ η₀)) (pm φ (logInputs η₀ f).2.2.1) := hdn
  replace hh : rm φ (RatFn.hermiteReduceM η f.1).2.1 =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM η f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).2.2.1) := hh
  have hB : pm φ (logInputs η₀ f).2.1 =
      (𝒟 (Polynomial.C (φ η₀))) (pm φ (logInputs η₀ f).2.2.1) := by
    rw [← hpmη]; exact pm_polyDM φ hD η _
  have hRqP0 : CompPoly.CPolynomial.toPoly (fp.sqfree Rm) ≠ 0 := hRqsq.ne_zero
  set κc := constMapK φ ι hιc with hκcdef
  -- the model's sums
  set F : k → RatFunc k := rtTerm (Polynomial.C (φ η₀)) (pm φ (logInputs η₀ f).1)
    (pm φ (logInputs η₀ f).2.2.1) with hF
  set rootsC : K₀[X] → Finset (Constants k) := fun P => (P.map κc).roots.toFinset with hrootsC
  have eroots : (roots.map fun r => psiF φ (contribK ((Frac.C : K →+* Frac K).comp ι) r)).sum =
        (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum ∧
      (roots.map fun r => CompPoly.CPolynomial.toPoly r.R).prod =
        CompPoly.CPolynomial.toPoly (fp.sqfree Rm) := by
    rcases logPartBK_shape h η₀ _ _ _ _ [] roots hp Rm hRm with ⟨h0, rfl⟩ | ⟨h0, rss, hrss, rfl⟩
    · refine ⟨rfl, ?_⟩
      have hm : (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)).Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hrm
      exact (Polynomial.eq_one_of_monic_natDegree_zero hm
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h0)).symm
    · obtain ⟨hFm, hFprod⟩ := factorsOf_specK (fp.sqfree Rm) hrm
        (Nat.one_le_iff_ne_zero.mpr h0) (fp.factors (fp.sqfree Rm))
      obtain ⟨hp', hl⟩ := mapM_rootSumsB_specK η₀ _ _ _ _ rss (fun Ri hRi => (hFm Ri hRi).1) hrss
      refine ⟨?_, ?_⟩
      · congr 1
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨fuel, R', rs, hrs, hrr⟩ := hl r hr
        exact psiF_contribK_leaf φ hD hC hιc η₀ _ _ _ hB fuel R' rs hrs r hrr (hroots r hr)
      · have := congrArg CompPoly.CPolynomial.toPoly (hp'.trans hFprod)
        rw [toPoly_list_prodK, List.map_map] at this
        exact this
  -- the covering set
  set S : Finset k := (rootsC (CompPoly.CPolynomial.toPoly (fp.sqfree Rm))).image Subtype.val
    with hS
  have hsplit : ∑ c ∈ S, F c =
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum := by
    rw [hS, Finset.sum_image (fun x _ y _ hxy => Subtype.val_injective hxy)]
    have := sum_roots_prodK κc (fun γ => F (γ : k)) _ (eroots.2 ▸ hRqsq)
    rw [eroots.2] at this
    simp only [hrootsC]
    rw [this, List.map_map]
    rfl
  -- every pole's residue is in `S`
  have hcov : ∀ q : k[X], Irreducible q → q ∣ pm φ (logInputs η₀ f).2.2.1 →
      ∃ c ∈ S, q ∣ pm φ (logInputs η₀ f).1 -
        Polynomial.C c * (𝒟 (Polynomial.C (φ η₀))) (pm φ (logInputs η₀ f).2.2.1) := by
    intro q hq hqd
    have hdpos : 0 < (logInputs η₀ f).2.2.1.natDegree := by
      by_contra h0
      have hm : (pm φ (logInputs η₀ f).2.2.1).Monic := by
        rw [Polynomial.Monic, leadingCoeff_pm, logInputs_den_monic, map_one]
      have h1 := Polynomial.eq_one_of_monic_natDegree_zero hm (by rw [natDegree_pm]; omega)
      rw [h1] at hqd
      exact hq.not_isUnit (isUnit_of_dvd_one hqd)
    have hmc := (monicConstB_iff _).mp (hmon hdpos)
    set M := monoRTResultant (Polynomial.C (φ η₀)) (pm φ (logInputs η₀ f).1)
      (pm φ (logInputs η₀ f).2.2.1) with hMdef
    have hM : pm φ (logInputs η₀ f).2.2.2 = M := by
      rw [pm, (logInputs_res η₀ f).1, monoRTResultant_map φ φ.injective hD, Polynomial.map_C]
      rfl
    have hMc : MonicConstCoeffs M := by
      rw [← hM]; exact (monicConstCoeffs_map_iff φ φ.injective hD _).mpr hmc
    have hM0 : M ≠ 0 := by
      rw [← hM, Ne, pm_eq_zero_iff]; exact hR0
    obtain ⟨QC, -, hQC⟩ := exists_monic_lift hMc hM0
    obtain ⟨c, hc, hcq⟩ := exists_root_dvd (η := Polynomial.C (φ η₀))
      (a := pm φ (logInputs η₀ f).1) (d := pm φ (logInputs η₀ f).2.2.1) hC hdn hM0 hQC hq hqd
    refine ⟨(c : k), Finset.mem_image.mpr ⟨c, ?_, rfl⟩, hcq⟩
    have hQ : QC = (CompPoly.CPolynomial.toPoly Rm).map κc := by
      apply Polynomial.map_injective (Constants k).subtype Subtype.val_injective
      rw [← hQC, Polynomial.map_map, constMapK_val, ← Polynomial.map_map, hRP,
        Polynomial.map_mul, Polynomial.map_C, ← hM, pm,
        Polynomial.leadingCoeff_map_of_injective φ.injective,
        ← CompPoly.CPolynomial.leadingCoeff_toPoly, map_inv₀ φ]
    have hcR : ((CompPoly.CPolynomial.toPoly Rm).map κc).IsRoot c :=
      (Polynomial.mem_roots'.mp (hQ ▸ hc)).2
    have hRqc : ((CompPoly.CPolynomial.toPoly (fp.sqfree Rm)).map κc).IsRoot c := by
      obtain ⟨w, hw⟩ := hRmdvd
      have h1 : (((CompPoly.CPolynomial.toPoly (fp.sqfree Rm)).map κc) ^ Rm.natDegree).IsRoot c := by
        rw [← Polynomial.map_pow, hw, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul,
          hcR.eq_zero, zero_mul]
      by_contra hne
      exact pow_ne_zero _ hne (by rw [Polynomial.IsRoot, Polynomial.eval_pow] at h1; exact h1)
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.map_ne_zero hRqP0)).mpr hRqc)
  -- assemble
  have hRT := rothsteinTrager_sum_normalize (Polynomial.C (φ η₀)) hdn S hcov
  have hr := reduced_mem_range (φ η₀) hnc _ hred
  have e0 : psiF φ (remK ι η₀ f (Frac.mk (RatFn.hermiteReduceM η f.1).1) [] roots) = psiF φ f -
      monomialDerivation (RatFunc.C (φ η₀)) (rm φ (RatFn.hermiteReduceM η f.1).1) -
      (roots.map fun r => psiF φ (contribK ((Frac.C : K →+* Frac K).comp ι) r)).sum := by
    unfold remK
    simp only [map_sub, map_list_sum, List.map_map, List.map_nil, List.sum_nil, sub_zero]
    rw [psiF_deriv φ hD η₀, psiF_mk]
    rfl
  rw [e0, eroots.1, psiF_apply, hf, hh]
  have key : monomialDerivation (RatFunc.C (φ η₀)) (rm φ (RatFn.hermiteReduceM η f.1).1) +
      (algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM η f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).2.2.1)) +
      rm φ (RatFn.hermiteReduceM η f.1).2.2 -
      monomialDerivation (RatFunc.C (φ η₀)) (rm φ (RatFn.hermiteReduceM η f.1).1) -
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM η f.1).2.1).1) +
        rm φ (RatFn.hermiteReduceM η f.1).2.2 +
        (algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).2.2.1) - ∑ c ∈ S, F c) := by
    rw [hsplit]; ring
  rw [key]
  exact add_mem (add_mem ⟨_, rfl⟩ hr) hRT

end RemPoly


/-! ## The stage is total (generic form), and the two M1 goals -/

section Stage

attribute [local instance] dumToRat genFastRes

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable {ι : K₀ →+* K} {fp : FactorProducer K₀ K}

/-- The fast path answers only an `ok` that passed the run's check. -/
theorem logStageFastK_some (η₀ : K) (f : Frac K) (I : Poly K × Poly K × Poly K × Poly K)
    (v₀ : Frac K) (r : LogResC K₀ K) (hF : logStageFastK ι fp η₀ f I v₀ = some r) :
    ∃ logs roots p, logPartFK ι fp η₀ I.1 I.2.1 I.2.2.1 I.2.2.2 = some (logs, roots) ∧
      checkOkK ι η₀ f v₀ logs roots = some p ∧ r = .ok v₀ logs roots := by
  unfold logStageFastK at hF
  split at hF
  · cases hF
  · rename_i logs roots hL
    split at hF
    · cases hF
    · rename_i p hp
      cases hF
      exact ⟨logs, roots, p, hL, hp, rfl⟩

/-- A `dyn`-like producer's fast log part has no logs. -/
theorem logPartFK_logs_nil (h : DynLike ι fp) (η₀ : K) (a B d R : Poly K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hL : logPartFK ι fp η₀ a B d R = some (logs, roots)) : logs = [] := by
  unfold logPartFK at hL
  cases hr : fp.read R with
  | none => rw [hr] at hL; cases hL
  | some Rm =>
    rw [hr, Option.bind_some] at hL
    simp only [logPartBodyFK, h.roots, List.map_nil, divR_linK_nil] at hL
    split_ifs at hL
    · cases hL; rfl
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hL
      cases he; rfl

/-- **The stage is total (generic form):** for a `dyn`-like producer whose divisor and reader
conditions hold, and a differential embedding into a model with algebraically closed constants,
`φ ∘ ι` constant, and no new constants in the step, `logStageK` answers `no`, or an `ok` that passes
the run's check, with no logs. -/
theorem logStageK_ok_gen (h : DynLike ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]
    (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (hιc : ∀ c, (φ (ι c))′ = 0) (η₀ : K) (hnc : ModelNoNewConstants (Polynomial.C (φ η₀)))
    (f : Frac K) :
    logStageK ι fp η₀ f = .no ∨
      ∃ v₀ logs roots p, logStageK ι fp η₀ f = .ok v₀ logs roots ∧
        checkOkK ι η₀ f v₀ logs roots = some p ∧ logs = [] := by
  unfold logStageK
  simp only
  rw [logInputsK_hermite]
  split_ifs with hres
  · exact Or.inl rfl
  right
  have hmon : 0 < (logInputs η₀ f).2.2.1.natDegree →
      monicConstB (logInputs η₀ f).2.2.2 = true := fun hd => by
    by_contra hm
    exact hres ⟨hd, by simpa using hm⟩
  split
  · rename_i r hF
    obtain ⟨logs, roots, p, hL, hp, rfl⟩ := logStageFastK_some η₀ f _ _ r hF
    exact ⟨_, logs, roots, p, rfl, hp, logPartFK_logs_nil h η₀ _ _ _ _ logs roots hL⟩
  unfold logStageTailK
  obtain ⟨⟨logs, roots⟩, hp⟩ :=
    Option.isSome_iff_exists.mp (logPartBK_isSomeK h hrat hreadM η₀ f hmon)
  rw [hp]
  simp only
  obtain ⟨hlogs, hok⟩ := logPartBK_roots_okK h η₀ f logs roots hp
  have hrem := remK_mem_range_gen h φ hD hC hιc η₀ hnc f logs roots hmon hp
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp (ippEntryX_isSome φ _ hrem)
  have hchk : checkOkK ι η₀ f (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1).1)
      logs roots = some p := by
    unfold checkOkK
    rw [ite_eq_left (by simpa [List.all_eq_true] using hok)]
    exact hp'
  rw [hchk]
  exact ⟨_, logs, roots, p, rfl, hchk, hlogs⟩

end Stage

section Goals

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

set_option linter.unusedVariables false in
/-- **(proved, M1; was a goal) `dyn`'s stage never errs** on a regular log level over `K₀`, its `ok`
passes the run's check, and its logs have nonzero coefficients and arguments (there are none:
`dyn` proposes no explicit roots). The model is `MO C n` over `C = AlgebraicClosure K₀`
(`ModelK`). -/
theorem logStageK_dyn_ok (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f = .no ∨
      ∃ v₀ logs roots p, logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f =
        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  have hregT := hreg.of_snoc
  let C := AlgebraicClosure K₀
  let κ : K₀ →+* C := algebraMap K₀ C
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreadM : ∀ R : Poly (LvlK K₀ n), R ≠ 0 → monicConstB R = true →
      ((FactorProducer.dyn K₀ (LvlK K₀ n)).read R).isSome := fun R _ hm => by
    unfold monicConstB at hm
    rw [List.all_eq_true] at hm
    exact readMonicK_isSome_of (hlaw n) R fun i hi =>
      hregT _ (of_decide_eq_true (hm i (List.mem_range.mpr hi)))
  have hιc : ∀ c, (embK C κ n (LvlK.cst n c))′ = 0 := fun c => by
    rw [embK_cst]
    exact MDK_algC C κ T (κ c)
  rcases logStageK_ok_gen (dynLike_dyn (hlaw n)) (monic_dvd_cst n) hreadM (embK C κ n)
      (fun a => embK_D C κ T a) (constantsAlgClosed_MOK C κ hregT) hιc (T.D u / u)
      (MOK_log_noNewConstants C κ hreg) f with h | ⟨v₀, logs, roots, p, h1, h2, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨v₀, [], roots, p, h1, h2, fun cu hcu => by cases hcu⟩

/-- **(proved, M1; was a goal) the base counterpart:** `dyn0`'s base stage (`Dx = 1`, `D = 0` on
`K₀`) never answers `no` or errs, its `ok` passes the run's check, and its logs are nonzero (there
are none). The model is `C(x)`, `C = AlgebraicClosure K₀` with the zero derivation. -/
theorem logStageK0_dyn_ok (f : Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧
      checkOkK (RingHom.id K₀) 1 f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  classical
  let _ : Differential K₀ := ⟨0⟩
  have hmcAll : ∀ R : Poly K₀, monicConstB R = true := fun R =>
    (monicConstB_iff R).mpr fun i => Derivation.zero_apply _
  have hid : ∀ G : Poly K₀, CompPoly.CPolynomial.mapRingHom (RingHom.id K₀) G = G := fun G =>
    CompPoly.CPolynomial.toPoly_injective (by
      rw [CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_id])
  have hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K₀, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom (RingHom.id K₀) R →
        ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom (RingHom.id K₀) Gq :=
    fun _ _ G _ _ => ⟨G, (hid G).symm⟩
  have hreadM : ∀ R : Poly K₀, R ≠ 0 → monicConstB R = true →
      ((FactorProducer.dyn0 K₀).read R).isSome := fun R _ _ =>
    @readMonicK_isSome_of K₀ _ _ K₀ _ _ (selfConst K₀) (RingHom.id K₀) selfConst_lawful R
      fun i _ => ⟨_, rfl⟩
  let C := AlgebraicClosure K₀
  let _ : Differential C := ⟨0⟩
  have hD : ∀ x : K₀, algebraMap K₀ C x′ = (algebraMap K₀ C x)′ := fun x => by
    change algebraMap K₀ C ((0 : Derivation ℤ K₀ K₀) x) = (0 : Derivation ℤ C C) _
    rw [Derivation.zero_apply, Derivation.zero_apply, map_zero]
  have hιc : ∀ c : K₀, (algebraMap K₀ C (RingHom.id K₀ c))′ = 0 := fun _ =>
    Derivation.zero_apply (R := ℤ) _
  have hnc : ModelNoNewConstants (Polynomial.C (algebraMap K₀ C 1)) := by
    rw [map_one]
    exact modelNoNewConstants_of_primitive (K := C) (a := 1) fun v hv =>
      one_ne_zero (hv.symm.trans (Derivation.zero_apply (R := ℤ) v))
  rcases logStageK_ok_gen dynLike_dyn0 hrat hreadM (algebraMap K₀ C) hD (constantsAlgClosed_zero C)
      hιc (1 : K₀) hnc f with h | ⟨v₀, logs, roots, p, h1, h2, rfl⟩
  · exfalso
    revert h
    unfold logStageK
    simp only [hmcAll, Bool.true_eq_false, and_false, ↓reduceIte]
    split
    · rename_i r hF
      obtain ⟨_, _, _, -, -, rfl⟩ := logStageFastK_some (ι := RingHom.id K₀)
        (fp := FactorProducer.dyn0 K₀) _ _ _ _ r hF
      exact fun h => by cases h
    · unfold logStageTailK
      split
      · exact fun h => by cases h
      · split <;> exact fun h => by cases h
  · exact ⟨v₀, [], roots, p, h1, h2, fun cu hcu => by cases hcu⟩

end Goals

end Risch.S2
