import Risch.GK.C6c.SemEmbK
import Risch.GK.C6c.SemHolds
import Risch.GK.C6c.RBKExits
import Risch.GK.C6c5.RBK1
import Risch.GK.M2.RB.EmbK

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the `integral` answers of the root-block branch hold

Ported from `Risch/GC/C6c/SoundRun.lean` (`eval_aeltOfK_yval`, `blockK_ne`, `suppFacts_resDivCK`, `rbAt_entry`, the
root-block part of `integrateMC0_holds`) and `Risch/AlgC/M2/RB/EvalBridge.lean` (`kx_nfRow`), over `K` with decisions
(5)–(7) (§28.53): a factor's residue field is `Kᵢ = NF (presField w)`, the curve over it `CM.mapC ι inp.C`
(`ι = presHom`), the realization read through `embRKK` at `τ = embP` (a root `ρ` of `Rᵢ`), and the divisors indexed by
`crdIdx k j` (`deg Rᵢ · d` of them). Internal, unsigned.

* `cvalK_nfToPQ`, `kx_nfRowK`, `eval_aeltOfKK`: an `AEltK` read back from `Kᵢ` evaluates at `ρ` through `embRKK`;
* `blockKK_ne`: a `prinOfC` answer over `Kᵢ` gives a log argument nonzero at every root, with a nonzero denominator;
* `resDivCK_length`: `resDivCK` returns `deg Rᵢ · d` divisors;
* `rbAt_entryK`: in the final branch, every coordinate's log argument meets the block conditions;
* **`rbBranchC0K_holds_integral`**: an `integral` answer of `rbBranchC0K` holds in every realization.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

attribute [local instance] instInhabitedAEltK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

local instance instFactMonicRBH (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-! ## Evaluating an answer read back from `Kᵢ` -/

section Eval

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
variable (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (ρ : Ck)
  (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0)

/-- `τ_ρ` extends `algebraMap K Ck` along `presHom`. -/
lemma embP_presHom (k : K) : Risch.GK.M2.embP π w h ρ hρ (Risch.GK.M2.presHom π w h k) = algebraMap K Ck k := by
  rw [Risch.GK.M2.presHom_apply]; exact Risch.GK.M2.embP_ι π w h ρ hρ k

lemma cvalK_nfToPQ (a : NF (presField w)) :
    cvalK ρ (Risch.GK.M2.nfToPQ (K := K) π.natDegree w a) = Risch.GK.M2.embP π w h ρ hρ a := by
  have := Risch.GK.M4.P6.eval₂_backPoly π w h (Risch.GK.M2.embP π w h ρ hρ) (algebraMap K Ck)
    (Risch.GK.M2.embP_ι π w h ρ hρ) a
  rw [Risch.GK.M2.embP_θ] at this
  exact this

lemma kx_nfRowK (c : Poly (NF (presField w))) :
    R.kx ρ (Risch.GK.M2.nfRow π.natDegree w c) =
      (tp c).eval₂ ((algebraMap Ck L).comp (Risch.GK.M2.embP π w h ρ hρ)) R.x := by
  rw [AlgRealK.kx, Risch.GK.M2.nfRow, List.length_map, List.length_range, Polynomial.eval₂_eq_sum_range,
    CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
    cvalK_nfToPQ π w h ρ hρ, CPolynomial.coeff_toPoly, RingHom.comp_apply]

variable [Fact (Irreducible (presField w).poly)] [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)]

/-- **The bridge over `K`**: an `AEltK` read back from `Kᵢ` evaluates at `ρ` as `embRKK` at `τ_ρ`. -/
lemma eval_aeltOfKK (u : List (Poly (NF (presField w)))) (δ : Poly (NF (presField w))) :
    R.eval ρ (Risch.GK.M2.aeltOfK (K := K) π.natDegree w u δ) =
      embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ) (embP_presHom π w h ρ hρ)
        (Risch.GC.K.yval (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) u /
          algebraMap (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (tp δ)) := by
  rw [map_div₀, Risch.GC.K.yval_eq_sum _ u u.length le_rfl, map_sum, AlgRealK.eval, Risch.GK.M2.aeltOfK,
    kx_nfRowK R π w h ρ hρ, embRKK_poly]
  congr 1
  rw [List.length_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < u.length := Finset.mem_range.1 hk
  rw [map_mul, map_pow, embRKK_y, embRKK_poly, List.getD_eq_getElem _ _ (by simpa using hk'),
    List.getElem_map, kx_nfRowK R π w h ρ hρ]
  congr 2
  rw [lget, List.getD_eq_getElem _ _ hk']

include hρ in
/-- **A `Kᵢ` block's log argument** (`SoundRun`'s `blockK_ne` over `K`): for a `prinOfC` answer on a support with
`SuppFacts` over `Kᵢ`, `aeltOfBKK u δ` is nonzero at `ρ`, with a nonzero denominator there, and has at most `n`
numerator rows. -/
theorem blockKK_ne {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem (NF (presField w)) W)
    {B : OrderBasis (NF (presField w))} {mc : MaxCert (NF (presField w))} {Bi Bs : OrderBasis (NF (presField w))}
    {mcs : MaxCert (NF (presField w))} {δ : List ℤ} {s : Risch.GC.K.WSuppK (NF (presField w)) W}
    (hs : Risch.GC.K.SuppFacts S (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) B mc Bs mcs s)
    (m₁ : Mults) (pc : PCert (NF (presField w)))
    (hpc : prinOfC (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) B mc Bi δ s m₁ = some pc) :
    R.kx ρ (aeltOfBKK (K := K) π.natDegree w inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)).den ≠ 0 ∧
      R.eval ρ (aeltOfBKK (K := K) π.natDegree w inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)) ≠ 0 ∧
      (aeltOfBKK (K := K) π.natDegree w inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)).num.length ≤ inp.C.n := by
  obtain ⟨D, E, -, -, hPr⟩ := prinOfC_sound S (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) B mc Bi Bs mcs δ s hs m₁ pc hpc
  have ha0 := hPr.1
  have hmaxK := hs.fin
  have hδ : tp (piPow (s.fins.map (·.π)) pc.aexp) ≠ 0 := by
    intro h0
    apply ha0
    rw [Risch.GC.K.aElem, h0, map_zero, div_zero]
  have hD : tp (denExcept B inp.C.n inp.C.n) ≠ 0 := Risch.GC.K.toPoly_denAll_ne_zero hmaxK
  refine ⟨?_, ?_, ?_⟩
  · show R.kx ρ (Risch.GK.M2.nfRow _ w _) ≠ 0
    rw [kx_nfRowK R π w h ρ hρ]
    refine eval₂_x_ne_zeroK R _ ?_
    rw [CPolynomial.toPoly_mul]
    exact mul_ne_zero hδ hD
  · show R.eval ρ (Risch.GK.M2.aeltOfK _ w _ _) ≠ 0
    rw [eval_aeltOfKK R π w h ρ hρ]
    refine embRKK_ne_zero _ R _ _ ?_
    have hmul : Risch.GC.K.vecL B (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) pc.u * algebraMap (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
        (tp (denExcept B inp.C.n inp.C.n)) = Risch.GC.K.yval (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) (numPolyL B inp.C.n pc.u) :=
      Risch.GC.K.vecL_mul_den hmaxK pc.u
    have hinj := FaithfulSMul.algebraMap_injective (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
    have hD' : algebraMap (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (tp (denExcept B inp.C.n inp.C.n)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 hD
    have he : Risch.GC.K.yval (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) (numPolyL B inp.C.n pc.u) / algebraMap (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
          (tp (piPow (s.fins.map (·.π)) pc.aexp * denExcept B inp.C.n inp.C.n)) =
        Risch.GC.K.aElem (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) B s pc := by
      rw [Risch.GC.K.aElem, ← hmul, CPolynomial.toPoly_mul, map_mul]
      field_simp
    rw [he]
    exact ha0
  · show ((numPolyL B inp.C.n pc.u).map (Risch.GK.M2.nfRow _ w)).length ≤ inp.C.n
    rw [List.length_map]
    exact Risch.GC.K.length_numPolyL hmaxK pc.u

end Eval

/-! ## The final branch's entries -/

/-- **`resDivCK` returns `deg Rᵢ · d` divisors.** -/
lemma resDivCK_length (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK C B mc R i w h = some (m, s, mDs)) :
    mDs.length = ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0).natDegree * ClassCBase.d K := by
  unfold Risch.GK.C6a.resDivCK at hs
  dsimp only at hs
  split at hs
  · cases hs
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
  obtain ⟨avg, -, avgI, -, hEq⟩ := hs
  have hE := congrArg (fun t => t.2.2) hEq
  simp only at hE
  rw [← hE]
  simp only [List.length_flatMap, List.length_map, List.length_finRange]
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

variable [PresComplete K]

section Entry

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **In the final branch, one coordinate of a nonlinear factor** (`rbAt_entry` over `K`): the log argument at index
`idx < deg Rᵢ · d` meets the block conditions at every root of `Rᵢ` and has at most `n` numerator rows. -/
theorem rbAt_entryK [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .noOrder)
    (hnp : rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .notPrin) (idx : ℕ)
    (hidx : idx < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree * ClassCBase.d K)
    (R : AlgRealK inp Ck L) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) :
    R.kx ρ ((rbAtC0K inp B mc Bi δ (remC inp B mc) i).usOf.getD idx default).den ≠ 0 ∧
      R.eval ρ ((rbAtC0K inp B mc Bi δ (remC inp B mc) i).usOf.getD idx default) ≠ 0 ∧
      ((rbAtC0K inp B mc Bi δ (remC inp B mc) i).usOf.getD idx default).num.length ≤ inp.C.n := by
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) with hRs
  have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have : Fact (Irreducible (tp (Rs.getD i 0))) := ⟨hirr⟩
  have hR0 : Rs.getD i 0 ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hmon; exact Polynomial.not_monic_zero hmon
  have hρ' : (tp (Rs.getD i 0)).eval₂ (algebraMap K Ck) ρ = 0 := Risch.GK.M2.cval_of_mem_rootsZ hR0 hρ
  unfold rbAtC0K at hno hnp ⊢
  dsimp only at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) :=
      ⟨irr_mapC_of_acceptK _ hA⟩
    unfold rbFactorC0K at hno hnp ⊢
    dsimp only at hno hnp ⊢
    rcases hr : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i _ hc.2 with _ | ⟨m, s, mDs⟩
    · rw [hr] at hno; exact absurd rfl hno
    rw [hr] at hno hnp
    dsimp only at hno hnp ⊢
    split_ifs at hno hnp ⊢ with hdeg hall
    · exact absurd rfl hnp
    · simp only [Risch.GK.M2.RBOut.usOf]
      have hlenD := resDivCK_length inp.C B mc (remC inp B mc) i _ hc.2 hr
      have hkD : idx < mDs.length := by rw [hlenD]; exact hidx
      obtain ⟨Bs, mcs, hf, -⟩ : ∃ Bs mcs, R2.finite inp.C.atInf = some (Bs, mcs) ∧
          checkMax inp.C.atInf Bs mcs = true := by
        have hirrI : Irreducible inp.C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf inp.C hl (Fact.out)
        exact Risch.GC.R2.round2_total (C := inp.C.atInf) hn (Risch.GC.R2.atInf_low_length inp.C)
          (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf hirrI hn (Risch.GC.R2.atInf_low_length inp.C))
      have hsF := suppFacts_runK hA hn hl hd i _ hc.2 hr hf
      rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getElem_map, List.getElem_map]
      have hsome := List.all_eq_true.1 hall _ (List.getElem_mem (by simpa using hkD))
      rw [List.getElem_map, List.getElem_map] at hsome
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨pc', hpc', rfl⟩ := Option.map_eq_some_iff.1 hpc
      rw [hpc]
      exact blockKK_ne R _ _ hc.2 ρ hρ' _ (liftSuppC_spec _ _ s hsF _).1 _ pc' hpc'
    · exact absurd rfl hnp
  · rw [← hRs] at hlin; omega
  · exact absurd rfl hno

end Entry

/-! ## `rbBranchC0K`'s `integral` answers -/

section Holds

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- A block of `logBlocksC0K` on the run's outcomes is a nonlinear factor's, with entries at the coordinates'
indices. -/
lemma mem_logBlocksC0K {Rs : List (Poly K)} {cs : List (List (Poly K))} {outs : List (Risch.GK.M2.RBOut K)}
    (hlen : outs.length = Rs.length) {b : Poly K × List (Poly K × AEltK K)}
    (hb : b ∈ logBlocksC0K Rs cs (outs.map Risch.GK.M2.RBOut.mOf) (outs.map Risch.GK.M2.RBOut.NOf)
      (outs.map Risch.GK.M2.RBOut.gsOf) (outs.map Risch.GK.M2.RBOut.usOf)) :
    ∃ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree ∧ b.1 = Rs.getD i 0 ∧
      ∀ cu ∈ b.2, ∃ idx < (Rs.getD i 0).natDegree * ClassCBase.d K,
        cu.2 = ((outs.getD i default).usOf).getD idx default := by
  obtain ⟨i, hi, hb⟩ := List.mem_filterMap.1 hb
  have hi' := List.mem_range.1 hi
  split_ifs at hb with h2
  cases hb
  refine ⟨i, hi', h2, rfl, fun cu hcu => ?_⟩
  unfold logEntriesK at hcu
  obtain ⟨k, hk, hcu⟩ := List.mem_flatMap.1 hcu
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hcu
  have hk' := List.mem_range.1 hk
  refine ⟨Risch.GK.C6a.crdIdx k j, ?_, ?_⟩
  · unfold Risch.GK.C6a.crdIdx
    have := j.2
    nlinarith
  · have hu : (outs.map Risch.GK.M2.RBOut.usOf).getD i [] = (outs.getD i default).usOf := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    dsimp only
    rw [hu]

/-- **`rbBranchC0K`'s `integral` answers hold** (with the run's facts: an accepted curve of valid shape, a nonzero
denominator). -/
theorem rbBranchC0K_holds_integral [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (R : AlgRealK inp Ck L)
    (a : AlgAntider2K K) (h : rbBranchC0K inp B mc Bi δ = .integral a) :
    (AlgResult2K.integral a : AlgResult2K K inp).Holds R := by
  obtain ⟨lb, hcore, hfin⟩ := rbBranchC0K_integral inp B mc Bi δ a h
  obtain ⟨cs, -, hout, rfl⟩ := rbCoreC0K_blocks inp B mc Bi δ (remC inp B mc) lb hcore
  unfold finishC at hfin
  split at hfin
  swap
  · cases hfin
  swap
  · cases hfin
  rename_i a' ha'
  cases hfin
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) with hRs
  have hlen : (outsK inp B mc Bi δ (remC inp B mc)).length = Rs.length := by
    unfold outsK; rw [List.length_map, List.length_range]
  have hgetD : ∀ i < Rs.length, (outsK inp B mc Bi δ (remC inp B mc)).getD i default =
      rbAtC0K inp B mc Bi δ (remC inp B mc) i := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    unfold outsK; rw [List.getElem_map, List.getElem_range]
  refine tail_holdsK hC hA hd _ (fun b hb => ?_) R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_) a' ha'
  · obtain ⟨i, hi, -, hb1, -⟩ := mem_logBlocksC0K hlen hb
    rw [hb1]
    have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  · obtain ⟨i, hi, h2, hb1, hcu'⟩ := mem_logBlocksC0K hlen hb
    obtain ⟨idx, hidx, hck⟩ := hcu' cu hcu
    rw [hb1] at hρ
    rw [hck, hgetD i hi]
    obtain ⟨h1, h2', -⟩ := rbAt_entryK hA hC.hn hC.hl hd i hi h2 (hout i hi).1 (hout i hi).2 idx hidx R ρ hρ
    exact ⟨h1, h2'⟩
  · obtain ⟨i, hi, h2, -, hcu'⟩ := mem_logBlocksC0K hlen hb
    obtain ⟨idx, hidx, hck⟩ := hcu' cu hcu
    rw [hck, hgetD i hi]
    have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hmon := ((resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem).1
    have hR0 : Rs.getD i 0 ≠ 0 := fun h0 => by
      rw [h0, CPolynomial.toPoly_zero] at hmon; exact Polynomial.not_monic_zero hmon
    have hdeg : ((tp (Rs.getD i 0)).map (algebraMap K Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (Risch.Poly.toPoly_ne_zero hR0),
        ← CPolynomial.natDegree_toPoly]
      exact_mod_cast (show (Rs.getD i 0).natDegree ≠ 0 by omega)
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    have hρ' : ρ ∈ rootsZK Ck (Rs.getD i 0) := by
      rw [Risch.GK.M2.mem_rootsZK hR0, ← Polynomial.eval_map]; exact hρ
    exact (rbAt_entryK hA hC.hn hC.hl hd i hi h2 (hout i hi).1 (hout i hi).2 idx hidx R ρ hρ').2.2

end Holds

end Risch.GK.C6c
