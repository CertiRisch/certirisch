import Risch.GK.C6c5.SemCases1
import Risch.GK.C6c.SemSound
import Risch.GC.C6c5.SoundTail
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.AlgC.M2.RB.LogBlocks
import Risch.Algebraic.Generic.AlgC.M2.RB.PrinKDefs
import Risch.Algebraic.Generic.AlgC.M2.RB.RBFactor
import Risch.Algebraic.Generic.AlgC.M2.RB.RBNotElemAux
import Risch.Algebraic.Generic.GC.C6c.SemSound4
import Risch.Algebraic.Generic.GC.C6c4.Defs
import Risch.Algebraic.Generic.GC.C6c5.SoundTail

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the soundness of `ratBranchC1K`

Port of `Risch/GC/C6c5/SoundTail.lean` (`ratTail1_residueFree`) and the rational part of the old run's `Risch/GC/C6c5/Sound.lean` (removed in ADR 0065 §28.59)
(`integrateMC1_sound`; removed in ADR 0065 §28.59), over `K` by coordinates (decision 1):

* **`ratTail1_residueFreeK`** (S11 by coordinates with `N`): in `ratBranchC1K`'s last step (every coordinate's
  `prinOfC` answered at `N·m₁ⱼ`), `g` minus the block `(z, [(basisⱼ·gⱼ/(m·N), uⱼ)]ⱼ)` has zero residue at every `DPlace`;
* `ratTorK`: under an elementary integral each coordinate's scaled divisor `D₁ = wdiv s (Δⱼ/gⱼ)` is torsion (S9 by
  coordinates `torsion_of_elementary_K`, with `tor_of_scale`);
* **`ratBranchC1K_sound`** / **`ratBranchC1K_holds`**: every answer of `ratBranchC1K` holds in every realization. The
  `integral` answers by `tail_holdsK`; `notElementary` from the degree gate (`ratGateK`), `prinOfC = none` at `N·m₁ⱼ`
  (impossible: `prinOfC_mul_isSome`, i.e. S9 `torsion_step` at the base point with `ordAtC`'s answer dividing `N`), and
  the tail (`tail_notElemK` with S11); `refused` trivially. `torsion_step` needs `K` algebraic over `ℚ`
  (`isAlgebraic_of_classCBase`) and the base point's field `K′` finite-dimensional over `ℚ`: the latter is a hypothesis
  here (`baseCheckC` does not give it; the run's base-point search supplies `K′`).

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GCInt (DPlace)
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound dover_gen wdivFun_zeroOnK
  le_foldl_max_of_mem)
open Risch.GC.K (DegOnePrimeSystem)
open Risch.AlgC.M2 (scaleOf divMults degWK res_sub)
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSS1 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- `resDivK` from the shared part. -/
lemma resDivK_of_shared {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {R : BElt K} {sh : Risch.GK.C4.ResShared K}
    (h : Risch.GK.C4.resSharedK C B mc R = some sh) :
    Risch.GK.C4.resDivK C B mc R = some (Risch.GK.C4.resDenK sh, sh.s,
      (List.finRange (ClassCBase.d K)).map (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh))) := by
  rw [Risch.GK.C4.resDivK, h]; rfl

section Tail

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **S11 by coordinates with `N` (`ratTail1_residueFreeK`).** In `ratBranchC1K`'s last step (every coordinate's
`prinOfC` answered at `N·m₁ⱼ` on the support lifted to any level), `g` minus the branch's block has zero residue at
every `DPlace`. -/
theorem ratTail1_residueFreeK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {sh : Risch.GK.C4.ResShared K}
    (hsh : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh) {N : ℕ} (hN : N ≠ 0) (Nl : ℕ)
    (hpc : ∀ gd ∈ dsOf sh, ∃ pc, prinOfC inp.C B mc Bi δ (liftSuppC inp.C sh.s Nl)
      (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) = some pc) (p : DPlace Ck L) :
    p.res (R.gVal - ((blockC1 inp B (Risch.GK.C4.resDenK sh) N (liftSuppC inp.C sh.s Nl) (dsOf sh)
      (usC1 inp B mc Bi δ (liftSuppC inp.C sh.s Nl) (dsOf sh) N)).map (blockValK R)).sum) = 0 := by
  classical
  have hB := checkMax_of_acceptK hA
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hs := resDivK_of_shared hsh
  obtain ⟨Bs, mcs, hsF⟩ := suppFacts_resDivK hC hB hd hrat hs
  set m := Risch.GK.C4.resDenK sh with hmdef
  set s : Risch.GC.K.WSuppK K Unit := sh.s with hsdef
  set s' := liftSuppC inp.C s Nl with hs'def
  set P := fun gd : Fin (ClassCBase.d K) × ℕ × Mults =>
    prinOfC inp.C B mc Bi δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) with hPdef
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec (Risch.GK.C4.Sk K) inp.C s hsF Nl
  set aE := fun gd : Fin (ClassCBase.d K) × ℕ × Mults => Risch.GC.K.aElem inp.C B s' ((P gd).getD default)
    with haEdef
  -- the certified functions
  have hcert : ∀ gd ∈ dsOf sh, aE gd ≠ 0 ∧ ∀ Q, Risch.GC.K.Place.val inp.C Q (aE gd) =
      WithZero.exp (-(Risch.GC.K.wdivFun inp.C s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) Q)) := by
    intro gd hgd
    obtain ⟨pc, hpcs⟩ := hpc gd hgd
    obtain ⟨D, E, hD, hE, hP⟩ := prinOfC_sound (Risch.GK.C4.Sk K) inp.C B mc Bi Bs mcs δ _ hs' _ pc hpcs
    have he : aE gd = Risch.GC.K.aElem inp.C B s' pc := by rw [haEdef]; simp only [hPdef, hpcs, Option.getD_some]
    rw [he]
    refine ⟨hP.1, fun Q => (hP.2 Q).trans ?_⟩
    rw [congrFun hE Q, wdivFun_zeroOnK, congrFun hD Q, hw]
    simp
  -- the block's value
  have heval : ∀ gd ∈ dsOf sh, R.eval 0 (aeltOfB inp.C.n B ⟨((P gd).getD default).u,
      piPow (s'.fins.map (·.π)) ((P gd).getD default).aexp⟩) = phiK R hC (aE gd) := by
    intro gd hgd
    set pc := (P gd).getD default
    set δp := piPow (s'.fins.map (·.π)) pc.aexp with hδp
    have ha0 := (hcert gd hgd).1
    have haE : aE gd = BElt.val inp.C B ⟨pc.u, δp⟩ := by
      rw [haEdef]; simp only; rw [Risch.GC.K.aElem, val_eq_vecLK, div_eq_mul_inv]
    have hδ : δp ≠ 0 := by
      intro h0
      apply ha0
      rw [haEdef]; simp only; rw [Risch.GC.K.aElem, ← hδp, h0, CPolynomial.toPoly_zero, map_zero, div_zero]
    obtain ⟨hv, -⟩ := aeltVal0_aeltOfBK hmax ⟨pc.u, δp⟩ hδ
    rw [← phiK_aeltVal0 R hC, hv, ← haE]
  set c := fun gd : Fin (ClassCBase.d K) × ℕ × Mults =>
    algebraMap K Ck (ClassCBase.basis gd.1 * (((gd.2.1 : ℚ) / ((m : ℚ) * N) : ℚ) : K)) with hcdef
  have hblk : ((blockC1 inp B m N s' (dsOf sh) (usC1 inp B mc Bi δ s' (dsOf sh) N)).map (blockValK R)).sum =
      ((dsOf sh).map fun gd => algebraMap Ck L (c gd) *
        ((phiK R hC (aE gd))′ / phiK R hC (aE gd))).sum := by
    rw [blockC1, usC1, List.map_singleton, List.sum_singleton, blockValK, rootsZK_pXK, Finset.sum_singleton,
      zip_map_self, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun gd hgd => ?_)
    simp only [Function.comp_apply]
    rw [heval gd hgd]
    simp [hcdef, coeffK, cvalK, pCK, CPolynomial.C_toPoly, mul_div_assoc]
  rw [res_sub, hblk, res_list_logDeriv p _ c (fun gd => phiK R hC (aE gd))
    (fun gd hgd => (map_ne_zero_iff _ (phiK_injective R hC)).2 (hcert gd hgd).1)]
  have hm1 : 1 ≤ Risch.GK.C4.resDenK sh := Risch.GK.C4.resDenK_pos sh
  have hm0 : (Risch.GK.C4.resDenK sh : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (phiK R hC a)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dover_gen (phiK R hC) (algebraMap K Ck) (phiK_const R hC) p hseen
    have hQ' : DOverK R hC p Q e := hQ
    obtain ⟨q, hq, hwq⟩ := resDivK_res R hC hA hd hrat hsh p Q e hQ'
    rw [hq]
    -- each coordinate's term
    have hord : ∀ gd ∈ dsOf sh, ((p.φ (phiK R hC (aE gd))).order : Ck) =
        (e : Ck) * ((N : Ck) * (Risch.GC.K.wdivFun inp.C s gd.2.2 Q : Ck)) := fun gd hgd => by
      rw [hQ'.2 (aE gd) _ (hcert gd hgd).1 ((hcert gd hgd).2 Q), Risch.GC.C6c.D5.smul_eq_scaleM,
        Risch.GC.K.wdivFun_scaleM]
      push_cast; ring
    rw [List.map_congr_left fun gd hgd => by rw [hord gd hgd]]
    rw [dsOf, sum_coordDivs (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh))
      (fun gd => c gd * ((e : Ck) * ((N : Ck) * (Risch.GC.K.wdivFun inp.C s gd.2.2 Q : Ck))))
      (fun j => algebraMap K Ck (ClassCBase.basis j * ((ClassCBase.coordQ q j : ℚ) : K)) * (e : Ck))]
    · have hsum := congrArg (algebraMap K Ck) (Risch.GK.C4.coordQ_sum_basis q)
      rw [map_sum] at hsum
      rw [← Finset.sum_mul, ← Finset.sum_congr rfl fun j _ => by rw [mul_comm (ClassCBase.basis j)],
        ← hsum]
      ring
    · intro j hj
      have hwj := hwq j
      rw [wdivFun_scale_divMultsK inp.C s] at hwj
      rw [hcdef]
      simp only
      rw [map_mul, map_mul, map_ratCast, map_ratCast]
      have h2 : (((scaleOf (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j) : ℚ) /
          ((Risch.GK.C4.resDenK sh : ℚ) * N)) * ((N : ℚ) *
          (Risch.GC.K.wdivFun inp.C s (divMults (scaleOf (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j))
            (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j)) Q : ℚ))) = ClassCBase.coordQ q j := by
        push_cast at hwj
        field_simp
        linear_combination hwj
      have h3 := congrArg (fun t : ℚ => (t : Ck)) h2
      simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] at h3
      linear_combination (algebraMap K Ck (ClassCBase.basis j) * (e : Ck)) * h3
    · intro j hj
      have hwj := hwq j
      rw [wdivFun_multsZero s _ hj Q] at hwj
      have : ClassCBase.coordQ q j = 0 := by
        push_cast at hwj
        rcases mul_eq_zero.1 hwj.symm with h | h
        · exact absurd h hm0
        · exact h
      rw [this]; simp
  · push Not at hseen
    rw [res_unseen_K R hC p hseen, List.map_congr_left fun gd hgd => by
      rw [hseen (aE gd) (hcert gd hgd).1]]
    simp

/-- **S9 by coordinates, the scaled divisor.** Under an elementary integral each nonzero coordinate's scaled divisor
`D₁ = wdiv s (Δⱼ/gⱼ)` is torsion. -/
theorem ratTorK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {sh : Risch.GK.C4.ResShared K}
    (hsh : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh)
    (hel : HasElementaryIntegralAnyConstants L R.gVal) {gd : Fin (ClassCBase.d K) × ℕ × Mults}
    (hgd : gd ∈ dsOf sh) :
    ∃ D₁ : Risch.GC.K.Divisor inp.C, ⇑D₁ = Risch.GC.K.wdivFun inp.C sh.s gd.2.2 ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF inp.C, Risch.GC.K.PrincipalRel inp.C (k • D₁) 0 φ := by
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  obtain ⟨Δ, hjΔ, -, hg2⟩ := mem_coordDivs hgd
  obtain ⟨sh'', hsh'', -, -, hΔ⟩ := coord_of_resDivK (resDivK_of_shared hsh) hjΔ
  rw [hsh, Option.some.injEq] at hsh''
  subst hsh''
  obtain ⟨sh', Bs, mcs, hres, -, -, -, -, -, hsupp, hmults, -⟩ :=
    Risch.GK.C4.resSharedK_spec hB hC.hn hC.hl (remC inp B mc) hR hVm hrat
  have hres' : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh' := hres
  rw [hsh, Option.some.injEq] at hres'
  subst hres'
  have hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs sh.s :=
    Risch.GC.K.checkSupp_facts inp.C hsupp
  subst hΔ
  set Δ := Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) gd.1
  have hm₁ := Risch.AlgC.M2.checkMults_divMults sh.s Δ (scaleOf Δ) (hmults gd.1)
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of inp.C _ _ _ _ sh.s _ hsF hm₁
  rw [hg2]
  refine ⟨D₁, hD₁, ?_⟩
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of inp.C _ _ _ _ sh.s _ hsF (hmults gd.1)
  have hDs : ⇑(scaleOf Δ • D₁) = ⇑D := by
    funext Q
    rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, congrFun hD Q]
    rw [show Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) gd.1 = Δ from rfl]
    conv_rhs => rw [← Risch.AlgC.M2.scaleM_divMults Δ]
    exact (Risch.GC.K.wdivFun_scaleM (C := inp.C) _ _ _ _).symm
  obtain ⟨N, hN, a, ha⟩ := torsion_of_elementary_K R hC hA gd.1 (Risch.GK.C4.resDenK sh) hel D
    (fun p Q e hpQ => by
      obtain ⟨q, hq, hw⟩ := resDivK_res R hC hA hd hrat hsh p Q e hpQ
      exact ⟨q, hq, by rw [congrFun hD Q]; exact hw gd.1⟩)
  rw [← DFunLike.coe_injective hDs] at ha
  exact Risch.GC.C6c.D5.tor_of_scale D₁ _ (Risch.AlgC.M2.scaleOf_pos Δ) ⟨N, hN, a, ha⟩

end Tail

section Sound

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- The block of `tailC1` meets the block conditions in `R` (each log argument nonzero at `z = 0` with a nonzero
denominator there; at most `n` coordinates), when every coordinate's `prinOfC` answered. -/
lemma blockC1_conds (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi Bs : OrderBasis K} {mcs : MaxCert K} {δ : List ℤ} (hB : checkMax inp.C B mc = true)
    {s : Risch.GC.K.WSuppK K Unit} (hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs s)
    (m N Nl : ℕ) (ds : List (Fin (ClassCBase.d K) × ℕ × Mults))
    (hpc : ∀ gd ∈ ds, ∃ pc, prinOfC inp.C B mc Bi δ (liftSuppC inp.C s Nl)
      (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) = some pc) (R : AlgRealK inp Ck L) :
    (∀ b ∈ blockC1 inp B m N (liftSuppC inp.C s Nl) ds (usC1 inp B mc Bi δ (liftSuppC inp.C s Nl) ds N),
      ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    (∀ b ∈ blockC1 inp B m N (liftSuppC inp.C s Nl) ds (usC1 inp B mc Bi δ (liftSuppC inp.C s Nl) ds N),
      ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) := by
  refine ⟨fun b hb ρ hρ cu hcu => ?_, fun b hb cu hcu => ?_⟩
  · rw [blockC1, List.mem_singleton] at hb
    subst hb
    rw [rootsZK_pXK, Finset.mem_singleton] at hρ
    subst hρ
    obtain ⟨gu, hgu, rfl⟩ := List.mem_map.1 hcu
    rw [usC1, zip_map_self] at hgu
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hgu
    obtain ⟨pc, hpcs⟩ := hpc gd hgd
    simp only [hpcs, Option.getD_some]
    exact ratBlock_neK hC hB hsF _ _ pc hpcs R
  · rw [blockC1, List.mem_singleton] at hb
    subst hb
    obtain ⟨gu, -, rfl⟩ := List.mem_map.1 hcu
    show ((List.range inp.C.n).map _).length ≤ inp.C.n
    rw [List.length_map, List.length_range]

/-- **`ratBranchC1K` is sound** (with the derivation of `K` as a section variable; see `ratBranchC1K_holds`). -/
theorem ratBranchC1K_sound (inp : AlgInputK K) (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hone : mc.one.length ≤ inp.C.n) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {K' : Type} [Field K'] [DecidableEq K']
    [CharZero K'] [FiniteDimensional ℚ K'] (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K')
    (R : AlgRealK inp Ck L) : (ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA).Holds R := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  have : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
  have hB := checkMax_of_acceptK hA
  rcases hres : ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA with a | _ | why
  · obtain ⟨sh, hsh, ⟨-, hne⟩ | ⟨-, hcs, hbase, N, hN1, -, heq⟩⟩ :=
      ratBranchC1K_cases inp B mc Bi mci δ hA D' ι xA yA _ hres (fun _ h => by cases h)
    · cases hne
    have hsF := Risch.GC.K.checkSupp_facts (S := Risch.GK.C4.Sk K) inp.C hcs
    unfold tailC1 at heq
    split_ifs at heq with hall
    unfold finishC at heq
    split at heq
    · rename_i a' ha'
      cases heq
      have hpc : ∀ gd ∈ dsOf sh, ∃ pc, prinOfC inp.C B mc Bi δ (liftedC1 inp B Bi δ sh.s (dsOf sh) N)
          (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) = some pc := fun gd hgd =>
        Option.isSome_iff_exists.1 (List.all_eq_true.1 hall _ (List.mem_map.2 ⟨gd, hgd, rfl⟩))
      obtain ⟨hblk, hlen⟩ := blockC1_conds inp hC hB hsF _ N _ _ hpc R
      refine tail_holdsK hC hA hd _ (fun b hb => ?_) R hblk hlen a' ha'
      rw [blockC1, List.mem_singleton] at hb
      subst hb
      rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
      exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
    · cases heq
    · cases heq
  · show ¬ HasElementaryIntegralAnyConstants L R.gVal
    intro hel
    obtain ⟨sh, hsh, ⟨⟨gd, hgd, hdeg⟩, -⟩ | ⟨-, hcs, hbase, N, hN1, hords, heq⟩⟩ :=
      ratBranchC1K_cases inp B mc Bi mci δ hA D' ι xA yA _ hres (fun _ h => by cases h)
    · exact hdeg (ratGateK R hC hA hd hrat (resDivK_of_shared hsh) hel hgd)
    have hsF := Risch.GC.K.checkSupp_facts (S := Risch.GK.C4.Sk K) inp.C hcs
    -- every coordinate's `prinOfC` answers (S9 at the base point)
    have hpc : ∀ gd ∈ dsOf sh, ∃ pc, prinOfC inp.C B mc Bi δ (liftedC1 inp B Bi δ sh.s (dsOf sh) N)
        (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2) = some pc := by
      intro gd hgd
      obtain ⟨N₀, hN₀, hdvd⟩ := hords gd hgd
      have hm := (Risch.GC.C6c.D5.ordAtC_spec D' ι (Risch.GK.C4.Sk K) inp.C hA sh.s hsF xA yA _ hbase gd.2.2 N₀
        hN₀).2.1
      exact Option.isSome_iff_exists.1 (Risch.GC.C6c.D5.prinOfC_mul_isSome isAlgebraic_of_classCBase D' ι
        (Risch.GK.C4.Sk K) inp.C hC.hn hC.hl hA hone sh.s hsF xA yA _ hbase gd.2.2 hm
        (ratTorK R hC hA hd hrat hsh hel hgd) N₀ N hN₀ hdvd _
        (le_foldl_max_of_mem (List.mem_map_of_mem (f := fun gd : Fin (ClassCBase.d K) × ℕ × Mults =>
          precNC inp.C B Bi δ sh.s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)) hgd) 0))
    have hall : (usC1 inp B mc Bi δ (liftedC1 inp B Bi δ sh.s (dsOf sh) N) (dsOf sh) N).all Option.isSome := by
      refine List.all_eq_true.2 fun u hu => ?_
      obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hu
      exact Option.isSome_iff_exists.2 (hpc gd hgd)
    unfold tailC1 at heq
    rw [ite_eq_left hall] at heq
    unfold finishC at heq
    split at heq
    · cases heq
    · rename_i htail
      obtain ⟨hblk, hlen⟩ := blockC1_conds inp hC hB hsF _ N _ _ hpc R
      exact tail_notElemK hC hA hd _ R hblk hlen
        (ratTail1_residueFreeK R hC hA hd hrat hsh (by omega) _ hpc) htail hel
    · cases heq
  · trivial

end Sound

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **`ratBranchC1K` is sound** (C6c-5-S2's rational part over `K`; internal, unsigned): on a curve that
`absIrrDecide` accepts with these certificates and `checkAccept` passes, of valid shape (`2 ≤ n`, `low.length = n`;
`mc.one.length ≤ n` from `absIrrDecide_one_length`), a nonzero denominator and every residue in `K` (`resRatC`), for
any base point `(K′, D′, ι, x_A, y_A)` whose field `K′`
is finite-dimensional over `ℚ`, every answer of `ratBranchC1K` holds in every realization whose constants fix `K`.
(No genus hypothesis is needed: the torsion exit goes through `ordAtC` at any genus.) -/
theorem ratBranchC1K_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {K' : Type} [Field K'] [DecidableEq K']
    [CharZero K'] [FiniteDimensional ℚ K'] (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K')
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L] [Differential L] [Algebra K L]
    [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L) :
    (ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA).Holds R := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  exact ratBranchC1K_sound inp (chyp_of_acceptK hA hn hl) hA (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc)
    hd hrat D' ι xA yA R

end Risch.GK.C6c
