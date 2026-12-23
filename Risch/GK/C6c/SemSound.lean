import Risch.GK.C6c.SemTail

/-!
# ADR 0065 GK group 5 (over a constant field `K`): S11 by coordinates and the soundness of `ratBranchC0K`

* **`ratTail_residueFreeK`** (C6c-6-S11 by coordinates, decision 1; port of `Risch/GC/C6c/SemTail1.lean`): in
  `ratBranchC0K`'s final branch, `g` minus the block `(z, [(basisⱼ·gⱼ/m, uⱼ)]ⱼ)` has zero residue at every `DPlace`;
* **`ratBranchC0K_sound`** (C6c-6-S13's rational part over `K`): every answer of `ratBranchC0K` holds in every
  realization, given the run's facts (an accepted curve of valid shape, `mc.one.length ≤ n`, genus `0`, a nonzero
  denominator, every residue in `K`). `integral` by `ratBranchC0K_holds_integral`; `notElementary` from the degree gate
  (`ratGateK`), `prinOfC = none` (`ratPrinK`) and the tail (`tail_notElemK` with S11); `refused` trivially.

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GCInt (DPlace)
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound dover_gen wdivFun_zeroOnK
  le_foldl_max_of_mem)
open Risch.AlgC.M2 (scaleOf divMults degWK res_sub)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSS (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Tail

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

omit [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)] [Fact (Irreducible inp.C.toPolyK)] in
/-- The residue of a list of `c·u′/u` terms. -/
lemma res_list_logDeriv (p : DPlace Ck L) {α : Type*} (l : List α) (c : α → Ck) (u : α → L)
    (hu : ∀ x ∈ l, u x ≠ 0) :
    p.res ((l.map fun x => algebraMap Ck L (c x) * ((u x)′ / u x)).sum) =
      (l.map fun x => c x * ((p.φ (u x)).order : Ck)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have := DPlace.res_const_mul p (0 : Ck) 0
    rwa [map_zero, zero_mul, zero_mul] at this
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, DPlace.res_add, DPlace.res_const_mul, DPlace.res_logDeriv p
      (hu x List.mem_cons_self), ih (fun y hy => hu y (List.mem_cons_of_mem _ hy)), List.map_cons, List.sum_cons]

/-- **S11 by coordinates (`ratTail_residueFreeK`).** In `ratBranchC0K`'s final branch (every coordinate's `prinOfC`
answered), `g` minus the branch's block has zero residue at every `DPlace`. -/
theorem ratTail_residueFreeK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ} {s : Risch.GC.K.WSuppK K Unit}
    {Δs : List Mults} (hs : Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs))
    (hpc : ∀ gd ∈ coordDivs (K := K) Δs, ∃ pc,
      prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2 = some pc) (p : DPlace Ck L) :
    p.res (R.gVal - ((blockC0 inp B m (liftedC0 inp B Bi δ s Δs) Δs ((coordDivs (K := K) Δs).map fun gd =>
      prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2)).map (blockValK R)).sum) = 0 := by
  classical
  have hB := checkMax_of_acceptK hA
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨Bs, mcs, hsF⟩ := suppFacts_resDivK hC hB hd hrat hs
  obtain ⟨sh, hsh, hm, hss, hΔs⟩ := Risch.GK.C4.resDivK_eq hs
  subst hm hss hΔs
  set m := Risch.GK.C4.resDenK sh with hmdef
  set s : Risch.GC.K.WSuppK K Unit := sh.s with hsdef
  set Δs := (List.finRange (ClassCBase.d K)).map (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh)) with hΔsdef
  set s' := liftedC0 inp B Bi δ s Δs with hs'def
  set P := fun gd : Fin (ClassCBase.d K) × ℕ × Mults => prinOfC inp.C B mc Bi δ s' gd.2.2 with hPdef
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec (Risch.GK.C4.Sk K) inp.C s hsF
    (((coordDivs (K := K) Δs).map fun gd => precNC inp.C B Bi δ s gd.2.2).foldl max 0)
  set aE := fun gd : Fin (ClassCBase.d K) × ℕ × Mults => Risch.GC.K.aElem inp.C B s' ((P gd).getD default)
    with haEdef
  -- the certified functions
  have hcert : ∀ gd ∈ coordDivs (K := K) Δs, aE gd ≠ 0 ∧ ∀ Q, Risch.GC.K.Place.val inp.C Q (aE gd) =
      WithZero.exp (-(Risch.GC.K.wdivFun inp.C s gd.2.2 Q)) := by
    intro gd hgd
    obtain ⟨pc, hpcs⟩ := hpc gd hgd
    obtain ⟨D, E, hD, hE, hP⟩ := prinOfC_sound (Risch.GK.C4.Sk K) inp.C B mc Bi Bs mcs δ _ hs' gd.2.2 pc hpcs
    have he : aE gd = Risch.GC.K.aElem inp.C B s' pc := by rw [haEdef]; simp only [hPdef, hpcs, Option.getD_some]
    rw [he]
    refine ⟨hP.1, fun Q => (hP.2 Q).trans ?_⟩
    rw [congrFun hE Q, wdivFun_zeroOnK, congrFun hD Q, hw]
    simp
  -- the block's value
  have heval : ∀ gd ∈ coordDivs (K := K) Δs, R.eval 0 (aeltOfB inp.C.n B ⟨((P gd).getD default).u,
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
    algebraMap K Ck (ClassCBase.basis gd.1 * (((gd.2.1 : ℚ) / (m : ℚ) : ℚ) : K)) with hcdef
  have hblk : ((blockC0 inp B m s' Δs ((coordDivs (K := K) Δs).map P)).map (blockValK R)).sum =
      ((coordDivs (K := K) Δs).map fun gd => algebraMap Ck L (c gd) *
        ((phiK R hC (aE gd))′ / phiK R hC (aE gd))).sum := by
    rw [blockC0, List.map_singleton, List.sum_singleton, blockValK, rootsZK_pXK, Finset.sum_singleton,
      zip_map_self, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun gd hgd => ?_)
    simp only [Function.comp_apply]
    rw [heval gd hgd]
    simp [hcdef, coeffK, cvalK, pCK, CPolynomial.C_toPoly, mul_div_assoc]
  rw [res_sub, hblk, res_list_logDeriv p _ c (fun gd => phiK R hC (aE gd))
    (fun gd hgd => (map_ne_zero_iff _ (phiK_injective R hC)).2 (hcert gd hgd).1)]
  have hm1 : 1 ≤ Risch.GK.C4.resDenK sh := Risch.GK.C4.resDenK_pos sh
  have hm0 : (Risch.GK.C4.resDenK sh : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (phiK R hC a)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dover_gen (phiK R hC) (algebraMap K Ck) (phiK_const R hC) p hseen
    have hQ' : DOverK R hC p Q e := hQ
    obtain ⟨q, hq, hwq⟩ := resDivK_res R hC hA hd hrat hsh p Q e hQ'
    rw [hq]
    -- each coordinate's term
    have hord : ∀ gd ∈ coordDivs (K := K) Δs, ((p.φ (phiK R hC (aE gd))).order : Ck) =
        (e : Ck) * (Risch.GC.K.wdivFun inp.C s gd.2.2 Q : Ck) := fun gd hgd => by
      rw [hQ'.2 (aE gd) _ (hcert gd hgd).1 ((hcert gd hgd).2 Q)]; push_cast; ring
    rw [List.map_congr_left fun gd hgd => by rw [hord gd hgd]]
    rw [hΔsdef, sum_coordDivs (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh))
      (fun gd => c gd * ((e : Ck) * (Risch.GC.K.wdivFun inp.C s gd.2.2 Q : Ck)))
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
      have h2 : (((scaleOf (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j) : ℚ) / (Risch.GK.C4.resDenK sh : ℚ)) *
          (Risch.GC.K.wdivFun inp.C s (divMults (scaleOf (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j))
            (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j)) Q : ℚ)) = ClassCBase.coordQ q j := by
        push_cast at hwj
        field_simp
        linear_combination hwj
      have h3 := congrArg (fun t : ℚ => (t : Ck)) h2
      simp only [Rat.cast_mul, Rat.cast_intCast] at h3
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

end Tail

section Sound

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **`ratBranchC0K` is sound** (with the derivation of `K` as a section variable; see `ratBranchC0K_holds`). -/
theorem ratBranchC0K_sound (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hg : C5c.genusC δ = 0)
    (hd : inp.den ≠ 0) (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) (R : AlgRealK inp Ck L) :
    (ratBranchC0K inp B mc Bi δ).Holds R := by
  classical
  rcases hres : ratBranchC0K inp B mc Bi δ with a | _ | why
  · exact ratBranchC0K_holds_integral hC hA hd hrat R a hres
  · show ¬ HasElementaryIntegralAnyConstants L R.gVal
    intro hel
    obtain ⟨m, s, Δs, hs, hcase⟩ := ratBranchC0K_notElementary inp B mc Bi δ hres
    have hB := checkMax_of_acceptK hA
    obtain ⟨Bs, mcs, hsF⟩ := suppFacts_resDivK hC hB hd hrat hs
    have hpc : ∀ gd ∈ coordDivs (K := K) Δs, ∃ pc,
        prinOfC inp.C B mc Bi δ (liftedC0 inp B Bi δ s Δs) gd.2.2 = some pc := by
      intro gd hgd
      have h := ratPrinK R hC hA hone hg hd hrat hs hel hgd
        (((coordDivs (K := K) Δs).map fun gd => precNC inp.C B Bi δ s gd.2.2).foldl max 0) (by
          apply le_foldl_max_of_mem
          exact List.mem_map_of_mem hgd)
      unfold liftedC0
      exact Option.isSome_iff_exists.1 h
    rcases hcase with ⟨gd, hgd, hdeg⟩ | ⟨gd, hgd, hnone⟩ | htail
    · exact hdeg (ratGateK R hC hA hd hrat hs hel hgd)
    · obtain ⟨pc, hpcs⟩ := hpc gd hgd
      rw [hpcs] at hnone; cases hnone
    · refine tail_notElemK hC hA hd _ R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_)
        (ratTail_residueFreeK R hC hA hd hrat hs hpc) htail hel
      · rw [blockC0, List.mem_singleton] at hb
        subst hb
        rw [rootsZK_pXK, Finset.mem_singleton] at hρ
        subst hρ
        obtain ⟨gu, hgu, rfl⟩ := List.mem_map.1 hcu
        rw [zip_map_self] at hgu
        obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hgu
        obtain ⟨pc, hpcs⟩ := hpc gd hgd
        simp only [hpcs, Option.getD_some]
        exact ratBlock_neK hC hB hsF _ _ pc hpcs R
      · rw [blockC0, List.mem_singleton] at hb
        subst hb
        obtain ⟨gu, -, rfl⟩ := List.mem_map.1 hcu
        show ((List.range inp.C.n).map _).length ≤ inp.C.n
        rw [List.length_map, List.length_range]
  · trivial

end Sound

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **`ratBranchC0K` is sound** (C6c-6-S13's rational part over `K`; internal, unsigned): on a curve that
`absIrrDecide` accepts with these certificates and `checkAccept` passes, of valid shape (`2 ≤ n`, `low.length = n`),
genus `0`, a nonzero denominator and every residue in `K` (`resRatC`), every answer of `ratBranchC0K` holds in every
realization whose constants fix `K` (`mc.one.length ≤ n` from `absIrrDecide_one_length`). -/
theorem ratBranchC0K_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hg : C5c.genusC δ = 0) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Algebra K Ck] [Field L] [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L]
    [CharZero L] (R : AlgRealK inp Ck L) : (ratBranchC0K inp B mc Bi δ).Holds R := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  exact ratBranchC0K_sound inp (chyp_of_acceptK hA hn hl) hA (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc)
    hg hd hrat R

end Risch.GK.C6c
