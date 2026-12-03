import Risch.AlgC.M2.RB.RatUpper
import Risch.AlgC.M2.RB.RemTailNE
import Risch.AlgC.M1.RunNERem

/-!
# ADR 0058 part B, B5 (for M2-S1): `ratTail2`, the rational-residue path's tail where `ratCert` does not answer

`ratTail2 inp J s' pc a` is the remainder tail with the one block `(z, [(a, u)])`, `u` from `prinOf`'s
certificate on a checked ℚ-support:

* `ratTail_blocks`: the block's conditions (`logTerm_eval`, `eval_bAElt`);
* `ratTail2_integral`: its `integral` answers hold (`remTail_holds`);
* `resFree_ratTail`: its remainder is residue-free: M1's `resFree_rem` at `upper J` (in `S1`, so
  `ratCert (upper J)` answers), and the difference — `v₀′` and the logs of `upper J`'s zero rational
  part, which add up to minus a derivative — has no residues;
* `ratTail2_notElem`: so its `notElementary` answers hold (`remTail_notElem`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- The one block's conditions. -/
lemma ratTail_blocks {J : AlgInput} (hS : superM1 J.C = true) (s : WSupp)
    (hs : checkSuppP J.C s = true) (mD mE : Mults) (pc : PCert)
    (hpc : checkPrinP J.C s mD mE pc = true) (a : ℚ) (R : AlgReal J Ck L) :
    ∀ b ∈ [(pX, [(pC a, bAElt J.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)])],
      ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0 := by
  intro b hb ρ hρ cu hcu
  rw [List.mem_singleton] at hb
  subst hb
  rw [rootsZ_pX, Finset.mem_singleton] at hρ
  subst hρ
  rw [List.mem_singleton] at hcu
  subst hcu
  have hne : R.eval 0 (bAElt J.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) ≠ 0 := by
    rw [eval_bAElt hS R 0]
    exact (logTerm_eval hS R s hs mD mE pc hpc).1
  refine ⟨fun h0 => hne ?_, hne⟩
  rw [AlgReal.eval, h0, div_zero]

/-- The one block's value: `a · u′/u`. -/
lemma blockVal_ratTail {J : AlgInput} (hS : superM1 J.C = true) (s : WSupp) (pc : PCert) (a : ℚ)
    (R : AlgReal J Ck L) :
    blockVal R (pX, [(pC a, bAElt J.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)]) =
      algebraMap ℚ L a * Differential.logDeriv
        ((R.toG hS).eVal (powB J.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := by
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  rw [blockVal, rootsZ_pX, Finset.sum_singleton, List.map_singleton, List.sum_singleton,
    eval_bAElt hS R 0, cval_pC, ← RingHom.comp_apply, hcomp, Differential.logDeriv, mul_div_assoc]

/-- **`ratTail2`'s `integral` answers hold.** -/
theorem ratTail2_integral {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (s : WSupp)
    (hs : checkSuppP (red inp).C s = true) (mD mE : Mults) (pc : PCert)
    (hpc : checkPrinP (red inp).C s mD mE pc = true) (a : ℚ) (a' : AlgAntider2)
    (h : ratTail2 inp (red inp) s pc a = .integral a') (R : AlgReal inp Ck L) :
    (AlgResult2.integral a' : AlgResult2 inp).Holds R := by
  unfold ratTail2 at h
  have hS' : superM1 (red inp).C = true := hS
  refine remTail_holds hS hd _ (fun b hb => ?_) R (ratTail_blocks hS' s hs mD mE pc hpc a R.toRed) a' h
  rw [List.mem_singleton] at hb
  subst hb
  exact ⟨by rw [Risch.NumField.toPoly_pX]; exact Polynomial.monic_X,
    by rw [Risch.NumField.toPoly_pX]; exact Polynomial.irreducible_X⟩

omit [IsAlgClosed Ck] [CharZero Ck] in
lemma gVal_ofRem {J : AlgInput} {e : BElt} (R : AlgReal (remIn J e) Ck L) :
    R.gVal = (R.ofRem.toRem e).gVal := rfl

omit [IsAlgClosed Ck] [CharZero Ck] in
lemma dOver_toUpper {J : AlgInput} [Fact (Irreducible J.C.toPolyK)] (R : AlgReal J Ck L)
    (p : DPlace Ck L) (P : Place J.C) (k : ℕ) (h : DOver R p P k) :
    @DOver (upper J) Ck L _ _ _ _ _ ‹_› R.toUpper p P k := h

/-- The residue arithmetic of `resFree_ratTail`, over a plain field (kept out of the realization's
context: a `field_simp` there abstracts auxiliary lemmas binding `[Algebra Ck L]`, which the T8 binder
scan then sees). -/
lemma tail_arith {F : Type*} [Field F] [CharZero F] {m N k : ℕ} {z : ℤ} {r : F} (hm : m ≠ 0) (hN : N ≠ 0)
    (h1 : (m : F) * r = (k : F) * (z : F)) :
    r = (algebraMap ℚ F) (1 / ((m : ℚ) * N)) * (((k : ℤ) * ((N : ℤ) * z) : ℤ) : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast
  field_simp
  linear_combination h1

/-- **`ratTail2`'s remainder is residue-free**: `res(g − g₀) = a·ord u` at every place (M1-S19 at
`upper J`, in `S1` by `S1_upper`), and the remainder is `(g − g₀) + v₀′ − a·u′/u`. -/
theorem resFree_ratTail {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) = some pc) :
    ResidueFree (remIn (red inp) (bReduce (remBlocks (red inp)
      [(pX, [(pC (1 / (((resDivOf F2 (red inp)).1 : ℚ) * N)), bAElt (red inp).C.n
        ⟨pc.u, piPow ((supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
          (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))).fins.map (·.π))
          pc.aexp⟩)])]))) := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  have hs := checkSuppP_resDivOf F2 hS' hd'
  have hm := checkMults_resDivOf F2 (red inp)
  have hS1u := S1_upper inp hS hd hU
  have hlenU : (upper (red inp)).num.length ≤ (upper (red inp)).C.n := by
    have h1 := length_red inp
    obtain ⟨T, -, hn2, -⟩ := infData_facts hS'
    have h2 : (upper (red inp)).num.length = (red inp).num.length - 1 + 1 := by
      simp only [upper, List.length_cons, List.length_drop]
    have h3 : (upper (red inp)).C.n = (red inp).C.n := rfl
    omega
  haveI : Fact (Irreducible (upper (red inp)).C.toPolyK) := hirr
  haveI : Fact (Irreducible (gin (red inp)).C.toPolyK) := hirr
  obtain ⟨hm1, -, -, -, hres⟩ := resDiv_spec F2 hS1u hlenU
  rw [resDivOf_upper] at hm1 hres
  obtain ⟨hs0, hm0', hw0⟩ := wdivFun_fibreOfN F2 (red inp).C hS' (resDivOf F2 (red inp)).2.1 hs
    (resDivOf_fib _ _) (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))
    (by unfold precN; nlinarith) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)
  have hs' : checkSuppP (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) = true := hs0
  have hm' : checkMults (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) =
      checkMults (resDivOf F2 (red inp)).2.1 (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) := hm0'
  have hw' : wdivFun (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) =
      wdivFun (red inp).C (resDivOf F2 (red inp)).2.1 (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) := hw0
  clear hs0 hm0' hw0
  have hmN' : checkMults (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) = true := by
    rw [hm']; exact checkMults_smul _ hm
  have hpcP := (prinOf_spec (red inp).C hS' _ hs' _ hmN'
    (precP_supportN F2 (red inp).C hS' (resDivOf F2 (red inp)).2.1 (resDivOf_inf _ _) _)).1 pc hpc
  obtain ⟨D, E, hD, hE, hprin⟩ := prinP_sound _ _ _ (Mults.zeroOn _) pc hpcP
  have hEP : ∀ P, E P = 0 := fun P => by rw [hE, wdivFun_zeroOn]
  have hDP : ∀ P, D P = (N : ℤ) * wdivFun (red inp).C (resDivOf F2 (red inp)).2.1
      (resDivOf F2 (red inp)).2.2 P := fun P => by
    rw [hD, hw', wdivFun_smul]; rfl
  clear hD hE hw' hmN' hm'
  generalize supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
    (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)) = s' at hs' hpcP hprin ⊢
  generalize hadef : 1 / (((resDivOf F2 (red inp)).1 : ℚ) * N) = a
  generalize hmdef : (resDivOf F2 (red inp)).1 = m at hm1 hres hadef
  clear hpc
  -- before `intro`: an `omega` under the realization would abstract a lemma binding `[Algebra Ck L]`
  have hmne : m ≠ 0 := by omega
  have hNne : N ≠ 0 := by omega
  intro Ck L _ _ _ _ _ _ _ R'' p
  let R : AlgReal (red inp) Ck L := R''.ofRem
  have hb := ratTail_blocks hS' s' hs' _ _ pc hpcP a R
  have hed := remBlocks_d_ne hS' hd' _ R hb
  rw [gVal_ofRem R'', gVal_remIn_bReduce hS' R _ hed, gVal_remBlocks hS' hd' (length_red inp) _ R hb,
    List.map_singleton, List.sum_singleton, blockVal_ratTail hS']
  obtain ⟨aEl, haEl⟩ : ∃ x, x = aElem (red inp).C (powB (red inp).C.n) s' pc := ⟨_, rfl⟩
  have hUv : (R.toG hS').eVal (powB (red inp).C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩ =
      embR R aEl := by
    rw [haEl, ← toFF_eq_embR hS' R]
    exact GReal.uVal_eq (R.toG hS') (powB (red inp).C.n) s' pc
  have hu0 := (logTerm_eval hS' R s' hs' _ _ pc hpcP).1
  rw [hUv] at hu0 ⊢
  rw [← haEl] at hprin
  have key : p.res (R.gVal - g0Val R) = algebraMap ℚ Ck a * ((p.φ (embR R aEl)).order : Ck) := by
    by_cases hseen : ∃ b : FF (red inp).C, b ≠ 0 ∧ (p.φ (embR R b)).order ≠ 0
    · obtain ⟨P, k, hk⟩ := dplace_over hS' Ck L R p hseen
      have h1 := hres Ck L R.toUpper p P k (dOver_toUpper R p P k hk)
      have hg0 : g0Val R.toUpper = 0 := by simp [g0Val, upper, AlgReal.vx]
      rw [hg0, sub_zero, gVal_toUpper hS' R] at h1
      replace h1 : (m : Ck) * p.res (R.gVal - g0Val R) = (k : Ck) *
          (wdivFun (red inp).C (resDivOf F2 (red inp)).2.1 (resDivOf F2 (red inp)).2.2 P : Ck) := h1
      have h2 : (p.φ (embR R aEl)).order = (k : ℤ) * D P :=
        hk.2 aEl (D P) hprin.1 (by rw [hprin.2 P, hEP, zero_sub])
      rw [h2, hDP, ← hadef]
      exact tail_arith hmne hNne h1
    · push Not at hseen
      have hq : ∀ b : FF (red inp).C, b ≠ 0 → (p.φ (embR R b)).order = 0 := hseen
      rw [res_unseen₀ R p hq, hq aEl hprin.1, Int.cast_zero, mul_zero]
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  have hexp : R.gVal - algebraMap ℚ L a * Differential.logDeriv (embR R aEl) -
      (g0Val R - (R.eval 0 (ratV2 (red inp)))′) =
      (R.eval 0 (ratV2 (red inp)))′ + ((R.gVal - g0Val R) +
        algebraMap Ck L (-(algebraMap ℚ Ck a)) * ((embR R aEl)′ / embR R aEl)) := by
    rw [map_neg, ← RingHom.comp_apply, hcomp, Differential.logDeriv]
    ring
  rw [hexp, DPlace.res_add, DPlace.res_deriv, DPlace.res_add, DPlace.res_const_mul,
    p.res_logDeriv hu0, key]
  ring

/-- The checked support and certificate behind `ratTail2`'s block. -/
lemma ratTail_prin {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (N : ℕ) (hN : 1 ≤ N)
    (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) = some pc) :
    checkSuppP (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) = true ∧
    checkPrinP (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)
      (Mults.zeroOn (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)))) pc = true := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  have hs := checkSuppP_resDivOf F2 hS' hd'
  have hm := checkMults_resDivOf F2 (red inp)
  obtain ⟨hs0, hm0', -⟩ := wdivFun_fibreOfN F2 (red inp).C hS' (resDivOf F2 (red inp)).2.1 hs
    (resDivOf_fib _ _) (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))
    (by unfold precN; nlinarith) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)
  have hs' : checkSuppP (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) = true := hs0
  have hm' : checkMults (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) =
      checkMults (resDivOf F2 (red inp)).2.1 (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) := hm0'
  have hmN' : checkMults (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) = true := by
    rw [hm']; exact checkMults_smul _ hm
  exact ⟨hs', (prinOf_spec (red inp).C hS' _ hs' _ hmN'
    (precP_supportN F2 (red inp).C hS' (resDivOf F2 (red inp)).2.1 (resDivOf_inf _ _) _)).1 pc hpc⟩

/-- **`ratTail2`'s `notElementary` answers hold** (the upper residue factors linear). -/
theorem ratTail2_notElem {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) = some pc)
    (h : ratTail2 inp (red inp) (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) pc
      (1 / (((resDivOf F2 (red inp)).1 : ℚ) * N)) = .notElementary) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  have hS' : superM1 (red inp).C = true := hS
  obtain ⟨hs', hpcP⟩ := ratTail_prin hS hd N hN pc hpc
  unfold ratTail2 at h
  exact remTail_notElem hS hd _ R (ratTail_blocks hS' _ hs' _ _ pc hpcP _ R.toRed)
    (resFree_ratTail hS hd hU N hN pc hpc) h

end Risch.AlgC.M2
