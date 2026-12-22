import Risch.GK.C6c.SemRBTail

/-!
# ADR 0065 GK group 5 (over a constant field `K`): a `Kᵢ` log argument's order, by coordinates

Port of `Risch/GC/C6c/SemTail2.lean` (`eval_aeltOfBK_aElem`, `hu_coreC`, `rbAt_hu`) over `K`, with decisions (5)–(7)
(§28.53): the residue field `Kᵢ = NF (presField w)`, the curve over it `CM.mapC presHom inp.C`, `τ = embP` at a root `ρ`
of `Rᵢ`, the divisors indexed by `crdIdx k j`.

* `eval_aeltOfBKK_aElem`: a `prinOfC` certificate's log argument `aeltOfBKK u δ`, read at `ρ`, is the certified function
  `aElem` through `embRKK` at `τ_ρ`;
* `coordLin_coordAtK_zero`: the coordinates of `0`;
* **`hu_coreCK`**: when the certificate is for `Δ_{kj}/g_{kj}` on `resDivCK`'s support (lifted), its order at every
  `DPlace` is `(m/g_{kj})·coordⱼ(coord_k(π_ρ(res g)))` (`π_ρ` relative to `K`): over a `Kᵢ`-place `Q` it is
  `e·(Δ_{kj}/g_{kj})(Q)` (`prinOfC_sound`, `liftSuppC_spec`), which S2 over `Kᵢ` (`resDivCK_resK`) reads as the
  averaged residue's coordinate (`coordAtK_embP`); elsewhere both sides are `0` (`res_unseen_K`);
* **`rbAt_huK`**: the same for the run's outcome `rbAtC0K … i` in the final branch (`mOf`, `NOf = 1`, `gsOf`, `usOf`).

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GCInt (DPlace)
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound dover_gen DOverG)
open Risch.AlgC.M2 (scaleOf divMults degWK scaleM_divMults)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

attribute [local instance] instInhabitedAEltK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

local instance instFactMonicSRT2 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Eval

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
variable (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (ρ : Ck)
  (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0)
variable [Fact (Irreducible (presField w).poly)] [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)]

/-- A certificate's log argument at a root `ρ` is the certified function through `embRKK` at `τ_ρ`. -/
lemma eval_aeltOfBKK_aElem {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem (NF (presField w)) W)
    {B : OrderBasis (NF (presField w))} {mc : MaxCert (NF (presField w))} {Bs : OrderBasis (NF (presField w))}
    {mcs : MaxCert (NF (presField w))} {s : Risch.GC.K.WSuppK (NF (presField w)) W}
    (hs : Risch.GC.K.SuppFacts S (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) B mc Bs mcs s)
    (pc : PCert (NF (presField w))) :
    R.eval ρ (aeltOfBKK (K := K) π.natDegree w inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)) =
      embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ) (embP_presHom π w h ρ hρ)
        (Risch.GC.K.aElem (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) B s pc) := by
  show R.eval ρ (Risch.GK.M2.aeltOfK _ w _ _) = _
  rw [eval_aeltOfKK R π w h ρ hρ]
  congr 1
  have hmaxK := hs.fin
  have hD : tp (denExcept B inp.C.n inp.C.n) ≠ 0 := Risch.GC.K.toPoly_denAll_ne_zero hmaxK
  have hmul : Risch.GC.K.vecL B (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) pc.u *
      algebraMap (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
        (tp (denExcept B inp.C.n inp.C.n)) =
      Risch.GC.K.yval (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) (numPolyL B inp.C.n pc.u) :=
    Risch.GC.K.vecL_mul_den hmaxK pc.u
  have hinj := FaithfulSMul.algebraMap_injective (Polynomial (NF (presField w)))
    (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
  have hD' : algebraMap (Polynomial (NF (presField w))) (FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
      (tp (denExcept B inp.C.n inp.C.n)) ≠ 0 := (map_ne_zero_iff _ hinj).2 hD
  rw [Risch.GC.K.aElem, ← hmul, CPolynomial.toPoly_mul, map_mul]
  field_simp

include h hρ in
/-- The coordinates of `0`. -/
lemma coordLin_coordAtK_zero (hm : (tp π).Monic) (hR : ρ ∈ rootsZK Ck π) (k : ℕ) (j : Fin (ClassCBase.d K)) :
    coordLin j (Risch.GK.M2.coordAtK (K := K) π.natDegree ρ 0 k) = 0 := by
  have h0 : (0 : Ck) = Risch.GK.M2.embP π w h ρ hρ 0 := (map_zero _).symm
  rw [h0, Risch.GK.M2.coordAtK_embP π w h ρ hρ hm hR]
  exact crdKQ_zero π w h hm ρ hρ k j

end Eval

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]

section Hu

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- The core of `hu_coreCK` (and of genus ≥ 1's, with `N`), for any factor `π` and any function `a` certified for
`N·(Δ/g)`, with S2 at `π`'s coordinate `(k, j)`. -/
lemma hu_core_auxK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) (R : AlgRealK inp Ck L) (π : Poly K)
    (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)] (hm : (tp π).Monic) (ρ : Ck)
    (hR : ρ ∈ rootsZK Ck π) (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0) {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} (Δ : Mults) (k : ℕ) (j : Fin (ClassCBase.d K)) (N : ℕ)
    (hS2 : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e → ∃ b : NF (presField w),
        τ b = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res R.gVal) ∧
        (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w b k j =
          (e : ℚ) * (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s Δ Q : ℚ))
    (a : FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (ha0 : a ≠ 0)
    (hval : ∀ Q, Risch.GC.K.Place.val _ Q a = WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun
      (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s (divMults (scaleOf Δ) Δ) Q))) (p : DPlace Ck L) :
    ((scaleOf Δ : ℕ) : ℚ) * ((p.φ (embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ)
        (embP_presHom π w h ρ hρ) a)).order : ℚ) =
      (m : ℚ) * (N : ℕ) * coordLin j (Risch.GK.M2.coordAtK (K := K) π.natDegree ρ
        (Risch.GK.M2.avgOverF K ρ (p.res R.gVal)) k) := by
  classical
  have hτθ : Risch.GK.M2.embP π w h ρ hρ (NF.ofCPoly w.θ) = ρ := Risch.GK.M2.embP_θ π w h ρ hρ
  by_cases hsee : ∃ z : FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C), z ≠ 0 ∧
      (p.φ (embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ) (embP_presHom π w h ρ hρ) z)).order
        ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dover_gen _ (Risch.GK.M2.embP π w h ρ hρ)
      (embRKK_C (Risch.GK.M2.presHom π w h) R _ (embP_presHom π w h ρ hρ)) p hsee
    have hord := hQ.2 a _ ha0 (hval Q)
    obtain ⟨b, hb, hmb⟩ := hS2 _ (embP_presHom π w h ρ hρ) p Q e hQ
    rw [hτθ] at hb
    rw [hord, ← hb, Risch.GK.M2.coordAtK_embP π w h ρ hρ hm hR b k]
    have hsc : Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s Δ Q =
        (scaleOf Δ : ℤ) * Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s
          (divMults (scaleOf Δ) Δ) Q := by
      conv_lhs => rw [← scaleM_divMults Δ]
      exact Risch.GC.K.wdivFun_scaleM _ _ _ _ Q
    have hcl : coordLin j (Risch.GK.M2.crdK (K := K) π.natDegree w b k) =
        Risch.GK.C6a.crdKQ (K := K) π.natDegree w b k j := rfl
    rw [hcl]
    rw [hsc] at hmb
    push_cast at hmb ⊢
    linear_combination (-(N : ℚ)) * hmb
  · push Not at hsee
    have hq0 : ∀ z : FF inp.C, z ≠ 0 → (p.φ (phiK R hC z)).order = 0 := fun z hz => by
      rw [← embRKK_bcMap (Risch.GK.M2.presHom π w h) R _ (embP_presHom π w h ρ hρ) hC z]
      exact hsee _ ((_root_.map_ne_zero _).2 hz)
    rw [hsee a ha0, res_unseen_K R hC p hq0]
    have h0 : Risch.GK.M2.avgOverF K ρ (0 : Ck) = 0 := by
      rw [← map_zero (algebraMap K Ck), Risch.GK.M2.avgOverF_algebraMap]
    rw [h0, coordLin_coordAtK_zero π w h ρ hρ hm hR k j]
    simp

/-- **The order of a certificate's log argument over `K`** (`hu_coreC` over `K`, per coordinate `(k, j)`). -/
theorem hu_coreCK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (w : PresW) (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs)) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (N : ℕ) (pc : PCert (NF (presField w)))
    (hpc : prinOfC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (CM.mapB (Risch.GK.M2.presHom _ w h) B)
      (CM.mapMC (Risch.GK.M2.presHom _ w h) mc) (CM.mapB (Risch.GK.M2.presHom _ w h) Bi) δ
      (liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s N)
      (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
        (mDs.getD (Risch.GK.C6a.crdIdx k j) default)) = some pc)
    (R : AlgRealK inp Ck L) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) (p : DPlace Ck L) :
    ((scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfBKK (K := K) ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
          w inp.C.n (CM.mapB (Risch.GK.M2.presHom _ w h) B) pc.u
          (piPow ((liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s N).fins.map (·.π)) pc.aexp)))).order : ℚ) =
      (m : ℚ) * (1 : ℕ) * coordLin j (Risch.GK.M2.coordAtK (K := K)
        ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ρ
        (Risch.GK.M2.avgOverF K ρ (p.res R.gVal)) k) := by
  classical
  have hmem : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
      Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmonπ, hirrπ⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have : Fact (Irreducible (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))) := ⟨hirrπ⟩
  have hπ0 : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hmonπ; exact Polynomial.not_monic_zero hmonπ
  have hρ' := Risch.GK.M2.cval_of_mem_rootsZ hπ0 hρ
  obtain ⟨Bs, mcs, hf, -⟩ := Risch.GK.C4.inf_setting (C := inp.C) hC.hn hC.hl
  have hsF := suppFacts_runK hA hC.hn hC.hl hd i w h hs hf
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec _ _ s hsF N
  obtain ⟨D, E, hD, hE, hPr⟩ := prinOfC_sound _ _ _ _ _ _ _ δ _ hs' _ pc hpc
  rw [eval_aeltOfBKK_aElem R _ w h ρ hρ' _ hs' pc]
  exact hu_core_auxK hC R _ w h hmonπ ρ hρ hρ' _ k j 1
    (fun τ hτ p Q e hpQ => (resDivCK_resK hC hA hd i hi w h hs R τ hτ p Q e hpQ).2 k hk j) _ hPr.1
    (fun Q => by rw [hPr.2 Q, congrFun hE Q, Risch.GC.C6c.wdivFun_zeroOnK, congrFun hD Q, hw]; simp) p

/-- **The run's outcome on a nonlinear factor, in the final branch** (`rbAt_hu` over `K`): each coordinate's log
argument has order `(mOf·NOf/g_{kj})·coordⱼ(coord_k(π_ρ(res g)))` at every `DPlace` and root `ρ` of `Rᵢ`. -/
theorem rbAt_huK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .noOrder)
    (hnp : rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .notPrin) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (R : AlgRealK inp Ck L) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) (p : DPlace Ck L) :
    (((rbAtC0K inp B mc Bi δ (remC inp B mc) i).gsOf.getD (Risch.GK.C6a.crdIdx k j) 1 : ℕ) : ℚ) *
        ((p.φ (R.eval ρ ((rbAtC0K inp B mc Bi δ (remC inp B mc) i).usOf.getD (Risch.GK.C6a.crdIdx k j)
          default))).order : ℚ) =
      ((rbAtC0K inp B mc Bi δ (remC inp B mc) i).mOf : ℚ) * ((rbAtC0K inp B mc Bi δ (remC inp B mc) i).NOf : ℚ) *
        coordLin j (Risch.GK.M2.coordAtK (K := K)
          ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ρ
          (Risch.GK.M2.avgOverF K ρ (p.res R.gVal)) k) := by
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
    · simp only [Risch.GK.M2.RBOut.usOf, Risch.GK.M2.RBOut.gsOf, Risch.GK.M2.RBOut.mOf, Risch.GK.M2.RBOut.NOf]
      have hlenD := resDivCK_length inp.C B mc (remC inp B mc) i _ hc.2 hr
      have hkD : Risch.GK.C6a.crdIdx k j < mDs.length := by
        rw [hlenD]; unfold Risch.GK.C6a.crdIdx; have := j.2; nlinarith
      rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getElem_map, List.getElem_map]
      have hsome := List.all_eq_true.1 hall _ (List.getElem_mem (by simpa using hkD))
      rw [List.getElem_map, List.getElem_map] at hsome
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨pc', hpc', rfl⟩ := Option.map_eq_some_iff.1 hpc
      rw [hpc]
      simp only [Option.getD_some]
      have hmk : mDs[Risch.GK.C6a.crdIdx k j] = mDs.getD (Risch.GK.C6a.crdIdx k j) default :=
        (List.getD_eq_getElem _ _ hkD).symm
      rw [hmk] at hpc' ⊢
      exact hu_coreCK hC hA hd i hi _ hc.2 hr k hk j _ pc' hpc' R ρ hρ p
    · exact absurd rfl hnp
  · exact absurd h2 (by omega)
  · exact absurd rfl hno

end Hu

end Risch.GK.C6c
