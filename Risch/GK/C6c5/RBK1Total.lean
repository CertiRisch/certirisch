import Risch.GK.C6c5.RBK1Exits
import Risch.Algebraic.Generic.AlgC.M1.PrinDefs
import Risch.Algebraic.Generic.AlgC.M2.B2
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.AlgC.M2.RB.RBNotElemAux

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the root-block run at genus ≥ 1 never refuses

Port of the root-block half of `Risch/GC/C6c5/Refused.lean` over `K`:

* `resDivCK_checkMults`: every divisor `resDivCK` returns passes `checkMults` on its support (`bcSupp` along
  `presHom`): the averaged readings are aligned with the base-changed places (`length_avgInfK`, by the shared filter of
  `avgInfK` and `b2_H`), fibre by fibre (`forall₂_of_mapM`, `List.rel_flatten`); ℚ's `checkMults_mDsC`;
* `rbFactorC1K_ne_noOrder`: `resDivCK_isSome`, `inf_setting`, and per coordinate S5 `ordAtC_isSome` (the pair passes
  `checkMaxAt`, mapped; `resDivCK_checkMults` with `checkMults_divMults`; the passed degree gate; `mc.one.length ≤ n`,
  a hypothesis: `absIrrDecide`'s answers have it);
* `rbAtC1K_ne_noOrder`, **`rbBranchC1K_ne_refused`**, **`logBranchC1K_ne_refused`** (with `ratBranchC1Ks_ne_refused`;
  it takes the run's `hacc` and discharges `hone` by `absIrrDecide_one_length`).

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK Risch.GK.GCInt Polynomial
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-! ## List helpers -/

lemma forall₂_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by
    have : r = [] := (Option.some.inj h).symm
    subst this; exact List.Forall₂.nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    rcases hfa : f a with _ | b
    · rw [hfa] at h; cases h
    rcases hl : l.mapM f with _ | r'
    · rw [hfa, hl] at h; cases h
    rw [hfa, hl] at h
    cases h
    exact List.Forall₂.cons hfa (forall₂_of_mapM hl)

lemma zip_map_self' {α γ : Type} (l : List α) (g : α → γ) : l.zip (l.map g) = l.map fun a => (a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma map_zip_fst {α β γ : Type} {l₁ : List α} {l₂ : List β} (F : α → γ) (h : l₁.length ≤ l₂.length) :
    (l₁.zip l₂).map (fun a => F a.1) = l₁.map F := by
  conv_rhs => rw [← List.map_fst_zip h]
  rw [List.map_map]; rfl

/-! ## The divisors are aligned with the base-changed places -/

section Align

variable {K L : Type} [Field K] [DecidableEq K] [CharZero K] [Field L] [DecidableEq L] [CharZero L] [Inhabited L]
  (φ : K →+* L) (Fs : Risch.AlgC.FactorSystem L) {W W₀ : Type} [Inhabited W] [Inhabited W₀]
  (S : Risch.AlgC.IrrCertSystem L W)

lemma length_avgInfK (z : Risch.GC.K.FibreWK K W₀) (rs : List (Poly K)) (zs : List ℤ) (πj : Poly L)
    (hrs : rs.length = z.places.length) (hzs : zs.length = z.places.length) :
    (Risch.GK.M2.avgInfK φ Fs z rs πj).length = ((Risch.GK.BC.b2_H φ S Fs (z, zs) πj).map Prod.fst).length := by
  simp only [Risch.GK.M2.avgInfK, Risch.GK.BC.b2_H, List.length_map, List.length_flatMap]
  exact (congrArg List.sum (map_zip_fst (fun w : Risch.GC.K.PlaceWK K W₀ =>
      ((Risch.GK.BC.b2_facs Fs (CM.pm φ w.μ)).filter fun μk =>
        decide (Risch.GK.BC.b2_piOf φ Fs z.π w.α μk = πj)).length) (le_of_eq hrs.symm))).trans
    (congrArg List.sum (map_zip_fst _ (le_of_eq hzs.symm))).symm

end Align

section Check

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **Every divisor `resDivCK` returns passes `checkMults`** on its support (ℚ's `checkMults_mDsC`). -/
theorem resDivCK_checkMults (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hr : Risch.GK.C6a.resDivCK C B mc R i w h = some (m, s, mDs)) :
    ∀ Δ ∈ mDs, Risch.GC.K.checkMults (K := NF (presField w)) s Δ = true := by
  set ι := Risch.GK.M2.presHom _ w h
  set Fs := Risch.GK.C4.FDk (presField w)
  set S : Risch.AlgC.IrrCertSystem (NF (presField w)) Unit := Fs.toIrrCert
  unfold Risch.GK.C6a.resDivCK at hr
  dsimp only at hr
  rcases hsk : Risch.GK.C6a.suppK C B mc R with _ | ⟨Bs', mcs, s'⟩
  · rw [hsk] at hr; cases hr
  rw [hsk] at hr
  dsimp only at hr
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Option.map_eq_some_iff] at hr
  obtain ⟨avg, ⟨avgN, havgN, rfl⟩, avgI, havgI, hEq⟩ := hr
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨-, rfl, rfl⟩ := hEq
  -- the finite fibres
  have hF : List.Forall₂ (fun (fw : Risch.GC.K.FibreWK (NF (presField w)) Unit) (a : List (NF (presField w))) =>
      a.length = fw.places.length) (Risch.GK.BC.bcSupp ι S Fs C mc mcs s').fins avgN.flatten := by
    have hfins : (Risch.GK.BC.bcSupp ι S Fs C mc mcs s').fins = (s'.fins.map fun z =>
        (Risch.GK.BC.b2_facs Fs (CM.pm ι z.π)).map fun πj =>
          (⟨πj, (Risch.GK.BC.b2_H ι S Fs (z, z.places.map fun _ => (0 : ℤ)) πj).map Prod.fst,
            Risch.GK.BC.sepFK ι Fs C.n (CM.mapMC ι mc) (z, z.places.map fun _ => (0 : ℤ)) πj⟩ :
            Risch.GC.K.FibreWK (NF (presField w)) Unit)).flatten := by
      simp only [Risch.GK.BC.bcSupp, Risch.GK.BC.b2_G, Risch.GK.BC.zeroOnK]
      rw [zip_map_self', List.flatMap_map, List.map_flatMap, List.flatten_eq_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun z _ => ?_
      rw [List.map_map]; rfl
    rw [hfins]
    refine List.rel_flatten ?_
    have h2 := forall₂_of_mapM havgN
    rw [List.forall₂_map_left_iff]
    refine h2.imp fun z rsz hz => ?_
    have h3 := forall₂_of_mapM hz
    rw [List.forall₂_map_left_iff]
    refine h3.imp fun πj a ha => ?_
    simp only [Risch.GK.C6a.avgFinC, Option.map_eq_some_iff] at ha
    obtain ⟨rs, hrs, rfl⟩ := ha
    exact length_avgInfK ι Fs S z rs _ πj (forall₂_of_mapM hrs).length_eq.symm (by simp)
  have hI : avgI.length = (Risch.GK.BC.bcSupp ι S Fs C mc mcs s').inf.places.length := by
    simp only [Risch.GK.C6a.avgInfC, Option.map_eq_some_iff] at havgI
    obtain ⟨rs, hrs, rfl⟩ := havgI
    simp only [Risch.GK.BC.bcSupp, Risch.GK.BC.zeroOnK]
    exact length_avgInfK ι Fs S s'.inf rs _ _ (forall₂_of_mapM hrs).length_eq.symm (by simp)
  intro Δ hΔ
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hΔ
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hF
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map]
  refine ⟨⟨hlen.symm, fun fm hfm => ?_⟩, hI⟩
  rw [List.zip_map_right, List.mem_map] at hfm
  obtain ⟨p, hp, rfl⟩ := hfm
  simpa [Prod.map] using hzip hp

end Check

/-! ## Totality -/

section Total

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

/-- **A nonlinear factor's run never answers `noOrder`** on an accepted curve of valid shape with `den ≠ 0` and
`mc.one.length ≤ n`. -/
theorem rbFactorC1K_ne_noOrder (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (hone : mc.one.length ≤ inp.C.n) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true) :
    rbFactorC1K inp B mc Bi mci δ hA hn hl hd i w h ≠ .noOrder := by
  intro ho
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  have := Risch.GK.M2.fact_presField _ w h
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  have hRd : (remC inp B mc).d ≠ 0 := fun h0 => hVm.ne_zero (by
    show CPolynomial.toPoly (remC inp B mc).d = 0; rw [h0]; rfl)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
    (resDivCK_isSome inp.C B mc hB hn hl (remC inp B mc) hR hVm i w h)
  obtain ⟨Bs, mcs, hf, -⟩ := Risch.GK.C4.inf_setting (C := inp.C) hn hl
  have hcs := Risch.GK.C4.checkSupp_resSuppK hB hn hl (remC inp B mc) hRd hf
  have hBs : checkMaxAt inp.C.atInf Bs mcs = true := by
    have h' := hcs
    simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.2
  unfold rbFactorC1K at ho
  dsimp only at ho
  split at ho
  · rename_i hnone; rw [hx] at hnone; cases hnone
  rename_i m s mDs hr
  split at ho
  · cases ho
  rename_i hds
  split at ho
  · rename_i hfn; rw [hf] at hfn; cases hfn
  rename_i Bs' mcs' hf'
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
  split at ho
  · split at ho <;> cases ho
  rename_i hall
  apply hall
  refine List.all_eq_true.2 fun y hy => ?_
  obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hy
  obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
  have hm := Risch.AlgC.M2.checkMults_divMults s Δ (Risch.AlgC.M2.scaleOf Δ)
    (resDivCK_checkMults inp.C B mc (remC inp B mc) i w h hr Δ hΔ)
  have hdeg : Risch.AlgC.M2.degWK s (Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ) = 0 := by
    simp only [Bool.not_eq_true, List.any_eq_false] at hds
    simpa using hds _ (List.mem_map.2 ⟨Δ, hΔ, rfl⟩)
  have hBsK : checkMaxAt (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).atInf
      (CM.mapB (Risch.GK.M2.presHom _ w h) Bs) (CM.mapMC (Risch.GK.M2.presHom _ w h) mcs) = true := by
    rw [CM.checkMaxAt_atInf_map]; exact hBs
  have honeK : (CM.mapMC (Risch.GK.M2.presHom _ w h) mc).one.length ≤
      (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).n := by
    simp only [CM.mapMC, CM.mapC, CM.LM, List.length_map]; exact hone
  have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK) :=
    ⟨irr_mapC_of_acceptK (Risch.GK.M2.presHom _ w h) hA⟩
  have := (baseSearchK (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (mapC_shape _ hn hl).1 (mapC_shape _ hn hl).2
    (checkAccept_runK (Risch.GK.M2.presHom _ w h) hA)).hw
  have : Fact (Irreducible (CM.mapC (baseSearchK (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (mapC_shape _ hn hl).1
      (mapC_shape _ hn hl).2 (checkAccept_runK (Risch.GK.M2.presHom _ w h) hA)).ι
      (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C)).toPolyK) :=
    ⟨irr_mapC_of_acceptK _ (checkAccept_runK (Risch.GK.M2.presHom _ w h) hA)⟩
  exact Risch.GC.C6c.D5.ordAtC_isSome _ _ _ _ _ _ _ _ _ _ _ _ hBsK hm hdeg honeK

/-- **No factor answers `noOrder`** (as `rbAtC0K_ne_noOrder`). -/
theorem rbAtC1K_ne_noOrder (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (hone : mc.one.length ≤ inp.C.n) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length) :
    rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .noOrder := by
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)
  have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  unfold rbAtC1K
  dsimp only
  by_cases h2 : 2 ≤ (Rs.getD i 0).natDegree
  · have hc : checkPres (Rs.getD i 0) (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i) = true :=
      PresComplete.complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
        (le_trans h2 (Nat.le_mul_of_pos_right _ Risch.GK.M4.P6.d_pos))
    have hok : Risch.GK.C6a.resOkC inp.C B mc (remC inp B mc) i := ⟨h2, hc⟩
    rw [dite_eq_left hok]
    exact rbFactorC1K_ne_noOrder inp hA hn hl hd hone i _ hok.2
  · rw [dite_eq_right (fun h => h2 h.1), ite_eq_left (Nat.le_of_lt_succ (Nat.lt_of_not_le h2))]
    simp

/-- **`rbBranchC1K` never refuses** on an accepted curve of valid shape with `den ≠ 0` and `mc.one.length ≤ n`. -/
theorem rbBranchC1K_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (hone : mc.one.length ≤ inp.C.n)
    (why : Risch.AlgC.AlgRefuse) : rbBranchC1K inp B mc Bi mci δ hA hn hl hd ≠ .refused why := by
  intro h
  obtain ⟨-, hcore⟩ := rbBranchC1K_refused inp B mc Bi mci δ hA hn hl hd why h
  obtain ⟨hnd, hRs⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
  obtain ⟨cs, hcs, -⟩ := Risch.GK.M2.psiOf_spec _ hnd hRs
  rcases rbCoreC1K_refused inp B mc Bi mci δ hA hn hl hd hcore with hn0 | ⟨i, hi, hno⟩
  · rw [hcs] at hn0; cases hn0
  · exact rbAtC1K_ne_noOrder inp hA hn hl hd hone i hi hno

/-- **The log-part dispatch at genus ≥ 1 never refuses** on a curve `absIrrDecide` accepts with these certificates
(so `mc.one.length ≤ n`, `absIrrDecide_one_length`), `checkAccept`, of valid shape with `den ≠ 0` (C4b's branch;
`ratBranchC1Ks_ne_refused`; `rbBranchC1K_ne_refused`). -/
theorem logBranchC1K_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (why : Risch.AlgC.AlgRefuse) : logBranchC1K inp B mc Bi mci δ hA hn hl hd ≠ .refused why := by
  unfold logBranchC1K
  split_ifs with hz hr
  · exact residueFreeC_ne_refused inp B mc δ why
  · exact ratBranchC1Ks_ne_refused inp hacc hA hn hl hd hr why
  · exact rbBranchC1K_ne_refused inp hA hn hl hd (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc) why

end Total

end Risch.GK.C6c
