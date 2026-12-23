import Risch.GK.C6c.SemResKK5

/-!
# ADR 0065 GK group 5 (over a constant field `K`): under an elementary integral at genus `0`, no factor is `notPrin`

Port of `Risch/GC/C6c/SemSound4.lean`'s `rbAt_ne_notPrin` (E5) over `K`, with decision (5): a factor's divisors are
indexed by `idx = crdIdx (idx / d) (idx % d)` (`deg Rᵢ · d` of them), each handled by `rbGateKK` (the degree gate)
and `rbPrinKK` (`prinOfC` answers on the support lifted to the run's `Nm`). Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GC.C6c (precNC prinOfC liftSuppC)
open Risch.AlgC.M2 (scaleOf divMults degWK)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

lemma le_foldl_max_initK (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons y l ih => rw [List.foldl_cons]; exact le_trans (le_max_left a y) (ih _)

lemma le_foldl_maxK {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max_initK _ _)
    · exact ih hx _

/-- Every index below `n·d` is a coordinate index `crdIdx k j`, `k < n`. -/
lemma exists_crdIdx {n idx : ℕ} (h : idx < n * ClassCBase.d K) :
    ∃ k < n, ∃ j : Fin (ClassCBase.d K), Risch.GK.C6a.crdIdx k j = idx := by
  have hd : 0 < ClassCBase.d K := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; omega
  refine ⟨idx / ClassCBase.d K, (Nat.div_lt_iff_lt_mul hd).2 h, ⟨idx % ClassCBase.d K, Nat.mod_lt _ hd⟩, ?_⟩
  unfold Risch.GK.C6a.crdIdx
  exact (Nat.div_add_mod' idx _)

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **E5 over `K`: under an elementary integral at genus `0`, no factor is `notPrin`.** -/
theorem rbAt_ne_notPrinK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hg : C5c.genusC δ = 0)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (R : AlgRealK inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    (rbAtC0K inp B mc Bi δ (remC inp B mc) i).isNotPrin = false := by
  unfold rbAtC0K
  dsimp only
  split_ifs with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) :=
      ⟨irr_mapC_of_acceptK _ hA⟩
    obtain ⟨Bs, mcs, hf, -⟩ := Risch.GK.C4.inf_setting (C := inp.C) hC.hn hC.hl
    unfold rbFactorC0K
    dsimp only
    rcases hr : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i _ hc.2 with _ | ⟨m, s, mDs⟩
    · rfl
    dsimp only
    have hlen := resDivCK_length inp.C B mc (remC inp B mc) i _ hc.2 hr
    have hcrd : ∀ Δ ∈ mDs, ∃ k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree,
        ∃ j : Fin (ClassCBase.d K), Δ = mDs.getD (Risch.GK.C6a.crdIdx k j) default := by
      intro Δ hΔ
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hΔ
      obtain ⟨k, hk, j, hkj⟩ := exists_crdIdx (hlen ▸ hidx)
      exact ⟨k, hk, j, by rw [hkj, List.getD_eq_getElem _ _ hidx]⟩
    split_ifs with hdeg hall
    · exfalso
      obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 hdeg
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
      obtain ⟨k, hk, j, rfl⟩ := hcrd Δ hΔ
      have h0 := rbGateKK R hC hA hd i hi _ hc.2 hr hf k hk j hel
      dsimp only at hne
      rw [h0] at hne
      simp at hne
    · rfl
    · exfalso
      apply hall
      refine List.all_eq_true.2 fun x hx => ?_
      obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hx
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
      obtain ⟨k, hk, j, hkj⟩ := hcrd Δ hΔ
      have hle : precNC (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C) (CM.mapB (Risch.GK.M2.presHom _ _ hc.2) B)
          (CM.mapB (Risch.GK.M2.presHom _ _ hc.2) Bi) δ s (divMults (scaleOf Δ) Δ) ≤
          ((mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)).map fun gd =>
            precNC (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C) (CM.mapB (Risch.GK.M2.presHom _ _ hc.2) B)
              (CM.mapB (Risch.GK.M2.presHom _ _ hc.2) Bi) δ s gd.2).foldl max 0 :=
        by
          apply le_foldl_maxK
          exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨Δ, hΔ, rfl⟩, rfl⟩
      rw [hkj] at hle ⊢
      have h := rbPrinKK R hC hA hd hone hg i hi _ hc.2 hr hf k hk j hel _ hle
      simpa using h
  · rfl
  · rfl

end Risch.GK.C6c
