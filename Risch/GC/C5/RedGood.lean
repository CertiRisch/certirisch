import Risch.GC.C5.RedAccept

/-!
# ADR 0065 C5a-S2: `checkAccept` transfers to `𝔽_q`, and `q ∤ badBound` gives good reduction
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma lc_num_ne_zero_ne {a : Poly ℚ} (h : (((tp a).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0) : a ≠ 0 := by
  rintro rfl; apply h; simp

theorem checkAccept_red {C : Curve ℚ} {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hC : IC q C) (hlc : LcUnit q C) (hB : IB q B) (hBi : IB q Bi) (hmc : IMC q mc) (hmci : IMC q mci)
    (hden : ∀ j < C.n, rc q (lget B.den j) ≠ 0) (hdenI : ∀ j < C.n, rc q (lget Bi.den j) ≠ 0)
    (hdet : rc q (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n) ≠ 0)
    (hdetI : rc q (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (Bi.num.getD j []) i) C.n) ≠ 0)
    (hlcp : (((tp mc.p).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0)
    (hlcpI : (((tp mci.p).leadingCoeff.num.natAbs : ℕ) : ZMod q) ≠ 0)
    (hw : rc q mc.w ≠ 0)
    (h : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    Risch.GC.AC.checkAccept (rcC q C) (rcB q B) (rcMC q mc) (rcB q Bi) (rcMC q mci) δ = true := by
  simp only [Risch.GC.AC.checkAccept, checkMax, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hw0⟩, -⟩, hMI⟩, hX⟩, hδl⟩, hδ0⟩, hδp⟩, h00⟩, h0r⟩, hrel⟩ := h
  have hn : (rcC q C).n = C.n := rfl
  have hI : C.atInf.n = C.n := rfl
  have hX' : mci.p = pXK := by simpa using hX
  have hBn : ∀ j, (rcB q B).num.getD j [] = rcL q (B.num.getD j []) := fun j => getD_rcM q B.num j
  have hBin : ∀ j, (rcB q Bi).num.getD j [] = rcL q (Bi.num.getD j []) := fun j => getD_rcM q Bi.num j
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact checkMaxAt_red q hC hB hmc hden hdet (lc_num_ne_zero_ne q hlcp) hlcp hM
  · have := natDegree_rc_le q mc.w
    simp only [beq_iff_eq] at hw0 ⊢
    change CPolynomial.natDegree (rc q mc.w) = 0
    omega
  · exact bne_zero_rc q hw
  · rw [atInf_rc q hlc]
    exact checkMaxAt_red q (IC_atInf q hC) hBi hmci hdenI hdetI (lc_num_ne_zero_ne q hlcpI) hlcpI hMI
  · change (rc q mci.p == pXK) = true
    rw [hX', show (pXK : Poly ℚ) = pXK ^ 1 from (pow_one _).symm, rc_X, pow_one]; exact beq_self_eq_true _
  · exact hδl
  · exact hδ0
  · exact hδp
  · rw [hBn, lget_rcL, show (rcB q B).den = rcL q B.den from rfl, lget_rcL]
    exact beq_rc q h00
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h0r ⊢
    intro r hr
    rcases h0r r hr with h | h
    · exact Or.inl h
    · right; rw [hBn, lget_rcL, h, rc_zero]
  · simp only [List.all_eq_true, List.mem_range] at hrel ⊢
    intro j hj
    rw [infExp_rc q hlc, hn, hBn, hBin, show (rcB q B).den = rcL q B.den from rfl,
      show (rcB q Bi).den = rcL q Bi.den from rfl, lget_rcL, lget_rcL]
    exact deltaRelJ_rc q (IL_getD q hB.1 j) (lget_mem q hB.2 j) (IL_getD q hBi.1 j) (lget_mem q hBi.2 j)
      (hrel j hj)

end Risch.GC.C5
