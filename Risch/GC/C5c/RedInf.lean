import Risch.GC.C5c.RedCorr

/-!
# ADR 0065 C5c-3, S2: the inequality in the chart at infinity (§19.24)

Setup: the reduced certificate at infinity (`red_cert_inf`: the table and the `one` vector of `mci` reduce to those of
the reduced certificate), and the unit of the lattice `⊕ ℤ_(p)[t]·Biⱼ` (`one_inf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Setup

variable (q : ℕ) [Fact q.Prime]

lemma redMC_one {c : MaxCert ℚ} {c' : MaxCert (ZMod q)} (h : redMC q c = some c') : redL q c.one = some c'.one := by
  unfold redMC at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

lemma lget_rcL (l : List (Poly ℚ)) (j : ℕ) : lget (rcL q l) j = rc q (lget l j) := by
  simp only [lget, rcL, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [rc_zero]

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- **The reduced certificate at infinity.** -/
theorem red_cert_inf (hg : goodRedC q C B mc Bi mci δ = true) :
    ∃ mc' mci' : MaxCert (Kbar q),
      AC.checkAccept (redCurve q C) (redBasis q B) mc' (redBasis q Bi) mci' δ = true ∧
      (∀ i j k : ℕ, tp (m3 mci' i j k) = redK q (tp (m3 mci i j k))) ∧
      (∀ j, tp (lget mci'.one j) = redK q (tp (lget mci.one j))) ∧ IL q mci.one := by
  have hI := goodRedC_integral q hg
  unfold goodRedC at hg
  rcases hC : redC q C with _ | C' <;> rcases hB : redB q B with _ | B' <;> rcases hmc : redMC q mc with _ | mc'' <;>
    rcases hBi : redB q Bi with _ | Bi' <;> rcases hmci : redMC q mci with _ | mci'' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at hg
  have hm'' : mci''.m = rc3 q mci.m := by
    have := redMC_m q hmci
    rw [redM3_eq q hI.2.2.2.2.1] at this
    exact (Option.some.inj this).symm
  have hone := redMC_one q hmci
  have hIone : IL q mci.one := IL_of_redL q hone
  have hone'' : mci''.one = rcL q mci.one := by
    rw [redL_eq q hIone] at hone; exact (Option.some.inj hone).symm
  refine ⟨CM.mapMC (algebraMap (ZMod q) (Kbar q)) mc'', CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci'', ?_, ?_, ?_,
    hIone⟩
  · simp only [redCurve, redBasis, hC, hB, hBi]
    rw [AC.checkAccept_map]; exact hg
  · intro i j k
    rw [CM.m3_map, m3_eq_of_m (c' := rcMC q mci) (by rw [hm'']; rfl), m3_rc, tp_pm_rc]
  · intro j
    rw [show (CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci'').one = CM.LM (algebraMap (ZMod q) (Kbar q)) mci''.one
      from rfl, CM.lget_LM, hone'', lget_rcL, tp_pm_rc]

end Setup

/-! ## The unit of a lattice, from the certificate's `one` -/

section One

variable {q : ℕ} [Fact q.Prime]
  {D : Curve ℚ} [Nontrivial (FF D)] {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {D' : Curve (Kbar q)} [Nontrivial (FF D')] {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

lemma sum_range_eq_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range n, f j = ∑ j : Fin n, f j := (Fin.sum_univ_eq_sum_range f n).symm

/-- `1 = LamF (one)` and `1 = LamK (one)`. -/
theorem one_lattice (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hone : ∀ j, tp (lget c'.one j) = redK q (tp (lget c.one j))) (hI : IL q c.one) :
    ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1 := by
  refine ⟨fun j => tp (lget c.one j), fun j k => ?_, ?_, ?_⟩
  · have hmem : lget c.one j ∈ PI q := by
      unfold lget
      rw [List.getD_eq_getElem?_getD]
      cases h : c.one[(j : ℕ)]? with
      | none => exact (PI q).zero_mem
      | some a => exact hI a (List.mem_of_getElem? h)
    exact coeff_mem_of_PI q hmem k
  · have h1 := hf.order.one
    rw [sum_range_eq_fin] at h1
    rw [h1, LamF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← KR.bv_eq_elem hf]
    rfl
  · have h1 := hf'.order.one
    rw [sum_range_eq_fin] at h1
    rw [LamK_eq hn, h1, ← (finCongr hn.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← KR.bv_eq_elem hf', ← hone]
    rfl

end One

end Risch.GC.C5c
