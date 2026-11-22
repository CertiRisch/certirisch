import Risch.GCInt.ResInf

/-!
# ADR 0032 stage GI2: GI-S4's family and its residues

The family of places of `L` used by GI-S4 (Decisions 4), as a predicate `GReal.Fam c`:
* every place where `x` has no pole (this contains the Hensel places off the listed fibres and the
  witnessed places of the listed finite fibres);
* every witnessed place over `∞`: G2's expansion of a place witness of S9's fibre, under an embedding
  `θ ↦ θⱼ ∈ Ck`, composed with `phiInf`.

`GReal.res_fam`: with the checks, `res_p(r dx) = 0` at every place of the family (Decisions 5, 6).
This is the per-place residue condition, kept apart from completeness (GI3).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **GI-S4's family** (proof-internal, Decisions 4). -/
def GReal.Fam [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (p : DPlace Ck L) : Prop :=
  NN (p.φ R.x) ∨
    ∃ w ∈ c.s.inf.places, ∃ (_ : Fact (Irreducible (tp w.μ)))
      (ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)) (θ : Ck)
      (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0),
      IsExpansion inp.C.atInf w (RingEquiv.refl _) ε ∧
      p.φ.comp R.toFF =
        ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom

lemma checkCurveG_n_pos {c : GCert} (hc : checkCurveG inp c = true) : 0 < inp.C.n := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hdeg := natDegree_toPolyK (C := inp.C) (checkCurveG_valid hc)
  by_contra h0
  have h1 : inp.C.toPolyK = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (monic_toPolyK inp.C) (by omega)
  exact (Fact.out : Irreducible inp.C.toPolyK).not_isUnit (h1 ▸ isUnit_one)

lemma checkCurveG_supp {c : GCert} (hc : checkCurveG inp c = true) :
    checkSupp inp.C c.B c.mc c.Bi c.mci c.s = true := by
  simp only [checkCurveG, Bool.and_eq_true] at hc
  exact hc.1.1.1.2

/-- **The residues on the family (Decisions 5, 6).** -/
theorem GReal.res_fam (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (hi : checkResInf inp.C c = true) :
    letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
    ∀ p : DPlace Ck L, R.Fam c p → p.res (R.eVal c.B c.hw.r) = 0 := by
  letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  intro p hp
  rcases hp with hx | ⟨w, hw, hμ, ε, θ, hθ, hε, hpε⟩
  · exact R.res_r_finite c hc hh hn p hx
  -- a witnessed place over `∞`
  have hs := checkCurveG_supp hc
  simp only [checkSupp, Bool.and_eq_true, beq_iff_eq] at hs
  have hfib := (checkFibre_spec (C := inp.C.atInf) hs.1.1.2).1 w hw
  rw [hs.1.2] at hfib
  have pc := placeCheck_of (C := inp.C.atInf) hfib
  have hd : c.hw.r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh; exact hh.1.1.2
  simp only [checkResInf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
  have hq := hi.2 (c.s.inf.places[i], c.qs[i]'(by omega))
    (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  exact R.res_r_inf (checkMaxAt_basis (checkCurveG_max hc)) (checkCurveG_n_pos hc) hd pc hε hq θ hθ p hpε

end Risch.GCInt
