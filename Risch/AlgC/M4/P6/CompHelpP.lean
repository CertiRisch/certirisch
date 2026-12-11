import Risch.AlgC.M4.P6.MusepP
import Risch.AlgC.M4.P6.DvdP
import Risch.AlgC.M4.P6.ResAlgP

/-!
# ADR 0062 P6-S5 (assembly): helpers for the rows' necessity

- `bivOfVec_smul`, `ordInf_smul`: multiplying by `q(x)` adds `q`'s order, affinely and at infinity.
- `ofENat_le_ofENat`: `ofENat` reflects the order.
- `prinP_b_ne_zero`: a `PrinP` witness `b` is nonzero.
- `qD_at_pt`: at the reduction of a point over a listed finite place, `ord(q̄) + N·D̄ = e·a + N·m ≥ 0`.
- `domP`: `q̄` clears `N·D̄` at every affine point of `C̄` (the plane `dom_affK3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv bVec denExp ceilPos)
open Risch.AlgC.M3 (PtK3 ordInfDatum evalBr)

section Gen

variable {L : Type} [Field L]

lemma bivOfVec_smul {n : ℕ} (q : L[X]) (b : Fin n → L[X]) :
    bivOfVec (fun k => q * b k) = Polynomial.C q * bivOfVec b := by
  rw [bivOfVec, bivOfVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, mul_assoc]

lemma evalBr_cstK {n : ℕ} (hn : 1 ≤ n) (q : L[X]) (B : LaurentSeries L × LaurentSeries L) :
    evalBr (cstK n q) B = q.eval₂ (HahnSeries.C : L →+* LaurentSeries L) B.1 := by
  rw [evalBr, Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun j _ hj => by
    rw [cstK, if_neg (fun h => hj (Fin.ext h)), eval₂_zero, zero_mul]) (by simp)]
  simp [cstK]

lemma evalBr_smul {n : ℕ} (q : L[X]) (b : Fin n → L[X]) (B : LaurentSeries L × LaurentSeries L) :
    evalBr (fun k => q * b k) B = q.eval₂ (HahnSeries.C : L →+* LaurentSeries L) B.1 * evalBr b B := by
  rw [evalBr, evalBr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_mul, mul_assoc]

/-- **Multiplying by `q(x)` adds `q`'s order at infinity.** -/
lemma ordInf_smul (N : ℕ) (F : L[X][X]) (u : L) {n : ℕ} (hn : 1 ≤ n) (q : L[X]) (b : Fin n → L[X]) :
    ordInfDatum (infDatumP N F) (fun k => q * b k) u =
      ordInfDatum (infDatumP N F) (cstK n q) u + ordInfDatum (infDatumP N F) b u := by
  rw [ordInfDatum, ordInfDatum, ordInfDatum, ← HahnSeries.orderTop_mul, evalBr_smul, evalBr_cstK hn]

lemma ofENat_le_ofENat {a b : ℕ∞} (h : ofENat a ≤ ofENat b) : a ≤ b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => exact le_rfl
    | coe b =>
      change (⊤ : WithTop ℤ) ≤ ((b : ℤ) : WithTop ℤ) at h
      exact absurd h (WithTop.not_top_le_coe _)
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact le_top
    | coe b =>
      have : ((a : ℤ) : WithTop ℤ) ≤ ((b : ℤ) : WithTop ℤ) := h
      exact_mod_cast WithTop.coe_le_coe.1 this

lemma ofENat_ne_top {a : ℕ∞} (h : a ≠ ⊤) : ofENat a ≠ ⊤ := by
  induction a using ENat.recTopCoe with
  | top => exact absurd rfl h
  | coe a => exact WithTop.coe_ne_top

end Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgCH : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
/-- **`ord(q̄) + N·D̄ = e·a + N·m`** at the reduction of a point over a listed finite place. -/
theorem qD_at_pt (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true) (h : RedHypP R σ₀ C s)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal) (ξ η : 𝕂)
    (hP : OverPlσP (embσ σ₀) C (.inl v) (.inl (ξ, η))) :
    evalAt (redBivσ σ₀ C.toPoly) (Risch.JacK.rd ξ) (Risch.JacK.rd η) = 0 ∧
    ofENat (ordAff (redBivσ σ₀ C.toPoly) (Polynomial.C (qBarK R (σ₀ := σ₀) s m N)) (Risch.JacK.rd ξ)
        (Risch.JacK.rd η)) + (((N • redDivσP σ₀ C D) (.inl (Risch.JacK.rd ξ, Risch.JacK.rd η)) : ℤ) : WithTop ℤ) =
      (((((s.fins[(k : ℕ)]).places.get j).e : ℤ) * (denExp (liftS R s) m N).getD k 0 +
        N * (m.fin.getD k []).getD j 0 : ℤ) : WithTop ℤ) ∧
    0 ≤ (((s.fins[(k : ℕ)]).places.get j).e : ℤ) * (denExp (liftS R s) m N).getD k 0 +
        N * (m.fin.getD k []).getD j 0 := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hF := h.hF R hR C s
  have hsmCp : SmoothCp (bivσ σ₀ C.toPoly) := smoothCp_of_goodRed σ₀ C hC hF h.good
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨h.piInt, h.piSep, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  set w := (s.fins[(k : ℕ)]).places.get j with hwdef
  have hwm : w ∈ (s.fins[(k : ℕ)]).places := List.get_mem _ _
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := (s.fins[(k : ℕ)]).π) (w := w)
    ((checkFibre_spec (hsF.fibs _ hfw)).1 w hwm)
  have hok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, HokP R (σ₀ := σ₀) C w := fun fw' hfw' w' hw' =>
    hokP_of R hR C s hC h fw' hfw' w' hw' (monic_of_lc (placeCheck_of (S := S) (C := C) (B := B) (π := fw'.π)
      (w := w') ((checkFibre_spec (hsF.fibs fw' hfw')).1 w' hw')).μlc)
  have hmK := hmultK_of R hR C B mc Bi mci s hn hsm hF hsF h.hint hok
  obtain ⟨hπ, hξ1, hη1, hmE⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp _ hfw (h.piInt _ hfw) w hwm v hv ξ η hP
  have hDv := redDivσP_at_fin R hR C B mc Bi mci s hn hsm hF hsmCp hsF m hm h.piInt h.piSep hmK D hD k j v hv ξ η hP
  have hon : evalAt (redBivσ σ₀ C.toPoly) (Risch.JacK.rd ξ) (Risch.JacK.rd η) = 0 := by
    rw [rd_evalAtP R C.toPoly hF ξ η hξ1 hη1, hP.1, rd_zero']
  have hHm : ((C.toPoly.map (mapRingHom (embσ σ₀))).map (evalRingHom ξ)).Monic :=
    ((Risch.GC.K.toPoly_monic C).map _).map _
  have hmult : ((redBivσ σ₀ C.toPoly).map (evalRingHom (Risch.JacK.rd ξ))).rootMultiplicity
      (Risch.JacK.rd η) = w.e := by
    rw [← redP_fibreP R C.toPoly hF ξ hξ1]
    exact le_antisymm (hmK _ hfw _ hwm v hv ξ η hP)
      (hmE ▸ mult_le_red R _ hHm (intPoly_fibreP R C.toPoly hF ξ hξ1) η)
  obtain ⟨-, hFm, -⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
  have hq0 : qBarK R (σ₀ := σ₀) s m N ≠ 0 := (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
  have hk : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval (Risch.JacK.rd ξ) = 0 := by
    rw [← rd_aevalσ R hR _ (h.piInt _ hfw) ξ hξ1, hπ, rd_zero']
  have hq := ordAff_C (redBivσ σ₀ C.toPoly) (qBarK R (σ₀ := σ₀) s m N) _ _ hon (h.good.1 _ _ hon)
    (fibre_monic _ hFm _).ne_zero hq0
  rw [rootMult_qBarK R hR s 0 hsep hπm m N k _ hk, hmult] at hq
  refine ⟨hon, ?_, cond_nonneg R s m N k j pc.e_pos⟩
  rw [hq, Finsupp.smul_apply, hDv, nsmul_eq_mul,
    show ((((denExp (liftS R s) m N).getD k 0 : ℕ) : ℕ∞) * (w.e : ℕ∞)) =
      ((((denExp (liftS R s) m N).getD k 0) * w.e : ℕ) : ℕ∞) by push_cast; rfl,
    ofENat_natCast, ← WithTop.coe_add]
  congr 1
  push_cast
  ring

include hR in
/-- **`q̄` clears `N·D̄` at every affine point of `C̄`** (the plane `dom_affK3`). -/
theorem domP (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true) (h : RedHypP R σ₀ C s)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (x y : 𝓀[𝕂])
    (hon : evalAt (redBivσ σ₀ C.toPoly) x y = 0) :
    0 ≤ ofENat (ordAff (redBivσ σ₀ C.toPoly) (Polynomial.C (qBarK R (σ₀ := σ₀) s m N)) x y) +
      (((N • redDivσP σ₀ C D) (.inl (x, y)) : ℤ) : WithTop ℤ) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hF := h.hF R hR C s
  have hsmCp : SmoothCp (bivσ σ₀ C.toPoly) := smoothCp_of_goodRed σ₀ C hC hF h.good
  have hsep : SepRedK R σ₀ s 0 :=
    ⟨h.piInt, h.piSep, fun _ _ => Or.inl (by rw [CPolynomial.toPoly_zero]; exact dvd_zero _)⟩
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  by_cases hk : ∃ k : Fin s.fins.length, (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨j, v, ξ, η, t, hv, hP, rfl, rfl, -⟩ := red_fibre_pt R hR C hn hsm hF B mc Bi mci s hsF h.hint h.piInt
      k x y hk hon
    obtain ⟨-, he, h0⟩ := qD_at_pt R hR C B mc Bi mci s hC hsm hsF m hm h D hD N k j v hv ξ η hP
    rw [he]; exact_mod_cast h0
  · push Not at hk
    have hD' : ∀ u, D u = wdivFun C s m u := fun u => congrFun hD u
    have hD0 : redDivσP σ₀ C D (.inl (x, y)) = 0 := by
      by_contra hne
      obtain ⟨u, hu, hpts⟩ := exists_ptsRedσP_ne R C D _ hne
      obtain ⟨P, hP, hPQ⟩ : ∃ P, OverPlσP (embσ σ₀) C u P ∧ redPtP P = .inl (x, y) := by
        by_contra hno
        push Not at hno
        exact hpts (ptsRedσP_eq_zero R C u _ hno)
      rcases u with u | w
      · obtain ⟨fw, hfw, w, hw, hPl⟩ := listed_of_ne C s m D hD' u hu
        rcases P with ⟨ξ, η⟩ | u'
        · obtain ⟨hπ, hξ1, -, -⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp fw hfw (h.piInt _ hfw) w hw u
            hPl ξ η hP
          rw [redPtP_int ξ η hξ1] at hPQ
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hPQ
          obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hfw
          apply hk ⟨k, hk'⟩
          rw [← hPQ.1, ← rd_aevalσ R hR _ (h.piInt _ hfw) ξ hξ1, hπ, rd_zero']
        · exact (show False from hP).elim
      · rcases P with ⟨ξ, η⟩ | u'
        · exact (show False from hP).elim
        · rw [redPtP_inr] at hPQ; exact Sum.inr_ne_inl hPQ
    obtain ⟨-, hFm, -⟩ := redBivσ_facts (σ₀ := σ₀) R C hC
    have hq := ordAff_C (redBivσ σ₀ C.toPoly) (qBarK R (σ₀ := σ₀) s m N) x y hon (h.good.1 _ _ hon)
      (fibre_monic _ hFm x).ne_zero (qBarK_monic R hR s 0 hsep hπm m N).ne_zero
    rw [rootMult_qBarK_off R s m N x hk, Nat.cast_zero, zero_mul] at hq
    rw [hq, Finsupp.smul_apply, hD0, smul_zero]
    exact le_of_eq (by rfl)

end Risch.AlgC.M4.P6
