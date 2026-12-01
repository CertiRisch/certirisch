import Risch.AlgC.M2.RB.OrdKSound

/-!
# ADR 0058 part B, B3: `ordRedK`'s soundness over a fibre, and M2-S10sK's core

Milestone 1's `hge_fib` and `ordRed_sound` over `K` (`OrdRedFib.lean`), on the lifted support.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Lifted

variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- The lifted place at `(k, j)`. -/
lemma liftS_place (s : WSuppK K W) (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length) :
    ((liftS R s).fins[(k : ℕ)]'(by simp)).places[(j : ℕ)]'(by
      rw [liftS_fins_getElem, liftF_places_length]; exact j.2) =
      liftW R ((s.fins[(k : ℕ)]).places.get j) := by
  simp [liftS, liftF]

lemma denExp_geK (s : WSuppK K W) (m : Mults) (N : ℕ) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length) :
    ceilPos (-(N : ℤ) * ((m.fin.getD k []).getD j 0)) ((s.fins[(k : ℕ)]).places.get j).e ≤
      (denExp (liftS R s) m N).getD k 0 := by
  have h := Risch.AlgC.M1.denExp_ge (liftS R s) m N k (by simp) j (by
    rw [liftS_fins_getElem, liftF_places_length]; exact j.2)
  rwa [liftS_place R s k j, liftW_e] at h

lemma rows_subK {p : ℕ} [Fact p.Prime] (n : ℕ) (F : Risch.AlgC.M1.PF p) (s : WSuppK K W) (m : Mults)
    (N : ℕ) (U : List (ℕ × ℕ)) (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length)
    (ρ : List (ZMod p))
    (hρ : ρ ∈ (if ((s.fins[(k : ℕ)]).places.get j).e = 1 then
        rowsUnram p n F (liftW R ((s.fins[(k : ℕ)]).places.get j))
          ((denExp (liftS R s) m N).getD k 0 + N * ((m.fin.getD k []).getD j 0)).toNat U
      else rowsRam p n (oRedP p (liftP R (s.fins[(k : ℕ)]).π))
        (n * (denExp (liftS R s) m N).getD k 0 + N * ((m.fin.getD k []).getD j 0)) U)) :
    ρ ∈ rowsAll p n F (liftS R s) m N U := by
  apply Risch.AlgC.M1.rows_sub n F (liftS R s) m N U k (by simp) j (by
    rw [liftS_fins_getElem, liftF_places_length]; exact j.2)
  rw [liftS_place R s k j, liftW_e]
  have hπ : ((liftS R s).fins[(k : ℕ)]'(by simp)).π = liftP R (s.fins[(k : ℕ)]).π := by
    rw [liftS_fins_getElem, liftF_π]
  rw [hπ]
  exact hρ

end Lifted

section Fib

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgFK : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- **Over a fibre.** -/
theorem hge_fibK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : HintK R s) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (v : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length → ZMod R.p)
    (hrows : ∀ ρ ∈ rowsAll R.p C.n (oRedP R.p (liftP R f)) (liftS R s) m N
        (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N),
      ∑ j : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length, ρ.getD j.1 0 * v j = 0)
    (x y : 𝓀[𝕂]) (hon : y ^ C.n = (redPolyσ σ₀ (CPolynomial.toPoly f)).eval x)
    (k : Fin s.fins.length)
    (hk : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0) :
    ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N))
        (some (x, y)) + (((N • redDivσ σ₀ C f D) (some (x, y)) : ℤ) : WithTop ℤ) ≤
      ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f))
        (Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v) (some (x, y)) := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hR0 := res_zero_of_realizes R hR
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k'.2)).1
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπmk, hπik⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
  have hFK : (CPolynomial.toPoly (oRedP R.p (liftP R f))).map (algebraMap (ZMod R.p) 𝓀[𝕂]) =
      redPolyσ σ₀ (CPolynomial.toPoly f) := redP_specK R hR f hfi
  have hU : ∀ j : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length,
      ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).1 < C.n := fun j =>
    ((Risch.AlgC.M1.mem_ordUnknowns C.n (liftP R f).natDegree hn (liftS R s) m N _ _).1
      (show (((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).1,
        ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).2) ∈
          (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) from List.get_mem _ _)).1
  -- the lift, its place, the multiplicity there
  obtain ⟨ξ, η, hπ, hη, rfl, rfl⟩ := exists_lift_ptσ R hR C.n hn f hfi _ hπmk (hsep.1 _ hfw) x y hk hon
  obtain ⟨j, w', hw', hov⟩ := exists_listed_of_ptK (embσ σ₀) C f hf gw hgw _ _ hsF.fin _ (hsF.fibs _ hfw)
    hπik ξ η hη hπ
  have hξ1 := (red_pt_factsσ R hR C.n hn f hfi _ hπmk (hsep.1 _ hfw) ξ η hπ hη).1
  have hred : G5.redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
    simp [G5.redPt, hξ1]
  have hDv := redDiv_at_redK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF m hm hsep D hD k j w' hw' _ hov
  rw [hred] at hDv
  obtain ⟨θ, hφ, hx, hy⟩ := lift_witnessK R hR C f hf gw hgw B mc Bi mci s hsF hint _ hfw j w' hw' ξ η hov
  set w := (s.fins[(k : ℕ)]).places.get j with hwdef
  set a := (denExp (liftS R s) m N).getD k 0 with ha
  set mw := (m.fin.getD k []).getD j 0 with hmw
  have hpc := Risch.GC.K.placeCheck_of ((checkFibre_spec (hsF.fibs _ hfw)).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly (oRedP R.p (liftP R w.μ))).Monic :=
    (oRedP_liftP_monic R hR _ (Risch.GC.K.monic_of_lc hpc.μlc)).1
  have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_geK R s m N k j
  rw [Finsupp.smul_apply, hDv, nsmul_eq_mul,
    ordK_cstK_aff _ hn _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero,
    oqZ, rootMult_qBarK R hR s f hsep hπm m N k _ hk]
  by_cases hd : CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CPolynomial.toPoly f
  · -- a branch fibre: one place, `e = n`, `y = 0`
    obtain ⟨hl1, he⟩ := single_ramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd
    have hwe : w.e = C.n := (he j).1
    have hf0 : (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ = 0 := by
      obtain ⟨c, hc⟩ := hd; rw [hc, eval₂_mul, hπ, zero_mul]
    rw [hf0, pow_eq_zero_iff (by omega)] at hη
    subst hη
    rw [rd_zero, if_pos rfl]
    have hc0 : 0 ≤ (C.n : ℤ) * a + N * mw := by
      have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) C.n : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      nlinarith
    have hrow : ∀ ρ ∈ rowsRam R.p C.n (oRedP R.p (liftP R (s.fins[(k : ℕ)]).π))
        (((C.n * a + N * mw : ℤ).toNat : ℕ) : ℤ) (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N),
        ∑ j : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length, ρ.getD j.1 0 * v j = 0 := by
      intro ρ hρ
      rw [Int.toNat_of_nonneg hc0] at hρ
      apply hrows
      apply rows_subK R C.n (oRedP R.p (liftP R f)) s m N _ k j
      rw [if_neg (by rw [hwe]; omega)]
      exact hρ
    have hb := Risch.AlgC.M1.ord_ram_ge C.n hn (oRedP R.p (liftP R (s.fins[(k : ℕ)]).π))
      (oRedP_liftP_monic R hR _ hπmk).1
      (C.n * a + N * mw : ℤ).toNat (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v hrow
      (redPolyσ σ₀ (CPolynomial.toPoly f)) (Risch.JacK.rd ξ)
      (by rw [redP_specK R hR _ (hsep.1 _ hfw)]; exact hk) (by rw [← hon, rd_zero, zero_pow (by omega)])
    refine le_trans (le_of_eq ?_) hb
    rw [← WithTop.coe_add, Int.toNat_of_nonneg hc0]
    push_cast
    rfl
  · -- an unramified fibre: `e = 1`, `y ≠ 0`
    have hcopQ : IsCoprime (CPolynomial.toPoly (s.fins[(k : ℕ)]).π) (CPolynomial.toPoly f) :=
      (hπik.coprime_iff_not_dvd).2 hd
    have hcop : IsCoprime (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π))
        (redPolyσ σ₀ (CPolynomial.toPoly f)) := by
      rcases hsep.2.2 _ hfw with h1 | h1
      · exact absurd h1 hd
      · exact h1
    have hwe : w.e = 1 := e_eq_one_unramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hcopQ j
    have hy0 : Risch.JacK.rd η ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hon
      obtain ⟨u, u', huv⟩ := hcop
      have := congrArg (eval (Risch.JacK.rd ξ)) huv
      rw [eval_add, eval_mul, eval_mul, hk, ← hon, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    rw [if_neg hy0]
    have hc0 : 0 ≤ (a : ℤ) + N * mw := by
      have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      push_cast at this
      linarith
    have hrow : ∀ ρ ∈ rowsUnram R.p C.n (oRedP R.p (liftP R f)) (liftW R w) ((a : ℤ) + N * mw).toNat
        (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N),
        ∑ j : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length, ρ.getD j.1 0 * v j = 0 := by
      intro ρ hρ
      apply hrows
      apply rows_subK R C.n (oRedP R.p (liftP R f)) s m N _ k j
      rw [if_pos hwe]
      exact hρ
    have hys : lget (liftW R w).ys 0 = liftP R (lget w.ys 0) := lget_liftW_ys R w 0 hR0
    have hroots : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (liftW R w).μ) = 0 →
        oEv t (oRedP R.p (lget (liftW R w).ys 0)) ≠ 0 := fun t ht => by
      rw [hys]
      exact hroots_unramK R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep _ hfw hcop j t ht
    have hb := Risch.AlgC.M1.ord_unram_ge C.n hnK (oRedP R.p (liftP R f)) (liftW R w)
      ((a : ℤ) + N * mw).toNat (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) hU v hrow θ hμm hφ
      (by rw [hys, hy]; exact hy0) (by rw [hys, hy, liftW_α, liftW_μ, hx, hFK]; exact hon)
      (Risch.AlgC.M1.oInv_spec C.n hnK _ _ hμm hroots θ hφ)
    rw [hys, liftW_α, liftW_μ, hx, hy, hFK] at hb
    refine le_trans (le_of_eq ?_) hb
    rw [← WithTop.coe_add, Int.toNat_of_nonneg hc0]

end Fib

end Risch.AlgC.M2
