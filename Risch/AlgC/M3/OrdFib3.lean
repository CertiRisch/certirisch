import Risch.AlgC.M2.RB.OrdKFib
import Risch.AlgC.M3.OrdVal3

/-!
# ADR 0060 stage S5a: `ordRedK3`'s soundness over a fibre (milestone 2's `hge_fibK` on `PtK3`)

`hge_fib3`: milestone 2's `hge_fibK` on K1's model (`ordK3` at `.inl`, `redDivσ3`), for any unknowns list `U`
whose entries have `k < n` (so it serves `ordUnknowns3`), with no `gcd` condition (`redDiv_at_red3`,
`single_ram3`, `e_eq_one_unram3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Fib

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgF3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- **Over a fibre.** -/
theorem hge_fib3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : HintK R s) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (U : List (ℕ × ℕ)) (hUn : ∀ kl ∈ U, kl.1 < C.n)
    (v : Fin U.length → ZMod R.p)
    (hrows : ∀ ρ ∈ rowsAll R.p C.n (oRedP R.p (liftP R f)) (liftS R s) m N
        U,
      ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (x y : 𝓀[𝕂]) (hon : y ^ C.n = (redPolyσ σ₀ (CPolynomial.toPoly f)).eval x)
    (k : Fin s.fins.length)
    (hk : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0) :
    ordK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N))
        (.inl (x, y)) + (((N • redDivσ3 σ₀ C f D) (.inl (x, y)) : ℤ) : WithTop ℤ) ≤
      ordK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f))
        (Risch.AlgC.M1.bK C.n U v) (.inl (x, y)) := by
  show ordK C.n _ _ (some (x, y)) + _ ≤ ordK C.n _ _ (some (x, y))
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
  have hU : ∀ j : Fin U.length, (U.get j).1 < C.n := fun j => hUn _ (List.get_mem _ _)
  -- the lift, its place, the multiplicity there
  obtain ⟨ξ, η, hπ, hη, rfl, rfl⟩ := exists_lift_ptσ R hR C.n hn f hfi _ hπmk (hsep.1 _ hfw) x y hk hon
  obtain ⟨j, w', hw', hov⟩ := exists_listed_of_ptK (embσ σ₀) C f hf gw hgw _ _ hsF.fin _ (hsF.fibs _ hfw)
    hπik ξ η hη hπ
  have hξ1 := (red_pt_factsσ R hR C.n hn f hfi _ hπmk (hsep.1 _ hfw) ξ η hπ hη).1
  have hDv := redDiv_at_red3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD k j w' hw' ξ η hov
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
    obtain ⟨hl1, he⟩ := single_ram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hd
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
        (((C.n * a + N * mw : ℤ).toNat : ℕ) : ℤ) U,
        ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0 := by
      intro ρ hρ
      rw [Int.toNat_of_nonneg hc0] at hρ
      apply hrows
      apply rows_subK R C.n (oRedP R.p (liftP R f)) s m N _ k j
      rw [if_neg (by rw [hwe]; omega)]
      exact hρ
    have hb := Risch.AlgC.M1.ord_ram_ge C.n hn (oRedP R.p (liftP R (s.fins[(k : ℕ)]).π))
      (oRedP_liftP_monic R hR _ hπmk).1
      (C.n * a + N * mw : ℤ).toNat U v hrow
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
    have hwe : w.e = 1 := e_eq_one_unram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hcopQ j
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
        U,
        ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0 := by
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
      ((a : ℤ) + N * mw).toNat U hU v hrow θ hμm hφ
      (by rw [hys, hy]; exact hy0) (by rw [hys, hy, liftW_α, liftW_μ, hx, hFK]; exact hon)
      (Risch.AlgC.M1.oInv_spec C.n hnK _ _ hμm hroots θ hφ)
    rw [hys, liftW_α, liftW_μ, hx, hy, hFK] at hb
    refine le_trans (le_of_eq ?_) hb
    rw [← WithTop.coe_add, Int.toNat_of_nonneg hc0]


open Classical in
/-- **Away from the fibres** the K1 reduced divisor vanishes at affine points (milestone 2's `redDiv_offK`;
places at infinity reduce to `.inr` points). -/
theorem redDiv_off3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (x y : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    redDivσ3 σ₀ C f D (.inl (x, y)) = 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  rw [Risch.G5.K.redDiv_applyσ3 σ₀ C f D _ D.support subset_rfl]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Risch.G5.K.ptsRed_applyσ3 σ₀ C f _ (overPl3_finiteσ hf gw hgw (embσ σ₀) _)]
  have : ((overPl3_finiteσ hf gw hgw (embσ σ₀) u).toFinset.filter
      fun P' => redPt3 C.n f.natDegree P' = .inl (x, y)) = ∅ := by
    ext P'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
      Finset.notMem_empty, iff_false, not_and]
    intro hP' hr
    rcases u with u | w
    · rcases P' with ⟨ξ', η'⟩ | u'
      · have hP3 : OverPlσ (embσ σ₀) C f (.inl u) (some (ξ', η')) := hP'
        have hne : Risch.GC.K.wdivFun C s m (.inl u) ≠ 0 := by
          rw [← hD]; exact Finsupp.mem_support_iff.1 hu
        have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w u.asIdeal := by
          by_contra hno
          push Not at hno
          exact hne (Risch.GC.K.wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
        obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
        obtain ⟨ξ'', η'', h1, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw
          ⟨j', hj'⟩ u hPl _ hP3
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨hξ1', -, hroot, -⟩ := red_pt_factsσ R hR C.n hn f hfi _
          (pi_monic_irrK C (by omega) s hsF _ hfw).1 (hsep.1 _ hfw) ξ' η' hπ' hη'
        simp only [redPt3, hξ1', if_true, Sum.inl.injEq, Prod.mk.injEq] at hr
        exact hx ⟨k', hk'⟩ (hr.1 ▸ hroot)
      · exact hP'
    · rcases P' with ⟨ξ', η'⟩ | u'
      · exact hP'
      · simp [redPt3] at hr
  rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- **Off the fibres** (milestone 2's `hge_offK` on `PtK3`, any unknowns list). -/
theorem hge_off3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod R.p) (x y : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    ordK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N))
        (.inl (x, y)) + (((N • redDivσ3 σ₀ C f D) (.inl (x, y)) : ℤ) : WithTop ℤ) ≤
      ordK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (Risch.AlgC.M1.bK C.n U v) (.inl (x, y)) := by
  show ordK C.n _ _ (some (x, y)) + _ ≤ ordK C.n _ _ (some (x, y))
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
  rw [Finsupp.smul_apply, redDiv_off3 R hR C f hf gw hp5 B mc Bi mci s hsF m hsep D hD x y hx, smul_zero,
    ordK_cstK_aff _ hn _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero, oqZ,
    rootMult_qBarK_off R s m N x hx]
  simp only [mul_zero, ite_self, Nat.cast_zero, Int.cast_zero, WithTop.coe_zero, add_zero]
  exact ordK_aff_nonneg _ _ _ _ _

end Fib

end Risch.AlgC.M3
