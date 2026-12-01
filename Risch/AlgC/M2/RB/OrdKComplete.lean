import Risch.AlgC.M2.RB.OrdKGeoC
import Risch.AlgC.M1.OrdRedComplete
import Risch.G5.K.RedGood

/-!
# ADR 0058 part B, B3: M2-S10K `ordRedK_complete` (milestone 1's `OrdRedComplete` over `K`)

* `solvable_of_linEqK`: a principal `N·D̄` over `𝓀[𝕂]` makes the lifted system for `N` solvable over
  `ZMod p` (milestone 1's `solvable_of_linEq`, on the lifted support, with the reduced points read
  through `σ₀`: `dom_affK`, `unram_ptK`, `musep_redK`, `ram_ptK`).
* `ordRedK_complete` (M2-S10K): milestone 1's `ordFuel_bound` (generic over `𝔽_p`) with Frobenius
  stability and algebraicity of `redDivσ D` (`OrdKFrob.lean`) gives some `N ≤ ordFuel`, which the
  search meets.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos bVecL vOf superM1 ordFuel)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgCK : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- `f̄` is separable at a good prime. -/
lemma redF_separableK (f : Poly K) (gw : GoodWK K) (n : ℕ) (hp5 : goodRed5K R n f gw = true) :
    (redPolyσ σ₀ (CPolynomial.toPoly f)).Separable := by
  obtain ⟨-, hfp, hsp, htp, -, hgw⟩ := goodRed5_unpackK R hp5
  have hfi := qInt_toPolyσ R hR f hfp
  have hsi := qInt_toPolyσ R hR gw.s hsp
  have hti := qInt_toPolyσ R hR gw.t htp
  have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hgw)
  rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
    redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
  exact ⟨_, _, hB⟩

/-- **Completeness for one `N`** (milestone 1's `solvable_of_linEq` over `K`). -/
theorem solvable_of_linEqK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : HintK R s) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (hlin : LinEqK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (N • redDivσ σ₀ C f D) 0) :
    solvableN R.p ⟨C.n, []⟩ (liftP R f) (liftS R s) m N = true := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : (liftP R f).natDegree = f.natDegree := natDegree_liftP_f R hR f hlc
  set Fb := redPolyσ σ₀ (CPolynomial.toPoly f) with hFb
  have hFdeg : Fb.natDegree = f.natDegree := by
    rw [hFb, natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : Fb ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hFdeg
    rw [← hFdeg, Nat.gcd_zero_right] at hgcd
    omega
  have hgcd' : Nat.gcd C.n Fb.natDegree = 1 := by rw [hFdeg]; exact hgcd
  have hFsq : Squarefree Fb := (redF_separableK R hR f gw C.n hp5).squarefree
  have hFK : (CPolynomial.toPoly (oRedP R.p (liftP R f))).map (algebraMap (ZMod R.p) 𝓀[𝕂]) = Fb :=
    redP_specK R hR f hfi
  set q := qBarK R (σ₀ := σ₀) s m N with hqdef
  have hq0 : q ≠ 0 := (qBarK_monic R hR s f hsep hπm m N).ne_zero
  set E := N • redDivσ σ₀ C f D with hE
  obtain ⟨b', q', hpr⟩ := hlin
  rw [sub_zero] at hpr
  have hb'0 := prinK_b_ne_zero' C.n hn Fb E b' q' hpr
  obtain ⟨hq'0, -, hord⟩ := hpr
  have hbq_ord : ∀ P, onCurveK C.n Fb P → ordK C.n Fb (smulK q b') P =
      ordK C.n Fb (cstK C.n q) P + ordK C.n Fb (cstK C.n q') P + ((E P : ℤ) : WithTop ℤ) := by
    intro P hP
    rw [ordK_mul C.n hnK Fb hF0 _ _ _ (isProdRep_cstK_smul C.n hn Fb q b') P hP, hord P hP, add_assoc]
  have hdvd : ∀ k, q' ∣ smulK q b' k := by
    refine dvd_of_ordK_ge C.n hnK hn2 Fb hF0 hFsq (smulK q b') q' hq'0 fun ξ η hon => ?_
    rw [hbq_ord (some (ξ, η)) hon]
    have hdom := dom_affK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF hsep m hm D hD N ξ η hon
    calc ordK C.n Fb (cstK C.n q') (some (ξ, η))
        = 0 + ordK C.n Fb (cstK C.n q') (some (ξ, η)) := (zero_add _).symm
      _ ≤ (ordK C.n Fb (cstK C.n q) (some (ξ, η)) + ((E (some (ξ, η)) : ℤ) : WithTop ℤ)) +
          ordK C.n Fb (cstK C.n q') (some (ξ, η)) := add_le_add hdom le_rfl
      _ = _ := add_right_comm _ _ _
  choose b hb using hdvd
  have hbq' : smulK q b' = smulK q' b := funext fun k => hb k
  have hb_ord : ∀ P, onCurveK C.n Fb P →
      ordK C.n Fb b P = ordK C.n Fb (cstK C.n q) P + ((E P : ℤ) : WithTop ℤ) := by
    intro P hP
    have h1 := ordK_mul C.n hnK Fb hF0 _ _ _ (isProdRep_cstK_smul C.n hn Fb q' b) P hP
    rw [← hbq', hbq_ord P hP] at h1
    obtain ⟨a, ha⟩ := Risch.AlgC.M1.ordK_cstK_coe C.n hn Fb q hq0 P
    obtain ⟨z, hz⟩ := Risch.AlgC.M1.ordK_cstK_coe C.n hn Fb q' hq'0 P
    rw [ha, hz] at h1
    rw [ha, Risch.AlgC.M1.wt_cancel a z (E P) _ h1, WithTop.coe_add]
  have hb0 : b ≠ 0 := by
    intro h0
    apply hb'0
    funext k
    have := hb k
    rw [h0, Pi.zero_apply, mul_zero] at this
    simp only [smulK] at this
    exact (mul_eq_zero.1 this).resolve_left hq0
  -- the unknowns
  have hUn : ∀ j : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length,
      ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).1 < C.n := fun j =>
    ((Risch.AlgC.M1.mem_ordUnknowns C.n (liftP R f).natDegree hn (liftS R s) m N _ _).1
      (show (((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).1,
        ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).2) ∈
          ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N from List.get_mem _ _)).1
  have hsupp : ∀ (k : Fin C.n) (l : ℕ), (b k).coeff l ≠ 0 →
      ((k : ℕ), l) ∈ ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N := by
    set S' : ℕ := ((List.range (liftS R s).fins.length).map fun i =>
        ((denExp (liftS R s) m N).getD i 0 * (((liftS R s).fins.getD i default).π.natDegree) : ℕ)).sum
      with hS
    have hSz : (S' : ℤ) = ((List.range (liftS R s).fins.length).map fun i =>
        (((denExp (liftS R s) m N).getD i 0 * (((liftS R s).fins.getD i default).π.natDegree) : ℕ) : ℤ)).sum := by
      rw [hS, Nat.cast_list_sum, List.map_map]; rfl
    have htopW : topW C.n (liftS R s) m N = (C.n : ℤ) * S' - N * m.inf.getD 0 0 := by rw [topW, hSz]
    have hinf : ordK C.n Fb b none = ((-topW C.n (liftS R s) m N : ℤ) : WithTop ℤ) := by
      rw [hb_ord none trivial, ordK_cstK_inf _ _ _ hq0, hqdef, natDegree_qBarK R hR s f hsep hπm m N, hE,
        Finsupp.smul_apply, redDiv_noneK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF m hm hsep D hD,
        nsmul_eq_mul, ← hS, ← WithTop.coe_add, htopW]
      congr 1
      push_cast
      ring
    have hN0 := nrmK_ne_zero_of_ne C.n hnK Fb hF0 hgcd' b hb0
    have htop : 0 ≤ topW C.n (liftS R s) m N := by
      have h1 := hinf
      simp only [ordK, hN0, ite_false] at h1
      have h2 : -((nrmK C.n Fb b).natDegree : ℤ) = -topW C.n (liftS R s) m N := by exact_mod_cast h1
      omega
    have hw := weight_le_of_ordK_inf C.n hnK Fb hF0 hgcd' b (topW C.n (liftS R s) m N).toNat (by
      rw [hinf, Int.toNat_of_nonneg htop])
    intro k l hkl
    have hbk : b k ≠ 0 := fun h0 => hkl (by rw [h0, coeff_zero])
    have hwk := hw k hbk
    have hl : l ≤ (b k).natDegree := le_natDegree_of_ne_zero hkl
    rw [hFdeg] at hwk
    refine (Risch.AlgC.M1.mem_ordUnknowns C.n (liftP R f).natDegree hn (liftS R s) m N _ _).2
      ⟨k.2, ?_, ?_⟩
    · rw [hdF]
      have : ((k : ℕ) * f.natDegree : ℤ) ≤ topW C.n (liftS R s) m N := by
        have h3 : ((C.n * (b k).natDegree + (k : ℕ) * f.natDegree : ℕ) : ℤ) ≤
            (topW C.n (liftS R s) m N).toNat := by
          exact_mod_cast hwk
        rw [Int.toNat_of_nonneg htop] at h3
        push_cast at h3
        nlinarith
      linarith
    · rw [hdF]
      have h3 : ((C.n * (b k).natDegree + (k : ℕ) * f.natDegree : ℕ) : ℤ) ≤
          (topW C.n (liftS R s) m N).toNat := by
        exact_mod_cast hwk
      rw [Int.toNat_of_nonneg htop] at h3
      push_cast at h3
      have : (C.n : ℤ) * l ≤ C.n * (b k).natDegree := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
      linarith
  set v := vOf C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) b with hvdef
  have hbv : bVecL C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v = b :=
    Risch.AlgC.M1.bVecL_vOf C.n _ (Risch.AlgC.M1.ordUnknowns_nodup _ _ _ _ _) b hsupp
  have hv0 : v ≠ 0 := Risch.AlgC.M1.vOf_ne_zero C.n _ (Risch.AlgC.M1.ordUnknowns_nodup _ _ _ _ _) b hsupp hb0
  -- every row holds over `𝓀[𝕂]`
  have hrows : ∀ ρ ∈ rowsAll R.p C.n (oRedP R.p (liftP R f)) (liftS R s) m N
      (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N),
      ∑ j : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length,
        algebraMap (ZMod R.p) 𝓀[𝕂] (ρ.getD j.1 0) * v j = 0 := by
    intro ρ hρ
    obtain ⟨k, hk, j, hj, hρ⟩ := Risch.AlgC.M1.rowsAll_mem hρ
    have hk' : k < s.fins.length := by simpa using hk
    set kk : Fin s.fins.length := ⟨k, hk'⟩ with hkk
    have hj' : j < (s.fins[(kk : ℕ)]).places.length := by
      rw [liftS_fins_getElem, liftF_places_length] at hj; exact hj
    set jj : Fin (s.fins[(kk : ℕ)]).places.length := ⟨j, hj'⟩ with hjj
    have hfw : s.fins[(kk : ℕ)] ∈ s.fins := List.getElem_mem kk.2
    obtain ⟨hπmk, hπik⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
    set w := (s.fins[(kk : ℕ)]).places.get jj with hwdef
    have hww : ((liftS R s).fins[k]).places[j] = liftW R w := liftS_place R s kk jj
    have hππ : ((liftS R s).fins[k]).π = liftP R (s.fins[(kk : ℕ)]).π := by
      rw [liftS_fins_getElem, liftF_π]
    set a := (denExp (liftS R s) m N).getD k 0 with ha
    set mw := (m.fin.getD k []).getD j 0 with hmw
    have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_geK R s m N kk jj
    rw [hww, hππ, liftW_e] at hρ
    split_ifs at hρ with he
    · -- an unramified place
      have hnd : ¬ CPolynomial.toPoly (s.fins[(kk : ℕ)]).π ∣ CPolynomial.toPoly f := by
        intro hd
        have := ((single_ramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd).2 jj).1
        rw [← hwdef, he] at this
        omega
      have hcop : IsCoprime (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(kk : ℕ)]).π)) Fb :=
        (hsep.2.2 _ hfw).resolve_left hnd
      have hpc := Risch.GC.K.placeCheck_of ((checkFibre_spec (hsF.fibs _ hfw)).1 w (List.get_mem _ _))
      have hμm : (CPolynomial.toPoly (oRedP R.p (liftW R w).μ)).Monic :=
        (oRedP_liftP_monic R hR _ (Risch.GC.K.monic_of_lc hpc.μlc)).1
      have hc0 : 0 ≤ (a : ℤ) + N * mw := by
        have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
        rw [he] at this hdom
        have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
        push_cast at this
        linarith
      have hys : lget (liftW R w).ys 0 = liftP R (lget w.ys 0) :=
        lget_liftW_ys R w 0 (res_zero_of_realizes R hR)
      refine Risch.AlgC.M1.unram_rows_of_coeff C.n hnK (oRedP R.p (liftP R f)) (liftW R w) _ _ hUn v hμm
        (musep_redK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF hint hsep kk jj) (fun θ hθ => ?_) ρ hρ
      rw [hys]
      obtain ⟨hx, hon, hDv⟩ := unram_ptK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF hint hsep m hm D hD kk jj θ hθ
      have hη := hroots_unramK R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep _ hfw hcop jj θ hθ
      have hrt : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (liftW R w).μ) = 0 →
          oEv t (oRedP R.p (lget (liftW R w).ys 0)) ≠ 0 := fun t ht => by
        rw [hys]
        exact hroots_unramK R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep _ hfw hcop jj t ht
      have hinv := Risch.AlgC.M1.oInv_spec C.n hnK _ _ hμm hrt θ hθ
      rw [hys] at hinv
      refine ⟨hη, by rw [hFK]; exact hon, hinv, ?_⟩
      rw [hbv, hFK]
      intro i hi
      have hge := hb_ord (some (_, _)) hon
      rw [ordK_cstK_aff _ hn _ _ hq0, oqZ, if_neg hη, hqdef, rootMult_qBarK R hR s f hsep hπm m N kk _ hx,
        hE, Finsupp.smul_apply, hDv, nsmul_eq_mul, ← WithTop.coe_add] at hge
      simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true] at hge
      have hle : ((((a : ℤ) + N * mw).toNat : ℕ) : ℕ∞) ≤ _ := le_of_ofENat_ge _ _ (by
        rw [hge, Int.toNat_of_nonneg hc0])
      exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hi) hle)
    · -- a ramified place
      have hd : CPolynomial.toPoly (s.fins[(kk : ℕ)]).π ∣ CPolynomial.toPoly f := by
        by_contra hd
        exact he (e_eq_one_unramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd
          ((hπik.coprime_iff_not_dvd).2 hd) jj)
      have hwe : w.e = C.n :=
        ((single_ramK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd).2 jj).1
      refine Risch.AlgC.M1.ram_rows_of_dvd C.n (oRedP R.p (liftP R (s.fins[(kk : ℕ)]).π))
        (oRedP_liftP_monic R hR _ hπmk).1 _ _ v (fun k' => ?_) ρ hρ
      rw [hbv]
      by_cases hc : (C.n : ℤ) * a + N * mw - (k' : ℕ) ≤ 0
      · rw [ceilPos, if_pos hc, pow_zero, Polynomial.map_one]
        exact one_dvd _
      · push Not at hc
        have hc0 : 0 ≤ (C.n : ℤ) * a + N * mw := by omega
        set m' := ((C.n : ℤ) * a + N * mw).toNat with hm'
        have hm'z : (m' : ℤ) = (C.n : ℤ) * a + N * mw := Int.toNat_of_nonneg hc0
        rw [← hm'z, Risch.AlgC.M1.ceilPos_eq m' C.n k' hn k'.2, Polynomial.map_pow,
          redP_specK R hR _ (hsep.1 _ hfw)]
        refine Risch.AlgC.M1.pow_dvd_of_roots _ (redPoly_pi_monicK R hR s f hsep hπm kk).1
          (sep_fibreK R hR s f hsep kk).1 _ _ fun x hx => ?_
        have hx0 : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(kk : ℕ)]).π)).eval x = 0 :=
          (mem_roots (redPoly_pi_monicK R hR s f hsep hπm kk).1.ne_zero).1 hx
        obtain ⟨hFx, hDx⟩ := ram_ptK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF hsep m hm D hD kk hd x hx0 jj
        have hon : (0 : 𝓀[𝕂]) ^ C.n = Fb.eval x := by rw [hFx, zero_pow (by omega)]
        have hge : ((m' : ℤ) : WithTop ℤ) ≤ ordK C.n Fb b (some (x, 0)) := by
          rw [hb_ord (some (x, 0)) hon, ordK_cstK_aff _ hn _ _ hq0, oqZ, if_pos rfl, hqdef,
            rootMult_qBarK R hR s f hsep hπm m N kk _ hx0, hE, Finsupp.smul_apply, hDx, nsmul_eq_mul,
            ← WithTop.coe_add, hm'z]
          push_cast
          exact le_rfl
        have hsq : ¬ (X - Polynomial.C x) ^ 2 ∣ Fb := by
          intro h2
          rw [sq] at h2
          exact not_isUnit_X_sub_C x (hFsq _ h2)
        exact dvd_of_ordK_branch C.n hnK hn2 Fb hF0 x (dvd_iff_isRoot.2 hFx) hsq m' b hge k'
  -- down to `ZMod p`
  unfold solvableN
  dsimp only
  have hA := Risch.AlgC.M1.mulVec_map_eq_zero (algebraMap (ZMod R.p) 𝓀[𝕂]) _ _ _ (fun i j => rfl) v hrows
  obtain ⟨u, hu, hAu⟩ := Risch.AlgC.M1.exists_ne_zero_of_map _ _ v hv0 hA
  exact Risch.AlgC.M1.kernel_any_of _ u hu hAu

end

end Risch.AlgC.M2

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP ordSearch solvableN superM1 ordFuel)

/-- **The core of M2-S10K** (milestone 1's `ordRed_complete` over `K`, with `gcd(n, deg f) = 1`). -/
theorem ordRedK_complete_core {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel : ℕ) (hfuel : ordFuel R.p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRedK R C s m fuel = some N := by
  classical
  letI : Algebra (ZMod R.p) 𝓀[PadicAlgCl R.p] := Risch.JacK.zmodK.toAlgebra
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfp, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hnK : ((C.n : ℕ) : 𝓀[PadicAlgCl R.p]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hfi := qInt_toPolyσ R hR f hfp
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of C B mc Bi mci s m hs hm
  set F' : (ZMod R.p)[X] := (zLiftσ σ (CPolynomial.toPoly f) hfi).map (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p)
  have hF' : F'.map (algebraMap (ZMod R.p) 𝓀[PadicAlgCl R.p]) = redPolyσ σ (CPolynomial.toPoly f) :=
    redPoly_eq_mapσ σ _ hfi
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F'.natDegree = f.natDegree := by
    have h1 : (F'.map (algebraMap (ZMod R.p) 𝓀[PadicAlgCl R.p])).natDegree = F'.natDegree := natDegree_map _
    rw [hF', natDegree_redPoly_eqσ R hR _ hlc', ← CPolynomial.natDegree_toPoly] at h1
    exact h1.symm
  have hgcd' : Nat.gcd C.n F'.natDegree = 1 := by rw [hdF]; exact hgcd
  have hDc : ∀ Q, redDivσ σ C f D Q ≠ 0 →
      onCurveK C.n (F'.map (algebraMap (ZMod R.p) 𝓀[PadicAlgCl R.p])) Q := by
    intro Q hQ
    rw [hF']
    obtain ⟨u, -, hne⟩ := exists_ptsRed_neσ σ C f D Q hQ
    exact ptsRed_onCurveσ σ C f hf gw hgw hfi u Q hne
  have hdeg0 : degK (redDivσ σ C f D) = 0 := by
    rw [redDiv_deg_of σ C f hf gw hgw hgcd _ _ _ _ s m hs hm D (fun u => congrFun hD u)]
    simpa only [degWK] using hdeg
  have hfrob := redDiv_frob_ofK R hR C f hf gw hp5 B mc Bi mci s m hs hint D (fun u => congrFun hD u)
  have halg := redDiv_alg_ofK R hR C f hf gw hgw B mc Bi mci s m hs hint D (fun u => congrFun hD u)
  obtain ⟨N, hN1, hNle, hlin⟩ := Risch.AlgC.M1.ordFuel_bound (K := 𝓀[PadicAlgCl R.p]) R.p C.n hn2 hnK F'
    (by rw [hF']; exact redF_separableK R hR f gw C.n hp5) hgcd' (redDivσ σ C f D) hDc hdeg0 hfrob halg
  rw [hF'] at hlin
  rw [hdF] at hNle
  have hsolv := solvable_of_linEqK R hR C f hf hgcd gw hp5 B mc Bi mci s hs m hm hint hsep D hD N hlin
  have hpr : R.p.Prime := Fact.out
  simp only [ordRedK, dif_pos hpr, hf]
  exact Risch.AlgC.M1.ordSearch_isSome R.p _ (liftP R f) (liftS R s) m fuel 1 N hN1 (by omega) hsolv

/-- **M2-S10K (new; H-2, `ordRed_complete` over `K`).** The order search over `K` answers at the
fuel `ordFuel`. Hypotheses as M2-S10sK's (review 2's M-1: `C` the base change of a `superM1`
curve). -/
theorem ordRedK_complete {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel : ℕ) (hfuel : ordFuel R.p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRedK R C s m fuel = some N :=
  ordRedK_complete_core S C f hf (gcd_of_baseChange C₀ hS C hC f hf) gw R σ hR hp5 B mc Bi mci s hs m hm
    hdeg hint hsep fuel hfuel

end Risch.AlgC.M2
