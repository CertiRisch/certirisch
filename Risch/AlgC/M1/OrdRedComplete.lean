import Risch.AlgC.M1.OrdRedGeoC

/-!
# ADR 0054 `ordRed`: completeness (M1-S10)

* `solvable_of_linEq`: if `N·D̄` is principal over `𝓀[𝕂]`, the system for `N` has a nonzero solution
  over `ZMod p`. From `N·D̄ = div(b′/q′)`: `q̄·b′` has order `≥ ordK q′` at every affine point
  (`dom_aff`), so `q′ ∣ q̄·b′_k` (`dvd_of_ordK_ge`, C4a′); `b := q̄·b′/q′` has `div(b/q̄) = N·D̄`,
  lies on the unknowns (`weight_le_of_ordK_inf`), and satisfies every row over `𝓀[𝕂]`
  (`unram_rows_of_coeff` at the roots of `μ̄`, `ram_rows_of_dvd` with `dvd_of_ordK_branch`); rank
  invariance (`exists_ne_zero_of_map`) brings the solution down to `ZMod p`.
* `ordRed_complete` (M1-S10): with `ordFuel_bound` (amendment E item 7), some `N ≤ ordFuel` works,
  so the search finds an answer.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgK : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

/-- The rows of `rowsAll` come from its places. -/
lemma rowsAll_mem {n : ℕ} {F : PF p} {s : WSupp} {m : Mults} {N : ℕ} {U : List (ℕ × ℕ)}
    {ρ : List (ZMod p)} (hρ : ρ ∈ rowsAll p n F s m N U) :
    ∃ (k : ℕ) (hk : k < s.fins.length) (j : ℕ) (hj : j < (s.fins[k]).places.length),
      ρ ∈ (if ((s.fins[k]).places[j]).e = 1 then
        rowsUnram p n F ((s.fins[k]).places[j])
          ((denExp s m N).getD k 0 + N * ((m.fin.getD k []).getD j 0)).toNat U
      else rowsRam p n (oRedP p (s.fins[k]).π)
        (n * (denExp s m N).getD k 0 + N * ((m.fin.getD k []).getD j 0)) U) := by
  unfold rowsAll at hρ
  obtain ⟨k, hk, hρ⟩ := List.mem_flatMap.1 hρ
  have hk' := List.mem_range.1 hk
  obtain ⟨j, hj, hρ⟩ := List.mem_flatMap.1 hρ
  have hj' := List.mem_range.1 hj
  rw [List.getD_eq_getElem _ _ hk'] at hj' hρ
  refine ⟨k, hk', j, hj', ?_⟩
  simpa only [List.getD_eq_getElem _ _ hj'] using hρ

/-- `f̄` is separable at a good prime. -/
lemma redF_separable (f : PQ) (gw : GoodW) (n : ℕ) (hp5 : goodRed5 p n f gw = true) :
    (redPoly (p := p) (CPolynomial.toPoly f)).Separable := by
  obtain ⟨-, hfp, hsp, htp, -, hgw⟩ := goodRed5_unpack hp5
  have hfi := qInt_toPoly (p := p) f hfp
  have hsi := qInt_toPoly (p := p) gw.s hsp
  have hti := qInt_toPoly (p := p) gw.t htp
  have hB := congrArg (redPoly (p := p)) (bezout_toPoly hgw)
  rw [redPoly_add (qInt_mul hsi hfi) (qInt_mul hti (qInt_derivative hfi)), redPoly_mul hsi hfi,
    redPoly_mul hti (qInt_derivative hfi), redPoly_derivative hfi, redPoly_one] at hB
  exact ⟨_, _, hB⟩

/-- `ordK` of a nonzero constant is finite. -/
lemma ordK_cstK_coe {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) (F q : K[X]) (hq : q ≠ 0) (P : PtK K) :
    ∃ z : ℤ, ordK n F (cstK n q) P = z := by
  rcases P with _ | ⟨ξ, η⟩
  · exact ⟨_, ordK_cstK_inf n F q hq⟩
  · exact ⟨_, ordK_cstK_aff n hn F q hq ξ η⟩

/-- Cancelling a finite order. -/
lemma wt_cancel (a z e : ℤ) (o : WithTop ℤ) (h : (a : WithTop ℤ) + z + e = z + o) :
    o = ((a + e : ℤ) : WithTop ℤ) := by
  induction o using WithTop.recTopCoe with
  | top => rw [WithTop.add_top] at h; exact absurd h (by norm_cast)
  | coe c => norm_cast at h ⊢; omega

/-- **Completeness for one `N`.** A principal `N·D̄` over `𝓀[𝕂]` makes the system for `N` solvable
over `ZMod p`. -/
theorem solvable_of_linEq (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ)
    (hlin : LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) :
    solvableN p C f s m N = true := by
  classical
  have h : superM1 C = true := by
    have h' := hs
    simp only [checkSuppP, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1.1
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpack hp5
  have hn2 := two_le_n_of_superF hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irr C h s hs _ (List.getElem_mem k.2)).1
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  set Fb := redPoly (p := p) (CPolynomial.toPoly f) with hFb
  have hFdeg : Fb.natDegree = f.natDegree := by
    rw [hFb, natDegree_redPoly_eq _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : Fb ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hFdeg
    rw [← hFdeg, Nat.gcd_zero_right] at hgcd
    omega
  have hgcd' : Nat.gcd C.n Fb.natDegree = 1 := by rw [hFdeg]; exact hgcd
  have hFsq : Squarefree Fb := (redF_separable f gw C.n hp5).squarefree
  have hFK : (CPolynomial.toPoly (oRedP p f)).map (algebraMap (ZMod p) 𝓀[𝕂]) = Fb := redP_spec f hfi
  set q := qBar (p := p) s m N with hqdef
  have hq0 : q ≠ 0 := (qBar_monic s f hsep hπm m N).ne_zero
  set E := N • redDiv (p := p) C f D with hE
  obtain ⟨b', q', hpr⟩ := hlin
  rw [sub_zero] at hpr
  have hb'0 := prinK_b_ne_zero' C.n hn Fb E b' q' hpr
  obtain ⟨hq'0, -, hord⟩ := hpr
  -- the order of `q̄·b′`
  have hbq_ord : ∀ P, onCurveK C.n Fb P → ordK C.n Fb (smulK q b') P =
      ordK C.n Fb (cstK C.n q) P + ordK C.n Fb (cstK C.n q') P + ((E P : ℤ) : WithTop ℤ) := by
    intro P hP
    rw [ordK_mul C.n hnK Fb hF0 _ _ _ (isProdRep_cstK_smul C.n hn Fb q b') P hP, hord P hP, add_assoc]
  -- `q′ ∣ q̄·b′_k`
  have hdvd : ∀ k, q' ∣ smulK q b' k := by
    refine dvd_of_ordK_ge C.n hnK hn2 Fb hF0 hFsq (smulK q b') q' hq'0 fun ξ η hon => ?_
    rw [hbq_ord (some (ξ, η)) hon]
    have hdom := dom_aff C h f hf gw hp5 s hs hsep m hm D hD N ξ η hon
    calc ordK C.n Fb (cstK C.n q') (some (ξ, η))
        = 0 + ordK C.n Fb (cstK C.n q') (some (ξ, η)) := (zero_add _).symm
      _ ≤ (ordK C.n Fb (cstK C.n q) (some (ξ, η)) + ((E (some (ξ, η)) : ℤ) : WithTop ℤ)) +
          ordK C.n Fb (cstK C.n q') (some (ξ, η)) := add_le_add hdom le_rfl
      _ = _ := add_right_comm _ _ _
  choose b hb using hdvd
  have hbq' : smulK q b' = smulK q' b := funext fun k => hb k
  -- `div(b/q̄) = N·D̄`
  have hb_ord : ∀ P, onCurveK C.n Fb P →
      ordK C.n Fb b P = ordK C.n Fb (cstK C.n q) P + ((E P : ℤ) : WithTop ℤ) := by
    intro P hP
    have h1 := ordK_mul C.n hnK Fb hF0 _ _ _ (isProdRep_cstK_smul C.n hn Fb q' b) P hP
    rw [← hbq', hbq_ord P hP] at h1
    obtain ⟨a, ha⟩ := ordK_cstK_coe C.n hn Fb q hq0 P
    obtain ⟨z, hz⟩ := ordK_cstK_coe C.n hn Fb q' hq'0 P
    rw [ha, hz] at h1
    rw [ha, wt_cancel a z (E P) _ h1, WithTop.coe_add]
  have hb0 : b ≠ 0 := by
    intro h0
    apply hb'0
    funext k
    have := hb k
    rw [h0, Pi.zero_apply, mul_zero] at this
    simp only [smulK] at this
    exact (mul_eq_zero.1 this).resolve_left hq0
  -- the unknowns
  set U := ordUnknowns C.n f.natDegree s m N with hU
  have hUn : ∀ j : Fin U.length, (U.get j).1 < C.n := fun j =>
    ((mem_ordUnknowns C.n f.natDegree hn s m N _ _).1 (show ((U.get j).1, (U.get j).2) ∈ U from
      List.get_mem _ _)).1
  have hsupp : ∀ (k : Fin C.n) (l : ℕ), (b k).coeff l ≠ 0 → ((k : ℕ), l) ∈ U := by
    -- the weight at `∞`
    set S : ℕ := ((List.range s.fins.length).map fun i =>
        ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum with hS
    have hSz : (S : ℤ) = ((List.range s.fins.length).map fun i =>
        (((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ) : ℤ)).sum := by
      rw [hS, Nat.cast_list_sum, List.map_map]; rfl
    have htopW : topW C.n s m N = (C.n : ℤ) * S - N * m.inf.getD 0 0 := by rw [topW, hSz]
    have hinf : ordK C.n Fb b none = ((-topW C.n s m N : ℤ) : WithTop ℤ) := by
      rw [hb_ord none trivial, ordK_cstK_inf _ _ _ hq0, hqdef, natDegree_qBar s f hsep hπm m N, hE,
        Finsupp.smul_apply, redDiv_none C h f hf gw hp5 s hs m hm hsep D hD, nsmul_eq_mul, ← hS,
        ← WithTop.coe_add, htopW]
      congr 1
      push_cast
      ring
    have hN0 := nrmK_ne_zero_of_ne C.n hnK Fb hF0 hgcd' b hb0
    have htop : 0 ≤ topW C.n s m N := by
      have h1 := hinf
      simp only [ordK, hN0, ite_false] at h1
      have h2 : -((nrmK C.n Fb b).natDegree : ℤ) = -topW C.n s m N := by exact_mod_cast h1
      omega
    have hw := weight_le_of_ordK_inf C.n hnK Fb hF0 hgcd' b (topW C.n s m N).toNat (by
      rw [hinf, Int.toNat_of_nonneg htop])
    intro k l hkl
    have hbk : b k ≠ 0 := fun h0 => hkl (by rw [h0, coeff_zero])
    have hwk := hw k hbk
    have hl : l ≤ (b k).natDegree := le_natDegree_of_ne_zero hkl
    rw [hFdeg] at hwk
    refine (mem_ordUnknowns C.n f.natDegree hn s m N _ _).2 ⟨k.2, ?_, ?_⟩
    · have : ((k : ℕ) * f.natDegree : ℤ) ≤ topW C.n s m N := by
        have h3 : ((C.n * (b k).natDegree + (k : ℕ) * f.natDegree : ℕ) : ℤ) ≤ (topW C.n s m N).toNat := by
          exact_mod_cast hwk
        rw [Int.toNat_of_nonneg htop] at h3
        push_cast at h3
        nlinarith
      linarith
    · have h3 : ((C.n * (b k).natDegree + (k : ℕ) * f.natDegree : ℕ) : ℤ) ≤ (topW C.n s m N).toNat := by
        exact_mod_cast hwk
      rw [Int.toNat_of_nonneg htop] at h3
      push_cast at h3
      have : (C.n : ℤ) * l ≤ C.n * (b k).natDegree := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
      linarith
  set v := vOf C.n U b with hvdef
  have hbv : bVecL C.n U v = b := bVecL_vOf C.n U (ordUnknowns_nodup _ _ _ _ _) b hsupp
  have hv0 : v ≠ 0 := vOf_ne_zero C.n U (ordUnknowns_nodup _ _ _ _ _) b hsupp hb0
  -- every row holds over `𝓀[𝕂]`
  have hrows : ∀ ρ ∈ rowsAll p C.n (oRedP p f) s m N U,
      ∑ j : Fin U.length, algebraMap (ZMod p) 𝓀[𝕂] (ρ.getD j.1 0) * v j = 0 := by
    intro ρ hρ
    obtain ⟨k, hk, j, hj, hρ⟩ := rowsAll_mem hρ
    set kk : Fin s.fins.length := ⟨k, hk⟩ with hkk
    set jj : Fin (s.fins[(kk : ℕ)]).places.length := ⟨j, hj⟩ with hjj
    have hfw : s.fins[(kk : ℕ)] ∈ s.fins := List.getElem_mem kk.2
    obtain ⟨hπmk, hπik⟩ := pi_monic_irr C h s hs _ hfw
    set w := (s.fins[(kk : ℕ)]).places.get jj with hwdef
    have hww : (s.fins[k]).places[j] = w := rfl
    set a := (denExp s m N).getD k 0 with ha
    set mw := (m.fin.getD k []).getD j 0 with hmw
    have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_ge s m N k hk j hj
    rw [hww] at hρ
    split_ifs at hρ with he
    · -- an unramified place
      have hnd : ¬ CPolynomial.toPoly (s.fins[(kk : ℕ)]).π ∣ CPolynomial.toPoly f := by
        intro hd
        have := ((single_ram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd).2 jj).1
        rw [← hwdef, he] at this
        omega
      have hcop : IsCoprime (redPoly (p := p) (CPolynomial.toPoly (s.fins[(kk : ℕ)]).π)) Fb :=
        (hsep.2.2 _ hfw).resolve_left hnd
      have hpc := placeCheck_of ((checkFibre_spec (hsF.fibs _ hfw)).1 w (List.get_mem _ _))
      have hμm : (CPolynomial.toPoly (oRedP p w.μ)).Monic :=
        oRedP_monic _ (monic_of_checkIrrQZ hpc.μIrr)
      have hc0 : 0 ≤ (a : ℤ) + N * mw := by
        have := (ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
        rw [he] at this hdom
        have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
        push_cast at this
        linarith
      refine unram_rows_of_coeff C.n hnK (oRedP p f) w _ U hUn v hμm
        (musep_red C h f hf gw hp5 s hs hint hsep kk jj) (fun θ hθ => ?_) ρ hρ
      obtain ⟨hx, hon, hDv⟩ := unram_pt C h f hf gw hp5 s hs hint hsep m hm D hD kk jj θ hθ
      have hη := hroots_unram C h f hf gw hp5 s hs hint hsep _ hfw hcop jj θ hθ
      refine ⟨hη, by rw [hFK]; exact hon, oInv_spec C.n hnK _ _ hμm
        (fun t ht => hroots_unram C h f hf gw hp5 s hs hint hsep _ hfw hcop jj t ht) θ hθ, ?_⟩
      rw [hbv, hFK]
      intro i hi
      have hge := hb_ord (some (_, _)) hon
      rw [ordK_cstK_aff _ hn _ _ hq0, oqZ, if_neg hη, hqdef, rootMult_qBar s f hsep hπm m N kk _ hx,
        hE, Finsupp.smul_apply, hDv, nsmul_eq_mul, ← WithTop.coe_add] at hge
      simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true] at hge
      have hle : ((((a : ℤ) + N * mw).toNat : ℕ) : ℕ∞) ≤ _ := le_of_ofENat_ge _ _ (by
        rw [hge, Int.toNat_of_nonneg hc0])
      exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hi) hle)
    · -- a ramified place
      have hd : CPolynomial.toPoly (s.fins[(kk : ℕ)]).π ∣ CPolynomial.toPoly f := by
        by_contra hd
        exact he (e_eq_one_unram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd
          ((hπik.coprime_iff_not_dvd).2 hd) jj)
      have hwe : w.e = C.n := ((single_ram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd).2 jj).1
      refine ram_rows_of_dvd C.n (oRedP p (s.fins[k]).π) (oRedP_monic _ hπmk) _ U v (fun k' => ?_) ρ hρ
      rw [hbv]
      by_cases hc : (C.n : ℤ) * a + N * mw - (k' : ℕ) ≤ 0
      · rw [ceilPos, if_pos hc, pow_zero, Polynomial.map_one]
        exact one_dvd _
      · push Not at hc
        have hc0 : 0 ≤ (C.n : ℤ) * a + N * mw := by omega
        set m' := ((C.n : ℤ) * a + N * mw).toNat with hm'
        have hm'z : (m' : ℤ) = (C.n : ℤ) * a + N * mw := Int.toNat_of_nonneg hc0
        rw [← hm'z, ceilPos_eq m' C.n k' hn k'.2, Polynomial.map_pow, redP_spec _ (hsep.1 _ hfw)]
        refine pow_dvd_of_roots _ (redPoly_pi_monic s f hsep hπm kk).1 (sep_fibre s f hsep kk).1 _ _
          fun x hx => ?_
        have hx0 : (redPoly (p := p) (CPolynomial.toPoly (s.fins[(kk : ℕ)]).π)).eval x = 0 :=
          (mem_roots (redPoly_pi_monic s f hsep hπm kk).1.ne_zero).1 hx
        obtain ⟨hFx, hDx⟩ := ram_pt C h f hf gw hp5 s hs hsep m hm D hD kk hd x hx0 jj
        have hon : (0 : 𝓀[𝕂]) ^ C.n = Fb.eval x := by rw [hFx, zero_pow (by omega)]
        have hge : ((m' : ℤ) : WithTop ℤ) ≤ ordK C.n Fb b (some (x, 0)) := by
          rw [hb_ord (some (x, 0)) hon, ordK_cstK_aff _ hn _ _ hq0, oqZ, if_pos rfl, hqdef,
            rootMult_qBar s f hsep hπm m N kk _ hx0, hE, Finsupp.smul_apply, hDx, nsmul_eq_mul,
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
  have hA := mulVec_map_eq_zero (algebraMap (ZMod p) 𝓀[𝕂]) _ U _ (fun i j => rfl) v hrows
  obtain ⟨u, hu, hAu⟩ := exists_ne_zero_of_map _ _ v hv0 hA
  exact kernel_any_of _ u hu hAu

/-- **M1-S10 (the order search is complete; review H-2: with the same hypotheses).** -/
theorem ordRed_complete (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)]
    (f : PQ) (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f)
    (fuel : ℕ) (hfuel : ordFuel p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRed p C s m fuel = some N := by
  classical
  letI : Algebra (ZMod p) 𝓀[PadicAlgCl p] := Risch.JacK.zmodK.toAlgebra
  have h : superM1 C = true := by
    have h' := hs
    simp only [checkSuppP, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1.1
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨hmod, hfp, -, -, hlc, -⟩ := goodRed5_unpack hp5
  have hn2 := two_le_n_of_superF hf
  have hnK : ((C.n : ℕ) : 𝓀[PadicAlgCl p]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hfi := qInt_toPoly (p := p) f hfp
  obtain ⟨D, hD⟩ := wdiv_exists_of C _ _ _ _ s m hsF hm
  -- `D̄` over `𝔽_p`: the hypotheses of `ordFuel_bound` (as in `redDiv_torsion`)
  set F' : (ZMod p)[X] := (zLift (CPolynomial.toPoly f) hfi).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have hF' : F'.map (algebraMap (ZMod p) 𝓀[PadicAlgCl p]) = redPoly (p := p) (CPolynomial.toPoly f) :=
    redPoly_eq_map _ hfi
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F'.natDegree = f.natDegree := by
    have h1 : (F'.map (algebraMap (ZMod p) 𝓀[PadicAlgCl p])).natDegree = F'.natDegree := natDegree_map _
    rw [hF', natDegree_redPoly_eq _ hlc', ← CPolynomial.natDegree_toPoly] at h1
    exact h1.symm
  have hgcd' : Nat.gcd C.n F'.natDegree = 1 := by rw [hdF]; exact hgcd
  have hDc : ∀ Q, redDiv (p := p) C f D Q ≠ 0 →
      onCurveK C.n (F'.map (algebraMap (ZMod p) 𝓀[PadicAlgCl p])) Q := by
    intro Q hQ
    rw [hF']
    obtain ⟨u, -, hne⟩ := exists_ptsRed_ne C f D Q hQ
    exact ptsRed_onCurve C f hf gw hgw hfi u Q hne
  have hdeg0 : degK (redDiv (p := p) C f D) = 0 := by
    rw [redDiv_deg_of C f hf gw hgw hgcd _ _ _ _ s m hsF hm D (fun u => congrFun hD u)]
    simpa only [degW] using hdeg
  have hfrob := redDiv_frob_of C f hf gw hp5 hgcd _ _ _ _ s m hsF hm hint D (fun u => congrFun hD u)
  have halg := redDiv_alg_of C f hf gw hgw _ _ _ _ s m hsF hint D (fun u => congrFun hD u)
  obtain ⟨N, hN1, hNle, hlin⟩ := ordFuel_bound (K := 𝓀[PadicAlgCl p]) p C.n hn2 hnK F'
    (by rw [hF']; exact redF_separable f gw C.n hp5) hgcd' (redDiv (p := p) C f D) hDc hdeg0 hfrob
    halg
  rw [hF'] at hlin
  rw [hdF] at hNle
  have hsolv := solvable_of_linEq C f hf gw hp5 s hs m hm hint hsep D hD N hlin
  -- the search meets `N`
  rw [ordRed, hf]
  dsimp only
  cases hfind : ((List.range fuel).map (· + 1)).find? (solvableN p C f s m) with
  | some N' => exact ⟨N', rfl⟩
  | none =>
    have hmem : N ∈ (List.range fuel).map (· + 1) :=
      List.mem_map.2 ⟨N - 1, List.mem_range.2 (by omega), by omega⟩
    have := List.find?_eq_none.1 hfind N hmem
    rw [hsolv] at this
    exact absurd rfl this

end Risch.AlgC.M1
