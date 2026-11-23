import Risch.AlgC.M1.OrdRedMain

/-!
# ADR 0054 `ordRed`: soundness over the fibres

* `lift_witness`: a point over a listed place comes from a root `θ` of the witness's `μ`; with
  `θ̄ = rd θ`, the reduced witness polynomials evaluate to the reduced point.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgF : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

/-- **The witness at a lifted point.** -/
theorem lift_witness (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (s : WSupp)
    (hsF : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) s)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (fw : FibreW) (hfw : fw ∈ s.fins) (j : Fin fw.places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C (fw.places.get j) v.asIdeal) (ξ η : 𝕂)
    (hP : OverPl (p := p) C f (.inl v) (some (ξ, η))) :
    ∃ θ : 𝓀[𝕂], oEv θ (oRedP p (fw.places.get j).μ) = 0 ∧
      oEv θ ((oRedP p (fw.places.get j).α).modByMonic (oRedP p (fw.places.get j).μ)) = Risch.JacK.rd ξ ∧
      oEv θ (oRedP p (lget (fw.places.get j).ys 0)) = Risch.JacK.rd η := by
  have hfib := hsF.fibs fw hfw
  set w := fw.places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w (List.get_mem _ _)
  have pc := placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨θ, hθ, he⟩ := (overPl_iff_root_of C f hf gw hgw _ _ _ _ s hsF fw hfw w (List.get_mem _ _)
    v hv _).1 hP
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hθ1 : ‖θ‖ ≤ 1 := norm_le_one_of_root _ hμm hμi θ hθ
  have hφ : oEv (Risch.JacK.rd θ) (oRedP p w.μ) = 0 := by
    rw [oEv_oRedP _ hμi, ← rd_aeval _ hμi θ hθ1, hθ, rd_zero]
  refine ⟨Risch.JacK.rd θ, hφ, ?_, ?_⟩
  · rw [φ_modByMonic _ _ _ (oRedP_monic _ hμm) hφ, oEv_oRedP _ hαi, ← rd_aeval _ hαi θ hθ1]
  · rw [oEv_oRedP _ hyi, ← rd_aeval _ hyi θ hθ1]

/-- **On an unramified fibre, `ȳ₀` vanishes at no root of `μ̄`.** -/
theorem hroots_unram (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f) (fw : FibreW) (hfw : fw ∈ s.fins)
    (hcop : IsCoprime (redPoly (p := p) (CPolynomial.toPoly fw.π)) (redPoly (p := p) (CPolynomial.toPoly f)))
    (j : Fin fw.places.length) (t : 𝓀[𝕂]) (ht : oEv t (oRedP p (fw.places.get j).μ) = 0) :
    oEv t (oRedP p (lget (fw.places.get j).ys 0)) ≠ 0 := by
  classical
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hfib := hsF.fibs fw hfw
  set w := fw.places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w (List.get_mem _ _)
  have pc := placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  -- `t` is the reduction of a root of `μ`
  set G := toKK (p := p) (CPolynomial.toPoly w.μ) with hG
  have hGm : G.Monic := hμm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKK _ (qInt_toPoly _ hμi)
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hθ
    exact norm_le_one_of_root _ hμm hμi θ hθ
  have htr : t ∈ (Risch.JacK.redP G).roots := by
    have hne : Risch.JacK.redP G ≠ 0 := by
      rw [redP_prod G hGm hGi hGr]
      exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
    rw [mem_roots hne, IsRoot]
    rw [oEv_oRedP _ hμi] at ht
    exact ht
  rw [roots_redP G hGm hGi hGr] at htr
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 htr
  have hθ0 : aeval θ (CPolynomial.toPoly w.μ) = 0 := by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hθ; exact hθ
  have hθ1 := hGr θ hθ
  -- the point over `w` at `θ`
  obtain ⟨v, hv⟩ := exists_place_listed C _ _ hsF.fin fw hfib (pi_monic_irr C h s hs fw hfw).2.ne_zero j
  have hov : OverPl (p := p) C f (.inl v) (some (aeval θ (CPolynomial.toPoly w.α),
      aeval θ (CPolynomial.toPoly (lget w.ys 0)))) :=
    (overPl_iff_root_of C f hf gw hgw _ _ _ _ s hsF fw hfw w (List.get_mem _ _) v hv _).2 ⟨θ, hθ0, rfl⟩
  obtain ⟨ξ', η', he, hπ', hη'⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF fw hfw j v hv _ hov
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨hξe, hηe⟩ := he
  obtain ⟨hξ1', -, hroot, hred⟩ := red_pt_facts C.n hn f hfi _ (pi_monic_irr C h s hs fw hfw).1
    (hsep.1 _ hfw) ξ' η' hπ' hη'
  rw [oEv_oRedP _ hyi, ← rd_aeval _ hyi θ hθ1, hηe]
  intro h0
  rw [h0, zero_pow (by omega)] at hred
  obtain ⟨u, v', huv⟩ := hcop
  have := congrArg (eval (Risch.JacK.rd ξ')) huv
  rw [eval_add, eval_mul, eval_mul, hroot, ← hred, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

/-- **Over a fibre.** -/
theorem hge_fib (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ)
    (v : Fin (ordUnknowns C.n f.natDegree s m N).length → ZMod p)
    (hrows : ∀ ρ ∈ rowsAll p C.n (oRedP p f) s m N (ordUnknowns C.n f.natDegree s m N),
      ∑ j : Fin (ordUnknowns C.n f.natDegree s m N).length, ρ.getD j.1 0 * v j = 0)
    (x y : 𝓀[𝕂]) (hon : y ^ C.n = (redPoly (p := p) (CPolynomial.toPoly f)).eval x)
    (k : Fin s.fins.length)
    (hk : (redPoly (p := p) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0) :
    ordK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (cstK C.n (qBar (p := p) s m N))
        (some (x, y)) + (((N • redDiv (p := p) C f D) (some (x, y)) : ℤ) : WithTop ℤ) ≤
      ordK C.n (redPoly (p := p) (CPolynomial.toPoly f))
        (bK C.n (ordUnknowns C.n f.natDegree s m N) v) (some (x, y)) := by
  classical
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn2 := two_le_n_of_superF hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irr C h s hs _ (List.getElem_mem k'.2)).1
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπmk, hπik⟩ := pi_monic_irr C h s hs _ hfw
  have hFK : (CPolynomial.toPoly (oRedP p f)).map (algebraMap (ZMod p) 𝓀[𝕂]) =
      redPoly (p := p) (CPolynomial.toPoly f) := redP_spec f hfi
  have hU : ∀ j : Fin (ordUnknowns C.n f.natDegree s m N).length, ((ordUnknowns C.n f.natDegree s m N).get j).1 < C.n := fun j =>
    ((mem_ordUnknowns C.n f.natDegree hn s m N _ _).1 (show (((ordUnknowns C.n f.natDegree s m N).get j).1, ((ordUnknowns C.n f.natDegree s m N).get j).2) ∈ (ordUnknowns C.n f.natDegree s m N) from
      List.get_mem _ _)).1
  -- the lift, its place, the multiplicity there
  obtain ⟨ξ, η, hπ, hη, rfl, rfl⟩ := exists_lift_pt C.n hn f hfi _ hπmk (hsep.1 _ hfw) x y hk hon
  obtain ⟨j, w', hw', hov⟩ := exists_listed_of_pt C f hf gw hgw _ _ hsF.fin _ (hsF.fibs _ hfw) hπik
    ξ η hη hπ
  have hξ1 := (red_pt_facts C.n hn f hfi _ hπmk (hsep.1 _ hfw) ξ η hπ hη).1
  have hred : redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by simp [redPt, hξ1]
  have hDv := redDiv_at_red C h f hf gw hp5 s hs m hm hsep D hD k j w' hw' _ hov
  rw [hred] at hDv
  obtain ⟨θ, hφ, hx, hy⟩ := lift_witness C f hf gw hgw s hsF hint _ hfw j w' hw' ξ η hov
  set w := (s.fins[(k : ℕ)]).places.get j with hwdef
  set a := (denExp s m N).getD k 0 with ha
  set mw := (m.fin.getD k []).getD j 0 with hmw
  have hpc := placeCheck_of ((checkFibre_spec (hsF.fibs _ hfw)).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly (oRedP p w.μ)).Monic := oRedP_monic _ (monic_of_checkIrrQZ hpc.μIrr)
  have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_ge s m N k k.2 j j.2
  rw [Finsupp.smul_apply, hDv, nsmul_eq_mul, ordK_cstK_aff _ hn _ _ (qBar_monic s f hsep hπm m N).ne_zero,
    oqZ, rootMult_qBar s f hsep hπm m N k _ hk]
  by_cases hd : CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CPolynomial.toPoly f
  · -- a branch fibre: one place, `e = n`, `y = 0`
    obtain ⟨hl1, he⟩ := single_ram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd
    have hwe : w.e = C.n := (he j).1
    have hf0 : aeval ξ (CPolynomial.toPoly f) = 0 := by
      obtain ⟨c, hc⟩ := hd; rw [hc, map_mul, hπ, zero_mul]
    rw [hf0, pow_eq_zero_iff (by omega)] at hη
    subst hη
    rw [rd_zero, if_pos rfl]
    have hc0 : 0 ≤ (C.n : ℤ) * a + N * mw := by
      have := (ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) C.n : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      nlinarith
    have hrow : ∀ ρ ∈ rowsRam p C.n (oRedP p (s.fins[(k : ℕ)]).π)
        (((C.n * a + N * mw : ℤ).toNat : ℕ) : ℤ) (ordUnknowns C.n f.natDegree s m N),
        ∑ j : Fin (ordUnknowns C.n f.natDegree s m N).length, ρ.getD j.1 0 * v j = 0 := by
      intro ρ hρ
      rw [Int.toNat_of_nonneg hc0] at hρ
      apply hrows
      apply rows_sub C.n (oRedP p f) s m N (ordUnknowns C.n f.natDegree s m N) k k.2 j j.2
      rw [if_neg (by rw [show (s.fins[(k : ℕ)]).places[(j : ℕ)] = w from rfl, hwe]; omega)]
      exact hρ
    have hb := ord_ram_ge C.n hn (oRedP p (s.fins[(k : ℕ)]).π) (oRedP_monic _ hπmk)
      (C.n * a + N * mw : ℤ).toNat (ordUnknowns C.n f.natDegree s m N) v hrow (redPoly (p := p) (CPolynomial.toPoly f)) (Risch.JacK.rd ξ)
      (by rw [redP_spec _ (hsep.1 _ hfw)]; exact hk) (by rw [← hon, rd_zero, zero_pow (by omega)])
    refine le_trans (le_of_eq ?_) hb
    rw [← WithTop.coe_add, Int.toNat_of_nonneg hc0]
    push_cast
    rfl
  · -- an unramified fibre: `e = 1`, `y ≠ 0`
    have hcopQ : IsCoprime (CPolynomial.toPoly (s.fins[(k : ℕ)]).π) (CPolynomial.toPoly f) :=
      (hπik.coprime_iff_not_dvd).2 hd
    have hcop : IsCoprime (redPoly (p := p) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π))
        (redPoly (p := p) (CPolynomial.toPoly f)) := by
      rcases hsep.2.2 _ hfw with h1 | h1
      · exact absurd h1 hd
      · exact h1
    have hwe : w.e = 1 := e_eq_one_unram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hcopQ j
    have hy0 : Risch.JacK.rd η ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hon
      obtain ⟨u, u', huv⟩ := hcop
      have := congrArg (eval (Risch.JacK.rd ξ)) huv
      rw [eval_add, eval_mul, eval_mul, hk, ← hon, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    rw [if_neg hy0]
    have hc0 : 0 ≤ (a : ℤ) + N * mw := by
      have := (ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      push_cast at this
      linarith
    have hrow : ∀ ρ ∈ rowsUnram p C.n (oRedP p f) w ((a : ℤ) + N * mw).toNat (ordUnknowns C.n f.natDegree s m N),
        ∑ j : Fin (ordUnknowns C.n f.natDegree s m N).length, ρ.getD j.1 0 * v j = 0 := by
      intro ρ hρ
      apply hrows
      apply rows_sub C.n (oRedP p f) s m N (ordUnknowns C.n f.natDegree s m N) k k.2 j j.2
      rw [if_pos (by rw [show (s.fins[(k : ℕ)]).places[(j : ℕ)] = w from rfl, hwe])]
      exact hρ
    have hb := ord_unram_ge C.n hnK (oRedP p f) w ((a : ℤ) + N * mw).toNat (ordUnknowns C.n f.natDegree s m N) hU v hrow θ hμm hφ
      (by rw [hy]; exact hy0) (by rw [hy, hx, hFK]; exact hon)
      (oInv_spec C.n hnK _ _ hμm
        (fun t ht => hroots_unram C h f hf gw hp5 s hs hint hsep _ hfw hcop j t ht) θ hφ)
    rw [hx, hy, hFK] at hb
    refine le_trans (le_of_eq ?_) hb
    rw [← WithTop.coe_add, Int.toNat_of_nonneg hc0]

/-- **M1-S10s (the order search is sound; review H-2; amendment E items 4 and 6).** -/
theorem ordRed_sound (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f)
    (fuel N : ℕ) (hN : ordRed p C s m fuel = some N)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    1 ≤ N ∧ LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by
  classical
  letI : Algebra (ZMod p) 𝓀[PadicAlgCl p] := Risch.JacK.zmodK.toAlgebra
  have h : superM1 C = true := by
    have h' := hs
    simp only [checkSuppP, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1.1
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpack hp5
  have hn2 := two_le_n_of_superF hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[PadicAlgCl p]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irr C h s hs _ (List.getElem_mem k.2)).1
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFdeg : (redPoly (p := p) (CPolynomial.toPoly f)).natDegree = f.natDegree := by
    rw [natDegree_redPoly_eq _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : redPoly (p := p) (CPolynomial.toPoly f) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hFdeg
    rw [← hFdeg, Nat.gcd_zero_right] at hgcd
    omega
  -- the search's answer
  rw [ordRed, hf] at hN
  have hNmem := List.mem_of_find?_eq_some hN
  have hsolv := List.find?_some hN
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hNmem
  refine ⟨by omega, ?_⟩
  unfold solvableN at hsolv
  obtain ⟨v, hv0, hrows⟩ := exists_kernel_rows _ _ hsolv
  refine ⟨bK C.n (ordUnknowns C.n f.natDegree s m N) v, qBar (p := p) s m N, ?_⟩
  rw [sub_zero]
  have hbK : bK C.n (ordUnknowns C.n f.natDegree s m N) v ≠ 0 := by
    intro h0
    apply bVec_ne_zero C.n _ (ordUnknowns_nodup _ _ _ _ _) (fun j =>
      ((mem_ordUnknowns C.n f.natDegree hn s m N _ _).1 (show (((ordUnknowns C.n f.natDegree s m N).get j).1,
        ((ordUnknowns C.n f.natDegree s m N).get j).2) ∈ ordUnknowns C.n f.natDegree s m N from
        List.get_mem _ _)).1) v hv0
    funext k
    have := congrFun h0 k
    simp only [bK, Pi.zero_apply] at this
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod p) 𝓀[PadicAlgCl p]).injective).1 this
  apply prinK_of_ge C.n hn hnK _ _ _ _ (qBar_monic s f hsep hπm m N).ne_zero
    (nrmK_ne_zero_of_ne C.n hnK _ hF0 (by rw [hFdeg]; exact hgcd) _ hbK)
  · intro P hP
    have hP' : redDiv (p := p) C f D P ≠ 0 := by
      intro h0; apply hP; rw [Finsupp.smul_apply, h0, smul_zero]
    obtain ⟨u, -, hne⟩ := exists_ptsRed_ne C f D P hP'
    exact ptsRed_onCurve C f hf gw hgw (qInt_toPoly f hfi) u P hne
  · rw [degK_nsmul, redDiv_deg_of C f hf gw hgw hgcd _ _ _ _ s m hsF hm D (fun u => congrFun hD u)]
    simp only [degW] at hdeg
    rw [hdeg, mul_zero]
  · intro P hP
    rcases P with _ | ⟨x, y⟩
    · exact hge_inf C h f hf gw hp5 s hs m hm hsep D hD N v hv0
    · by_cases hk : ∃ k : Fin s.fins.length,
          (redPoly (p := p) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
      · obtain ⟨k, hk⟩ := hk
        exact hge_fib C h f hf gw hp5 s hs m hm hint hsep D hD N v hrows x y hP k hk
      · push Not at hk
        exact hge_off C h f hf gw hp5 s hs m hsep D hD N v x y hk

end Risch.AlgC.M1
