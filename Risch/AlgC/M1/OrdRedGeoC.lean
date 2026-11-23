import Risch.AlgC.M1.OrdRedConv

/-!
# ADR 0054 `ordRed`: the reduced points, read backwards (towards M1-S10)

Completeness needs, at every root `t` of a listed place's `μ̄`, the reduced point and its
multiplicity, and that `μ̄` is separable (soundness only evaluated at given points):

* `exists_root_lift`: a root of `ā` (`a` monic, `p`-integral) is the reduction of a root of `a`.
* `unram_pt`: at a root `t` of `μ̄_w`, `(ᾱ(t), ȳ₀(t))` lies on `C̄` over a root of `π̄`, and `red D`
  is `m_w` there.
* `musep_red`: `μ̄_w` is separable (reduction is injective on the points over the fibre, `red_inj`,
  and the points over `w` correspond to the roots of `μ_w`, `pt_root_injective_of`).
* `ram_pt`: on a branch fibre, every root `x` of `π̄` gives the point `(x, 0)` of `C̄`, where `red D`
  is the place's multiplicity.
* `dom_aff`: the denominator `q̄` clears `N·red D` at every affine point of `C̄`.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgC : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

/-- **A root of the reduction lifts.** -/
lemma exists_root_lift (a : PQ) (ham : (CPolynomial.toPoly a).Monic) (hai : polyInt p a = true)
    (t : 𝓀[𝕂]) (ht : (redPoly (p := p) (CPolynomial.toPoly a)).eval t = 0) :
    ∃ θ : 𝕂, aeval θ (CPolynomial.toPoly a) = 0 ∧ ‖θ‖ ≤ 1 ∧ Risch.JacK.rd θ = t := by
  classical
  set G := toKK (p := p) (CPolynomial.toPoly a) with hG
  have hGm : G.Monic := ham.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKK _ (qInt_toPoly _ hai)
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hθ
    exact norm_le_one_of_root _ ham hai θ hθ
  have htr : t ∈ (Risch.JacK.redP G).roots := by
    have hne : Risch.JacK.redP G ≠ 0 := by
      rw [redP_prod G hGm hGi hGr]
      exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
    rw [mem_roots hne, IsRoot]
    exact ht
  rw [roots_redP G hGm hGi hGr] at htr
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 htr
  refine ⟨θ, ?_, hGr θ hθ, rfl⟩
  rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hθ
  exact hθ

section Pts

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
  (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
  (hs : checkSuppP C s = true)
  (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
    polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
  (hsep : SepRed p s f)

/-- The reduced witness at `rd θ` is the reduction of the point at `θ`. -/
lemma oEv_rd_witness (w : PlaceW) (hμm : (CPolynomial.toPoly w.μ).Monic) (hμi : polyInt p w.μ = true)
    (hαi : polyInt p w.α = true) (hyi : polyInt p (lget w.ys 0) = true) (θ : 𝕂)
    (hθ : aeval θ (CPolynomial.toPoly w.μ) = 0) (hθ1 : ‖θ‖ ≤ 1) :
    oEv (Risch.JacK.rd θ) (oRedP p w.μ) = 0 ∧
    oEv (Risch.JacK.rd θ) ((oRedP p w.α).modByMonic (oRedP p w.μ)) =
      Risch.JacK.rd (aeval θ (CPolynomial.toPoly w.α)) ∧
    oEv (Risch.JacK.rd θ) (oRedP p (lget w.ys 0)) =
      Risch.JacK.rd (aeval θ (CPolynomial.toPoly (lget w.ys 0))) := by
  have hφ : oEv (Risch.JacK.rd θ) (oRedP p w.μ) = 0 := by
    rw [oEv_oRedP _ hμi, ← rd_aeval _ hμi θ hθ1, hθ, rd_zero]
  refine ⟨hφ, ?_, ?_⟩
  · rw [φ_modByMonic _ _ _ (oRedP_monic _ hμm) hφ, oEv_oRedP _ hαi, ← rd_aeval _ hαi θ hθ1]
  · rw [oEv_oRedP _ hyi, ← rd_aeval _ hyi θ hθ1]

include h hf hp5 hs hint hsep in
/-- **The reduced point at a root of `μ̄_w`.** -/
theorem unram_pt (m : Mults) (hm : checkMults s m = true) (D : Divisor C) (hD : ⇑D = wdivFun C s m)
    (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length) (t : 𝓀[𝕂])
    (ht : oEv t (oRedP p ((s.fins[(k : ℕ)]).places.get j).μ) = 0) :
    (redPoly (p := p) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval
        (oEv t ((oRedP p ((s.fins[(k : ℕ)]).places.get j).α).modByMonic
          (oRedP p ((s.fins[(k : ℕ)]).places.get j).μ))) = 0 ∧
    (oEv t (oRedP p (lget ((s.fins[(k : ℕ)]).places.get j).ys 0))) ^ C.n =
      (redPoly (p := p) (CPolynomial.toPoly f)).eval
        (oEv t ((oRedP p ((s.fins[(k : ℕ)]).places.get j).α).modByMonic
          (oRedP p ((s.fins[(k : ℕ)]).places.get j).μ))) ∧
    redDiv (p := p) C f D (some (oEv t ((oRedP p ((s.fins[(k : ℕ)]).places.get j).α).modByMonic
        (oRedP p ((s.fins[(k : ℕ)]).places.get j).μ)),
      oEv t (oRedP p (lget ((s.fins[(k : ℕ)]).places.get j).ys 0)))) =
      (m.fin.getD k []).getD j 0 := by
  classical
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπm, hπi⟩ := pi_monic_irr C h s hs _ hfw
  have hfib := hsF.fibs _ hfw
  set w := (s.fins[(k : ℕ)]).places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint _ hfw w (List.get_mem _ _)
  have pc := placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨θ, hθ, hθ1, rfl⟩ := exists_root_lift w.μ hμm hμi t (by rw [← oEv_oRedP _ hμi]; exact ht)
  obtain ⟨-, hx, hy⟩ := oEv_rd_witness w hμm hμi hαi hyi θ hθ hθ1
  rw [hx, hy]
  obtain ⟨v, hv⟩ := exists_place_listed C _ _ hsF.fin _ hfib hπi.ne_zero j
  have hov : OverPl (p := p) C f (.inl v) (some (aeval θ (CPolynomial.toPoly w.α),
      aeval θ (CPolynomial.toPoly (lget w.ys 0)))) :=
    (overPl_iff_root_of C f hf gw hgw _ _ _ _ s hsF _ hfw w (List.get_mem _ _) v hv _).2 ⟨θ, hθ, rfl⟩
  obtain ⟨ξ', η', he, hπ', hη'⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _ hov
  have hDv := redDiv_at_red C h f hf gw hp5 s hs m hm hsep D hD k j v hv _ hov
  rw [he] at hDv
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  rw [he.1, he.2]
  obtain ⟨hξ1, -, hroot, hred⟩ := red_pt_facts C.n hn f hfi _ hπm (hsep.1 _ hfw) ξ' η' hπ' hη'
  refine ⟨hroot, hred, ?_⟩
  rw [← hDv]
  simp [redPt, hξ1]

include h hf hp5 hs hint hsep in
/-- **`μ̄_w` is separable.** Distinct roots of `μ_w` give distinct points over `w`
(`pt_root_injective_of`), whose reductions are distinct (`red_inj`); the reduced point at `rd θ` is
a function of `rd θ`. -/
theorem musep_red (k : Fin s.fins.length) (j : Fin (s.fins[(k : ℕ)]).places.length) :
    ((CPolynomial.toPoly (oRedP p ((s.fins[(k : ℕ)]).places.get j).μ)).map
      (algebraMap (ZMod p) 𝓀[𝕂])).Separable := by
  classical
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨-, hπi⟩ := pi_monic_irr C h s hs _ hfw
  have hπm' : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irr C h s hs _ (List.getElem_mem k'.2)).1
  have hfib := hsF.fibs _ hfw
  set w := (s.fins[(k : ℕ)]).places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint _ hfw w (List.get_mem _ _)
  have pc := placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  rw [redP_spec _ hμi, redPoly]
  set G := toKK (p := p) (CPolynomial.toPoly w.μ) with hG
  have hGm : G.Monic := hμm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKK _ (qInt_toPoly _ hμi)
  have hGroot : ∀ θ ∈ G.roots, aeval θ (CPolynomial.toPoly w.μ) = 0 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hθ; exact hθ
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ => norm_le_one_of_root _ hμm hμi θ (hGroot θ hθ)
  have hGnd : G.roots.Nodup := nodup_roots (hμirr.separable.map)
  have hne : Risch.JacK.redP G ≠ 0 := by
    rw [redP_prod G hGm hGi hGr]
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  refine (nodup_roots_iff_of_splits hne (IsAlgClosed.splits _)).1 ?_
  rw [roots_redP G hGm hGi hGr]
  refine Multiset.Nodup.map_on ?_ hGnd
  intro θ₁ h₁ θ₂ h₂ he
  obtain ⟨v, hv⟩ := exists_place_listed C _ _ hsF.fin _ hfib hπi.ne_zero j
  have hov : ∀ θ, aeval θ (CPolynomial.toPoly w.μ) = 0 →
      OverPl (p := p) C f (.inl v) (some (aeval θ (CPolynomial.toPoly w.α),
        aeval θ (CPolynomial.toPoly (lget w.ys 0)))) := fun θ hθ =>
    (overPl_iff_root_of C f hf gw hgw _ _ _ _ s hsF _ hfw w (List.get_mem _ _) v hv _).2 ⟨θ, hθ, rfl⟩
  obtain ⟨ξ₁, η₁, he₁, hπ₁, hη₁⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _
    (hov θ₁ (hGroot θ₁ h₁))
  obtain ⟨ξ₂, η₂, he₂, hπ₂, hη₂⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ hfw j v hv _
    (hov θ₂ (hGroot θ₂ h₂))
  simp only [Option.some.injEq, Prod.mk.injEq] at he₁ he₂
  obtain ⟨-, hx₁, hy₁⟩ := oEv_rd_witness w hμm hμi hαi hyi θ₁ (hGroot θ₁ h₁) (hGr θ₁ h₁)
  obtain ⟨-, hx₂, hy₂⟩ := oEv_rd_witness w hμm hμi hαi hyi θ₂ (hGroot θ₂ h₂) (hGr θ₂ h₂)
  rw [he] at hx₁ hy₁
  rw [hx₁, he₁.1] at hx₂
  rw [hy₁, he₁.2] at hy₂
  rw [he₂.1] at hx₂
  rw [he₂.2] at hy₂
  obtain ⟨-, hξ, hη⟩ := red_inj C.n hn hnK s f hfi hsep hπm' k k ξ₁ η₁ ξ₂ η₂ hπ₁ hη₁ hπ₂ hη₂ hx₂ hy₂
  exact pt_root_injective_of C f hf gw hgw _ _ _ _ s hsF _ hfw w (List.get_mem _ _) v hv θ₁ θ₂
    (hGroot θ₁ h₁) (hGroot θ₂ h₂) (by rw [he₁.1, he₂.1, hξ]) (by rw [he₁.2, he₂.2, hη])

include h hf hp5 hs hsep in
/-- **The points of a branch fibre.** -/
theorem ram_pt (m : Mults) (hm : checkMults s m = true) (D : Divisor C) (hD : ⇑D = wdivFun C s m)
    (k : Fin s.fins.length)
    (hdvd : CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CPolynomial.toPoly f) (x : 𝓀[𝕂])
    (hx : (redPoly (p := p) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0)
    (j : Fin (s.fins[(k : ℕ)]).places.length) :
    (redPoly (p := p) (CPolynomial.toPoly f)).eval x = 0 ∧
      redDiv (p := p) C f D (some (x, 0)) = (m.fin.getD k []).getD j 0 := by
  classical
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
  obtain ⟨hπm, hπi⟩ := pi_monic_irr C h s hs _ hfw
  have hfib := hsF.fibs _ hfw
  obtain ⟨ξ, hξ, hξ1, rfl⟩ := exists_root_lift _ hπm (hsep.1 _ hfw) x hx
  have hf0 : aeval ξ (CPolynomial.toPoly f) = 0 := by
    obtain ⟨c, hc⟩ := hdvd; rw [hc, map_mul, hξ, zero_mul]
  have hη : (0 : 𝕂) ^ C.n = aeval ξ (CPolynomial.toPoly f) := by rw [hf0, zero_pow (by omega)]
  obtain ⟨-, -, -, hred⟩ := red_pt_facts C.n hn f hfi _ hπm (hsep.1 _ hfw) ξ 0 hξ hη
  rw [rd_zero, zero_pow (by omega)] at hred
  refine ⟨hred.symm, ?_⟩
  obtain ⟨j', v, hv, hov⟩ := exists_listed_of_pt C f hf gw hgw _ _ hsF.fin _ hfib hπi ξ 0 hη hξ
  have hl1 := (single_ram C f hf gw hgw _ _ _ _ s hsF _ hfw hπi hn hgcd hdvd).1
  have hj : j' = j := Fin.ext (by have := j'.2; have := j.2; omega)
  subst hj
  have hDv := redDiv_at_red C h f hf gw hp5 s hs m hm hsep D hD k j' v hv _ hov
  rw [← hDv]
  simp [redPt, hξ1, rd_zero]

include h hf hp5 hs hsep in
/-- **`q̄` clears `N·red D` at every affine point of `C̄`.** -/
theorem dom_aff (m : Mults) (hm : checkMults s m = true) (D : Divisor C) (hD : ⇑D = wdivFun C s m)
    (N : ℕ) (x y : 𝓀[𝕂]) (hon : y ^ C.n = (redPoly (p := p) (CPolynomial.toPoly f)).eval x) :
    (0 : WithTop ℤ) ≤ ordK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (cstK C.n (qBar (p := p) s m N))
        (some (x, y)) + (((N • redDiv (p := p) C f D) (some (x, y)) : ℤ) : WithTop ℤ) := by
  classical
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irr C h s hs _ (List.getElem_mem k'.2)).1
  by_cases hk : ∃ k : Fin s.fins.length,
      (redPoly (p := p) (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
  · obtain ⟨k, hk⟩ := hk
    have hfw : s.fins[(k : ℕ)] ∈ s.fins := List.getElem_mem k.2
    obtain ⟨hπmk, hπik⟩ := pi_monic_irr C h s hs _ hfw
    obtain ⟨ξ, η, hπ, hη, rfl, rfl⟩ := exists_lift_pt C.n hn f hfi _ hπmk (hsep.1 _ hfw) x y hk hon
    obtain ⟨j, v, hv, hov⟩ := exists_listed_of_pt C f hf gw hgw _ _ hsF.fin _ (hsF.fibs _ hfw) hπik
      ξ η hη hπ
    have hξ1 := (red_pt_facts C.n hn f hfi _ hπmk (hsep.1 _ hfw) ξ η hπ hη).1
    have hred : redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by simp [redPt, hξ1]
    have hDv := redDiv_at_red C h f hf gw hp5 s hs m hm hsep D hD k j v hv _ hov
    rw [hred] at hDv
    set w := (s.fins[(k : ℕ)]).places.get j with hwdef
    set a := (denExp s m N).getD k 0 with ha
    set mw := (m.fin.getD k []).getD j 0 with hmw
    have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_ge s m N k k.2 j j.2
    rw [Finsupp.smul_apply, hDv, nsmul_eq_mul, ordK_cstK_aff _ hn _ _ (qBar_monic s f hsep hπm m N).ne_zero,
      oqZ, rootMult_qBar s f hsep hπm m N k _ hk, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    by_cases hd : CPolynomial.toPoly (s.fins[(k : ℕ)]).π ∣ CPolynomial.toPoly f
    · obtain ⟨-, he⟩ := single_ram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hd
      have hwe : w.e = C.n := (he j).1
      have hf0 : aeval ξ (CPolynomial.toPoly f) = 0 := by
        obtain ⟨c, hc⟩ := hd; rw [hc, map_mul, hπ, zero_mul]
      rw [hf0, pow_eq_zero_iff (by omega)] at hη
      subst hη
      rw [rd_zero, if_pos rfl]
      have := (ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) C.n : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      push_cast
      nlinarith
    · have hcopQ : IsCoprime (CPolynomial.toPoly (s.fins[(k : ℕ)]).π) (CPolynomial.toPoly f) :=
        (hπik.coprime_iff_not_dvd).2 hd
      have hwe : w.e = 1 := e_eq_one_unram C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hgcd hcopQ j
      have := (ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
      rw [hwe] at this hdom
      have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
      push_cast at this
      split_ifs <;> push_cast <;> nlinarith
  · push Not at hk
    rw [Finsupp.smul_apply, redDiv_off C h f hf gw hp5 s hs m hsep D hD x y hk, smul_zero,
      WithTop.coe_zero, add_zero]
    exact ordK_aff_nonneg _ _ _ _ _

end Pts

end Risch.AlgC.M1
