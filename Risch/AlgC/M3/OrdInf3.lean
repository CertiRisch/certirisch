import Risch.AlgC.M3.InfMatchRed3
import Risch.AlgC.M3.OrdAux3
import Risch.AlgC.M2.RB.OrdKSound

/-!
# ADR 0060 stage S5a: `ordRedK3`'s soundness at the points at infinity (`hge_inf3`)

At a point `.inr ū` of the reduced curve: `inf_red_match` gives the listed place `i` and the root `τ` with
`ū = θ̄_i(rd τ)` and `redDivσ3 D (.inr ū) = m_i`; `rowsInf3`'s rows for place `i` give `ord_{.inr ū} b̄ ≥ c_i − M`
(`ordInf_ge_of_rows`), `c_i − M = N·m_i − e·dq`, and `ord(q̄) = −e·dq` (`ordK3_cstK_inr`). Cyclic-specific.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M2
open Risch.AlgC.M1 (oEv oRedP oEv_apply rowsUnram denExp)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : Risch.AlgC.IrrCertSystem K W}

lemma minInf_le (l : List ℤ) : ∀ x ∈ l, minInf l ≤ x := by
  intro x hx
  unfold minInf
  have key : ∀ (l : List ℤ) (a : ℤ), ∀ y ∈ l, l.foldl min a ≤ y := by
    intro l
    induction l with
    | nil => intro a y hy; simp at hy
    | cons z l ih =>
      intro a y hy
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hy with rfl | hy
      · have : ∀ (l : List ℤ) (b : ℤ), l.foldl min b ≤ b := by
          intro l; induction l with
          | nil => intro b; simp
          | cons w l ih' => intro b; rw [List.foldl_cons]; exact (ih' _).trans (min_le_left _ _)
        exact (this l _).trans (min_le_right _ _)
      · exact ih _ y hy
  exact key l _ x hx

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgOI3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- **At the points at infinity** (cyclic-specific). -/
theorem hge_inf3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (hinf : HintInfK R C s)
    (N : ℕ) (v : Fin (ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N).length → ZMod R.p)
    (hrows : ∀ ρ ∈ rowsInf3 R.p C.n (oRedP R.p (liftP R f)) (liftS3 R s) m N
        ((List.range (liftS3 R s).fins.length).map fun i =>
          ((denExp (liftS3 R s) m N).getD i 0 * (((liftS3 R s).fins.getD i default).π.natDegree) : ℕ)).sum
        (ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N),
      ∑ j : Fin (ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N).length, ρ.getD j.1 0 * v j = 0)
    (ū : 𝓀[𝕂]) (hon : onCurveK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (.inr ū)) :
    ordK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N)) (.inr ū) +
        (((N • redDivσ3 σ₀ C f D) (.inr ū) : ℤ) : WithTop ℤ) ≤
      ordK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f))
        (Risch.AlgC.M1.bK C.n (ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N) v) (.inr ū) := by
  classical
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hlen : ∀ w ∈ s.inf.places, (infArith C.n f.natDegree).2.2.2 < w.ys.length := fun w hw => by
    have := (hinf w hw).2.2.2; rwa [hf, Option.getD_some] at this
  have hn2 := two_le_n_of_superFK hf
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hUmem : ∀ kl ∈ ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N, kl.1 < C.n ∧
      (C.n : ℤ) * kl.2 + kl.1 * (liftP R f).natDegree ≤ topW3 C.n (Nat.gcd C.n (liftP R f).natDegree) (liftS3 R s) m N :=
    fun kl hkl => mem_ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N kl.1 kl.2 hkl
  have hUnil : (e0 : ℤ) → topW3 C.n (Nat.gcd C.n (liftP R f).natDegree) (liftS3 R s) m N < 0 →
      ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N = [] := fun _ hneg => by
    rw [ordUnknowns3]
    refine List.flatMap_eq_nil_iff.2 fun k _ => ?_
    rw [if_pos]
    have hk : (0 : ℤ) ≤ (k : ℤ) * (liftP R f).natDegree := by positivity
    linarith
  generalize hUdef : ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N = U at v hrows hUmem hUnil ⊢
  set F := oRedP R.p (liftP R f) with hFdef
  set Fb := redPolyσ σ₀ (CPolynomial.toPoly f) with hFb
  have hFK : (CPolynomial.toPoly F).map (algebraMap (ZMod R.p) 𝓀[𝕂]) = Fb := redP_specK R hR f hfi
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFbdeg : Fb.natDegree = f.natDegree := by
    rw [hFb, natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hFdeg : F.natDegree = f.natDegree := by
    have := congrArg Polynomial.natDegree hFK
    rw [natDegree_map_eq_of_injective (algebraMap (ZMod R.p) 𝓀[𝕂]).injective, hFbdeg,
      ← CPolynomial.natDegree_toPoly] at this
    exact this
  have hdL : (liftP R f).natDegree = f.natDegree := natDegree_liftP_f R hR f hlc
  set g := Nat.gcd C.n f.natDegree with hgdef
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  -- the point
  have hū : ū ^ g = Fb.leadingCoeff := by
    have h := hon
    simp only [onCurveK3] at h
    change (X ^ Nat.gcd C.n Fb.natDegree - Polynomial.C Fb.leadingCoeff).IsRoot ū at h
    rw [hFbdeg, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    exact h
  obtain ⟨i, hi, τ, hτ, hūτ, hDiv, hθg⟩ :=
    inf_red_match R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD hinf ū hū
  set pw := s.inf.places[i] with hpw
  have hmem : pw ∈ s.inf.places := List.getElem_mem hi
  obtain ⟨hμi, hci, hyi, -⟩ := hinf _ hmem
  rw [hf, Option.getD_some] at hyi
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hsF.fibInf).1 _ hmem)
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have hμb := (oRedP_liftP_monic R hR _ hμm).1
  -- infArith on `F`
  have hia : infArith C.n F.natDegree = infArith C.n f.natDegree := by rw [hFdeg]
  set e := (infArith C.n f.natDegree).2.1 with he
  set β := (infArith C.n f.natDegree).2.2.1 with hβ
  set r' := (infArith C.n f.natDegree).2.2.2 with hr'
  have heg : e * g = C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = f.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; omega
  -- `θ̄` and the auxiliary place
  set θb := thetaW e r' (oRedP R.p (liftP R pw.μ)) (oRedP R.p (liftP R pw.cinv))
    ((pw.ys.map (liftP R)).map (oRedP R.p)) with hθb
  set wa : PlaceW := { (default : PlaceW) with μ := liftP R pw.μ, α := 0, e := 1, ys := [liftPF R.p θb] } with hwa
  have hroot : oEv (Risch.JacK.rd τ) (oRedP R.p (liftP R pw.μ)) = 0 := by
    have hτ1 := norm_le_one_of_rootσ R hR pw.μ hμm hμi τ hτ
    rw [oEv_oRedPK R hR _ hμi, ← rd_aevalσ R hR _ hμi τ hτ1, hτ, Risch.G5.K.rd_zeroK]
  have hwaθ : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (lget wa.ys 0)) = oEv t θb := by
    intro t
    show oEv t (oRedP R.p (liftPF R.p θb)) = _
    rw [oEv_apply, oEv_apply, toPoly_oRedP_liftPF]
  have hūeq : ū = oEv (Risch.JacK.rd τ) (oRedP R.p (lget wa.ys 0)) := by
    rw [hwaθ, hθb, oEv_thetaBar R hR e r' pw hμm hμi hci hyi (hlen _ hmem) τ hτ, hūτ]
  -- the multiplicities and `M`, `c`
  have hlenm : i < m.inf.length := by rw [(Risch.GC.K.checkMults_spec hm).2.2]; exact hi
  set mn := minInf m.inf with hmn
  have hmi : mn ≤ m.inf.getD i 0 := minInf_le _ _ (by rw [List.getD_eq_getElem _ _ hlenm]; exact List.getElem_mem _)
  set dq := ((List.range (liftS3 R s).fins.length).map fun i =>
    ((denExp (liftS3 R s) m N).getD i 0 * (((liftS3 R s).fins.getD i default).π.natDegree) : ℕ)).sum with hdq
  -- the top weight
  have htw : topW3 C.n (Nat.gcd C.n (liftP R f).natDegree) (liftS3 R s) m N = (g : ℤ) * ((e * dq : ℤ) - N * mn) := by
    simp only [topW3]
    rw [← hdq, hdL, ← hgdef, ← hmn]
    have : (C.n : ℤ) = e * g := by exact_mod_cast heg.symm
    rw [this]; ring
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg1
  by_cases htop : (e * dq : ℤ) - N * mn < 0
  · -- no unknowns: `b̄ = 0`
    have hU0 : U.length = 0 := by
      rw [List.length_eq_zero_iff]
      exact hUnil 0 (by rw [htw]; exact mul_neg_of_pos_of_neg hgZ htop)
    have hb0 : Risch.AlgC.M1.bK C.n U v = fun _ => 0 := by
      funext k
      simp only [Risch.AlgC.M1.bK, Risch.AlgC.M1.bVec]
      rw [Finset.sum_eq_zero (fun j _ => absurd j.2 (by omega)), Polynomial.map_zero]
    rw [hb0]
    show _ ≤ (evalBr (fun _ : Fin C.n => (0 : 𝓀[𝕂][X])) _).orderTop
    simp [evalBr]
  · push Not at htop
    -- the unknowns' weights
    have hU : ∀ kl ∈ U, kl.1 < C.n ∧ (C.n / Nat.gcd C.n F.natDegree) * kl.2 +
        (F.natDegree / Nat.gcd C.n F.natDegree) * kl.1 ≤ ((e * dq : ℕ) - N * mn).toNat := by
      intro kl hkl
      obtain ⟨hk, hw⟩ := hUmem kl hkl
      refine ⟨hk, ?_⟩
      rw [htw, hdL] at hw
      rw [hFdeg, ← hgdef]
      have h1 : ((C.n : ℤ) * kl.2 + kl.1 * f.natDegree) = g * ((e : ℤ) * kl.2 + β * kl.1) := by
        have hn' : (C.n : ℤ) = e * g := by exact_mod_cast heg.symm
        have hd' : (f.natDegree : ℤ) = β * g := by exact_mod_cast hβg.symm
        rw [hn', hd']; ring
      rw [h1] at hw
      have h2 : (e : ℤ) * kl.2 + β * kl.1 ≤ (e * dq : ℤ) - N * mn := le_of_mul_le_mul_left hw hgZ
      have h3 : ((e * kl.2 + β * kl.1 : ℕ) : ℤ) ≤ (((e * dq : ℕ) : ℤ) - N * mn) := by push_cast; linarith
      have h4 := Int.toNat_le_toNat h3
      rw [Int.toNat_natCast] at h4
      exact h4
    -- the rows of place `i`
    set M := (((e * dq : ℕ) : ℤ) - N * mn).toNat with hM
    set c := ((N : ℤ) * (m.inf.getD i 0 - mn)).toNat with hc
    have hpl : (liftS3 R s).inf.places.zip m.inf = (s.inf.places.map (liftWI R)).zip m.inf := rfl
    have hzip : (liftWI R pw, m.inf.getD i 0) ∈ (liftS3 R s).inf.places.zip m.inf := by
      rw [hpl, List.mem_iff_getElem]
      refine ⟨i, by simp [hi, hlenm], ?_⟩
      simp [List.getElem_zip, hpw, List.getElem?_eq_getElem hlenm]
    have hrowsi : ∀ r < C.n / Nat.gcd C.n F.natDegree, ∀ ρ ∈ rowsUnram R.p (Nat.gcd C.n F.natDegree) (revPF R.p F) wa
        (costK (C.n / Nat.gcd C.n F.natDegree) (F.natDegree / Nat.gcd C.n F.natDegree) M c r)
        (auxU (C.n / Nat.gcd C.n F.natDegree) (F.natDegree / Nat.gcd C.n F.natDegree) M r U),
        ∑ j : Fin U.length, ρ.getD j.1 0 * maskV (C.n / Nat.gcd C.n F.natDegree) r U v j = 0 := by
      intro r hr ρ hρ
      refine masked_rows _ r U _ (auxU_length _ _ _ _ U) v ρ (rowsUnram_row_length _ _ _ _ _ ρ hρ) ?_
      have hmemρ := mem_rowsInf3 C.n F (liftS3 R s) m N dq U (liftWI R pw) (m.inf.getD i 0) hzip r hr ρ
        (by rw [hFdeg] at hρ ⊢; exact hρ)
      exact hrows _ hmemρ
    have hF0 : F ≠ 0 := by
      intro h0
      have : Fb = 0 := by rw [← hFK, h0, CPolynomial.toPoly_zero, Polynomial.map_zero]
      have hlcne := redPoly_leadingCoeff_ne_zero R hR hp5
      rw [← hFb, this, leadingCoeff_zero] at hlcne
      exact hlcne rfl
    have hθg' : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p wa.μ) = 0 →
        oEv t (oRedP R.p (lget wa.ys 0)) ^ Nat.gcd C.n F.natDegree =
          ((CPolynomial.toPoly F).map (algebraMap (ZMod R.p) 𝓀[𝕂])).leadingCoeff := by
      intro t ht
      rw [hwaθ, hFdeg, hFK]
      exact hθg t ht
    have hge := ordInf_ge_of_rows C.n M c hn2 hnK F U hU v wa (oRedP_zero R.p) hμb hrowsi hF0 hθg'
      (Risch.JacK.rd τ) hroot
    rw [hFK] at hge
    rw [show oEv (Risch.JacK.rd τ) (oRedP R.p (lget wa.ys 0)) = ū from hūeq.symm] at hge
    have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
      fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
    have hq0 := (qBarK_monic R hR s f hsep hπm m N).ne_zero
    have hqdeg : (qBarK R (σ₀ := σ₀) s m N).natDegree = dq := natDegree_qBarK R hR s f hsep hπm m N
    rw [ordK3_cstK_inr (by omega) Fb _ hq0 ū, hqdeg, hFbdeg, ← hgdef, Finsupp.smul_apply, hDiv, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) hge
    rw [← WithTop.coe_add]
    refine congrArg (fun z : ℤ => (z : WithTop ℤ)) ?_
    have hc0 : (0 : ℤ) ≤ (N : ℤ) * (m.inf.getD i 0 - mn) := mul_nonneg (by positivity) (by linarith)
    rw [hc, hM, Int.toNat_of_nonneg hc0, Int.toNat_of_nonneg (by push_cast; linarith),
      show C.n / g = e from rfl]
    push_cast
    ring

end

end Risch.AlgC.M3
