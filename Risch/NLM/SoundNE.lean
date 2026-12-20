import Risch.NLM.Model
import Risch.NLM.Tower
import Risch.NLM.EvenPart

/-!
# ADR 0028 stage X4b (part 7): X-S7, soundness (`runG0X_sound`)

`integral`: `integral_holdsPre` (X-S1, X-S3, H8). `notElementary` (`notElementary_holds`): suppose an
elementary integral over `L`. With `K = C(X)` inside `L` (`psiX`) and `τ = ρ(t)` (X-S1), the model
`M = K(t)` (`Dt = αt + βtⁿ⁺¹`) embeds differentially (`monomialExtLift_deriv`); `L` is an
elementary tower over `M` by `ℓ = log A` and the algebraic `y₁ = E(ℓ/n)` (`hgen`,
`nf_subterm_mem`), so `M` has one too (`anyConstants_of_tower`); B4 over `K` (X-S5, X-S6, (F3)
over `C(X)`, `hα` from rational integration) gives `C(x)` coefficients solving the chain's equations
(`coeffs_of_B4`), which the chain's `notElementary` excludes (`chain_no_coeffs_C`: the descent to
`ℚ(x)` and X-S4's core). Appendix A's statement verbatim.
-/

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp Risch.Hyp Risch.G0 Core Polynomial
open scoped Differential Risch

universe u

theorem notElementary_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) {P : G0XProblem} {h : toG0X e = some P} {j : ℕ} {m : ℤ}
    (hr : runG0X e = .notElementary P h j m) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  intro hEI
  have hch := runG0X_notElementary_eq hr
  have : CharZero L := charZero_of_injective_ringHom (algebraMap C L).injective
  obtain ⟨hq, ⟨c0, hhead⟩, hall, hn_def, hradnf, hnf, hguard⟩ := toG0X_facts h
  obtain ⟨hn2, hβ, hb0, hbD, -⟩ := g0x_side e P h
  obtain ⟨-, -, ha0, -⟩ := toG0X_spec h
  have hq0 := chooseQ_ne_zero hq
  have hn : 0 < P.n := by omega
  obtain ⟨ρ, -, hρx, hρD, hroot, hrad, hF⟩ := toG0X_sound e P h S X hX hdef
  -- `C(X)` inside `L`
  letI : Differential C := ⟨0⟩
  haveI : Fact (∀ c : C, c′ = 0) := ⟨fun c => rfl⟩
  letI : Algebra (RatFunc C) L := (psiX hconst hX).toAlgebra
  have : DifferentialAlgebra (RatFunc C) L := ⟨fun r => psiX_deriv hconst hX r⟩
  have hφ : ∀ g, ρ (Lvl.up g) = algebraMap (RatFunc C) L (iota g) := fun g =>
    eq_psiX_iota hconst hX (ρ.comp Lvl.up) hρx g
  -- `θ = E(qX)`
  -- T2-gcd: `q` is an integer combination of the exponents (S-T2a), each `r·X ∈ S.A` (S-T2b's twin)
  have hqA : (P.q : L) * X ∈ S.A := by
    refine Trig.ratCast_mul_mem_of_closure S X (fun r hr => ?_) (Trig.chooseQ_spec hq).2.1
    obtain ⟨s', hs', hl⟩ := mem_thetaRs hr
    have hd := defined_of_mem_subterms hs' hdef
    rcases linExp?_spec hl with ⟨rfl, hr1⟩ | rfl
    · simp only [Expr.Defined, Expr.eval] at hd; rw [hr1, Rat.cast_one, one_mul]; exact hd.2
    · simp only [Expr.Defined, Expr.eval] at hd; exact hd.2
  set θ := S.E ((P.q : L) * X) with hθdef
  have hθ0 : θ ≠ 0 := S.P_ne_zero _ (S.E_mem _ hqA)
  have hθ' : θ′ = (P.q : L) * θ := by
    rw [hθdef, S.deriv_E _ hqA, Derivation.leibniz, hX, derivation_ratCast]; simp
  have htrθ := theta_transcendental_C (C := C) hq0 hθ0 hθ'
  -- `τ = ρ(t)`
  set τ := ρ (Lvl.t 0) with hτdef
  set αK := iota (C := C) (alphaOf P)
  set βK := iota (C := C) (betaOf P)
  have haL : algebraMap (RatFunc C) L (iota P.a) ≠ 0 := by
    rw [← hφ]; exact (map_ne_zero ρ).mpr ((map_ne_zero Lvl.up).mpr ha0)
  have hθτ : θ = (τ⁻¹ ^ P.n - algebraMap (RatFunc C) L (iota P.b)) *
      (algebraMap (RatFunc C) L (iota P.a))⁻¹ := by
    rw [hroot, hrad, ← hφ, ← hφ]
    field_simp [(hφ P.a).symm ▸ haL]
    ring
  have htrτ := tau_transcendental_C (C := C) P.n (iota P.a) (iota P.b) htrθ hθτ
  have hτ' : τ′ = aeval τ (bernoulliEta αK βK P.n) := by
    rw [hτdef, ← hρD, Dη_t]
    simp only [map_add, map_mul, map_pow, hφ, bernoulliEta, aeval_C, aeval_X]
    rfl
  set j := monomialExtLift (η := bernoulliEta αK βK P.n) τ htrτ with hjdef
  have hj : ∀ x, j (x′) = (j x)′ := monomialExtLift_deriv τ htrτ hτ'
  have hjinj : Function.Injective j := monomialExtLift_injective τ htrτ
  have hjt : j MonomialExt.t = τ := monomialExtLift_t τ htrτ
  have hjK : ∀ c : RatFunc C, j (algebraMap (RatFunc C) _ c) = algebraMap (RatFunc C) L c :=
    fun c => j.commutes c
  -- `f`: `e` in the model
  have hFL := toG0X_laurent h
  set lo := -(tPow P.F : ℤ)
  set hi := (P.F.1.num.natDegree : ℤ) - tPow P.F
  set f := lsumM αK βK P.n (fun m => iota (C := C) (coeffAt P.F m)) lo hi with hfdef
  have hjf : j f = e.eval S X := by
    rw [hF]
    conv_rhs => rw [laurent_repr hFL]
    rw [hfdef]
    unfold lsumM Core.lsum
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hjK, hjt, hφ]
  have hfL : IsLaurent f := by
    set N : ℕ := (-lo).toNat
    refine ⟨N, ∑ k ∈ Finset.Icc lo hi,
      Polynomial.monomial (k + N).toNat (iota (C := C) (coeffAt P.F k)), ?_⟩
    rw [hfdef, lsumM, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : 0 ≤ k + N := by have := (Finset.mem_Icc.mp hk).1; omega
    have hjk : (((k + N).toNat : ℕ) : ℤ) = k + N := Int.toNat_of_nonneg hk0
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (tt_ne_zero αK βK P.n), ← hjk, zpow_natCast,
      aeval_monomial]
    rfl
  -- B4's hypotheses over `C(X)`
  have hβK : βK ≠ 0 := iota_ne_zero hβ
  have hb0K : iota (C := C) P.b ≠ 0 := iota_ne_zero hb0
  have hconstR : ∀ c : C, (algebraMap C (RatFunc C) c)′ = 0 := fun c => by
    rw [RatFunc.algebraMap_eq_C]; exact deriv_C c
  have hXR : (RatFunc.X : RatFunc C)′ = 1 := deriv_X
  have hbK : (iota (C := C) P.b)′ = -(P.n : RatFunc C) * αK * iota P.b - (P.n : RatFunc C) * βK := by
    have := congrArg (iota (C := C)) hbD
    simp only [map_sub, map_mul, map_neg, map_natCast, iota_D] at this
    exact this
  have hαdef : -(P.n : Lvl 0) * alphaOf P = Tower.base.D P.a / P.a + (P.q : Lvl 0) := by
    have hnK : (P.n : Lvl 0) ≠ 0 := by exact_mod_cast (show P.n ≠ 0 by omega)
    simp only [alphaOf]; field_simp
  have hexpK : HExp αK P.n := hexp_C ha0 hq0 hn hαdef
  have hirrK := notPowerGuard_irreducible P.b P.n hn2 hguard (iota (C := C)) iota_x
  have hαK : HasElementaryIntegralAnyConstants (RatFunc C) αK := by
    have h1 := hasLF_psiX hconstR hXR (iota (C := C) (alphaOf P))
    rw [← eq_psiX_iota hconstR hXR (iota (C := C)) iota_x] at h1
    exact (hasElementaryIntegral_of_hasLF h1).anyConstants
  have hjC : ∀ c : C, j (algebraMap C (MonomialExt (RatFunc C) (bernoulliEta αK βK P.n)) c) =
      algebraMap C L c := by
    intro c
    rw [IsScalarTower.algebraMap_apply C (RatFunc C), hjK, RatFunc.algebraMap_eq_C]
    exact psiX_C hconst hX c
  have hCM : ∀ y : MonomialExt (RatFunc C) (bernoulliEta αK βK P.n), y′ = 0 →
      y ∈ (algebraMap C (MonomialExt (RatFunc C) (bernoulliEta αK βK P.n))).range := by
    intro y hy
    obtain ⟨c, hc⟩ := hC (j y) (by rw [← hj, hy, map_zero])
    exact ⟨c, hjinj (by rw [hjC, hc])⟩
  -- the radical nodes: `ℓ = Lg A`, `y₁ = E(ℓ/n)`
  have hAmem : (c0, P.rad) ∈ radNodes e := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hhead
    rw [hys]; exact List.mem_cons_self ..
  have hnode : ∀ x ∈ radNodes e, P.rad.Defined S X ∧ P.rad.eval S X ∈ S.P ∧
      GA S X P.rad x.1 := by
    intro x hx
    obtain ⟨hsub, -⟩ := mem_radNodes (show (x.1, x.2) ∈ radNodes e from hx)
    rw [hall x hx] at hsub
    have hd := defined_of_mem_subterms hsub hdef
    simp only [Expr.Defined, Expr.eval, true_and] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  obtain ⟨-, hAP, -⟩ := hnode _ hAmem
  have hG1 : GA S X P.rad 1 := by
    unfold GA; rw [Rat.cast_one, one_mul]; exact S.Lg_mem _ hAP
  have hGn : GA S X P.rad (1 / (P.n : ℚ)) := by
    rw [hn_def]
    refine GA_inv_foldl _ 1 one_ne_zero (by simpa using hG1) ?_
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact ⟨x.1.den_nz, GA_inv_den hG1 (hnode x hx).2.2⟩
  set ℓ := S.Lg (P.rad.eval S X) with hℓdef
  set y₁ := wA S X P.rad (1 / (P.n : ℚ)) with hy₁def
  have hy₁n : y₁ ^ P.n = P.rad.eval S X := by
    have h1 := wA_zmul hGn P.n
    rw [show (1 / (P.n : ℚ)) * ((P.n : ℤ) : ℚ) = 1 by
      rw [Int.cast_natCast]; field_simp [show (P.n : ℚ) ≠ 0 by exact_mod_cast (show P.n ≠ 0 by omega)],
      zpow_natCast] at h1
    rw [← h1]; unfold wA; rw [Rat.cast_one, one_mul, S.E_Lg _ hAP]
  have hA0 : P.rad.eval S X ≠ 0 := S.P_ne_zero _ hAP
  -- the tower `L / M`
  let M := MonomialExt (RatFunc C) (bernoulliEta αK βK P.n)
  set AM : M := (MonomialExt.t : M)⁻¹ ^ P.n
  have hjA : j AM = P.rad.eval S X := by
    simp only [AM, map_pow, map_inv₀, hjt, hroot]
  letI : Algebra M L := j.toRingHom.toAlgebra
  have : DifferentialAlgebra M L := ⟨fun x => (hj x).symm⟩
  have hjM : ∀ x : M, algebraMap M L x = j x := fun _ => rfl
  have : IsScalarTower C M L := IsScalarTower.of_algebraMap_eq (fun c => (hjC c).symm)
  -- every radical node is a power of `y₁`
  have hnodes : ∀ c : ℚ, Expr.exp (.mul (.rat c) (.log P.rad)) ∈ e.subterms →
      ∃ k : ℤ, S.E ((c : L) * ℓ) = y₁ ^ k := by
    intro c hc
    have hd := defined_of_mem_subterms hc hdef
    simp only [Expr.Defined, Expr.eval, true_and] at hd
    have hGc : GA S X P.rad c := hd.2
    have hden : c.den ∣ P.n := by
      by_cases h1 : c.den = 1
      · rw [h1]; exact one_dvd _
      · have hmem : (c, P.rad) ∈ radNodes e := by
          simp only [radNodes, List.mem_filterMap]
          exact ⟨_, hc, by simp [radNode?, h1]⟩
        rw [hn_def]
        exact (dvd_foldl_lcm _ 1).2 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    refine ⟨(c * P.n).num, ?_⟩
    have hk : c = (1 / (P.n : ℚ)) * (((c * P.n).num : ℤ) : ℚ) := by
      rw [(Rat.den_eq_one_iff _).mp (mul_den_of_dvd hden)]
      field_simp [show (P.n : ℚ) ≠ 0 by exact_mod_cast (show P.n ≠ 0 by omega)]
    have := wA_zmul hGn (c * P.n).num
    rw [← hk] at this
    exact this
  -- the tower: `ℓ` (a log of `A`), then `y₁` (algebraic, `y₁ⁿ = A`)
  let gen : Fin 2 → L := ![ℓ, y₁]
  have hAM_mem : ∀ (F' : IntermediateField M L), P.rad.eval S X ∈ F' := fun F' => by
    rw [← hjA, ← hjM]; exact F'.algebraMap_mem AM
  have TL : ElementaryTower M L := by
    refine ⟨2, gen, fun i => ?_, ?_⟩
    · fin_cases i
      · refine Or.inr (Or.inl ⟨⟨_, hAM_mem _⟩, fun h0 => hA0 (congrArg Subtype.val h0), ?_⟩)
        show (S.Lg (P.rad.eval S X))′ = Differential.logDeriv (P.rad.eval S X)
        rw [S.deriv_Lg hAP, Differential.logDeriv]
      · refine Or.inl ⟨Polynomial.X ^ P.n - Polynomial.C ⟨_, hAM_mem _⟩,
          Polynomial.X_pow_sub_C_ne_zero hn _, ?_⟩
        show aeval y₁ (Polynomial.X ^ P.n - Polynomial.C _) = 0
        rw [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply, hy₁n, sub_self]
    · rw [eq_top_iff]
      intro z _
      have hz : z ∈ IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) := by
        rw [hgen]; trivial
      set F' := IntermediateField.adjoin M (Set.range gen)
      have hℓ : ℓ ∈ F' := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      have hy₁ : y₁ ∈ F' := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
      have hK : ∀ c : RatFunc C, algebraMap (RatFunc C) L c ∈ F' := fun c => by
        rw [← hjK, ← hjM]; exact F'.algebraMap_mem _
      have hXF : X ∈ F' := by
        have := hK RatFunc.X
        rwa [show algebraMap (RatFunc C) L RatFunc.X = X from psiX_X hconst hX] at this
      have hθF : θ ∈ F' := by
        rw [hθτ, show τ⁻¹ ^ P.n = P.rad.eval S X from hroot]
        exact F'.mul_mem (F'.sub_mem (hAM_mem F') (hK _)) (F'.inv_mem (hK _))
      have hsub := nf_subterm_mem S X F'.toSubfield hq0 hqA P.rad e hXF hθF hℓ
        (fun c hc => by
          obtain ⟨k, hk⟩ := hnodes c hc
          rw [hk]; exact zpow_mem hy₁ k)
        hradnf (sizeOf e) e le_rfl (self_mem_subterms e)
      obtain ⟨s, hs⟩ := hnf
      have hle : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) ≤
          F'.restrictScalars C := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (rfl | ⟨s', hs', rfl⟩)
        · exact hXF
        · exact hsub s hs s' hs'
      exact hle hz
  -- `L` over `M`: the model has no elementary integral either
  have hEM : HasElementaryIntegralAnyConstants M f :=
    anyConstants_of_tower TL (by rw [hjM, hjf]; exact hEI)
  -- B4 over `C(X)`
  obtain ⟨v, hv, c₀, w, -, hfv⟩ := (bernoulli_reduced_iff (C := C) (K := RatFunc C) hn hβK hb0K
    hconstR hCM hbK hexpK hirrK hαK hfL).mp hEM
  have hcK : algebraMap C M c₀ = algebraMap (RatFunc C) M (RatFunc.C c₀) := by
    rw [IsScalarTower.algebraMap_apply C (RatFunc C), RatFunc.algebraMap_eq_C]
  rw [hcK, hfdef] at hfv
  obtain ⟨V, A, B, hV, hE⟩ := coeffs_of_B4 αK βK P.n hn (fun m => iota (C := C) (coeffAt P.F m))
    lo hi (fun m hm => by rw [coeffAt_out hm, map_zero]) v hv (RatFunc.C c₀) w hfv
  refine chain_no_coeffs_C e P h hch V A B hV c₀ w (fun m' => ?_)
  have h1 := hE m'
  simp only [dK] at h1
  rw [← h1]
  simp only [map_mul, map_intCast]
  rfl

section Statements

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- X-S7 for X9's body before ADR 0028 amendment F (`HoldsPre`): the proof signed off with
ADR 0028, verbatim but for the name and `HoldsPre`. -/
theorem runG0X_soundPre (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (runG0X e).HoldsPre S X := by
  match hr : runG0X e with
  | .integral P h v c₀ w => exact integral_holdsPre e hconst S X hX hdef hr
  | .notElementary P h j m => exact notElementary_holds e hconst hC S X hX hgen hdef hr
  | .refused msg => trivial

/-- **X-S7. Soundness** (the house hypotheses of `integrateExpr_sound`): every answer holds
(X9 as amended by ADR 0028 amendment F; from `runG0X_soundPre` and S-G3). -/
theorem runG0X_sound (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (runG0X e).Holds C S X :=
  (G0XResult.holds_iff_holdsPre S X _).2 (runG0X_soundPre e hconst hC S X hX hgen hdef)

end Statements

end Risch.NLM
