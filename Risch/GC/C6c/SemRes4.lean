import Risch.GC.C6c.SemRes2
import Risch.AlgC.M2.RB.ResDivKRes
import Risch.AlgC.M2.RB.BCK

/-!
# ADR 0065 C6c-6 (C6-4) over `Kᵢ`: the residue at a `DPlace` over a `K`-place, through an expansion

For the `Kᵢ` branch (S2). `p` sees a valuation `V_K` of `FF(C_K)` through `embRK` (index `e`, `DOverK`), and `Ψ` is
an expansion of `FF(C_K)` over `K(θ) = K[z]/(μₖ)` that sees `V_K` exactly. Then (`res_coreK`) there is a root `θ` of
`τ(μₖ)` with `res_p(r) = e·ρ_θ(res(Ψ(r)·dΨ(x)))` for every `r ∈ FF C`:
* `θ` is the constant term at `p` of an element `G` with `Ψ(G)(0) = z` (a residue generator), a root of `τ(μₖ)`;
* `exists_placeK`: GI's `exists_place_of_hom` and `ffHom_extK` give the place `p₂` with `p₂.φ ∘ embRK = ρ_θ ∘ Ψ`;
* the reduction runs on `FF C` (where the derivation is), with `V_K ∘ bcMap` and a uniformizer from `FF C`; the
  constant terms of `p` and `p₂` agree through `G` (every residue class is a polynomial in `G`'s).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR4 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

lemma lmap_C {K R : Type*} [Field K] [Field R] (ρ : K →+* R) (a : K) :
    lmap ρ (HahnSeries.C a) = HahnSeries.C (ρ a) := by
  ext n
  rw [lmap_coeff, HahnSeries.C_apply, HahnSeries.C_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

lemma ld_C {K : Type*} [Field K] (a : K) : ld (HahnSeries.C a : LaurentSeries K) = 0 := by
  ext n
  rw [ld, Risch.Hyp.Laurent.coeff_derivative, HahnSeries.C_apply, HahnSeries.coeff_zero]
  by_cases hn : n + 1 = 0
  · rw [hn, Int.cast_zero, zero_mul]
  · rw [HahnSeries.coeff_single_of_ne hn, mul_zero]

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]
  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

lemma embRK_xF (τ : K →+* Ck) : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
  rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]

lemma embRK_const (τ : K →+* Ck) (c : K) :
    embRK K R τ (algebraMap K (FF (inp.C.baseChange K)) c) = algebraMap Ck L (τ c) := by
  rw [IsScalarTower.algebraMap_apply K K[X] (FF (inp.C.baseChange K)), Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, embRK_C]

lemma embRK_bcMap_phiC (hC : CHyp inp.C) (τ : K →+* Ck) (a : FF inp.C) :
    embRK K R τ (bcMap K inp.C a) = phiC R hC a := by
  rw [embRK_bcMap, embR_eq_phiC R hC]

/-- **A place through an expansion of `FF(C_K)`** (`ρ` over `τ` on the constants). -/
lemma exists_placeK (hC : CHyp inp.C) (τ : K →+* Ck) {Kθ : Type} [Field Kθ] [Algebra K Kθ]
    (Ψ : FF (inp.C.baseChange K) →+* LaurentSeries Kθ)
    (hΨc : ∀ c : K, Ψ (algebraMap K _ c) = HahnSeries.C (algebraMap K Kθ c))
    (ρ : Kθ →+* Ck) (hρ : ∀ c : K, ρ (algebraMap K Kθ c) = τ c)
    (hx : ld (Ψ (xF (inp.C.baseChange K))) ≠ 0) :
    ∃ p₂ : DPlace Ck L, p₂.φ.comp (embRK K R τ) = (lmap ρ).comp Ψ := by
  have : Fact (Irreducible (M1.gin inp).C.toPolyK) := (inferInstance : Fact (Irreducible inp.C.toPolyK))
  set g : FF inp.C →+* LaurentSeries Ck := ((lmap ρ).comp Ψ).comp (bcMap K inp.C) with hg
  have hgx : g (xF inp.C) = lmap ρ (Ψ (xF (inp.C.baseChange K))) := by
    rw [hg, RingHom.comp_apply, bcMap_x]; rfl
  have hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck _ r := by
    intro r hr
    rw [hgx] at hr
    have h1 := congrArg ld hr
    rw [ld_lmap, ← Risch.GCInt.C_eq_algebraMap', ld_C] at h1
    exact lmap_ne_zero ρ hx h1
  obtain ⟨p₂, hp⟩ := (toGC R hC).exists_place_of_hom g hs
  have hp' : ∀ a, p₂.φ (phiC R hC a) = g a := fun a => RingHom.congr_fun hp a
  refine ⟨p₂, ffHom_extK _ _ _ ?_ ?_ ?_⟩
  · have hRx : R.x = phiC R hC (xF inp.C) := by rw [Risch.GC.K.xF_eq_algebraMap, phiC_alg, aeval_X]
    rw [RingHom.comp_apply, embRK_xF, hRx]
    exact (hp' _).trans hgx
  · rw [RingHom.comp_apply, embRK_y, ← phiC_yF R hC, hp', hg, RingHom.comp_apply, bcMap_y]
  · intro c
    rw [RingHom.comp_apply, embRK_const, p₂.φ_C, RingHom.comp_apply, hΨc, lmap_C, hρ]

/-! ## The core -/

variable {μk : Poly K} [Fact (Irreducible (tp μk))]

/-- Constant terms of a polynomial in `G` at a place related to `V_K` (constants through `τ`). -/
lemma coeff0_polyG (τ : K →+* Ck) {VK : Valuation (FF (inp.C.baseChange K)) (WithZero (Multiplicative ℤ))}
    {q : DPlace Ck L} {e : ℕ} (hq : RelV (embRK K R τ) VK q e) {G : FF (inp.C.baseChange K)} (hG : VK G ≤ 1)
    (P : K[X]) :
    (q.φ (embRK K R τ (P.eval₂ (algebraMap K _) G))).coeff 0 = P.eval₂ τ ((q.φ (embRK K R τ G)).coeff 0) := by
  have hcomp : (q.φ.comp (embRK K R τ)).comp (algebraMap K (FF (inp.C.baseChange K))) =
      (HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ := by
    ext c; simp only [RingHom.comp_apply, embRK_const, q.φ_C]
  have h := Polynomial.hom_eval₂ P (algebraMap K (FF (inp.C.baseChange K))) (q.φ.comp (embRK K R τ)) G
  rw [hcomp] at h
  rw [← RingHom.comp_apply, h]
  exact (M1.coeff_zero_eval₂ τ _ (hq.ot_nonneg hG) P).2

/-- **The residue at a `DPlace` over a `K`-place, through an expansion `Ψ`.** -/
theorem res_coreK (hC : CHyp inp.C) (τ : K →+* Ck)
    (VK : Valuation (FF (inp.C.baseChange K)) (WithZero (Multiplicative ℤ)))
    (Ψ : FF (inp.C.baseChange K) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(VK a).log : ℤ) : WithTop ℤ))
    (hΨc : ∀ c : K, Ψ (algebraMap K _ c) = HahnSeries.C (algebraMap K _ c))
    (hx : ld (Ψ (xF (inp.C.baseChange K))) ≠ 0)
    {G : FF (inp.C.baseChange K)} (hG : VK G ≤ 1) (hGr : (Ψ G).coeff 0 = AdjoinRoot.root (tp μk))
    {z : FF inp.C} (hz : VK (bcMap K inp.C z) = WithZero.exp (-1))
    {p : DPlace Ck L} {e : ℕ} (hp : RelV (embRK K R τ) VK p e) :
    ∃ θ : Ck, ∃ hθ : (tp μk).eval₂ τ θ = 0, ∀ (g : FF inp.C) (v : AdjoinRoot (tp μk)),
      res (Ψ (bcMap K inp.C g) * ld (Ψ (xF (inp.C.baseChange K)))) = v →
      p.res (phiC R hC g) = (e : Ck) * AdjoinRoot.lift τ θ hθ v := by
  classical
  -- `V_K` from `Ψ`
  have hle : ∀ a, (0 : WithTop ℤ) ≤ (Ψ a).orderTop → VK a ≤ 1 := fun a ha => by
    by_cases h0 : a = 0
    · rw [h0, map_zero]; exact zero_le
    rw [hΨ a h0] at ha
    have : 0 ≤ -(VK a).log := by exact_mod_cast ha
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff VK).2 h0), ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hlt : ∀ a, VK a ≤ 1 → (Ψ a).coeff 0 = 0 → a = 0 ∨ VK a < 1 := fun a ha hc => by
    by_cases h0 : a = 0
    · exact Or.inl h0
    refine Or.inr (lt_of_le_of_ne ha fun h1 => ?_)
    have ho := hΨ a h0
    rw [h1, WithZero.log_one, neg_zero, ← HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).2 h0)] at ho
    have ho' : (Ψ a).order = 0 := by exact_mod_cast ho
    exact coeff_order_ne ((_root_.map_ne_zero _).2 h0) (by rw [ho']; exact hc)
  have hcoeff0 : ∀ {q : DPlace Ck L} {e' : ℕ}, RelV (embRK K R τ) VK q e' → ∀ a, VK a ≤ 1 → (Ψ a).coeff 0 = 0 →
      (q.φ (embRK K R τ a)).coeff 0 = 0 := fun hq a ha hc => by
    rcases hlt a ha hc with h0 | h0
    · rw [h0, map_zero, map_zero, HahnSeries.coeff_zero]
    · exact hq.coeff0_of_lt h0
  -- `Ψ` on a polynomial in `G`
  have hΨG : (0 : WithTop ℤ) ≤ (Ψ G).orderTop := by
    by_cases h0 : G = 0
    · rw [h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    rw [hΨ G h0]
    have : (VK G).log ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff VK).2 h0)]; simpa using hG
    exact_mod_cast (show (0 : ℤ) ≤ -(VK G).log by omega)
  have hPG : ∀ P : K[X], (0 : WithTop ℤ) ≤ (Ψ (P.eval₂ (algebraMap K _) G)).orderTop ∧
      (Ψ (P.eval₂ (algebraMap K _) G)).coeff 0 = AdjoinRoot.mk (tp μk) P := fun P => by
    have hcomp : Ψ.comp (algebraMap K (FF (inp.C.baseChange K))) =
        (HahnSeries.C (Γ := ℤ) (R := AdjoinRoot (tp μk))).comp (algebraMap K _) := by
      ext c; simp only [RingHom.comp_apply, hΨc]
    have h := Polynomial.hom_eval₂ P (algebraMap K (FF (inp.C.baseChange K))) Ψ G
    rw [hcomp] at h
    rw [h]
    obtain ⟨h1, h2⟩ := M1.coeff_zero_eval₂ (algebraMap K (AdjoinRoot (tp μk))) (Ψ G) hΨG P
    refine ⟨h1, ?_⟩
    rw [h2, hGr, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
  -- `θ`
  set θ := (p.φ (embRK K R τ G)).coeff 0 with hθdef
  have hθ : (tp μk).eval₂ τ θ = 0 := by
    obtain ⟨h1, h2⟩ := hPG (tp μk)
    rw [AdjoinRoot.mk_self] at h2
    rw [hθdef, ← coeff0_polyG R τ hp hG]
    exact hcoeff0 hp _ (hle _ h1) h2
  set ρ := AdjoinRoot.lift τ θ hθ with hρdef
  have hρ : ∀ c : K, ρ (algebraMap K _ c) = τ c := fun c => AdjoinRoot.lift_of hθ
  obtain ⟨p₂, hp₂⟩ := exists_placeK R hC τ Ψ hΨc ρ hρ hx
  have hp₂' : ∀ a, p₂.φ (embRK K R τ a) = lmap ρ (Ψ a) := fun a => RingHom.congr_fun hp₂ a
  have h₂ : RelV (embRK K R τ) VK p₂ 1 := relV_through hΨ ρ hp₂
  -- the relations over `FF C`
  set V := VK.comap (bcMap K inp.C)
  have hinj : ∀ a : FF inp.C, a ≠ 0 → bcMap K inp.C a ≠ 0 := fun a ha => (_root_.map_ne_zero _).2 ha
  have hrel : ∀ {q : DPlace Ck L} {e' : ℕ}, RelV (embRK K R τ) VK q e' → RelV (phiC R hC) V q e' :=
    fun hq => ⟨hq.1, fun a j ha hv => by
      rw [← embRK_bcMap_phiC R hC τ]; exact hq.2 _ j (hinj a ha) hv⟩
  refine ⟨θ, hθ, fun g v hv => ?_⟩
  obtain ⟨b, hb, hres⟩ := res_red (D := fun a => a′) (fun a => phiC_deriv R hC a)
    (show V z = WithZero.exp (-1) from hz) (hrel hp) g
  -- the constant terms of `p` and `p₂` agree (through `G`)
  have hmatch : (p.φ (phiC R hC b)).coeff 0 = (p₂.φ (phiC R hC b)).coeff 0 := by
    rw [← embRK_bcMap_phiC R hC τ]
    have hb' : VK (bcMap K inp.C b) ≤ 1 := hb
    obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective ((Ψ (bcMap K inp.C b)).coeff 0)
    obtain ⟨h1, h2⟩ := hPG P
    have hd : VK (bcMap K inp.C b - P.eval₂ (algebraMap K _) G) ≤ 1 :=
      (Valuation.map_sub VK _ _).trans (max_le hb' (hle _ h1))
    have hdc : (Ψ (bcMap K inp.C b - P.eval₂ (algebraMap K _) G)).coeff 0 = 0 := by
      rw [map_sub, HahnSeries.coeff_sub, h2, hP, sub_self]
    have e1 := hcoeff0 hp _ hd hdc
    have e2 := hcoeff0 h₂ _ hd hdc
    rw [map_sub, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at e1 e2
    rw [e1, e2, coeff0_polyG R τ hp hG, coeff0_polyG R τ h₂ hG, hp₂' G, lmap_coeff, hGr, hρdef,
      AdjoinRoot.lift_root]
  have h2res := hres p₂ 1 (hrel h₂)
  rw [Nat.cast_one, one_mul] at h2res
  rw [hres p e (hrel hp), hmatch, ← h2res, DPlace.res, M1.DPlace.w_eq R p₂, ← embRK_xF R τ, hp₂',
    ← embRK_bcMap_phiC R hC τ, hp₂', ld_lmap, ← map_mul, res_lmap, hv]

end Real

end Risch.GC.C6c
