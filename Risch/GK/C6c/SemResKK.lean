import Risch.GK.C6c.SemEmbK
import Risch.GK.C6c.SemRes
import Risch.Algebraic.Generic.AlgC.M1.ResDivLocal
import Risch.Algebraic.Generic.GC.C6c.SemRes2
import Risch.Algebraic.Generic.GC.C6c.SemRes4
import Risch.Algebraic.Generic.GCInt.GIS4

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the residue at a `DPlace` over a `Kᵢ`-place, through an expansion

Port of `Risch/GC/C6c/SemRes4.lean` (`exists_placeK`, `coeff0_polyG`, `res_coreK`) over `K`, for any field hom
`ι : K →+* K'` (the run takes `K' = Kᵢ = NF (presField w)`, `ι = presHom`), with `embRKK ι R τ hτ` (M2-D19 over `K`)
for `embRK`, `bcMap ι` for ℚ's `bcMap`, `phiK` for `phiC`, and `hτ : τ ∘ ι = algebraMap K Ck` for ℚ's automatic
agreement on the constants. Also the `ι`-maps of C6a's reading cores over `K` (`iotaBK`, `iotaBK_ev`,
`xSeries_bcAtK`, generic twins of `Risch/GC/C6a/ReadBC.lean`'s `iotaB`, `iotaB_ev`, `xSeries_bcAt`). Same proofs.
Internal, unsigned. The ℚ files are unchanged.

* `exists_placeKK`: an expansion `Ψ` of `FF(C_{K'})` with `x` non-constant and a root map `ρ` over `τ` give a place
  `p₂` with `p₂.φ ∘ embRKK = ρ ∘ Ψ`;
* **`res_coreKK`**: for `Ψ` seeing a valuation `V` of `FF(C_{K'})` exactly, a residue generator `G` and a uniformizer
  from `FF C`, there is a root `θ` of `τ(μₖ)` with `res_p(r) = e·ρ_θ(res(Ψ(r)·dΨ(x)))` at every `p` related to `V`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open Risch.GC.C6c (RelV res_red relV_through lmap_C ld_C lmap_ne_zero)
open Risch.GCInt (DPlace lmap lmap_coeff ld_lmap res_lmap)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-! ## `ι : K[z]/(μ) → K'[z]/(μₖ)` -/

section Iota

variable {K : Type} [Field K] [DecidableEq K] {K' : Type} [Field K'] [DecidableEq K'] (ι : K →+* K')

lemma rb_eval₂_rootK (μk : Poly K') (a : Poly K) :
    (tp a).eval₂ ((algebraMap K' (AdjoinRoot (tp μk))).comp ι) (AdjoinRoot.root (tp μk)) =
      AdjoinRoot.mk (tp μk) (tp (CM.pm ι a)) := by
  rw [← Polynomial.eval₂_map, ← CM.toPoly_pm, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

/-- `ι : K[z]/(μ) → K'[z]/(μₖ)`, `z ↦ z`, constants through `ι`, for `μₖ ∣ ι(μ)`. -/
noncomputable def iotaBK (μ : Poly K) (μk : Poly K') (h : tp μk ∣ tp (CM.pm ι μ)) :
    AdjoinRoot (tp μ) →+* AdjoinRoot (tp μk) :=
  AdjoinRoot.lift ((algebraMap K' _).comp ι) (AdjoinRoot.root _) (by
    rw [rb_eval₂_rootK, AdjoinRoot.mk_eq_zero]; exact h)

lemma iotaBK_ev {μ : Poly K} {μk : Poly K'} (h : tp μk ∣ tp (CM.pm ι μ)) (a : Poly K) :
    iotaBK ι μ μk h (Risch.GC.K.ev μ a) = AdjoinRoot.mk _ (tp (CM.pm ι a)) := by
  rw [Risch.GC.K.ev_apply, iotaBK, AdjoinRoot.lift_mk, rb_eval₂_rootK]

lemma iotaBK_const {μ : Poly K} {μk : Poly K'} (h : tp μk ∣ tp (CM.pm ι μ)) (a : K) :
    iotaBK ι μ μk h (algebraMap K (AdjoinRoot (tp μ)) a) = algebraMap K' (AdjoinRoot (tp μk)) (ι a) := by
  show AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ a) = _
  rw [AdjoinRoot.lift_of, RingHom.comp_apply]

/-- `x` of `bcAt w μₖ` is `ι` of `w`'s. -/
lemma xSeries_bcAtK {W₀ W : Type} (Sk : Risch.AlgC.IrrCertSystem K' W) (w : Risch.GC.K.PlaceWK K W₀)
    (μk πj : Poly K') (h : tp μk ∣ tp (CM.pm ι w.μ)) :
    HahnSeries.map (Risch.GK.BC.PlaceWK.bcAt ι Sk w μk πj).xSeries
        (RingEquiv.refl (AdjoinRoot (tp μk))).toRingHom =
      ofPS _ (PowerSeries.map (iotaBK ι w.μ μk h) (Risch.GC.K.xPS w)) := by
  have h1 : HahnSeries.map (Risch.GK.BC.PlaceWK.bcAt ι Sk w μk πj).xSeries
      (RingEquiv.refl (AdjoinRoot (tp μk))).toRingHom = (Risch.GK.BC.PlaceWK.bcAt ι Sk w μk πj).xSeries := by
    ext g; rfl
  rw [h1, Risch.GC.K.PlaceWK.xSeries, Risch.GC.K.xPS]
  congr 1
  rw [map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, iotaBK_ev, iotaBK_ev]
  rfl

end Iota

/-! ## The core over `K` -/

local instance instFactMonicSRKK {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) : Fact C.toPolyK.Monic :=
  ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Real

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] [Differential K]
  [Fact (∀ c : K, c′ = 0)]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K')
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (CM.mapC ι inp.C).toPolyK)]
variable (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k)

lemma embRKK_bcMap_phiK (hC : CHypK inp.C) (a : FF inp.C) :
    embRKK ι R τ hτ (Risch.GK.BC.bcMap ι inp.C a) = phiK R hC a :=
  embRKK_bcMap ι R τ hτ hC a

/-- **A place through an expansion of `FF(C_{K'})`** (`ρ` over `τ` on the constants). -/
lemma exists_placeKK (hC : CHypK inp.C) {Kθ : Type} [Field Kθ] [Algebra K' Kθ]
    (Ψ : FF (CM.mapC ι inp.C) →+* LaurentSeries Kθ)
    (hΨc : ∀ c : K', Ψ (algebraMap K' _ c) = HahnSeries.C (algebraMap K' Kθ c))
    (ρ : Kθ →+* Ck) (hρ : ∀ c : K', ρ (algebraMap K' Kθ c) = τ c)
    (hx : ld (Ψ (xF (CM.mapC ι inp.C))) ≠ 0) :
    ∃ p₂ : DPlace Ck L, p₂.φ.comp (embRKK ι R τ hτ) = (lmap ρ).comp Ψ := by
  set g : FF inp.C →+* LaurentSeries Ck := ((lmap ρ).comp Ψ).comp (Risch.GK.BC.bcMap ι inp.C) with hg
  have hgx : g (xF inp.C) = lmap ρ (Ψ (xF (CM.mapC ι inp.C))) := by
    rw [hg, RingHom.comp_apply, Risch.GK.BC.bcMap_x]; rfl
  have hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck _ r := by
    intro r hr
    rw [hgx] at hr
    have h1 := congrArg ld hr
    rw [ld_lmap, ← Risch.GCInt.C_eq_algebraMap', ld_C] at h1
    exact lmap_ne_zero ρ hx h1
  have hgK : ∀ a : K, g (algebraMap K (FF inp.C) a) = algebraMap K (LaurentSeries Ck) a := by
    intro a
    rw [hg, RingHom.comp_apply, Risch.GK.BC.bcMap_constK, RingHom.comp_apply, hΨc, lmap_C, hρ, hτ,
      laurent_algebraMap_K]
  obtain ⟨p₂, hp⟩ := (toGK R hC).exists_place_of_hom g hgK hs
  have hp' : ∀ a, p₂.φ (phiK R hC a) = g a := fun a => RingHom.congr_fun hp a
  refine ⟨p₂, Risch.AlgC.M2.ffHom_extK _ _ _ ?_ ?_ ?_⟩
  · have hRx : R.x = phiK R hC (xF inp.C) := by rw [Risch.GC.K.xF_eq_algebraMap, phiK_alg, aeval_X]
    rw [RingHom.comp_apply, embRKK_xF, hRx]
    exact (hp' _).trans hgx
  · rw [RingHom.comp_apply, embRKK_y, ← phiK_yF R hC, hp', hg, RingHom.comp_apply, Risch.GK.BC.bcMap_y]
  · intro c
    rw [RingHom.comp_apply, embRKK_const, p₂.φ_C, RingHom.comp_apply, hΨc, lmap_C, hρ]

variable {μk : Poly K'} [Fact (Irreducible (tp μk))]

/-- Constant terms of a polynomial in `G` at a place related to `V` (constants through `τ`). -/
lemma coeff0_polyGK {VK : Valuation (FF (CM.mapC ι inp.C)) (WithZero (Multiplicative ℤ))}
    {q : DPlace Ck L} {e : ℕ} (hq : RelV (embRKK ι R τ hτ) VK q e) {G : FF (CM.mapC ι inp.C)} (hG : VK G ≤ 1)
    (P : K'[X]) :
    (q.φ (embRKK ι R τ hτ (P.eval₂ (algebraMap K' _) G))).coeff 0 =
      P.eval₂ τ ((q.φ (embRKK ι R τ hτ G)).coeff 0) := by
  have hcomp : (q.φ.comp (embRKK ι R τ hτ)).comp (algebraMap K' (FF (CM.mapC ι inp.C))) =
      (HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ := by
    ext c; simp only [RingHom.comp_apply, embRKK_const, q.φ_C]
  have h := Polynomial.hom_eval₂ P (algebraMap K' (FF (CM.mapC ι inp.C))) (q.φ.comp (embRKK ι R τ hτ)) G
  rw [hcomp] at h
  rw [← RingHom.comp_apply, h]
  exact (Risch.AlgC.M1.coeff_zero_eval₂ τ _ (hq.ot_nonneg hG) P).2

/-- **The residue at a `DPlace` over a `K'`-place, through an expansion `Ψ`** (over `K`). -/
theorem res_coreKK (hC : CHypK inp.C)
    (VK : Valuation (FF (CM.mapC ι inp.C)) (WithZero (Multiplicative ℤ)))
    (Ψ : FF (CM.mapC ι inp.C) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(VK a).log : ℤ) : WithTop ℤ))
    (hΨc : ∀ c : K', Ψ (algebraMap K' _ c) = HahnSeries.C (algebraMap K' _ c))
    (hx : ld (Ψ (xF (CM.mapC ι inp.C))) ≠ 0)
    {G : FF (CM.mapC ι inp.C)} (hG : VK G ≤ 1) (hGr : (Ψ G).coeff 0 = AdjoinRoot.root (tp μk))
    {z : FF inp.C} (hz : VK (Risch.GK.BC.bcMap ι inp.C z) = WithZero.exp (-1))
    {p : DPlace Ck L} {e : ℕ} (hp : RelV (embRKK ι R τ hτ) VK p e) :
    ∃ θ : Ck, ∃ hθ : (tp μk).eval₂ τ θ = 0, ∀ (g : FF inp.C) (v : AdjoinRoot (tp μk)),
      res (Ψ (Risch.GK.BC.bcMap ι inp.C g) * ld (Ψ (xF (CM.mapC ι inp.C)))) = v →
      p.res (phiK R hC g) = (e : Ck) * AdjoinRoot.lift τ θ hθ v := by
  classical
  -- `V` from `Ψ`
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
    exact Risch.GC.C6c.coeff_order_ne ((_root_.map_ne_zero _).2 h0) (by rw [ho']; exact hc)
  have hcoeff0 : ∀ {q : DPlace Ck L} {e' : ℕ}, RelV (embRKK ι R τ hτ) VK q e' → ∀ a, VK a ≤ 1 →
      (Ψ a).coeff 0 = 0 → (q.φ (embRKK ι R τ hτ a)).coeff 0 = 0 := fun hq a ha hc => by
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
  have hPG : ∀ P : K'[X], (0 : WithTop ℤ) ≤ (Ψ (P.eval₂ (algebraMap K' _) G)).orderTop ∧
      (Ψ (P.eval₂ (algebraMap K' _) G)).coeff 0 = AdjoinRoot.mk (tp μk) P := fun P => by
    have hcomp : Ψ.comp (algebraMap K' (FF (CM.mapC ι inp.C))) =
        (HahnSeries.C (Γ := ℤ) (R := AdjoinRoot (tp μk))).comp (algebraMap K' _) := by
      ext c; simp only [RingHom.comp_apply, hΨc]
    have h := Polynomial.hom_eval₂ P (algebraMap K' (FF (CM.mapC ι inp.C))) Ψ G
    rw [hcomp] at h
    rw [h]
    obtain ⟨h1, h2⟩ := Risch.AlgC.M1.coeff_zero_eval₂ (algebraMap K' (AdjoinRoot (tp μk))) (Ψ G) hΨG P
    refine ⟨h1, ?_⟩
    rw [h2, hGr, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
  -- `θ`
  set θ := (p.φ (embRKK ι R τ hτ G)).coeff 0 with hθdef
  have hθ : (tp μk).eval₂ τ θ = 0 := by
    obtain ⟨h1, h2⟩ := hPG (tp μk)
    rw [AdjoinRoot.mk_self] at h2
    rw [hθdef, ← coeff0_polyGK ι R τ hτ hp hG]
    exact hcoeff0 hp _ (hle _ h1) h2
  set ρ := AdjoinRoot.lift τ θ hθ with hρdef
  have hρ : ∀ c : K', ρ (algebraMap K' _ c) = τ c := fun c => AdjoinRoot.lift_of hθ
  obtain ⟨p₂, hp₂⟩ := exists_placeKK ι R τ hτ hC Ψ hΨc ρ hρ hx
  have hp₂' : ∀ a, p₂.φ (embRKK ι R τ hτ a) = lmap ρ (Ψ a) := fun a => RingHom.congr_fun hp₂ a
  have h₂ : RelV (embRKK ι R τ hτ) VK p₂ 1 := relV_through hΨ ρ hp₂
  -- the relations over `FF C`
  set V := VK.comap (Risch.GK.BC.bcMap ι inp.C)
  have hinj : ∀ a : FF inp.C, a ≠ 0 → Risch.GK.BC.bcMap ι inp.C a ≠ 0 := fun a ha => (_root_.map_ne_zero _).2 ha
  have hrel : ∀ {q : DPlace Ck L} {e' : ℕ}, RelV (embRKK ι R τ hτ) VK q e' → RelV (phiK R hC) V q e' :=
    fun hq => ⟨hq.1, fun a j ha hv => by
      rw [← embRKK_bcMap_phiK ι R τ hτ hC]; exact hq.2 _ j (hinj a ha) hv⟩
  refine ⟨θ, hθ, fun g v hv => ?_⟩
  obtain ⟨b, hb, hres⟩ := res_red (D := fun a => a′) (fun a => phiK_deriv R hC a)
    (show V z = WithZero.exp (-1) from hz) (hrel hp) g
  -- the constant terms of `p` and `p₂` agree (through `G`)
  have hmatch : (p.φ (phiK R hC b)).coeff 0 = (p₂.φ (phiK R hC b)).coeff 0 := by
    rw [← embRKK_bcMap_phiK ι R τ hτ hC]
    have hb' : VK (Risch.GK.BC.bcMap ι inp.C b) ≤ 1 := hb
    obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective ((Ψ (Risch.GK.BC.bcMap ι inp.C b)).coeff 0)
    obtain ⟨h1, h2⟩ := hPG P
    have hd : VK (Risch.GK.BC.bcMap ι inp.C b - P.eval₂ (algebraMap K' _) G) ≤ 1 :=
      (Valuation.map_sub VK _ _).trans (max_le hb' (hle _ h1))
    have hdc : (Ψ (Risch.GK.BC.bcMap ι inp.C b - P.eval₂ (algebraMap K' _) G)).coeff 0 = 0 := by
      rw [map_sub, HahnSeries.coeff_sub, h2, hP, sub_self]
    have e1 := hcoeff0 hp _ hd hdc
    have e2 := hcoeff0 h₂ _ hd hdc
    rw [map_sub, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at e1 e2
    rw [e1, e2, coeff0_polyGK ι R τ hτ hp hG, coeff0_polyGK ι R τ hτ h₂ hG, hp₂' G, lmap_coeff, hGr, hρdef,
      AdjoinRoot.lift_root]
  have h2res := hres p₂ 1 (hrel h₂)
  rw [Nat.cast_one, one_mul] at h2res
  rw [hres p e (hrel hp), hmatch, ← h2res, DPlace.res, DPlace_w_eqK R p₂, ← embRKK_xF ι R τ hτ, hp₂',
    ← embRKK_bcMap_phiK ι R τ hτ hC, hp₂', ld_lmap, ← map_mul, res_lmap, hv]

end Real

end Risch.GK.C6c
