import Risch.Run.Map
import Risch.Rde.LimInt

/-!
# Executable witnesses and their check transfer (ADR 0005 P10b, A1–A3)

`GcdEvX`, `SplitEvX`, `ParamNormalDenomEvX`: the CompPoly versions of P9's witnesses, with
Boolean checks. A check passing on `K` implies the model check on the mapped data (`φ` a
differential ring hom). A3 takes **no** normalization hypothesis: the model check reads
`RatFunc.denom`, which divides any representative's denominator, so the quotients are rescaled
(review M-3).
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

/-- A gcd witness over `K` (CompPoly). -/
structure GcdEvX (K : Type*) [Field K] where
  g : Poly K
  qa : Poly K
  qb : Poly K
  s : Poly K
  t : Poly K

def GcdEvX.check (a b : Poly K) (e : GcdEvX K) : Bool :=
  decide (a = e.g * e.qa) && decide (b = e.g * e.qb) && decide (e.s * a + e.t * b = e.g)

noncomputable def GcdEvX.toModel (φ : K →+* L) (e : GcdEvX K) : GcdEv L :=
  ⟨pm φ e.g, pm φ e.qa, pm φ e.qb, pm φ e.s, pm φ e.t⟩

/-- **(T) A1.** A gcd witness checked on `K` is one on `L`; monicity transfers. -/
theorem GcdEvX.check_map (φ : K →+* L) (a b : Poly K) (e : GcdEvX K) (h : e.check a b = true) :
    (e.toModel φ).Check (pm φ a) (pm φ b) ∧ (e.g.leadingCoeff = 1 → (pm φ e.g).Monic) := by
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨by show pm φ a = pm φ e.g * pm φ e.qa; rw [h1, pm_mul],
    by show pm φ b = pm φ e.g * pm φ e.qb; rw [h2, pm_mul],
    by show pm φ e.s * pm φ a + pm φ e.t * pm φ b = pm φ e.g; rw [← h3, pm_add, pm_mul, pm_mul]⟩,
    fun hm => ?_⟩
  rw [Monic, leadingCoeff_pm, hm, map_one]

/-- A splitting witness over `K`. -/
structure SplitEvX (K : Type*) [Field K] where
  ds : Poly K
  dn : Poly K
  s : Poly K
  qs : Poly K
  N : ℕ
  qn : Poly K
  u : Poly K
  v : Poly K
  w : Poly K

section Diff

variable [Differential K] [Differential L]

def SplitEvX.check (η d : Poly K) (e : SplitEvX K) : Bool :=
  decide (d = e.ds * e.dn) && decide (e.dn = e.s * e.qs) && decide (e.s ^ e.N = e.dn * e.qn) &&
    decide (e.u * e.s + e.v * Poly.polyDM η e.s = 1) &&
    decide (Poly.polyDM η e.ds = e.ds * e.w) && decide (e.ds ≠ 0)

noncomputable def SplitEvX.toModel (φ : K →+* L) (e : SplitEvX K) : SplitEv L :=
  ⟨pm φ e.ds, pm φ e.dn, pm φ e.s, pm φ e.qs, e.N, pm φ e.qn, pm φ e.u, pm φ e.v, pm φ e.w⟩

/-- **(T) A2.** A splitting checked on `K` is one on `L`. -/
theorem SplitEvX.check_map (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η d : Poly K)
    (e : SplitEvX K) (h : e.check η d = true) :
    (e.toModel φ).Check (pm φ η) (pm φ d) := by
  simp only [SplitEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨by show pm φ d = pm φ e.ds * pm φ e.dn; rw [h1, pm_mul],
    by show pm φ e.dn = pm φ e.s * pm φ e.qs; rw [h2, pm_mul],
    by show pm φ e.s ^ e.N = pm φ e.dn * pm φ e.qn; rw [← pm_pow, h3, pm_mul],
    ?_, ?_, fun h0 => h6 ((pm_eq_zero_iff φ _).mp h0)⟩
  · show pm φ e.u * pm φ e.s + pm φ e.v * Differential.implicitDeriv (pm φ η) (pm φ e.s) = 1
    rw [← pm_polyDM φ hD, ← pm_mul, ← pm_mul, ← pm_add, h4, pm_one]
  · show Differential.implicitDeriv (pm φ η) (pm φ e.ds) = pm φ e.ds * pm φ e.w
    rw [← pm_polyDM φ hD, h5, pm_mul]

/-- The normal-denominator witness over `K` (P9's `ParamNormalDenomEv`). -/
structure ParamNormalDenomEvX (K : Type*) [Field K] (m : ℕ) where
  sd : SplitEvX K
  e : Poly K
  qe : Fin m → Poly K
  se : SplitEvX K
  c₀ : GcdEvX K
  c₁ : GcdEvX K
  c₂ : GcdEvX K
  h : Poly K

/-- The limited-integration check (`f = 0`, monic `h`). -/
def ParamNormalDenomEvX.checkLI (η : Poly K) {m : ℕ} (g : Fin m → RatFn K)
    (ev : ParamNormalDenomEvX K m) : Bool :=
  decide (ev.e ≠ 0) && ev.sd.check η 1 &&
    (List.finRange m).all (fun i => decide (ev.e = (g i).den * ev.qe i)) &&
    ev.se.check η ev.e && ev.c₀.check ev.sd.dn ev.se.dn &&
    ev.c₁.check ev.se.dn (Poly.polyDM η ev.se.dn) &&
    ev.c₂.check ev.c₀.g (Poly.polyDM η ev.c₀.g) && decide (ev.c₁.g = ev.h * ev.c₂.g) &&
    decide (ev.h.leadingCoeff = 1)

noncomputable def ParamNormalDenomEvX.toModel (φ : K →+* L) {m : ℕ}
    (ev : ParamNormalDenomEvX K m) : ParamNormalDenomEv L m :=
  ⟨ev.sd.toModel φ, pm φ ev.e, fun i => pm φ (ev.qe i), ev.se.toModel φ, ev.c₀.toModel φ,
    ev.c₁.toModel φ, ev.c₂.toModel φ, pm φ ev.h⟩

end Diff

/-- `RatFunc.denom` divides the image of any representative's denominator. -/
theorem rm_denom_dvd (φ : K →+* L) (f : RatFn K) : (rm φ f).denom ∣ pm φ f.den := by
  rw [rm_eq]; exact RatFunc.denom_div_dvd _ _

/-- Any representative is `(numer·c, denom·c)` after mapping. -/
theorem rm_num_den_eq (φ : K →+* L) (f : RatFn K) :
    ∃ c : L[X], pm φ f.num = (rm φ f).num * c ∧ pm φ f.den = (rm φ f).denom * c := by
  obtain ⟨c, hc⟩ := rm_denom_dvd φ f
  refine ⟨c, ?_, hc⟩
  have hden : pm φ f.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr f.den_ne_zero
  have hx := RatFunc.num_div_denom (rm φ f)
  conv_rhs at hx => rw [rm_eq]
  have hd0 : (rm φ f).denom ≠ 0 := RatFunc.denom_ne_zero _
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hden hc
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hd0) (RatFunc.algebraMap_ne_zero hden),
    ← map_mul, ← map_mul] at hx
  have hx' := IsFractionRing.injective L[X] (RatFunc L) hx
  rw [hc] at hx'
  apply mul_left_cancel₀ hd0
  linear_combination hx'.symm

/-- **(T) A3** (review M-3: no `hnorm`; the quotients are rescaled). -/
theorem ParamNormalDenomEvX.checkLI_map [Differential K] [Differential L] (φ : K →+* L)
    (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) {m : ℕ} (g : Fin m → RatFn K)
    (ev : ParamNormalDenomEvX K m) (h : ev.checkLI η g = true) :
    ∃ qe' : Fin m → L[X],
      ({ ev.toModel φ with qe := qe' } : ParamNormalDenomEv L m).CheckLI (pm φ η)
        (fun i => rm φ (g i)) := by
  simp only [ParamNormalDenomEvX.checkLI, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨he0, hsd⟩, hqe⟩, hse⟩, hc0⟩, hc1⟩, hc2⟩, hh⟩, hm⟩ := h
  choose c hc using fun i => rm_num_den_eq φ (g i)
  refine ⟨fun i => c i * pm φ (ev.qe i), ⟨⟨fun h0 => he0 ((pm_eq_zero_iff φ _).mp h0), ?_,
    fun i => ?_, SplitEvX.check_map φ hD η _ _ hse, (GcdEvX.check_map φ _ _ _ hc0).1, ?_, ?_,
    ?_⟩, ?_⟩⟩
  · rw [RatFunc.denom_zero]
    have := SplitEvX.check_map φ hD η 1 ev.sd hsd
    rwa [pm_one] at this
  · show pm φ ev.e = (rm φ (g i)).denom * (c i * pm φ (ev.qe i))
    rw [hqe i, pm_mul, (hc i).2]; ring
  · have := (GcdEvX.check_map φ _ _ _ hc1).1
    rwa [pm_polyDM φ hD] at this
  · have := (GcdEvX.check_map φ _ _ _ hc2).1
    rwa [pm_polyDM φ hD] at this
  · show pm φ ev.c₁.g = pm φ ev.h * pm φ ev.c₂.g
    rw [hh, pm_mul]
  · show (pm φ ev.h).Monic
    rw [Monic, leadingCoeff_pm, hm, map_one]

end Risch.Run
