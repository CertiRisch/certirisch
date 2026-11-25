import Risch.TB.Sound1
import Risch.Const.Ext

/-!
# ADR 0055, stage 1: TB-S2a, the specialization step

Under TB-S2's hypotheses, the walk's values lie in a local subring `R` of the tower over `K'` on
which `CertInA`'s specialization `ψ` extends to a differential ring hom into `L` sending each
subterm's value to its evaluation. The subring is built along the walk with ADR 0026's
`LocalSpec.extend` (a local, `D`-closed subring with a compatible partial hom extends over a new
generator to whatever value the generator takes; no transcendence is needed): the base is the
symbols' polynomial ring over `ι(K₀)` localized at the elements with nonzero image, then `x ↦ X`.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod map_zcomb map_zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

/-! ## Subterms of a mapped expression -/

section MapC

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K]

theorem ExprK.mapC_injective {φ : K₀ → K} (hφ : Function.Injective φ) :
    Function.Injective (ExprK.mapC φ) := by
  intro a b h
  induction a generalizing b with
  | x => cases b <;> first | rfl | cases h
  | cst c => cases b with
    | cst c' => injection h with h; rw [hφ h]
    | _ => cases h
  | add a1 a2 ih1 ih2 => cases b with
    | add b1 b2 => injection h with h1 h2; rw [ih1 h1, ih2 h2]
    | _ => cases h
  | mul a1 a2 ih1 ih2 => cases b with
    | mul b1 b2 => injection h with h1 h2; rw [ih1 h1, ih2 h2]
    | _ => cases h
  | neg a ih => cases b with
    | neg b => injection h with h; rw [ih h]
    | _ => cases h
  | inv a ih => cases b with
    | inv b => injection h with h; rw [ih h]
    | _ => cases h
  | zpow a z ih => cases b with
    | zpow b z' => injection h with h1 h2; rw [ih h1, h2]
    | _ => cases h
  | exp a ih => cases b with
    | exp b => injection h with h; rw [ih h]
    | _ => cases h
  | log a ih => cases b with
    | log b => injection h with h; rw [ih h]
    | _ => cases h

theorem ins_mapC {φ : K₀ → K} (hφ : Function.Injective φ) (e : ExprK K₀) (acc : List (ExprK K₀)) :
    ExprK.ins (e.mapC φ) (acc.map (ExprK.mapC φ)) = (ExprK.ins e acc).map (ExprK.mapC φ) := by
  unfold ExprK.ins
  have hm : e.mapC φ ∈ acc.map (ExprK.mapC φ) ↔ e ∈ acc :=
    List.mem_map_of_injective (ExprK.mapC_injective hφ)
  by_cases he : e ∈ acc
  · rw [if_pos (hm.mpr he), if_pos he]
  · rw [if_neg (fun h => he (hm.mp h)), if_neg he, List.map_append, List.map_singleton]

theorem post_mapC {φ : K₀ → K} (hφ : Function.Injective φ) (e : ExprK K₀) :
    ∀ acc : List (ExprK K₀),
      (e.mapC φ).post (acc.map (ExprK.mapC φ)) = (e.post acc).map (ExprK.mapC φ) := by
  induction e with
  | x => intro acc; exact ins_mapC hφ .x acc
  | cst c => intro acc; exact ins_mapC hφ (.cst c) acc
  | add a b iha ihb =>
    intro acc; simp only [ExprK.mapC, ExprK.post]; rw [iha, ihb]; exact ins_mapC hφ (.add a b) _
  | mul a b iha ihb =>
    intro acc; simp only [ExprK.mapC, ExprK.post]; rw [iha, ihb]; exact ins_mapC hφ (.mul a b) _
  | neg a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.neg a) _
  | inv a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.inv a) _
  | zpow a z ih =>
    intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.zpow a z) _
  | exp a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.exp a) _
  | log a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.log a) _

theorem subterms_mapC {φ : K₀ → K} (hφ : Function.Injective φ) (e : ExprK K₀) :
    (e.mapC φ).subterms = e.subterms.map (ExprK.mapC φ) := by
  have := post_mapC hφ e []
  simpa [ExprK.subterms] using this

theorem children_mapC (φ : K₀ → K) (e : ExprK K₀) :
    (e.mapC φ).children = e.children.map (ExprK.mapC φ) := by
  cases e <;> simp [ExprK.mapC, ExprK.children]

theorem posOf_map {φ : K₀ → K} (hφ : Function.Injective φ) (sub : List (ExprK K₀)) (b : ExprK K₀) :
    posOf (sub.map (ExprK.mapC φ)) (b.mapC φ) = posOf sub b := by
  unfold posOf
  induction sub with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    by_cases hab : a = b
    · subst hab; simp
    · have : ¬ a.mapC φ = b.mapC φ := fun h => hab (ExprK.mapC_injective hφ h)
      simp [hab, this]

end MapC

/-! ## The base: a subring of constants, localized -/

section Base

variable {F : Type} [Field F] {L : Type u} [Field L] [Differential L]

/-- A subring `A` of a field `F` (with the zero derivation) and a hom `ψ : A →+* L` with constant
values give a local `LocalSpec` on `F`: `A` localized at the elements with nonzero image (the
constant fractions of ADR 0026's `ext`). -/
theorem exists_locSpec (A : Subring F) (ψ : A →+* L) (hc : ∀ a, (ψ a)′ = 0) :
    ∃ P : Const.LocalSpec (0 : Derivation ℤ F F) L,
      ∀ a (ha : a ∈ A), ∃ h : a ∈ P.A, P.ψ ⟨a, h⟩ = ψ ⟨a, ha⟩ := by
  let _ : Differential F := ⟨0⟩
  let E := Const.ext ψ (0 : L)
  let A' : Subring F := E.comap (algebraMap F (RatFunc F))
  let r : A' →+* E := (algebraMap F (RatFunc F)).restrict A' E (fun _ hx => hx)
  let ψ' : A' →+* L := Const.psiE.comp r
  have hval : ∀ f : A', (ψ' f)′ = 0 := by
    intro f
    obtain ⟨P, Q, hQ, hf⟩ := (r f).2
    change (Const.psiE (r f))′ = 0
    rw [Const.psiE_eq (r f) hQ hf, Derivation.leibniz_div]
    have e : ∀ R : Polynomial A, Const.ev ψ (0 : L) R = ψ (R.coeff 0) := fun R => by
      simp [Const.ev, Polynomial.eval₂_at_zero]
    rw [e, e, hc, hc]
    simp
  refine ⟨⟨A', ψ', fun _ _ => A'.zero_mem, fun a ha => ?_, fun a ha h0 => ?_⟩, fun a ha => ?_⟩
  · rw [hval]
    change ψ' ⟨0, _⟩ = 0
    exact (congrArg ψ' (Subtype.ext rfl : (⟨0, _⟩ : A') = 0)).trans (map_zero ψ')
  · change algebraMap F (RatFunc F) a⁻¹ ∈ E
    rw [map_inv₀]
    exact Const.inv_mem (r ⟨a, ha⟩) h0
  · have hC : a ∈ A' := Const.C_mem (ψ := ψ) (τ := (0 : L)) ⟨a, ha⟩
    refine ⟨hC, ?_⟩
    change Const.psiE (r ⟨a, hC⟩) = _
    exact Const.psiE_C (ψ := ψ) (τ := (0 : L)) ⟨a, ha⟩

end Base

end Risch.TB
