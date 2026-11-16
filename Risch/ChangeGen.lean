import Risch.G0.Answer
import Risch.Route.BridgeHyp

/-!
# Change of generator: the shared transfer library

A substitution that moves a new generator `t̃` to the bottom of a tower is read through ADR 0009's
scaled derivation (`Scaled L s`, D7, with `s = (t̃′)⁻¹`, so that `t̃′ = 1` there). This file holds
the transfer lemmas that ADRs 0010, 0020 (milestone 2), 0022 and 0024 each needed, in one place.
It adds **no definition that a signed-off statement depends on and no `Differential` instance**:
`imageField` and `imageHom` are statement helpers (spike `spike/change-of-generator`, REPORT.md).

* **Identities scale** (`identity_scale`, `hasLF_scale_iff`, `certVal_scale`): a Liouville
  identity for `s·f` under `s·D` is the same identity for `f` under `D` (`s ≠ 0`); the last is v1's
  certificate value read through `toS s ∘ ψ`.
* **Realization transfer** (`scaled_comp_deriv`, `imageField_stable`, `imageHom_deriv`,
  `imageField_constants`): a substitution `Φ : A' →+* A` with `Φ ∘ ∂' = σ·(∂ ∘ Φ)` turns a
  realization `ρ : A →+* L` of the source into one of the target in the image field
  `B = C⟮ρΦ(A')⟯ ⊆ Scaled L (ρ σ)`, which is `D`-stable and has `L`'s constants. With `A = L`,
  `ρ = id` this is the "target form" (a ring hom `ψ` with `ψ(∂'a) = s·ψ(a)′`).
* **The transfer** (`changeGen_tower`, `not_changeGen_tower`, `hasLF_of_changeGen`,
  `hasElementaryIntegral_of_changeGen`, `changeGen`): with `g = s·f` in a `D`-stable
  `B ⊆ Scaled L s` and an elementary tower `Scaled L s / B`, an elementary integral of `f` over
  `L` (any constants) gives one of `g` over `B` (G2, then `anyConstants_of_tower`); a Liouville
  form or an elementary integral of `g` over `B` gives one of `f` over `L` (no tower needed).
* **Tower builders** (`tower_top`, `tower_of_algebraic`) and the algebraic-step instances
  (`descend_adjoin_algebraic`, `changeGen_adjoin_algebraic`: ADR 0020 milestone 2's U12/U13 in
  general form).

The tower hypothesis cannot be dropped, nor the factor `s`, nor `s ≠ 0`: see
`Test/ChangeGen.lean`'s negative controls.
-/

universe u

namespace Risch.ChangeGen

open Risch Risch.G0 Risch.Hyp Risch.Route
open scoped Differential

/-! ## Identities scale -/

section Identities

variable {L : Type u} [Field L] [Differential L]

/-- **A Liouville identity scales.** Under `s·D` (`s ≠ 0`), the identity for `s·f` with data read
from `L` is the identity for `f` under `D`. -/
theorem identity_scale {s : L} (hs : s ≠ 0) {ι : Type*} (S : Finset ι) (c u : ι → L)
    (v f : L) :
    ((Scaled.of (s * f) : Scaled L s) =
        ∑ i ∈ S, Scaled.of (c i) * Differential.logDeriv (Scaled.of (u i) : Scaled L s) +
          (Scaled.of v : Scaled L s)′) ↔
      f = ∑ i ∈ S, c i * Differential.logDeriv (u i) + v′ := by
  have hsum : ∀ (g : ι → Scaled L s), (∑ i ∈ S, g i).val = ∑ i ∈ S, (g i).val := fun g =>
    map_sum (Scaled.ringEquiv s) g S
  constructor
  · intro h
    have h' := congrArg Scaled.val h
    simp only [Scaled.val_add, hsum, Scaled.val_mul, Scaled.logDeriv_of, Scaled.val_deriv] at h'
    apply mul_left_cancel₀ hs
    rw [h', mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro h
    apply Scaled.val_injective
    simp only [Scaled.val_add, hsum, Scaled.val_mul, Scaled.logDeriv_of, Scaled.val_deriv]
    rw [h, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A constant of `Scaled L s` (`s ≠ 0`) is a constant of `L`, read through `val`. -/
lemma deriv_eq_zero_iff_val {s : L} (hs : s ≠ 0) (c : Scaled L s) : c′ = 0 ↔ c.val′ = 0 := by
  constructor
  · intro h
    have := congrArg Scaled.val h
    rw [Scaled.val_deriv, Scaled.val_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hs
  · intro h
    apply Scaled.val_injective
    rw [Scaled.val_deriv, h, mul_zero, Scaled.val_zero]

/-- **Liouville forms scale:** `HasLF (Scaled L s) (s·f) ↔ HasLF L f` (`s ≠ 0`). -/
theorem hasLF_scale_iff {s : L} (hs : s ≠ 0) (f : L) :
    HasLF (Scaled L s) (Scaled.of (s * f)) ↔ HasLF L f := by
  constructor
  · rintro ⟨ι, _, c, hc0, u, v, h⟩
    refine ⟨ι, inferInstance, fun i => (c i).val, fun i => (deriv_eq_zero_iff_val hs _).mp (hc0 i),
      fun i => (u i).val, v.val, ?_⟩
    exact (identity_scale hs Finset.univ (fun i => (c i).val) (fun i => (u i).val) v.val f).mp h
  · rintro ⟨ι, _, c, hc0, u, v, h⟩
    refine ⟨ι, inferInstance, fun i => Scaled.of (c i),
      fun i => (deriv_eq_zero_iff_val hs _).mpr (hc0 i), fun i => Scaled.of (u i), Scaled.of v, ?_⟩
    exact (identity_scale hs Finset.univ c u v f).mpr h

end Identities

section CertVal

open Risch.Run

variable {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]

/-- **v1's certificate value scales.** For any embedding `ψ` and certificate, the value read in
`Scaled L s` through `toS s ∘ ψ` is `s` times the value in `L`. With it, a certificate identity
proved in `Scaled L s` (`checkTowerIntegral_sound_gen`) transfers to `L` by `mul_left_cancel₀`. -/
theorem certVal_scale {n : ℕ} {T : Tower n} {g : Lvl n} (s : L) (ψ : Lvl n →+* L)
    (ic : TowerIntegralCert T g) :
    certVal C ((Scaled.toS s).comp ψ) ic = Scaled.of (s * certVal C ψ ic) := by
  classical
  apply Scaled.val_injective
  have hpoly : ∀ (p : Polynomial (Lvl n)) (a : L),
      (p.map ((Scaled.toS s).comp ψ)).eval (Scaled.of a : Scaled L s) =
        Scaled.of ((p.map ψ).eval a) := by
    intro p a
    show (p.map ((Scaled.toS s).comp ψ)).eval (Scaled.toS s a) = _
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hls : ∀ l : List (Scaled L s), l.sum.val = (l.map Scaled.val).sum := fun l =>
    map_list_sum (Scaled.ringEquiv s) l
  have hfs : ∀ (S : Finset C) (f : C → Scaled L s), (∑ a ∈ S, f a).val = ∑ a ∈ S, (f a).val :=
    fun S f => map_sum (Scaled.ringEquiv s) f S
  have hq : ∀ q : ℚ, ((q : Scaled L s)).val = (q : L) := fun q =>
    map_ratCast (Scaled.ringEquiv s) q
  have h4 : ∀ α : C, (algebraMap C (Scaled L s) α) = Scaled.of (algebraMap C L α) :=
    fun _ => rfl
  simp only [certVal, RingHom.comp_apply, Scaled.toS_apply, Scaled.val_add, Scaled.val_deriv, hls,
    hfs, List.map_map, Function.comp_def, Scaled.val_mul, hq, Scaled.logDeriv_of, h4, hpoly]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · congr 1; funext rs; exact Finset.sum_congr rfl fun α _ => by ring

end CertVal

/-! ## Realization transfer along a substitution -/

section Realization

variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
variable {A A' : Type*} [CommRing A] [CommRing A']

/-- **The chain rule, abstractly.** If `ρ` respects the source derivation `D` and the
substitution satisfies `Φ (D' a) = σ · D (Φ a)`, then `ρ ∘ Φ`, read in `Scaled L (ρ σ)`, respects
the target derivation `D'`. (`D`, `D'` are bare functions, as v1's `T.D`.) -/
theorem scaled_comp_deriv (D : A → A) (D' : A' → A') (ρ : A →+* L) (hρ : ∀ a, ρ (D a) = (ρ a)′)
    (Φ : A' →+* A) (σ : A) (hΦ : ∀ a, Φ (D' a) = σ * D (Φ a)) (a : A') :
    (Scaled.of (ρ (Φ (D' a))) : Scaled L (ρ σ)) = (Scaled.of (ρ (Φ a)))′ := by
  apply Scaled.val_injective
  rw [Scaled.val_deriv, hΦ, map_mul, hρ]

/-- The image field `C⟮ρ(Φ(A'))⟯ ⊆ Scaled L (ρ σ)` (a statement helper). -/
noncomputable def imageField (ρ : A →+* L) (Φ : A' →+* A) (σ : A) :
    IntermediateField C (Scaled L (ρ σ)) :=
  IntermediateField.adjoin C (Set.range fun a => (Scaled.of (ρ (Φ a)) : Scaled L (ρ σ)))

/-- The image field is `D`-stable. -/
theorem imageField_stable (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (D : A → A)
    (D' : A' → A') (ρ : A →+* L) (hρ : ∀ a, ρ (D a) = (ρ a)′) (Φ : A' →+* A) (σ : A)
    (hΦ : ∀ a, Φ (D' a) = σ * D (Φ a)) :
    ∀ z ∈ imageField (C := C) ρ Φ σ, z′ ∈ imageField (C := C) ρ Φ σ := by
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C (Scaled L (ρ σ)) := ⟨fun c => by
    rw [Scaled.const_of _ hconst]; exact (map_zero (algebraMap C _)).symm⟩
  apply adjoin_deriv_mem
  rintro _ ⟨a, rfl⟩
  rw [← scaled_comp_deriv D D' ρ hρ Φ σ hΦ a]
  exact IntermediateField.subset_adjoin _ _ ⟨D' a, rfl⟩

/-- The target realization `A' →+* B` (a statement helper). -/
noncomputable def imageHom (ρ : A →+* L) (Φ : A' →+* A) (σ : A) :
    A' →+* imageField (C := C) ρ Φ σ where
  toFun a := ⟨Scaled.of (ρ (Φ a)), IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
  map_one' := by ext; simp; rfl
  map_mul' a b := by ext; simp; rfl
  map_zero' := by ext; simp; rfl
  map_add' a b := by ext; simp; rfl

omit [Differential L] in
@[simp] lemma coe_imageHom (ρ : A →+* L) (Φ : A' →+* A) (σ : A) (a : A') :
    ((imageHom (C := C) ρ Φ σ a : imageField (C := C) ρ Φ σ) : Scaled L (ρ σ)) =
      Scaled.of (ρ (Φ a)) := rfl

/-- The target realization respects `D'` for the restricted derivation. -/
theorem imageHom_deriv (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (D : A → A)
    (D' : A' → A') (ρ : A →+* L) (hρ : ∀ a, ρ (D a) = (ρ a)′) (Φ : A' →+* A) (σ : A)
    (hΦ : ∀ a, Φ (D' a) = σ * D (Φ a)) (a : A') :
    letI := restrictDifferential _ (imageField_stable hconst D D' ρ hρ Φ σ hΦ)
    imageHom (C := C) ρ Φ σ (D' a) = (imageHom ρ Φ σ a)′ := by
  let _ := restrictDifferential _ (imageField_stable hconst D D' ρ hρ Φ σ hΦ)
  exact Subtype.ext (scaled_comp_deriv D D' ρ hρ Φ σ hΦ a)

/-- The image field has the constants of `L` (`ρ σ ≠ 0`). -/
theorem imageField_constants (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (ρ : A →+* L) (Φ : A' →+* A) (σ : A) (hσ : ρ σ ≠ 0)
    (hB : ∀ z ∈ imageField (C := C) ρ Φ σ, z′ ∈ imageField (C := C) ρ Φ σ) :
    letI := restrictDifferential _ hB
    ∀ z : imageField (C := C) ρ Φ σ, z′ = 0 →
      z ∈ (algebraMap C (imageField (C := C) ρ Φ σ)).range := by
  let _ := restrictDifferential _ hB
  intro z hz
  have h1 : ρ σ * (z : Scaled L (ρ σ)).val′ = 0 :=
    congrArg Scaled.val (congrArg Subtype.val hz : (z : Scaled L (ρ σ))′ = 0)
  obtain ⟨c, hc⟩ := hC _ ((mul_eq_zero.mp h1).resolve_left hσ)
  exact ⟨c, Subtype.ext (Scaled.val_injective _ hc)⟩

end Realization

/-! ## The transfer -/

section Transfer

variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **Change of generator** (the ADR 0020 milestone-2 review's `changeGen_tower`). For `s ≠ 0`, a
`D`-stable `B ⊆ Scaled L s`, an elementary tower `Scaled L s / B` and `g = s·f`: an elementary
integral of `f` over `L` (any constants) gives one of `g` over `B`. G2, then
`anyConstants_of_tower`. -/
theorem changeGen_tower {s : L} (hs : s ≠ 0) (B : IntermediateField C (Scaled L s))
    (hB : ∀ z ∈ B, z′ ∈ B) (T : ElementaryTower B (Scaled L s)) {f : L} (g : B)
    (hg : (g : Scaled L s) = Scaled.of (s * f)) (hf : HasElementaryIntegralAnyConstants L f) :
    letI := restrictDifferential B hB
    HasElementaryIntegralAnyConstants B g := by
  let _ := restrictDifferential B hB
  have := differentialAlgebra_restrict_top B hB
  apply anyConstants_of_tower T
  have h2 := (hasElementaryIntegral_scale_iff hs f).2.mp hf
  convert h2 using 1
  exact hg

/-- **`notElementary` transfers** (the contrapositive): none over `B` gives none over `L`. -/
theorem not_changeGen_tower {s : L} (hs : s ≠ 0) (B : IntermediateField C (Scaled L s))
    (hB : ∀ z ∈ B, z′ ∈ B) (T : ElementaryTower B (Scaled L s)) {f : L} (g : B)
    (hg : (g : Scaled L s) = Scaled.of (s * f))
    (hnot : letI := restrictDifferential B hB; ¬ HasElementaryIntegralAnyConstants B g) :
    ¬ HasElementaryIntegralAnyConstants L f :=
  fun hf => hnot (changeGen_tower hs B hB T g hg hf)

/-- A Liouville form in a `D`-stable intermediate field is one in the big field. -/
theorem hasLF_of_mem {M : Type u} [Field M] [Differential M] [Algebra C M]
    (B : IntermediateField C M) (hB : ∀ z ∈ B, z′ ∈ B) {g : B}
    (h : letI := restrictDifferential B hB; HasLF B g) : HasLF M (g : M) := by
  let _ := restrictDifferential B hB
  obtain ⟨ι, _, c, hc, u, v, hg⟩ := h
  refine ⟨ι, inferInstance, fun i => (c i : M), fun i => congrArg Subtype.val (hc i),
    fun i => (u i : M), (v : M), ?_⟩
  have := congrArg Subtype.val hg
  simpa [Differential.logDeriv] using this

/-- **`integral` transfers, as a Liouville form** (no tower needed): one of `g = s·f` over a
`D`-stable `B ⊆ Scaled L s` is one of `f` over `L`. -/
theorem hasLF_of_changeGen {s : L} (hs : s ≠ 0) (B : IntermediateField C (Scaled L s))
    (hB : ∀ z ∈ B, z′ ∈ B) {f : L} (g : B) (hg : (g : Scaled L s) = Scaled.of (s * f))
    (hLF : letI := restrictDifferential B hB; HasLF B g) : HasLF L f := by
  have h := hasLF_of_mem B hB hLF
  rw [hg] at h
  exact (hasLF_scale_iff hs f).mp h

/-- **An elementary integral transfers up** (no tower needed): over `B` with `B`'s constants
gives over `L`. Liouville in `B`, `hasLF_of_changeGen`, H8. -/
theorem hasElementaryIntegral_of_changeGen [CharZero C] {s : L} (hs : s ≠ 0)
    (B : IntermediateField C (Scaled L s)) (hB : ∀ z ∈ B, z′ ∈ B) {f : L} (g : B)
    (hg : (g : Scaled L s) = Scaled.of (s * f))
    (hE : letI := restrictDifferential B hB; HasElementaryIntegral B g) :
    HasElementaryIntegral L f := by
  let _ := restrictDifferential B hB
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap C B).injective
  exact hasElementaryIntegral_of_hasLF (hasLF_of_changeGen hs B hB g hg (liouville hE))

variable {A A' : Type*} [CommRing A] [CommRing A']

/-- **Change of generator, combined.** A realization `ρ` of the source `(A, D)`, a substitution
`Φ : A' →+* A` with `Φ ∘ D' = σ·(D ∘ Φ)` and `ρ σ ≠ 0`, and integrands with `Φ g = σ·f`. In the
image field `B`: (a) `imageHom` is a realization of the target (derivation, constants);
(b) given an elementary tower `Scaled L (ρ σ) / B`, `notElementary` for `g` over `B` gives it for
`ρ f` over `L`; (c) a Liouville form for `g` over `B` gives one for `ρ f` over `L`. -/
theorem changeGen (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (D : A → A) (D' : A' → A') (ρ : A →+* L) (hρ : ∀ a, ρ (D a) = (ρ a)′)
    (Φ : A' →+* A) (σ : A) (hΦ : ∀ a, Φ (D' a) = σ * D (Φ a)) (hσ : ρ σ ≠ 0)
    (f : A) (g : A') (hfg : Φ g = σ * f) :
    let B := imageField (C := C) ρ Φ σ
    let hB := imageField_stable hconst D D' ρ hρ Φ σ hΦ
    letI := restrictDifferential B hB
    ((∀ a, imageHom ρ Φ σ (D' a) = (imageHom (C := C) ρ Φ σ a)′) ∧
      (∀ z : B, z′ = 0 → z ∈ (algebraMap C B).range)) ∧
    (ElementaryTower B (Scaled L (ρ σ)) →
      ¬ HasElementaryIntegralAnyConstants B (imageHom ρ Φ σ g) →
      ¬ HasElementaryIntegralAnyConstants L (ρ f)) ∧
    (HasLF B (imageHom ρ Φ σ g) → HasLF L (ρ f)) := by
  intro B hB
  let _ := restrictDifferential B hB
  have hg : ((imageHom (C := C) ρ Φ σ g : B) : Scaled L (ρ σ)) = Scaled.of (ρ σ * ρ f) := by
    rw [coe_imageHom, hfg, map_mul]
  exact ⟨⟨imageHom_deriv hconst D D' ρ hρ Φ σ hΦ, imageField_constants hC ρ Φ σ hσ hB⟩,
    fun T hnot => not_changeGen_tower hσ B hB T _ hg hnot,
    fun hLF => hasLF_of_changeGen hσ B hB _ hg hLF⟩

end Transfer

/-! ## Tower builders and the algebraic-step instances -/

section Towers

variable {C M : Type u} [Field C] [Field M] [Differential M] [Algebra C M]

/-- **Algebraic generators.** A list of elements, each algebraic over `B`, that generates `M`
over `B` is an elementary tower over `B` (each element is elementary by the algebraic case). -/
noncomputable def towerOfAlgebraic (B : IntermediateField C M) (l : List M)
    (halg : ∀ t ∈ l, IsAlgebraic B t)
    (htop : IntermediateField.adjoin B {z | z ∈ l} = ⊤) : ElementaryTower B M where
  n := l.length
  gen := fun i => l[i]
  elementary := fun i => Or.inl ((halg _ (List.getElem_mem i.2)).tower_top _)
  top := by
    have hset : Set.range (fun i : Fin l.length => l[i]) = {z | z ∈ l} := by
      ext z
      simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    rw [hset]; exact htop

/-- **The empty tower** over `⊤` (ADR 0010's shape: the target field is all of `M`). -/
noncomputable def towerTop : ElementaryTower (⊤ : IntermediateField C M) M :=
  towerOfAlgebraic ⊤ [] (by simp) (by
    apply top_le_iff.mp
    intro z _
    exact IntermediateField.algebraMap_mem _ (⟨z, trivial⟩ : (⊤ : IntermediateField C M)))

/-- **Descent along an algebraic generator** (U12's general form). A `D`-stable `B ⊆ M` with
`M = B⟮t⟯`, `t` algebraic over `B`: an elementary integral over `M` of an element of `B` is one
over `B` (restricted derivation). -/
theorem descend_adjoin_algebraic (B : IntermediateField C M) (hB : ∀ z ∈ B, z′ ∈ B) {t : M}
    (ht : IsAlgebraic B t) (htop : IntermediateField.adjoin B {t} = ⊤) (g : B)
    (hg : HasElementaryIntegralAnyConstants M (g : M)) :
    letI := restrictDifferential B hB
    HasElementaryIntegralAnyConstants B g := by
  let _ := restrictDifferential B hB
  have := differentialAlgebra_restrict_top B hB
  exact anyConstants_of_tower (towerOfAlgebraic B [t] (by simpa using ht) (by simpa using htop)) hg

omit [Differential M] in
/-- **Change of generator along an algebraic generator** (U13's general form). -/
theorem changeGen_adjoin_algebraic {L : Type u} [Field L] [Differential L] [Algebra C L]
    {s : L} (hs : s ≠ 0) (B : IntermediateField C (Scaled L s)) (hB : ∀ z ∈ B, z′ ∈ B)
    {t : Scaled L s} (ht : IsAlgebraic B t) (htop : IntermediateField.adjoin B {t} = ⊤) {f : L}
    (g : B) (hg : (g : Scaled L s) = Scaled.of (s * f))
    (hf : HasElementaryIntegralAnyConstants L f) :
    letI := restrictDifferential B hB
    HasElementaryIntegralAnyConstants B g :=
  changeGen_tower hs B hB (towerOfAlgebraic B [t] (by simpa using ht) (by simpa using htop)) g hg hf

end Towers

end Risch.ChangeGen
