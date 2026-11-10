import Risch.G0.Subst

/-!
# G0-Q: the certificate's meaning (ADR 0009, stage S2: G1, G1b, G8)

* `IsParam`: a checked certificate in Mathlib's terms, over any field `k`. From it:
  `IsParam.irreducible` (`Yⁿ − A` is irreducible: `[k(t) : k(u)] = n` by
  `RatFunc.finrank_eq_max_natDegree`, and `k(u)(v) = k(t)` by the coordinate, so `Yⁿ − σA` is
  `v`'s minimal polynomial), `IsParam.equiv` (`k(x)[y]/(yⁿ − A) ≃+* k(t)`), `IsParam.unique`,
  `IsParam.realize`, and `IsParam.map` (extending the constants).
* `checkParam_isParam`: `checkParam` gives `IsParam` over `ℚ` (through `Risch.G0.Subst`).
* The signed-off statements: **G8** `checkParam_unique`, **G1b** `checkParam_irreducible`,
  **G1** `checkParam_sound`.
-/

universe u

namespace Risch.G0

open Polynomial
open scoped Differential

section Core

variable {k : Type*} [Field k]

/-- The coordinate `Σ cᵢ·yⁱ` with coefficients mapped by `σ`. -/
def coordVal {L : Type*} [CommRing L] (σ : RatFunc k →+* L) (cs : List (RatFunc k)) (y : L) : L :=
  (cs.zipIdx.map fun p => σ p.1 * y ^ p.2).sum

/-- A checked certificate, in Mathlib's terms: `u = X(t)`, `v = Y(t)` for the radical `yⁿ = A`
and the coordinate `t = Σ cᵢ yⁱ`. -/
structure IsParam (n : ℕ) (A : RatFunc k) (cs : List (RatFunc k)) (u v : RatFunc k)
    (hu : ¬∃ c, u = RatFunc.C c) : Prop where
  hn : 1 ≤ n
  hrad : v ^ n = substRF u hu A
  hcoord : coordVal (substRF u hu).toRingHom cs v = RatFunc.X
  hdeg : max u.num.natDegree u.denom.natDegree = n

variable {n : ℕ} {A : RatFunc k} {cs : List (RatFunc k)} {u v : RatFunc k}
  {hu : ¬∃ c, u = RatFunc.C c}

/-- A subfield of `k(t)` containing the constants and `t` is everything. -/
lemma subfield_top (S : Subfield (RatFunc k)) (hC : ∀ c, RatFunc.C c ∈ S)
    (hX : RatFunc.X ∈ S) : S = ⊤ :=
  subfield_eq_top_of_C_X S hC hX

/-- Two ring homs out of `k(t)` that agree on the constants and on `t` are equal. -/
lemma ringHom_ext_RF {L : Type*} [Field L] {f g : RatFunc k →+* L}
    (hC : ∀ c, f (RatFunc.C c) = g (RatFunc.C c)) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have h := subfield_top (f.eqLocusField g) hC hX
  ext z
  have : z ∈ f.eqLocusField g := h ▸ Subfield.mem_top z
  exact this

lemma coordVal_map {L M : Type*} [CommRing L] [CommRing M] (σ : RatFunc k →+* L) (φ : L →+* M)
    (cs : List (RatFunc k)) (y : L) : φ (coordVal σ cs y) = coordVal (φ.comp σ) cs (φ y) := by
  unfold coordVal
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp

theorem IsParam.irreducible (h : IsParam n A cs u v hu) :
    Irreducible (X ^ n - C A : (RatFunc k)[X]) := by
  set σ := substRF u hu
  set E := σ.fieldRange
  have hσX : σ RatFunc.X = u := substRF_X u hu
  -- `E = k⟮u⟯`, of degree `n` below `k(t)`
  have hE : E = IntermediateField.adjoin k {u} := by
    show σ.fieldRange = _
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
      Set.image_singleton, hσX]
  have hfin : Module.finrank E (RatFunc k) = n := by
    rw [hE, RatFunc.finrank_eq_max_natDegree, h.hdeg]
  have : FiniteDimensional E (RatFunc k) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact h.hn)
  -- `Q = Xⁿ − σ A` over `E`; `v` is a root, and `E⟮v⟯ = ⊤`
  have hAE : σ A ∈ E := ⟨A, rfl⟩
  set Q : E[X] := X ^ n - C ⟨σ A, hAE⟩
  have hQm : Q.Monic := monic_X_pow_sub_C _ (by have := h.hn; omega)
  have hQv : aeval v Q = 0 := by
    simp [Q, h.hrad, σ]
  have htop : IntermediateField.adjoin E {v} = ⊤ := by
    have hS : (IntermediateField.adjoin E {v}).toSubfield = ⊤ := by
      apply subfield_top
      · intro c
        exact (IntermediateField.adjoin E {v}).algebraMap_mem ⟨RatFunc.C c, ⟨RatFunc.C c, by
          simp [σ, ← RatFunc.algebraMap_eq_C]⟩⟩
      · rw [← h.hcoord]
        unfold coordVal
        refine Subfield.list_sum_mem _ ?_
        intro z hz
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
        refine Subfield.mul_mem _ ?_ (Subfield.pow_mem _ ?_ _)
        · exact (IntermediateField.adjoin E {v}).algebraMap_mem ⟨σ p.1, ⟨p.1, rfl⟩⟩
        · exact IntermediateField.subset_adjoin E {v} (Set.mem_singleton v)
    ext z
    simp only [IntermediateField.mem_top, iff_true]
    have : z ∈ (IntermediateField.adjoin E {v}).toSubfield := hS ▸ Subfield.mem_top z
    exact this
  have hint : IsIntegral E v := Algebra.IsIntegral.isIntegral v
  have hdeg : (minpoly E v).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', hfin]
  have hQ : Q = minpoly E v :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hQm (minpoly.dvd E v hQv)
      (by rw [hdeg, natDegree_X_pow_sub_C])
  have hQirr : Irreducible Q := hQ ▸ minpoly.irreducible hint
  -- back to `k(x)` along `σ : k(x) ≃ E`
  let φ₀ : RatFunc k →+* E :=
    { toFun := fun a => ⟨σ a, a, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hφinj : Function.Injective φ₀ := φ₀.injective
  have hφsurj : Function.Surjective φ₀ := by
    rintro ⟨z, a, rfl⟩
    exact ⟨a, rfl⟩
  let φ := RingEquiv.ofBijective φ₀ ⟨hφinj, hφsurj⟩
  have hmap : Polynomial.mapEquiv φ (X ^ n - C A) = Q := by
    simp only [Polynomial.mapEquiv_apply, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Q]
    rfl
  rw [← MulEquiv.irreducible_iff (Polynomial.mapEquiv φ), hmap]
  exact hQirr


/-- `σ` fixes the constants. -/
lemma substRF_C (c : k) : substRF u hu (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

/-- `Yⁿ − A` vanishes at `v` under `σ`. -/
lemma IsParam.eval₂ (h : IsParam n A cs u v hu) :
    (X ^ n - C A : (RatFunc k)[X]).eval₂ (substRF u hu).toRingHom v = 0 := by
  simp [h.hrad]

/-- **The isomorphism** `k(x)[y]/(yⁿ − A) ≃+* k(t)`, `x ↦ u`, `y ↦ v`. -/
noncomputable def IsParam.equiv (h : IsParam n A cs u v hu) :
    letI := Fact.mk h.irreducible
    AdjoinRoot (X ^ n - C A : (RatFunc k)[X]) ≃+* RatFunc k :=
  letI := Fact.mk h.irreducible
  RingEquiv.ofBijective (AdjoinRoot.lift (substRF u hu).toRingHom v h.eval₂) ⟨RingHom.injective _, by
    have hS : (AdjoinRoot.lift (substRF u hu).toRingHom v h.eval₂).fieldRange = ⊤ := by
      apply subfield_top
      · intro c
        exact ⟨AdjoinRoot.of _ (RatFunc.C c), by
          rw [AdjoinRoot.lift_of]; exact substRF_C c⟩
      · refine ⟨coordVal (AdjoinRoot.of _) cs (AdjoinRoot.root _), ?_⟩
        rw [coordVal_map, AdjoinRoot.lift_root]
        convert h.hcoord using 2
        ext g; simp
    intro z
    have : z ∈ (AdjoinRoot.lift (substRF u hu).toRingHom v h.eval₂).fieldRange :=
      hS ▸ Subfield.mem_top z
    exact this⟩

lemma IsParam.equiv_of (h : IsParam n A cs u v hu) (g : RatFunc k) :
    letI := Fact.mk h.irreducible
    h.equiv (AdjoinRoot.of _ g) = substRF u hu g := by
  simp [IsParam.equiv]

lemma IsParam.equiv_root (h : IsParam n A cs u v hu) :
    letI := Fact.mk h.irreducible
    h.equiv (AdjoinRoot.root _) = v := by
  simp [IsParam.equiv, AdjoinRoot.lift_root]

lemma IsParam.equiv_coord (h : IsParam n A cs u v hu) :
    letI := Fact.mk h.irreducible
    h.equiv (coordVal (AdjoinRoot.of _) cs (AdjoinRoot.root _)) = RatFunc.X := by
  let _ := Fact.mk h.irreducible
  rw [show h.equiv (coordVal (AdjoinRoot.of _) cs (AdjoinRoot.root _)) =
      h.equiv.toRingHom (coordVal (AdjoinRoot.of _) cs (AdjoinRoot.root _)) from rfl,
    coordVal_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h.equiv_root]
  convert h.hcoord using 2
  ext g; simp [h.equiv_of]

/-- **Uniqueness (G8's core):** with `n`, `A` and the coordinate fixed, `u` and `v` are unique. -/
theorem IsParam.unique {u₁ v₁ u₂ v₂ : RatFunc k} {hu₁ : ¬∃ c, u₁ = RatFunc.C c}
    {hu₂ : ¬∃ c, u₂ = RatFunc.C c} (h₁ : IsParam n A cs u₁ v₁ hu₁) (h₂ : IsParam n A cs u₂ v₂ hu₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  let _ := Fact.mk h₁.irreducible
  -- `f = ψ₂ ∘ ψ₁⁻¹` fixes the constants and `t`, so it is the identity
  let f : RatFunc k →+* RatFunc k := h₂.equiv.toRingHom.comp h₁.equiv.symm.toRingHom
  have hfX : f RatFunc.X = RatFunc.X := by
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [(RingEquiv.symm_apply_eq _).mpr h₁.equiv_coord.symm, h₂.equiv_coord]
  have hfC : ∀ c, f (RatFunc.C c) = RatFunc.C c := by
    intro c
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [(RingEquiv.symm_apply_eq _).mpr (by rw [h₁.equiv_of, substRF_C]), h₂.equiv_of,
      substRF_C]
  have hf : f = RingHom.id _ := ringHom_ext_RF hfC hfX
  have key : ∀ z, f (h₁.equiv z) = h₂.equiv z := by
    intro z
    simp [f]
  constructor
  · have := key (AdjoinRoot.of _ RatFunc.X)
    rwa [h₁.equiv_of, h₂.equiv_of, substRF_X, substRF_X, hf, RingHom.id_apply] at this
  · have := key (AdjoinRoot.root _)
    rwa [h₁.equiv_root, h₂.equiv_root, hf, RingHom.id_apply] at this

/-- **The realization lemma (G1's core).** In any field `L`, two ring homs `ev, ρ : k(·) → L`
agreeing on the constants, with `yⁿ = ev A` and `ρ t = Σ ev(cᵢ)·yⁱ`, satisfy `ρ u = ev x` and
`ρ v = y`. -/
theorem IsParam.realize (h : IsParam n A cs u v hu) {L : Type*} [Field L]
    (ev ρ : RatFunc k →+* L) (y : L) (hC : ∀ c, ev (RatFunc.C c) = ρ (RatFunc.C c))
    (hy : y ^ n = ev A) (hρ : ρ RatFunc.X = coordVal ev cs y) :
    ρ u = ev RatFunc.X ∧ ρ v = y := by
  let _ := Fact.mk h.irreducible
  have hyev : (X ^ n - C A : (RatFunc k)[X]).eval₂ ev y = 0 := by simp [hy]
  let χ := AdjoinRoot.lift ev y hyev
  let g : RatFunc k →+* L := χ.comp h.equiv.symm.toRingHom
  have hgX : g RatFunc.X = ρ RatFunc.X := by
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [(RingEquiv.symm_apply_eq _).mpr h.equiv_coord.symm, coordVal_map, AdjoinRoot.lift_root,
      hρ]
    congr 1
    ext z; simp [χ]
  have hgC : ∀ c, g (RatFunc.C c) = ρ (RatFunc.C c) := by
    intro c
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [(RingEquiv.symm_apply_eq _).mpr (by rw [h.equiv_of, substRF_C]), AdjoinRoot.lift_of,
      hC]
  have hg : g = ρ := ringHom_ext_RF hgC hgX
  constructor
  · rw [← hg, ← substRF_X u hu, ← h.equiv_of]
    simp [g, χ, AdjoinRoot.lift_of]
  · rw [← hg, ← h.equiv_root]
    simp [g, χ, AdjoinRoot.lift_root]

end Core


/-! ## From `checkParam` to `IsParam`; G8, G1b, G1 -/

section Bridge
open CompPoly

/-- `checkParam`'s four clauses. -/
lemma checkParam_iff {inp : G0Input} {c : ParamCert} :
    checkParam inp c = true ↔ 1 ≤ inp.n ∧ c.Y ^ inp.n = subst c.X inp.a ∧
      evalCoord inp.coord c.X c.Y = Lvl.x 0 ∧ degX c.X = inp.n := by
  simp [checkParam, and_assoc]

lemma toR0_x : toR0 (Lvl.x 0) = RatFunc.X := Frac.toRF_X

lemma coordVal_toR0 {L : Type*} [CommRing L] (f : RatFunc ℚ →+* L) (cs : List (Lvl 0)) (y : L) :
    coordVal f (cs.map toR0) y = (cs.zipIdx.map fun p => f (toR0 p.1) * y ^ p.2).sum := by
  unfold coordVal
  rw [List.zipIdx_map, List.map_map]
  rfl

/-- A checked certificate is a parametrization in Mathlib's terms. -/
theorem checkParam_isParam {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true) :
    ∃ hu : ¬∃ q, toR0 c.X = RatFunc.C q,
      IsParam inp.n (toR0 inp.a) (inp.coord.map toR0) (toR0 c.X) (toR0 c.Y) hu := by
  obtain ⟨hn, hrad, hcoord, hdeg⟩ := checkParam_iff.mp hc
  have hX : 1 ≤ degX c.X := hdeg ▸ hn
  refine ⟨not_const_of_degX c.X hX, hn, ?_, ?_, ?_⟩
  · rw [← map_pow, hrad, toR0_subst _ _ hX]
  · rw [coordVal_toR0, ← toR0_x, ← hcoord, evalCoord, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [toR0_subst _ _ hX]
  · rw [← degX_eq, hdeg]

/-- **G8** (ADR 0009, signed off): two checked certificates are equal. -/
theorem checkParam_unique {inp : G0Input} {c₁ c₂ : ParamCert}
    (h₁ : checkParam inp c₁ = true) (h₂ : checkParam inp c₂ = true) : c₁ = c₂ := by
  obtain ⟨_, p₁⟩ := checkParam_isParam h₁
  obtain ⟨_, p₂⟩ := checkParam_isParam h₂
  obtain ⟨hX, hY⟩ := p₁.unique p₂
  cases c₁; cases c₂
  simp only [ParamCert.mk.injEq]
  exact ⟨toR0_injective hX, toR0_injective hY⟩

end Bridge

/-! ## G1b: over the constants `C` -/

section BaseChange
variable {k K : Type*} [Field k] [Field K] (φ : k →+* K)

lemma ratFuncMap_C (c : k) : ratFuncMap φ (RatFunc.C c) = RatFunc.C (φ c) := by
  have h := ratFuncMap_div φ (Polynomial.C c) 1
  rw [map_one, div_one, Polynomial.map_C, Polynomial.map_one, map_one, div_one] at h
  rwa [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C]

lemma ratFuncMap_aeval (u : RatFunc k) (p : k[X]) :
    ratFuncMap φ (aeval u p) = aeval (ratFuncMap φ u) (p.map φ) := by
  rw [aeval_def, aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  congr 1
  ext c
  simp only [RingHom.comp_apply, RatFunc.algebraMap_eq_C, ratFuncMap_C]

/-- Substitution commutes with extending the constants. -/
lemma ratFuncMap_substRF (u : RatFunc k) (hu : ¬∃ c, u = RatFunc.C c)
    (hu' : ¬∃ c, ratFuncMap φ u = RatFunc.C c) (g : RatFunc k) :
    ratFuncMap φ (substRF u hu g) = substRF (ratFuncMap φ u) hu' (ratFuncMap φ g) := by
  induction g using RatFunc.induction_on with
  | f p q hq =>
    rw [substRF_div, map_div₀, ratFuncMap_aeval, ratFuncMap_aeval, ratFuncMap_div, substRF_div]

/-- The degree is unchanged by extending the constants. -/
lemma natDegree_ratFuncMap (u : RatFunc k) :
    max (ratFuncMap φ u).num.natDegree (ratFuncMap φ u).denom.natDegree =
      max u.num.natDegree u.denom.natDegree := by
  have hu := RatFunc.num_div_denom u
  have he : ratFuncMap φ u = algebraMap K[X] (RatFunc K) (u.num.map φ) /
      algebraMap K[X] (RatFunc K) (u.denom.map φ) := by
    conv_lhs => rw [← hu]
    exact ratFuncMap_div φ _ _
  have hd : (ratFuncMap φ u).num = u.num.map φ ∧ (ratFuncMap φ u).denom = u.denom.map φ := by
    rw [he]
    exact num_denom_of_coprime ((RatFunc.monic_denom u).map φ)
      (u.isCoprime_num_denom.map (Polynomial.mapRingHom φ))
  rw [hd.1, hd.2, natDegree_map_eq_of_injective φ.injective,
    natDegree_map_eq_of_injective φ.injective]

/-- Extending the constants keeps a parametrization. -/
theorem IsParam.map {n : ℕ} {A : RatFunc k} {cs : List (RatFunc k)} {u v : RatFunc k}
    {hu : ¬∃ c, u = RatFunc.C c} (h : IsParam n A cs u v hu) :
    ∃ hu' : ¬∃ c, ratFuncMap φ u = RatFunc.C c,
      IsParam n (ratFuncMap φ A) (cs.map (ratFuncMap φ)) (ratFuncMap φ u) (ratFuncMap φ v) hu' := by
  have hu' : ¬∃ c, ratFuncMap φ u = RatFunc.C c := by
    rintro ⟨c, hc⟩
    have h1 := natDegree_ratFuncMap φ u
    rw [hc, RatFunc.num_C, RatFunc.denom_C, natDegree_C, natDegree_one, h.hdeg] at h1
    have := h.hn; omega
  refine ⟨hu', h.hn, ?_, ?_, ?_⟩
  · rw [← map_pow, h.hrad, ratFuncMap_substRF]
  · have := congrArg (ratFuncMap φ) h.hcoord
    rw [coordVal_map, ratFuncMap_X] at this
    rw [← this]
    unfold coordVal
    rw [List.zipIdx_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [ratFuncMap_substRF φ u hu hu']
  · rw [natDegree_ratFuncMap, h.hdeg]

end BaseChange


/-- **G1b** (ADR 0009, signed off; amended 2026-11-09 to drop the unused `[IsAlgClosed C]`): a
checked certificate makes `Yⁿ − a` irreducible over `C(x)` for every field `C` of
characteristic 0, so in particular for every algebraically closed one. -/
theorem checkParam_irreducible {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (C : Type u) [Field C] [CharZero C] :
    Irreducible (Polynomial.X ^ inp.n - Polynomial.C (emb C 0 inp.a)) := by
  obtain ⟨_, h⟩ := checkParam_isParam hc
  obtain ⟨_, h'⟩ := h.map (algebraMap ℚ C)
  exact h'.irreducible

/-- A `ℤ`-derivation kills rational constants (characteristic 0). -/
lemma derivation_ratCast {L : Type*} [Field L] [CharZero L] (D : Derivation ℤ L L) (q : ℚ) :
    D (q : L) = 0 := by
  have hden : (q.den : L) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h : (q.den : L) * (q : L) = (q.num : L) := by
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  have hD := congrArg D h
  rw [Derivation.leibniz, Derivation.map_natCast, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul] at hD
  exact (mul_eq_zero.mp hD).resolve_left hden

section G1

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The chain rule on level 0: `(ρ g)′ = ρ(g′) · (ρ t)′` for any ring hom `ρ : ℚ(t) → L`. -/
lemma chain_rule0 {M : Type*} [Field M] [CharZero M] [Differential M] (ρ : Lvl 0 →+* M)
    (g : Lvl 0) : (ρ g)′ = ρ (Tower.base.D g) * (ρ (Lvl.x 0))′ := by
  have h := deriv_eq_of_adjoin (F := ℚ) (S := Set.range (Lvl.gens 0)) (Lvl.adjoin_gens 0) ρ
    (fun g => (ρ g)′) (fun g => ρ (Tower.base.D g) * (ρ (Lvl.x 0))′)
    (fun a b => by simp) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    (fun a b => by simp [add_mul]) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
    (fun q => by rw [eq_ratCast, map_ratCast]; exact derivation_ratCast _ q)
    (fun q => by rw [eq_ratCast, derivation_ratCast, map_zero, zero_mul])
    (by
      rintro s ⟨i, rfl⟩
      simp [Lvl.gens, LvlK.gens])
  exact congrFun h g

set_option linter.unusedSectionVars false in
/-- **G1** (ADR 0009, signed off): a checked certificate gives, in every realization,
`x = X(t)`, `y = Y(t)` and `X′(t) · t′ = 1`. -/
theorem checkParam_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (R : OrigRealization inp C L) :
    R.ev (Lvl.x 0) = R.ρ (from0 inp.m c.X) ∧ R.y = R.ρ (from0 inp.m c.Y) ∧
      R.w c * (R.ρ (from0 inp.m (Lvl.x 0)))′ = 1 := by
  obtain ⟨_, h⟩ := checkParam_isParam hc
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have he : ∀ g, e g = toR0 g := fun _ => rfl
  let ev' : RatFunc ℚ →+* L := R.ev.comp e.symm.toRingHom
  let ρ' : RatFunc ℚ →+* L := (R.ρ.comp (from0 inp.m)).comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toR0 g) = R.ev g := fun g => by
    simp [ev', ← he]
  have hρ' : ∀ g, ρ' (toR0 g) = R.ρ (from0 inp.m g) := fun g => by
    simp [ρ', ← he]
  have hC : ∀ q, ev' (RatFunc.C q) = ρ' (RatFunc.C q) := fun q =>
    congrArg (fun F : ℚ →+* L => F q) (RingHom.ext_rat (ev'.comp RatFunc.C) (ρ'.comp RatFunc.C))
  have hy : R.y ^ inp.n = ev' (toR0 inp.a) := by rw [hev']; exact R.rad
  have hρX : ρ' RatFunc.X = coordVal ev' (inp.coord.map toR0) R.y := by
    rw [← toR0_x, hρ', R.coord, coordVal_toR0]
    simp only [hev']
  obtain ⟨h1, h2⟩ := h.realize ev' ρ' R.y hC hy hρX
  rw [hρ', ← toR0_x, hev'] at h1
  rw [hρ'] at h2
  refine ⟨h1.symm, h2.symm, ?_⟩
  have hx := R.x_deriv
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  rw [h1.symm] at hx
  have hcr := chain_rule0 (R.ρ.comp (from0 inp.m)) c.X
  simp only [RingHom.comp_apply] at hcr
  rw [hcr] at hx
  simpa [OrigRealization.w] using hx

end G1

end Risch.G0
