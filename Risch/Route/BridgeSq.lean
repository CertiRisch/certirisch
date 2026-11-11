import Risch.Route.XYkSound
import Risch.Route.BridgeG0K
import Risch.Sqrt.Exists

/-!
# ADR 0017, T3: the Sq route

* **N3** `sq_bridge`: E2E's hypotheses give a `D`-stable `K = C⟮X, y₀, …, y_{k−1}⟯ ⊆ L`, a
  realization of the Sq input in `K` whose source is `e`'s value (N1's values), and the transport
  of non-elementarity from `K` to `L`: `L = K(ℓ₀, …, ℓ_{k−1})` with `ℓᵢ′ = Pᵢ′/Pᵢ`, `k` log steps
  over `K` (K4's tower, `anyConstants_of_tower`).
* **N6** `routeExpr2_sq` (provenance), and N5 / N5′ on the `sq` route.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Polynomial
open scoped Differential

theorem XYkExpr.eval_map {K M : Type*} [Field K] [Field M] (f : K →+* M) (x : K) (y : ℕ → K) :
    ∀ v : XYkExpr, f (v.eval x y) = v.eval (f x) (fun i => f (y i)) := by
  intro v
  induction v with
  | x => rfl
  | y i => rfl
  | rat q => simp [XYkExpr.eval]
  | add a b iha ihb => simp [XYkExpr.eval, iha, ihb]
  | neg a iha => simp [XYkExpr.eval, iha]
  | mul a b iha ihb => simp [XYkExpr.eval, iha, ihb]
  | inv a iha => simp [XYkExpr.eval, iha, map_inv₀]
  | pow a k iha => simp [XYkExpr.eval, iha]

/-! ## N3 -/

section N3

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N3 (the Sq bridge).** With Sq's source check, E2E's hypotheses give a `D`-stable
`K = C(x, y₀, …, y_{k−1}) ⊆ L`, a realization in `K` whose source is `e`'s value, and the
transport of non-elementarity from `K` to `L` (`L = K(log P₀, …, log P_{k−1})`, `k` log steps
over `K`). -/
theorem sq_bridge {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    (hsrc : checkSrcQ (p.toSq s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization (p.toSq s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  have _ := hsrc
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, ℓ, hbeyond, hrad, hy0, hlog, hf, hgen1, -⟩ := toXYk_sound_explicit e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  set k := p.P.length with hkdef
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by
    change (algebraMap C L c)′ = algebraMap C L ((0 : Derivation ℤ C C) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  set K := IntermediateField.adjoin C (insert X (y '' Set.Iio k)) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hyK : ∀ i, y i ∈ K := by
    intro i
    by_cases hi : i < k
    · exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
    · rw [(hbeyond i (not_lt.mp hi)).1]; exact K.zero_mem
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hy' : ∀ i < k, (y i)′ = ev (Tower.base.D (p.P.getD i 1)) / (2 * y i) := by
    intro i hi
    have hd := congrArg (fun z => z′) (hrad i hi ev hevx)
    rw [pow_two, Derivation.leibniz, smul_eq_mul, ← hevD] at hd
    have h2 : (2 : L) * y i ≠ 0 := mul_ne_zero two_ne_zero (hy0 i hi)
    rw [eq_div_iff h2]
    linear_combination hd
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | ⟨i, hi, rfl⟩)
    · rw [hX]; exact K.one_mem
    · rw [hy' i hi]
      exact K.div_mem (hevK _) (K.mul_mem (by simp) (hyK i)))
  let _ : Differential K := restrictDifferential K hK
  have : DifferentialAlgebra K L := differentialAlgebra_restrict_top K hK
  -- `L` is an elementary tower over `K`: the `k` logarithms
  have hcl : Subfield.closure (insert X (y '' Set.Iio k ∪ ℓ '' Set.Iio k)) ≤
      (IntermediateField.adjoin K (Set.range fun i : Fin k => ℓ i)).toSubfield := by
    rw [Subfield.closure_le]
    rintro z (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
    · exact IntermediateField.algebraMap_mem _ (⟨_, hyK i⟩ : K)
    · exact IntermediateField.subset_adjoin K _ ⟨⟨i, hi⟩, rfl⟩
  let TL : ElementaryTower K L :=
    { n := k
      gen := fun i => ℓ i
      elementary := by
        intro i
        obtain ⟨hne, hl⟩ := hlog i i.2 ev hevx
        refine Or.inr (Or.inl ⟨⟨ev (p.P.getD i 1), IntermediateField.algebraMap_mem _
          (⟨_, hevK _⟩ : K)⟩, fun h => hne (congrArg Subtype.val h), hl⟩)
      top := by
        apply top_le_iff.mp
        have hle : (IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X})).toSubfield
            ≤ (IntermediateField.adjoin K (Set.range fun i : Fin k => ℓ i)).toSubfield := by
          rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          rintro w (⟨c', rfl⟩ | rfl | ⟨t, ht, rfl⟩)
          · rw [IsScalarTower.algebraMap_apply C K L]
            exact IntermediateField.algebraMap_mem _ _
          · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
          · exact hcl (hgen1 t ht)
        intro z _
        exact hle (by rw [hgen]; trivial) }
  -- the realization in `K`
  let evK : Lvl 0 →+* K := ev.codRestrict K hevK
  let yK : ℕ → K := fun i => ⟨y i, hyK i⟩
  have hgenK : IntermediateField.adjoin C (Set.range evK ∪ (fun i => yK i) ''
      {i | i < (p.toSq s).P.length}) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin C
        (Set.range evK ∪ (fun i => yK i) '' {i | i < (p.toSq s).P.length})) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin C (K.val '' (Set.range evK ∪ (fun i => yK i) ''
          {i | i < (p.toSq s).P.length})) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro w (rfl | ⟨i, hi, rfl⟩)
        · exact IntermediateField.subset_adjoin C _
            ⟨evK (Lvl.x 0), Or.inl ⟨_, rfl⟩, by simp [evK, hevx]⟩
        · exact IntermediateField.subset_adjoin C _ ⟨yK i, Or.inr ⟨i, hi, rfl⟩, rfl⟩
      exact hsub z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw
  let R : SqRealization (p.toSq s) C K :=
    { ev := evK
      y := yK
      x_deriv := Subtype.ext (by
        change (ev (Lvl.x 0))′ = 1
        rw [hevx, hX])
      rad := fun i hi => Subtype.ext (by
        change y i ^ 2 = ev (p.P.getD i 1)
        exact hrad i hi ev hevx)
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }
  have hval : ((R.srcVal : K) : L) = e.eval S X := by
    have h1 := XYkExpr.eval_map K.val.toRingHom (evK (Lvl.x 0)) yK (p.toSq s).src
    calc ((R.srcVal : K) : L)
        = K.val.toRingHom ((p.toSq s).src.eval (evK (Lvl.x 0)) yK) := rfl
      _ = (p.toSq s).src.eval (K.val.toRingHom (evK (Lvl.x 0)))
            (fun i => K.val.toRingHom (yK i)) := h1
      _ = p.src.eval X y := by
          rw [show K.val.toRingHom (evK (Lvl.x 0)) = X from hevx]; rfl
      _ = e.eval S X := hf
  refine ⟨K, hK, R, hval, fun h => ?_⟩
  apply anyConstants_of_tower TL
  rw [show algebraMap K L R.srcVal = e.eval S X from hval]
  exact h

end N3

/-! ## N6 (provenance, Sq) -/

/-- **N6 (provenance, Sq).** -/
theorem routeExpr2_sq (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYkProblem)
    (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (h : routeExpr2 pr pr2 e = .sq p hp s r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ toXY e = none ∧
      (∃ c, pr2.sq p = some (s, c) ∧ r = rischSq (fun _ => some c) (p.toSq s)) ∧
      ∀ why, r ≠ .refused why := by
  unfold routeExpr2 at h
  split at h
  next r₀ hr₀ =>
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | split at h)
    all_goals
      cases h
      rename_i hne
      exact ⟨⟨r₀, hr₀, by assumption⟩, by assumption, ⟨_, by assumption, rfl⟩, hne⟩
  next r₀ hr₀ => cases h

/-! ## N5 and N5′ on the `sq` route -/

section N5

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N5 (the `sq` route).** Through N3 (`sq_bridge`: the realization exists, and the transport
of non-elementarity) and ADR 0016's Q4 (`rischSq_sound`, every realization). -/
theorem routeExpr2_holds_sq (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored)
    (r : SqResult (p.toSq s)) (h : routeExpr2 pr pr2 e = .sq p hp s r) :
    (Routed2.sq p hp s r).Holds C S X := by
  obtain ⟨-, -, ⟨c, -, hrc⟩, -⟩ := routeExpr2_sq pr pr2 e p hp s r h
  have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∀ R : SqRealization (p.toSq s) C K, r.Holds R := by
    intro K hK
    let _ : Differential K := restrictDifferential K hK
    intro R
    have := rischSq_sound (fun _ => some c) (p.toSq s) R
    rwa [← hrc] at this
  rcases r with ⟨c', hc⟩ | ⟨c', r', hc⟩ | why
  · have hsrc : checkSrcQ (p.toSq s) = true := by
      simp only [Bool.and_eq_true] at hc; exact hc.1.2
    obtain ⟨K, hK, R, hval, -⟩ := sq_bridge hp s hsrc hconst hC S X hX hgen hdef
    exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
  · have hsrc : checkSrcQ (p.toSq s) = true := by
      simp only [Bool.and_eq_true] at hc; exact hc.1.2
    obtain ⟨K, hK, R, hval, htr⟩ := sq_bridge hp s hsrc hconst hC S X hX hgen hdef
    let _ : Differential K := restrictDifferential K hK
    exact fun hL => hsound K hK R (htr hL)
  · trivial

/-- **N5′ (the `sq` route).** A routed Sq `integral` gives an elementary integral of `e`'s value,
over `L` with any constants (ADR 0016's Q4′ in `K`, then `lf_val` to `L`). -/
theorem routeExpr2_integral_sq (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored)
    (r : SqResult (p.toSq s)) (h : routeExpr2 pr pr2 e = .sq p hp s r)
    (hv : (Routed2.sq p hp s r).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hH := routeExpr2_holds_sq pr pr2 e hconst hC S X hX hgen hdef p hp s r h
  obtain ⟨-, -, ⟨c, -, hrc⟩, -⟩ := routeExpr2_sq pr pr2 e p hp s r h
  rcases r with ⟨c', hc⟩ | ⟨c', r', hc⟩ | why
  · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
    let _ : Differential K := restrictDifferential K hK
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
    have hK' := rischSq_hasElementaryIntegral (fun _ => some c) (p.toSq s) R hrc.symm
    have hlf := lf_val K hK (liouville hK')
    rw [← hval]
    exact (hasElementaryIntegral_of_liouville hlf).anyConstants
  · simp [Routed2.verdict] at hv
  · simp [Routed2.verdict] at hv

end N5

end Risch.Route
