import Risch.GCInt.Run

/-!
# ADR 0032 stage GI4: G1's basis over `Ck(x)`, and GI-S6

* `GReal.bL_basis`: the `bⱼ` are a basis of `L` over `Ck(x)` (they span: the powers of `y` are
  `ℚ(x)`-combinations of them in `FF C`, and `L = Ck(x)⟮y⟯` has dimension `n`).
* GI-S6 (`checkLinG_incons_sound`): a combination `Σ c_{ji} xⁱvⱼ` with derivative `r` gives, by the
  coordinates over `{bⱼ}`, `Σ c col = rhs` over `Ck[x]`; the inconsistency form kills every column
  but not the right side.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- `Φ₀` lands in `Ck(x)`. -/
lemma GReal.Φ₀_mem (r : RatFunc ℚ) : R.Φ₀ r ∈ R.Kx := by
  let T : Subfield (RatFunc ℚ) := R.Kx.toSubfield.comap R.Φ₀
  have hT := Risch.G0.subfield_top T
    (fun q => by
      show R.Φ₀ (RatFunc.C q) ∈ R.Kx
      rw [← RatFunc.algebraMap_C, R.Φ₀_algebraMap, aeval_C, eq_ratCast,
        ← map_ratCast (algebraMap Ck L)]
      exact R.Kx.algebraMap_mem _)
    (by
      show R.Φ₀ RatFunc.X ∈ R.Kx
      rw [← RatFunc.algebraMap_X, R.Φ₀_algebraMap, aeval_X]
      exact IntermediateField.subset_adjoin Ck _ (Set.mem_singleton _))
  have : r ∈ T := hT ▸ Subfield.mem_top r
  exact this

/-- **G1's basis spans `L` over `Ck(x)`.** -/
lemma GReal.bL_span [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts inp.C B mc) :
    ⊤ ≤ Submodule.span R.Kx (Set.range fun k : Fin inp.C.n => R.bL B k) := by
  set S := Submodule.span R.Kx (Set.range fun k : Fin inp.C.n => R.bL B k)
  -- the powers of `y`
  have hy : ∀ m : ℕ, R.y ^ m ∈ S := by
    intro m
    have h := (bK hmax).sum_repr (yF inp.C ^ m)
    have e : R.y ^ m = R.toFF (yF inp.C ^ m) := by
      rw [map_pow, show R.toFF (yF inp.C) = R.y from R.toFF_root]
    rw [e, ← h, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def, map_mul, bK_apply, show R.toFF (algebraMap (RatFunc ℚ) (FF inp.C) _) =
      R.Φ₀ _ from R.toFF_of _, show R.toFF (bv B inp.C k) = R.bL B k from R.toFF_bE B k]
    have := Submodule.smul_mem S (⟨R.Φ₀ ((bK hmax).repr (yF inp.C ^ m) k), R.Φ₀_mem _⟩ : R.Kx)
      (Submodule.subset_span ⟨k, rfl⟩ : R.bL B k ∈ S)
    exact this
  -- every element is a `Ck(x)`-combination of powers of `y`
  intro z _
  have hz : z ∈ IntermediateField.adjoin R.Kx {R.y} := by rw [R.adjoin_y_eq_top]; trivial
  let pb := IntermediateField.adjoin.powerBasis R.y_isIntegral
  have h := pb.basis.sum_repr ⟨z, hz⟩
  have h2 : (∑ i, (pb.basis.repr ⟨z, hz⟩) i • pb.basis i : (IntermediateField.adjoin R.Kx {R.y})).1 = z :=
    congrArg Subtype.val h
  rw [← h2, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen]
  exact Submodule.smul_mem _ _ (hy _)

/-- **G1's basis is a basis of `L` over `Ck(x)`.** -/
lemma GReal.bL_indep [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts inp.C B mc) :
    LinearIndependent R.Kx (fun k : Fin inp.C.n => R.bL B k) := by
  have hfd : FiniteDimensional R.Kx L := by
    refine Module.finite_of_finrank_pos ?_
    rw [R.deg]; exact Nat.pos_of_ne_zero fun h0 => by
      have := R.minpoly_y; have h1 := R.fK_natDegree
      rw [h0] at h1
      have h2 := minpoly.natDegree_pos R.y_isIntegral
      rw [this, h1] at h2; omega
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (R.bL_span hmax)
    (by rw [Fintype.card_fin, R.deg])

lemma GReal.vx_mem (p : PQ) : R.vx p ∈ R.Kx := by
  have : R.vx p = R.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp p)) := by
    rw [R.Φ₀_algebraMap, aeval_def]; rfl
  rw [this]; exact R.Φ₀_mem _

lemma GReal.aeval_map_vx (p : PQ) : aeval R.x ((tp p).map (algebraMap ℚ Ck)) = R.vx p := by
  rw [aeval_map_algebraMap, aeval_def]; rfl

/-- The inconsistency form, extended `Ck`-linearly to `Ck[x]ⁿ`. -/
noncomputable def formCk (n : ℕ) (lam : List (List ℚ)) (u : ℕ → Ck[X]) : Ck :=
  ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (lam.getD k []).length,
    algebraMap ℚ Ck ((lam.getD k []).getD m 0) * (u k).coeff m

lemma formCk_map (n : ℕ) (lam : List (List ℚ)) (u : List PQ) :
    formCk n lam (fun k => (tp (lget u k)).map (algebraMap ℚ Ck)) =
      algebraMap ℚ Ck (((List.range n).map fun k => ((List.range (lam.getD k []).length).map fun m =>
        (lam.getD k []).getD m 0 * (lget u k).coeff m).sum).sum) := by
  rw [GC.list_sum_range, map_sum, formCk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [GC.list_sum_range, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_map, map_mul, CPolynomial.coeff_toPoly]

lemma formCk_congr (n : ℕ) (lam : List (List ℚ)) {u v : ℕ → Ck[X]} (h : ∀ k < n, u k = v k) :
    formCk n lam u = formCk n lam v :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

lemma formCk_comb {ι : Type*} (s : Finset ι) (n : ℕ) (lam : List (List ℚ)) (a : ι → Ck)
    (P : ι → ℕ → Ck[X]) :
    formCk n lam (fun k => ∑ t ∈ s, Polynomial.C (a t) * P t k) = ∑ t ∈ s, a t * formCk n lam (P t) := by
  simp only [formCk, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma GReal.vx_mul (p q : PQ) : R.vx (p * q) = R.vx p * R.vx q := by
  simp only [GReal.vx, CPolynomial.toPoly_mul, eval₂_mul]

/-- `x` is transcendental over `Ck`: `aeval x` is injective on `Ck[X]`. -/
lemma GReal.aeval_x_injective : Function.Injective (aeval (R := Ck) R.x) := by
  intro p q h
  by_contra hne
  exact R.aeval_x_ne_zero_Ck (sub_ne_zero.2 hne) (by rw [map_sub, h, sub_self])

/-- **GI-S6 with semantic hypotheses** (`f` irreducible, `BasisFacts`, `δ ≠ 0`). -/
theorem checkLinG_incons_sound_of (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hmax : BasisFacts inp.C c.B c.mc) (hδ : tp (piPow (c.s.fins.map (·.π)) c.lc.dexp) ≠ 0)
    (hd : checkDeriv inp.C c.B c.dw = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (lam : List (List ℚ)) (hlam : c.lin = .incons lam)
    (h : checkLinG inp.C.n c = true) (cs : ℕ × ℕ → Ck) :
    (((gIdx inp.C.n c.lc).map fun ji =>
      algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum)′ ≠ R.eVal c.B c.hw.r := by
  set n := inp.C.n
  set δ := piPow (c.s.fins.map (·.π)) c.lc.dexp
  have hδ' : δ ≠ 0 := fun h0 => hδ (by rw [h0, CPolynomial.toPoly_zero])
  have hE := checkDeriv_E hd
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
  have hrd : c.hw.r.d ≠ 0 := hh.1.1.2
  have hvxne : ∀ p : PQ, p ≠ 0 → R.vx p ≠ 0 := fun p hp => by
    rw [← R.toFF_ιA]; exact (_root_.map_ne_zero _).2 (ιA_ne hp)
  intro heq
  set idx := gIdx n c.lc
  -- the sum over `Fin idx.length`
  set a : Fin idx.length → Ck := fun t => cs idx[t]
  set W : Fin idx.length → BElt := fun t => wElt n c.s c.lc idx[t]
  have hsum : ((idx.map fun ji => algebraMap Ck L (cs ji) * R.eVal c.B (wElt n c.s c.lc ji)).sum) =
      ∑ t, algebraMap Ck L (a t) * R.eVal c.B (W t) :=
    (Fin.sum_univ_fun_getElem idx _).symm
  rw [hsum, map_sum] at heq
  simp only [Derivation.leibniz, R.const, smul_eq_mul, mul_zero, add_zero] at heq
  -- each derivative in coordinates
  have hW : ∀ t, R.vx c.dw.E * R.vx δ ^ 2 * (R.eVal c.B (W t))′ =
      ∑ k ∈ Finset.range n, R.vx (dcoord n c.dw (W t) k) * R.bL c.B k := by
    intro t
    have := congrArg R.toFF (deriv_val hd (W t) hδ')
    rw [show (W t).d = δ from rfl] at this
    rw [map_mul, map_mul, map_pow, R.toFF_ιA, R.toFF_ιA, R.toFF_deriv, R.toFF_val, map_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, R.toFF_ιA, R.toFF_bE]
  have hr : R.vx c.hw.r.d * R.eVal c.B c.hw.r = ∑ k ∈ Finset.range n, R.vx (lget c.hw.r.c k) * R.bL c.B k := by
    rw [GReal.eVal, mul_div_cancel₀ _ (hvxne _ hrd)]
  -- multiply out: `Σₖ (Σₜ aₜ col_{t,k} − rhsₖ) bₖ = 0`
  have hkey : ∑ k ∈ Finset.range n,
      ((∑ t, algebraMap Ck L (a t) * R.vx (c.hw.r.d * dcoord n c.dw (W t) k)) -
        R.vx (lget c.hw.r.c k * (δ * δ * c.dw.E))) * R.bL c.B k = 0 := by
    have e1 := congrArg (fun z => R.vx c.dw.E * R.vx δ ^ 2 * R.vx c.hw.r.d * z) heq
    rw [Finset.mul_sum] at e1
    have e2 : ∀ t, R.vx c.dw.E * R.vx δ ^ 2 * R.vx c.hw.r.d * (algebraMap Ck L (a t) * (R.eVal c.B (W t))′) =
        algebraMap Ck L (a t) * R.vx c.hw.r.d * (R.vx c.dw.E * R.vx δ ^ 2 * (R.eVal c.B (W t))′) := fun t => by ring
    simp only [e2, hW, Finset.mul_sum] at e1
    rw [show R.vx c.dw.E * R.vx δ ^ 2 * R.vx c.hw.r.d * R.eVal c.B c.hw.r =
      R.vx c.dw.E * R.vx δ ^ 2 * (R.vx c.hw.r.d * R.eVal c.B c.hw.r) by ring, hr, Finset.mul_sum,
      Finset.sum_comm] at e1
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [sub_eq_zero]
    calc _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by
              rw [R.vx_mul]; ring
      _ = _ := e1
      _ = _ := Finset.sum_congr rfl fun k _ => by rw [R.vx_mul, R.vx_mul, R.vx_mul]; ring
  -- the coordinates vanish (`bL` independent over `Ck(x)`)
  have hcoef : ∀ k < n, (∑ t, algebraMap Ck L (a t) * R.vx (c.hw.r.d * dcoord n c.dw (W t) k)) =
      R.vx (lget c.hw.r.c k * (δ * δ * c.dw.E)) := by
    have hmem : ∀ k, (∑ t, algebraMap Ck L (a t) * R.vx (c.hw.r.d * dcoord n c.dw (W t) k)) -
        R.vx (lget c.hw.r.c k * (δ * δ * c.dw.E)) ∈ R.Kx := fun k =>
      R.Kx.sub_mem (R.Kx.sum_mem fun t _ => R.Kx.mul_mem (R.Kx.algebraMap_mem _) (R.vx_mem _)) (R.vx_mem _)
    have hli := Fintype.linearIndependent_iff.1 (R.bL_indep hmax)
      (fun k => ⟨_, hmem k⟩) (by
        rw [← hkey, ← Fin.sum_univ_eq_sum_range (fun k => ((∑ t, algebraMap Ck L (a t) *
          R.vx (c.hw.r.d * dcoord n c.dw (W t) k)) - R.vx (lget c.hw.r.c k * (δ * δ * c.dw.E))) * R.bL c.B k)]
        rfl)
    intro k hk
    have := congrArg Subtype.val (hli ⟨k, hk⟩)
    exact sub_eq_zero.1 this
  -- as polynomials over `Ck`
  have hpoly : ∀ k < n, (∑ t, Polynomial.C (a t) * (tp (c.hw.r.d * dcoord n c.dw (W t) k)).map (algebraMap ℚ Ck)) =
      (tp (lget c.hw.r.c k * (δ * δ * c.dw.E))).map (algebraMap ℚ Ck) := by
    intro k hk
    apply R.aeval_x_injective
    rw [map_sum, R.aeval_map_vx, ← hcoef k hk]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, aeval_C, R.aeval_map_vx]
  -- the inconsistency form
  simp only [checkLinG, hlam, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hcols, hrhs⟩ := h
  have hmemc : ∀ t : Fin idx.length,
      ((List.range n).map fun k => c.hw.r.d * dcoord n c.dw (W t) k) ∈ linCols n c := fun t =>
    List.mem_map.2 ⟨idx[t], List.getElem_mem _, rfl⟩
  have hcolt : ∀ t : Fin idx.length, ∀ k < n,
      lget ((List.range n).map fun k => c.hw.r.d * dcoord n c.dw (W t) k) k =
        c.hw.r.d * dcoord n c.dw (W t) k := by
    intro t k hk
    simp [lget, List.getD_eq_getElem?_getD, hk]
  have hrhsk : ∀ k < n, lget (linRhs n c) k = lget c.hw.r.c k * (δ * δ * c.dw.E) := by
    intro k hk
    simp [linRhs, lget, List.getD_eq_getElem?_getD, hk, δ]
  have hL : formCk n lam (fun k => ∑ t, Polynomial.C (a t) *
      (tp (c.hw.r.d * dcoord n c.dw (W t) k)).map (algebraMap ℚ Ck)) = 0 := by
    rw [formCk_comb]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hf : formCk n lam (fun k => (tp (c.hw.r.d * dcoord n c.dw (W t) k)).map (algebraMap ℚ Ck)) =
        formCk n lam (fun k => (tp (lget ((List.range n).map fun k =>
          c.hw.r.d * dcoord n c.dw (W t) k) k)).map (algebraMap ℚ Ck)) := by
      exact formCk_congr n lam fun k hk => by rw [hcolt t k hk]
    rw [hf, formCk_map, hcols _ (hmemc t), map_zero, mul_zero]
  have hR : formCk n lam (fun k => (tp (lget c.hw.r.c k * (δ * δ * c.dw.E))).map (algebraMap ℚ Ck)) ≠ 0 := by
    have hf : formCk n lam (fun k => (tp (lget c.hw.r.c k * (δ * δ * c.dw.E))).map (algebraMap ℚ Ck)) =
        formCk n lam (fun k => (tp (lget (linRhs n c) k)).map (algebraMap ℚ Ck)) := by
      exact formCk_congr n lam fun k hk => by rw [hrhsk k hk]
    rw [hf, formCk_map]
    exact (map_ne_zero_iff _ (algebraMap ℚ Ck).injective).2 hrhs
  apply hR
  rw [← hL]
  exact formCk_congr n lam fun k hk => (hpoly k hk).symm


/-- **GI-S6 (GI4).** On a checked curve, with a checked Hermite certificate (so `r.d ≠ 0`; v2, review
H-1), an accepted inconsistency vector excludes every combination of the basis whose derivative is
`r`, over `Ck`. -/
theorem checkLinG_incons_sound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (lam : List (List ℚ)) (hlam : c.lin = .incons lam)
    (h : checkLinG inp.C.n c = true) (cs : ℕ × ℕ → Ck) :
    (((gIdx inp.C.n c.lc).map fun ji =>
      algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum)′ ≠ R.eVal c.B c.hw.r := by
  letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  have hs := checkCurveG_supp hc
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hs
  exact checkLinG_incons_sound_of R c hmax (toPoly_piPow_ne_zero hmax c.s.fins hs.1.1.1.2 c.lc.dexp)
    hd hh lam hlam h cs
end Risch.GCInt
