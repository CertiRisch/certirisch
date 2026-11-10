import Risch.Route.Order
import Risch.Route.Run

/-!
# ADR 0014, R2: the bridges (K2, K3)

A checked G0 (G0.Sub) certificate on the routed input, a regular stored tower and E2E's
hypotheses give a realization of the routed problem in `L` itself, whose source integrand is
`e`'s value. The stored tower is embedded level by level (`extend_step`) into `L` with the scaled
derivation, each step's law coming from K1 through the stored arguments (`checkSrc`, `toT`, (W)).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

/-! ## Embedding a tower, level by level -/

section Embed

variable {M : Type u} [Field M] [Differential M]

/-- The laws along a tower: at each level, every differential embedding of the level below that
extends `φ0` and takes the values `val` on its generators makes `val k` lawful. -/
def LawsAlong (φ0 : Lvl 0 →+* M) (val : ℕ → M) : {k : ℕ} → Tower k → Prop
  | 0, .base => True
  | k + 1, .snoc T s => LawsAlong φ0 val T ∧
      ∀ ψ : Lvl k →+* M, (∀ a, ψ (T.D a) = (ψ a)′) → (∀ a, ψ (from0 k a) = φ0 a) →
        (∀ i < k, genVal ψ i = val i) → StepLaw T ψ s (val k)

/-- **The embedding of a regular tower** with lawful generator values. -/
theorem embed_tower (φ0 : Lvl 0 →+* M) (hφ0 : ∀ a, φ0 ((Tower.base : Tower 0).D a) = (φ0 a)′)
    (val : ℕ → M) : ∀ {k : ℕ} (T : Tower k), IsRegularTower T → LawsAlong φ0 val T →
      ∃ ψ : Lvl k →+* M, (∀ a, ψ (T.D a) = (ψ a)′) ∧ (∀ a, ψ (from0 k a) = φ0 a) ∧
        ∀ i < k, genVal ψ i = val i
  | 0, .base, _, _ => ⟨φ0, hφ0, fun _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, .snoc T s, hreg, ⟨hl, hs⟩ => by
    obtain ⟨ψ, hD, h0, hg⟩ := embed_tower φ0 hφ0 val T (IsRegularTower.of_snoc hreg) hl
    obtain ⟨ψ', hD', hup, ht⟩ := extend_step T s hreg ψ hD (val k) (hs ψ hD h0 hg)
    refine ⟨ψ', hD', fun a => ?_, fun i hi => ?_⟩
    · change ψ' (Lvl.up (from0 k a)) = φ0 a
      rw [hup, h0]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · have hc : ψ'.comp Lvl.up = ψ := RingHom.ext hup
        rw [← genVal_up ψ' hi, hc, hg i hi]
      · rw [genVal_last, ht]

end Embed

/-! ## Source expressions at a lower level -/

section Lift

theorem eval_congr {L : Type u} [Field L] {x y : L} {θ₁ θ₂ : ℕ → L} {k : ℕ}
    (h : ∀ g < k, θ₁ g = θ₂ g) : ∀ v : XYExpr, (∀ g, v.Mentions g → g < k) →
      v.eval x y θ₁ = v.eval x y θ₂ := by
  intro v
  induction v with
  | x | y | rat _ => intro _; rfl
  | gen i => intro hv; exact h i (hv i rfl)
  | add a b iha ihb =>
    intro hv; simp only [XYExpr.eval]
    rw [iha fun g hg => hv g (Or.inl hg), ihb fun g hg => hv g (Or.inr hg)]
  | mul a b iha ihb =>
    intro hv; simp only [XYExpr.eval]
    rw [iha fun g hg => hv g (Or.inl hg), ihb fun g hg => hv g (Or.inr hg)]
  | neg a iha => intro hv; simp only [XYExpr.eval]; rw [iha hv]
  | inv a iha => intro hv; simp only [XYExpr.eval]; rw [iha hv]
  | pow a n iha => intro hv; simp only [XYExpr.eval]; rw [iha hv]

theorem genAt_succ {k i : ℕ} (hi : i < k) : G0.genAt (k + 1) i = (G0.genAt k i).map Lvl.up := by
  unfold G0.genAt
  split_ifs with h1 h2 <;> try omega
  simp only [Option.map_some, Option.some.injEq]
  have : (⟨i + 1, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨i + 1, by omega⟩ := rfl
  rw [this, Lvl.gens_castSucc]

/-- A source expression mentioning only generators `< k` has the same translation one level up. -/
theorem toT_up (c : ParamCert) {k : ℕ} : ∀ v : XYExpr, (∀ g, v.Mentions g → g < k) →
    toT c (k + 1) v = (toT c k v).map Lvl.up := by
  intro v
  induction v with
  | x => intro _; rfl
  | y => intro _; rfl
  | gen i => intro hv; exact genAt_succ (hv i rfl)
  | rat q => intro _; simp [toT, map_ratCast]
  | add a b iha ihb =>
    intro hv
    simp only [toT, iha fun g hg => hv g (Or.inl hg), ihb fun g hg => hv g (Or.inr hg)]
    cases toT c k a <;> cases toT c k b <;> simp
  | mul a b iha ihb =>
    intro hv
    simp only [toT, iha fun g hg => hv g (Or.inl hg), ihb fun g hg => hv g (Or.inr hg)]
    cases toT c k a <;> cases toT c k b <;> simp
  | neg a iha =>
    intro hv; simp only [toT, iha hv]; cases toT c k a <;> simp
  | inv a iha =>
    intro hv; simp only [toT, iha hv]
    cases toT c k a with
    | none => simp
    | some w =>
      simp only [Option.map_some]
      by_cases hw : w = 0
      · simp [hw]
      · have : Lvl.up w ≠ 0 := fun h => hw (Lvl.up_injective (h.trans (map_zero _).symm))
        simp [hw, this, map_inv₀]
  | pow a n iha =>
    intro hv; simp only [toT, iha hv]; cases toT c k a <;> simp

end Lift

/-! ## The laws along the stored tower, from the source -/

section Laws

variable {M : Type u} [Field M] [Differential M]

/-- The stored tower's steps are the source's, at the tower's own level. -/
def SrcAt (c : ParamCert) (sts : List SrcStep) {k : ℕ} (T : Tower k) : Prop :=
  ∀ i < k, ∃ (st : SrcStep) (q : StepKind × Lvl k), sts[i]? = some st ∧ (argsTop T)[i]? = some q ∧
    q.1 = st.kind ∧ toT c k st.arg = some q.2

theorem srcAt_prefix {c : ParamCert} {sts : List SrcStep}
    (hW : ∀ (i : ℕ) (st : SrcStep), sts[i]? = some st → ∀ g, st.arg.Mentions g → g < i)
    {k : ℕ} {T : Tower k} {s : Step k} (h : SrcAt c sts (T.snoc s)) : SrcAt c sts T := by
  intro i hi
  obtain ⟨st, q, hst, hq, hk, ht⟩ := h i (by omega)
  have hlen : i < (argsTop T).length := by rw [argsTop_length]; exact hi
  obtain ⟨q', hq'⟩ : ∃ q', (argsTop T)[i]? = some q' := ⟨_, List.getElem?_eq_getElem hlen⟩
  have := argsTop_snoc_lt T s hq'
  rw [hq] at this
  cases this
  refine ⟨st, q', hst, hq', hk, ?_⟩
  rw [toT_up c st.arg (fun g hg => by have := hW i st hst g hg; omega)] at ht
  rcases hv : toT c k st.arg with _ | v
  · simp [hv] at ht
  · simp only [hv, Option.map_some, Option.some.injEq] at ht
    rw [Lvl.up_injective ht]

/-- A source step's law, at a value `val i`, in `x`, `y` and the values `val`. -/
def SrcLaw (x y : M) (val : ℕ → M) (i : ℕ) (st : SrcStep) : Prop :=
  match st.kind with
  | .log => (val i)′ = Differential.logDeriv (st.arg.eval x y val)
  | .exp => val i ≠ 0 ∧ (val i)′ = (st.arg.eval x y val)′ * val i

/-- **The laws along the stored tower**, from the source steps' laws. -/
theorem lawsAlong_of_src (c : ParamCert) (sts : List SrcStep) (φ0 : Lvl 0 →+* M) (val : ℕ → M)
    (hW : ∀ (i : ℕ) (st : SrcStep), sts[i]? = some st → ∀ g, st.arg.Mentions g → g < i)
    (hlaw : ∀ (i : ℕ) (st : SrcStep), sts[i]? = some st → SrcLaw (φ0 c.X) (φ0 c.Y) val i st) :
    ∀ {k : ℕ} (T : Tower k), SrcAt c sts T → LawsAlong φ0 val T
  | 0, .base, _ => trivial
  | k + 1, .snoc T s, h => by
    refine ⟨lawsAlong_of_src c sts φ0 val hW hlaw T (srcAt_prefix hW h), ?_⟩
    intro ψ hD h0 hg
    obtain ⟨st, q, hst, hq, hk, ht⟩ := h k (by omega)
    have hlast := argsTop_snoc_last T s
    rw [hq] at hlast
    have hmen : ∀ g, st.arg.Mentions g → g < k := hW k st hst
    rw [toT_up c st.arg hmen] at ht
    have hL := hlaw k st hst
    have hX : φ0 c.X = ψ (from0 k c.X) := (h0 c.X).symm
    have hY : φ0 c.Y = ψ (from0 k c.Y) := (h0 c.Y).symm
    have hval : ∀ v, toT c k st.arg = some v → ψ v = st.arg.eval (φ0 c.X) (φ0 c.Y) val := by
      intro v hv
      rw [toT_eval ψ hX hY hv]
      exact eval_congr (fun g hgk => hg g hgk) st.arg hmen
    cases s with
    | log u hu =>
      simp only [Option.some.injEq] at hlast
      subst hlast
      rcases hv : toT c k st.arg with _ | v
      · simp [hv] at ht
      · simp only [hv, Option.map_some, Option.some.injEq] at ht
        have hvu : v = u := Lvl.up_injective ht
        subst hvu
        have hkind : st.kind = .log := hk.symm
        simp only [SrcLaw, hkind] at hL
        show (val k)′ = ψ (T.D v) / ψ v
        rw [hL, hD, hval v hv]; rfl
    | exp b =>
      simp only [Option.some.injEq] at hlast
      subst hlast
      rcases hv : toT c k st.arg with _ | v
      · simp [hv] at ht
      · simp only [hv, Option.map_some, Option.some.injEq] at ht
        have hvb : v = b := Lvl.up_injective ht
        subst hvb
        have hkind : st.kind = .exp := hk.symm
        simp only [SrcLaw, hkind] at hL
        refine ⟨hL.1, ?_⟩
        rw [hL.2, hD, hval v hv]

end Laws

/-! ## The base map, from a checked parametrization -/

section Base

open Polynomial in
/-- **The base map.** For a checked certificate, a radical value `y` (`yⁿ = a`, `a` read by `ev`)
gives a ring hom of `ℚ(t)` with `X(t) ↦ ev x`, `Y(t) ↦ y` and `t ↦ Σ ev(cᵢ)·yⁱ`. -/
theorem exists_param_hom {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    {L : Type u} [Field L] (ev : Lvl 0 →+* L) (y : L) (hy : y ^ inp.n = ev inp.a) :
    ∃ g : Lvl 0 →+* L, g c.X = ev (Lvl.x 0) ∧ g c.Y = y ∧
      g (Lvl.x 0) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum := by
  obtain ⟨hu, h⟩ := checkParam_isParam hc
  let _ := Fact.mk h.irreducible
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have he : ∀ g, e g = toR0 g := fun _ => rfl
  let ev' : RatFunc ℚ →+* L := ev.comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toR0 g) = ev g := fun g => by simp [ev', ← he]
  have hyev : (X ^ inp.n - C (toR0 inp.a) : (RatFunc ℚ)[X]).eval₂ ev' y = 0 := by
    simp [hy, hev']
  let χ := AdjoinRoot.lift ev' y hyev
  let g' : RatFunc ℚ →+* L := χ.comp h.equiv.symm.toRingHom
  refine ⟨g'.comp e.toRingHom, ?_, ?_, ?_⟩
  · show χ (h.equiv.symm (toR0 c.X)) = ev (Lvl.x 0)
    rw [(RingEquiv.symm_apply_eq _).mpr (by rw [h.equiv_of, substRF_X]), AdjoinRoot.lift_of,
      ← toR0_x, hev']
  · show χ (h.equiv.symm (toR0 c.Y)) = y
    rw [(RingEquiv.symm_apply_eq _).mpr h.equiv_root.symm, AdjoinRoot.lift_root]
  · show χ (h.equiv.symm (toR0 (Lvl.x 0))) = _
    rw [toR0_x, (RingEquiv.symm_apply_eq _).mpr h.equiv_coord.symm, coordVal_map,
      AdjoinRoot.lift_root, coordVal_toR0]
    congr 1
    apply List.map_congr_left
    intro q _
    simp [χ, hev']

end Base

/-! ## K2 -/

section K2

theorem eval_map {L L' : Type u} [Field L] [Field L'] (σ : L →+* L') (x y : L) (θ : ℕ → L) :
    ∀ v : XYExpr, v.eval (σ x) (σ y) (fun i => σ (θ i)) = σ (v.eval x y θ) := by
  intro v
  induction v with
  | x | y | gen _ => rfl
  | rat q => simp [XYExpr.eval]
  | add a b iha ihb => simp [XYExpr.eval, iha, ihb]
  | mul a b iha ihb => simp [XYExpr.eval, iha, ihb]
  | neg a iha => simp [XYExpr.eval, iha]
  | inv a iha => simp [XYExpr.eval, iha, map_inv₀]
  | pow a n iha => simp [XYExpr.eval, iha]

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

set_option linter.unusedSectionVars false in
/-- **K2 (the G0 bridge).** With both of ADR 0009's checks on the routed input and a regular
stored tower, E2E's hypotheses give a realization of the routed problem in `L` itself whose
source integrand is `e`'s value. -/
theorem g0_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, θ, hradK, hy0, hlawK, hbeyond, hf, hgen1, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨ev, -, hevx⟩ := exists_base X hX
  have hrad' : y ^ p.n = ev p.a := hradK ev (by rw [hk]; exact hevx)
  set inp := p.toG0 s with hinp
  obtain ⟨g, hgX, hgY, hgt⟩ := exists_param_hom (inp := inp) hc ev y hrad'
  -- the scale `w = g(X′(t))`, `w · (g t)′ = 1`
  set w := g (Tower.base.D c.X) with hw
  have hchain : ∀ a, (g a)′ = g (Tower.base.D a) * (g (Lvl.x 0))′ := chain_rule0 g
  have hw1 : w * (g (Lvl.x 0))′ = 1 := by
    have := hchain c.X; rw [hgX, hevx, hX] at this; exact this.symm
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw1
  -- the base in the scaled field
  let φ0 : Lvl 0 →+* Scaled L w := (Scaled.toS w).comp g
  have hφ0 : ∀ a, φ0 ((Tower.base : Tower 0).D a) = (φ0 a)′ := by
    intro a
    apply Scaled.val_injective
    change g (Tower.base.D a) = w * (g a)′
    rw [hchain a, ← mul_assoc, mul_comm w, mul_assoc, hw1, mul_one]
  let val : ℕ → Scaled L w := fun i => Scaled.of (θ i)
  have hφX : φ0 c.X = Scaled.of X := by simp [φ0, hgX, hevx]
  have hφY : φ0 c.Y = Scaled.of y := by simp [φ0, hgY]
  have hevalS : ∀ v : XYExpr, v.eval (φ0 c.X) (φ0 c.Y) val = Scaled.of (v.eval X y θ) := by
    intro v; rw [hφX, hφY]; exact eval_map (Scaled.toS w) X y θ v
  -- the laws along the stored tower
  have hlenm : p.src.steps.length = s.m := by
    have := hs; simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have hsrc : SrcAt c p.src.steps s.T := by
    intro i hi
    obtain ⟨st, hst⟩ : ∃ st, p.src.steps[i]? = some st :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlenm]; exact hi)⟩
    obtain ⟨q, hq, hk', hv⟩ := checkSrc_steps hs i st hst
    exact ⟨st, q, hst, hq, hk', hv⟩
  have hlaws : LawsAlong φ0 val s.T := by
    refine lawsAlong_of_src c p.src.steps φ0 val (toXY_mentions hp) ?_ s.T hsrc
    intro i st hst
    have hL := hlawK i st hst
    unfold SrcLaw
    rw [hevalS]
    cases hkd : st.kind with
    | log =>
      simp only [hkd] at hL
      apply Scaled.val_injective
      rw [Scaled.logDeriv_of]
      simp [val, Scaled.val_deriv, hL.2]
    | exp =>
      simp only [hkd] at hL
      refine ⟨fun h => hL.1 (by simpa [val] using congrArg Scaled.val h), ?_⟩
      apply Scaled.val_injective
      simp [val, Scaled.val_deriv, hL.2]; ring
  obtain ⟨ψ, hψD, hψ0, hψg⟩ := embed_tower φ0 hφ0 val s.T hreg hlaws
  let ρ : Lvl s.m →+* L := (Scaled.ringEquiv w).toRingHom.comp ψ
  have hρ0 : ∀ a, ρ (from0 s.m a) = g a := by
    intro a; simp [ρ, hψ0, φ0]
  have hgenv : genVal ρ = θ := by
    funext i
    rw [show ρ = (Scaled.ringEquiv w).toRingHom.comp ψ from rfl, genVal_comp]
    by_cases hi : i < s.m
    · rw [hψg i hi]; rfl
    · have h1 : genVal ψ i = 0 := by
        have hi' : ¬ (i + 1 < s.m + 1) := by omega
        unfold genVal; simp only [hi', ↓reduceDIte]
      rw [h1, map_zero, hbeyond i (by omega)]
  have hcoord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun q => ev q.1 * y ^ q.2).sum := by
    change ρ (from0 s.m (Lvl.x 0)) = _
    rw [hρ0, hgt]
  have hsteps : ∀ (i : ℕ) (st : SrcStep), inp.src.steps[i]? = some st →
      match st.kind with
      | .log => (genVal ρ i)′ = Differential.logDeriv (st.arg.eval (ev (Lvl.x 0)) y (genVal ρ))
      | .exp => (genVal ρ i)′ = (st.arg.eval (ev (Lvl.x 0)) y (genVal ρ))′ * genVal ρ i := by
    intro i st hst
    have hL := hlawK i st hst
    rw [hgenv, hevx]
    cases hkd : st.kind with
    | log => simp only [hkd] at hL ⊢; exact hL.2
    | exp => simp only [hkd] at hL ⊢; exact hL.2
  have hgenR : IntermediateField.adjoin C (Set.range ρ) = ⊤ := by
    apply top_le_iff.mp
    rw [← hgen, IntermediateField.adjoin_le_iff]
    have hX' : X ∈ IntermediateField.adjoin C (Set.range ρ) :=
      IntermediateField.subset_adjoin C _ ⟨from0 s.m c.X, by rw [hρ0, hgX, hevx]⟩
    have hy' : y ∈ IntermediateField.adjoin C (Set.range ρ) :=
      IntermediateField.subset_adjoin C _ ⟨from0 s.m c.Y, by rw [hρ0, hgY]⟩
    have hθ' : ∀ i < p.src.steps.length, θ i ∈ IntermediateField.adjoin C (Set.range ρ) := by
      intro i hi
      rw [← hgenv]
      have hi' : i + 1 < s.m + 1 := by omega
      unfold genVal; simp only [hi', ↓reduceDIte]
      exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    have hK : Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length))) ≤
        (IntermediateField.adjoin C (Set.range ρ)).toSubfield := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact hX'
      · exact hy'
      · exact hθ' i hi
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact hX'
    · exact hK (hgen1 t ht)
  refine ⟨⟨ρ, ev, y, by rw [hevx]; exact hX, hrad', hcoord, hsteps, hconst, hC, hgenR⟩, ?_⟩
  show p.src.f.eval (ev (Lvl.x 0)) y (genVal ρ) = e.eval S X
  rw [hgenv, hevx]; exact hf

end K2

end Risch.Route
