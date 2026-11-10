import Risch.Route.Bridge

/-!
# ADR 0014, R2: the G0.Sub bridge (K3)

As K2, with ADR 0010's inverted step 0: the stored step 0's generator `z` takes the value of the
source step 0's argument (`q₀X` or `X`), and the later stored steps are the source's, through
`toTS` (`x ↦ xImg`, `gen 0 ↦ X(t)`).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

section LiftS

theorem zTop_succ {j : ℕ} (hj : 0 < j) : zTop (j + 1) = Lvl.up (zTop j) := by
  unfold zTop; rw [genAt_succ hj]
  rcases G0.genAt j 0 with _ | v <;> simp

theorem xImg_succ (k : SubKind) {j : ℕ} (hj : 0 < j) : xImg k (j + 1) = Lvl.up (xImg k j) := by
  cases k <;> simp [xImg, zTop_succ hj, map_ratCast]

/-- `toTS` one level up, for expressions mentioning generators `< j`, `j ≥ 1`. -/
theorem toTS_up (k : SubKind) (c : ParamCert) {j : ℕ} (hj : 0 < j) : ∀ v : XYExpr,
    (∀ g, v.Mentions g → g < j) → toTS k c (j + 1) v = (toTS k c j v).map Lvl.up := by
  intro v
  induction v with
  | x => intro _; simp [toTS, xImg_succ k hj]
  | y => intro _; rfl
  | gen i =>
    intro hv
    cases i with
    | zero => rfl
    | succ i => exact genAt_succ (hv (i + 1) rfl)
  | rat q => intro _; simp [toTS, map_ratCast]
  | add a b iha ihb =>
    intro hv
    simp only [toTS, iha fun g hg => hv g (Or.inl hg), ihb fun g hg => hv g (Or.inr hg)]
    cases toTS k c j a <;> cases toTS k c j b <;> simp
  | mul a b iha ihb =>
    intro hv
    simp only [toTS, iha fun g hg => hv g (Or.inl hg), ihb fun g hg => hv g (Or.inr hg)]
    cases toTS k c j a <;> cases toTS k c j b <;> simp
  | neg a iha =>
    intro hv; simp only [toTS, iha hv]; cases toTS k c j a <;> simp
  | inv a iha =>
    intro hv; simp only [toTS, iha hv]
    cases toTS k c j a with
    | none => simp
    | some w =>
      simp only [Option.map_some]
      by_cases hw : w = 0
      · simp [hw]
      · have : Lvl.up w ≠ 0 := fun h => hw (Lvl.up_injective (h.trans (map_zero _).symm))
        simp [hw, this, map_inv₀]
  | pow a n iha =>
    intro hv; simp only [toTS, iha hv]; cases toTS k c j a <;> simp

end LiftS

/-- The routed source's step 0 on route `sub k`: `exp(q₀·x)` or `log x`. -/
def step0Of : SubKind → SrcStep
  | .exp q => ⟨.exp, .mul (.rat q) .x⟩
  | .log => ⟨.log, .x⟩

theorem assemble_step0 {e : Expr} {kind : RouteKind} {n : ℕ} {a : Lvl 0}
    {atoms : List (Expr × XYExpr)} {st : SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms (some st) extra = some p) :
    p.kind = kind ∧ p.src.steps[0]? = some st := by
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, -, f, -, rfl⟩ := hp
  simp

theorem toXY_sub_step0 {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) : p.src.steps[0]? = some (step0Of k) := by
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    obtain ⟨h1, h2⟩ := assemble_step0 hp
    rw [h1] at hk; cases hk; exact h2
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp with h1 h2 h3
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, -, hp⟩ := hp
      unfold assemble at hp
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
      obtain ⟨steps, -, f, -, rfl⟩ := hp
      cases hk
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, -, hp⟩ := hp
      obtain ⟨h1, h2⟩ := assemble_step0 hp
      rw [h1] at hk; cases hk; exact h2
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, -, hp⟩ := hp
      obtain ⟨h1, h2⟩ := assemble_step0 hp
      rw [h1] at hk; cases hk; exact h2

/-! ## The laws along the stored tower, route `sub` -/

section LawsS

variable {M : Type u} [Field M] [Differential M]

omit [Differential M] in
/-- `toTS`'s meaning, with the source generators' values given directly. -/
theorem toTS_eval' {k : SubKind} {c : ParamCert} {m : ℕ} (ρ : Lvl m →+* M) {x y : M}
    {θ : ℕ → M} (hx : ρ (xImg k m) = x) (hy : y = ρ (from0 m c.Y))
    (hθ0 : θ 0 = ρ (from0 m c.X)) (hθ : ∀ i, θ (i + 1) = genVal ρ (i + 1)) {e : XYExpr}
    {v : Lvl m} (he : toTS k c m e = some v) : ρ v = e.eval x y θ := by
  induction e generalizing v with
  | x => cases he; exact hx
  | y => cases he; exact hy.symm
  | gen i =>
    cases i with
    | zero => cases he; exact hθ0.symm
    | succ i => show ρ v = θ (i + 1); rw [hθ]; exact genAt_eq_some he ρ
  | rat q => cases he; simp [XYExpr.eval]
  | add a b iha ihb =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_add, iha ha, ihb hb]; rfl
  | neg a iha =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_neg, iha ha]; rfl
  | mul a b iha ihb =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_mul, iha ha, ihb hb]; rfl
  | inv a iha =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at he
    obtain ⟨va, ha, he⟩ := he
    split_ifs at he with h0
    cases he
    rw [map_inv₀, iha ha]; rfl
  | pow a k' iha =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_pow, iha ha]; rfl

/-- The stored tower is the source's, route `sub`, at the tower's own level. -/
def SrcAtS (k : SubKind) (c : ParamCert) (sts : List SrcStep) {j : ℕ} (T : Tower j) : Prop :=
  (0 < j → (argsTop T)[0]? = some (k.storedKind, from0 j c.X)) ∧
  ∀ i, 1 ≤ i → i < j → ∃ (st : SrcStep) (q : StepKind × Lvl j), sts[i]? = some st ∧
    (argsTop T)[i]? = some q ∧ q.1 = st.kind ∧ toTS k c j st.arg = some q.2

theorem srcAtS_prefix {k : SubKind} {c : ParamCert} {sts : List SrcStep}
    (hW : ∀ (i : ℕ) (st : SrcStep), sts[i]? = some st → ∀ g, st.arg.Mentions g → g < i)
    {j : ℕ} {T : Tower j} {s : Step j} (h : SrcAtS k c sts (T.snoc s)) : SrcAtS k c sts T := by
  obtain ⟨h0, hi⟩ := h
  refine ⟨fun hj => ?_, fun i hi1 hij => ?_⟩
  · have hlen : 0 < (argsTop T).length := by rw [argsTop_length]; exact hj
    obtain ⟨q', hq'⟩ : ∃ q', (argsTop T)[0]? = some q' := ⟨_, List.getElem?_eq_getElem hlen⟩
    have := argsTop_snoc_lt T s hq'
    rw [h0 (by omega)] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    have : q'.2 = from0 j c.X := Lvl.up_injective h2.symm
    rw [hq']; exact congrArg some (Prod.ext h1.symm this)
  · obtain ⟨st, q, hst, hq, hk, ht⟩ := hi i hi1 (by omega)
    have hlen : i < (argsTop T).length := by rw [argsTop_length]; exact hij
    obtain ⟨q', hq'⟩ : ∃ q', (argsTop T)[i]? = some q' := ⟨_, List.getElem?_eq_getElem hlen⟩
    have := argsTop_snoc_lt T s hq'
    rw [hq] at this
    cases this
    refine ⟨st, q', hst, hq', hk, ?_⟩
    rw [toTS_up k c (by omega) st.arg (fun g hg => by have := hW i st hst g hg; omega)] at ht
    rcases hv : toTS k c j st.arg with _ | v
    · simp [hv] at ht
    · simp only [hv, Option.map_some, Option.some.injEq] at ht
      rw [Lvl.up_injective ht]

/-- `x`'s value from `z`'s: `z/q` or `z`. -/
def xFromZ (M : Type u) [Field M] : SubKind → M → M
  | .exp q => fun z => ((q⁻¹ : ℚ) : M) * z
  | .log => fun z => z

/-- **The laws along the stored tower, route `sub`.** Step 0 by its own law; the later steps
from the source's, with `x ↦ xFromZ (val 0)`, `gen 0 ↦ φ0 X(t)`. -/
theorem lawsAlong_sub (k : SubKind) (c : ParamCert) (sts : List SrcStep) (φ0 : Lvl 0 →+* M)
    (val : ℕ → M)
    (hW : ∀ (i : ℕ) (st : SrcStep), sts[i]? = some st → ∀ g, st.arg.Mentions g → g < i)
    (h0law : ∀ s0 : Step 0, (argsTop (Tower.base.snoc s0))[0]? =
      some (k.storedKind, from0 1 c.X) → StepLaw Tower.base φ0 s0 (val 0))
    (hlaw : ∀ (i : ℕ) (st : SrcStep), 1 ≤ i → sts[i]? = some st →
      SrcLaw (xFromZ M k (val 0)) (φ0 c.Y) (fun i => if i = 0 then φ0 c.X else val i) i st) :
    ∀ {j : ℕ} (T : Tower j), SrcAtS k c sts T → LawsAlong φ0 val T
  | 0, .base, _ => trivial
  | j + 1, .snoc T s, h => by
    refine ⟨lawsAlong_sub k c sts φ0 val hW h0law hlaw T (srcAtS_prefix hW h), ?_⟩
    intro ψ hD h0 hg
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · cases T
      have hψ : ψ = φ0 := RingHom.ext fun a => h0 a
      subst hψ
      exact h0law s (h.1 (by omega))
    · obtain ⟨st, q, hst, hq, hk, ht⟩ := h.2 j hj (by omega)
      have hlast := argsTop_snoc_last T s
      rw [hq] at hlast
      have hmen : ∀ g, st.arg.Mentions g → g < j := hW j st hst
      rw [toTS_up k c hj st.arg hmen] at ht
      have hL := hlaw j st hj hst
      set θv : ℕ → M := fun i => if i = 0 then φ0 c.X else val i
      have hxv : ψ (xImg k j) = xFromZ M k (val 0) := by
        have hz : ψ (zTop j) = val 0 := by rw [map_zTop hj, hg 0 hj]
        cases k with
        | exp q => simp only [xImg, xFromZ, map_mul, map_ratCast, hz]
        | log => simp [xImg, xFromZ, hz]
      have hval : ∀ v, toTS k c j st.arg = some v →
          ψ v = st.arg.eval (xFromZ M k (val 0)) (φ0 c.Y) θv := by
        intro v hv
        have hθ1 : ∀ i, (fun i => if i = 0 then ψ (from0 j c.X) else genVal ψ i) (i + 1) =
            genVal ψ (i + 1) := fun i => by simp
        rw [toTS_eval' (θ := fun i => if i = 0 then ψ (from0 j c.X) else genVal ψ i) ψ hxv
          (h0 c.Y).symm (by simp) hθ1 hv]
        refine eval_congr (fun g hgk => ?_) st.arg hmen
        by_cases hg0 : g = 0
        · subst hg0
          show (if (0 : ℕ) = 0 then ψ (from0 j c.X) else genVal ψ 0) =
            (if (0 : ℕ) = 0 then φ0 c.X else val 0)
          simp only [↓reduceIte]; exact h0 c.X
        · simp [θv, hg0, hg g hgk]
      have hθj : θv j = val j := by simp [θv, show j ≠ 0 by omega]
      cases s with
      | log u hu =>
        simp only [Option.some.injEq] at hlast
        subst hlast
        rcases hv : toTS k c j st.arg with _ | v
        · simp [hv] at ht
        · simp only [hv, Option.map_some, Option.some.injEq] at ht
          have hvu : v = u := Lvl.up_injective ht
          subst hvu
          have hkind : st.kind = .log := hk.symm
          simp only [SrcLaw, hkind, hθj] at hL
          show (val j)′ = ψ (T.D v) / ψ v
          rw [hL, hD, hval v hv]; rfl
      | exp b =>
        simp only [Option.some.injEq] at hlast
        subst hlast
        rcases hv : toTS k c j st.arg with _ | v
        · simp [hv] at ht
        · simp only [hv, Option.map_some, Option.some.injEq] at ht
          have hvb : v = b := Lvl.up_injective ht
          subst hvb
          have hkind : st.kind = .exp := hk.symm
          simp only [SrcLaw, hkind, hθj] at hL
          refine ⟨hL.1, ?_⟩
          rw [hL.2, hD, hval v hv]

end LawsS

/-! ## K3 -/

section K3

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- A ring hom of `ℚ(u)` with `u ↦ θ₀`, for `θ₀′ ≠ 0` (through `exists_base` in `L` with the
derivation scaled by `1/θ₀′`). -/
theorem exists_ev [CharZero L] (θ0 : L) (h : θ0′ ≠ 0) :
    ∃ ev : Lvl 0 →+* L, ev (Lvl.x 0) = θ0 := by
  have : CharZero (Scaled L (θ0′)⁻¹) := charZero_of_injective_ringHom (Scaled.toS _).injective
  obtain ⟨φ, -, hφ⟩ := exists_base (Scaled.of θ0 : Scaled L (θ0′)⁻¹) (by
    apply Scaled.val_injective
    simp [Scaled.val_deriv, inv_mul_cancel₀ h])
  exact ⟨(Scaled.ringEquiv _).toRingHom.comp φ, by simp [hφ]⟩

set_option linter.unusedSectionVars false in
/-- **K3 (the G0.Sub bridge).** As K2, for ADR 0010's checks and realizations. -/
theorem sub_bridge {e : Expr} {p : XYProblem} {k : SubKind} (hp : toXY e = some p)
    (hk : p.kind = .sub k) (s : G0Stored) {c : ParamCert}
    (hc : checkParamS (p.toSub k s) c = true) (hs : checkSrcS (p.toSub k s) c = true)
    (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, θ, hradK, hy0, hlawK, hbeyond, hf, hgen1, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨hok, hm, hlenm, -, -⟩ := checkSrcS_iff.mp hs
  change k.ok = true at hok
  change 1 ≤ s.m at hm
  change p.src.steps.length = s.m at hlenm
  -- step 0's law, and `θ₀′ ≠ 0`
  have h0st := toXY_sub_step0 hp hk
  have hL0 := hlawK 0 _ h0st
  have hθ0d : (θ 0)′ ≠ 0 := by
    cases k with
    | exp q =>
      have hq : (q : L) ≠ 0 := Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
      change (θ 0) ≠ 0 ∧ (θ 0)′ = (((q : ℚ) : L) * X)′ * θ 0 at hL0
      obtain ⟨h1, h2⟩ := hL0
      rw [h2, Derivation.leibniz, hX, derivation_ratCast, smul_zero, add_zero, smul_eq_mul,
        mul_one]
      exact mul_ne_zero hq h1
    | log =>
      change X ≠ 0 ∧ (θ 0)′ = Differential.logDeriv X at hL0
      obtain ⟨h1, h2⟩ := hL0
      rw [h2, Differential.logDeriv, hX]
      exact one_div_ne_zero h1
  obtain ⟨ev, hevx⟩ := exists_ev (θ 0) hθ0d
  have hrad' : y ^ p.n = ev p.a := hradK ev (by rw [hk]; exact hevx)
  obtain ⟨g, hgX, hgY, hgt⟩ := exists_param_hom (inp := (p.toSub k s).toG0) hc ev y hrad'
  have hchain : ∀ a, (g a)′ = g (Tower.base.D a) * (g (Lvl.x 0))′ := chain_rule0 g
  have hgtd : (g (Lvl.x 0))′ ≠ 0 := by
    intro h0; apply hθ0d
    have := hchain c.X; rw [hgX, hevx, h0, mul_zero] at this; exact this
  set w := ((g (Lvl.x 0))′)⁻¹ with hw
  have hw1 : w * (g (Lvl.x 0))′ = 1 := inv_mul_cancel₀ hgtd
  let φ0 : Lvl 0 →+* Scaled L w := (Scaled.toS w).comp g
  have hφ0 : ∀ a, φ0 ((Tower.base : Tower 0).D a) = (φ0 a)′ := by
    intro a
    apply Scaled.val_injective
    change g (Tower.base.D a) = w * (g a)′
    rw [hchain a, ← mul_assoc, mul_comm w, mul_assoc, hw1, mul_one]
  -- the values: `z ↦ a0` (`q₀X` or `X`), the later generators the source's
  let a0 : L := (step0Of k).arg.eval X y θ
  have hqL : ∀ q : ℚ, k = .exp q → (q : L) ≠ 0 := by
    rintro q rfl; exact Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
  have ha0 : xFromZ L k a0 = X := by
    cases k with
    | exp q =>
      show ((q⁻¹ : ℚ) : L) * ((q : L) * X) = X
      rw [Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ (hqL q rfl), one_mul]
    | log => rfl
  let val : ℕ → Scaled L w := fun i => if i = 0 then Scaled.of a0 else Scaled.of (θ i)
  have hφX : φ0 c.X = Scaled.of (θ 0) := by simp [φ0, hgX, hevx]
  have hφY : φ0 c.Y = Scaled.of y := by simp [φ0, hgY]
  have hθv : (fun i => if i = 0 then φ0 c.X else val i) = fun i => Scaled.of (θ i) := by
    funext i; by_cases hi : i = 0
    · subst hi; simp [hφX]
    · simp [val, hi]
  have hxF : xFromZ (Scaled L w) k (val 0) = Scaled.of X := by
    rw [← ha0]
    cases k with
    | exp q =>
      show ((q⁻¹ : ℚ) : Scaled L w) * Scaled.of a0 = Scaled.of (((q⁻¹ : ℚ) : L) * a0)
      rw [← Scaled.toS_apply, ← Scaled.toS_apply, map_mul, map_ratCast]
    | log => rfl
  have hDX : g (Tower.base.D c.X) = (θ 0)′ * w := by
    have := hchain c.X; rw [hgX, hevx] at this
    rw [this, mul_assoc, mul_comm _ w, hw1, mul_one]
  have h0law : ∀ s0 : Step 0, (argsTop (Tower.base.snoc s0))[0]? =
      some (k.storedKind, from0 1 c.X) → StepLaw Tower.base φ0 s0 (val 0) := by
    intro s0 hs0
    cases s0 with
    | log u hu =>
      simp only [argsTop, List.nil_append, List.map_nil, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hs0
      obtain ⟨hk1, hu1⟩ := hs0
      have hux : u = c.X := Lvl.up_injective hu1
      subst hux
      cases k with
      | log => cases hk1
      | exp q =>
        have hθ0 := hlawK 0 _ h0st
        change (θ 0) ≠ 0 ∧ (θ 0)′ = (((q : ℚ) : L) * X)′ * θ 0 at hθ0
        have hqX : (((q : ℚ) : L) * X)′ = q := by
          rw [Derivation.leibniz, hX, derivation_ratCast, smul_zero, add_zero, smul_eq_mul, mul_one]
        show (val 0)′ = φ0 (Tower.base.D c.X) / φ0 c.X
        apply Scaled.val_injective
        simp only [val, ↓reduceIte, Scaled.val_deriv, Scaled.val_div]
        change w * (((q : ℚ) : L) * X)′ = g (Tower.base.D c.X) / g c.X
        rw [hDX, hgX, hevx, hθ0.2, hqX]
        field_simp [hθ0.1]
    | exp b =>
      simp only [argsTop, List.nil_append, List.map_nil, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hs0
      obtain ⟨hk1, hb1⟩ := hs0
      have hbx : b = c.X := Lvl.up_injective hb1
      subst hbx
      cases k with
      | exp q => cases hk1
      | log =>
        have hθ0 := hlawK 0 _ h0st
        change X ≠ 0 ∧ (θ 0)′ = Differential.logDeriv X at hθ0
        refine ⟨fun h => hθ0.1 (by have := congrArg Scaled.val h; exact this), ?_⟩
        apply Scaled.val_injective
        simp only [val, ↓reduceIte, Scaled.val_deriv, Scaled.val_mul]
        change w * X′ = g (Tower.base.D c.X) * X
        rw [hDX, hθ0.2, Differential.logDeriv, hX]
        field_simp [hθ0.1]
  have hlaws : LawsAlong φ0 val s.T := by
    refine lawsAlong_sub k c p.src.steps φ0 val (toXY_mentions hp) h0law ?_ s.T ?_
    · intro i st hi1 hst
      have hL := hlawK i st hst
      rw [hxF, hφY, hθv]
      unfold SrcLaw
      have hev : ∀ v : XYExpr, v.eval (Scaled.of X) (Scaled.of y) (fun i => Scaled.of (θ i)) =
          (Scaled.of (v.eval X y θ) : Scaled L w) := fun v => eval_map (Scaled.toS w) X y θ v
      rw [hev]
      cases hkd : st.kind with
      | log =>
        simp only [hkd] at hL
        apply Scaled.val_injective
        rw [Scaled.logDeriv_of]
        simp [Scaled.val_deriv, hL.2]
      | exp =>
        simp only [hkd] at hL
        refine ⟨fun h => hL.1 (by simpa using congrArg Scaled.val h), ?_⟩
        apply Scaled.val_injective
        simp [Scaled.val_deriv, hL.2]; ring
    · refine ⟨fun _ => (checkSrcS_step0 hs).choose_spec.2.2.2, fun i hi1 him => ?_⟩
      obtain ⟨st, hst⟩ : ∃ st, p.src.steps[i]? = some st :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlenm]; exact him)⟩
      have hlen : i < (argsTop s.T).length := by rw [argsTop_length]; exact him
      obtain ⟨q, hq⟩ : ∃ q, (argsTop s.T)[i]? = some q := ⟨_, List.getElem?_eq_getElem hlen⟩
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨hk', ht⟩ := checkSrcS_stepSucc hs i' st q hst hq
      exact ⟨st, q, hst, hq, hk', ht⟩
  obtain ⟨ψ, hψD, hψ0, hψg⟩ := embed_tower φ0 hφ0 val s.T hreg hlaws
  let ρ : Lvl s.m →+* L := (Scaled.ringEquiv w).toRingHom.comp ψ
  have hρ0 : ∀ a, ρ (from0 s.m a) = g a := by
    intro a; simp [ρ, hψ0, φ0]
  have hgv : ∀ i, genVal ρ i = (genVal ψ i).val := fun i => by
    rw [show ρ = (Scaled.ringEquiv w).toRingHom.comp ψ from rfl, genVal_comp]; rfl
  have hsrcGen : srcGen ρ ev = θ := by
    funext i
    cases i with
    | zero => exact hevx
    | succ i =>
      show genVal ρ (i + 1) = θ (i + 1)
      rw [hgv]
      by_cases hi : i + 1 < s.m
      · rw [hψg _ hi]; simp [val]
      · have h1 : genVal ψ (i + 1) = 0 := by
          have hi' : ¬ (i + 1 + 1 < s.m + 1) := by omega
          unfold genVal; simp only [hi', ↓reduceDIte]
        rw [h1, hbeyond (i + 1) (by omega)]; rfl
  have hxImg : ρ (xImg k s.m) = X := by
    have hz : ρ (zTop s.m) = a0 := by
      rw [map_zTop hm, hgv, hψg 0 (by omega)]; rfl
    rw [← ha0]
    cases k with
    | exp q => simp only [xImg, xFromZ, map_mul, map_ratCast, hz]
    | log => exact hz
  have hcoord : ρ (from0 (p.toSub k s).m (Lvl.x 0)) =
      ((p.toSub k s).coord.zipIdx.map fun q => ev q.1 * y ^ q.2).sum := by
    change ρ (from0 s.m (Lvl.x 0)) = _
    rw [hρ0, hgt]; rfl
  have hsteps : ∀ (i : ℕ) (st : SrcStep), (p.toSub k s).src.steps[i]? = some st →
      match st.kind with
      | .log => (srcGen ρ ev i)′ = Differential.logDeriv (st.arg.eval X y (srcGen ρ ev))
      | .exp => (srcGen ρ ev i)′ = (st.arg.eval X y (srcGen ρ ev))′ * srcGen ρ ev i := by
    intro i st hst
    have hL := hlawK i st hst
    rw [hsrcGen]
    cases hkd : st.kind with
    | log => simp only [hkd] at hL ⊢; exact hL.2
    | exp => simp only [hkd] at hL ⊢; exact hL.2
  have hgenR : IntermediateField.adjoin C (Set.range ρ) = ⊤ := by
    apply top_le_iff.mp
    rw [← hgen, IntermediateField.adjoin_le_iff]
    have hmem : ∀ v, ρ v ∈ IntermediateField.adjoin C (Set.range ρ) :=
      fun v => IntermediateField.subset_adjoin C _ ⟨v, rfl⟩
    have hX' : X ∈ IntermediateField.adjoin C (Set.range ρ) := hxImg ▸ hmem _
    have hy' : y ∈ IntermediateField.adjoin C (Set.range ρ) := by
      have := hmem (from0 s.m c.Y); rwa [hρ0, hgY] at this
    have hθ' : ∀ i < p.src.steps.length, θ i ∈ IntermediateField.adjoin C (Set.range ρ) := by
      intro i hi
      rw [← hsrcGen]
      cases i with
      | zero => have := hmem (from0 s.m c.X); rwa [hρ0, hgX] at this
      | succ i =>
        show genVal ρ (i + 1) ∈ _
        have hi' : i + 1 + 1 < s.m + 1 := by omega
        unfold genVal; simp only [hi', ↓reduceDIte]
        exact hmem _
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
  refine ⟨⟨ρ, ev, X, y, hX, hxImg, hrad', hcoord, hsteps, hconst, hC, hgenR⟩, ?_⟩
  show p.src.f.eval X y (srcGen ρ ev) = e.eval S X
  rw [hsrcGen]; exact hf

end K3

end Risch.Route
