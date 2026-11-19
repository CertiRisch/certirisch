import Risch.Analytic.TrigTransfer

/-!
# ADR 0041 (the analytic model, stage A4): per-expression exp/log structures on germs, the `ExprK` bridge with chosen log branches, the negative-radicand trig entries

Signed off by the lead (2026-11-18) as draft v2 (`notes/decisions/0041-analytic-a4.md`); this
file is that draft, with the v1.1 addendum and the v2 additions, ported unchanged (stage A4a).


* **D-F1** `AnG z₀`, `anSub z₀`: the analytic germs at `z₀ ∈ ℂ` (an additive subgroup of `M z₀`);
  `expAn z₀`: `Complex.exp ∘ ·` on them.
* **D-F2** `ExpDomain z₀`: an additive subgroup `A` of analytic germs on which `expAn` is injective
  (`expAn a = 1 → a = 0`); `ExpDomain.toExpLog`: its exp/log structure (`E = expAn` on `A`,
  `P = E(A)`, `Lg = E⁻¹`), all seven laws proved. ADR 0040's `cS r` is one such domain (`Ac r`);
  the per-expression structures are others.
* **D-K1** `σZ z₀ : ℚ(i) →+* M z₀` (`σC` read as constant germs); **D-K2** `cvalL L`: the complex
  reading of an `ExprK ℚ(i)` with a chosen **local log branch** `L a` for each `log a` node.
* **A4-K** `kbridge` (the `ExprK` bridge): if each chosen branch is a logarithm of its argument's
  reading near `z₀` (`exp (L a) = cvalL L a`), each inverted subterm is nonzero at `z₀`, and a
  domain `D` contains every `exp` argument's and every chosen logarithm's germ, then `e` is defined
  in `(σZ z₀, D.toExpLog)` at `X z₀`, with value the germ of `cvalL L e`.
* **A4-N** `negRad_not_elementary`: the trig route's negative-radicand entries (Rubi 4.2.7: 192,
  197, 206, 211: `(−1 − cos²x)^γ`, `γ ∈ {1/2, 3/2, −1/2, −3/2}`) at every real `r`, in the
  per-expression domain `ℤ·iX + ℤ·ℓ/2` (`ℓ = log(1 + cos² z) + iπ`; `negDom_inj`): with
  `routeTrig3`'s `notElementary` (hypothesis `hv`, `#guard`-checked), no elementary germ at `r` is an
  antiderivative of `exp(γ·(log(1 + cos² z) + iπ))`, the honest branch of `(−1 − cos² z)^γ`.* **v1.1** `exists_domain_iff`: a set of analytic germs lies in some domain iff its `ℤ`-span meets
  `2πiℤ` only in `0` (`expAn_eq_one_iff`: the kernel of `expAn`).
* **v2** (the review): **D-F3** `ExpDomain.ofClosure` (L-4); `negRad_not_elementary_branch`, the
  conclusion for every branch `ℓ + 2πik` (L-1; `IsElementaryGerm.const_mul`).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build Risch.M2I Risch.Trig Risch.Route

/-! ## D-F: exp/log structures from domains of analytic germs -/

section Family

variable (z₀ : ℂ)

/-- **D-F1.** The analytic germs at `z₀`. -/
def AnG : Set (M z₀) := {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, a = mk z₀ f hf.meromorphicAt}

/-- **D-F1.** The analytic germs as an additive subgroup. -/
def anSub : AddSubgroup (M z₀) where
  carrier := AnG z₀
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

open Classical in
/-- **D-F1.** `exp` on analytic germs (`0` off them). -/
def expAn (a : M z₀) : M z₀ :=
  if h : a ∈ AnG z₀ then
    mk z₀ (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt
  else 0

variable {z₀}

theorem expAn_mk {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    expAn z₀ (mk z₀ f hf.meromorphicAt) = mk z₀ (Complex.exp ∘ f) hf.cexp.meromorphicAt := by
  have hm : mk z₀ f hf.meromorphicAt ∈ AnG z₀ := ⟨f, hf, rfl⟩
  rw [expAn, dite_eq_left hm, mk_eq_mk]
  have := (mk_eq_mk z₀ _ _).1 hm.choose_spec.choose_spec.symm
  filter_upwards [this] with z hz
  exact congrArg Complex.exp hz

theorem expAn_add {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀) :
    expAn z₀ (a + b) = expAn z₀ a * expAn z₀ b := by
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨g, hg, rfl⟩ := hb
  rw [mk_add, expAn_mk (hf.add hg), expAn_mk hf, expAn_mk hg, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp [Complex.exp_add]

theorem expAn_ne_zero {a : M z₀} (ha : a ∈ AnG z₀) : expAn z₀ a ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := ha
  rw [expAn_mk hf]
  exact mk_ne_zero _ hf.cexp (Complex.exp_ne_zero _)

variable (z₀)

/-- **D-F2. A domain for the exponential at `z₀`:** an additive subgroup of analytic germs on
which `exp` is injective. -/
structure ExpDomain where
  A : AddSubgroup (M z₀)
  an : ∀ a ∈ A, a ∈ AnG z₀
  inj : ∀ a ∈ A, expAn z₀ a = 1 → a = 0

variable {z₀}

namespace ExpDomain

variable (D : ExpDomain z₀)

/-- `P = E(A)`. -/
def P : Set (M z₀) := {p | ∃ a ∈ D.A, expAn z₀ a = p}

open Classical in
/-- `Lg`: the logarithm in `A` (unique, `injOn`). -/
def Lg (p : M z₀) : M z₀ := if h : p ∈ D.P then h.choose else 0

theorem injOn {a b : M z₀} (ha : a ∈ D.A) (hb : b ∈ D.A) (h : expAn z₀ a = expAn z₀ b) :
    a = b := by
  have hab : a - b ∈ D.A := D.A.sub_mem ha hb
  have h1 : expAn z₀ (a - b) * expAn z₀ b = expAn z₀ b := by
    rw [← expAn_add (D.an _ hab) (D.an _ hb), sub_add_cancel, h]
  have h2 : expAn z₀ (a - b) = 1 := by
    have hne := expAn_ne_zero (D.an _ hb)
    calc expAn z₀ (a - b) = expAn z₀ (a - b) * expAn z₀ b / expAn z₀ b := by field_simp
      _ = 1 := by rw [h1, div_self hne]
  exact sub_eq_zero.mp (D.inj _ hab h2)

theorem Lg_E {a : M z₀} (ha : a ∈ D.A) : D.Lg (expAn z₀ a) = a := by
  have hp : expAn z₀ a ∈ D.P := ⟨a, ha, rfl⟩
  rw [Lg, dite_eq_left hp]
  exact D.injOn hp.choose_spec.1 ha hp.choose_spec.2

/-- **D-F2. The exp/log structure of a domain** (ADR 0008 D2's seven laws). -/
def toExpLog : ExpLog (M z₀) where
  A := D.A
  P := D.P
  E := expAn z₀
  Lg := D.Lg
  P_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact expAn_ne_zero (D.an _ ha)
  E_mem := fun a ha => ⟨a, ha, rfl⟩
  Lg_mem := by
    intro p hp
    rw [Lg, dite_eq_left hp]
    exact hp.choose_spec.1
  E_add := fun a ha b hb => expAn_add (D.an _ ha) (D.an _ hb)
  E_Lg := by
    intro p hp
    rw [Lg, dite_eq_left hp]
    exact hp.choose_spec.2
  Lg_E := fun a ha => D.Lg_E ha
  deriv_E := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := D.an _ ha
    rw [expAn_mk hf, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.cexp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-- A germ of the form `exp ∘ ℓ` with `mk ℓ ∈ A` is in `P`, with logarithm `mk ℓ`. -/
theorem Lg_mk {ℓ : ℂ → ℂ} (hℓ : AnalyticAt ℂ ℓ z₀) (hA : Risch.Analytic.mk z₀ ℓ hℓ.meromorphicAt ∈ D.A) :
    Risch.Analytic.mk z₀ (Complex.exp ∘ ℓ) hℓ.cexp.meromorphicAt ∈ D.P ∧
      D.Lg (Risch.Analytic.mk z₀ (Complex.exp ∘ ℓ) hℓ.cexp.meromorphicAt) = Risch.Analytic.mk z₀ ℓ hℓ.meromorphicAt := by
  rw [← expAn_mk hℓ]
  exact ⟨⟨_, hA, rfl⟩, D.Lg_E hA⟩

end ExpDomain

end Family

/-! ## Sanity tests of D-F (proved) -/

section FamilyTests

/-- **ADR 0040's `cS r` is a domain:** `Ac r` with `Ec_injOn`; its `E` agrees with `expAn`. -/
def cSDom (r : ℝ) : ExpDomain (r : ℂ) where
  A := Ac r
  an := by rintro _ ⟨f, hf, -, -, -, rfl⟩; exact ⟨f, hf, rfl⟩
  inj := by
    intro a ha h1
    obtain ⟨f, hf, u, hu, hfu, rfl⟩ := ha
    have h0 : (0 : M (r : ℂ)) ∈ Cset r := (Ac r).zero_mem
    apply Ec_injOn ⟨f, hf, u, hu, hfu, rfl⟩ h0
    have : (0 : M (r : ℂ)) = mk (r : ℂ) (fun _ => 0) analyticAt_const.meromorphicAt := rfl
    rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, ← expAn_mk hf, h1, this,
      Ec_mk analyticAt_const (by rw [← this]; exact h0), mk_one, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp

/-- **Negative control (the obstruction a domain must avoid):** `exp` is not injective on any
subgroup containing `2πi`. -/
theorem not_inj_twoPiI (z₀ : ℂ) (A : AddSubgroup (M z₀))
    (h : algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I) ∈ A) :
    ¬ ∀ a ∈ A, expAn z₀ a = 1 → a = 0 := by
  intro hinj
  have hm : algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I) =
      mk z₀ (fun _ => 2 * Real.pi * Complex.I) analyticAt_const.meromorphicAt := rfl
  have h1 : expAn z₀ (algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I)) = 1 := by
    rw [hm, expAn_mk analyticAt_const]
    exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp)
  have h0 := hinj _ h h1
  rw [hm] at h0
  have := mk_ne_zero z₀ (f := fun _ => 2 * Real.pi * Complex.I) analyticAt_const
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  exact this h0

end FamilyTests

/-! ## D-K: the complex reading with chosen log branches -/

section Branches

/-- **D-K1.** Constants of `ℚ(i)` as constant germs at `z₀`. -/
def σZ (z₀ : ℂ) : QI →+* M z₀ := (algebraMap ℂ (M z₀)).comp σC

/-- **D-K2. The complex reading of an `ExprK ℚ(i)` with chosen log branches:** `L a` is the
branch read at the node `log a` (any function; `kbridge` asks it to be a logarithm of `a`'s
reading near `z₀`). `cval` is the principal choice. -/
def cvalL (L : ExprK QI → ℂ → ℂ) : ExprK QI → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => σC c
  | .add a b => fun z => cvalL L a z + cvalL L b z
  | .mul a b => fun z => cvalL L a z * cvalL L b z
  | .neg a => fun z => -cvalL L a z
  | .inv a => fun z => (cvalL L a z)⁻¹
  | .zpow a k => fun z => cvalL L a z ^ k
  | .exp a => fun z => Complex.exp (cvalL L a z)
  | .log a => L a

theorem σZ_const (z₀ : ℂ) (c : QI) : (σZ z₀ c)′ = 0 := const_deriv z₀ _

/-- What `kbridge` proves of a subterm. -/
def GoodL (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (s : ExprK QI) : Prop :=
  s.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L s) z₀,
    s.eval (σZ z₀) D.toExpLog (X z₀) = mk z₀ (cvalL L s) hF.meromorphicAt

theorem mk_zpowC {z₀ : ℂ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z₀) (k : ℤ) (hk : 0 ≤ k ∨ F z₀ ≠ 0) :
    ∃ hFk : AnalyticAt ℂ (fun z => F z ^ k) z₀,
      mk z₀ F hF.meromorphicAt ^ k = mk z₀ (fun z => F z ^ k) hFk.meromorphicAt := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · refine ⟨by simpa using hF.fun_pow n, ?_⟩
    rw [zpow_natCast, mk_pow, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨by simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀), ?_⟩
      simp only [Int.natCast_zero, neg_zero, zpow_zero]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp)
    · have h0 : F z₀ ≠ 0 := hk.resolve_left (by omega)
      have hp : AnalyticAt ℂ (fun z => F z ^ n) z₀ := hF.fun_pow n
      have hp0 : F z₀ ^ n ≠ 0 := pow_ne_zero n h0
      refine ⟨by simpa [zpow_neg, zpow_natCast] using hp.fun_inv hp0, ?_⟩
      rw [zpow_neg, zpow_natCast, mk_pow]
      rw [show mk z₀ (F ^ n) (hF.meromorphicAt.pow n) =
        mk z₀ (fun z => F z ^ n) hp.meromorphicAt from rfl, mk_inv _ hp hp0]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [zpow_neg, zpow_natCast])

/-- **A4-K (the `ExprK` bridge).** With log branches `L` that are logarithms of their arguments'
readings near `z₀`, inverted subterms nonzero at `z₀`, and a domain `D` containing the germ of every
`exp` argument's reading and of every chosen logarithm, `e` is defined in `(σZ z₀, D.toExpLog)` at
`X z₀`, and its value is the germ of `cvalL L e`. Any `e`, any `z₀ ∈ ℂ`, any branches. -/
theorem kbridge (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK QI)
    (hL : ∀ a, ExprK.log a ∈ e.subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
      e.eval (σZ z₀) D.toExpLog (X z₀) = mk z₀ (cvalL L e) hF.meromorphicAt := by
  suffices H : ∀ s, s ∈ e.subterms → GoodL z₀ L D s from H e (selfK e)
  intro s
  induction s with
  | x => intro _; exact ⟨trivial, analyticAt_id, rfl⟩
  | cst c => intro _; exact ⟨trivial, analyticAt_const, rfl⟩
  | add a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subK_trans (subK_add_left (selfK a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subK_trans (subK_add_right (selfK b)) hs)
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [ExprK.eval, ea, eb, mk_add]; rfl⟩
  | mul a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subK_trans (subK_mul_left (selfK a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subK_trans (subK_mul_right (selfK b)) hs)
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [ExprK.eval, ea, eb, mk_mul]; rfl⟩
  | neg a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .neg) rfl (selfK a)) hs)
    exact ⟨da, ha.neg, by simp only [ExprK.eval, ea, mk_neg]; rfl⟩
  | inv a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .inv) rfl (selfK a)) hs)
    have h0 : cvalL L a z₀ ≠ 0 := hnz a (List.mem_filterMap.2 ⟨.inv a, hs, rfl⟩)
    refine ⟨⟨da, ?_⟩, ha.inv h0, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha h0
    · simp only [ExprK.eval, ea]; exact mk_inv _ ha h0
  | zpow a k ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := (.zpow · k)) rfl (selfK a)) hs)
    have hk : 0 ≤ k ∨ cvalL L a z₀ ≠ 0 := by
      by_cases hk : k < 0
      · exact .inr (hnz a (List.mem_filterMap.2 ⟨.zpow a k, hs, by simp [hk]⟩))
      · exact .inl (by omega)
    obtain ⟨hFk, ek⟩ := mk_zpowC ha k hk
    refine ⟨⟨da, fun hk' => ?_⟩, hFk, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha (hk.resolve_left (by omega))
    · simp only [ExprK.eval, ea]; exact ek
  | exp a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .exp) rfl (selfK a)) hs)
    have hmem := hexp a hs ha
    refine ⟨⟨da, ?_⟩, ha.cexp, ?_⟩
    · show a.eval (σZ z₀) D.toExpLog (X z₀) ∈ D.A
      rw [ea]; exact hmem
    · show expAn z₀ (a.eval (σZ z₀) D.toExpLog (X z₀)) = _
      rw [ea, expAn_mk ha]; rfl
  | log a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .log) rfl (selfK a)) hs)
    obtain ⟨hLa, hEL⟩ := hL a hs
    have hmem := hlogA a hs hLa
    obtain ⟨hP, hLg⟩ := D.Lg_mk hLa hmem
    have heq : mk z₀ (Complex.exp ∘ L a) hLa.cexp.meromorphicAt =
        mk z₀ (cvalL L a) ha.meromorphicAt :=
      (mk_eq_mk _ _ _).2 (by filter_upwards [nhdsWithin_le_nhds hEL] with z hz; exact hz)
    refine ⟨⟨da, ?_⟩, hLa, ?_⟩
    · show a.eval (σZ z₀) D.toExpLog (X z₀) ∈ D.P
      rw [ea, ← heq]; exact hP
    · show D.Lg (a.eval (σZ z₀) D.toExpLog (X z₀)) = _
      rw [ea, ← heq, hLg]; rfl

end Branches

/-! ## A4-N: the trig route's negative-radicand entries -/

section NegRad

/-- `ℓ = log(1 + cos² z) + iπ`, a logarithm of `−1 − cos² z` (analytic at every real point). -/
def ellNeg (z : ℂ) : ℂ := Complex.log (1 + Complex.cos z ^ 2) + Real.pi * Complex.I

theorem one_add_cos_sq_slit (r : ℝ) : (1 + Complex.cos (r : ℂ) ^ 2) ∈ Complex.slitPlane := by
  have : (1 + Complex.cos (r : ℂ) ^ 2) = ((1 + Real.cos r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact Complex.ofReal_mem_slitPlane.2 (by positivity)

theorem ellNeg_analytic (r : ℝ) : AnalyticAt ℂ ellNeg r :=
  ((analyticAt_const.add (Complex.analyticAt_cos.pow 2)).clog (one_add_cos_sq_slit r)).add
    analyticAt_const

theorem halfEll_analytic (r : ℝ) : AnalyticAt ℂ (fun z => ellNeg z / 2) r :=
  (ellNeg_analytic r).div_const

theorem iX_analytic (z₀ : ℂ) : AnalyticAt ℂ (fun z => Complex.I * z) z₀ :=
  analyticAt_const.mul analyticAt_id

/-- **The per-expression domain** `ℤ·iX + ℤ·ℓ/2` at a real point. -/
def negGens (r : ℝ) : Set (M (r : ℂ)) :=
  {mk (r : ℂ) _ (iX_analytic r).meromorphicAt, mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt}

/-- `cos²` is not constant near any real point (identity theorem on `ℝ`). -/
theorem cos_sq_not_const (r : ℝ) : ¬ ∀ᶠ t : ℝ in 𝓝 r, Real.cos t ^ 2 = Real.cos r ^ 2 := by
  intro h
  have han : AnalyticOnNhd ℝ (fun t => Real.cos t ^ 2) Set.univ :=
    fun t _ => (Real.analyticOnNhd_cos t (Set.mem_univ t)).pow 2
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (Set.mem_univ r) h
  have h0 := heq (Set.mem_univ 0)
  have h1 := heq (Set.mem_univ (Real.pi / 2))
  simp at h0 h1
  rw [← h1] at h0
  norm_num at h0

/-- **`exp` is injective on `ℤ·iX + ℤ·ℓ/2`** at every real point: a constant
`m·it + n·ℓ(t)/2` has imaginary part `m·t + nπ/2` (so `m = 0`) and real part
`n·log(1 + cos² t)/2` (so `n = 0`, `cos²` not being constant). -/
theorem negDom_inj (r : ℝ) :
    ∀ a ∈ AddSubgroup.closure (negGens r), expAn (r : ℂ) a = 1 → a = 0 := by
  intro a ha h1
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 ha
  -- the representative `k = m·(I z) + n·(ℓ z / 2)`
  set k : ℂ → ℂ := fun z => (m : ℂ) * (Complex.I * z) + (n : ℂ) * (ellNeg z / 2) with hkdef
  have hk : AnalyticAt ℂ k r :=
    (analyticAt_const.mul (iX_analytic r)).add (analyticAt_const.mul (halfEll_analytic r))
  have hak : m • mk (r : ℂ) _ (iX_analytic r).meromorphicAt +
      n • mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt = mk (r : ℂ) k hk.meromorphicAt := by
    rw [zsmul_eq_mul, zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ))),
      ← map_intCast (algebraMap ℂ (M (r : ℂ)))]
    rfl
  rw [hak] at h1 ⊢
  rw [expAn_mk hk, mk_one, mk_eq_mk] at h1
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = Complex.exp (k r) := by
    have hr1 : Complex.exp (k r) = 1 :=
      eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const h1
    filter_upwards [h1] with z hz
    rw [hr1]; exact hz
  have hconst := const_of_exp_const hk hexp
  have hreal : ∀ᶠ t : ℝ in 𝓝 r, k t = k r := real_near (P := fun z => k z = k r) hconst rfl
  -- real and imaginary parts at real points
  have hlog : ∀ t : ℝ, Complex.log (1 + Complex.cos (t : ℂ) ^ 2) =
      ((Real.log (1 + Real.cos t ^ 2) : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  have hkt : ∀ t : ℝ, k t = ((n * Real.log (1 + Real.cos t ^ 2) / 2 : ℝ) : ℂ) +
      ((m * t + n * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    intro t
    simp only [hkdef, ellNeg, hlog]
    push_cast; ring
  have him : ∀ᶠ t : ℝ in 𝓝 r, (m : ℝ) * t = m * r := by
    filter_upwards [hreal] with t ht
    have := congrArg Complex.im ht
    rw [hkt, hkt] at this
    simp at this
    rcases this with h | h <;> simp [h]
  have hm : m = 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 him
    have h := hball (y := r + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have : (m : ℝ) * (ε / 2) = 0 := by linarith
    have hm0 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    exact_mod_cast hm0
  have hn : n = 0 := by
    by_contra hn
    apply cos_sq_not_const r
    filter_upwards [hreal] with t ht
    have := congrArg Complex.re ht
    rw [hkt, hkt] at this
    simp at this
    have hlog' : Real.log (1 + Real.cos t ^ 2) = Real.log (1 + Real.cos r ^ 2) :=
      this.resolve_right hn
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) hlog'
    linarith
  have hk0 : k = fun _ => 0 := by
    funext z; simp [hkdef, hm, hn]
  have : mk (r : ℂ) k hk.meromorphicAt = 0 :=
    (mk_eq_mk _ _ (MeromorphicAt.const 0 _)).2 (Eventually.of_forall fun z => by simp [hk0])
  exact this

/-- **The per-expression domain** for the negative-radicand entries. -/
def negDom (r : ℝ) : ExpDomain (r : ℂ) where
  A := AddSubgroup.closure (negGens r)
  an := fun a ha => (AddSubgroup.closure_le (anSub (r : ℂ))).2
    (by rintro _ (rfl | rfl) <;> exact ⟨_, by first | exact iX_analytic r | exact halfEll_analytic r, rfl⟩) ha
  inj := negDom_inj r

/-- `(−1 − cos²x)^γ` as ADR 0024's corpus writes it (192: `γ = 1/2`, 197: `3/2`, 206: `−1/2`,
211: `−3/2`). -/
def eNeg (γ : ℚ) : ExprK QI :=
  .exp (.mul (.cst ((γ : ℚ) : QI)) (.log (.add (.cst ((-1 : ℚ) : QI))
    (.neg (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2)))))

/-- The branch read at its one `log` node. -/
def LNeg : ExprK QI → ℂ → ℂ := fun _ => ellNeg

/-- Its honest function: `exp(γ·(log(1 + cos² z) + iπ))`, a branch of `(−1 − cos² z)^γ`. -/
def negF (γ : ℚ) (z : ℂ) : ℂ := Complex.exp ((γ : ℂ) * ellNeg z)

/-- **A4-N, definedness and value.** For `γ ∈ ½ℤ`, `eNeg γ` is defined in the per-expression
structure at every real `r`, with value the germ of `negF γ` (`kbridge`). -/
theorem eNeg_defined_eval (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (r : ℝ) :
    (eNeg γ).Defined (σZ r) (negDom r).toExpLog (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (negF γ) r,
      (eNeg γ).eval (σZ r) (negDom r).toExpLog (X (r : ℂ)) = mk (r : ℂ) (negF γ) hF.meromorphicAt := by
  obtain ⟨k, hk⟩ := hγ
  set Aneg : ExprK QI := .add (.cst ((-1 : ℚ) : QI))
    (.neg (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2)) with hAneg
  have hcvA : ∀ z, cvalL LNeg Aneg z = -1 - Complex.cos z ^ 2 := by
    intro z
    simp only [hAneg, cvalL]
    rw [cos_σC z 2 rfl, map_ratCast]
    push_cast; simp; ring
  have g1mem : mk (r : ℂ) _ (iX_analytic r).meromorphicAt ∈ (negDom r).A :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have g2mem : mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt ∈ (negDom r).A :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  -- the only `log` node is `log Aneg`
  have hlogs : ∀ a, ExprK.log a ∈ (eNeg γ).subterms → a = Aneg := by
    intro a ha
    rw [ExprK.mem_subterms] at ha
    have key : ∀ s ∈ (eNeg γ).allSub, ∀ b, s = ExprK.log b → b = Aneg := by
      simp [eNeg, hAneg, ExprK.allSub]
    exact key _ ha a rfl
  have hexps : ∀ a, ExprK.exp a ∈ (eNeg γ).subterms →
      a = .mul (.cst ι) .x ∨ a = .neg (.mul (.cst ι) .x) ∨ a = .mul (.cst ((γ : ℚ) : QI)) (.log Aneg) := by
    intro a ha
    rw [ExprK.mem_subterms] at ha
    have key : ∀ s ∈ (eNeg γ).allSub, ∀ b, s = ExprK.exp b →
        b = .mul (.cst ι) .x ∨ b = .neg (.mul (.cst ι) .x) ∨
          b = .mul (.cst ((γ : ℚ) : QI)) (.log Aneg) := by
      simp [eNeg, hAneg, ExprK.allSub]
    exact key _ ha a rfl
  have hne : ∀ᶠ z in 𝓝 (r : ℂ), 1 + Complex.cos z ^ 2 ≠ 0 :=
    (analyticAt_const.add (Complex.analyticAt_cos.pow 2)).continuousAt.eventually_ne
      (Complex.slitPlane_ne_zero (one_add_cos_sq_slit r))
  have hKB := kbridge (r : ℂ) LNeg (negDom r) (eNeg γ)
    (fun a ha => by
      rw [hlogs a ha]
      refine ⟨ellNeg_analytic r, ?_⟩
      filter_upwards [hne] with z hz
      rw [hcvA, LNeg, ellNeg, Complex.exp_add, Complex.exp_log hz, Complex.exp_pi_mul_I]
      ring)
    (fun a ha => by
      rw [ExprK.conditions, List.mem_filterMap] at ha
      obtain ⟨s, hs, hf⟩ := ha
      rw [ExprK.mem_subterms] at hs
      revert s
      simp only [eNeg, ExprK.allSub]
      simp
      rintro rfl
      simp [cvalL])
    (fun a ha h => by
      rcases hexps a ha with rfl | rfl | rfl
      · convert g1mem using 1
        exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [cvalL, σC_ι])
      · have := (negDom r).A.neg_mem g1mem
        convert this using 1
        rw [mk_neg]
        exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [cvalL, σC_ι])
      · have := (negDom r).A.zsmul_mem g2mem k
        convert this using 1
        rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ)))]
        refine (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => ?_)
        have hk' : ((γ : ℚ) : ℂ) = (k : ℂ) / 2 := by
          have : ((2 * γ : ℚ) : ℂ) = ((k : ℚ) : ℂ) := by rw [hk]
          push_cast at this; linear_combination this / 2
        simp only [cvalL, LNeg, map_ratCast, hk']
        show (k : ℂ) / 2 * ellNeg z = (k : ℂ) * (ellNeg z / 2)
        ring)
    (fun a ha h => by
      rw [hlogs a ha] at h ⊢
      have := (negDom r).A.zsmul_mem g2mem 2
      convert this using 1
      rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ)))]
      refine (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => ?_)
      show ellNeg z = ((2 : ℤ) : ℂ) * (ellNeg z / 2)
      push_cast; ring)
  obtain ⟨hdef, hF, hev⟩ := hKB
  have hcv : cvalL LNeg (eNeg γ) = negF γ := by
    funext z
    simp only [eNeg, cvalL, LNeg, negF, map_ratCast]
  refine ⟨hdef, hcv ▸ hF, hev.trans ((mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by rw [hcv]))⟩

/-- **A4-N.** If `routeTrig3` answers `notElementary` on `(−1 − cos²x)^γ` (`γ ∈ ½ℤ`; the corpus
entries 192, 197, 206, 211 are `#guard`-checked), then at **every** real `r` no elementary germ is an
antiderivative of `exp(γ·(log(1 + cos² z) + iπ))`. -/
theorem negRad_not_elementary (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (pr : Producers)
    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) :
    ∃ hF : AnalyticAt ℂ (negF γ) r, ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) (negF γ) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := eNeg_defined_eval γ hγ r
  refine ⟨hF, ?_⟩
  rw [← hev]
  exact routeTrig3_notElementary_germ pr pr2 _ hv r (σZ r) (σZ_const r) _ hdef

end NegRad

/-! ## Addendum v1.1 (after the review started): when a domain exists (lead's D2 answer) -/

section DomainExists

variable (z₀ : ℂ)

/-- An analytic `k` whose exponential is constant on a punctured neighbourhood of `z₀` is constant
there (`const_of_exp_const` at any complex point). -/
theorem const_of_exp_const' {k : ℂ → ℂ} (hk : AnalyticAt ℂ k z₀)
    (hexp : ∀ᶠ z in 𝓝[≠] z₀, Complex.exp (k z) = Complex.exp (k z₀)) :
    ∀ᶠ z in 𝓝[≠] z₀, k z = k z₀ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : Tendsto (fun z => k z - k z₀) (𝓝 z₀) (𝓝 0) := by
    simpa using hk.continuousAt.tendsto.sub_const (k z₀)
  have hnear : ∀ᶠ z in 𝓝 z₀, ‖k z - k z₀‖ < 2 * Real.pi := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hpi)] with z hz
    simpa using hz
  filter_upwards [hexp, nhdsWithin_le_nhds hnear] with z hz hn
  have : Complex.exp (k z - k z₀) = 1 := by
    rw [Complex.exp_sub, hz, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.mp this
  rw [hn'] at hn
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this] at hn
    nlinarith
  rw [hn0] at hn'
  simpa [sub_eq_zero] using hn'

/-- **The kernel of `expAn`:** an analytic germ has exponential `1` iff it is a constant in
`2πiℤ`. -/
theorem expAn_eq_one_iff {a : M z₀} (ha : a ∈ AnG z₀) :
    expAn z₀ a = 1 ↔ ∃ n : ℤ, a = algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hc : ∀ c : ℂ, algebraMap ℂ (M z₀) c = mk z₀ (fun _ => c) analyticAt_const.meromorphicAt :=
    fun _ => rfl
  rw [expAn_mk hf, mk_one, mk_eq_mk]
  constructor
  · intro h1
    have hr1 : Complex.exp (f z₀) = 1 :=
      eq_of_punctured z₀ hf.cexp.continuousAt continuousAt_const h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
    refine ⟨n, ?_⟩
    rw [hc, mk_eq_mk, ← hn]
    apply const_of_exp_const' z₀ hf
    filter_upwards [h1] with z hz
    rw [hr1]; exact hz
  · rintro ⟨n, hn⟩
    rw [hc, mk_eq_mk] at hn
    filter_upwards [hn] with z hz
    simp only [Function.comp, hz]
    exact Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩

/-- **When a domain exists (D2, the lead's condition).** For a set `S` of analytic germs (the
germs `kbridge`'s `hexp`/`hlogA` must place in `D.A`), some `ExpDomain` contains `S` iff the
`ℤ`-span of `S` meets `2πiℤ` (as constant germs) only in `0`; the span itself is then the least
such domain. -/
theorem exists_domain_iff (S : Set (M z₀)) (hS : S ⊆ AnG z₀) :
    (∃ D : ExpDomain z₀, S ⊆ D.A) ↔
      ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈ AddSubgroup.closure S →
        n = 0 := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hzero : ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) = 0 → n = 0 := by
    intro n h
    rw [map_eq_zero_iff _ (algebraMap ℂ (M z₀)).injective] at h
    exact_mod_cast (mul_eq_zero.1 h).resolve_right hpi
  have hcl : AddSubgroup.closure S ≤ anSub z₀ := (AddSubgroup.closure_le _).2 hS
  constructor
  · rintro ⟨D, hD⟩ n hn
    apply hzero
    have hA := (AddSubgroup.closure_le D.A).2 hD hn
    apply D.inj _ hA
    exact (expAn_eq_one_iff z₀ (D.an _ hA)).2 ⟨n, rfl⟩
  · intro h
    refine ⟨⟨AddSubgroup.closure S, fun a ha => hcl ha, fun a ha h1 => ?_⟩,
      AddSubgroup.subset_closure⟩
    obtain ⟨n, rfl⟩ := (expAn_eq_one_iff z₀ (hcl ha)).1 h1
    rw [h n ha]; simp

end DomainExists

/-! ## v2 (the review of `08318b0b`): `ExpDomain.ofClosure` (L-4), every branch (L-1) -/

section ReviewV2

/-- **D-F3 (review L-4, adopted).** The domain generated by a set `S` of analytic germs whose
`ℤ`-span meets `2πiℤ` (as constant germs) only in `0` (`exists_domain_iff`: exactly the sets that
lie in some domain). -/
def ExpDomain.ofClosure (z₀ : ℂ) (S : Set (M z₀)) (hS : S ⊆ AnG z₀)
    (h : ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure S → n = 0) : ExpDomain z₀ where
  A := AddSubgroup.closure S
  an := fun _ ha => (AddSubgroup.closure_le (anSub z₀)).2 hS ha
  inj := fun a ha h1 => by
    obtain ⟨n, rfl⟩ := (expAn_eq_one_iff z₀ ((AddSubgroup.closure_le (anSub z₀)).2 hS ha)).1 h1
    rw [h n ha]; simp

theorem ExpDomain.ofClosure_A (z₀ : ℂ) (S : Set (M z₀)) (hS) (h) :
    (ExpDomain.ofClosure z₀ S hS h).A = AddSubgroup.closure S := rfl

/-- **The instances' argument (L-4):** a span with no nonzero constant germ meets the condition. -/
theorem ofClosure_cond_of_const (z₀ : ℂ) (S : Set (M z₀))
    (h : ∀ c : ℂ, algebraMap ℂ (M z₀) c ∈ AddSubgroup.closure S → c = 0) :
    ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure S → n = 0 := by
  intro n hn
  have := h _ hn
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast (mul_eq_zero.1 this).resolve_right hpi

/-- Elementary germs are closed under multiplication by a constant. -/
theorem IsElementaryGerm.const_mul {z₀ : ℂ} {g : M z₀} (hg : IsElementaryGerm z₀ g) (c : ℂ) :
    IsElementaryGerm z₀ (algebraMap ℂ (M z₀) c * g) := by
  obtain ⟨n, t, ht, hmem⟩ := hg
  refine ⟨n, t, ht, mul_mem ?_ hmem⟩
  exact (IntermediateField.adjoin (ratZ z₀) (Set.range t)).algebraMap_mem
    (⟨algebraMap ℂ (M z₀) c, (ratZ z₀).algebraMap_mem c⟩ : ratZ z₀)

/-- **Every branch (review L-1(b)).** Every branch `ℓ + 2πik` of `log(−1 − cos²)` near a real `r`
gives the same conclusion as `negRad_not_elementary`: its power is `exp(2πikγ)·negF γ`, a nonzero
constant multiple, and elementary germs are closed under constant multiples. So the honest
reading does not depend on the branch (`k = −1` is the other sign `log(1 + cos²) − iπ`, the
review's X4). -/
theorem negRad_not_elementary_branch (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (pr : Producers)
    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) (k : ℤ) :
    ∃ hF : AnalyticAt ℂ (fun z => Complex.exp ((γ : ℂ) *
        (ellNeg z + 2 * Real.pi * Complex.I * k))) r,
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) _ hF.meromorphicAt := by
  obtain ⟨hF0, hno⟩ := negRad_not_elementary γ hγ pr pr2 hv r
  set c : ℂ := Complex.exp ((γ : ℂ) * (2 * Real.pi * Complex.I * k)) with hc
  have hfun : (fun z => Complex.exp ((γ : ℂ) * (ellNeg z + 2 * Real.pi * Complex.I * k))) =
      fun z => c * negF γ z := by
    funext z; rw [hc, negF, ← Complex.exp_add]; ring_nf
  have hF : AnalyticAt ℂ (fun z => Complex.exp ((γ : ℂ) *
      (ellNeg z + 2 * Real.pi * Complex.I * k))) r := by
    rw [hfun]; exact analyticAt_const.mul hF0
  refine ⟨hF, ?_⟩
  rintro ⟨g, hg, hg'⟩
  apply hno
  refine ⟨algebraMap ℂ (M (r : ℂ)) c⁻¹ * g, hg.const_mul _, ?_⟩
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  rw [Derivation.leibniz, const_deriv, smul_zero, add_zero, smul_eq_mul, hg']
  have hm : mk (r : ℂ) _ hF.meromorphicAt =
      algebraMap ℂ (M (r : ℂ)) c * mk (r : ℂ) (negF γ) hF0.meromorphicAt := by
    show _ = mk (r : ℂ) (fun _ => c) analyticAt_const.meromorphicAt * _
    rw [mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => congrFun hfun z
  rw [hm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]

end ReviewV2

end Risch.Analytic
