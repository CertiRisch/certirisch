import Risch.Trig.Scale

/-!
# Trig descent: the model on the values field (ADR 0022, stage S3 helpers; review L-3 (a), (b))

For an `ExpLog` structure `S` on any differential field `N` and an `Expr` `e` defined at `X`
(`X′ = 1`, constants `C`), the **values field** `F = C(X, values of e's subterms)` is `D`-stable
(`valField_stable`). With the restricted derivation (a local `letI`, `restrictDifferential`) and
the **restricted structure** `restrictExpLog` (`A_F = {a ∈ A ∩ F : E a ∈ F}`,
`P_F = {p ∈ P ∩ F : Lg p ∈ F}`; a definition, not an instance), `F` satisfies all of ADR 0008's
end-to-end hypotheses for `e`, `hgen` included (`valField_model`). No global `Differential`
instance is introduced.
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

section Model

variable {N : Type u} [Field N] [Differential N] {C : Type u} [Field C] [Algebra C N]

variable (C) in
/-- The values field `C(X, values of e's subterms)`. -/
def valField (S : ExpLog N) (X : N) (e : Expr) : IntermediateField C N :=
  IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X})

lemma mem_valField_X (S : ExpLog N) (X : N) (e : Expr) : X ∈ valField C S X e :=
  IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)

lemma mem_valField_sub (S : ExpLog N) (X : N) {e s : Expr} (hs : s ∈ e.subterms) :
    s.eval S X ∈ valField C S X e :=
  IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)

lemma sub_add_left {s a b : Expr} (h : s ∈ a.subterms) : s ∈ (Expr.add a b).subterms :=
  Expr.mem_subterms_add.mpr (Or.inr (Or.inl h))
lemma sub_add_right {s a b : Expr} (h : s ∈ b.subterms) : s ∈ (Expr.add a b).subterms :=
  Expr.mem_subterms_add.mpr (Or.inr (Or.inr h))
lemma sub_mul_left {s a b : Expr} (h : s ∈ a.subterms) : s ∈ (Expr.mul a b).subterms :=
  Expr.mem_subterms_mul.mpr (Or.inr (Or.inl h))
lemma sub_mul_right {s a b : Expr} (h : s ∈ b.subterms) : s ∈ (Expr.mul a b).subterms :=
  Expr.mem_subterms_mul.mpr (Or.inr (Or.inr h))
lemma sub_unary {s a : Expr} {f : Expr → Expr} (hf : (f a).allSub = a.allSub ++ [f a])
    (h : s ∈ a.subterms) : s ∈ (f a).subterms :=
  (Expr.mem_subterms_unary hf).mpr (Or.inr h)
lemma self_mem_subterms (e : Expr) : e ∈ e.subterms :=
  Expr.mem_subterms.mpr (Expr.mem_allSub_self e)

/-- Transitivity of subterms. -/
lemma subterms_trans {s a e : Expr} (hs : s ∈ a.subterms) (ha : a ∈ e.subterms) :
    s ∈ e.subterms := by
  rw [Expr.mem_subterms] at *
  exact Expr.allSub_trans hs ha

/-- **L-3 (a).** The values field is `D`-stable. -/
theorem valField_stable (hconst : ∀ c : C, (algebraMap C N c)′ = 0) (S : ExpLog N) (X : N)
    (hX : X′ = 1) (e : Expr) (hdef : e.Defined S X) :
    ∀ z ∈ valField C S X e, z′ ∈ valField C S X e := by
  set F := valField C S X e with hFdef
  let G : IntermediateField C N :=
    { carrier := {x | x ∈ F ∧ x′ ∈ F}
      mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha hb') (mul_mem hb ha')⟩
      add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        rw [Derivation.map_add]
        exact add_mem ha' hb'⟩
      algebraMap_mem' := fun a => ⟨IntermediateField.algebraMap_mem _ a, by
        rw [hconst]; exact F.zero_mem⟩
      inv_mem' := fun x ⟨hx, hx'⟩ => ⟨inv_mem hx, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) hx'⟩ }
  have hloc := (Expr.defined_iff S X e).mp hdef
  have hval : ∀ s : Expr, s ∈ e.subterms → s.eval S X ∈ G := by
    intro s
    induction s with
    | x =>
      intro _
      refine ⟨mem_valField_X S X e, ?_⟩
      change X′ ∈ F
      rw [hX]; exact F.one_mem
    | rat q => intro _; exact SubfieldClass.ratCast_mem G q
    | add a b iha ihb =>
      intro hs
      exact G.add_mem (iha (subterms_trans (sub_add_left (self_mem_subterms a)) hs))
        (ihb (subterms_trans (sub_add_right (self_mem_subterms b)) hs))
    | mul a b iha ihb =>
      intro hs
      exact G.mul_mem (iha (subterms_trans (sub_mul_left (self_mem_subterms a)) hs))
        (ihb (subterms_trans (sub_mul_right (self_mem_subterms b)) hs))
    | neg a ih =>
      intro hs
      exact G.neg_mem (ih (subterms_trans (sub_unary (f := .neg) rfl (self_mem_subterms a)) hs))
    | inv a ih =>
      intro hs
      exact G.inv_mem (ih (subterms_trans (sub_unary (f := .inv) rfl (self_mem_subterms a)) hs))
    | zpow a k ih =>
      intro hs
      exact zpow_mem (ih (subterms_trans (sub_unary (f := (.zpow · k)) rfl
        (self_mem_subterms a)) hs)) k
    | exp a ih =>
      intro hs
      have ha := ih (subterms_trans (sub_unary (f := .exp) rfl (self_mem_subterms a)) hs)
      have hA : a.eval S X ∈ S.A := hloc _ hs
      refine ⟨mem_valField_sub S X hs, ?_⟩
      change (S.E (a.eval S X))′ ∈ F
      rw [S.deriv_E _ hA]
      exact F.mul_mem ha.2 (mem_valField_sub S X hs)
    | log a ih =>
      intro hs
      have ha := ih (subterms_trans (sub_unary (f := .log) rfl (self_mem_subterms a)) hs)
      have hP : a.eval S X ∈ S.P := hloc _ hs
      refine ⟨mem_valField_sub S X hs, ?_⟩
      change (S.Lg (a.eval S X))′ ∈ F
      rw [S.deriv_Lg hP]
      exact F.div_mem ha.2 ha.1
  have hle : F ≤ G := IntermediateField.adjoin_le_iff.mpr (by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · rw [hz]; exact ⟨mem_valField_X S X e, by rw [hX]; exact F.one_mem⟩
    · exact hval s hs)
  exact fun z hz => (hle hz).2

open Classical in
/-- **L-3 (b). The restricted structure** on a `D`-stable intermediate field `F`:
`A_F = {a ∈ A ∩ F : E a ∈ F}`, `P_F = {p ∈ P ∩ F : Lg p ∈ F}`, `E` and `Lg` restricted. A
definition (the derivation of `F` is the restricted one, passed explicitly), not an instance. -/
noncomputable def restrictExpLog (S : ExpLog N) (F : IntermediateField C N)
    (hF : ∀ z ∈ F, z′ ∈ F) : @ExpLog F _ (restrictDifferential F hF) :=
  letI := restrictDifferential F hF
  have hneg : ∀ a ∈ S.A, S.E (-a) = (S.E a)⁻¹ := fun a ha =>
    eq_inv_of_mul_eq_one_left (S.E_neg_mul ha)
  { A :=
      { carrier := {a | (a : N) ∈ S.A ∧ S.E a ∈ F}
        add_mem' := fun {a b} ha hb => ⟨S.A.add_mem ha.1 hb.1, by
          change S.E ((a : N) + b) ∈ F
          rw [S.E_add _ ha.1 _ hb.1]; exact F.mul_mem ha.2 hb.2⟩
        zero_mem' := ⟨S.A.zero_mem, by
          change S.E 0 ∈ F
          rw [S.E_zero]; exact F.one_mem⟩
        neg_mem' := fun {a} ha => ⟨S.A.neg_mem ha.1, by
          change S.E (-(a : N)) ∈ F
          rw [hneg _ ha.1]; exact F.inv_mem ha.2⟩ }
    P := {p | (p : N) ∈ S.P ∧ S.Lg p ∈ F}
    E := fun a => if h : S.E a ∈ F then ⟨S.E a, h⟩ else 0
    Lg := fun p => if h : S.Lg p ∈ F then ⟨S.Lg p, h⟩ else 0
    P_ne_zero := fun p hp h0 => S.P_ne_zero _ hp.1 (by rw [h0]; rfl)
    E_mem := fun a ha => by
      simp only [ha.2, ↓reduceDIte]
      exact ⟨S.E_mem _ ha.1, by rw [S.Lg_E _ ha.1]; exact a.2⟩
    Lg_mem := fun p hp => by
      simp only [hp.2, ↓reduceDIte]
      exact ⟨S.Lg_mem _ hp.1, by rw [S.E_Lg _ hp.1]; exact p.2⟩
    E_add := fun a ha b hb => by
      have hab : S.E ((a + b : F) : N) ∈ F := by
        change S.E ((a : N) + b) ∈ F
        rw [S.E_add _ ha.1 _ hb.1]; exact F.mul_mem ha.2 hb.2
      simp only [hab, ha.2, hb.2, ↓reduceDIte]
      exact Subtype.ext (S.E_add _ ha.1 _ hb.1)
    E_Lg := fun p hp => by
      have h1 : S.Lg p ∈ F := hp.2
      have h2 : S.E (((⟨S.Lg p, h1⟩ : F)) : N) ∈ F := by
        change S.E (S.Lg p) ∈ F; rw [S.E_Lg _ hp.1]; exact p.2
      simp only [h1, h2, ↓reduceDIte]
      exact Subtype.ext (S.E_Lg _ hp.1)
    Lg_E := fun a ha => by
      have h1 : S.E a ∈ F := ha.2
      have h2 : S.Lg (((⟨S.E a, h1⟩ : F)) : N) ∈ F := by
        change S.Lg (S.E a) ∈ F; rw [S.Lg_E _ ha.1]; exact a.2
      simp only [h1, h2, ↓reduceDIte]
      exact Subtype.ext (S.Lg_E _ ha.1)
    deriv_E := fun a ha => by
      simp only [ha.2, ↓reduceDIte]
      exact Subtype.ext (S.deriv_E _ ha.1) }

/-- The restricted structure's `E` on a member. -/
lemma restrictExpLog_E (S : ExpLog N) (F : IntermediateField C N) (hF : ∀ z ∈ F, z′ ∈ F)
    (a : F) (h : S.E a ∈ F) :
    letI := restrictDifferential F hF
    ((restrictExpLog S F hF).E a : N) = S.E a := by
  simp [restrictExpLog, h]

lemma restrictExpLog_Lg (S : ExpLog N) (F : IntermediateField C N) (hF : ∀ z ∈ F, z′ ∈ F)
    (a : F) (h : S.Lg a ∈ F) :
    letI := restrictDifferential F hF
    ((restrictExpLog S F hF).Lg a : N) = S.Lg a := by
  simp [restrictExpLog, h]

/-- An expression whose subterm values lie in `F` reads the same in the restricted structure. -/
theorem restrict_eval (S : ExpLog N) (F : IntermediateField C N) (hF : ∀ z ∈ F, z′ ∈ F)
    (X : F) : ∀ s : Expr, s.Defined S X → (∀ s' ∈ s.subterms, s'.eval S X ∈ F) →
    (letI := restrictDifferential F hF
     s.Defined (restrictExpLog S F hF) X ∧
       ((s.eval (restrictExpLog S F hF) X : F) : N) = s.eval S X) := by
  let _ := restrictDifferential F hF
  intro s
  induction s with
  | x => intro _ _; exact ⟨trivial, rfl⟩
  | rat q => intro _ _; exact ⟨trivial, map_ratCast F.val q⟩
  | add a b iha ihb =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := iha hd.1 fun s' hs' => hm s' (sub_add_left hs')
    obtain ⟨hb, hb'⟩ := ihb hd.2 fun s' hs' => hm s' (sub_add_right hs')
    exact ⟨⟨ha, hb⟩, by simp only [Expr.eval, IntermediateField.coe_add, ha', hb']⟩
  | mul a b iha ihb =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := iha hd.1 fun s' hs' => hm s' (sub_mul_left hs')
    obtain ⟨hb, hb'⟩ := ihb hd.2 fun s' hs' => hm s' (sub_mul_right hs')
    exact ⟨⟨ha, hb⟩, by simp only [Expr.eval, IntermediateField.coe_mul, ha', hb']⟩
  | neg a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd fun s' hs' => hm s' (sub_unary (f := .neg) rfl hs')
    exact ⟨ha, by simp only [Expr.eval, IntermediateField.coe_neg, ha']⟩
  | inv a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (sub_unary (f := .inv) rfl hs')
    refine ⟨⟨ha, fun h0 => hd.2 ?_⟩, by simp only [Expr.eval, IntermediateField.coe_inv, ha']⟩
    rw [← ha', h0]; rfl
  | zpow a k ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (sub_unary (f := (.zpow · k)) rfl hs')
    refine ⟨⟨ha, fun hk h0 => hd.2 hk ?_⟩, ?_⟩
    · rw [← ha', h0]; rfl
    · have := map_zpow₀ F.val (a.eval (restrictExpLog S F hF) X) k
      simp only [Expr.eval]
      exact this.trans (congrArg (· ^ k) ha')
  | exp a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (sub_unary (f := .exp) rfl hs')
    have hE : S.E ((a.eval (restrictExpLog S F hF) X : F) : N) ∈ F := by
      rw [ha']; exact hm _ (self_mem_subterms _)
    refine ⟨⟨ha, ?_, hE⟩, ?_⟩
    · rw [ha']; exact hd.2
    · change ((restrictExpLog S F hF).E _ : N) = S.E (a.eval S X)
      rw [restrictExpLog_E S F hF _ hE, ha']
  | log a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (sub_unary (f := .log) rfl hs')
    have hL : S.Lg ((a.eval (restrictExpLog S F hF) X : F) : N) ∈ F := by
      rw [ha']; exact hm _ (self_mem_subterms _)
    refine ⟨⟨ha, ?_, hL⟩, ?_⟩
    · rw [ha']; exact hd.2
    · change ((restrictExpLog S F hF).Lg _ : N) = S.Lg (a.eval S X)
      rw [restrictExpLog_Lg S F hF _ hL, ha']

/-- A subterm of a defined expression is defined. -/
lemma defined_of_mem_subterms {S : ExpLog N} {X : N} {e s : Expr} (hdef : e.Defined S X)
    (hs : s ∈ e.subterms) : s.Defined S X :=
  (Expr.defined_iff S X s).mpr fun s' hs' =>
    (Expr.defined_iff S X e).mp hdef s' (subterms_trans hs' hs)

/-- **The model on the values field:** with the restricted derivation and structure, `F`
satisfies ADR 0008's end-to-end hypotheses for `e` at `X` (constants `C`, `X′ = 1`, `hgen`,
definedness), and `e`'s value there is its value in `N`. -/
theorem valField_model (hconst : ∀ c : C, (algebraMap C N c)′ = 0)
    (hC : ∀ y : N, y′ = 0 → y ∈ (algebraMap C N).range) (S : ExpLog N) (X : N) (hX : X′ = 1)
    (e : Expr) (hdef : e.Defined S X) :
    letI := restrictDifferential (valField C S X e) (valField_stable hconst S X hX e hdef)
    let SF := restrictExpLog S (valField C S X e) (valField_stable hconst S X hX e hdef)
    let XF : valField C S X e := ⟨X, mem_valField_X S X e⟩
    (∀ c : C, (algebraMap C (valField C S X e) c)′ = 0) ∧
    (∀ y : valField C S X e, y′ = 0 → y ∈ (algebraMap C (valField C S X e)).range) ∧
    XF′ = 1 ∧
    IntermediateField.adjoin C (insert XF {y | ∃ s ∈ e.subterms, y = s.eval SF XF}) = ⊤ ∧
    e.Defined SF XF ∧ ((e.eval SF XF : valField C S X e) : N) = e.eval S X := by
  set F := valField C S X e with hFdef
  set hF := valField_stable hconst S X hX e hdef
  let _ := restrictDifferential F hF
  intro SF XF
  have hev : ∀ s ∈ e.subterms, s.Defined SF XF ∧ ((s.eval SF XF : F) : N) = s.eval S X :=
    fun s hs => restrict_eval S F hF XF s (defined_of_mem_subterms hdef hs)
      fun s' hs' => mem_valField_sub S X (subterms_trans hs' hs)
  refine ⟨fun c => Subtype.ext (hconst c), fun y hy => ?_, Subtype.ext hX, ?_,
    hev e (self_mem_subterms e)⟩
  · obtain ⟨c, hc⟩ := hC y (congrArg Subtype.val hy)
    exact ⟨c, Subtype.ext hc⟩
  · apply top_le_iff.mp
    intro z _
    have hle : F ≤ (IntermediateField.adjoin C
        (insert XF {y | ∃ s ∈ e.subterms, y = s.eval SF XF})).map F.val := by
      rw [IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro w (hw | ⟨s, hs, rfl⟩)
      · exact IntermediateField.subset_adjoin C _ ⟨XF, Set.mem_insert _ _, hw.symm⟩
      · exact IntermediateField.subset_adjoin C _
          ⟨s.eval SF XF, Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩, (hev s hs).2⟩
    obtain ⟨w, hw, hwz⟩ := hle z.2
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw

end Model

end Risch.Trig
