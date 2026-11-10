import Risch.Route.XYLemmas

/-!
# ADR 0014, R1: K1, the meaning lemma of `toXY`
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

theorem mapM_getElem? {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' →
      l'.length = l.length ∧ ∀ i : ℕ, l'[i]? = (l[i]?).bind f
  | [], l', h => by simp at h; subst h; simp
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hl, hi⟩ := mapM_getElem? f l bs hbs
    refine ⟨by simp [hl], ?_⟩
    intro i; cases i with
    | zero => simp [hb]
    | succ i => simpa using hi i

theorem stepNodes_mem {e : Expr} {atoms : List (Expr × XYExpr)} {extra : Option Expr} {s : Expr}
    (hs : s ∈ stepNodes e atoms extra) : s ∈ e.subterms ∨ extra = some s := by
  unfold stepNodes at hs
  rcases extra with _ | l
  · exact Or.inl (List.mem_of_mem_filter hs)
  · simp only at hs
    split_ifs at hs
    · exact Or.inl (List.mem_of_mem_filter hs)
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (List.mem_of_mem_filter hs)
      · simp at hs; exact Or.inr (by rw [hs])

section Assemble

variable {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)

/-- The generator values of an assembled problem: `θ₀`'s value `t0` below `off`, then the step
nodes' values, then `0`. -/
def thetaOf (nodes : List Expr) (off : ℕ) (t0 : L) (i : ℕ) : L :=
  if i < off then t0 else ((nodes[i - off]?).map (·.eval S X)).getD 0

/-- K1's step law, as a predicate. -/
def StepLawK1 (X y : L) (θ : ℕ → L) (i : ℕ) (st : SrcStep) : Prop :=
  match st.kind with
  | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
  | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i

omit [CharZero L] in
theorem assemble_spec {e : Expr} (hdef : e.Defined S X) {kind : RouteKind} {n : ℕ} {a : Lvl 0}
    {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms θ₀ extra = some p) (y t0 : L)
    (hext : ∀ l, extra = some l → l ∈ e.subterms)
    (hatoms : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = q.1.eval S X)
    (hθ0 : ∀ st, θ₀ = some st →
      StepLawK1 X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) 0 st) :
    p.kind = kind ∧ p.n = n ∧ p.a = a ∧
      (∀ i st, p.src.steps[i]? = some st → StepLawK1 X y
        (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) i st) ∧
      (∀ i, p.src.steps.length ≤ i →
        thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0 i = 0) ∧
      p.src.f.eval X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) =
        e.eval S X ∧
      p.src.steps.length = (if θ₀.isSome then 1 else 0) + (stepNodes e atoms extra).length := by
  set nodes := stepNodes e atoms extra with hnodes
  set off := if θ₀.isSome then 1 else 0 with hoff
  set θ := thetaOf S X nodes off t0 with hθ
  set env := atoms ++ nodes.zipIdx.map fun p => (p.1, XYExpr.gen (p.2 + off)) with henv_def
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, hsteps, f, hf, rfl⟩ := hp
  -- the table is value-preserving
  have hnode : ∀ i (s : Expr), nodes[i]? = some s → θ (i + off) = s.eval S X := by
    intro i s hs
    simp [hθ, thetaOf, hs]
  have henv : ∀ q ∈ env, q.2.eval X y θ = q.1.eval S X := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hatoms q hq
    · obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hq
      have := List.mem_zipIdx_iff_getElem?.mp hi
      simp only [XYExpr.eval]
      exact hnode i s this
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ nodes steps hsteps
  have hoff01 : off = 0 ∨ off = 1 := by rw [hoff]; split_ifs <;> simp
  -- a step node's law
  have hlaw : ∀ (k : ℕ) (s : Expr) (st : SrcStep), s ∈ e.subterms → srcStep env s = some st →
      θ k = s.eval S X → StepLawK1 X y θ k st := by
    intro k s st hs hst hk
    have hok := localOK_of_mem hdef hs
    cases s with
    | exp b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
      obtain ⟨arg, harg, rfl⟩ := hst
      have hb : b.eval S X ∈ S.A := hok
      have hv := tr_eval S X y θ env henv b arg harg
      simp only [StepLawK1, hv, hk, Expr.eval]
      exact ⟨S.P_ne_zero _ (S.E_mem _ hb), S.deriv_E _ hb⟩
    | log b =>
      simp only [srcStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
      obtain ⟨arg, harg, rfl⟩ := hst
      have hb : b.eval S X ∈ S.P := hok
      have hv := tr_eval S X y θ env henv b arg harg
      simp only [StepLawK1, hv, hk, Expr.eval]
      exact ⟨S.P_ne_zero _ hb, by rw [S.deriv_Lg hb]; rfl⟩
    | _ => simp [srcStep] at hst
  have hnodeSub : ∀ s ∈ nodes, s ∈ e.subterms := by
    intro s hs
    rcases stepNodes_mem hs with h | h
    · exact h
    · exact hext s h
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i st hi
    -- the steps after `θ₀`'s
    have hafter : ∀ j, steps[j]? = some st → θ (j + off) = θ (j + off) →
        StepLawK1 X y θ (j + off) st := by
      intro j hj _
      rw [hget j] at hj
      rcases hn : nodes[j]? with _ | s
      · simp [hn] at hj
      · simp only [hn, Option.bind_some] at hj
        exact hlaw _ s st (hnodeSub s (List.mem_of_getElem? hn)) hj (hnode j s hn)
    rcases θ₀ with _ | st0
    · simp only [Option.toList, List.nil_append] at hi
      have := hafter i hi rfl
      simpa [hoff] using this
    · cases i with
      | zero =>
        simp only [Option.toList, List.cons_append, List.nil_append, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi; exact hθ0 _ rfl
      | succ j =>
        simp only [Option.toList, List.cons_append, List.nil_append, List.getElem?_cons_succ] at hi
        have := hafter j hi rfl
        simpa [hoff] using this
  · intro i hi
    simp only [List.length_append, hlen] at hi
    have hlt : ¬ i < off := by
      rcases θ₀ with _ | st0 <;> simp [hoff] at hi ⊢
      omega
    have hge : nodes.length ≤ i - off := by
      rcases θ₀ with _ | st0 <;> simp [hoff] at hi ⊢ <;> omega
    simp [hθ, thetaOf, hlt, List.getElem?_eq_none hge]
  · exact tr_eval S X y θ env henv e f hf
  · simp only [List.length_append, hlen]
    rcases θ₀ <;> simp [hoff]

end Assemble

section Atoms

variable {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)

theorem num_mul_of_den_dvd {c : ℚ} {n : ℕ} (h : c.den ∣ n) : (((c * n).num : ℤ) : ℚ) = c * n := by
  obtain ⟨k, hk⟩ := h
  have : c * n = ((c.num * k : ℤ) : ℚ) := by
    rw [hk]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this, Rat.num_intCast]

theorem radNode?_eq {s a : Expr} {c : ℚ} (h : radNode? s = some (c, a)) :
    s = .exp (.mul (.rat c) (.log a)) := by
  unfold radNode? at h; split at h
  · cases h; rfl
  · cases h

theorem mem_radAtoms {e a : Expr} {n : ℕ} {q : Expr × XYExpr} (hq : q ∈ radAtoms e a n) :
    ∃ s ∈ e.subterms, ∃ c, radNode? s = some (c, a) ∧ q = (s, zpowXY .y (c * n).num) := by
  unfold radAtoms at hq
  obtain ⟨s, hs, hq⟩ := List.mem_filterMap.mp hq
  rcases hr : radNode? s with _ | ⟨c, a'⟩
  · simp [hr] at hq
  · simp only [hr] at hq
    split_ifs at hq with ha
    · cases hq; subst ha; exact ⟨s, hs, c, hr, rfl⟩

omit [CharZero L] in
theorem linExp?_spec {s : Expr} {q : ℚ} (h : linExp? s = some q) :
    q ≠ 0 ∧ ∀ (S : ExpLog L) (X : L), s.eval S X = S.E ((q : L) * X) ∧
      (s.LocalOK S X → (q : L) * X ∈ S.A) := by
  unfold linExp? at h
  split at h
  · cases h; exact ⟨one_ne_zero, fun S X => ⟨by simp [Expr.eval], fun h => by simpa [Expr.LocalOK, Expr.eval] using h⟩⟩
  · split_ifs at h with hq
    cases h
    exact ⟨hq, fun S X => ⟨by simp [Expr.eval], fun h => by simpa [Expr.LocalOK, Expr.eval] using h⟩⟩
  · cases h

theorem mem_expAtoms {e : Expr} {q₀ : ℚ} {q : Expr × XYExpr} (hq : q ∈ expAtoms e q₀) :
    ∃ s ∈ e.subterms, ∃ r, linExp? s = some r ∧ q = (s, zpowXY (.gen 0) (r / q₀).num) := by
  unfold expAtoms at hq
  obtain ⟨s, hs, hq⟩ := List.mem_filterMap.mp hq
  rcases hr : linExp? s with _ | r
  · simp [hr] at hq
  · simp only [hr, Option.map_some, Option.some.injEq] at hq
    exact ⟨s, hs, r, hr, hq.symm⟩

/-- The linear exponentials' `q` lie in every subgroup `{r | r·X ∈ A}`; so does `q₀`. -/
theorem ratGcd_lins_mem {e : Expr} (hdef : e.Defined S X) :
    ratGcd (e.subterms.filterMap linExp?) ∈ ratSub S X := by
  apply ratGcd_mem
  intro r hr
  obtain ⟨s, hs, hsr⟩ := List.mem_filterMap.mp hr
  rw [mem_ratSub]
  exact ((linExp?_spec hsr).2 S X).2 (localOK_of_mem hdef hs)

/-- The exp atoms are value-preserving, with `θ 0 = E(q₀·X)`. -/
theorem expAtoms_eval {e : Expr} (hdef : e.Defined S X) (y : L) (θ : ℕ → L)
    (hθ : θ 0 = S.E (((ratGcd (e.subterms.filterMap linExp?) : ℚ) : L) * X)) :
    ∀ q ∈ expAtoms e (ratGcd (e.subterms.filterMap linExp?)), q.2.eval X y θ = q.1.eval S X := by
  intro q hq
  set q₀ := ratGcd (e.subterms.filterMap linExp?)
  obtain ⟨s, hs, r, hr, rfl⟩ := mem_expAtoms hq
  obtain ⟨hr0, hval⟩ := linExp?_spec (L := L) hr
  have hq₀A : ((q₀ : ℚ) : L) * X ∈ S.A := (mem_ratSub S).mp (ratGcd_lins_mem S X hdef)
  have hmul := eq_num_mul_ratGcd (List.mem_filterMap.mpr ⟨s, hs, hr⟩) hr0
  simp only [zpowXY_eval, XYExpr.eval, hθ, (hval S X).1]
  rw [← E_zsmul S hq₀A]
  congr 1
  conv_rhs => rw [hmul]
  push_cast; ring

/-- The radical: `log a` is a subterm, `a ∈ P`, `Lg(a)/n ∈ A`, and the radical atoms read
`E(c·Lg a) = y^{(c·n).num}` for `y = E(Lg(a)/n)`. -/
theorem radAtoms_eval {e a : Expr} {n : ℕ} (hdef : e.Defined S X)
    (hrad : radicand e = some (some (a, n))) (θ : ℕ → L) :
    0 < n ∧ Expr.log a ∈ e.subterms ∧ a.eval S X ∈ S.P ∧
      (((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X) ∈ S.A ∧
      ∀ q ∈ radAtoms e a n,
        q.2.eval X (S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X))) θ = q.1.eval S X := by
  obtain ⟨hn, hd, hB, s0, hs0, c0, hr0, -⟩ := radicand_spec hrad
  have hlog : Expr.log a ∈ e.subterms := by
    refine ExprSub.mem_trans hs0 ?_
    rw [radNode?_eq hr0, Expr.mem_subterms]; simp [Expr.allSub]
  have haP : a.eval S X ∈ S.P := localOK_of_mem hdef hlog
  set ℓ := S.Lg (a.eval S X)
  have hℓ : ℓ ∈ S.A := S.Lg_mem _ haP
  have hnodeA : ∀ t ∈ e.subterms, ∀ c, radNode? t = some (c, a) → (c : L) * ℓ ∈ S.A := by
    intro t ht c hr
    have hok := localOK_of_mem hdef ht
    rw [radNode?_eq hr] at hok
    simpa [Expr.LocalOK, Expr.eval] using hok
  have hinv : (((n : ℚ)⁻¹ : ℚ) : L) * ℓ ∈ S.A := by
    have := hB (ratSub S ℓ) ((mem_ratSub S).mpr (by simpa using hℓ))
      (fun t ht c hr => (mem_ratSub S).mpr (hnodeA t ht c hr))
    exact (mem_ratSub S).mp this
  refine ⟨hn, hlog, haP, hinv, ?_⟩
  intro q hq
  obtain ⟨t, ht, c, hr, rfl⟩ := mem_radAtoms hq
  have hdvd : c.den ∣ n := by
    by_cases h1 : c.den = 1
    · rw [h1]; exact one_dvd _
    · exact (hd t ht c a hr h1).2
  have hnum := num_mul_of_den_dvd hdvd
  have hnL : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [zpowXY_eval, XYExpr.eval]
  rw [← E_zsmul S hinv, radNode?_eq hr]
  simp only [Expr.eval]
  congr 1
  have : (((c * n).num : ℤ) : L) = (c : L) * n := by
    have := congrArg (fun r : ℚ => (r : L)) hnum; push_cast at this; exact this
  rw [this]; push_cast; field_simp; rfl

end Atoms

section Gen

variable {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)

theorem extra_mem_stepNodes {e : Expr} {atoms : List (Expr × XYExpr)} {l : Expr} :
    l ∈ stepNodes e atoms (some l) := by
  unfold stepNodes; simp only; split_ifs with h
  · exact List.contains_iff_mem.mp h
  · simp

theorem vis_mem_stepNodes {e : Expr} {atoms : List (Expr × XYExpr)} {extra : Option Expr}
    {s : Expr} (hs : s ∈ e.subterms) (hel : isExpLog s = true)
    (hna : (atoms.lookup s).isSome = false)
    (hv : s ∈ visible (fun s => (atoms.lookup s).isSome) e) : s ∈ stepNodes e atoms extra := by
  have hss : s ∈ e.subterms.filter fun s => isExpLog s && !(atoms.lookup s).isSome &&
      (visible (fun s => (atoms.lookup s).isSome) e).contains s := by
    rw [List.mem_filter]; simp [hel, hna, hs, hv]
  unfold stepNodes
  rcases extra with _ | l
  · exact hss
  · simp only; split_ifs
    · exact hss
    · exact List.mem_append_left _ hss

omit [CharZero L] in
/-- **Generation, one way:** every subterm's value lies in the field generated by `X`, `y` and
the generators, given that the atoms' values do and that inside an atom every `exp`/`log` is an
atom or the extra step. -/
theorem subterm_mem_closure {e : Expr} (hdef : e.Defined S X) {kind : RouteKind} {n : ℕ}
    {a : Lvl 0} {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr}
    {p : XYProblem} (hp : assemble e kind n a atoms θ₀ extra = some p) (y t0 : L)
    (hext : ∀ l, extra = some l → l ∈ e.subterms)
    (hatoms : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = q.1.eval S X)
    (hθ0 : ∀ st, θ₀ = some st →
      StepLawK1 X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) 0 st)
    (hatomK : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) ∈
        Subfield.closure (insert X (insert y
          (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0 ''
            Set.Iio p.src.steps.length))))
    (hinside : ∀ t ∈ e.subterms, (atoms.lookup t).isSome = true → ∀ c ∈ t.children,
      ∀ s ∈ c.subterms, isExpLog s = true → (atoms.lookup s).isSome = true ∨ extra = some s) :
    ∀ s ∈ e.subterms, s.eval S X ∈ Subfield.closure (insert X (insert y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0 ''
        Set.Iio p.src.steps.length))) := by
  set nodes := stepNodes e atoms extra
  set off := if θ₀.isSome then 1 else 0
  set θ := thetaOf S X nodes off t0
  set K := Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))
  obtain ⟨-, -, -, -, -, -, hlen⟩ := assemble_spec S X hdef hp y t0 hext hatoms hθ0
  have hnodeK : ∀ s ∈ nodes, s.eval S X ∈ K := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hθi : θ (i + off) = nodes[i].eval S X := by
      have : ¬ (i + off < off) := by omega
      simp [θ, thetaOf, this, List.getElem?_eq_getElem hi]
    rw [← hθi]
    apply Subfield.subset_closure
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i + off, ?_, rfl⟩)
    show i + off < p.src.steps.length
    rw [hlen]; change i + off < off + nodes.length; omega
  have hkey : ∀ s ∈ e.subterms, (atoms.lookup s).isSome = true ∨ s ∈ nodes → s.eval S X ∈ K := by
    intro s hs h
    rcases h with h | h
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      have hm := lookup_mem hv
      rw [← hatoms _ hm]; exact hatomK _ hm
    · exact hnodeK s h
  have hexplog : ∀ s ∈ e.subterms, isExpLog s = true →
      (atoms.lookup s).isSome = true ∨ s ∈ nodes := by
    intro s hs hel
    by_cases hA : (atoms.lookup s).isSome = true
    · exact Or.inl hA
    · right
      rcases visible_or_inside (fun s => (atoms.lookup s).isSome) e s hs with hv | ⟨t, ht, htA, c, hc, hsc⟩
      · exact vis_mem_stepNodes hs hel (by simpa only [Bool.not_eq_true] using hA) hv
      · rcases hinside t ht htA c hc s hsc hel with h | h
        · exact absurd h hA
        · subst h; exact extra_mem_stepNodes
  have hch : ∀ {s c : Expr}, s ∈ e.subterms → c ∈ s.children → c ∈ e.subterms :=
    fun hs hc => ExprSub.mem_trans hs (ExprSub.child_mem hc)
  intro s
  induction s with
  | x => intro _; exact Subfield.subset_closure (Set.mem_insert _ _)
  | rat q => intro _; simp only [Expr.eval]; exact SubfieldClass.ratCast_mem K q
  | add a b iha ihb =>
    intro hs; simp only [Expr.eval]
    exact K.add_mem (iha (hch hs (by simp [Expr.children]))) (ihb (hch hs (by simp [Expr.children])))
  | mul a b iha ihb =>
    intro hs; simp only [Expr.eval]
    exact K.mul_mem (iha (hch hs (by simp [Expr.children]))) (ihb (hch hs (by simp [Expr.children])))
  | neg a iha =>
    intro hs; simp only [Expr.eval]; exact K.neg_mem (iha (hch hs (by simp [Expr.children])))
  | inv a iha =>
    intro hs; simp only [Expr.eval]; exact K.inv_mem (iha (hch hs (by simp [Expr.children])))
  | zpow a k iha =>
    intro hs; simp only [Expr.eval]; exact K.zpow_mem (iha (hch hs (by simp [Expr.children]))) k
  | exp a _ => intro hs; exact hkey _ hs (hexplog _ hs rfl)
  | log a _ => intro hs; exact hkey _ hs (hexplog _ hs rfl)

/-- The field generated by `X` and the subterms' values. -/
def subField (e : Expr) : Subfield L :=
  Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})

omit [CharZero L] in
theorem subterm_mem_subField {e s : Expr} (hs : s ∈ e.subterms) : s.eval S X ∈ subField S X e :=
  Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)

omit [CharZero L] in
/-- **K1 from a route's data.** -/
theorem k1_of_assemble {e : Expr} (hdef : e.Defined S X) {kind : RouteKind} {n : ℕ}
    {a : Lvl 0} {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr}
    {p : XYProblem} (hp : assemble e kind n a atoms θ₀ extra = some p) (y t0 : L)
    (hext : ∀ l, extra = some l → l ∈ e.subterms)
    (hatoms : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = q.1.eval S X)
    (hθ0 : ∀ st, θ₀ = some st →
      StepLawK1 X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) 0 st)
    (hrad : ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = kind.uVal X
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) → y ^ n = ev a)
    (hy : y ≠ 0)
    (hatomK : ∀ q ∈ atoms, ∀ K : Subfield L, X ∈ K → y ∈ K → (θ₀.isSome → t0 ∈ K) →
      q.2.eval X y
        (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) ∈ K)
    (hinside : ∀ t ∈ e.subterms, (atoms.lookup t).isSome = true → ∀ c ∈ t.children,
      ∀ s ∈ c.subterms, isExpLog s = true → (atoms.lookup s).isSome = true ∨ extra = some s)
    (ht0F : θ₀.isSome → t0 ∈ subField S X e) (hyF : y ∈ subField S X e) :
    ∃ (y : L) (θ : ℕ → L),
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st → StepLawK1 X y θ i st) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆ subField S X e) := by
  obtain ⟨hk, hn, ha, hlaw, hbeyond, hf, hlen⟩ := assemble_spec S X hdef hp y t0 hext hatoms hθ0
  set nodes := stepNodes e atoms extra
  set off := if θ₀.isSome then 1 else 0
  set θ := thetaOf S X nodes off t0
  refine ⟨y, θ, ?_, hy, hlaw, hbeyond, hf, ?_, ?_⟩
  · rw [hk, hn, ha]; exact hrad
  · set K := Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))
    refine subterm_mem_closure S X hdef hp y t0 hext hatoms hθ0 ?_ hinside
    intro q hq
    refine hatomK q hq K (Subfield.subset_closure (Set.mem_insert _ _))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
    intro hs
    have h0 : θ 0 = t0 := by simp [θ, thetaOf, off, hs]
    rw [← h0]
    apply Subfield.subset_closure
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, ?_, rfl⟩)
    show 0 < p.src.steps.length
    rw [hlen]; have : off = 1 := by simp [off, hs]
    omega
  · intro z hz
    rcases hz with rfl | ⟨j, hj, rfl⟩
    · exact hyF
    · by_cases hjo : j < off
      · have hs : θ₀.isSome = true := by
          by_contra h; simp [off, h] at hjo
        have : θ j = t0 := by simp [θ, thetaOf, hjo]
        rw [this]; exact ht0F hs
      · have hj' : j - off < nodes.length := by
          have : j < p.src.steps.length := hj
          rw [hlen] at this; change j < off + nodes.length at this; omega
        have : θ j = nodes[j - off].eval S X := by
          simp [θ, thetaOf, hjo, List.getElem?_eq_getElem hj']
        rw [this]
        have hm : nodes[j - off] ∈ nodes := List.getElem_mem hj'
        rcases stepNodes_mem hm with h | h
        · exact subterm_mem_subField S X h
        · exact subterm_mem_subField S X (hext _ h)

end Gen

section Routes

variable {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)

omit [CharZero L] [Differential L] in
theorem lookup_isSome_of_mem {l : List (Expr × XYExpr)} {s : Expr} {v : XYExpr}
    (h : (s, v) ∈ l) : (l.lookup s).isSome = true := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hs : s = a
    · subst hs; simp [List.lookup]
    · have hne : (s == a) = false := by simpa using hs
      simp only [List.lookup, hne]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl hs
      · exact ih h

omit [CharZero L] [Differential L] in
theorem mem_of_lookup_isSome {l : List (Expr × XYExpr)} {s : Expr}
    (h : (l.lookup s).isSome = true) : ∃ v, (s, v) ∈ l := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact ⟨v, lookup_mem hv⟩

/-- A linear exponential reads `E(q₀·X)^{(q/q₀).num}`. -/
theorem lin_eval_pow {e s : Expr} (hdef : e.Defined S X) (hs : s ∈ e.subterms) {q : ℚ}
    (hq : linExp? s = some q) :
    s.eval S X = S.E (((ratGcd (e.subterms.filterMap linExp?) : ℚ) : L) * X) ^
      (q / ratGcd (e.subterms.filterMap linExp?)).num := by
  have := expAtoms_eval S X hdef 0 (fun _ => S.E (((ratGcd (e.subterms.filterMap linExp?) : ℚ) : L) * X))
    rfl (s, zpowXY (.gen 0) (q / ratGcd (e.subterms.filterMap linExp?)).num)
    (by unfold expAtoms; exact List.mem_filterMap.mpr ⟨s, hs, by simp [hq]⟩)
  simp only [zpowXY_eval, XYExpr.eval] at this
  exact this.symm

theorem t0_facts {e : Expr} (hdef : e.Defined S X) :
    (((ratGcd (e.subterms.filterMap linExp?) : ℚ) : L) * X) ∈ S.A ∧
    S.E (((ratGcd (e.subterms.filterMap linExp?) : ℚ) : L) * X) ≠ 0 ∧
    S.E (((ratGcd (e.subterms.filterMap linExp?) : ℚ) : L) * X) ∈ subField S X e := by
  have hA := (mem_ratSub S).mp (ratGcd_lins_mem S X hdef)
  refine ⟨hA, S.P_ne_zero _ (S.E_mem _ hA), ?_⟩
  have := ratGcd_mem (expSub S X (subField S X e)) (qs := e.subterms.filterMap linExp?) ?_
  · exact ((mem_expSub S).mp this).2
  · intro r hr
    obtain ⟨t, ht, htr⟩ := List.mem_filterMap.mp hr
    obtain ⟨-, hval⟩ := linExp?_spec (L := L) htr
    refine (mem_expSub S).mpr ⟨(hval S X).2 (localOK_of_mem hdef ht), ?_⟩
    rw [← (hval S X).1]; exact subterm_mem_subField S X ht

/-- The radical's value `y = E(Lg(a)/n)`. -/
theorem y_facts {e a : Expr} {n : ℕ} (hdef : e.Defined S X)
    (hrad : radicand e = some (some (a, n))) :
    S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) ≠ 0 ∧
    S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) ^ n = a.eval S X ∧
    S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) ∈ subField S X e ∧
    a ∈ e.subterms := by
  obtain ⟨hn, hlog, haP, hinv, -⟩ := radAtoms_eval S X hdef hrad (fun _ => 0)
  obtain ⟨-, -, hB, -⟩ := radicand_spec hrad
  set ℓ := S.Lg (a.eval S X)
  have ha : a ∈ e.subterms := ExprSub.mem_trans hlog (by rw [Expr.mem_subterms]; simp [Expr.allSub, ExprSub.self_mem])
  refine ⟨S.P_ne_zero _ (S.E_mem _ hinv), ?_, ?_, ha⟩
  · rw [← zpow_natCast, ← E_zsmul S hinv]
    have hnL : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
    have : (((n : ℤ)) : L) * ((((n : ℚ)⁻¹ : ℚ) : L) * ℓ) = ℓ := by
      push_cast; field_simp
    rw [this]; exact S.E_Lg _ haP
  · have hmem := hB (expSub S ℓ (subField S X e)) ?_ ?_
    · exact ((mem_expSub S).mp hmem).2
    · refine (mem_expSub S).mpr ⟨by simpa using S.Lg_mem _ haP, ?_⟩
      simp only [Rat.cast_one, one_mul]
      rw [S.E_Lg _ haP]; exact subterm_mem_subField S X ha
    · intro t ht c hr
      have hok := localOK_of_mem hdef ht
      rw [radNode?_eq hr] at hok
      refine (mem_expSub S).mpr ⟨by simpa [Expr.LocalOK, Expr.eval] using hok, ?_⟩
      have := subterm_mem_subField S X ht
      rw [radNode?_eq hr] at this
      simpa [Expr.eval] using this

omit [CharZero L] [Differential L] in
theorem inside_lin {t : Expr} {q : ℚ} (h : linExp? t = some q) :
    ∀ c ∈ t.children, ∀ s ∈ c.subterms, isExpLog s = false := by
  unfold linExp? at h
  split at h
  · intro c hc s hs
    simp [Expr.children] at hc; subst hc
    rw [Expr.mem_subterms] at hs; revert hs; cases s <;> simp [Expr.allSub, isExpLog]
  · intro c hc s hs
    simp [Expr.children] at hc; subst hc
    rw [Expr.mem_subterms] at hs; revert hs; cases s <;> simp [Expr.allSub, isExpLog]
  · cases h

omit [CharZero L] [Differential L] in
theorem inside_rad {t a : Expr} {c : ℚ} (h : radNode? t = some (c, a)) :
    ∀ c' ∈ t.children, ∀ s ∈ c'.subterms, isExpLog s = true →
      s = .log a ∨ s ∈ a.subterms.filter isExpLog := by
  rw [radNode?_eq h]
  intro c' hc s hs hel
  simp [Expr.children] at hc; subst hc
  rw [Expr.mem_subterms] at hs
  simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
  rcases hs with (rfl | hs | rfl) | rfl
  · simp [isExpLog] at hel
  · right; exact List.mem_filter.mpr ⟨Expr.mem_subterms.mpr hs, hel⟩
  · left; rfl
  · simp [isExpLog] at hel

end Routes

section K1

theorem thetaOf_zero {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)
    (nodes : List Expr) (t0 : L) {off : ℕ} (h : 0 < off) : thetaOf S X nodes off t0 0 = t0 := by
  simp [thetaOf, h]

variable {L : Type u} [Field L] [Differential L]

/-- **K1 (the meaning lemma of `toXY`).** In every exp/log structure in which `e` is defined
there are `y` and generator values `θ` with: `yⁿ = a` (read at `x` or `θ₀`), `y ≠ 0`; each
source step's law, in `x`, `y` and the earlier generators, with its argument nonzero (log) or its
value nonzero (exp); the source integrand's value is `e`'s; and every subterm's value, `y` and
the generators lie in the field generated by `X`, `y` and the generators, resp. by `X` and the
subterms' values. -/
theorem toXY_sound [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y : L) (θ : ℕ → L),
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  unfold toXY at hp
  set q₀ := ratGcd (e.subterms.filterMap linExp?) with hq₀
  obtain ⟨hq₀A, ht0ne, ht0F⟩ := t0_facts S X hdef
  set t0 := S.E (((q₀ : ℚ) : L) * X) with ht0
  have hlaw0 : ∀ (nodes : List Expr) (y : L),
      StepLawK1 X y (thetaOf S X nodes 1 t0) 0 ⟨.exp, .mul (.rat q₀) .x⟩ := by
    intro nodes y
    have h0 : thetaOf S X nodes 1 t0 0 = t0 := by simp [thetaOf]
    simp only [StepLawK1, XYExpr.eval, h0]
    exact ⟨ht0ne, S.deriv_E _ hq₀A⟩
  have hex : ∀ (nodes : List Expr) (y : L), ∀ q ∈ expAtoms e q₀,
      q.2.eval X y (thetaOf S X nodes 1 t0) = q.1.eval S X :=
    fun nodes y => expAtoms_eval S X hdef y _ (by simp [thetaOf]; rfl)
  have hexK : ∀ (nodes : List Expr) (y : L), ∀ q ∈ expAtoms e q₀, ∀ K : Subfield L,
      t0 ∈ K → q.2.eval X y (thetaOf S X nodes 1 t0) ∈ K := by
    intro nodes y q hq K hK
    obtain ⟨t, -, r, -, rfl⟩ := mem_expAtoms hq
    have h0 : thetaOf S X nodes 1 t0 0 = t0 := by simp [thetaOf]
    simp only [zpowXY_eval, XYExpr.eval, h0]
    exact K.zpow_mem hK _
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · -- no radical: the exp-pair route, `n = 1`, `y = θ₀`
    simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp with hlen
    refine k1_of_assemble S X hdef hp t0 t0 (by rintro l ⟨⟩) (hex _ _) (by rintro st ⟨⟩; exact hlaw0 _ _)
      ?_ ht0ne ?_ ?_ (fun _ => ht0F) ht0F
    · intro ev hev
      simp only [RouteKind.uVal] at hev
      rw [hev, pow_one]; simp [thetaOf]
    · intro q hq K _ _ hK; exact hexK _ _ q hq K (hK rfl)
    · intro t ht htA c hc s' hs' hel
      obtain ⟨v, hv⟩ := mem_of_lookup_isSome htA
      obtain ⟨t', -, r, hr', hq⟩ := mem_expAtoms hv
      cases hq
      rw [inside_lin hr' c hc s' hs'] at hel; cases hel
  · simp only [hr, bind, Option.bind_some] at hp
    obtain ⟨hy0, hyn, hyF, ha⟩ := y_facts S X hdef hr
    obtain ⟨hn, hlog, haP, hinv, -⟩ := radAtoms_eval S X hdef hr (fun _ => 0)
    have hradA := fun θ => (radAtoms_eval S X hdef hr θ).2.2.2.2
    set y := S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) with hy
    have hradK : ∀ (θ : ℕ → L), ∀ q ∈ radAtoms e a n, ∀ K : Subfield L, y ∈ K →
        q.2.eval X y θ ∈ K := by
      intro θ q hq K hK
      obtain ⟨t, -, c, -, rfl⟩ := mem_radAtoms hq
      simp only [zpowXY_eval, XYExpr.eval]
      exact K.zpow_mem hK _
    have hsubA : ∀ s ∈ a.subterms, s ∈ e.subterms := fun s hs => ExprSub.mem_trans ha hs
    split_ifs at hp with h1 h2 h3
    · -- route `g0`
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      refine k1_of_assemble S X hdef hp y 0 (by rintro l ⟨⟩; exact hlog) (hradA _)
        (by rintro st ⟨⟩) ?_ hy0 ?_ ?_ (by simp) hyF
      · intro ev hev
        simp only [RouteKind.uVal] at hev
        have := toLvl0_eval S X ev (some (Lvl.x 0)) (fun _ => none)
          (by rintro w ⟨⟩; exact hev) a av (by intro s _ w h; cases h) hav
        rw [this, hyn]
      · intro q hq K _ hyK _; exact hradK _ q hq K hyK
      · intro t ht htA c hc s' hs' hel
        obtain ⟨v, hv⟩ := mem_of_lookup_isSome htA
        obtain ⟨t', -, c', hr', hq⟩ := mem_radAtoms hv
        cases hq
        rcases inside_rad hr' c hc s' hs' hel with h | h
        · exact Or.inr (by rw [h])
        · rw [List.isEmpty_iff] at h1; rw [h1] at h; cases h
    · -- route `sub (exp q₀)`
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      refine k1_of_assemble S X hdef hp y t0 (by rintro l ⟨⟩; exact hlog) ?_
        (by rintro st ⟨⟩; exact hlaw0 _ _) ?_ hy0 ?_ ?_ (fun _ => ht0F) hyF
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hradA _ q hq
        · exact hex _ _ q hq
      · intro ev hev
        simp only [RouteKind.uVal] at hev
        have h0 : thetaOf S X (stepNodes e (radAtoms e a n ++ expAtoms e q₀) (some a.log)) 1 t0 0 = t0 := by
          simp [thetaOf]
        have := toLvl0_eval S X ev none
          (fun s => Option.map (fun q => Lvl.x 0 ^ (q / q₀).num) (linExp? s))
          (by rintro w ⟨⟩) a av ?_ hav
        · rw [this, hyn]
        · intro s hs w hw
          obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.mp hw
          rw [map_zpow₀, hev, thetaOf_zero S X _ _ (by simp)]
          exact (lin_eval_pow S X hdef (hsubA s hs) hr').symm
      · intro q hq K _ hyK hK
        rcases List.mem_append.mp hq with hq | hq
        · exact hradK _ q hq K hyK
        · exact hexK _ _ q hq K (hK rfl)
      · intro t ht htA c hc s' hs' hel
        obtain ⟨v, hv⟩ := mem_of_lookup_isSome htA
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨t', -, c', hr', hq⟩ := mem_radAtoms hv
          cases hq
          rcases inside_rad hr' c hc s' hs' hel with h | h
          · exact Or.inr (by rw [h])
          · left
            have hl := List.all_eq_true.mp h2 s' h
            obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hl
            have hs'e := hsubA s' (List.mem_of_mem_filter h)
            exact lookup_isSome_of_mem (List.mem_append_right _
              (by unfold expAtoms; exact List.mem_filterMap.mpr ⟨s', hs'e, by simp [hr']; rfl⟩))
        · obtain ⟨t', -, r, hr', hq⟩ := mem_expAtoms hv
          cases hq
          rw [inside_lin hr' c hc s' hs'] at hel; cases hel
    · -- route `sub log`
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      have hlx : Expr.log .x ∈ e.subterms := by
        have : Expr.log .x ∈ a.subterms.filter isExpLog := by rw [h3]; simp
        exact hsubA _ (List.mem_of_mem_filter this)
      have hXP : X ∈ S.P := localOK_of_mem hdef hlx
      set t1 := S.Lg X with ht1
      have h0 : ∀ nodes : List Expr, thetaOf S X nodes 1 t1 0 = t1 := by simp [thetaOf]
      refine k1_of_assemble S X hdef hp y t1 (by rintro l ⟨⟩; exact hlog) ?_ ?_ ?_ hy0 ?_ ?_
        (fun _ => subterm_mem_subField S X hlx) hyF
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hradA _ q hq
        · simp at hq; subst hq; simp only [XYExpr.eval]; rw [thetaOf_zero S X _ _ (by simp)]; rfl
      · rintro st ⟨⟩
        simp only [StepLawK1, XYExpr.eval]; rw [thetaOf_zero S X _ _ (by simp)]
        exact ⟨S.P_ne_zero _ hXP, by rw [S.deriv_Lg hXP]; rfl⟩
      · intro ev hev
        simp only [RouteKind.uVal] at hev
        have := toLvl0_eval S X ev none (fun s => if s = .log .x then some (Lvl.x 0) else none)
          (by rintro w ⟨⟩) a av ?_ hav
        · rw [this, hyn]
        · intro s _ w hw
          split_ifs at hw with hsx
          cases hw; subst hsx; rw [hev, thetaOf_zero S X _ _ (by simp)]; rfl
      · intro q hq K _ hyK hK
        rcases List.mem_append.mp hq with hq | hq
        · exact hradK _ q hq K hyK
        · simp at hq; subst hq; simp only [XYExpr.eval]; rw [thetaOf_zero S X _ _ (by simp)]
          exact hK rfl
      · intro t ht htA c hc s' hs' hel
        obtain ⟨v, hv⟩ := mem_of_lookup_isSome htA
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨t', -, c', hr', hq⟩ := mem_radAtoms hv
          cases hq
          rcases inside_rad hr' c hc s' hs' hel with h | h
          · exact Or.inr (by rw [h])
          · left; rw [h3] at h; simp at h; subst h
            exact lookup_isSome_of_mem (v := XYExpr.gen 0) (List.mem_append_right _ (by simp))
        · simp at hv; obtain ⟨rfl, -⟩ := hv
          simp [Expr.children] at hc; subst hc
          rw [Expr.mem_subterms] at hs'; simp [Expr.allSub] at hs'; subst hs'; cases hel

end K1

end Risch.Route
