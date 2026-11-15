import Risch.NonVac.Walk

/-!
# ADR 0030, M4: S6, conservativity over ADR 0008

**S6 (`repOf_modelCheck`, signed off).** Every Rep certificate ADR 0008's checker accepts is, read
through `ofAnn`, accepted by `modelCheck`.

The proof embeds an ADR 0008 state as a model-checker state with no roots (`ofSt`: every value
`v` becomes `Val.const 0 v`), shows that each successful ADR 0008 visit is matched by `mvisit`
(`mvisit_ofSt`), and lifts this along the walk. With no roots, the value ring is `Lvl n` itself:
`Val.const 0` turns `+`, `·`, `−`, powers and inverses into the value-ring operations
(`add_const0` …), and `pure?` reads back the value.
-/

namespace Risch.NonVac

open Risch Risch.Build

/-! ## The value ring with no roots -/

section NoRoots

variable {n : ℕ}

theorem const0 (c : Lvl n) : Val.const 0 c = if c = 0 then [] else [([], c)] := by
  simp [Val.const, Val.norm, Val.ins]

theorem norm_const0 (c : Lvl n) : Val.norm (Val.const 0 c) = Val.const 0 c := by
  rw [const0]; split_ifs <;> simp [Val.norm, Val.ins, *]

theorem add_const0 (a b : Lvl n) :
    Val.add (Val.const 0 a) (Val.const 0 b) = Val.const 0 (a + b) := by
  rw [const0, const0, const0]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [Val.add, Val.norm, ha, hb]
  · simp [Val.add, Val.norm, Val.ins, ha, hb]
  · simp [Val.add, Val.norm, Val.ins, ha, hb]
  · by_cases hab : a + b = 0
    · simp [Val.add, Val.norm, Val.ins, ha, hb, hab]
    · simp [Val.add, Val.norm, Val.ins, ha, hb, hab]

theorem neg_const0 (a : Lvl n) : Val.neg (Val.const 0 a) = Val.const 0 (-a) := by
  rw [const0, const0]; by_cases ha : a = 0 <;> simp [Val.neg, ha]

theorem mul_const0 (a b : Lvl n) :
    Val.mul [] (Val.const 0 a) (Val.const 0 b) = Val.const 0 (a * b) := by
  rw [const0, const0, const0]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [Val.mul, Val.norm, ha, hb]
  · simp [Val.mul, Val.norm, ha, hb]
  · simp [Val.mul, Val.norm, ha, hb]
  · simp [Val.mul, Val.norm, Val.ins, Val.reduceMono, ha, hb]

theorem one_eq_const0 : (Val.one 0 : Val n) = Val.const 0 1 := by
  rw [const0]; simp [Val.one]

theorem pow_const0 (a : Lvl n) (k : ℕ) : Val.pow [] 0 (Val.const 0 a) k = Val.const 0 (a ^ k) := by
  unfold Val.pow
  induction k with
  | zero => simp [one_eq_const0]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, mul_const0,
      pow_succ]

theorem pure_const0 (a : Lvl n) : (Val.const 0 a).pure? = some a := by
  rw [const0]; split_ifs with ha
  · simp [Val.pure?, ha]
  · simp [Val.pure?]

theorem invCand_const0 {a : Lvl n} (ha : a ≠ 0) :
    Val.invCand [] 0 (Val.const 0 a) = some [([], a⁻¹)] := by
  rw [const0, ite_eq_right_iff.mpr (fun h => absurd h ha)]; simp [Val.invCand, ha]

theorem inv_check_const0 {a : Lvl n} (ha : a ≠ 0) :
    Val.mul [] (Val.const 0 a) [([], a⁻¹)] = Val.one 0 := by
  have : ([([], a⁻¹)] : Val n) = Val.const 0 a⁻¹ := by
    rw [const0, ite_eq_right_iff.mpr (fun h => absurd h (inv_ne_zero ha))]
  rw [this, mul_const0, mul_inv_cancel₀ ha, one_eq_const0]

theorem liftVal_const0 (a : Lvl n) : MSt.liftVal (Val.const 0 a) = Val.const 0 (Lvl.up a) := by
  rw [const0, const0]
  by_cases ha : a = 0
  · simp [MSt.liftVal, ha]
  · have : Lvl.up a ≠ 0 := (map_ne_zero _).mpr ha
    simp [MSt.liftVal, ha, this]

end NoRoots

/-! ## ADR 0008's states as model-checker states -/

/-- An ADR 0008 state with no roots (reducible, so `(ofSt s).n` is `s.n` for `rw`). -/
abbrev ofSt (s : St) : MSt := ⟨s.n, s.T, 0, [], [], s.val.map fun pv => (pv.1, Val.const 0 pv.2)⟩

theorem get_ofSt (s : St) (q : ℕ) : (ofSt s).get q = (s.get q).map (Val.const 0) := by
  simp only [MSt.get, St.get, ofSt, List.find?_map, Option.map_map]
  rfl

theorem ofSt_set (s : St) (p : ℕ) (v : Lvl s.n) :
    ofSt (s.set p v) = (ofSt s).set p (Val.const 0 v) := by
  simp [ofSt, St.set, MSt.set]

theorem ofSt_push (s : St) (st : Step s.n) (p : ℕ) : ofSt (s.push st p) = (ofSt s).push st p := by
  simp only [ofSt, St.push, MSt.push, List.map_append, List.map_map, List.map_nil, List.map_cons]
  congr 2
  congr 1; funext pv; simp [liftVal_const0]

set_option linter.unusedSimpArgs false in
/-- **Every successful ADR 0008 visit is matched by the model checker.** -/
theorem mvisit_ofSt {sub : List Expr} {s s' : St} {p : ℕ} {a : Ann}
    (h : visitOne sub s p a = .ok s') : mvisit sub (ofSt s) p (ofAnn a) = .ok (ofSt s') := by
  unfold visitOne at h
  by_cases hv : (s.get p).isSome
  · simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
  · simp only [hv, Bool.false_eq_true, ite_false] at h
    have hv' : ((ofSt s).get p).isSome = false := by rw [get_ofSt, Option.isSome_map]; simpa using hv
    unfold mvisit
    simp only [hv', Bool.false_eq_true, ite_false]
    cases hn : sub[p]? with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
    | some node =>
      simp only [hn] at h ⊢
      cases node <;> cases a
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h; done)
      case x.plain => cases h; simp [ofAnn, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case rat.plain q => cases h; simp [ofAnn, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case add.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [St.getE, hb, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        cases h
        simp [ofAnn, get_ofSt, hb, hc, add_const0, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case mul.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [St.getE, hb, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        cases h
        simp [ofAnn, get_ofSt, hb, hc, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
        rw [mul_const0]
      case neg.plain b =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        cases h
        simp [ofAnn, get_ofSt, hb, neg_const0, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case inv.plain b =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        rename_i vb
        split_ifs at h with h0
        cases h
        simp only [ofAnn, get_ofSt, hb, Option.map_some, invCand_const0 h0, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
        have hlen : (([([], vb⁻¹)] : Val s.n).all fun t => t.1.length = 0) = true := by simp
        simp only [hlen, Bool.not_true, Bool.false_eq_true, ite_false, inv_check_const0 h0,
          ite_true]
        rw [const0, ite_eq_right_iff.mpr (fun h => absurd h (inv_ne_zero h0))]
      case zpow.plain b k =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        rename_i vb
        split_ifs at h with h0
        cases h
        by_cases hk : 0 ≤ k
        · simp [ofAnn, get_ofSt, hb, hk, pow_const0, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
          rw [← zpow_natCast, Int.toNat_of_nonneg hk]
        · have hv0 : vb ≠ 0 := fun h => h0 ⟨by omega, h⟩
          simp [ofAnn, get_ofSt, hb, hk, invCand_const0 hv0, inv_check_const0 hv0, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
          have e : ([([], vb⁻¹)] : Val s.n) = Val.const 0 vb⁻¹ := by
            rw [const0, ite_eq_right_iff.mpr (fun h => absurd h (inv_ne_zero hv0))]
          have hk' : k = -(k.natAbs : ℤ) := by omega
          rw [e, pow_const0, inv_pow, ← zpow_natCast, ← zpow_neg, ← hk']
      case exp.gen b =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        cases h
        simp [ofAnn, get_ofSt, hb, pure_const0, ofSt_push, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case log.gen b =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        rename_i vb
        split_ifs at h with h0
        cases h
        simp [ofAnn, get_ofSt, hb, pure_const0, h0, ofSt_push, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case exp.rw b N k =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        rename_i vb
        split_ifs at h with h1 h2 h3
        cases h
        simp [ofAnn, get_ofSt, hb, pure_const0, h2, h3, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      case log.rw b N k =>
        cases hb : s.get (posOf sub b) <;> simp [St.getE, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h
        rename_i vb
        split_ifs at h with h1 h2 h3
        cases h
        simp [ofAnn, get_ofSt, hb, pure_const0, h2, h3, ofSt_set, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- The walk, lifted. -/
theorem mwalk_ofSt {sub : List Expr} : ∀ (vs : List (ℕ × Ann)) (s₀ s : St),
    vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) s₀ = .ok s →
      (vs.map fun pa => (pa.1, ofAnn pa.2)).foldlM (fun s pa => mvisit sub s pa.1 pa.2)
        (ofSt s₀) = .ok (ofSt s)
  | [], s₀, s, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | pa :: vs, s₀, s, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases h1 : visitOne sub s₀ pa.1 pa.2 with
    | error m => rw [h1] at h; cases h
    | ok s₁ =>
      rw [h1] at h
      simp only [List.map_cons, List.foldlM_cons, bind, Except.bind, mvisit_ofSt h1]
      exact mwalk_ofSt vs s₁ s h

/-- **S6 (conservativity over ADR 0008; signed off, ADR 0030 Appendix A).** Every certificate ADR
0008's `repOf` accepts is accepted, read through `ofAnn`: the new checker loses nothing. -/
theorem repOf_modelCheck {e : Expr} {c : RepCert} {o : RepOut} (h : repOf e c = .ok o) :
    modelCheck e ⟨c.visit.map fun pa => (pa.1, ofAnn pa.2)⟩ = true := by
  unfold repOf at h
  cases hw : walk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s =>
    simp only [hw, bind, Except.bind] at h
    split_ifs at h with hlen hreg
    have hm : mwalk e.subterms (c.visit.map fun pa => (pa.1, ofAnn pa.2)) = .ok (ofSt s) :=
      mwalk_ofSt c.visit St.init s hw
    unfold modelCheck modelCheckE
    simp only [hm, bind, Except.bind]
    have hlen' : (ofSt s).val.length = e.subterms.length := by simpa [ofSt] using hlen
    simp [hlen', hreg, pure, Except.pure]

end Risch.NonVac
