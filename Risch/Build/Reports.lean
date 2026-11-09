import Risch.Build.Rep

/-!
# ADR 0008, S5: the report statements

* **`report_undefined`** (signed off): a checked report of kind `undefined` (a zero argument, or a
  `logConst` claim with `κ = −1`) means `e` is defined in no exp/log structure (characteristic 0,
  `X′ = 1`).
* **`report_sound`** (signed off): every checked report's relation holds wherever `e` is defined,
  and the checked tower is regular.

Both walk the report's visits with Rep's invariant (`walk_rep`): the visited prefix embeds, and
the cited subterm's child has its computed value.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-- The successful outcomes of `checkReport`'s last step at the cited position `p` (after the
walk, the regularity check and `citable`), one per branch: the claim, the checked data, and the
computed kind. -/
inductive ReportChecked (sub : List Expr) (s : St) (p : ℕ) : Report → ReportKind → Prop
  | inv (b : Expr) : sub[p]? = some (.inv b) → s.get (posOf sub b) = some 0 →
      ReportChecked sub s p .undefined .undefined
  | zpow (b : Expr) (k : ℤ) : sub[p]? = some (.zpow b k) → k < 0 →
      s.get (posOf sub b) = some 0 → ReportChecked sub s p .undefined .undefined
  | log (b : Expr) : sub[p]? = some (.log b) → s.get (posOf sub b) = some 0 →
      ReportChecked sub s p .undefined .undefined
  | logConst (b : Expr) (vb : Lvl s.n) (N : ℕ) (k : List ℤ) (κ : ℚ) :
      sub[p]? = some (.log b) → s.get (posOf sub b) = some vb → N ≠ 0 → k.length = s.n →
      κ ≠ 1 → κ ≠ 0 → gcdL N k = 1 → vb ^ N = (κ : Lvl s.n) * radProd (vecOf k s.n) s.T.rad →
      ReportChecked sub s p (.logConst N k κ) (if κ = -1 then .undefined else .logConst)
  | expConst (b : Expr) (vb : Lvl s.n) (N : ℕ) (k : List ℤ) (q : ℚ) :
      sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb → N ≠ 0 → k.length = s.n →
      q ≠ 0 → gcdL N k = 1 → (N : Lvl s.n) * vb = (q : Lvl s.n) + combZ (vecOf k s.n) s.T.theta →
      ReportChecked sub s p (.expConst N k q) .expConst
  | expRoot (b : Expr) (vb : Lvl s.n) (N : ℕ) (k : List ℤ) (kind : ReportKind) :
      sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb → 2 ≤ N → k.length = s.n →
      gcdL N k = 1 → (N : Lvl s.n) * vb = combZ (vecOf k s.n) s.T.theta →
      kind = .rootOverLog ∨ kind = .expPair → ReportChecked sub s p (.expRoot N k) kind
  | logRoot (b : Expr) (vb : Lvl s.n) (N : ℕ) (k : List ℤ) :
      sub[p]? = some (.log b) → s.get (posOf sub b) = some vb → 2 ≤ N → k.length = s.n →
      gcdL N k = 1 → vb ≠ 0 → vb ^ N = radProd (vecOf k s.n) s.T.rad →
      ReportChecked sub s p (.logRoot N k) .logPair

set_option linter.unusedSimpArgs false in
/-- **What `checkReport` checked.** -/
theorem checkReport_ok {e : Expr} {w : ReportCert} {o : ReportOut} (h : checkReport e w = .ok o) :
    ∃ (s : St) (kind : ReportKind), walk e.subterms w.visit = .ok s ∧ IsRegularTower s.T ∧
      citable e.subterms s w.pos = true ∧ ReportChecked e.subterms s w.pos w.rep kind ∧
      o = ⟨s.n, s.T, s.val, w.pos, kind⟩ := by
  unfold checkReport at h
  cases hw : walk e.subterms w.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s =>
    simp only [hw, bind, Except.bind] at h
    by_cases hr : regularB s.T = true
    · by_cases hc : citable e.subterms s w.pos = true
      · simp only [hr, hc, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure] at h
        suffices H : ∃ kind, ReportChecked e.subterms s w.pos w.rep kind ∧
            o = ⟨s.n, s.T, s.val, w.pos, kind⟩ by
          obtain ⟨kind, h1, h2⟩ := H
          exact ⟨s, kind, rfl, (regularB_iff _).mp hr, hc, h1, h2⟩
        cases hn : e.subterms[w.pos]? with
        | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
        | some node =>
          simp only [hn] at h
          cases hrep : w.rep <;> cases node <;> simp only [hrep] at h
          all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
          case undefined.inv b =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              rename_i h0
              cases h
              exact ⟨_, .inv b hn (by rw [hb, not_not.mp h0]), rfl⟩
          case undefined.zpow b k =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              rename_i h0
              cases h
              exact ⟨_, .zpow b k hn h0.1 (by rw [hb, h0.2]), rfl⟩
          case undefined.log b =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              rename_i h0
              cases h
              exact ⟨_, .log b hn (by rw [hb, not_not.mp h0]), rfl⟩
          case logConst.log N k κ b =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              all_goals
                rename_i hs hid hκ
                simp only [not_or, ne_eq, not_not] at hs hid
                obtain ⟨h1, h2, h3, h4, h5⟩ := hs
                cases h
                have hc := ReportChecked.logConst b vb N k κ hn hb h1 h2 h3 h4 h5 hid
                first
                | (rw [if_pos hκ] at hc; exact ⟨_, hc, rfl⟩)
                | (rw [if_neg hκ] at hc; exact ⟨_, hc, rfl⟩)
          case expConst.exp N k q b =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              rename_i hs hid
              simp only [not_or, ne_eq, not_not] at hs hid
              obtain ⟨h1, h2, h3, h4⟩ := hs
              cases h
              exact ⟨_, .expConst b vb N k q hn hb h1 h2 h3 h4 hid, rfl⟩
          case expRoot.exp N k b =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              all_goals
                rename_i hs hid _
                simp only [not_or, ne_eq, not_not, not_lt] at hs hid
                obtain ⟨h1, h2, h3⟩ := hs
                cases h
                exact ⟨_, .expRoot b vb N k _ hn hb h1 h2 h3 hid (by simp), rfl⟩
          case logRoot.log N k b =>
            cases hb : s.get (posOf e.subterms b) with
            | none => simp [St.getE, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some vb =>
              simp only [St.getE, hb, bind, Except.bind, pure, Except.pure] at h
              split_ifs at h <;> (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
              rename_i hs hid
              simp only [not_or, ne_eq, not_not, not_lt] at hs hid
              obtain ⟨h1, h2, h3⟩ := hs
              cases h
              exact ⟨_, .logRoot b vb N k hn hb h1 h2 h3 hid.1 hid.2, rfl⟩
      · simp [hr, hc, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hr, throw, throwThe, MonadExceptOf.throw] at h

section Statements

variable {L : Type u} [Field L] [Differential L]

/-- `φ (∏ ρᵏ)` is `E` of `Σ k·φθ` under Rep's invariant. -/
theorem RepInv.rad {sub : List Expr} {S : ExpLog L} {X : L} {s : St} {φ : Lvl s.n →+* L}
    (h : RepInv sub S X s φ) (k : Fin s.n → ℤ) :
    φ (radProd k s.T.rad) = S.E (zcomb k fun j => φ (s.T.theta j)) := by
  rw [radProd_eq_zprod, map_zprod, S.E_zcomb _ fun j => (h.2.2.2 j).1]
  congr 1; funext j; exact ((h.2.2.2 j).2).symm

theorem RepInv.theta_mem {sub : List Expr} {S : ExpLog L} {X : L} {s : St} {φ : Lvl s.n →+* L}
    (h : RepInv sub S X s φ) : ∀ j, φ (s.T.theta j) ∈ S.A := fun j => (h.2.2.2 j).1

/-- **R-undefined (ADR 0008, signed off, as extended in v3 with the `κ = −1` rule; proved in
S5).** A checked report of kind `undefined`: `e` is defined in **no** exp/log structure (of
characteristic 0, with `X′ = 1`): a zero argument, or a `logConst` claim with `κ = −1`, which would
put `−1 = uᴺ/∏ρᵏ` in `P` (`div_mem_P`, `neg_one_not_mem_P`). -/
theorem report_undefined [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hk : o.kind = .undefined) (S : ExpLog L) (X : L)
    (hX : X′ = 1) : ¬ e.Defined S X := by
  intro hdef
  obtain ⟨s, kind, hw, hreg, -, hrc, rfl⟩ := checkReport_ok h
  obtain ⟨φ, hφ⟩ := walk_rep hX hdef hw hreg
  have hloc := (Expr.defined_iff S X e).mp hdef
  change kind = .undefined at hk
  generalize w.rep = r at hrc
  cases hrc with
  | inv b hn hb =>
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hl : b.eval S X ≠ 0 := hloc _ (List.mem_of_getElem? hn)
    rw [← hv, map_zero] at hl; exact hl rfl
  | zpow b k hn hk0 hb =>
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hl : k < 0 → b.eval S X ≠ 0 := hloc _ (List.mem_of_getElem? hn)
    rw [← hv, map_zero] at hl; exact hl hk0 rfl
  | log b hn hb =>
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hl : b.eval S X ∈ S.P := hloc _ (List.mem_of_getElem? hn)
    rw [← hv, map_zero] at hl; exact S.P_ne_zero _ hl rfl
  | logConst b vb N k κ hn hb h1 h2 h3 h4 h5 hid =>
    have hκ : κ = -1 := by
      by_contra hne; rw [if_neg hne] at hk; cases hk
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hP : b.eval S X ∈ S.P := hloc _ (List.mem_of_getElem? hn)
    have hrad := hφ.rad (vecOf k s.n)
    have hRP : φ (radProd (vecOf k s.n) s.T.rad) ∈ S.P := by
      rw [hrad]; exact S.E_mem _ (S.zcomb_mem _ hφ.theta_mem)
    have hpow := congrArg φ hid
    rw [map_pow, map_mul, map_ratCast, hv, hκ] at hpow
    have hdiv := S.div_mem_P (S.pow_mem_P hP N) hRP
    rw [hpow, Rat.cast_neg, Rat.cast_one, neg_one_mul, neg_div,
      div_self (S.P_ne_zero _ hRP)] at hdiv
    exact S.neg_one_not_mem_P hdiv
  | expConst => cases hk
  | expRoot _ _ _ _ _ _ _ _ _ _ _ hkind => rcases hkind with h' | h' <;> rw [h'] at hk <;> cases hk
  | logRoot => cases hk

/-- **R (ADR 0008, signed off; proved in S5).** A checked report's relation holds in every exp/log
structure in which `e` is defined: `logConst` gives a constant `c` with `E c = κ ≠ 1`;
`expConst` the factor `E q`, `q ≠ 0`; `expRoot` and `logRoot` an `N`-th power relation, `N ≥ 2`.
The checked tower is regular. -/
theorem report_sound [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) : IsRegularTower o.T ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X → o.Holds e w.rep S X := by
  obtain ⟨s, kind, hw, hreg, -, hrc, rfl⟩ := checkReport_ok h
  refine ⟨hreg, fun S X hX hdef => ?_⟩
  obtain ⟨φ, hφ⟩ := walk_rep hX hdef hw hreg
  have hloc := (Expr.defined_iff S X e).mp hdef
  refine ⟨φ, ⟨hφ.1, hφ.2.1, hφ.2.2.1⟩, ?_⟩
  change match w.rep, e.subterms.getD w.pos .x with
    | .logConst N k κ, .log b =>
        ∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧
          (N : L) * S.Lg (b.eval S X) = c + φ (combZ (vecOf k s.n) s.T.theta)
    | .expConst N k q, .exp b =>
        (q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ (radProd (vecOf k s.n) s.T.rad)
    | .expRoot N k, .exp b =>
        2 ≤ N ∧ (S.E (b.eval S X)) ^ N = φ (radProd (vecOf k s.n) s.T.rad)
    | .logRoot N k, .log b =>
        2 ≤ N ∧ (b.eval S X) ^ N = φ (radProd (vecOf k s.n) s.T.rad) ∧
          (N : L) * S.Lg (b.eval S X) = φ (combZ (vecOf k s.n) s.T.theta)
    | _, _ => True
  generalize w.rep = r at hrc ⊢
  cases hrc with
  | inv b hn hb => rw [getD_of_getElem? hn]; trivial
  | zpow b k hn hk0 hb => rw [getD_of_getElem? hn]; trivial
  | log b hn hb => rw [getD_of_getElem? hn]; trivial
  | logConst b vb N k κ hn hb h1 h2 h3 h4 h5 hid =>
    rw [getD_of_getElem? hn]
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hP : b.eval S X ∈ S.P := hloc _ (List.mem_of_getElem? hn)
    set u := b.eval S X
    set a := zcomb (vecOf k s.n) fun j => φ (s.T.theta j) with ha
    have haA : a ∈ S.A := S.zcomb_mem _ hφ.theta_mem
    have hcomb : φ (combZ (vecOf k s.n) s.T.theta) = a := by rw [combZ_eq_zcomb, map_zcomb]
    have hpow := congrArg φ hid
    rw [map_pow, map_mul, map_ratCast, hv, hφ.rad, ← ha] at hpow
    have hLA := S.Lg_mem u hP
    have hNA : (N : L) * S.Lg u ∈ S.A := by
      rw [← nsmul_eq_mul]; exact S.A.nsmul_mem hLA N
    refine ⟨(N : L) * S.Lg u - a, S.A.sub_mem hNA haA, ?_, ?_, by rw [hcomb]; ring⟩
    · have hE : S.E ((N : L) * S.Lg u - a) = κ := by
        rw [sub_eq_add_neg, S.E_add _ hNA _ (S.A.neg_mem haA),
          show (N : L) * S.Lg u = ((N : ℤ) • S.Lg u) by rw [natCast_zsmul, nsmul_eq_mul],
          S.E_zsmul hLA, S.E_Lg u hP, zpow_natCast, hpow,
          eq_inv_of_mul_eq_one_left (S.E_neg_mul haA)]
        have := S.P_ne_zero _ (S.E_mem a haA)
        field_simp
      have hd := S.deriv_E _ (S.A.sub_mem hNA haA)
      rw [hE, show ((κ : ℚ) : L)′ = 0 from derivation_ratCast _ κ] at hd
      have hκ0 : ((κ : ℚ) : L) ≠ 0 := by exact_mod_cast h4
      exact (mul_eq_zero.mp hd.symm).resolve_right hκ0
    · rw [sub_eq_add_neg, S.E_add _ hNA _ (S.A.neg_mem haA),
        show (N : L) * S.Lg u = ((N : ℤ) • S.Lg u) by rw [natCast_zsmul, nsmul_eq_mul],
        S.E_zsmul hLA, S.E_Lg u hP, zpow_natCast, hpow,
        eq_inv_of_mul_eq_one_left (S.E_neg_mul haA)]
      have := S.P_ne_zero _ (S.E_mem a haA)
      field_simp
  | expConst b vb N k q hn hb h1 h2 h3 h4 hid =>
    rw [getD_of_getElem? hn]
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hA : b.eval S X ∈ S.A := hloc _ (List.mem_of_getElem? hn)
    have haA : (zcomb (vecOf k s.n) fun j => φ (s.T.theta j)) ∈ S.A := S.zcomb_mem _ hφ.theta_mem
    have hlin := congrArg φ hid
    rw [map_mul, map_natCast, map_add, map_ratCast, hv, combZ_eq_zcomb, map_zcomb] at hlin
    have hqA : ((q : ℚ) : L) ∈ S.A := by
      have : ((q : ℚ) : L) = (N : L) * b.eval S X - zcomb (vecOf k s.n) fun j => φ (s.T.theta j) := by
        rw [hlin]; ring
      rw [this, ← nsmul_eq_mul]
      exact S.A.sub_mem (S.A.nsmul_mem hA N) haA
    refine ⟨hqA, ?_⟩
    rw [hφ.rad, ← S.E_add _ hqA _ haA, ← hlin, ← nsmul_eq_mul, ← natCast_zsmul, S.E_zsmul hA,
      zpow_natCast]
  | expRoot b vb N k kind' hn hb h1 h2 h3 hid _ =>
    rw [getD_of_getElem? hn]
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hA : b.eval S X ∈ S.A := hloc _ (List.mem_of_getElem? hn)
    have hlin := congrArg φ hid
    rw [map_mul, map_natCast, hv, combZ_eq_zcomb, map_zcomb] at hlin
    refine ⟨h1, ?_⟩
    rw [hφ.rad, ← hlin, ← nsmul_eq_mul, ← natCast_zsmul, S.E_zsmul hA, zpow_natCast]
  | logRoot b vb N k hn hb h1 h2 h3 h0 hid =>
    rw [getD_of_getElem? hn]
    have hv := hφ.child hn (by simp [Expr.children]) hb
    have hP : b.eval S X ∈ S.P := hloc _ (List.mem_of_getElem? hn)
    have hpow := congrArg φ hid
    rw [map_pow, hv] at hpow
    refine ⟨h1, hpow, ?_⟩
    rw [← S.Lg_pow hP, hpow, hφ.rad, S.Lg_E _ (S.zcomb_mem _ hφ.theta_mem), combZ_eq_zcomb,
      map_zcomb]

end Statements

end Risch.Build
