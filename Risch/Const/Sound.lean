import Risch.Const.Defs
import Risch.Const.Spec

/-!
# ADR 0026, part C: the statements KC2–KC8 (S3)

Statements signed off in ADR 0026 (draft v2.1, Appendix A, part C), verbatim, with their proofs.
KC1 (`walkC_sound`) is `Risch/Const/Spec.lean`.
-/

set_option linter.unusedSectionVars false

namespace Risch.Const

open Risch Risch.Build Risch.Interval
open scoped Differential

/-! ## Body equations (KC5, KC7) -/

/-- `buildC`'s loop visits its list in order, after the accumulated visits. -/
theorem buildC_go_rep (sub : List Expr) :
    ∀ (ps : List ℕ) (s : St) (acc : List (ℕ × Ann)) (c : RepCert),
      buildC.go sub ps s acc = .rep c → c.visit.map Prod.fst = acc.map Prod.fst ++ ps
  | [], s, acc, c, h => by
    simp only [buildC.go, BuildOut.rep.injEq] at h
    subst h; simp
  | p :: ps, s, acc, c, h => by
    simp only [buildC.go] at h
    split at h
    · cases h
    · cases h
    · split at h
      · rw [buildC_go_rep sub ps _ _ c h]; simp
      · cases h

/-! ## Closed expressions read the same at every point (for KC4) -/

theorem realValAt_closed {a : Expr} (h : closedB a = true) (r r' : ℝ) :
    realValAt r a = realValAt r' a := by
  induction a with
  | x => simp [closedB] at h
  | rat q => rfl
  | add a b iha ihb =>
    simp only [closedB, Bool.and_eq_true] at h
    simp only [realValAt, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [closedB, Bool.and_eq_true] at h
    simp only [realValAt, iha h.1, ihb h.2]
  | neg a ih => simp only [realValAt, ih h]
  | inv a ih => simp only [realValAt, ih h]
  | zpow a k ih => simp only [realValAt, ih h]
  | exp a ih => simp only [realValAt, ih h]
  | log a ih => simp only [realValAt, ih h]

theorem realHoldsAt_closed {c : Expr.Cond} (h : closedB (condArg c) = true) (r r' : ℝ)
    (hc : c.RealHoldsAt r) : c.RealHoldsAt r' := by
  cases c with
  | nonzero a =>
    simp only [condArg] at h
    simp only [Expr.Cond.RealHoldsAt] at hc ⊢; rwa [realValAt_closed h r' r]
  | logArg a =>
    simp only [condArg] at h
    simp only [Expr.Cond.RealHoldsAt] at hc ⊢; rwa [realValAt_closed h r' r]
  | expArg a => trivial

/-! ## KC2: structural conditions, one lemma per rule -/

section Structural

variable {L : Type} [Field L] [Differential L] (S : ExpLog L) (X : L)

/-- `E` of an integer combination of logs is the product of powers (a list form). -/
theorem E_sum_zsmul_Lg (l : List (ℤ × L)) (hl : ∀ zp ∈ l, zp.2 ∈ S.P) :
    (l.map fun zp => zp.1 • S.Lg zp.2).sum ∈ S.A ∧
      S.E (l.map fun zp => zp.1 • S.Lg zp.2).sum = (l.map fun zp => zp.2 ^ zp.1).prod := by
  induction l with
  | nil => exact ⟨S.A.zero_mem, by simp [S.E_zero]⟩
  | cons zp l ih =>
    have hp := hl zp (List.mem_cons_self ..)
    obtain ⟨hA, hE⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hz : zp.1 • S.Lg zp.2 ∈ S.A := S.A.zsmul_mem (S.Lg_mem _ hp) _
    refine ⟨by simpa using S.A.add_mem hz hA, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [S.E_add _ hz _ hA, hE, ExpLog.E_zsmul S (S.Lg_mem _ hp), S.E_Lg _ hp]

/-- **Rule `rat`.** -/
theorem nz_rat [CharZero L] {q : ℚ} (h : q ≠ 0) : ((Expr.rat q).eval S X) ≠ 0 := by
  simpa [Expr.eval] using h

/-- **Rule `exp`.** `E a ∈ P`, and `P ∌ 0`. -/
theorem nz_exp {a : Expr} (hd : (Expr.exp a).Defined S X) : (Expr.exp a).eval S X ≠ 0 :=
  S.P_ne_zero _ (S.E_mem _ hd.2)

/-- **Rule `inv`** (review N-2): defined ⟹ the argument is nonzero. -/
theorem nz_inv {a : Expr} (hd : (Expr.inv a).Defined S X) : (Expr.inv a).eval S X ≠ 0 :=
  inv_ne_zero hd.2

/-- **Rule `E b + 1`**: `E b ≠ −1` (`neg_one_not_mem_P`). -/
theorem nz_exp_add_one [CharZero L] {b : Expr} (hb : (Expr.exp b).Defined S X) :
    S.E (b.eval S X) + 1 ≠ 0 := by
  intro h
  apply S.neg_one_not_mem_P
  rw [show (-1 : L) = S.E (b.eval S X) by linear_combination -h]
  exact S.E_mem _ hb.2

/-- **Rule `E q − 1`, `q ≠ 0`**: `E q = 1 = E 0` would give `q = 0` (`Lg_E`). -/
theorem nz_exp_sub_one [CharZero L] {q : ℚ} (hq : q ≠ 0) (hA : (q : L) ∈ S.A) :
    S.E (q : L) + (-1 : ℚ) ≠ 0 := by
  intro h
  have h1 : S.E (q : L) = S.E 0 := by rw [S.E_zero]; push_cast at h; linear_combination h
  have := congrArg S.Lg h1
  rw [S.Lg_E _ hA, S.Lg_E _ S.A.zero_mem] at this
  exact hq (by exact_mod_cast this)

/-- The common denominator of `logLinNZ` clears every coefficient. -/
theorem den_dvd_foldl_lcm (l : List (ℚ × ℚ)) :
    ∀ (acc : ℕ), acc ∣ l.foldl (fun acc rk => Nat.lcm acc rk.1.den) acc ∧
      ∀ rk ∈ l, rk.1.den ∣ l.foldl (fun acc rk => Nat.lcm acc rk.1.den) acc := by
  induction l with
  | nil => intro acc; simp
  | cons rk l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (Nat.lcm acc rk.1.den)
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, ?_⟩
    intro rk' hrk'
    rcases List.mem_cons.mp hrk' with rfl | hrk'
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 rk' hrk'

/-- **Rule `logLinNZ`.** `Σ rᵢ·Lg κᵢ ≠ 0` when every `κᵢ ∈ P` and `∏ κᵢ^{N·rᵢ} ≠ 1` (`N` the
common denominator): otherwise `E(N·Σ) = ∏ κᵢ^{N·rᵢ} = E 0 = 1`. -/
theorem nz_logLin [CharZero L] (l : List (ℚ × ℚ)) (hP : ∀ rk ∈ l, ((rk.2 : ℚ) : L) ∈ S.P)
    (h : logLinNZ l = true) : (l.map fun rk => (rk.1 : L) * S.Lg (rk.2 : L)).sum ≠ 0 := by
  intro h0
  set N : ℕ := l.foldl (fun acc rk => Nat.lcm acc rk.1.den) 1 with hN
  have hden : ∀ rk ∈ l, ((N : ℚ) * rk.1).den = 1 := by
    intro rk hrk
    obtain ⟨m, hm⟩ := (den_dvd_foldl_lcm l 1).2 rk hrk
    rw [← hN] at hm
    have : (N : ℚ) * rk.1 = (m * rk.1.num : ℤ) := by
      rw [hm]; push_cast
      rw [mul_comm (rk.1.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    rw [this]; exact Rat.den_intCast _
  have hcast : ∀ rk ∈ l, ((((N : ℚ) * rk.1).num : ℤ) : L) = (N : L) * (rk.1 : L) := by
    intro rk hrk
    have : ((((N : ℚ) * rk.1).num : ℤ) : ℚ) = (N : ℚ) * rk.1 := by
      exact (Rat.den_eq_one_iff _).mp (hden rk hrk)
    exact_mod_cast congrArg (fun q : ℚ => (q : L)) this
  let lz : List (ℤ × L) := l.map fun rk => (((N : ℚ) * rk.1).num, ((rk.2 : ℚ) : L))
  obtain ⟨-, hE⟩ := E_sum_zsmul_Lg S lz (by
    intro zp hzp
    obtain ⟨rk, hrk, rfl⟩ := List.mem_map.mp hzp
    exact hP rk hrk)
  have hsum : (lz.map fun zp => zp.1 • S.Lg zp.2).sum =
      (N : L) * (l.map fun rk => (rk.1 : L) * S.Lg (rk.2 : L)).sum := by
    simp only [lz, List.map_map, Function.comp_def, zsmul_eq_mul, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun rk hrk => ?_)
    rw [hcast rk hrk]; ring
  rw [hsum, h0, mul_zero, S.E_zero] at hE
  have hprod : ((l.map fun rk => rk.2 ^ ((N : ℚ) * rk.1).num).prod : ℚ) = 1 := by
    have : (((l.map fun rk => rk.2 ^ ((N : ℚ) * rk.1).num).prod : ℚ) : L) = 1 := by
      rw [hE]; simp [lz, List.map_map, Function.comp_def, Rat.cast_list_prod]
    exact_mod_cast this
  unfold logLinNZ at h
  simp only [← hN, ne_eq, decide_eq_true_eq] at h
  exact h hprod

omit [Differential L] in
theorem sum_map_neg' {α : Type} (l : List α) (f : α → L) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **`logLin?` reads its expression**: a rational linear form in `Lg` of rationals, each in `P`
where the expression is defined. -/
theorem logLin_eval [CharZero L] (a : Expr) : ∀ l, logLin? a = some l → a.Defined S X →
    a.eval S X = (l.map fun rk => (rk.1 : L) * S.Lg (rk.2 : L)).sum ∧
      ∀ rk ∈ l, ((rk.2 : ℚ) : L) ∈ S.P := by
  fun_induction logLin? a with
  | case1 κ =>
    intro l h hd
    simp only [Option.some.injEq] at h; subst h
    exact ⟨by simp [Expr.eval], by simpa [Expr.eval] using hd.2⟩
  | case2 a b iha ihb =>
    intro l h hd
    cases ha : logLin? a <;> cases hb : logLin? b <;> simp [ha, hb] at h
    rename_i la lb; subst h
    obtain ⟨ea, pa⟩ := iha la ha hd.1
    obtain ⟨eb, pb⟩ := ihb lb hb hd.2
    refine ⟨by simp [Expr.eval, ea, eb], fun rk hrk => ?_⟩
    rcases List.mem_append.mp hrk with h | h
    · exact pa rk h
    · exact pb rk h
  | case3 a ih =>
    intro l h hd
    cases ha : logLin? a <;> simp [ha] at h
    rename_i la; subst h
    obtain ⟨ea, pa⟩ := ih la ha hd
    refine ⟨?_, fun rk hrk => ?_⟩
    · simp only [Expr.eval, ea, List.map_map, Function.comp_def, Rat.cast_neg, neg_mul]
      rw [sum_map_neg']
    · obtain ⟨rk0, hrk0, rfl⟩ := List.mem_map.mp hrk; exact pa rk0 hrk0
  | case4 q a ih =>
    intro l h hd
    cases ha : logLin? a <;> simp [ha] at h
    rename_i la; subst h
    obtain ⟨ea, pa⟩ := ih la ha hd.2
    refine ⟨?_, fun rk hrk => ?_⟩
    · simp only [Expr.eval, ea, List.map_map, Function.comp_def, Rat.cast_mul, mul_assoc]
      rw [← List.sum_map_mul_left]
    · obtain ⟨rk0, hrk0, rfl⟩ := List.mem_map.mp hrk; exact pa rk0 hrk0
  | case5 => intro l h; simp at h

/-- **Rule `nzB`** (all its arms: `rat`, `mul`, `neg`, `inv`, `zpow`, `exp`, `E b + 1`, `E q − 1`
for `q ≠ 0`, and `logLinNZ`): nonzero wherever defined. -/
theorem nzB_sound [CharZero L] (a : Expr) : nzB a = true → a.Defined S X → a.eval S X ≠ 0 := by
  fun_induction nzB a with
  | case1 q => intro h _; exact nz_rat S X (by simpa using h)
  | case2 a b iha ihb =>
    intro h hd
    simp only [Bool.and_eq_true] at h
    exact mul_ne_zero (iha h.1 hd.1) (ihb h.2 hd.2)
  | case3 a ih => intro h hd; simpa [Expr.eval] using ih h hd
  | case4 a => intro _ hd; exact nz_inv S X hd
  | case5 a k ih =>
    intro h hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Expr.eval]
    rcases h with hk | h
    · exact zpow_ne_zero _ (hd.2 hk)
    · exact zpow_ne_zero _ (ih h hd.1)
  | case6 a => intro _ hd; exact nz_exp S X hd
  | case7 r b =>
    intro h hd
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    simp only [Expr.eval]
    rcases h with rfl | ⟨rfl, hb⟩
    · rw [add_comm]; push_cast; exact nz_exp_add_one S X hd.2
    · cases b with
      | rat q =>
        simp only [decide_eq_true_eq] at hb
        have hA : ((q : ℚ) : L) ∈ S.A := by simpa [Expr.eval] using hd.2.2
        rw [add_comm]; simpa [Expr.eval] using nz_exp_sub_one S hb hA
      | _ => simp at hb
  | case8 b r =>
    intro h hd
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    simp only [Expr.eval]
    rcases h with rfl | ⟨rfl, hb⟩
    · push_cast; exact nz_exp_add_one S X hd.1
    · cases b with
      | rat q =>
        simp only [decide_eq_true_eq] at hb
        have hA : ((q : ℚ) : L) ∈ S.A := by simpa [Expr.eval] using hd.1.2
        simpa [Expr.eval] using nz_exp_sub_one S hb hA
      | _ => simp at hb
  | case9 a _ _ _ _ _ _ _ _ l hl =>
    intro h hd
    obtain ⟨ea, pa⟩ := logLin_eval S X a l hl hd
    rw [ea]; exact nz_logLin S l pa h
  | case10 => intro h; simp at h

/-- **Rule `inPB`**: `E a ∈ P` wherever defined. -/
theorem inPB_sound (a : Expr) (h : inPB a = true) (hd : a.Defined S X) : a.eval S X ∈ S.P := by
  cases a with
  | exp b => exact S.E_mem _ hd.2
  | _ => simp [inPB] at h

/-- **Rule `inAB`**: `Lg u ∈ A`, closed under `+`, `−` and integer multiples, and `0 ∈ A`. -/
theorem inAB_sound (a : Expr) : inAB a = true → a.Defined S X → a.eval S X ∈ S.A := by
  fun_induction inAB a with
  | case1 a => intro _ hd; exact S.Lg_mem _ hd.2
  | case2 a b iha ihb =>
    intro h hd
    simp only [Bool.and_eq_true] at h
    exact S.A.add_mem (iha h.1 hd.1) (ihb h.2 hd.2)
  | case3 a ih => intro h hd; exact S.A.neg_mem (ih h hd)
  | case4 q a ih =>
    intro h hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hq : (q : L) = ((q.num : ℤ) : L) := by
      have h' : ((q.num : ℤ) : ℚ) = q := (Rat.den_eq_one_iff q).mp h.1
      rw [← Rat.cast_intCast, h']
    simp only [Expr.eval, hq, ← zsmul_eq_mul]
    exact S.A.zsmul_mem (ih h.2 hd.2) _
  | case5 q =>
    intro h _
    simp only [beq_iff_eq] at h; subst h
    simp [Expr.eval]
  | case6 => intro h; simp at h

end Structural

/-! ## KC2 -/

section KC2

variable {L : Type} [Field L] [Differential L]

/-- **KC2 (structural conditions).** A structural condition holds in every structure
(characteristic 0) where its argument is defined. *Plan: `nzB` by cases: `E ∈ P`, `P_ne_zero`;
`E b + 1 ≠ 0` by `neg_one_not_mem_P`; `E q ≠ 1` for `q ≠ 0` by `Lg_E`; `logLinNZ` by `E_add`
(`E(Σ kᵢ Lg κᵢ) = ∏ κᵢ^{kᵢ}`) and `E 0 = 1`; `inPB` by `E_mem`; `inAB` by `Lg_mem` and the
subgroup laws.* -/
theorem structOK_sound [CharZero L] (S : ExpLog L) (X : L) (c : Expr.Cond)
    (h : structOK c = true) (hd : (condArg c).Defined S X) : c.Holds S X := by
  cases c with
  | nonzero a => exact nzB_sound S X a h hd
  | logArg a => exact inPB_sound S X a h hd
  | expArg a => exact inAB_sound S X a h hd

end KC2

/-! ## Conditions of subterms (for KC3) -/

theorem condOf_arg {s : Expr} {cd : Expr.Cond} (h : Expr.condOf s = some cd) :
    condArg cd ∈ s.children ∧ (condArg cd).size < s.size := by
  cases s with
  | inv a => simp [Expr.condOf] at h; subst h; simp [condArg, Expr.children, Expr.size]
  | zpow a k =>
    simp only [Expr.condOf] at h; split_ifs at h; cases h
    simp [condArg, Expr.children, Expr.size]
  | exp a => simp [Expr.condOf] at h; subst h; simp [condArg, Expr.children, Expr.size]
  | log a => simp [Expr.condOf] at h; subst h; simp [condArg, Expr.children, Expr.size]
  | _ => simp [Expr.condOf] at h

theorem mem_conditions {G : Expr} {cd : Expr.Cond} :
    cd ∈ G.conditions ↔ ∃ s ∈ G.allSub, Expr.condOf s = some cd := by
  rw [Expr.conditions_eq, List.mem_filterMap]
  simp only [Expr.mem_subterms]

theorem conditions_mono {a G : Expr} (ha : a ∈ G.allSub) {cd : Expr.Cond}
    (h : cd ∈ a.conditions) : cd ∈ G.conditions := by
  obtain ⟨s, hs, hc⟩ := mem_conditions.mp h
  exact mem_conditions.mpr ⟨s, Expr.allSub_trans hs ha, hc⟩

theorem condArg_mem {G : Expr} {cd : Expr.Cond} (h : cd ∈ G.conditions) :
    condArg cd ∈ G.allSub := by
  obtain ⟨s, hs, hc⟩ := mem_conditions.mp h
  exact Expr.allSub_trans (Expr.child_mem_allSub (condOf_arg hc).1) hs

theorem condArg_size_lt {a : Expr} {cd : Expr.Cond} (h : cd ∈ a.conditions) :
    (condArg cd).size < a.size := by
  obtain ⟨s, hs, hc⟩ := mem_conditions.mp h
  exact (condOf_arg hc).2.trans_le (Expr.size_le_of_mem_allSub hs)

section Defined

variable {L : Type} [Field L] [Differential L]

/-- **`G`'s conditions hold** once its non-structural ones do: a structural condition holds by KC2,
whose hypothesis (its argument defined) is a set of conditions of `G` on smaller arguments. -/
theorem conditions_hold [CharZero L] (S : ExpLog L) (X : L) (e G : Expr)
    (hyp : ∀ cd ∈ G.conditions, classify e cd ≠ .structural → cd.Holds S X) :
    ∀ cd ∈ G.conditions, cd.Holds S X := by
  suffices ∀ n, ∀ cd ∈ G.conditions, (condArg cd).size < n → cd.Holds S X from
    fun cd hcd => this _ cd hcd (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro cd _ h; omega
  | succ n ih =>
    intro cd hcd hn
    by_cases hc : classify e cd = .structural
    · have hs : structOK cd = true := by
        unfold classify at hc
        split_ifs at hc with h1 h2
        exact h2
      refine structOK_sound S X cd hs ((Expr.defined_iff_conditions S X _).mpr ?_)
      intro cd' hcd'
      exact ih cd' (conditions_mono (condArg_mem hcd) hcd')
        (by have := condArg_size_lt hcd'; omega)
    · exact hyp cd hcd hc

end Defined

/-! ## Statements KC4, KC5, KC7, KC8 -/

section Statements

variable {L : Type} [Field L] [Differential L]

/-- **KC3 (soundness of the run).** In every structure (characteristic 0, `X′ = 1`) where `e` is
defined, the answer holds. *Plan: `G` is defined: its conditions are `fromE` (from `he`),
structural (KC2, by induction on subterm size: a structural condition's argument's own conditions
are earlier conditions of `G`), or hypotheses; then KC1 on `e + G` and
`(G.eval)′ = ψ(D vG) = ψ(ve) = e.eval`.* -/
theorem integrateC_sound [CharZero L] (e G : Expr) (x₀ : ℚ) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (he : e.Defined S X) : (integrateC e G x₀).Holds S X := by
  have hmem : ∀ a, a ∈ (Expr.add e G).subterms → (Expr.add e G).subterms.getD
      ((Expr.add e G).subterms.idxOf a) .x = a := fun a ha =>
    getD_of_getElem? (getElem?_posOf ha)
  have heS : e ∈ (Expr.add e G).subterms :=
    Expr.mem_subterms.mpr (Expr.allSub_trans (Expr.mem_allSub_self e)
      (Expr.child_mem_allSub (by simp [Expr.children])))
  have hGS : G ∈ (Expr.add e G).subterms :=
    Expr.mem_subterms.mpr (Expr.allSub_trans (Expr.mem_allSub_self G)
      (Expr.child_mem_allSub (by simp [Expr.children])))
  cases hint : integrateC e G x₀ with
  | refused w => trivial
  | integral c s hw hid hfam p hsample =>
    simp only [IntResultC.Holds]
    intro hopen hreal
    have hG : G.Defined S X := by
      rw [Expr.defined_iff_conditions]
      refine conditions_hold S X e G (fun cd hcd hns => ?_)
      cases hk : classify e cd with
      | structural => exact absurd hk hns
      | fromE =>
        have hce : cd ∈ e.conditions := by
          unfold classify at hk; split_ifs at hk with h1; exact h1
        exact (Expr.defined_iff_conditions S X e).mp he cd hce
      | realOnly => exact hreal cd (by simp [sideConds, List.mem_filter, hcd, hk])
      | openC => exact hopen cd (by simp [sideConds, List.mem_filter, hcd, hk])
    obtain ⟨A, ψ, hD, hval⟩ := walkC_sound (Expr.add e G) c.visit s hw S X hX ⟨he, hG⟩
    obtain ⟨ve, vG, hve, hvG, hDv⟩ := hid
    obtain ⟨he', hev⟩ := hval _ (St.mem_val_of_get hve)
    obtain ⟨hG', hGv⟩ := hval _ (St.mem_val_of_get hvG)
    rw [hmem e heS] at hev
    rw [hmem G hGS] at hGv
    obtain ⟨hD', hDψ⟩ := hD vG hG'
    have : (⟨s.T.D vG, hD'⟩ : A) = ⟨ve, he'⟩ := Subtype.ext hDv
    rw [← hev, ← hGv, ← hDψ, this]

set_option linter.unusedVariables false in
/-- **KC8 (v2: non-vacuity in the real reading; reviews M-1, M-2).** Every condition of `e` and of
`G`, whatever its class, holds in the real reading at every `r` within `2^{-p}` of the sample point:
so the answer's hypotheses are jointly satisfiable on a real interval, and a witness cannot make
the claim vacuous in `ℝ` (S7 then reads this in the real model, F1). *Plan: `nearI_mem`,
`checkRealAt_sound`.* -/
theorem integrateC_sample (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p → ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r := by
  intro r hr cd hcd
  exact checkRealAt_sound (nearI_mem x₀ p hr) (hsample cd hcd)

/-- **KC4 (the real-only conditions are true in the real reading).** *Plan: KC8 at `r = x₀`; a
closed condition's real reading does not depend on `r` (`realValAt` of a `closedB` expression).* -/
theorem integrateC_real (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ cd ∈ sideConds e G .realOnly, cd.RealHolds := by
  intro cd hcd
  have hmem : cd ∈ G.conditions ∧ classify e cd = .realOnly := by
    simpa [sideConds, List.mem_filter] using hcd
  have hcl : closedB (condArg cd) = true := by
    have h := hmem.2
    unfold classify at h
    split_ifs at h with h1 h2 h3
    exact h3
  have hs := integrateC_sample e G x₀ hint x₀ (by simp) cd (List.mem_append_right _ hmem.1)
  exact realHoldsAt_closed hcl x₀ 0 hs

/-- **KC5 (a body equation; not a sign-off item, review M-4).** The run's certificate is the
builder's. Nothing the answer states depends on it. *Plan: unfold `integrateC`.* -/
theorem integrateC_build (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    buildC (Expr.add e G) = .rep c := by
  unfold integrateC at hint
  dsimp only at hint
  split at hint
  · rename_i c' hb
    split at hint
    · split at hint
      · split at hint
        · split at hint
          · split at hint
            · injection hint with h1; rw [hb, h1]
            · cases hint
          · cases hint
        · cases hint
      · cases hint
    · cases hint
  · cases hint
  · cases hint

/-- **KC7 (a body equation of `buildC`, the order; not a sign-off item, review M-4).** *Plan: as
`build_rep_order`.* -/
theorem buildC_rep_order (e : Expr) (c : RepCert) (hb : buildC e = .rep c) :
    c.visit.map Prod.fst = visitOrderC e := by
  have := buildC_go_rep e.subterms (visitOrderC e) St.init [] c hb
  simpa using this

end Statements

end Risch.Const
