import Risch.Build.Reports
import Risch.Build.Order
import Risch.Build.Integrate

/-!
# ADR 0008, S5: totality and the order body equations

* **`integrateExpr_ne_failed`** (signed off): `integrateExpr` never answers `failed`. The builder's
  witnesses always pass the checker: `decide` never fails internally (a constant of a regular
  tower is rational, so `ratOf` succeeds); its `gen` keeps the tower regular (`spanQ` found no
  relation: `stepCheck_spec`); its rewrites satisfy the checked identities; its reports satisfy
  `checkReport`'s shape checks (`gcd(denL r, kᵢ) = 1`: `gcdL_denL`); and `visitOrder` is
  children first and covers every position once (`Risch/Build/Order.lean`).
* **`build_rep_order`, `build_report_order`** (signed off): the builder visits `visitOrder e`, and
  a report cites its next position.
-/

namespace Risch.Build

open Risch
open scoped Differential

/-! ## Rational constants and common denominators -/

theorem ratOf_spec {n : ℕ} {v : Lvl n} {q : ℚ} (h : ratOf v = some q) : v = (q : Lvl n) := by
  unfold ratOf at h
  cases hs : spanQ (fun _ : Fin 1 => (1 : Lvl n)) v with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have := (spanQ_spec _ _).1 r hs
    rw [← this, ← h]
    simp [combQ]

theorem ratOf_rat {n : ℕ} (q : ℚ) : ∃ q', ratOf ((q : Lvl n)) = some q' := by
  unfold ratOf
  cases hs : spanQ (fun _ : Fin 1 => (1 : Lvl n)) (q : Lvl n) with
  | none =>
    exact absurd (by simp [combQ] : combQ (fun _ : Fin 1 => q) (fun _ : Fin 1 => (1 : Lvl n)) =
      (q : Lvl n)) ((spanQ_spec _ _).2 hs (fun _ => q))
  | some r => exact ⟨r 0, rfl⟩

/-- A constant of a regular tower is found by `ratOf`. -/
theorem ratOf_of_const {n : ℕ} {T : Tower n} (hT : IsRegularTower T) {a : Lvl n}
    (h : T.D a = 0) : ∃ q, ratOf a = some q := by
  obtain ⟨q, rfl⟩ := hT a h
  exact ratOf_rat q

/-- The builder's exponent list `kⱼ = N·rⱼ`, `N = denL r`. -/
def kList {n : ℕ} (r : Fin n → ℚ) : List ℤ :=
  (List.finRange n).map fun j => ((denL r : ℚ) * r j).num

theorem kList_length {n : ℕ} (r : Fin n → ℚ) : (kList r).length = n := by simp [kList]

theorem vecOf_kList {n : ℕ} (r : Fin n → ℚ) (j : Fin n) :
    vecOf (kList r) n j = ((denL r : ℚ) * r j).num := by
  simp [vecOf, kList, List.getD_eq_getElem?_getD]

/-- `Σ kⱼ gⱼ = N·Σ rⱼ gⱼ`. -/
theorem combZ_kList {n : ℕ} (r : Fin n → ℚ) (g : Fin n → Lvl n) :
    combZ (vecOf (kList r) n) g = (denL r : Lvl n) * combQ r g := by
  unfold combZ combQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vecOf_kList, denL_mul_num]
  push_cast
  ring

theorem gcdL_cons (N : ℕ) (z : ℤ) (k : List ℤ) : gcdL N (z :: k) = gcdL (Nat.gcd N z.natAbs) k := by
  simp [gcdL]

theorem gcdL_dvd (k : List ℤ) : ∀ N : ℕ, gcdL N k ∣ N ∧ ∀ z ∈ k, gcdL N k ∣ z.natAbs := by
  induction k with
  | nil => intro N; simp [gcdL]
  | cons z k ih =>
    intro N
    rw [gcdL_cons]
    obtain ⟨h1, h2⟩ := ih (Nat.gcd N z.natAbs)
    refine ⟨h1.trans (Nat.gcd_dvd_left _ _), ?_⟩
    intro z' hz'
    rcases List.mem_cons.mp hz' with rfl | hz'
    · exact h1.trans (Nat.gcd_dvd_right _ _)
    · exact h2 z' hz'

theorem denL_dvd_of {m : ℕ} (r : Fin m → ℚ) (M : ℕ) (h : ∀ j, (r j).den ∣ M) : denL r ∣ M := by
  unfold denL
  induction (List.finRange m) with
  | nil => exact one_dvd M
  | cons j l ih => exact Nat.lcm_dvd (h j) ih

theorem den_dvd_of_mul_eq_int (q : ℚ) (M : ℕ) (z : ℤ) (h : (M : ℚ) * q = z) : q.den ∣ M := by
  have h1 : ((M : ℤ) * q.num : ℚ) = ((z * q.den : ℤ) : ℚ) := by
    rw [← Rat.mul_den_eq_num]; push_cast; rw [← h]; ring
  have h2 : (M : ℤ) * q.num = z * q.den := by exact_mod_cast h1
  have h3 : (q.den : ℤ) ∣ q.num * M := ⟨z, by rw [mul_comm q.num, h2, mul_comm]⟩
  have h4 : Int.gcd (q.den : ℤ) q.num = 1 := by
    rw [Int.gcd_comm]; exact q.reduced
  exact Int.natCast_dvd_natCast.mp (Int.dvd_of_dvd_mul_right_of_gcd_one h3 h4)

/-- **`gcd(N, k₁, …, kₙ) = 1`** for the builder's `N = denL r`, `kⱼ = N·rⱼ`. -/
theorem gcdL_denL {n : ℕ} (r : Fin n → ℚ) : gcdL (denL r) (kList r) = 1 := by
  set N := denL r with hN
  obtain ⟨hdN, hdk⟩ := gcdL_dvd (kList r) N
  set d := gcdL N (kList r)
  have hNpos : 0 < N := denL_pos r
  obtain ⟨M, hM⟩ := hdN
  have hd0 : d ≠ 0 := by rintro h0; rw [h0, zero_mul] at hM; omega
  have hden : ∀ j, (r j).den ∣ M := by
    intro j
    have hj : d ∣ (((N : ℚ) * r j).num).natAbs :=
      hdk _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    obtain ⟨t, ht⟩ := Int.ofNat_dvd_left.mpr hj
    refine den_dvd_of_mul_eq_int (r j) M t ?_
    have h1 := denL_mul_num r j
    rw [← hN, ht] at h1
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    apply mul_left_cancel₀ hdq
    rw [← mul_assoc, ← Nat.cast_mul, ← hM]
    push_cast at h1 ⊢
    linarith
  have hNM : N ∣ M := denL_dvd_of r M hden
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hM; omega
    · exact h
  have := Nat.le_of_dvd hMpos hNM
  rw [hM] at this
  have : d ≤ 1 := by
    by_contra hd
    rw [not_le] at hd
    have : M < d * M := by nlinarith
    omega
  omega

/-! ## Derivatives of the step data -/

theorem D_combZ {n : ℕ} (T : Tower n) (k : Fin n → ℤ) :
    T.D (combZ k T.theta) = combZ k T.w := by
  unfold combZ
  rw [D_combQ]
  exact congrArg _ (funext fun i => Tower.D_theta T i)

theorem D_natCast_mul {n : ℕ} (T : Tower n) (N : ℕ) (v : Lvl n) :
    T.D ((N : Lvl n) * v) = (N : Lvl n) * T.D v := by
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

theorem D_radProd {n : ℕ} (T : Tower n) (k : Fin n → ℤ) :
    T.D (radProd k T.rad) = combZ k T.w * radProd k T.rad := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have h := deriv_zprod (θ := T.theta) (fun j => (Tower.rad_spec T j).1) (rad_hD T) k
  change T.D (zprod k T.rad) = T.D (zcomb k T.theta) * zprod k T.rad at h
  rw [radProd_eq_zprod, h, ← combZ_eq_zcomb, D_combZ]

theorem radProd_ne_zero {n : ℕ} (T : Tower n) (k : Fin n → ℤ) : radProd k T.rad ≠ 0 := by
  rw [radProd_eq_zprod]; exact zprod_ne_zero (fun j => (Tower.rad_spec T j).1) k

/-- The exp branch's constant: `N·v − Σ kθ` has derivative `0` when `Σ rⱼwⱼ = v′`. -/
theorem D_expConst {n : ℕ} (T : Tower n) (v : Lvl n) (r : Fin n → ℚ)
    (hr : combQ r T.w = T.D v) :
    T.D ((denL r : Lvl n) * v - combZ (vecOf (kList r) n) T.theta) = 0 := by
  rw [map_sub, D_natCast_mul, D_combZ, combZ_kList, hr, sub_self]

/-- The log branch's constant: `vᴺ/∏ρᵏ` has derivative `0` when `Σ rⱼwⱼ = v′/v`. -/
theorem D_logConst {n : ℕ} (T : Tower n) (v : Lvl n) (hv : v ≠ 0) (r : Fin n → ℚ)
    (hr : combQ r T.w = T.D v / v) :
    T.D (v ^ denL r / radProd (vecOf (kList r) n) T.rad) = 0 := by
  have hR := radProd_ne_zero T (vecOf (kList r) n)
  have hN := denL_pos r
  rw [Derivation.leibniz_div, D_radProd, combZ_kList, hr, Derivation.leibniz_pow]
  obtain ⟨N', hN'⟩ : ∃ N', denL r = N' + 1 := ⟨denL r - 1, by omega⟩
  rw [hN', Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  apply mul_eq_zero_of_right
  simp only [smul_eq_mul, div_eq_mul_inv]
  rw [pow_succ]
  have hv' : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  linear_combination (-(radProd (vecOf (kList r) n) T.rad * ((N' + 1 : ℕ) : Lvl n) * v ^ N' *
    T.D v)) * hv'

/-! ## The builder's step is always accepted -/

/-- What one `decide` result must satisfy: a witness the checker accepts (keeping the tower
regular), a report the checker accepts, never an internal failure. -/
def DecideGood (sub : List Expr) (s : St) (p : ℕ) : Except (Option Report) Ann → Prop
  | .ok a => ∃ s', visitOne sub s p a = .ok s' ∧ IsRegularTower s'.T
  | .error (some r) => ∃ kind, ReportChecked sub s p r kind
  | .error none => False

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
/-- **The builder's step is accepted.** On a regular tower, at an unvisited position whose
children are visited, `decide` gives a witness `visitOne` accepts (the tower stays regular) or a
report `checkReport` accepts, never an internal failure. -/
theorem decide_good {sub : List Expr} {s : St} {p : ℕ} (hT : IsRegularTower s.T)
    (hp : s.get p = none) {node : Expr} (hn : sub[p]? = some node)
    (hch : ∀ c ∈ node.children, ∃ v, s.get (posOf sub c) = some v) :
    DecideGood sub s p (Build.decide sub s p) := by
  have hp' : (s.get p).isSome = false := by rw [hp]; rfl
  unfold Build.decide
  cases node with
  | x =>
    simp only [hn]
    exact ⟨s.set p (Lvl.x s.n), by unfold visitOne; simp [hp', hn, pure, Except.pure], hT⟩
  | rat q =>
    simp only [hn]
    exact ⟨s.set p (q : Lvl s.n), by unfold visitOne; simp [hp', hn, pure, Except.pure], hT⟩
  | add b c =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    obtain ⟨vc, hc⟩ := hch c (by simp [Expr.children])
    simp only [hn]
    exact ⟨s.set p (vb + vc), by unfold visitOne; simp [hp', hn, St.getE, hb, hc, bind,
      Except.bind, pure, Except.pure], hT⟩
  | mul b c =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    obtain ⟨vc, hc⟩ := hch c (by simp [Expr.children])
    simp only [hn]
    exact ⟨s.set p (vb * vc), by unfold visitOne; simp [hp', hn, St.getE, hb, hc, bind,
      Except.bind, pure, Except.pure], hT⟩
  | neg b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    simp only [hn]
    exact ⟨s.set p (-vb), by unfold visitOne; simp [hp', hn, St.getE, hb, bind, Except.bind,
      pure, Except.pure, Functor.map, Except.map], hT⟩
  | inv b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : vb = 0
    · simp only [h0, ite_true, throw, throwThe, MonadExceptOf.throw]
      exact ⟨_, .inv b hn (by rw [hb, h0])⟩
    · simp only [h0, ite_false]
      exact ⟨s.set p vb⁻¹, by unfold visitOne; simp [hp', hn, St.getE, hb, h0, bind,
        Except.bind, pure, Except.pure], hT⟩
  | zpow b k =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : k < 0 ∧ vb = 0
    · rw [if_pos h0]
      exact ⟨_, .zpow b k hn h0.1 (by rw [hb, h0.2])⟩
    · rw [if_neg h0]
      exact ⟨s.set p (vb ^ k), by unfold visitOne; simp [hp', hn, St.getE, hb, h0, bind,
        Except.bind, pure, Except.pure], hT⟩
  | exp b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    cases hs : spanQ s.T.w (s.T.D vb) with
    | none =>
      simp only
      refine ⟨s.push (.exp vb) p, by unfold visitOne; simp [hp', hn, St.getE, hb, bind,
        Except.bind, pure, Except.pure, Functor.map, Except.map], ?_⟩
      exact (stepCheck_spec s.T hT (.exp vb)).1.mp (by simp [stepCheck, stepFrom, stepTarget, hs])
    | some r =>
      simp only
      have hr := (spanQ_spec _ _).1 r hs
      obtain ⟨q, hq⟩ := ratOf_of_const hT (D_expConst s.T vb r hr)
      have hfq := ratOf_spec hq
      have hq' : ratOf ((denL r : Lvl s.n) * vb - combZ (vecOf ((List.finRange s.n).map
          fun j => ((denL r : ℚ) * r j).num) s.n) s.T.theta) = some q := hq
      rw [hq']
      simp only
      have hlen := kList_length r
      have hgcd := gcdL_denL r
      have hNpos := denL_pos r
      split_ifs with hq0 hN1
      · refine ⟨_, .expConst b vb (denL r) (kList r) q hn hb hNpos.ne' hlen hq0 hgcd ?_⟩
        linear_combination hfq
      · refine ⟨s.set p (radProd (vecOf (kList r) s.n) s.T.rad), ?_, hT⟩
        have hq00 : q = 0 := not_not.mp hq0
        have hid : vb = combZ (vecOf (kList r) s.n) s.T.theta := by
          rw [hq00, hN1, Rat.cast_zero, Nat.cast_one, one_mul, sub_eq_zero] at hfq
          exact hfq
        unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure]
        change (if (1 : ℕ) ≠ 1 then _ else _) = _
        simp only [ne_eq, not_true_eq_false, ite_false]
        have hlen' : ((List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num).length = s.n :=
          hlen
        have hid' : vb = combZ (vecOf ((List.finRange s.n).map
            fun j => ((denL r : ℚ) * r j).num) s.n) s.T.theta := hid
        rw [if_neg (not_not.mpr hlen'), if_neg (not_not.mpr hid')]
        rfl
      · have hq00 : q = 0 := not_not.mp hq0
        refine ⟨.expPair, .expRoot b vb (denL r) (kList r) _ hn hb (by omega) hlen hgcd ?_
          (.inr rfl)⟩
        rw [hq00, Rat.cast_zero, sub_eq_zero] at hfq
        exact hfq
  | log b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [Expr.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : vb = 0
    · rw [if_pos h0]
      exact ⟨_, .log b hn (by rw [hb, h0])⟩
    rw [if_neg h0]
    cases hs : spanQ s.T.w (s.T.D vb / vb) with
    | none =>
      simp only
      refine ⟨s.push (.log vb h0) p, ?_, ?_⟩
      · unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure, dif_neg h0]
      · exact (stepCheck_spec s.T hT (.log vb h0)).1.mp
          (by simp [stepCheck, stepFrom, stepTarget, hs])
    | some r =>
      simp only
      have hr := (spanQ_spec _ _).1 r hs
      obtain ⟨κ, hκ⟩ := ratOf_of_const hT (D_logConst s.T vb h0 r hr)
      have hfκ := ratOf_spec hκ
      have hκ' : ratOf (vb ^ denL r / radProd (vecOf ((List.finRange s.n).map
          fun j => ((denL r : ℚ) * r j).num) s.n) s.T.rad) = some κ := hκ
      rw [hκ']
      simp only
      have hlen := kList_length r
      have hgcd := gcdL_denL r
      have hNpos := denL_pos r
      have hR := radProd_ne_zero s.T (vecOf (kList r) s.n)
      have hpow : vb ^ denL r = (κ : Lvl s.n) * radProd (vecOf (kList r) s.n) s.T.rad := by
        rw [← hfκ, div_mul_cancel₀ _ hR]
      split_ifs with hκ1 hN1
      · have hκ0 : κ ≠ 0 := by
          rintro rfl
          rw [Rat.cast_zero, zero_mul] at hpow
          exact h0 (pow_eq_zero_iff hNpos.ne' |>.mp hpow)
        exact ⟨_, .logConst b vb (denL r) (kList r) κ hn hb hNpos.ne' hlen hκ1 hκ0 hgcd hpow⟩
      · refine ⟨s.set p (combZ (vecOf (kList r) s.n) s.T.theta), ?_, hT⟩
        have hid : vb = radProd (vecOf (kList r) s.n) s.T.rad := by
          rw [not_not.mp hκ1, hN1, pow_one, Rat.cast_one, one_mul] at hpow
          exact hpow
        unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure]
        change (if (1 : ℕ) ≠ 1 then _ else _) = _
        simp only [ne_eq, not_true_eq_false, ite_false]
        have hlen' : ((List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num).length = s.n :=
          hlen
        have hid' : vb = radProd (vecOf ((List.finRange s.n).map
            fun j => ((denL r : ℚ) * r j).num) s.n) s.T.rad := hid
        rw [if_neg (not_not.mpr hlen'), if_neg (not_not.mpr hid')]
        rfl
      · refine ⟨_, .logRoot b vb (denL r) (kList r) hn hb (by omega) hlen hgcd h0 ?_⟩
        rw [not_not.mp hκ1, Rat.cast_one, one_mul] at hpow
        exact hpow

/-! ## The builder's loop -/

theorem St.get_isSome_iff {s : St} {q : ℕ} : (s.get q).isSome ↔ q ∈ s.val.map Prod.fst := by
  unfold St.get
  rw [Option.isSome_map, List.find?_isSome]
  simp

theorem St.get_eq_none_of {s : St} {q : ℕ} (h : q ∉ s.val.map Prod.fst) : s.get q = none := by
  cases hq : s.get q with
  | none => rfl
  | some v => exact absurd (St.get_isSome_iff.mp (by rw [hq]; rfl)) h

theorem walk_snoc_ok {sub : List Expr} {acc : List (ℕ × Ann)} {s s' : St} {p : ℕ} {a : Ann}
    (hw : walk sub acc = .ok s) (hv : visitOne sub s p a = .ok s') :
    walk sub (acc ++ [(p, a)]) = .ok s' := by
  unfold walk at hw ⊢
  rw [List.foldlM_append, hw]
  simp [List.foldlM_cons, hv, bind, Except.bind, pure, Except.pure]

/-- A citable position: unvisited, in range, its children visited. -/
theorem citable_of {sub : List Expr} {s : St} {p : ℕ} (hp : s.get p = none) {node : Expr}
    (hn : sub[p]? = some node)
    (hch : ∀ c ∈ node.children, ∃ v, s.get (posOf sub c) = some v) : citable sub s p = true := by
  unfold citable
  rw [hp, hn]
  simp only [Option.isNone_none, Option.map_some, Bool.true_and, beq_iff_eq, Option.some.injEq,
    List.all_eq_true]
  intro c hc
  obtain ⟨v, hv⟩ := hch c hc
  rw [hv]; rfl

set_option maxHeartbeats 400000 in
/-- **The builder's loop**: along `visitOrder e`, every step is accepted. A finished run visits
exactly `visitOrder e` (and the checker's walk over it succeeds on a regular tower); a report cites
the next position of `visitOrder e`, with a checked claim; nothing fails. -/
theorem go_spec (e : Expr) : ∀ (ps : List ℕ) (s : St) (acc : List (ℕ × Ann)),
    walk e.subterms acc = .ok s → IsRegularTower s.T →
    s.val.map Prod.fst = acc.map Prod.fst →
    acc.map Prod.fst ++ ps = visitOrder e →
    (∀ m, build.go e.subterms ps s acc ≠ .failed m) ∧
    (∀ c, build.go e.subterms ps s acc = .rep c → c.visit.map Prod.fst = visitOrder e ∧
      ∃ s', walk e.subterms c.visit = .ok s' ∧ IsRegularTower s'.T ∧
        s'.val.map Prod.fst = visitOrder e) ∧
    (∀ w, build.go e.subterms ps s acc = .report w →
      (∃ rest, visitOrder e = w.visit.map Prod.fst ++ w.pos :: rest) ∧
      ∃ s' kind, walk e.subterms w.visit = .ok s' ∧ IsRegularTower s'.T ∧
        citable e.subterms s' w.pos = true ∧ ReportChecked e.subterms s' w.pos w.rep kind) := by
  intro ps
  induction ps with
  | nil =>
    intro s acc hw hT hpos hO
    rw [List.append_nil] at hO
    refine ⟨(fun m h => by simp [build.go] at h), (fun c h => ?_), fun w h => by simp [build.go] at h⟩
    simp only [build.go, BuildOut.rep.injEq] at h
    subst h
    exact ⟨hO, s, hw, hT, hpos.trans hO⟩
  | cons p ps ih =>
    intro s acc hw hT hpos hO
    have hnd := visitOrder_nodup e true
    have hcf := visitOrder_childrenFirst e true
    rw [← hO] at hnd hcf
    have hpnot : p ∉ acc.map Prod.fst := by
      intro hp
      have := (List.nodup_append.mp hnd).2.2 p hp p (List.mem_cons_self ..)
      exact this rfl
    have hp : s.get p = none := St.get_eq_none_of (hpos ▸ hpnot)
    have hplt : p < e.subterms.length :=
      (visitOrder_mem e true p).mp (hO ▸ List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨node, hn⟩ : ∃ node, e.subterms[p]? = some node :=
      ⟨_, List.getElem?_eq_getElem hplt⟩
    have hch : ∀ c ∈ node.children, ∃ v, s.get (posOf e.subterms c) = some v := by
      intro c hc
      have hi : (acc.map Prod.fst).length < (acc.map Prod.fst ++ p :: ps).length := by simp
      have := hcf _ hi c (by
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [getD_of_getElem? hn]; exact hc)
      rw [List.take_append_of_le_length (le_refl _), List.take_length, ← hpos] at this
      have hs := St.get_isSome_iff.mpr this
      exact Option.isSome_iff_exists.mp hs
    have hgood := decide_good hT hp hn hch
    have hgo : build.go e.subterms (p :: ps) s acc = match Build.decide e.subterms s p with
        | .error (some r) => .report ⟨acc, p, r⟩
        | .error none => .failed s!"internal at position {p}"
        | .ok a =>
          match visitOne e.subterms s p a with
          | .ok s' => build.go e.subterms ps s' (acc ++ [(p, a)])
          | .error m => .failed m := rfl
    rw [hgo]
    revert hgood
    cases Build.decide e.subterms s p with
    | error r =>
      cases r with
      | none => intro h; exact h.elim
      | some r =>
        rintro ⟨kind, hrc⟩
        refine ⟨(fun m h => by cases h), (fun c h => by cases h), fun w h => ?_⟩
        simp only [BuildOut.report.injEq] at h
        subst h
        exact ⟨⟨ps, hO.symm⟩, s, kind, hw, hT, citable_of hp hn hch, hrc⟩
    | ok a =>
      rintro ⟨s', hv, hT'⟩
      simp only [hv]
      have hw' : walk e.subterms (acc ++ [(p, a)]) = .ok s' := walk_snoc_ok hw hv
      have hpos' : s'.val.map Prod.fst = (acc ++ [(p, a)]).map Prod.fst := by
        rw [(visitOne_ok hv).2.fst_eq.1, hpos]; simp
      have hO' : (acc ++ [(p, a)]).map Prod.fst ++ ps = visitOrder e := by
        rw [← hO]; simp
      exact ih s' _ hw' hT' hpos' hO'

theorem build_spec (e : Expr) :
    (∀ m, build e ≠ .failed m) ∧
    (∀ c, build e = .rep c → c.visit.map Prod.fst = visitOrder e ∧
      ∃ s', walk e.subterms c.visit = .ok s' ∧ IsRegularTower s'.T ∧
        s'.val.map Prod.fst = visitOrder e) ∧
    (∀ w, build e = .report w →
      (∃ rest, visitOrder e = w.visit.map Prod.fst ++ w.pos :: rest) ∧
      ∃ s' kind, walk e.subterms w.visit = .ok s' ∧ IsRegularTower s'.T ∧
        citable e.subterms s' w.pos = true ∧ ReportChecked e.subterms s' w.pos w.rep kind) :=
  go_spec e (visitOrder e) St.init [] rfl IsRegularTower.base rfl rfl

/-- **Body equation of D7, the order (ADR 0008, signed off; proved in S5).** A representation
built by `build` visits exactly `visitOrder e`, in that order. -/
theorem build_rep_order (e : Expr) (c : RepCert) (hb : build e = .rep c) :
    c.visit.map Prod.fst = visitOrder e :=
  ((build_spec e).2.1 c hb).1

/-- **Body equation of D7, the order (ADR 0008, signed off; proved in S5).** A report built by
`build` visits a prefix of `visitOrder e` and cites the next position of `visitOrder e`: the
citation is computed from `e` (review M-4). -/
theorem build_report_order (e : Expr) (w : ReportCert) (hb : build e = .report w) :
    ∃ rest, visitOrder e = w.visit.map Prod.fst ++ w.pos :: rest :=
  ((build_spec e).2.2 w hb).1

/-! ## The checkers accept the builder's output -/

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
/-- The converse of `checkReport_ok`: a walk to a regular tower, a citable position and a checked
claim make `checkReport` succeed. -/
theorem checkReport_of_checked {e : Expr} {w : ReportCert} {s : St} {kind : ReportKind}
    (hw : walk e.subterms w.visit = .ok s) (hT : IsRegularTower s.T)
    (hc : citable e.subterms s w.pos = true) (hrc : ReportChecked e.subterms s w.pos w.rep kind) :
    ∃ o, checkReport e w = .ok o := by
  have hr : regularB s.T = true := (regularB_iff _).mpr hT
  unfold checkReport
  simp only [hw, bind, Except.bind, hr, hc, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize w.rep = r at hrc ⊢
  cases hrc with
  | inv b hn hb =>
    simp [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
  | zpow b k hn hk hb =>
    simp [hn, St.getE, hb, hk, bind, Except.bind, pure, Except.pure]
  | log b hn hb =>
    simp [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
  | logConst b vb N k κ hn hb h1 h2 h3 h4 h5 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h1, h2, h3, h4, h5]), if_neg (not_not.mpr hid)]
    exact ⟨_, rfl⟩
  | expConst b vb N k q hn hb h1 h2 h3 h4 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h1, h2, h3, h4]), if_neg (not_not.mpr hid)]
    exact ⟨_, rfl⟩
  | expRoot b vb N k kind' hn hb h1 h2 h3 hid _ =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h2, h3]; omega), if_neg (not_not.mpr hid)]
    exact ⟨_, rfl⟩
  | logRoot b vb N k hn hb h1 h2 h3 h0 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h2, h3]; omega), if_neg (by simp [h0, hid])]
    exact ⟨_, rfl⟩

set_option linter.unusedSimpArgs false in
/-- A walk over all positions to a regular tower makes `repOf` succeed. -/
theorem repOf_of_walk {e : Expr} {c : RepCert} {s : St} (hw : walk e.subterms c.visit = .ok s)
    (hT : IsRegularTower s.T) (hpos : s.val.map Prod.fst = visitOrder e) :
    ∃ o, repOf e c = .ok o := by
  have hl : s.val.length = e.subterms.length := by
    rw [← List.length_map (f := Prod.fst), hpos, visitOrder_length]
  have hr : regularB s.T = true := (regularB_iff _).mpr hT
  obtain ⟨l, hlast⟩ := Expr.subterms_last e
  have hlen : 0 < e.subterms.length := by rw [hlast]; simp
  have hmem : e.subterms.length - 1 ∈ s.val.map Prod.fst := by
    rw [hpos, visitOrder_mem]; omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (St.get_isSome_iff.mpr hmem)
  unfold repOf
  simp [hw, bind, Except.bind, hl, hr, St.getE, hv, pure, Except.pure]

/-- **Totality (ADR 0008, signed off; proved in S5).** `integrateExpr` never answers `failed`:
the builder's witnesses always pass the checker (`ratOf` succeeds on a regular prefix; a `gen`
is added exactly when `spanQ` finds no relation, which is `checkTower`'s regularity criterion;
`visitOrder` is children-first and covers every position; a report cites the position the
builder stopped at). -/
theorem integrateExpr_ne_failed (e : Expr) (m : String) : integrateExpr e ≠ .failed m := by
  obtain ⟨hf, hrep, hreport⟩ := build_spec e
  unfold integrateExpr
  cases hb : build e with
  | failed m' => exact absurd hb (hf m')
  | rep c =>
    obtain ⟨-, s, hw, hT, hpos⟩ := hrep c hb
    obtain ⟨o, ho⟩ := repOf_of_walk hw hT hpos
    simp only
    split
    · intro h; cases h
    · rename_i m' h'; rw [ho] at h'; cases h'
  | report w =>
    obtain ⟨-, s, kind, hw, hT, hc, hrc⟩ := hreport w hb
    obtain ⟨o, ho⟩ := checkReport_of_checked hw hT hc hrc
    simp only
    split
    · intro h; cases h
    · rename_i m' h'; rw [ho] at h'; cases h'

end Risch.Build
