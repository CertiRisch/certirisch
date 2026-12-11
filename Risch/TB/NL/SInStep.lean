import Risch.TB.NL.SplitKeep
import Risch.TB.NL.Walk
import Risch.TB.Fuel

/-!
# ADR 0063 step 2: the split invariant along a builder step

A visit that sets a position keeps `SIn` (with a base kept in class: `apply_set_SIn`); a visit that
pushes a generator extends it, given the new record's class and separation (`apply_push_SIn`).
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB.BC Risch.TB.Sat Risch.TB.R3 Risch.TB.SF Risch.M2I Risch.PF Risch.Run Risch.FF

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {κ : K₀ →+* ℂ}
  {K₁ : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁]

/-- A visit that pushes no generator keeps the split invariant (with a base in class). -/
theorem apply_set_SIn {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    {b b' : BSt K₁ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Piece K))}
    (h : b.apply cf sub sub0 p a L a0 none ev epos base = .go b') (hpush : a.pushes = false)
    (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls) (hb : ∀ ℓ, BasL φ κ base ℓ)
    (hu : ∀ pc ∈ cls.filterMap id, UCP φ κ base pc) (hl : ∀ e ∈ base, e.1.1 ≤ b.s.n) :
    SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls := by
  rcases apply_cases cf sub sub0 b p a L a0 none ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    obtain ⟨v, rfl⟩ := visit_set hpush hv
    rw [hs, hi, hp, apply_base h]
    simp only [List.append_nil, Option.map_none, Option.getD_none]
    exact hS.rebase hb hu hl
  · rw [h] at h1; cases h1

/-- A visit that pushes a generator extends the split invariant, given the new record. -/
theorem apply_push_SIn {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    {b b' : BSt K₁ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Piece K))} {e : Bool} (x : Option (Piece K))
    (h : b.apply cf sub sub0 p a L a0 (some e) ev epos base = .go b')
    (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (hstep : ∀ s', visitC cf.σ L sub b.s p a = .ok s' → ∃ st : StepK K b.s.n, ∃ hh f,
      s' = b.s.push st p hh f ∧ (e = true ↔ IsExpAt (b.s.T.snoc st) b.s.n) ∧
      (x = none → e = false ∧ p ∉ rn.splitAt) ∧
      (∀ pc, x = some pc → pc.1 ≤ b.s.n + 1 ∧ QP φ pc ∧ ∃ c : K, c ≠ 0 ∧
        (b.s.T.snoc st).rad (Fin.last b.s.n) = LvlK.cst (b.s.n + 1) c * pv (b.s.n + 1) pc))
    (hsat : ∀ pc, x = some pc → Sep (cls.filterMap (Option.map (rsP φ κ))) (rsP φ κ pc))
    (B' : List (Piece K × Bool)) (hb : ∀ ℓ, BasL φ κ B' ℓ)
    (hu : ∀ pc ∈ (cls ++ [x]).filterMap id, UCP φ κ B' pc) (hl : ∀ e ∈ B', e.1.1 ≤ b.s.n + 1) :
    SIn φ κ rn b'.s.T b'.isExp b'.gpos B' (cls ++ [x]) := by
  rcases apply_cases cf sub sub0 b p a L a0 (some e) ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    obtain ⟨st, hh, f, rfl, he, hun, hsp⟩ := hstep s' hv
    rw [hs, hi, hp]
    exact hS.snoc st e p x he hun hsp hsat hb hu hl
  · rw [h] at h1; cases h1

local notation "tp" => CPolynomial.toPoly

theorem baseAt_append (X Y : List (Piece K × Bool)) (j : ℕ) :
    baseAt (X ++ Y) j = baseAt X j ++ baseAt Y j := by
  unfold baseAt; rw [List.filterMap_append]

theorem baseAt_eq_nil {B : List (Piece K × Bool)} {j : ℕ} (h : ∀ e ∈ B, e.1.1 ≠ j) : baseAt B j = [] := by
  unfold baseAt
  rw [List.filterMap_eq_nil_iff]
  intro e he
  simp [h e he]

theorem polyMapF_X {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F) :
    polyMapF ψ (CPolynomial.X : Poly F₀) = CPolynomial.X := by
  apply CPolynomial.toPoly_injective
  rw [polyMapF_toPoly, CPolynomial.X_toPoly, Polynomial.map_X, CPolynomial.X_toPoly]

theorem QG_X {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F) :
    QG ψ (CPolynomial.X : Poly F) := by
  refine ⟨CPolynomial.X, polyMapF_X ψ, ?_, ?_⟩
  · rw [CPolynomial.X_toPoly]; exact Polynomial.irreducible_X.squarefree
  · rw [CPolynomial.X_toPoly]; exact Polynomial.X_ne_zero

/-- **The piece `X` at a new level is in class.** -/
theorem QP_X (n : ℕ) : QP φ (⟨n + 1, (CPolynomial.X : Poly (LvlK K n))⟩ : Piece K) :=
  ⟨QG_X _, by rw [CPolynomial.X_toPoly]; exact Polynomial.monic_X⟩

theorem SIn.rec_le {rn : BRun K} {n : ℕ} {T : TowerK K n} {isExp : List Bool} {gpos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Piece K))}
    (hS : SIn φ κ rn T isExp gpos base cls) {pc : Piece K} (hpc : pc ∈ cls.filterMap id) : pc.1 ≤ n := by
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hpc
  cases o with
  | none => cases he
  | some pc' =>
    cases he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ho
    have hjl : j < cls.length := (List.getElem?_eq_some_iff.mp hj).1
    have hg : cls.getD j none = some pc := by rw [List.getD_eq_getElem?_getD, hj]; rfl
    exact (hS.spl ⟨j, by rw [← hS.len.1]; exact hjl⟩ pc hg).1

/-- **An exp generator** is recorded with the piece `X` at its level, which joins the base as a
covered atom. -/
theorem genE_SIn {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    {b b'' : BSt K₁ K} {p : ℕ} {d : ℕ} {cv : List ℤ} {q : K} {m : List ℤ} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {cls : List (Option (Piece K))} (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (h : b.apply cf sub sub0 p (.genE d cv q m) L a0 (some true) ev epos b.base = .go b'') :
    SIn φ κ rn b''.s.T b''.isExp b''.gpos (b''.base ++ [(⟨b.s.n + 1, CPolynomial.X⟩, true)])
      (cls ++ [some ⟨b.s.n + 1, CPolynomial.X⟩]) := by
  rw [apply_base h]
  set n := b.s.n
  set pX : Piece K := ⟨n + 1, (CPolynomial.X : Poly (LvlK K n))⟩
  have hlev : ∀ e ∈ b.base, e.1.1 ≤ n := hS.lev
  have hnil : baseAt b.base (n + 1) = [] := baseAt_eq_nil fun e he => by have := hlev e he; omega
  have hnew : baseAt ([(pX, true)] : List (Piece K × Bool)) (n + 1) =
      [((CPolynomial.X : Poly (LvlK K n)), true)] := by simp [baseAt, pX]; rfl
  have hnewo : ∀ ℓ, ℓ ≠ n + 1 → baseAt ([(pX, true)] : List (Piece K × Bool)) ℓ = [] := by
    intro ℓ hℓ; simp [baseAt, pX, Ne.symm hℓ]
  have hbn : baseAt (b.base ++ [(pX, true)]) (n + 1) = [((CPolynomial.X : Poly (LvlK K n)), true)] := by
    rw [baseAt_append, hnil, hnew]; rfl
  have hXq : QP φ pX := QP_X n
  obtain ⟨α, hα⟩ := (rsAxLs φ κ n).ne CPolynomial.X hXq.1 (by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.X_toPoly, Polynomial.natDegree_X]; omega)
  refine apply_push_SIn (some pX) h hS ?_ ?_ _ (fun ℓ => ?_) (fun pc hpc => ?_) ?_
  · intro s' hv
    obtain ⟨st, hh, f, rfl, hex⟩ := visit_genE_cases hv
    refine ⟨st, hh, f, rfl, ⟨fun _ => hex, fun _ => rfl⟩, ⟨fun h' => by simp at h', fun pc hpc => ?_⟩⟩
    cases hpc
    refine ⟨le_rfl, hXq, 1, one_ne_zero, ?_⟩
    cases st with
    | log u hu => exact absurd hex (not_isExpAt_log _ _ _)
    | exp b0 =>
      simp only [TowerK.rad, Fin.lastCases_last]
      rw [map_one, one_mul, pv_self_succ]; rfl
  · intro pc hpc
    cases hpc
    refine ⟨[(α, 1)], fun T hT => ?_, by simp [chi, ind, rsP, pX, hα]⟩
    obtain ⟨o, ho, hT⟩ := List.mem_filterMap.mp hT
    cases o with
    | none => cases hT
    | some pc' =>
      cases hT
      have hle : pc'.1 ≤ n := hS.rec_le (List.mem_filterMap.mpr ⟨some pc', ho, rfl⟩)
      have hnot := rsP_not_lv (φ := φ) (κ := κ) pc' (n + 1) (by omega) α
      have hlv : lvP (n + 1) α := rsP_lv (φ := φ) (κ := κ) pX α (by simpa [rsP, pX] using hα)
      simp only [chi, ind, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [if_neg (fun hm => hnot hm hlv)]; simp
  · by_cases hℓ : ℓ = n + 1
    · subst hℓ
      show BasOK _ _ (baseAt (b.base ++ [(pX, true)]) (n + 1))
      erw [hbn]
      refine ⟨fun e he => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at he; subst he
      exact ⟨hXq.1, by rw [CPolynomial.natDegree_toPoly, CPolynomial.X_toPoly, Polynomial.natDegree_X]; omega⟩
    · have hb := hS.bas ℓ
      rcases ℓ with _ | ℓ
      · show BasOK _ _ (baseAt (b.base ++ [(pX, true)]) 0)
        rw [baseAt_append, hnewo 0 hℓ, List.append_nil]; exact hb
      · show BasOK _ _ (baseAt (b.base ++ [(pX, true)]) (ℓ + 1))
        rw [baseAt_append, hnewo (ℓ + 1) hℓ, List.append_nil]; exact hb
  · rw [List.filterMap_append] at hpc
    rcases List.mem_append.mp hpc with hpc | hpc
    · have hu := hS.uc pc hpc
      rcases pc with ⟨_ | ℓ, a⟩
      · show UC _ (baseAt (b.base ++ [(pX, true)]) 0) _
        rw [baseAt_append, hnewo 0 (by omega), List.append_nil]; exact hu
      · have hle : ℓ + 1 ≤ n := hS.rec_le hpc
        show UC _ (baseAt (b.base ++ [(pX, true)]) (ℓ + 1)) _
        rw [baseAt_append, hnewo (ℓ + 1) (by omega), List.append_nil]; exact hu
    · obtain rfl : pc = pX := by simpa using hpc
      show UC _ (baseAt (b.base ++ [(pX, true)]) (n + 1)) _
      erw [hbn]
      refine ⟨fun e he _ => ?_, fun a ha => ⟨_, List.mem_singleton_self _, rfl, ha⟩⟩
      rw [List.mem_singleton] at he; subst he; exact Or.inl subset_rfl
  · intro e he
    rcases List.mem_append.mp he with he | he
    · have := hlev e he; omega
    · rw [List.mem_singleton] at he; subst he; exact le_rfl

/-- The pieces of a lifted nonzero value are in class. -/
theorem pieces_QP {n : ℕ} {v₀ : LvlK K₀ n} (hv : LvlK.mapRH φ n v₀ ≠ 0) :
    ∀ x ∈ (decompLv n (LvlK.mapRH φ n v₀)).1, QP φ x.1 := by
  intro x hx
  have hl := BC.decompLv_lifts φ n 1 one_ne_zero v₀
  rw [map_one, one_mul, ← LvlK.mapRH_coe] at hl
  have hg := ((decompLv_spec n _ hv).1 x hx).2
  rcases x with ⟨⟨j, a⟩, e⟩
  exact qp_of_good hg (hl _ hx)

/-- **An unsplit log generator** is recorded as `none`. -/
theorem genL_uns_SIn {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    {b b' : BSt K₁ K} {p : ℕ} {hh : K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {cls : List (Option (Piece K))} (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (hns : p ∉ rn.splitAt)
    (h : b.apply cf sub sub0 p (.genL hh) L a0 (some false) ev epos b.base = .go b') :
    SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base (cls ++ [none]) := by
  rw [apply_base h]
  refine apply_push_SIn none h hS (fun s' hv => ?_) (fun _ h' => by simp at h') _ hS.bas
    (by simpa using hS.uc) (fun e he => by have := hS.lev e he; omega)
  obtain ⟨c, vb, hv0, -, -, rfl⟩ := visit_genL_cases hv
  exact ⟨_, hh, _, rfl, Iff.intro (fun h' => absurd h' Bool.false_ne_true)
    (fun h' => absurd h' (not_isExpAt_log _ _ _)), fun _ => ⟨rfl, hns⟩, fun _ h' => by simp at h'⟩

/-- **A single-piece split's log generator** is recorded with its piece. -/
theorem genL_split_SIn {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    {b b' : BSt K₁ K} {p : ℕ} {hh : K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₁ × List (LedgerE K₁))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {cls : List (Option (Piece K))} (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    {c : ExprK K} (hn : sub[p]? = some (.log c)) {v : LvlK K b.s.n}
    (hg : b.s.get (posOf sub c) = some v) (hv0 : v ≠ 0)
    (hq : ∀ x ∈ (decompLv b.s.n v).1, QP φ x.1) {pc : Piece K}
    (hdc : (decompLv b.s.n v).1 = [(pc, 1)]) {w : LW K}
    (hw : (splitIn b.base (decompLv b.s.n v).1).2 = [w])
    (h : b.apply cf sub sub0 p (.genL hh) L a0 (some false) ev epos
      (splitIn b.base (decompLv b.s.n v).1).1 = .go b') :
    SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base (cls ++ [some pc]) := by
  obtain ⟨hgood, hprod⟩ := decompLv_spec b.s.n v hv0
  have hpc1 : pc.1 ≤ b.s.n := (hgood (pc, 1) (by rw [hdc]; exact List.mem_singleton_self _)).1
  have hqp : QP φ pc := hq (pc, 1) (by rw [hdc]; exact List.mem_singleton_self _)
  rw [hdc] at hprod
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one] at hprod
  set c' := (decompLv b.s.n v).2
  have hc' : c' ≠ 0 := fun h0 => hv0 (by rw [hprod, h0, map_zero, zero_mul])
  rw [hdc] at hw h
  obtain ⟨t1, t2⟩ := single_sep_lvl hS.bas hS.uc hqp (by rw [hw]; simp)
  obtain ⟨k1, k2⟩ := splitIn_keep [(pc, 1)] b.base (cls.filterMap id) hS.bas hS.uc
    (by simp [hqp])
  rw [apply_base h]
  refine apply_push_SIn (some pc) h hS (fun s' hv => ?_)
    (fun pc' h' => by obtain rfl := Option.some_injective _ h'; exact t1) _ k1
    (fun pc' hpc' => ?_) (fun e he => ?_)
  · obtain ⟨c2, vb, hvb, hn2, hg2, rfl⟩ := visit_genL_cases hv
    rw [hn] at hn2; cases hn2
    rw [hg] at hg2; cases hg2
    refine ⟨_, hh, _, rfl, Iff.intro (fun h' => absurd h' Bool.false_ne_true)
      (fun h' => absurd h' (not_isExpAt_log _ _ _)), fun h' => by simp at h', fun pc' h' => ?_⟩
    obtain rfl := Option.some_injective _ h'
    refine ⟨by omega, hqp, c', hc', ?_⟩
    simp only [TowerK.rad, Fin.lastCases_last]
    conv_lhs => rw [hprod]
    rw [map_mul, LvlK.up_cst, pv_up pc hpc1]
  · rw [List.filterMap_append] at hpc'
    rcases List.mem_append.mp hpc' with hpc' | hpc'
    · exact k2 _ hpc'
    · obtain rfl : pc' = pc := by simpa using hpc'
      exact t2
  · have := splitIn_lev [(pc, 1)] b.base hS.lev (by simp [hpc1]) e he
    omega

section Step

open Risch.Analytic
open Risch.Build (ExpLog)

variable {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- The values of an `RX` state are lifts. -/
theorem RX.get_lift (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {q : ℕ}
    {v : LvlK K s.n} (hg : s.get q = some v) : ∃ v₀, v = LvlK.mapRH φ s.n v₀ := by
  obtain ⟨v₀, hv, -⟩ := I.hval _ (StC.mem_val_of_get hg)
  exact ⟨v₀, hv⟩

/-- **A log rewrite keeps the split invariant.** -/
theorem logRw_SIn {cf : BCfg K₁ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₁)} {rn : BRun K}
    {bb b' : BSt K₁ K} {p : ℕ} {c : ExprK K} {cls : List (Option (Piece K))}
    (hS : SIn φ κ rn bb.s.T bb.isExp bb.gpos bb.base cls)
    (h : bstep.logRw cf sub sub0 bb p c = .go b') : SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    try obtain ⟨_, _, _, rfl⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    exact apply_set_SIn h rfl hS hS.bas hS.uc hS.lev

/-- **A split without witness generators, then the log rewrite, keeps the split invariant.** -/
theorem split_SIn (hι : Function.Injective φ) {cf : BCfg K₁ K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₁)} {rn : BRun K} {b bb b' : BSt K₁ K} {p : ℕ} {c c' : ExprK K}
    {cls : List (Option (Piece K))} (I : RX φ κ'' S e₀ b.s)
    (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls) {v : LvlK K b.s.n}
    (hg : b.s.get (posOf sub c) = some v) (hv0 : v ≠ 0) {ws : List (LW K)}
    (hfold : ws.foldl (pushF cf sub sub0 p rn) (.go ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev,
      b.m0, (splitIn b.base (decompLv b.s.n v).1).1⟩) = .go bb)
    (h : bstep.logRw cf sub sub0 bb p c' = .go b') (hW : hasW b' = false) :
    ∃ cls', SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls' := by
  obtain ⟨-, hnoW⟩ := pushF_fold_noW _ _ _ hfold
  have hWb : hasW bb = false := by
    cases hb : hasW bb with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨x, hx, hxW⟩ := List.any_eq_true.mp hb
      have : hasW b' = true := List.any_eq_true.mpr ⟨x, (logRw_anns h).subset hx, hxW⟩
      rw [hW] at this; cases this
  have hbb := hnoW hWb
  subst hbb
  obtain ⟨v₀, hv₀⟩ := I.get_lift hι hg
  have hq : ∀ x ∈ (decompLv b.s.n v).1, QP φ x.1 := by
    intro x hx
    rw [hv₀] at hx
    exact pieces_QP (by rwa [← hv₀]) x hx
  have hlev : ∀ x ∈ (decompLv b.s.n v).1, x.1.1 ≤ b.s.n :=
    fun x hx => ((decompLv_spec b.s.n v hv0).1 x hx).1
  obtain ⟨k1, k2⟩ := splitIn_keep (decompLv b.s.n v).1 b.base (cls.filterMap id) hS.bas hS.uc hq
  have hS' : SIn φ κ rn b.s.T b.isExp b.gpos (splitIn b.base (decompLv b.s.n v).1).1 cls :=
    hS.rebase k1 k2 (splitIn_lev _ _ hS.lev hlev)
  exact ⟨cls, logRw_SIn (bb := ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0,
    (splitIn b.base (decompLv b.s.n v).1).1⟩) hS' h⟩

/-- **One builder step keeps the split invariant** (witness-free). -/
theorem bstep_SIn (hι : Function.Injective φ) {cf : BCfg K₁ K} {rn : BRun K} {b b' : BSt K₁ K}
    {sub0 : List (ExprK K₁)} {p : ℕ} {cls : List (Option (Piece K))} (I : RX φ κ'' S e₀ b.s)
    (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (h : bstep cf rn (e₀.mapC φ).subterms sub0 b p = .go b') (hW : hasW b' = false) :
    ∃ cls', SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact ⟨cls, apply_set_SIn h rfl hS hS.bas hS.uc hS.lev⟩
    | exact ⟨cls, logRw_SIn hS h⟩
    | exact (‹∀ (b' : BSt K₁ K), _ = BR.go b' → False› _ h).elim
    | exact ⟨_, genL_uns_SIn hS (by simpa using ‹(!rn.splitAt.contains p) = true›) h⟩
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm <;>
       exact ⟨_, genE_SIn hS hap⟩)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact ⟨_, genL_split_SIn hS ‹_› ‹b.s.get (posOf _ _) = some _› ‹_›
        (fun x hx => by
          obtain ⟨v₀, hv₀⟩ := I.get_lift hι ‹b.s.get (posOf _ _) = some _›
          rw [hv₀] at hx
          exact pieces_QP (by rw [← hv₀]; assumption) x hx)
        ‹(decompLv _ _).1 = [(_, 1)]› ‹(splitIn _ _).2 = [_]› h⟩
    | skip
  all_goals
    have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := hfold
    exact split_SIn hι I hS ‹b.s.get (posOf _ _) = some _› ‹_› hf h hW

end Step

end Risch.TB.NL
