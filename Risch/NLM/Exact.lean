import Risch.NLM.Chain

/-!
# ADR 0028 stage X4a (part 3): X-S4, the chain's `notElementary` is exact

If some Laurent `v`, `c₀ ∈ ℚ`, `w ∈ ℚ(x)` gave `F = Dη v + c₀·Dη t / t + w`, its coefficients
`V = coeffAt v` would satisfy every equation `E_m` (`coeffs_of_identity`). Then (ADR §2.4):
`V_k = 0` below `lo` (the lowest equation and `hom_zero`, Lemma C on `fⁿ/aᵏ`); `V_k = 0` above
`hi − n` for `k ≢ 0` or `k > 0` (the top equation, `β ≠ 0`); so the chain's top-down lists are
`V` (each step is forced, `(m − n)β ≠ 0`), its `bottomUp` RDE has `V_m` as a solution and the
step's solution is `V_m` (`bottomUp_noSol_false`), and `E_n` makes the chain's `c` the rational
`c₀`. Each of `chainCore`'s `noSol` exits (`chainCore_noSol'`, after the re-review's
`Loop2.lean`) contradicts one of these. Appendix A's statement verbatim.
-/

namespace Risch.NLM.Core

open Risch Risch.Build Risch.Exp CompPoly
open scoped Differential

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0Exact : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-! ## The homogeneous equation `f′ + kα·f = 0` (Lemma C on `fⁿ/aᵏ`) -/

/-- With `−nα = a′/a + q`, `q ≠ 0`, `a ≠ 0`: `f′ + kα f = 0`, `k ≠ 0`, forces `f = 0`. -/
lemma hom_zero {a : Lvl 0} {q : ℚ} {n : ℕ} (ha : a ≠ 0) (hq : q ≠ 0) (hn : 0 < n) {k : ℤ}
    (hk : k ≠ 0) {f : Lvl 0}
    (hf : Tower.base.D f + (k : Lvl 0) * (-(Tower.base.D a / a + (q : Lvl 0)) / (n : Lvl 0)) * f = 0) :
    f = 0 := by
  have hnL : (n : Lvl 0) ≠ 0 := by exact_mod_cast hn.ne'
  set D := Tower.base.D
  have hDf : D f = (k : Lvl 0) * (D a / a + (q : Lvl 0)) / (n : Lvl 0) * f := by
    linear_combination hf
  have hg : D (f ^ n * (a ^ k)⁻¹) = (((k : ℚ) * q : ℚ) : Lvl 0) * (f ^ n * (a ^ k)⁻¹) := by
    have hak : a ^ k ≠ 0 := zpow_ne_zero _ ha
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, Derivation.leibniz_zpow, hDf]
    simp only [smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, zpow_sub_one₀ ha]
    push_cast
    field_simp
    ring
  have h0 := lvl0_eq_zero_of_D_eq (mul_ne_zero (by exact_mod_cast hk) hq) hg
  rcases mul_eq_zero.mp h0 with h | h
  · exact pow_eq_zero_iff (by omega) |>.mp h
  · exact absurd (inv_eq_zero.mp h) (zpow_ne_zero _ ha)


/-! ## The coefficient equations of any Laurent solution -/

lemma look_of_mem_nodup {l : List (ℤ × Lvl 0)} (hnd : (l.map Prod.fst).Nodup) {p : ℤ × Lvl 0}
    (hp : p ∈ l) : look l p.1 = p.2 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨k, c⟩ := q
    rw [look_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : k ≠ p.1 := fun h =>
        hnd.1 (show k ∈ l.map Prod.fst by rw [h]; exact List.mem_map_of_mem hp)
      rw [if_neg hne]; exact ih hnd.2 hp

lemma coeffs_of_identity (α β : Lvl 0) (n : ℕ) (hn : 0 < n) {F : Lvl 1} (hFL : IsLaurentB F = true)
    (V : ℤ → Lvl 0) (A B : ℤ) (hA : A ≤ 0) (hV : ∀ k, k ∉ Finset.Icc A B → V k = 0) (c₀ : ℚ)
    (w : Lvl 0)
    (hid : Dη α β n (lsum V A B) + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F) :
    ∀ m, dcoef α β n V m + (if m = 0 then w + (c₀ : Lvl 0) * α else 0) +
      (if m = n then (c₀ : Lvl 0) * β else 0) = coeffAt F m := by
  set H := max B 0 + n
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have ht := t_ne_zero1
  have hdz : ∀ k, k ∉ Finset.Icc A (B + n) → dcoef α β n V k = 0 := fun k hk => by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have h1 : V k = 0 := hV k (by simp only [Finset.mem_Icc]; omega)
    have h2 : V (k - n) = 0 := hV _ (by simp only [Finset.mem_Icc]; omega)
    simp [dcoef, h1, h2]
  have e1 : Dη α β n (lsum V A B) = lsum (dcoef α β n V) A H := by
    rw [Dη_lsum α β n V A B hV]
    exact (lsum_widen (B := B + n) (B' := H) le_rfl (by omega) hdz).symm
  have e2 : (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w =
      lsum (fun m => if m = 0 then w + (c₀ : Lvl 0) * α else 0) A H +
      lsum (fun m => if m = n then (c₀ : Lvl 0) * β else 0) A H := by
    rw [lsum_single (by simp only [Finset.mem_Icc]; omega),
      lsum_single (by simp only [Finset.mem_Icc]; omega), Dη_t]
    field_simp
    simp only [map_add, map_mul, map_ratCast, zpow_zero, zpow_natCast]
    ring
  rw [add_assoc, e1, e2, lsum_add, lsum_add] at hid
  have := coeffAt_of_eq_lsum hFL (A := A) (B := H) (fun k hk => by
    have h1 := hdz k (fun h => hk (by obtain ⟨a, b⟩ := Finset.mem_Icc.mp h
                                      exact Finset.mem_Icc.mpr ⟨a, by omega⟩))
    have h2 : k ≠ 0 := fun h => hk (by subst h; exact Finset.mem_Icc.mpr ⟨hA, by omega⟩)
    have h3 : k ≠ n := fun h => hk (by subst h; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp [h1, h2, h3]) hid.symm
  intro m
  rw [this m]
  ring

/-! ## `chainCore`'s `noSol` exits (after the re-review's `Loop2.lean`) -/

theorem classNZ_error {α β : Lvl 0} {n : ℕ} {F : Lvl 1} {lo hi : ℤ} {j : ℕ} {e : ChainErr}
    (h : classNZ α β n F lo hi j = .error e) :
    ∃ p ∈ topDown α β n F (classDesc lo hi n j) [], p.1 < lo ∧ p.2 ≠ 0 := by
  unfold classNZ at h
  dsimp only at h
  split at h
  · rename_i p hp
    have hmem := List.mem_of_find?_eq_some hp
    have hpr := List.find?_some hp
    simp only [decide_eq_true_eq] at hpr
    exact ⟨p, hmem, hpr.1, hpr.2⟩
  · cases h

theorem classesNZ_error {α β : Lvl 0} {n : ℕ} {F : Lvl 1} {lo hi : ℤ} :
    ∀ {js : List ℕ} {e : ChainErr}, classesNZ α β n F lo hi js = .error e →
      ∃ j ∈ js, ∃ e', classNZ α β n F lo hi j = .error e' := by
  intro js
  induction js with
  | nil => intro e h; simp [classesNZ, pure, Except.pure] at h
  | cons j js ih =>
    intro e h
    cases hc : classNZ α β n F lo hi j with
    | error e' => exact ⟨j, List.mem_cons_self .., e', hc⟩
    | ok vj =>
      cases hr : classesNZ α β n F lo hi js with
      | error e' =>
        obtain ⟨j', hj', e'', h'⟩ := ih hr
        exact ⟨j', List.mem_cons_of_mem _ hj', e'', h'⟩
      | ok r => simp [classesNZ, hc, hr, bind, Except.bind, pure, Except.pure] at h

/-- The three `noSol` exits, with their data. -/
lemma chainCore_noSol' {α β : Lvl 0} {n : ℕ} {F : Lvl 1} {j : ℕ} {m : ℤ}
    (h : chainCore α β n F = .error (.noSol j m)) :
    (∃ j' ∈ (List.range n).drop 1, ∃ p ∈ tdj α β n F (-(tPow F : ℤ))
        ((F.1.num.natDegree : ℤ) - tPow F) j', p.1 < -(tPow F : ℤ) ∧ p.2 ≠ 0) ∨
    (bottomUp α β n F (classDesc (-(tPow F : ℤ)) (-1) n 0).reverse [] = .error (.noSol j m)) ∨
    (∃ vneg, bottomUp α β n F (classDesc (-(tPow F : ℤ)) (-1) n 0).reverse [] = .ok vneg ∧
      Build.ratOf ((coeffAt F n - Tower.base.D (look (topDown α β n F
          (classDesc (2 * (n : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) n 0) vneg) n) -
          ((n : ℤ) : Lvl 0) * α * look (topDown α β n F
          (classDesc (2 * (n : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) n 0) vneg) n) / β) =
        none) := by
  unfold chainCore at h
  by_cases hb : β = 0 ∨ n = 0
  · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hb, if_false, bind, Except.bind, pure, Except.pure] at h
    cases hc : classesNZ α β n F (-(tPow F : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F)
        ((List.range n).drop 1) with
    | error e =>
      obtain ⟨j', hj', e', h'⟩ := classesNZ_error hc
      exact .inl ⟨j', hj', classNZ_error h'⟩
    | ok v₁ =>
      rw [hc] at h
      cases hb2 : bottomUp α β n F (classDesc (-(tPow F : ℤ)) (-1) n 0).reverse [] with
      | error e => rw [hb2] at h; cases h; exact .inr (.inl rfl)
      | ok vneg =>
        rw [hb2] at h
        dsimp only at h
        split at h
        · simp at h
        · rename_i hr
          refine .inr (.inr ⟨vneg, rfl, ?_⟩)
          cases hx : Build.ratOf _ with
          | none => rfl
          | some c => exact (hr c (by rw [← hx])).elim


/-! ## Uniqueness of the chain's steps -/

/-- **`bottomUp` cannot report `noSol`** when a solution's coefficients `V` exist: each step's RDE
has `V_m` as a solution, and the step's solution is `V_m` (uniqueness, `hom`). -/
lemma bottomUp_noSol_false {α β : Lvl 0} {n : ℕ} {F : Lvl 1} (hn : 0 < n) (V : ℤ → Lvl 0)
    (hom : ∀ k : ℤ, k ≠ 0 → ∀ f : Lvl 0, Tower.base.D f + (k : Lvl 0) * α * f = 0 → f = 0)
    (hE : ∀ m : ℤ, m < 0 → Tower.base.D (V m) + (m : Lvl 0) * α * V m +
      ((m - n : ℤ) : Lvl 0) * β * V (m - n) = coeffAt F m) :
    ∀ (ms : List ℤ) (acc : List (ℤ × Lvl 0)), ms.Pairwise (· < ·) →
    (∀ m ∈ ms, m < 0 ∧ m % (n : ℤ) = 0) →
    (∀ k : ℤ, k % (n : ℤ) = 0 → k < 0 → k ∉ ms → look acc k = V k) →
    ∀ j m', bottomUp α β n F ms acc ≠ .error (.noSol j m') := by
  intro ms
  induction ms with
  | nil => intro acc _ _ _ j m' h; simp [bottomUp] at h
  | cons m ms ih =>
    intro acc hp hms hinv j m' h
    rw [List.pairwise_cons] at hp
    obtain ⟨hm0, hmc⟩ := hms m (List.mem_cons_self ..)
    have hacc : look acc (m - n) = V (m - n) := hinv _ (by rw [Int.sub_emod_right]; exact hmc)
      (by omega) (fun h' => by
        rcases List.mem_cons.mp h' with h' | h'
        · omega
        · have := hp.1 _ h'; omega)
    have hVm : Tower.base.D (V m) + (((m : ℚ) : Lvl 0) * α) * V m =
        coeffAt F m - (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n) := by
      rw [hacc]; have := hE m hm0; push_cast at this ⊢; linear_combination this
    simp only [bottomUp] at h
    revert h
    have hsol := (rdeBase_spec.1 (((m : ℚ) : Lvl 0) * α) (coeffAt F m -
      (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n))).2
    revert hsol
    generalize rdeBase (((m : ℚ) : Lvl 0) * α) (coeffAt F m -
      (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n)) = R
    intro hsol h
    cases R with
    | sol y =>
      have hy := hsol.1 y rfl
      have hyV : y = V m := by
        have := hom m (by omega) (y - V m) (by
          rw [map_sub]; push_cast at hy hVm ⊢; linear_combination hy - hVm)
        exact sub_eq_zero.mp this
      refine ih ((m, y) :: acc) hp.2 (fun k hk => hms k (List.mem_cons_of_mem _ hk)) ?_ j m' h
      intro k hkc hk hkms
      rw [look_cons]
      split_ifs with hmk
      · rw [← hmk, hyV]
      · exact hinv k hkc hk (fun h' => by
          rcases List.mem_cons.mp h' with h' | h'
          · exact hmk h'.symm
          · exact hkms h')
    | no => exact hsol.2.1 rfl ⟨V m, hVm⟩
    | undecided qs => cases h
    | err => cases h

end Risch.NLM.Core

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly Core
open scoped Differential

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0Exact2 : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- **The core of X-S4**: on a problem the front end computed, if the chain answers
`notElementary`, no coefficient function `V` (finite support), `c₀ ∈ ℚ`, `w ∈ ℚ(x)` satisfies the
equations `E_m` (ADR §2.4). X-S4 and X-S7's descent both end here. -/
theorem chain_no_coeffs (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) {j : ℕ} {m : ℤ}
    (h : chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m)
    (V : ℤ → Lvl 0) (A B : ℤ) (hVs : ∀ k, k ∉ Finset.Icc A B → V k = 0) (c₀ : ℚ) (w : Lvl 0)
    (hE : ∀ m', dcoef (alphaOf P) (betaOf P) P.n V m' +
      (if m' = 0 then w + (c₀ : Lvl 0) * alphaOf P else 0) +
      (if m' = P.n then (c₀ : Lvl 0) * betaOf P else 0) = coeffAt P.F m') : False := by
  obtain ⟨hn2, hβ, -, -, -⟩ := g0x_side e P hP
  obtain ⟨hq, -, ha0, -⟩ := toG0X_spec hP
  have hq0 := Core.chooseQ_ne_zero hq
  have hn : 0 < P.n := by omega
  have hn' : (0 : ℤ) < P.n := by exact_mod_cast hn
  set α := alphaOf P with hα
  set β := betaOf P
  set n := P.n
  set F := P.F
  set D := Tower.base.D
  have hEm : ∀ m : ℤ, m ≠ 0 → m ≠ (n : ℤ) → D (V m) + (m : Lvl 0) * α * V m +
      ((m - n : ℤ) : Lvl 0) * β * V (m - n) = coeffAt F m := fun m h0 hn0 => by
    have := hE m; rw [if_neg h0, if_neg hn0, add_zero, add_zero] at this; exact this
  have hom : ∀ k : ℤ, k ≠ 0 → ∀ f : Lvl 0, D f + (k : Lvl 0) * α * f = 0 → f = 0 :=
    fun k hk f hf => hom_zero ha0 hq0 hn hk (by rw [hα, alphaOf] at hf; exact hf)
  set lo := -(tPow F : ℤ)
  set hi := (F.1.num.natDegree : ℤ) - tPow F
  have hlo : lo ≤ 0 := by simp [lo]
  have hout : ∀ k, (k < lo ∨ hi < k) → coeffAt F k = 0 := fun k hk =>
    coeffAt_out (fun h => by obtain ⟨a, b⟩ := Finset.mem_Icc.mp h; omega)
  have hβk : ∀ k : ℤ, k ≠ 0 → (k : Lvl 0) * β ≠ 0 := fun k hk =>
    mul_ne_zero (by exact_mod_cast hk) hβ
  -- below `lo`, the coefficients vanish
  have bstep : ∀ k, k < lo → V (k - n) = 0 → V k = 0 := by
    intro k hk h1
    refine hom k (by omega) _ ?_
    have := hEm k (by omega) (by omega)
    rw [h1, hout k (.inl hk)] at this
    linear_combination this
  have bottom : ∀ k, k < lo → V k = 0 := by
    have : ∀ t : ℕ, ∀ k, k ≤ A + t → k < lo → V k = 0 := by
      intro t
      induction t with
      | zero =>
        intro k hk hkl
        by_cases hkA : k < A
        · exact hVs k (fun h => by have := (Finset.mem_Icc.mp h).1; omega)
        · exact bstep k hkl (hVs _ (fun h => by have := (Finset.mem_Icc.mp h).1; omega))
      | succ t ih =>
        intro k hk hkl
        by_cases hk' : k ≤ A + t
        · exact ih k hk' hkl
        · exact bstep k hkl (ih _ (by push_cast at hk; omega) (by omega))
    intro k hk
    exact this (k - A).toNat k (by omega) hk
  -- above `hi − n`, the coefficients vanish (for `k ≢ 0` or `k > 0`)
  have tstep : ∀ k, hi - n < k → k ≠ 0 → k + n ≠ 0 → V (k + n) = 0 → V k = 0 := by
    intro k hk h0 h0' h1
    have := hEm (k + n) h0' (by omega)
    rw [h1, hout _ (.inr (by omega)), show k + n - n = k by ring] at this
    simp only [map_zero, mul_zero, add_zero, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_left (hβk k h0)
  have top : ∀ k, (k % (n : ℤ) ≠ 0 ∨ 0 < k) → hi - n < k → V k = 0 := by
    have : ∀ t : ℕ, ∀ k, max B hi - t ≤ k → (k % (n : ℤ) ≠ 0 ∨ 0 < k) → hi - n < k → V k = 0 := by
      intro t
      induction t with
      | zero =>
        intro k hk hc hkh
        have hk0 : k ≠ 0 := by
          rintro rfl; rcases hc with hc | hc
          · exact hc (Int.zero_emod _)
          · omega
        have hkn : k + n ≠ 0 := by
          intro h'; rcases hc with hc | hc
          · exact hc (by rw [show k = -(n : ℤ) by omega, Int.neg_emod_self])
          · omega
        exact tstep k hkh hk0 hkn
          (hVs _ (fun h => by have := (Finset.mem_Icc.mp h).2; push_cast at hk; omega))
      | succ t ih =>
        intro k hk hc hkh
        have hk0 : k ≠ 0 := by
          rintro rfl; rcases hc with hc | hc
          · exact hc (Int.zero_emod _)
          · omega
        have hkn : k + n ≠ 0 := by
          intro h'; rcases hc with hc | hc
          · exact hc (by rw [show k = -(n : ℤ) by omega, Int.neg_emod_self])
          · omega
        by_cases hkB : max B hi < k
        · exact hVs k (fun h => by have := (Finset.mem_Icc.mp h).2; omega)
        refine tstep k hkh hk0 hkn (ih _ (by push_cast at hk; omega) ?_ (by omega))
        rcases hc with hc | hc
        · left; rwa [← Int.emod_eq_add_self_emod]
        · right; omega
    intro k hc hk
    exact this ((max B hi) - k).toNat k (by omega) hc hk
  -- the chain's exit
  unfold chain at h
  split at h
  · split_ifs at h
  · rename_i jj mm hc
    cases h
    rcases chainCore_noSol' hc with ⟨j', hj', p, hp, hplo, hp0⟩ | hbu | ⟨vneg, hok, hrat⟩
    · -- a class `j ≠ 0`: its list is the solution's coefficients
      have hj'n : 1 ≤ j' ∧ j' < n := by
        rw [List.mem_iff_getElem] at hj'
        obtain ⟨i, hi', rfl⟩ := hj'
        simp only [List.getElem_drop, List.getElem_range, List.length_drop, List.length_range] at hi' ⊢
        omega
      have agree : ∀ t : ℕ, ∀ k, hi - t ≤ k → k % (n : ℤ) = j' → lo - n ≤ k →
          look (tdj α β n F lo hi j') k = V k := by
        intro t
        induction t with
        | zero =>
          intro k hk hkj _
          rw [tdj_top α β F lo hi (by omega), top k (.inl (by rw [hkj]; omega)) (by omega)]
        | succ t ih =>
          intro k hk hkj hkl
          by_cases hkt : hi - n < k
          · rw [tdj_top α β F lo hi hkt, top k (.inl (by rw [hkj]; omega)) hkt]
          · have hm : k + n ∈ classDesc lo hi n j' :=
              mem_classDesc.mpr ⟨by omega, by omega, by rw [← Int.emod_eq_add_self_emod]; exact hkj⟩
            have htd := topDown_eq α β n F hn (classDesc lo hi n j') [] (classDesc_desc lo hi n j')
              (k + n) hm
            rw [← tdj, show k + n - n = k by ring, ih (k + n) (by push_cast at hk; omega)
              (by rw [← Int.emod_eq_add_self_emod]; exact hkj) (by omega)] at htd
            have hk0 : k ≠ 0 := by rintro rfl; rw [Int.zero_emod] at hkj; omega
            have hkn0 : k + n ≠ 0 := by
              intro h'; rw [show k = -(n : ℤ) by omega, Int.neg_emod_self] at hkj; omega
            have hkn1 : k + n ≠ n := by omega
            have heq := hEm (k + n) hkn0 hkn1
            rw [show k + n - n = k by ring] at heq
            rw [htd]
            have hkb := hβk k hk0
            field_simp
            push_cast at heq ⊢
            linear_combination -heq
      have hpk := tdj_res α β F lo hi hn p hp
      have hpl : lo - n ≤ p.1 := by
        rcases topDown_key α β F hp with ⟨m, hm, h'⟩ | h'
        · have := (mem_classDesc.mp hm).1; omega
        · simp at h'
      have hlook := look_of_mem_nodup (tdj_nodup α β F lo hi) hp
      rw [agree (hi - p.1).toNat p.1 (by omega) hpk hpl, bottom p.1 hplo] at hlook
      exact hp0 hlook.symm
    · -- class 0 below 0: `bottomUp`'s RDE has the solution's coefficient as a solution
      refine bottomUp_noSol_false hn V hom (fun m hm => hEm m (by omega) (by omega)) _ []
        ((List.pairwise_reverse).mpr ((classDesc_desc lo (-1) n 0).imp id)) (fun m hm => ?_)
        (fun k hk hk0 hkms => ?_) _ _ hbu
      · have := mem_classDesc.mp (List.mem_reverse.mp hm); exact ⟨by omega, this.2.2⟩
      · rw [look_nil, bottom k (by
          by_contra hkl
          exact hkms (List.mem_reverse.mpr (mem_classDesc.mpr ⟨by omega, by omega, hk⟩)))]
    · -- `E_n`: the solution's `c₀` is the chain's `c`, a rational
      obtain ⟨b1, -⟩ := bottomUp_spec α β n F hn _ [] vneg
        ((List.pairwise_reverse).mpr ((classDesc_desc lo (-1) n 0).imp id)) hok
      set ms0 := classDesc (2 * (n : ℤ)) hi n 0
      set T0 := topDown α β n F ms0 vneg
      have agree : ∀ t : ℕ, ∀ k, hi - t ≤ k → k % (n : ℤ) = 0 → (n : ℤ) ≤ k → look T0 k = V k := by
        intro t
        induction t with
        | zero =>
          intro k hk hk0 hkn
          rw [topDown_other α β n F ms0 vneg k (fun m hm h' => by
              have := (mem_classDesc.mp hm).2.1; omega),
            b1 k (fun h' => by have := (mem_classDesc.mp (List.mem_reverse.mp h')).2.1; omega),
            look_nil, top k (.inr (by omega)) (by omega)]
        | succ t ih =>
          intro k hk hk0 hkn
          by_cases hkt : hi - n < k
          · rw [topDown_other α β n F ms0 vneg k (fun m hm h' => by
                have := (mem_classDesc.mp hm).2.1; omega),
              b1 k (fun h' => by have := (mem_classDesc.mp (List.mem_reverse.mp h')).2.1; omega),
              look_nil, top k (.inr (by omega)) hkt]
          · have hm : k + n ∈ ms0 :=
              mem_classDesc.mpr ⟨by omega, by omega, by rw [← Int.emod_eq_add_self_emod]; exact_mod_cast hk0⟩
            have htd := topDown_eq α β n F hn ms0 vneg (classDesc_desc _ _ n 0) (k + n) hm
            rw [show k + n - n = k by ring, ih (k + n) (by push_cast at hk; omega)
              (by rw [← Int.emod_eq_add_self_emod]; exact hk0) (by omega)] at htd
            have hk0' : k ≠ 0 := by omega
            have heq := hEm (k + n) (by omega) (by omega)
            rw [show k + n - n = k by ring] at heq
            rw [htd]
            have hkb := hβk k hk0'
            field_simp
            push_cast at heq ⊢
            linear_combination -heq
      have hvn : look T0 n = V n := agree (hi - n).toNat n (by omega) (Int.emod_self) le_rfl
      have hEn := hE n
      rw [if_neg (by omega), if_pos rfl, add_zero] at hEn
      have hc : (coeffAt F n - D (look T0 n) - ((n : ℤ) : Lvl 0) * α * look T0 n) / β =
          (c₀ : Lvl 0) := by
        rw [hvn, div_eq_iff hβ]
        unfold dcoef at hEn
        rw [sub_self] at hEn
        push_cast at hEn ⊢
        linear_combination -hEn
      rw [hc] at hrat
      obtain ⟨q', hq'⟩ := ratOf_rat (n := 0) c₀
      rw [hq'] at hrat
      cases hrat
  · cases h


/-- **X-S4. The chain's `notElementary` is exact** on every problem the front end computes:
no Laurent `v ∈ ℚ(x)(t)`, `c₀ ∈ ℚ`, `w ∈ ℚ(x)` give `F = Dη v + c₀·Dη t / t + w`. (Uses
`rdeBase_no`, (F3) for `P` (X-S5), `β ≠ 0` and uniqueness of every step; ADR §2.4.) -/
theorem chain_notElementary (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) {j : ℕ} {m : ℤ}
    (h : chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m) :
    ¬ ∃ v : Lvl 1, IsLaurentB v = true ∧ ∃ (c₀ : ℚ) (w : Lvl 0),
      Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F := by
  rintro ⟨v, hvL, c₀, w, hid⟩
  obtain ⟨hn2, -, -, -, -⟩ := g0x_side e P hP
  have hFL := toG0X_laurent hP
  have hn : 0 < P.n := by omega
  set V := coeffAt v
  set A := min (-(tPow v : ℤ)) 0
  set B := (v.1.num.natDegree : ℤ) - tPow v
  have hVs : ∀ k, k ∉ Finset.Icc A B → V k = 0 := fun k hk => coeffAt_out (fun h => hk (by
    obtain ⟨a, b⟩ := Finset.mem_Icc.mp h; exact Finset.mem_Icc.mpr ⟨le_trans (min_le_left _ _) a, b⟩))
  have hv : v = lsum V A B := by
    conv_lhs => rw [laurent_repr hvL]
    exact (lsum_widen (min_le_left _ _) le_rfl (fun k hk => coeffAt_out hk)).symm
  rw [hv] at hid
  exact chain_no_coeffs e P hP h V A B hVs c₀ w
    (coeffs_of_identity _ _ _ hn hFL V A B (min_le_right _ _) hVs c₀ w hid)

end Risch.NLM
