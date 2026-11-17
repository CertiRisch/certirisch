import Risch.Const.Sound
import Risch.Build.Totality
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# ADR 0026, KC6: the formal model of an `integral` answer (S3)

**`integrateC_nonvacuous`** (KC6): an `integral` answer has a model where `e` and `G` are defined,
the exp/log structure `ofFamilies θ ρ` on the computed tower's own field. Without regularity, the
two injectivity hypotheses of `ofFamilies` come from `famOK`:
* `θ ↦ Σ kθ` injective: the `θ` are ℚ-independent (`famOK`'s prefix checks, `spanQ_spec`);
* `k ↦ ∏ ρᵏ` injective: if `∏ ρᵈ = 1`, then `Σ d w = 0`, so `d` vanishes on the non-constant steps
  (their `w` are ℚ-independent); a constant `exp` step's `ρ` is its generator, and a product of
  generator powers is a rational only with exponent `0` (`zpow_X_eq_C`, by induction on the
  tower); the constant `log` steps' `ρ` are rationals, multiplicatively independent by `expSpan`
  (`p`-adic valuations and `solveArr`'s inconsistency certificate).
Then every walked value is its subterm's value, as in `towerModel` (`LocalInv`).
-/

set_option linter.unusedSectionVars false

namespace Risch.Const

open Risch Risch.Build
open scoped Differential Matrix

/-! ## Independence from `famOK`'s prefix checks -/

/-- `famOK`'s check on a list of indices: each element's value is outside the ℚ-span of the earlier
ones (`spanQ` returns `none`). -/
def IndepAt {k m : ℕ} (f : Fin m → Lvl k) (js : List (Fin m)) : Prop :=
  ∀ i j, js[i]? = some j →
    (spanQ (fun a : Fin (js.take i).toArray.size => f (js.take i).toArray[a]) (f j)).isNone = true

theorem spanQ_isNone_congr {k m : ℕ} (f : Fin m → Lvl k) (v : Lvl k) {l l' : List (Fin m)}
    (h : l = l') :
    (spanQ (fun a : Fin l.toArray.size => f l.toArray[a]) v).isNone =
      (spanQ (fun a : Fin l'.toArray.size => f l'.toArray[a]) v).isNone := by
  subst h; rfl

theorem sum_toArray {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    ∑ a : Fin l.toArray.size, g l.toArray[a] = (l.map g).sum := by
  change ∑ a : Fin l.length, g l[a] = _
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem IndepAt.init {k m : ℕ} {f : Fin m → Lvl k} {js : List (Fin m)} {j : Fin m}
    (h : IndepAt f (js ++ [j])) : IndepAt f js := by
  intro i j' hij
  have hi : i < js.length := (List.getElem?_eq_some_iff.mp hij).1
  have h1 : (js ++ [j])[i]? = some j' := by rw [List.getElem?_append_left hi]; exact hij
  rw [← spanQ_isNone_congr f (f j') (List.take_append_of_le_length hi.le)]
  exact h i j' h1

theorem IndepAt.last {k m : ℕ} {f : Fin m → Lvl k} {js : List (Fin m)} {j : Fin m}
    (h : IndepAt f (js ++ [j])) (r : Fin js.toArray.size → ℚ) :
    combQ r (fun a : Fin js.toArray.size => f js.toArray[a]) ≠ f j := by
  have h1 : (js ++ [j])[js.length]? = some j := by simp
  have h2 := h _ _ h1
  rw [spanQ_isNone_congr f (f j) (List.take_left' rfl)] at h2
  exact (spanQ_spec _ _).2 (Option.isNone_iff_eq_none.mp h2) r

/-- **Independence**: a ℚ-combination supported on a duplicate-free list that passes the prefix
checks vanishes only with zero coefficients. -/
theorem IndepAt.eq_zero {k m : ℕ} {f : Fin m → Lvl k} :
    ∀ {js : List (Fin m)}, js.Nodup → IndepAt f js → ∀ r : Fin m → ℚ, (∀ j, j ∉ js → r j = 0) →
      combQ r f = 0 → ∀ j, r j = 0 := by
  intro js
  induction js using List.reverseRecOn with
  | nil => intro _ _ r hr _ j; exact hr j (by simp)
  | append_singleton js j ih =>
    intro hnd h r hr h0
    have hjs : j ∉ js := by
      intro hj; exact (List.nodup_append.mp hnd).2.2 j hj j (List.mem_singleton_self j) rfl
    have hsum : combQ r f = (js.map fun x => (r x : Lvl k) * f x).sum + (r j : Lvl k) * f j := by
      unfold combQ
      rw [← Finset.sum_subset (Finset.subset_univ (js ++ [j]).toFinset)
        (fun x _ hx => by rw [hr x (by simp at hx; simp [hx.1, hx.2])]; simp)]
      rw [List.sum_toFinset _ hnd]
      simp
    have hrj : r j = 0 := by
      by_contra hne
      apply h.last (fun a => -r js.toArray[a] / r j)
      have hc : ((r j : ℚ) : Lvl k) ≠ 0 := by exact_mod_cast hne
      unfold combQ
      rw [sum_toArray js (fun x => ((-r x / r j : ℚ) : Lvl k) * f x)]
      have : (js.map fun x => (r x : Lvl k) * f x).sum = -((r j : Lvl k) * f j) := by
        rw [hsum] at h0; linear_combination h0
      have e2 : (js.map fun x => ((-r x / r j : ℚ) : Lvl k) * f x).sum =
          -((js.map fun x => (r x : Lvl k) * f x).sum) / (r j : Lvl k) := by
        have ht : ∀ x, ((-r x / r j : ℚ) : Lvl k) * f x =
            ((r x : Lvl k) * f x) * (-((r j : ℚ) : Lvl k)⁻¹) := by intro x; push_cast; ring
        simp only [ht]; rw [List.sum_map_mul_right]; ring
      rw [e2, this]; field_simp
    intro x
    by_cases hx : x = j
    · subst hx; exact hrj
    · refine ih (List.nodup_append.mp hnd).1 h.init r (fun y hy => ?_) ?_ x
      · by_cases hyj : y = j
        · subst hyj; exact hrj
        · exact hr y (by simp [hy, hyj])
      · exact h0

/-- `famOK`'s rational constant `log` arguments, in order. -/
def ratLogArgs (s : St) : List ℚ :=
  ((constIdx s).filter fun j => Tower.isLog s.T j).filterMap fun j => ratOf (s.T.rad j)

section FamOK

variable {s : St} (h : famOK s = true)
include h

theorem famOK_theta : IndepAt s.T.theta (List.finRange s.n) := by
  intro i j hij
  unfold famOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.1.1 i (List.getElem?_eq_some_iff.mp hij).1
  simp only [hij] at this
  exact this

theorem famOK_w : IndepAt s.T.w ((List.finRange s.n).filter fun j => !((constIdx s).contains j)) := by
  intro i j hij
  unfold famOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.1.2 i (List.getElem?_eq_some_iff.mp hij).1
  simp only [hij] at this
  exact this

theorem famOK_ratLog : ∀ j ∈ constIdx s, Tower.isLog s.T j = true → (ratOf (s.T.rad j)).isSome := by
  intro j hj hl
  unfold famOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
  have := h.1.2 _ ⟨j, hj, rfl⟩
  simpa [hl] using this

theorem famOK_qs : ∀ i q, (ratLogArgs s)[i]? = some q →
    q ≠ 0 ∧ expSpan q ((ratLogArgs s).take i) = false := by
  intro i q hiq
  unfold famOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 i (List.getElem?_eq_some_iff.mp hiq).1
  simp only [ratLogArgs] at hiq
  simp only [hiq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact this

end FamOK

/-! ## Multiplicative independence of the rational constant `log` arguments (`expSpan`) -/

/-- `expSpan`'s exponent of `p` in `q` (`p`-adic valuation for a prime `p`). -/
def pev (q : ℚ) (p : ℕ) : ℚ := ((mult p q.num.natAbs : ℤ) - (mult p q.den : ℤ) : ℤ)

theorem pev_eq {q : ℚ} {p : ℕ} (hp : p.Prime) : pev q p = padicValRat p q := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [pev, mult, Nat.primeFactorsList_count_eq, Nat.factorization_def _ hp,
    padicValRat.eq_1, padicValInt]

/-- **`expSpan`'s `false` is sound**: no rational combination of the `ρ`'s exponent vectors gives
`κ`'s (at every prime). -/
theorem expSpan_sound {κ : ℚ} {ρs : List ℚ} (h : expSpan κ ρs = false) (x : Fin ρs.length → ℚ)
    (hx : ∀ p, p.Prime → ∑ i, x i * pev ρs[i] p = pev κ p) : False := by
  unfold expSpan at h
  simp only at h
  set ps := ((κ :: ρs).flatMap fun q =>
    Nat.primeFactorsList q.num.natAbs ++ Nat.primeFactorsList q.den).dedup with hps
  set A : Array (Array ℚ) := (ps.map fun p => (ρs.map fun ρ => pev ρ p).toArray).toArray with hA
  set b : Array ℚ := (ps.map fun p => pev κ p).toArray with hb
  have hprime : ∀ p ∈ ps, p.Prime := by
    intro p hp
    simp only [hps, List.mem_dedup, List.mem_flatMap, List.mem_append] at hp
    obtain ⟨q, -, hq | hq⟩ := hp <;> exact Nat.prime_of_mem_primeFactorsList hq
  change (match Linear.solveArr ps.length ρs.length A b with
    | .inl _ => true
    | .inr _ => false) = false at h
  have hsol := Linear.solveArr_eq ps.length ρs.length A b
  have hsp := Linear.solve_spec ps.length ρs.length (Linear.Arr.toMatrix ps.length ρs.length A)
    (Linear.Arr.toVec ps.length b)
  cases hs : Linear.solveArr ps.length ρs.length A b with
  | inl y => rw [hs] at h; simp at h
  | inr y =>
    rw [hs, Sum.map_inr] at hsol
    rw [← hsol] at hsp
    obtain ⟨hyA, hyb⟩ := hsp
    apply hyb
    have hM : Linear.Arr.toMatrix ps.length ρs.length A *ᵥ x = Linear.Arr.toVec ps.length b := by
      funext i
      have := hx ps[(i : ℕ)] (hprime _ (List.getElem_mem _))
      simp only [Matrix.mulVec, dotProduct, Linear.Arr.toMatrix, Linear.Arr.toVec, hA, hb,
        Array.getD_eq_getD_getElem?]
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        Option.map_some, Option.getD_some]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [← hM, Matrix.dotProduct_mulVec, hyA]; simp

theorem sum_fin_list {β M : Type*} [AddCommMonoid M] (l : List β) (g : β → M) :
    ∑ k : Fin l.length, g l[k] = (l.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- **The rational arguments are multiplicatively independent**: with `famOK`'s prefix checks, a
vanishing valuation combination has zero coefficients. -/
theorem mult_indep {α : Type} (q : α → ℚ) (d : α → ℤ) : ∀ (L : List α),
    (∀ k a, L[k]? = some a → expSpan (q a) ((L.take k).map q) = false) →
    (∀ p, p.Prime → (L.map fun a => (d a : ℚ) * pev (q a) p).sum = 0) → ∀ a ∈ L, d a = 0 := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _ a ha; simp at ha
  | append_singleton L a ih =>
    intro H hv
    have hLa : (L ++ [a])[L.length]? = some a := by simp
    have hda : d a = 0 := by
      by_contra hne
      have hS := H L.length a hLa
      rw [List.take_left' rfl] at hS
      apply expSpan_sound hS (fun k => -(d (L[finCongr (List.length_map _) k]) : ℚ) / d a)
      intro p hp
      have h1 := hv p hp
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero] at h1
      have hc : (d a : ℚ) ≠ 0 := by exact_mod_cast hne
      have hl : (L.map q).length = L.length := List.length_map _
      have e1 : ∑ k : Fin (L.map q).length, -(d (L[finCongr hl k]) : ℚ) / d a *
          pev (L.map q)[k] p = -(L.map fun b => (d b : ℚ) * pev (q b) p).sum / d a := by
        rw [Fintype.sum_equiv (finCongr hl) _ (fun k => -(d L[k] : ℚ) / d a * pev (q L[k]) p)
          (fun k => by simp)]
        rw [sum_fin_list L (fun b => -(d b : ℚ) / d a * pev (q b) p)]
        have ht : ∀ b, -(d b : ℚ) / d a * pev (q b) p = ((d b : ℚ) * pev (q b) p) * (-(d a : ℚ)⁻¹) :=
          fun b => by ring
        simp only [ht]; rw [List.sum_map_mul_right]; ring
      rw [e1]; field_simp; linear_combination -h1
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · refine ih (fun k c hkc => ?_) (fun p hp => ?_) b hb
      · have hk : k < L.length := (List.getElem?_eq_some_iff.mp hkc).1
        have := H k c (by rw [List.getElem?_append_left hk]; exact hkc)
        rwa [List.take_append_of_le_length hk.le] at this
      · have h1 := hv p hp
        simpa [hda] using h1
    · rw [List.mem_singleton.mp hb]; exact hda

/-! ## Generators are not products of lower elements (the constant `exp` steps) -/

theorem intDegree_X_zpow {K : Type} [Field K] (c : ℤ) : ((RatFunc.X : RatFunc K) ^ c).intDegree = c := by
  have hpow : ∀ m : ℕ, ((RatFunc.X : RatFunc K) ^ m).intDegree = m := fun m => by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
  rcases Int.eq_nat_or_neg c with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hpow]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, hpow]

/-- **The new generator's nonzero powers are not lower-level elements.** -/
theorem t_zpow_ne_up {n : ℕ} {c : ℤ} (hc : c ≠ 0) (a : Lvl n) : Lvl.t n ^ c ≠ Lvl.up a := by
  intro h
  have h1 : Frac.toRFHom ((Frac.X : Frac (Lvl n)) ^ c) = Frac.toRFHom (Frac.C a) := congrArg _ h
  rw [map_zpow₀] at h1
  simp only [Frac.toRFHom_apply] at h1
  rw [Frac.toRF_X, Frac.toRF_C] at h1
  have := congrArg RatFunc.intDegree h1
  rw [intDegree_X_zpow, RatFunc.intDegree_C] at this
  exact hc this

theorem Tower.isLog_last_log {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) :
    Tower.isLog (T.snoc (.log u hu)) (Fin.last n) = true := by simp [Tower.isLog]

theorem Tower.isLog_last_exp {n : ℕ} (T : Tower n) (b : Lvl n) :
    Tower.isLog (T.snoc (.exp b)) (Fin.last n) = false := by simp [Tower.isLog]

theorem Tower.isLog_castSucc {n : ℕ} (T : Tower n) (st : Step n) (i : Fin n) :
    Tower.isLog (T.snoc st) i.castSucc = Tower.isLog T i := by
  cases st <;> simp [Tower.isLog]

theorem Tower.rad_ne_zero {n : ℕ} (T : Tower n) (j : Fin n) : T.rad j ≠ 0 := (Tower.rad_spec T j).1

theorem zprod_snoc_up {n : ℕ} (T : Tower n) (st : Step n) (d : Fin (n + 1) → ℤ) :
    zprod d (T.snoc st).rad = Lvl.up (zprod (fun i => d i.castSucc) T.rad) *
      (T.snoc st).rad (Fin.last n) ^ d (Fin.last n) := by
  unfold zprod
  rw [Fin.prod_univ_castSucc]
  simp only [Tower.rad_castSucc, map_prod, map_zpow₀]

/-- **The `exp` steps' exponents vanish** in a product of `ρ` powers that is rational, when every
`log` step with a nonzero exponent has a rational `ρ` (a constant step's argument). -/
theorem zprod_rat_exp_zero : ∀ {n : ℕ} (T : Tower n) (d : Fin n → ℤ),
    (∀ j, d j ≠ 0 → Tower.isLog T j = true → ∃ q : ℚ, T.rad j = (q : Lvl n)) →
    ∀ c : ℚ, zprod d T.rad = (c : Lvl n) → ∀ j, Tower.isLog T j = false → d j = 0 := by
  intro n T
  induction T with
  | base => intro _ _ _ _ j; exact j.elim0
  | @snoc k T st ih =>
    intro d hlog c hprod
    set A := zprod (fun i => d i.castSucc) (Tower.rad T) with hAdef
    have hA0 : A ≠ 0 := zprod_ne_zero (Tower.rad_ne_zero T) _
    rw [zprod_snoc_up] at hprod
    have hlog' : ∀ i, d i.castSucc ≠ 0 → Tower.isLog T i = true → ∃ q : ℚ, (Tower.rad T) i = (q : Lvl k) := by
      intro i hd hl
      obtain ⟨q, hq⟩ := hlog i.castSucc hd (by rw [Tower.isLog_castSucc]; exact hl)
      refine ⟨q, Lvl.up_injective ?_⟩
      rw [map_ratCast, ← hq, Tower.rad_castSucc]
    have hup : ∀ c' : ℚ, Lvl.up A = ((c' : ℚ) : Lvl (k + 1)) → ∀ i, Tower.isLog T i = false →
        d i.castSucc = 0 := by
      intro c' h i hi
      have hA : A = (c' : Lvl k) := Lvl.up_injective (by rw [h, map_ratCast])
      exact ih (fun i => d i.castSucc) hlog' c' hA i hi
    cases st with
    | log u hu =>
      have hrest : ∃ c' : ℚ, Lvl.up A = ((c' : ℚ) : Lvl (k + 1)) := by
        by_cases hdl : d (Fin.last k) = 0
        · refine ⟨c, ?_⟩; rw [hdl, zpow_zero, mul_one] at hprod; exact hprod
        · obtain ⟨q, hq⟩ := hlog (Fin.last k) hdl (Tower.isLog_last_log T u hu)
          have hq0 : ((q : ℚ) : Lvl (k + 1)) ≠ 0 := hq ▸ Tower.rad_ne_zero _ _
          refine ⟨c / q ^ d (Fin.last k), ?_⟩
          rw [hq] at hprod
          push_cast
          rw [eq_div_iff (zpow_ne_zero _ hq0), hprod]
      obtain ⟨c', hc'⟩ := hrest
      intro j hj
      refine Fin.lastCases (fun hj => ?_) (fun i hj => ?_) j hj
      · rw [Tower.isLog_last_log] at hj; cases hj
      · rw [Tower.isLog_castSucc] at hj; exact hup c' hc' i hj
    | exp b =>
      have hdl : d (Fin.last k) = 0 := by
        by_contra hdl
        apply t_zpow_ne_up hdl (((c : ℚ) : Lvl k) / A)
        have hrad : Tower.rad (T.snoc (.exp b)) (Fin.last k) = Lvl.t k := by simp [Tower.rad]
        rw [hrad] at hprod
        rw [map_div₀, map_ratCast, eq_div_iff ((map_ne_zero Lvl.up).mpr hA0), mul_comm]
        exact hprod
      rw [hdl, zpow_zero, mul_one] at hprod
      intro j hj
      refine Fin.lastCases (fun _ => hdl) (fun i hj => ?_) j hj
      rw [Tower.isLog_castSucc] at hj; exact hup c hprod i hj

/-! ## The two injectivity hypotheses of `ofFamilies` -/

theorem zcomb_eq_combQ {n : ℕ} (k : Fin n → ℤ) (g : Fin n → Lvl n) :
    zcomb k g = combQ (fun j => (k j : ℚ)) g := (combZ_eq_zcomb k g).symm

theorem combQ_sub' {n : ℕ} (r r' : Fin n → ℚ) (g : Fin n → Lvl n) :
    combQ r g - combQ r' g = combQ (fun j => r j - r' j) g := by
  unfold combQ; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring

theorem mem_constIdx {s : St} {j : Fin s.n} : j ∈ constIdx s ↔ s.T.w j = 0 := by
  simp [constIdx]

/-- **`θ ↦ Σ kθ` is injective** (`famOK`: the `θ` are ℚ-independent). -/
theorem theta_inj {s : St} (h : famOK s = true) : Function.Injective (zcomb · s.T.theta) := by
  intro k k' hk
  simp only at hk
  rw [zcomb_eq_combQ, zcomb_eq_combQ, ← sub_eq_zero, combQ_sub'] at hk
  have := IndepAt.eq_zero (List.nodup_finRange _) (famOK_theta h) _
    (fun j hj => absurd (List.mem_finRange j) hj) hk
  funext j
  have hj := this j
  simp only [sub_eq_zero, Int.cast_inj] at hj
  exact hj

theorem filterMap_eq_map_of {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a (List.mem_cons_self ..), List.map_cons,
      filterMap_eq_map_of f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem padicValRat_list_prod {α : Type} {p : ℕ} [Fact p.Prime] (q : α → ℚ) (d : α → ℤ) :
    ∀ (l : List α), (∀ a ∈ l, q a ≠ 0) →
      padicValRat p (l.map fun a => q a ^ d a).prod = (l.map fun a => d a * padicValRat p (q a)).sum
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have hl : ∀ b ∈ l, q b ≠ 0 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hprod : (l.map fun a => q a ^ d a).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      simp only [List.mem_map, not_exists, not_and]
      intro b hb h0; exact zpow_ne_zero _ (hl b hb) h0
    rw [List.map_cons, List.prod_cons, padicValRat.mul (zpow_ne_zero _ ha) hprod, padicValRat.zpow,
      padicValRat_list_prod q d l hl, List.map_cons, List.sum_cons]

/-- **`k ↦ ∏ ρᵏ` is injective** (`famOK`): the non-constant exponents vanish by the `w`'s
independence, the constant `exp` ones by `zprod_rat_exp_zero`, the constant `log` ones by
`mult_indep`. -/
theorem rho_inj {s : St} (h : famOK s = true) : Function.Injective (zprod · s.T.rad) := by
  intro k k' hk
  simp only at hk
  have hρ := Tower.rad_ne_zero s.T
  set d : Fin s.n → ℤ := k - k' with hd
  have hd1 : zprod d s.T.rad = 1 := by
    have e : zprod k s.T.rad = zprod k' s.T.rad * zprod d s.T.rad := by
      rw [← zprod_add hρ]; congr 1; funext j; simp [hd]
    rw [hk] at e
    exact (mul_eq_left₀ (zprod_ne_zero hρ k')).mp e.symm
  -- (i) the non-constant exponents
  have hD : s.T.D (zcomb d s.T.theta) = 0 := by
    let _ : Differential (Lvl s.n) := ⟨s.T.D⟩
    have e := deriv_zprod hρ (fun j => rad_hD s.T j) d
    rw [hd1, mul_one] at e
    exact e.symm.trans (Derivation.map_one_eq_zero _)
  rw [D_zcomb_theta] at hD
  have hnc : ∀ j, j ∉ constIdx s → d j = 0 := by
    let r : Fin s.n → ℚ := fun j => if j ∈ constIdx s then 0 else (d j : ℚ)
    have hr : combQ r s.T.w = 0 := by
      rw [← hD]; unfold combQ
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ constIdx s
      · simp [r, hj, mem_constIdx.mp hj]
      · simp [r, hj]
    have := IndepAt.eq_zero ((List.nodup_finRange _).filter _) (famOK_w h) r
      (fun j hj => by
        have : j ∈ constIdx s := by simpa [List.mem_filter] using hj
        simp [r, this]) hr
    intro j hj
    have hj' := this j
    simp only [r, hj, ite_false, Int.cast_eq_zero] at hj'
    exact hj'
  -- (ii) the constant `exp` exponents
  have hratOf : ∀ j ∈ constIdx s, Tower.isLog s.T j = true →
      ratOf (s.T.rad j) = some ((ratOf (s.T.rad j)).getD 0) := by
    intro j hj hl
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (famOK_ratLog h j hj hl)
    rw [hq]; rfl
  have hexp : ∀ j, Tower.isLog s.T j = false → d j = 0 := by
    refine zprod_rat_exp_zero s.T d (fun j hdj hl => ?_) 1 (by rw [hd1]; simp)
    have hj : j ∈ constIdx s := by by_contra hj; exact hdj (hnc j hj)
    exact ⟨_, ratOf_spec (hratOf j hj hl)⟩
  -- (iii) the constant `log` exponents
  let L := (constIdx s).filter fun j => Tower.isLog s.T j
  let q : Fin s.n → ℚ := fun j => (ratOf (s.T.rad j)).getD 0
  have hLmem : ∀ a, a ∈ L ↔ a ∈ constIdx s ∧ Tower.isLog s.T a = true := by
    intro a; simp [L, List.mem_filter]
  have hLq : ∀ a ∈ L, ratOf (s.T.rad a) = some (q a) := fun a ha =>
    hratOf a ((hLmem a).mp ha).1 ((hLmem a).mp ha).2
  have hratLog : ratLogArgs s = L.map q := filterMap_eq_map_of _ _ L hLq
  have hnd : L.Nodup := ((List.nodup_finRange _).filter _).filter _
  have hsupp : ∀ j, j ∉ L → d j = 0 := by
    intro j hj
    by_cases hc : j ∈ constIdx s
    · have hl : Tower.isLog s.T j = false := by
        by_contra hl; exact hj ((hLmem j).mpr ⟨hc, by simpa using hl⟩)
      exact hexp j hl
    · exact hnc j hc
  have hprodQ : (L.map fun a => q a ^ d a).prod = 1 := by
    have e1 : zprod d s.T.rad = (L.map fun j => s.T.rad j ^ d j).prod := by
      unfold zprod
      rw [← List.prod_toFinset _ hnd]
      refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      rw [hsupp j (by simpa using hj), zpow_zero]
    have e2 : (L.map fun j => s.T.rad j ^ d j).prod =
        (((L.map fun a => q a ^ d a).prod : ℚ) : Lvl s.n) := by
      rw [Rat.cast_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
      simp only [Function.comp_apply, Rat.cast_zpow]
      rw [ratOf_spec (hLq a ha)]
    rw [e1, e2] at hd1
    exact_mod_cast hd1
  have hq0 : ∀ a ∈ L, q a ≠ 0 := by
    intro a ha
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
    exact (famOK_qs h k (q a) (by rw [hratLog, List.getElem?_map, hk]; rfl)).1
  have hlogc := mult_indep q d L
    (fun k a hka => by
      have := (famOK_qs h k (q a) (by rw [hratLog, List.getElem?_map, hka]; rfl)).2
      rw [hratLog] at this; rwa [List.map_take])
    (fun p hp => by
      have := Fact.mk hp
      have e := padicValRat_list_prod (p := p) q d L hq0
      rw [hprodQ, padicValRat.one] at e
      have e' : ((0 : ℤ) : ℚ) = (((L.map fun a => d a * padicValRat p (q a)).sum : ℤ) : ℚ) := by
        rw [e]
      rw [Int.cast_list_sum, List.map_map] at e'
      rw [Int.cast_zero] at e'
      rw [e']
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      simp [pev_eq hp])
  funext j
  have hdj : d j = 0 := by
    by_cases hj : j ∈ L
    · exact hlogc j hj
    · exact hsupp j hj
  simpa [hd, sub_eq_zero] using hdj

/-! ## The model -/

/-- `towerModel`'s evaluation (ADR 0008, `LocalInv.eval`) for `ofFamilies` with any injectivity
proofs, in place of regularity: every visited value is its subterm's value, and the subterm is
defined. The proof is `LocalInv.eval`'s, unchanged. -/
theorem LocalInv.evalF {e : Expr} {s : St} (h : LocalInv e.subterms s)
    (hθi : Function.Injective (zcomb · s.T.theta)) (hρi : Function.Injective (zprod · s.T.rad)) :
    letI : Differential (Lvl s.n) := ⟨s.T.D⟩
    ∀ (e' : Expr) (p : ℕ) (v : Lvl s.n), (p, v) ∈ s.val → e.subterms[p]? = some e' →
      e'.Defined (ofFamilies s.T.theta s.T.rad (Tower.rad_ne_zero s.T) (rad_hD s.T) hθi hρi)
          (Lvl.x s.n) ∧
        e'.eval (ofFamilies s.T.theta s.T.rad (Tower.rad_ne_zero s.T) (rad_hD s.T) hθi hρi)
          (Lvl.x s.n) = v := by
  let _ : Differential (Lvl s.n) := ⟨s.T.D⟩
  intro e'
  induction e' with
  | x =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    exact ⟨trivial, this.symm⟩
  | rat q =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    exact ⟨trivial, this.symm⟩
  | add b c ihb ihc =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, vc, hb, hc, rfl⟩ := this
    have hmem := List.mem_of_getElem? hp
    have hb' := ihb _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    have hc' := ihc _ _ (St.mem_val_of_get hc)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    exact ⟨⟨hb'.1, hc'.1⟩, by simp only [Expr.eval, hb'.2, hc'.2]⟩
  | mul b c ihb ihc =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, vc, hb, hc, rfl⟩ := this
    have hmem := List.mem_of_getElem? hp
    have hb' := ihb _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    have hc' := ihc _ _ (St.mem_val_of_get hc)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    exact ⟨⟨hb'.1, hc'.1⟩, by simp only [Expr.eval, hb'.2, hc'.2]⟩
  | neg b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    exact ⟨hb'.1, by simp only [Expr.eval, hb'.2]⟩
  | inv b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, h0, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    exact ⟨⟨hb'.1, by rw [hb'.2]; exact h0⟩, by simp only [Expr.eval, hb'.2]⟩
  | zpow b k ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, h0, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    exact ⟨⟨hb'.1, by rw [hb'.2]; exact h0⟩, by simp only [Expr.eval, hb'.2]⟩
  | exp b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, k, rfl, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    refine ⟨⟨hb'.1, ?_⟩, ?_⟩
    · rw [hb'.2]; exact ofFamilies_mem_A k
    · simp only [Expr.eval]; rw [hb'.2]; exact ofFamilies_E k
  | log b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, k, rfl, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    refine ⟨⟨hb'.1, ?_⟩, ?_⟩
    · rw [hb'.2]; exact ofFamilies_mem_P k
    · simp only [Expr.eval]; rw [hb'.2]; exact ofFamilies_Lg k


/-! ## KC6 -/

set_option linter.unusedVariables false in
/-- **KC6 (non-vacuity).** An `integral` answer has a model where `e` and `G` are defined (so every
side condition holds there): the formal model on the tower's own field. *Plan: `ofFamilies` with
`θ = s.T.theta`, `ρ = s.T.rad` (`hD` by the tower's construction; injectivity from `famOK`: the
`θ` by independence, the `ρ` by `Dρ/ρ = Dθ`, the `w` of the non-constant steps, then unique
factorization for the rational arguments and algebraic independence of the constant `exp`
generators); every walked value is then its subterm's value, as in `towerModel`.* -/
theorem integrateC_nonvacuous (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    letI : Differential (Lvl s.n) := ⟨s.T.D⟩
    ∃ S : ExpLog (Lvl s.n), e.Defined S (Lvl.x s.n) ∧ G.Defined S (Lvl.x s.n) := by
  let _ : Differential (Lvl s.n) := ⟨s.T.D⟩
  have hinv : LocalInv (Expr.add e G).subterms s :=
    walk_induction' (LocalInv (Expr.add e G).subterms) (LocalInv.init _)
      (fun _ _ _ _ hv h => h.visit hv) hw
  have heS : e ∈ (Expr.add e G).subterms :=
    Expr.mem_subterms.mpr (Expr.allSub_trans (Expr.mem_allSub_self e)
      (Expr.child_mem_allSub (by simp [Expr.children])))
  have hGS : G ∈ (Expr.add e G).subterms :=
    Expr.mem_subterms.mpr (Expr.allSub_trans (Expr.mem_allSub_self G)
      (Expr.child_mem_allSub (by simp [Expr.children])))
  obtain ⟨ve, vG, hve, hvG, -⟩ := hid
  have hev := LocalInv.evalF hinv (theta_inj hfam) (rho_inj hfam)
  exact ⟨_, (hev e _ ve (St.mem_val_of_get hve) (getElem?_posOf heS)).1,
    (hev G _ vG (St.mem_val_of_get hvG) (getElem?_posOf hGS)).1⟩

end Risch.Const
