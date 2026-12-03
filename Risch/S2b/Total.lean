import Risch.S2b.Run
import Risch.Const.IntCheckK
import Risch.Exp.Spec.RunU

/-!
# ADR 0051 (S2b), stage S2b-F: totality over `K₀`, every tower (B-S3)

`runXE`'s `int` answers are checked certificates and it never fails, from the components' shapes
(`TotalE`): ADR 0039's `runXK_int_or_no_aux` with the exp case (`stepExpR_int_check` over `K₀`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

section Check

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **What the run's check of an exp stage gives** (`expLogStage_ok_eq` over `K₀`): the root sums
pass `rootOkC`, and `f = v₀′ + Σ ι(cᵢ)·uᵢ′/uᵢ + Σ contributions + Σ_{i ∈ {0} ∪ s} aᵢ tⁱ`, `0 ∉ s`. -/
theorem checkOkEK_eq (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) {s : Finset ℤ} {a : ℤ → K}
    (h : checkOkEK ι η₀ f v₀ logs roots = some (s, a)) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    roots.all (rootOkC (Frac.C.comp ι)) = true ∧
      f = v₀′ + (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum +
        (roots.map (contribK (Frac.C.comp ι))).sum + ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i ∧
      (0 : ℤ) ∉ s := by
  let _ : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  unfold checkOkEK at h
  split_ifs at h with hr
  obtain ⟨e, h0⟩ := Risch.Exp.laurentEntryX_spec _ h
  refine ⟨hr, ?_, h0⟩
  unfold remEK at e
  rw [← e]
  ring

/-- The entries of the run's list of coefficient RDEs that are neither `err` nor failing the check. -/
private theorem rs_ok (l : List ℤ) (F : ℤ → RdeAnsK K) (g : ℤ → K) (a : ℤ → K)
    (h : ((l.map fun i => (i, F i)).any fun r => match r.2 with
      | .err => true
      | .sol y => !rdeCheckK (g r.1) (a r.1) y
      | .no => false) = false) :
    ∀ i ∈ l, F i ≠ .err ∧ ∀ y, F i = .sol y → rdeCheckK (g i) (a i) y = true := by
  intro i hi
  have := List.any_eq_false.mp h (i, F i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  refine ⟨fun he => ?_, fun y hy => ?_⟩
  · simp [he] at this
  · simpa [hy] using this

private theorem rs_no (l : List ℤ) (F : ℤ → RdeAnsK K)
    (h : ((l.map fun i => (i, F i)).any fun r => match r.2 with | .no => true | _ => false) = false) :
    ∀ i ∈ l, F i ≠ .no := by
  intro i hi he
  have := List.any_eq_false.mp h (i, F i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  simp [he] at this

/-- **The decomposition of an exp level's `int` answer** (`stepExpR_int_cases` over `K₀`). -/
theorem stepExpK_int (ι : K₀ →+* K) (stage : ExpResC K₀ K) (η₀ : K) (f : Frac K)
    (rde : K → K → RdeAnsK K) (down : K → RunResC K₀ K) {V : Frac K} {L : List (K₀ × Frac K)}
    {R : List (RootSumC K₀ (Frac K))} (h : stepExpK ι stage η₀ f rde down = .int V L R) :
    ∃ v₀ logs roots s a v' logs' roots', ∃ y : ℤ → K,
      stage = .ok v₀ logs roots ∧ checkOkEK ι η₀ f v₀ logs roots = some (s, a) ∧
      down (a 0) = .int v' logs' roots' ∧
      (∀ i ∈ s, rde ((i : K) * η₀) (a i) = .sol (y i) ∧
        rdeCheckK ((i : K) * η₀) (a i) (y i) = true) ∧
      V = v₀ + ∑ i ∈ s, Frac.C (y i) * Frac.X ^ i + Frac.C v' ∧
      L = logs ++ logs'.map (fun cu => (cu.1, Frac.C cu.2)) ∧
      R = roots ++ roots'.map (RootSumC.map Frac.C) := by
  unfold stepExpK at h
  cases stage with
  | no => cases h
  | err => cases h
  | ok v₀ logs roots =>
    simp only at h
    cases hc : checkOkEK ι η₀ f v₀ logs roots with
    | none => rw [hc] at h; cases h
    | some sa =>
      obtain ⟨s, a⟩ := sa
      rw [hc] at h
      simp only at h
      cases hd : down (a 0) with
      | no => rw [hd] at h; split_ifs at h
      | internalError => rw [hd] at h; split_ifs at h
      | notYetImplemented => rw [hd] at h; split_ifs at h
      | int v' logs' roots' =>
        rw [hd] at h
        split_ifs at h; try (simp at h; done)
        injection h with hV hL hR
        let F : ℤ → RdeAnsK K := fun i => rde ((i : K) * η₀) (a i)
        let y : ℤ → K := fun i => match F i with | .sol y => y | _ => 0
        have hok := rs_ok (s.sort (· ≤ ·)) F (fun i => (i : K) * η₀) a
          (Bool.eq_false_iff.mpr ‹_›)
        have hno' := rs_no (s.sort (· ≤ ·)) F (Bool.eq_false_iff.mpr ‹_›)
        have hsol : ∀ i ∈ s, F i = .sol (y i) ∧ rdeCheckK ((i : K) * η₀) (a i) (y i) = true := by
          intro i hi
          have hi' : i ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
          obtain ⟨he, hc'⟩ := hok i hi'
          have hn := hno' i hi'
          cases hF : F i with
          | sol z =>
            have hy : y i = z := by simp only [y, hF]
            rw [hy]
            exact ⟨rfl, hc' z hF⟩
          | no => exact absurd hF hn
          | err => exact absurd hF he
        refine ⟨v₀, logs, roots, s, a, v', logs', roots', y, rfl, hc, hd, hsol, ?_, hL.symm,
          hR.symm⟩
        rw [← hV, List.map_map, Risch.Exp.sum_sort_map (M := Frac K)]
        congr 2
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Function.comp_apply]
        have := (hsol i hi).1
        simp only [F] at this
        simp only [this]


/-- **An exp level answers `int` or `no`** when its stage is `no` or a checked `ok`, its coefficient
RDEs (at `i ≠ 0`) never err and their `sol`s pass the check, and `down` answers `int` or `no`. -/
theorem stepExpK_cases (ι : K₀ →+* K) (stage : ExpResC K₀ K) (η₀ : K) (f : Frac K)
    (rde : K → K → RdeAnsK K) (down : K → RunResC K₀ K)
    (hst : stage = .no ∨ ∃ v₀ logs roots sa, stage = .ok v₀ logs roots ∧
      checkOkEK ι η₀ f v₀ logs roots = some sa)
    (hrde : ∀ i : ℤ, i ≠ 0 → ∀ g, rde ((i : K) * η₀) g ≠ .err ∧
      ∀ y, rde ((i : K) * η₀) g = .sol y → rdeCheckK ((i : K) * η₀) g y = true)
    (hdown : ∀ g, (∃ v l r, down g = .int v l r) ∨ down g = .no) :
    (∃ V L R, stepExpK ι stage η₀ f rde down = .int V L R) ∨
      stepExpK ι stage η₀ f rde down = .no := by
  rcases hst with h | ⟨v₀, logs, roots, ⟨s, a⟩, h, hc⟩
  · right; rw [h]; rfl
  have h0 := (checkOkEK_eq ι η₀ f v₀ logs roots hc).2.2
  have key : ∀ i ∈ s.sort (· ≤ ·), rde ((i : K) * η₀) (a i) ≠ .err ∧
      ∀ y, rde ((i : K) * η₀) (a i) = .sol y → rdeCheckK ((i : K) * η₀) (a i) y = true :=
    fun i hi => hrde i (fun e => h0 (by rw [← e]; exact (Finset.mem_sort _).mp hi)) (a i)
  unfold stepExpK
  rw [h]
  simp only [hc]
  rcases hdown (a 0) with ⟨v, l, r, hd⟩ | hd
  all_goals
    rw [hd]
    split_ifs with hb
  all_goals first
    | (right; rfl)
    | (left; exact ⟨_, _, _, rfl⟩)
    | (exfalso
       obtain ⟨r, hr, hrv⟩ := List.any_eq_true.mp hb
       obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
       obtain ⟨he, hc'⟩ := key i hi
       revert hrv
       cases hF : rde ((i : K) * η₀) (a i) with
       | err => exact absurd hF he
       | no => simp
       | sol y => simp [hc' y hF])

end Check

section Run

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **An exp level's `int` answer is a checked certificate** (`stepExpR_int_check` over `K₀`), given
the stage's nonzero log data and `down`'s checked certificates one level down. -/
theorem stepExpK_int_check {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n) (stage : ExpResC K₀ (LvlK K₀ n))
    (rde : LvlK K₀ n → LvlK K₀ n → RdeAnsK (LvlK K₀ n)) (down : LvlK K₀ n → RunResC K₀ (LvlK K₀ n))
    (hlogs : ∀ v₀ logs roots, stage = .ok v₀ logs roots → ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hdown : ∀ g v' l' r', down g = .int v' l' r' → checkTowerIntegralK T g ⟨v', l', r'⟩ = true)
    (f : LvlK K₀ (n + 1)) {V : LvlK K₀ (n + 1)} {L : List (K₀ × LvlK K₀ (n + 1))}
    {R : List (RootSumC K₀ (LvlK K₀ (n + 1)))}
    (h : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      stepExpK (LvlK.cst n) stage (T.D b) f rde down) = .int V L R) :
    checkTowerIntegralK (T.snoc (.exp b)) f ⟨V, L, R⟩ = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  obtain ⟨v₀, logs₀, roots₀, s, a, v', logs', roots', y, hst, hck, hd, hsol, rfl, rfl, rfl⟩ :=
    stepExpK_int _ _ _ _ _ _ h
  obtain ⟨hroots₀, he₀, h0⟩ := checkOkEK_eq (LvlK.cst n) (T.D b) f v₀ logs₀ roots₀ hck
  have hlogs₀ := hlogs _ _ _ hst
  have hc' := hdown _ _ _ _ hd
  rw [checkTowerIntegralK_iff] at hc' ⊢
  obtain ⟨hl', hr', he'⟩ := hc'
  have hup : ∀ x, (T.snoc (.exp b)).D (LvlK.up x) = LvlK.up (T.D x) :=
    fun x => TowerK.D_up T _ x
  refine ⟨fun cu hcu => ?_, fun rs hrs => ?_, ?_⟩
  · rcases List.mem_append.mp hcu with hcu | hcu
    · exact hlogs₀ cu hcu
    · obtain ⟨cu', hcu', rfl⟩ := List.mem_map.mp hcu
      exact ⟨(hl' cu' hcu').1, (_root_.map_ne_zero _).mpr (hl' cu' hcu').2⟩
  · rcases List.mem_append.mp hrs with hrs | hrs
    · exact List.all_eq_true.mp hroots₀ rs hrs
    · obtain ⟨rs', hrs', rfl⟩ := List.mem_map.mp hrs
      let _ : Differential (LvlK K₀ (n + 1)) := ⟨(T.snoc (.exp b)).D⟩
      exact rootOkC_map LvlK.up (LvlK.cst _) (fun x => (hup x).symm) rs' (hr' rs' hrs')
  · let _ : Differential (Frac (LvlK K₀ n)) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)⟩
    have hupd : ∀ x : LvlK K₀ n, (Frac.C x : Frac (LvlK K₀ n))′ = Frac.C (T.D x) :=
      fun x => hup x
    have hlow : (Frac.C (a 0) : Frac (LvlK K₀ n)) = (Frac.C v')′ +
        ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (LvlK K₀ n)))).map
          fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)).sum +
        ((roots'.map (RootSumC.map Frac.C)).map (contribK (Frac.C.comp (LvlK.cst n)))).sum := by
      have hl2 : ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (LvlK K₀ n)))).map
          fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)) =
          (logs'.map fun cu => LvlK.cst n cu.1 * (T.D cu.2 / cu.2)).map Frac.C := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun cu _ => ?_
        simp only [Function.comp_apply, map_mul, map_div₀, hupd]
      have hr2 : (roots'.map (RootSumC.map Frac.C)).map (contribK (Frac.C.comp (LvlK.cst n))) =
          (roots'.map (contribK (LvlK.cst n))).map Frac.C := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun rs _ => ?_
        exact contribK_map Frac.C (LvlK.cst n) rs
      rw [hl2, hr2, ← map_list_sum, ← map_list_sum, hupd, ← map_add, ← map_add]
      exact congrArg Frac.C he'
    have e3 : (∑ i ∈ s, Frac.C (y i) * Frac.X ^ i : Frac (LvlK K₀ n))′ =
        ∑ i ∈ s, Frac.C (a i) * Frac.X ^ i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hy : T.D (y i) + ((i : LvlK K₀ n) * T.D b) * y i = a i :=
        of_decide_eq_true (hsol i hi).2
      show Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)
          (Frac.C (y i) * Frac.X ^ i) = _
      rw [Risch.Exp.deriv_C_mul_X_zpowR, ← hy]
      rfl
    have hP : ∑ i ∈ insert 0 s, (Frac.C (a i) : Frac (LvlK K₀ n)) * Frac.X ^ i =
        Frac.C (a 0) + ∑ i ∈ s, Frac.C (a i) * Frac.X ^ i := by
      rw [Finset.sum_insert h0, zpow_zero, mul_one]
    show @Eq (Frac (LvlK K₀ n)) f ((v₀ + ∑ i ∈ s, Frac.C (y i) * Frac.X ^ i + Frac.C v')′ +
      ((logs₀ ++ logs'.map fun cu => (cu.1, Frac.C cu.2)).map
        fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)).sum +
      ((roots₀ ++ roots'.map (RootSumC.map Frac.C)).map
        (contribK (Frac.C.comp (LvlK.cst n)))).sum)
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_add, map_add, e3]
    rw [hP] at he₀
    have he₁ : @Eq (Frac (LvlK K₀ n)) f (v₀′ +
        (logs₀.map fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)).sum +
        (roots₀.map (contribK (Frac.C.comp (LvlK.cst n)))).sum +
        (Frac.C (a 0) + ∑ i ∈ s, Frac.C (a i) * Frac.X ^ i)) := he₀
    rw [hlow] at he₁
    rw [he₁]
    ring_nf

/-- **`runXE_int_or_no_aux` bounded by a level `j`** (E1b-T2): the components' hypotheses only at
steps `T.snoc s` of level `≤ j`, the conclusion on regular towers of level `≤ j`. -/
theorem runXE_int_or_no_le (P : RunParamsE K₀) (j : ℕ)
    (hs : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)), n < j →
      IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hs0 : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
      (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)), n < j →
      IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err)
    (hsE : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)), n < j →
      IsRegularTowerK (T.snoc (.exp b)) →
      P.stageE T b f = .no ∨ ∃ v₀ logs roots sa, P.stageE T b f = .ok v₀ logs roots ∧
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some sa ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hrde : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 → n < j →
      IsRegularTowerK (T.snoc (.exp b)) →
      P.rdeE T b ((i : LvlK K₀ n) * T.D b) g ≠ .err ∧
        ∀ y, P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .sol y →
          (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; rdeCheckK ((i : LvlK K₀ n) * T.D b) g y) = true) :
    ∀ {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n), n ≤ j → IsRegularTowerK T →
      (∃ v logs roots, runXE P T f = .int v logs roots ∧
        checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXE P T f = .no
  | 0, .base, f, _, _ => by
    left
    let _ : Differential K₀ := ⟨0⟩
    obtain ⟨v₀, logs, roots, p, hst, hck, hlogs⟩ := hs0 f
    have hrun : runXE P TowerK.base f =
        .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p))) logs roots := by
      change baseRunK P.stage0 f = _
      unfold baseRunK
      simp only [hst, hck]
      rfl
    refine ⟨_, _, _, hrun, ?_⟩
    obtain ⟨hroots, he⟩ := checkOkK_eq (RingHom.id K₀) 1 f v₀ logs roots hck
    have hD : (TowerK.base : TowerK K₀ 0).D (Frac.mk (RatFn.ofPoly (polyIntK p))) =
        Frac.mk (RatFn.ofPoly p) := deriv_polyIntK p
    rw [checkTowerIntegralK_iff]
    refine ⟨hlogs, fun rs hrs => List.all_eq_true.mp hroots rs hrs, ?_⟩
    let _ : Differential (Frac K₀) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : K₀))⟩
    have hD' : (Frac.mk (RatFn.ofPoly (polyIntK p)) : Frac K₀)′ = Frac.mk (RatFn.ofPoly p) := hD
    show f = (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p)))′ +
      (logs.map fun cu => Frac.C ((RingHom.id K₀) cu.1) * (cu.2′ / cu.2)).sum +
      (roots.map (contribK (Frac.C.comp (RingHom.id K₀)))).sum
    rw [map_add, hD']
    exact he.trans (by ring)
  | _, .snoc T (.log u hu), f, hn, hreg => by
    have hlt : _ < j := hn
    have hregT : IsRegularTowerK T := hreg.of_snoc
    let _ : Differential (LvlK K₀ _) := ⟨T.D⟩
    have ih := runXE_int_or_no_le P j hs hs0 hipp hsE hrde T
    change (∃ v logs roots, stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f
        (fun lc => P.LI T lc (T.D u / u)) (runXE P T) = .int v logs roots ∧ _) ∨
      stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f
        (fun lc => P.LI T lc (T.D u / u)) (runXE P T) = .no
    rcases hs T u hu f hlt hreg with hno | ⟨v₀, logs₀, roots₀, p, hst, hck, hlogs₀⟩
    · right; rw [hno]; rfl
    have hip := hipp T u hu p hlt hreg
    cases hl : ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0 with
    | err => exact absurd hl hip
    | no => right; simp only [stepRunK, hst, hck, hl]
    | done a₀ acc =>
      rcases ih a₀ hlt.le hregT with ⟨v', logs', roots', hd, hc'⟩ | hd
      · left
        refine ⟨_, _, _, by simp only [stepRunK, hst, hck, hl, hd]; rfl, ?_⟩
        rw [checkTowerIntegralK_iff] at hc' ⊢
        obtain ⟨hl', hr', he'⟩ := hc'
        obtain ⟨hroots₀, he₀⟩ := checkOkK_eq (LvlK.cst _) (T.D u / u) f v₀ logs₀ roots₀ hck
        have hip' := Run.ippLoop_done_eq (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) _ p 0 a₀
          acc hl
        have hup : ∀ x, (T.snoc (.log u hu)).D (LvlK.up x) = LvlK.up (T.D x) :=
          fun x => TowerK.D_up T _ x
        refine ⟨fun cu hcu => ?_, fun rs hrs => ?_, ?_⟩
        · rcases List.mem_append.mp hcu with hcu | hcu
          · exact hlogs₀ cu hcu
          · obtain ⟨cu', hcu', rfl⟩ := List.mem_map.mp hcu
            exact ⟨(hl' cu' hcu').1, (_root_.map_ne_zero _).mpr (hl' cu' hcu').2⟩
        · rcases List.mem_append.mp hrs with hrs | hrs
          · exact List.all_eq_true.mp hroots₀ rs hrs
          · obtain ⟨rs', hrs', rfl⟩ := List.mem_map.mp hrs
            let _ : Differential (LvlK K₀ (_ + 1)) := ⟨(T.snoc (.log u hu)).D⟩
            exact rootOkC_map LvlK.up (LvlK.cst _) (fun x => (hup x).symm) rs' (hr' rs' hrs')
        · let _ : Differential (Frac (LvlK K₀ _)) :=
            ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
          have hupd : ∀ x : LvlK K₀ _, (Frac.C x : Frac (LvlK K₀ _))′ = Frac.C (T.D x) :=
            fun x => hup x
          have hp' : (Frac.mk (RatFn.ofPoly p) : Frac (LvlK K₀ _)) = acc′ + Frac.C a₀ := by
            have := hip'
            rw [map_zero, add_zero] at this
            exact this
          have hlow : (Frac.C a₀ : Frac (LvlK K₀ _)) = (Frac.C v')′ +
              ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (LvlK K₀ _)))).map
                fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)).sum +
              ((roots'.map (RootSumC.map Frac.C)).map (contribK (Frac.C.comp (LvlK.cst _)))).sum := by
            have hl2 : ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (LvlK K₀ _)))).map
                fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)) =
                (logs'.map fun cu => LvlK.cst _ cu.1 * (T.D cu.2 / cu.2)).map Frac.C := by
              rw [List.map_map, List.map_map]
              refine List.map_congr_left fun cu _ => ?_
              simp only [Function.comp_apply, map_mul, map_div₀, hupd]
            have hr2 : (roots'.map (RootSumC.map Frac.C)).map (contribK (Frac.C.comp (LvlK.cst _))) =
                (roots'.map (contribK (LvlK.cst _))).map Frac.C := by
              rw [List.map_map, List.map_map]
              refine List.map_congr_left fun rs _ => ?_
              exact contribK_map Frac.C (LvlK.cst _) rs
            rw [hl2, hr2, ← map_list_sum, ← map_list_sum, hupd, ← map_add, ← map_add]
            exact congrArg Frac.C he'
          show f = (v₀ + acc + Frac.C v')′ +
            ((logs₀ ++ logs'.map fun cu => (cu.1, Frac.C cu.2)).map
              fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)).sum +
            ((roots₀ ++ roots'.map (RootSumC.map Frac.C)).map
              (contribK (Frac.C.comp (LvlK.cst _)))).sum
          rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_add,
            map_add]
          have he₁ : f = v₀′ + (logs₀.map fun cu => Frac.C (LvlK.cst _ cu.1) * (cu.2′ / cu.2)).sum +
              (roots₀.map (contribK (Frac.C.comp (LvlK.cst _)))).sum +
              Frac.mk (RatFn.ofPoly p) := he₀
          rw [hp', hlow] at he₁
          rw [he₁]
          ring_nf
          rfl
      · right; simp only [stepRunK, hst, hck, hl, hd]
  | _, .snoc T (.exp b), f, hn, hreg => by
    have hlt : _ < j := hn
    have hregT : IsRegularTowerK T := hreg.of_snoc
    let _ : Differential (LvlK K₀ _) := ⟨T.D⟩
    have ih := runXE_int_or_no_le P j hs hs0 hipp hsE hrde T
    change (∃ v logs roots, stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b)
        (runXE P T) = .int v logs roots ∧ _) ∨
      stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b) (runXE P T) = .no
    have hst : P.stageE T b f = .no ∨ ∃ v₀ logs roots sa, P.stageE T b f = .ok v₀ logs roots ∧
        checkOkEK (LvlK.cst _) (T.D b) f v₀ logs roots = some sa := by
      rcases hsE T b f hlt hreg with hno | ⟨v₀, logs₀, roots₀, sa, hst, hck, -⟩
      · exact Or.inl hno
      · exact Or.inr ⟨v₀, logs₀, roots₀, sa, hst, hck⟩
    rcases stepExpK_cases (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b) (runXE P T) hst
        (fun i hi g => hrde T b i g hi hlt hreg)
        (fun g => (ih g hlt.le hregT).imp (fun ⟨v, l, r, hr, _⟩ => ⟨v, l, r, hr⟩) id) with
      ⟨V, L, R, hr⟩ | hr
    · left
      refine ⟨V, L, R, hr, stepExpK_int_check T b _ _ _ (fun v₀ logs roots hok => ?_)
        (fun g v' l' r' hd => ?_) f hr⟩
      · rcases hsE T b f hlt hreg with hno | ⟨v₀', logs₀, roots₀, sa, hst', -, hl⟩
        · rw [hno] at hok; cases hok
        · rw [hst'] at hok
          injection hok with _ hL _
          subst hL
          exact hl
      · rcases ih g hlt.le hregT with ⟨v, l, r, hr', hc⟩ | hr'
        · rw [hr'] at hd
          injection hd with h1 h2 h3
          subst h1 h2 h3
          exact hc
        · rw [hr'] at hd; cases hd
    · exact Or.inr hr

/-- **The run's `int` answers are checked certificates, and it never fails** on every regular tower
over `K₀` (`runXK_int_or_no_aux` with the exp case), from the stage components' shapes and the
IPP loop's never-err. -/
theorem runXE_int_or_no_aux (P : RunParamsE K₀)
    (hs : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hs0 : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
      (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)),
      IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err)
    (hsE : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
      IsRegularTowerK (T.snoc (.exp b)) →
      P.stageE T b f = .no ∨ ∃ v₀ logs roots sa, P.stageE T b f = .ok v₀ logs roots ∧
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some sa ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0)
    (hrde : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
      IsRegularTowerK (T.snoc (.exp b)) →
      P.rdeE T b ((i : LvlK K₀ n) * T.D b) g ≠ .err ∧
        ∀ y, P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .sol y →
          (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; rdeCheckK ((i : LvlK K₀ n) * T.D b) g y) = true) :
    ∀ {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n), IsRegularTowerK T →
      (∃ v logs roots, runXE P T f = .int v logs roots ∧
        checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXE P T f = .no :=
  fun T f hreg => runXE_int_or_no_le P _ (fun T u hu f _ hr => hs T u hu f hr) hs0
    (fun T u hu p _ hr => hipp T u hu p hr) (fun T b f _ hr => hsE T b f hr)
    (fun T b i g hi _ hr => hrde T b i g hi hr) T f le_rfl hreg

/-- **B-S3. Totality over `K₀`, every tower:** never `unknown` (S10b extended). -/
theorem rischK₀E_total (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.TotalE check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : rischK₀E P check T f ≠ .unknown := by
  unfold rischK₀E
  beta_reduce
  cases hc : check T with
  | relation w => simp
  | failed => exact absurd hc (hP.check_ne_failed T)
  | regular =>
    have hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)),
        IsRegularTowerK (T.snoc (.log u hu)) →
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err := by
      intro n T u hu p hr
      let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
      exact ippLoop_ne_err_chk _ _ (fun a => hP.LI_ne_fail T u hu a hr)
        (fun q b c h => hP.LI_sol_ok T u hu q b c hr h) _ _ _ (Nat.lt_succ_self _)
    rcases runXE_int_or_no_aux P (fun T u hu f hr => hP.stage_ok T u hu f hr) hP.stage0_ok hipp
        (fun T b f hr => hP.stageE_ok T b f hr) (fun T b i g hi hr => hP.rdeE_ok T b i g hi hr)
        T f (hreg T hc) with ⟨v, logs, roots, hr, hck⟩ | hr
    · simp only [hr, hck, dite_true]
      simp
    · simp only [hr]
      simp

end Run

end Risch.S2b
