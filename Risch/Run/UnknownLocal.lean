import Risch.Run.CitedUndecided

/-!
# P11-iff (a): the local corollary (§8.4 form), signed off 2026-11-05 (A1)

The cited question carries its RDE at the degree-bound site (`PLDQ.inst`). `PLDQ.Good q` is the
local right-hand side: `α = m·Db + Dz/z` for some `m ∈ ℤ`, `z ≠ 0`, and the cited polynomial RDE
has a solution of degree `≤ max(bound, m)` (`Risch/Exp/Spec/DriverDefs.lean`).
* **`rischP11a_unknown_local_imp`** (every `unknown`): if `∫ f` is elementary, some cited question is
  `Good` (the RDE specs carry `Good`; `bound_of_pend`: the true bound is `max(bound, m)`).
* **`rischP11a_unknown_local_iff`** (a single cited question at the top exp step's coefficient RDE:
  degree-bound site, `q.j + 2 = n`): `∫ f` is elementary **iff** `q` is `Good`. The converse is
  `rdeExp_recP` (the cited RDE's solutions are carried back to the coefficient RDE) and
  `expPoly_a0_of_eq_deriv` (the other coefficients are solved and `a₀` has an integral).

Elsewhere (other sites, nested questions) only the implication holds: a yes at p.190 changes the
special denominator, and inside the cancellation loop a solvable inner RDE can be followed by a
later "no" (ADR 0005 "P11-iff status 1", (a)).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

universe u

namespace Risch.Exp

set_option linter.unusedSectionVars false

/-- **Transfer, both ways**: on a regular tower, elementary integrability (new constants allowed)
holds in the model iff it holds in a realization. -/
theorem transfer_iff {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {C L : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) (f : Lvl n) :
    (letI : Differential (MO C n) := ⟨MD C T⟩;
      HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) ↔
    HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have key := hasElementaryIntegralAnyConstants_congr (ρ.equivModel hreg).toRingEquiv
    (fun y => ρ.equivModel_MD hreg y) (constantsAlgClosed_MO hreg C) (emb C n f)
  rw [key]
  show HasElementaryIntegralAnyConstants L (ρ.equivModel hreg (emb C n f)) ↔ _
  rw [ρ.equivModel_emb hreg]

theorem rischP11a_runU_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischP11a T f = .unknown (.parametricLogDeriv qs hne)) :
    runU T f = .undecided qs := by
  unfold rischP11a at h
  cases hr : runU T f with
  | int v logs roots => rw [hr] at h; simp only at h; split_ifs at h <;> cases h
  | no => rw [hr] at h; cases h
  | undecided qs' =>
    rw [hr] at h
    simp only at h
    split_ifs at h with h'
    · cases h; rfl
    · cases h
  | internalError => rw [hr] at h; cases h
  | notYetImplemented => rw [hr] at h; cases h

/-- The implication form for any correct oracle. -/
theorem runUWith_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ}
    (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hr : runUWith orc T f = .undecided qs) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good := by
  intro hel
  by_contra hng
  push Not at hng
  exact transfer_negative hreg ρ f ((runUWith_undecided orc hc T hT hreg f C qs hr).2 hng) hel

/-- **The local corollary, implication form** (every `unknown`): if `∫ f` is elementary, some
cited question is `Good`. -/
theorem rischP11a_unknown_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischP11a T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good := by
  intro hel
  by_contra hng
  push Not at hng
  exact transfer_negative hreg ρ f
    ((runUWith_undecided expFam expFam_oracleCorrect T hT hreg f C qs
      (rischP11a_runU_undecided T f qs hne h)).2 hng) hel

/-! ## The run's questions sit at least two levels below the top -/

theorem mem_flat_P {n : ℕ} {T' : Tower n} (b0 : Lvl n) (P : PLDQ (T'.snoc (.exp b0)) → Prop)
    (l : List (ℤ × RdeOutX T')) (hl : ∀ r ∈ l, ∀ qs, r.2 = .undecided qs → ∀ q₀ ∈ qs, P (q₀.lift _))
    (q : PLDQ (T'.snoc (.exp b0)))
    (hq : q ∈ l.flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []) : P q := by
  obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
  revert hqr
  have hc := hl r hr
  generalize r.2 = o at hc
  cases o with
  | undecided qsi =>
    intro hqr
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hqr
    exact hc _ rfl q₀ hq₀
  | _ => intro hqr; cases hqr

set_option maxHeartbeats 4000000 in
theorem runUcoreWith_j (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)), runUcoreWith orc T f = .undecided qs → ∀ q ∈ qs, q.j + 2 ≤ n
  | 0, .base, f, qs, h => absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.log u hu), f, qs, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    exact absurd h (ofRunResG_NU _ _)
  | k + 1, .snoc T' (.exp b0), f, qs, h => by
    rw [runUcoreWith_exp] at h
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    unfold stepExpUWith at h
    simp only at h
    split at h
    · cases h
    · cases h
    rename_i v₀ logs roots s a _
    have hrs : ∀ r ∈ (s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeXWith orc T' (((i : ℤ) : Lvl _) * T'.D b0) (a i))), ∀ qs, r.2 = .undecided qs →
        ∀ q₀ ∈ qs, (q₀.lift (.exp b0)).j + 2 ≤ k + 1 := by
      intro r _ qs _ q₀ _
      have := q₀.hj
      show q₀.j + 2 ≤ k + 1
      omega
    split at h
    · cases h
    cases hd : runUcoreWith orc T' (a 0) with
    | internalError => rw [hd] at h; cases h
    | notYetImplemented => rw [hd] at h; cases h
    | no => rw [hd] at h; cases h
    | undecided qd =>
      rw [hd] at h
      simp only at h
      split_ifs at h
      cases h
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact mem_flat_P b0 (fun q => q.j + 2 ≤ k + 1) _ hrs q hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        have := runUcoreWith_j orc T' (a 0) qd hd q₀ hq₀
        show q₀.j + 2 ≤ k + 1
        omega
    | int v' logs' roots' =>
      rw [hd] at h
      simp only at h
      split_ifs at h
      cases h
      exact mem_flat_P b0 (fun q => q.j + 2 ≤ k + 1) _ hrs

/-! ## A good top-level degree-bound question solves its coefficient RDE -/

theorem rdeXWith_top_good (orc : ElemOracleFam) (hc : OracleCorrect orc) {m : ℕ} (T' : Tower m) (hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower T') (F G : Lvl m) (qs : List (PLDQ T'))
    (h : rdeXWith orc T' F G = .undecided qs) (q₀ : PLDQ T') (hq₀ : q₀ ∈ qs) (hj : q₀.j + 1 = m)
    (hs : q₀.site = .degreeBound) (hg : q₀.Good) : ∃ y : Lvl m, T'.D y + F * y = G := by
  cases T' with
  | base => have := q₀.hj; omega
  | snoc T'' st =>
    cases st with
    | log u hu => exact absurd h (rdeLog_NU T'' u hu _ F G qs)
    | exp b1 =>
      have hT'' : Tower.IsLogBelowExp T'' := hT'
      have hwn : wnCheck T'' b1 F = true := WN.weakNorm_total_exp T'' b1 hT'' hreg F
      have hrec := rdeExp_recP T'' b1 hT'' hreg (orc T'') (hc.at hT''
        hreg.of_snoc) (rdeXWith orc T'') (derivXWith orc T'') F G hwn qs h q₀ hq₀ (by omega) hs
      obtain ⟨a, b, c, hinst, hrc⟩ := hrec
      obtain ⟨m, z, -, -, hpoly⟩ := hg
      obtain ⟨r, -, hr⟩ := hpoly a b c hinst
      exact hrc ⟨r, hr⟩

/-! ## The local iff -/

set_option maxHeartbeats 4000000 in
/-- **The local corollary for any correct oracle** (P11-iff (a), §8.4 form, signed off as A1): for a single cited question
at the degree-bound site of the top exp step's coefficient RDE (`q.j + 2 = n`), `∫ f` is elementary
(new constants allowed, any realization) **iff** `q` is `Good`: `α = m·Db + Dz/z` for some `m`,
`z ≠ 0`, and the cited polynomial RDE has a solution of degree `≤ max(bound, m)`. -/
theorem runUWith_local_iff (orc : ElemOracleFam) (hc : OracleCorrect orc) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (q : PLDQ T)
    (hr : runUWith orc T f = .undecided [q]) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good := by
  constructor
  · intro hel
    obtain ⟨q', hq', hg⟩ := runUWith_local_imp orc hc T hT hreg f [q] hr ρ hel
    rw [List.mem_singleton] at hq'
    exact hq' ▸ hg
  intro hg
  rw [← transfer_iff hreg ρ f]
  cases T with
  | base => omega
  | @snoc m T' st =>
  cases st with
  | log u hu => exact absurd hr (runUWith_logTower orc (T'.snoc (.log u hu)) hT f [q])
  | exp b0 =>
  have hT' : Tower.IsLogBelowExp T' := hT
  have hreg' : IsRegularTower T' := hreg.of_snoc
  let _ : Differential (Lvl m) := ⟨T'.D⟩
  let _ : Differential (MO C m) := ⟨MD C T'⟩
  have hB : Tower.isLogBelowExpB (T'.snoc (.exp b0)) = true := (isLogBelowExpB_iff _).mpr hT
  have hr' : stepExpUWith orc T' b0 (runUcoreWith orc T') f = .undecided [q] := by
    have := hr
    unfold runUWith at this
    rw [if_pos hB, runUcoreWith_exp] at this
    exact this
  cases hs' : expLogStage (T'.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpUWith at hr'; simp only [hs'] at hr'; cases hr'
  | err => unfold stepExpUWith at hr'; simp only [hs'] at hr'; cases hr'
  | ok v₀ logs roots s a =>
  unfold stepExpUWith at hr'
  simp only [hs'] at hr'
  split at hr'
  · cases hr'
  rename_i hE
  cases hd : runUcoreWith orc T' (a 0) with
  | internalError => rw [hd] at hr'; simp only [reduceCtorEq] at hr'
  | notYetImplemented => rw [hd] at hr'; simp only [reduceCtorEq] at hr'
  | no => rw [hd] at hr'; simp only [reduceCtorEq] at hr'
  | undecided qd =>
    exfalso
    rw [hd] at hr'
    simp only at hr'
    split_ifs at hr'
    simp only [RunResU.undecided.injEq] at hr'
    have hqd := (runUcoreWith_undecided orc hc C T' hT' hreg' (a 0) qd hd).1
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hqd
    have hmem : q₀.lift (.exp b0) ∈ [q] := by
      rw [← hr']; exact List.mem_append_right _ (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩)
    rw [List.mem_singleton] at hmem
    have h1 := runUcoreWith_j orc T' (a 0) qd hd q₀ hq₀
    have h2 : (q₀.lift (.exp b0)).j = q₀.j := rfl
    rw [hmem] at h2
    omega
  | int v' logs' roots' =>
  rw [hd] at hr'
  simp only at hr'
  split_ifs at hr' with hN hQ
  simp only [RunResU.undecided.injEq] at hr'
  have heqs := hr'
  let F : ℤ → RdeOutX T' := fun (i : ℤ) => rdeXWith orc T' (((i : ℤ) : Lvl m) * T'.D b0) (a i)
  -- every coefficient RDE is solvable
  have hsol : ∀ i ∈ s, ∃ y : Lvl m, T'.D y + ((i : Lvl m) * T'.D b0) * y = a i := by
    intro i hi
    have hi' : i ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
    have e1 := any_err_false' _ F hE i hi'
    have e2 := any_no_false _ F hN i hi'
    cases hFi : F i with
    | sol y => exact ⟨y, rdeXWith_sol orc T' _ _ y hFi⟩
    | no => exact absurd hFi e2
    | err => exact absurd hFi e1
    | undecided qsi =>
      have hne' := rdeXWith_NE orc T' _ _ qsi hFi
      obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hne'
      have hm := mem_qs_of b0 _ F i hi' qsi hFi q₀ hq₀
      replace hm : q₀.lift (.exp b0) ∈ [q] := by rw [← heqs]; exact hm
      rw [List.mem_singleton] at hm
      have hjq : (q₀.lift (.exp b0)).j = q₀.j := rfl
      rw [hm] at hjq
      have hs₀ : q₀.site = .degreeBound := by
        have : (q₀.lift (.exp b0)).site = q₀.site := rfl
        rw [hm] at this; rw [← this]; exact hs
      have hg₀ : q₀.Good := (good_lift (.exp b0) q₀).mp (hm ▸ hg)
      exact rdeXWith_top_good orc hc T' hT' hreg' _ _ qsi hFi q₀ hq₀ (by omega) hs₀ hg₀
  -- `a₀` has an elementary integral (in the model)
  have hcert := runUcoreWith_int_check orc T' (a 0) v' logs' roots' hd
  let ρ₀ : Realization T' C (MO C m) :=
    { ρ := emb C m
      deriv := emb_D C T'
      const := MD_algC C T'
      constants := fun y hy => MO_constants C T' hreg' y hy
      gen := emb_gen C m }
  have ha0 : HasElementaryIntegralAnyConstants (MO C m) (emb C m (a 0)) :=
    (integral_holds _ hcert ρ₀).anyConstants
  -- assemble (as `exp_step_no`)
  have : CharZero (MO C m) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C m)).injective
  obtain ⟨-, hroots⟩ := expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ _ _ hs'
  have e1 := expLogStage_ok_eq _ _ _ hs'
  have h0 := expLogStage_ok_zero _ _ _ hs'
  rw [exp_hasElem_iff T' b0 hreg C f v₀ logs roots s a hroots e1]
  have hη := not_isLogDerivRadical_emb T' b0 hreg C
  have hCF := constantsAlgClosed_MO hreg' C
  have hb : emb C m (T'.D b0) = (emb C m b0)′ := emb_D C T' b0
  have hall : ∀ i ∈ s, ∃ v : MO C m,
      v′ + (i : MO C m) * emb C m (T'.D b0) * v = emb C m (a i) := by
    intro i hi
    obtain ⟨v, hv⟩ := (rde_baseChange T' hreg' C _ _).mpr (hsol i hi)
    refine ⟨v, ?_⟩
    rw [map_mul, map_intCast] at hv
    exact hv
  choose v hv using hall
  let v' : ℤ → MO C m := fun i => if h : i ∈ s then v i h else 0
  have hv' : ∀ i ∈ s, (v' i)′ + (i : MO C m) * emb C m (T'.D b0) * v' i =
      emb C m (a i) := fun i hi => by simp only [v', dif_pos hi]; exact hv i hi
  rw [expPoly_a0_of_eq_deriv _ hη hCF (emb C m b0) hb s _ v' h0 hv']
  exact ha0

/-- **The local corollary** (P11-iff (a), §8.4 form, signed off as A1): for a single cited question
at the degree-bound site of the top exp step's coefficient RDE (`q.j + 2 = n`), `∫ f` is elementary
(new constants allowed, any realization) **iff** `q` is `Good`: `α = m·Db + Dz/z` for some `m`,
`z ≠ 0`, and the cited polynomial RDE has a solution of degree `≤ max(bound, m)`. -/
theorem rischP11a_unknown_local_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : rischP11a T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  runUWith_local_iff expFam expFam_oracleCorrect T hT hreg f q
    (rischP11a_runU_undecided T f [q] hne h) hs htop ρ

end Risch.Exp
