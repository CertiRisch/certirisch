import Risch.TB.Interface

/-!
# ADR 0055, stage 1: TB-S11, a free ledger's values are independent

The log entries' arguments are multiplicatively independent modulo `±1` in `K'` and the exponents
`ℚ`-linearly independent (`LedgerFree`); read by `κ` (injective) in a structure where the ledger's
data are defined, the logs of the arguments are `ℚ`-linearly independent (`Σ rᵢ Lg bᵢ = 0` gives
`Π bᵢ^{Nrᵢ} = E(0) = 1`), and so are the exponents.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- A rational vector has a common positive denominator. -/
theorem exists_common_den {n : ℕ} (r : Fin n → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ((N : ℚ) * r i).den = 1 := by
  refine ⟨∏ i, (r i).den, Finset.prod_pos fun i _ => (r i).den_pos, fun i => ?_⟩
  obtain ⟨M, hM⟩ : (r i).den ∣ ∏ j, (r j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hM, Nat.cast_mul, mul_comm ((r i).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
    show ((M : ℚ) * (r i).num) = ((M * (r i).num : ℤ) : ℚ) by push_cast; ring]
  exact Rat.den_intCast _

/-- The exp entries' exponents are a sublist of all the ledger's exponents. -/
theorem expAs_sublist (σ : List K) : ∀ Lg : List (LedgerE K), (expAs Lg).Sublist (Lg.map (·.a σ))
  | [] => by simp [expAs]
  | .logK i c b ab :: Lg => by
    simp only [expAs, List.filterMap_cons, List.map_cons]
    exact (expAs_sublist σ Lg).cons _
  | .expK i a :: Lg => by
    simp only [expAs, List.filterMap_cons, List.map_cons]
    exact (expAs_sublist σ Lg).cons_cons _

/-- **TB-S11 (v3; amended 2026-11-26 for the log entries' flag). The values of a free ledger** (the
symbols' freedom read at the actual values): for every reading `κ` of `K₀` where the ledger's data
are defined, the logs of the squares of the log entries' arguments are `ℚ`-linearly independent
(squares, so the statement reads an absolute entry, which fixes only `b²`; for an exact entry
`Lg (b²) = 2 Lg b`), and so are the exp entries' exponents. -/
theorem ledgerFree_values (ιh : K₀ →+* K) (σ : List K) (Lg : List (LedgerE K))
    (hF : LedgerFree σ Lg) {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (κ : K₀ →+* C) (S : ExpLog L) (hLD : LedgerDefined ιh Lg κ S) :
    (∀ bs₀ : List K₀, bs₀.map ιh = logBs Lg → ∀ r : Fin bs₀.length → ℚ,
      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) = 0 → r = 0) ∧
    (∀ as₀ : List K₀, as₀.map ιh = expAs Lg → ∀ r : Fin as₀.length → ℚ,
      ∑ i, (r i : C) * κ (as₀.get i) = 0 → r = 0) := by
  have hκL : Function.Injective ((algebraMap C L).comp κ) := ((algebraMap C L).comp κ).injective
  have _ : CharZero L := (RingHom.charZero_iff (algebraMap C L).injective).mp inferInstance
  constructor
  · intro bs₀ hbs r hr
    have hlen : (logBs Lg).length = bs₀.length := by rw [← hbs, List.length_map]
    have hget : ∀ i : Fin bs₀.length,
        (logBs Lg).get (Fin.cast hlen.symm i) = ιh (bs₀.get i) := by
      intro i
      simp only [List.get_eq_getElem, Fin.val_cast]
      rw [List.getElem_of_eq hbs.symm, List.getElem_map]
    -- each argument's square lies in `P` (an exact entry's: `b² = E(2 Lg b)`)
    have hP : ∀ i : Fin bs₀.length, algebraMap C L (κ (bs₀.get i)) ^ 2 ∈ S.P := by
      intro i
      have hmem : (logBs Lg).get (Fin.cast hlen.symm i) ∈ logBs Lg := List.get_mem _ _
      obtain ⟨ent, hent, hb⟩ := List.mem_filterMap.mp hmem
      cases ent with
      | logK j c b ab =>
        simp only [Option.some.injEq] at hb
        obtain ⟨c₀, b₀, -, hb₀, -, hbP⟩ := hLD _ hent
        have : b₀ = bs₀.get i := ιh.injective (by rw [hb₀, hb, hget])
        rw [← this]
        cases ab with
        | true => exact hbP
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbP
          have hA2 := S.A.add_mem (S.Lg_mem _ hbP) (S.Lg_mem _ hbP)
          have := S.E_mem _ hA2
          rwa [S.E_add _ (S.Lg_mem _ hbP) _ (S.Lg_mem _ hbP), S.E_Lg _ hbP, ← sq] at this
      | expK j a => simp at hb
    have hA : ∀ i, S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) ∈ S.A := fun i => S.Lg_mem _ (hP i)
    obtain ⟨N, hN, hNr⟩ := exists_common_den r
    let m : Fin bs₀.length → ℤ := fun i => ((N : ℚ) * r i).num
    have hm : ∀ i, (m i : ℚ) = (N : ℚ) * r i := fun i =>
      Rat.coe_int_num_of_den_eq_one (hNr i)
    have hsum : zcomb m (fun i => S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2)) = 0 := by
      unfold zcomb
      have : ∀ i, (m i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) =
          (N : L) * ((r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2)) := by
        intro i
        have hmL : (m i : L) = (N : L) * (r i : L) := by
          have := congrArg (fun q : ℚ => (q : L)) (hm i)
          push_cast at this
          exact this
        rw [hmL]; ring
      simp_rw [this, ← Finset.mul_sum, hr, mul_zero]
    have hprod : (∏ i, (bs₀.get i ^ 2) ^ m i) = 1 := by
      apply hκL
      have h1 := S.E_zcomb m hA
      rw [hsum, S.E_zero] at h1
      rw [map_one, map_prod, h1]
      unfold zprod
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀, map_pow, RingHom.comp_apply]
      exact congrArg (· ^ m i) (S.E_Lg _ (hP i)).symm
    have hm0 : m = 0 := by
      have := hF.1 (fun j => m (Fin.cast hlen j))
      have hrel : (∏ j : Fin (logBs Lg).length, (logBs Lg).get j ^ m (Fin.cast hlen j)) ^ 2 = 1 := by
        rw [show (∏ j : Fin (logBs Lg).length, (logBs Lg).get j ^ m (Fin.cast hlen j)) =
            ∏ i : Fin bs₀.length, (logBs Lg).get (Fin.cast hlen.symm i) ^ m i from
          Fintype.prod_equiv (finCongr hlen) _ _ (fun j => by simp [finCongr])]
        have hsq : ∀ (x : K₀) (z : ℤ), (x ^ z) ^ 2 = (x ^ 2) ^ z := fun x z => by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
        simp_rw [hget, ← map_zpow₀, ← map_prod, ← map_pow, ← Finset.prod_pow, hsq, hprod, map_one]
      have h0 := this hrel
      funext i
      have := congrFun h0 (Fin.cast hlen.symm i)
      simpa using this
    funext i
    have h1 := hm i
    rw [show m i = 0 from congrFun hm0 i] at h1
    have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    simpa [hN0] using h1.symm
  · intro as₀ has r hr
    -- the exponents' relation in `K'`
    have hK₀ : ∑ i, (r i : K₀) * as₀.get i = 0 := by
      apply κ.injective
      rw [map_sum, map_zero]
      simpa [map_mul, map_ratCast] using hr
    have hK : ∑ i, (r i : K) * (expAs Lg).get (Fin.cast (by rw [← has, List.length_map]) i) = 0 := by
      have := congrArg ιh hK₀
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_ratCast]
      congr 1
      simp only [List.get_eq_getElem, Fin.val_cast]
      rw [List.getElem_of_eq has.symm, List.getElem_map]
    -- independence of all the exponents, restricted to the exp entries'
    have hli : LinearIndependent ℚ (fun j : Fin (Lg.map (·.a σ)).length => (Lg.map (·.a σ)).get j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have := hF.2 g (by simpa [Rat.smul_def] using hg)
      exact fun i => congrFun this i
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (expAs_sublist σ Lg)
    have hli' := hli.comp f f.injective
    rw [Fintype.linearIndependent_iff] at hli'
    have hlen : (expAs Lg).length = as₀.length := by rw [← has, List.length_map]
    have := hli' (fun j => r (Fin.cast hlen j)) (by
      rw [← Fintype.sum_equiv (finCongr hlen.symm) (fun i => (r i : K) *
        (expAs Lg).get (Fin.cast (by rw [← has, List.length_map]) i)) _ (fun i => by
          simp only [finCongr_apply, Function.comp_apply, Rat.smul_def, ← hf]; rfl)]
      exact hK)
    funext i
    have := this (Fin.cast hlen.symm i)
    simpa using this

end Statements

end Risch.TB
