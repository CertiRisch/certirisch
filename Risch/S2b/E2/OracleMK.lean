import Risch.S2b.E2.Descent
import Risch.S2b.E2.ModelSpec
import Risch.S2b.B1K

/-!
# ADR 0051 (S2b), stage E2-b: the questions' `m`-bounds from the oracle's answers over `K₀`

`K₀` copies of `Risch.P11b.answer_m`, `sdStage_m`, `bdStage_m` (`Risch/P11b/Spec/OracleM.lean`),
for `sdStageK`/`bdStageK` and an oracle correct on every regular tower over `K₀`
(`OracleCorrectAllK`). At the p.221 (`sdStageK`) and p.229 (`bdStageK`) questions:
* `yes s z` (correct by `OracleCorrectAllK`): `s` is the only `m`, in the model, where `Db` is
  still not a radical log-derivative (`not_isLogDerivRadical_embK`; Lemma 6.2.2,
  `expLogDeriv_m_unique`);
* `no`: correct by `OracleCorrectAllK`, and it descends to the model (`isExpLogDerivElt_embK_iff`);
* `undecided`: the question is cited, and when it fails, the descent again.

Only regularity over `K₀` is used; no constant is read as a rational.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp Risch.P11b Risch.S2b.E1b
open scoped Differential

universe u

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n) (orc : ElemOracleFamK K₀) (C : Type u)
  [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C)

/-- At a regular exp step, `Db` is not a radical log-derivative in the level (from the model's
`not_isLogDerivRadical_embK`). -/
theorem not_radical_of_regular_expK' (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (κ : K₀ →+* C) (hreg : IsRegularTowerK (T'.snoc (.exp b0))) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    ¬ IsLogDerivRadical (T'.D b0) := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T'⟩
  rintro ⟨N, v, hN, hv, h⟩
  refine not_isLogDerivRadical_embK C κ T' b0 hreg
    ⟨N, embK C κ n v, hN, (map_ne_zero _).mpr hv, ?_⟩
  change (N : MO C n) * _ = MDK C κ T' (embK C κ n v) / embK C κ n v
  rw [← embK_D, ← map_intCast (embK C κ n), ← map_mul, h, Differential.logDeriv, map_div₀]
  rfl

/-- **The common core** (`answer_m`'s case analysis): with a correct oracle on a regular exp
step, a model solution `α = mm·Db + Dz/z` leaves two answers: `yes s w` with `s = mm`, or
`undecided` while the question holds in the level. -/
theorem answer_caseK (hc : OracleCorrectAllK orc) (hreg : IsRegularTowerK (T'.snoc (.exp b0)))
    (α : LvlK K₀ n) (mm : ℤ) (z : MO C n) (hz : z ≠ 0)
    (hm : letI : Differential (MO C n) := ⟨MDK C κ T'⟩
      embK C κ n α = (mm : MO C n) * embK C κ n (T'.D b0) + z′ / z) :
    (∃ w, orc T' (T'.D b0) α = .yes mm w) ∨
      (orc T' (T'.D b0) α = .undecided ∧
        letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; IsExpLogDerivElt (T'.D b0) α) := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreg' := IsRegularTowerK.of_snoc hreg
  have hη := not_radical_of_regular_expK' T' b0 C κ hreg
  have hηm := not_isLogDerivRadical_embK C κ T' b0 hreg
  have hlvl := (isExpLogDerivElt_embK_iff C κ T' hreg' (T'.D b0) α).mp ⟨mm, z, hz, hm⟩
  have hco := hc T' hreg' (T'.D b0) α hη
  dsimp only at hco
  cases hans : orc T' (T'.D b0) α with
  | yes s' w =>
    rw [hans] at hco
    obtain ⟨hw, hαw⟩ := hco
    have hwm : embK C κ n w ≠ 0 := (map_ne_zero _).mpr hw
    have hα' : embK C κ n α =
        (s' : MO C n) * embK C κ n (T'.D b0) + (embK C κ n w)′ / embK C κ n w := by
      show _ = _ + MDK C κ T' (embK C κ n w) / _
      rw [← embK_D, ← map_intCast (embK C κ n), ← map_mul, ← map_div₀, ← map_add, ← hαw]
    have := expLogDeriv_m_unique (embK C κ n (T'.D b0)) hηm hz hwm hm hα'
    exact Or.inl ⟨w, by rw [this]⟩
  | no => rw [hans] at hco; exact absurd hlvl hco
  | undecided => exact Or.inr ⟨rfl, hlvl⟩

/-- **`answer_m` over `K₀`:** an answer that is not a wrong `no`/forged `yes`, with a failed
question, bounds every model `m`. -/
theorem answer_mK (hc : OracleCorrectAllK orc) (hreg : IsRegularTowerK (T'.snoc (.exp b0)))
    (α : LvlK K₀ n) (B : ℤ)
    (hyes : ∀ s' w, orc T' (T'.D b0) α = .yes s' w → B ≤ s')
    (hund : orc T' (T'.D b0) α = .undecided →
      letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; ¬ IsExpLogDerivElt (T'.D b0) α)
    (mm : ℤ) (z : MO C n) (hz : z ≠ 0)
    (hm : letI : Differential (MO C n) := ⟨MDK C κ T'⟩
      embK C κ n α = (mm : MO C n) * embK C κ n (T'.D b0) + z′ / z) :
    B ≤ mm := by
  rcases answer_caseK T' b0 orc C κ hc hreg α mm z hz hm with ⟨w, hw⟩ | ⟨hu, hl⟩
  · exact hyes mm w hw
  · exact absurd hl (hund hu)

/-- **The p.221 question's bound over `K₀`** (`sdStage_m`; `hSDm` of the exp front end). -/
theorem sdStageK_m (hc : OracleCorrectAllK orc) (hreg : IsRegularTowerK (T'.snoc (.exp b0)))
    {m : ℕ} (F : ExpNDK K₀ n m) {nS : ℤ} {qs : List (PLDQ (T'.snoc (.exp b0)))}
    (hsd : sdStageK orc T' b0 F = some (nS, qs)) (hq : ∀ q ∈ qs, ¬ q.HoldsK) :
    ∀ α, F.alphaSD = some α → ∀ (mm : ℤ) (z : MO C n), z ≠ 0 →
      (letI : Differential (MO C n) := ⟨MDK C κ T'⟩;
        embK C κ n α = (mm : MO C n) * embK C κ n (T'.D b0) + z′ / z) → nS ≤ mm := by
  intro α hα mm z hz hm
  unfold sdStageK at hsd
  rw [hα] at hsd
  dsimp only at hsd
  refine answer_mK T' b0 orc C κ hc hreg α nS ?_ ?_ mm z hz hm
  · intro s' w hans
    rw [hans] at hsd
    dsimp only at hsd
    split_ifs at hsd
    cases hsd
    exact min_le_right _ _
  · intro hans
    rw [hans] at hsd
    dsimp only at hsd
    cases hsd
    have := hq _ (List.mem_singleton_self _)
    rwa [askAtK_holdsK] at this

/-- **The p.229 question's bound over `K₀`** (`bdStage_m`; `hDBm` of the exp front end). -/
theorem bdStageK_m (hc : OracleCorrectAllK orc) (hreg : IsRegularTowerK (T'.snoc (.exp b0)))
    {m : ℕ} (E : ExpBDK K₀ n m) {nD : ℤ} {qs : List (PLDQ (T'.snoc (.exp b0)))}
    (hbd : bdStageK orc T' b0 E = some (nD, qs)) (hq : ∀ q ∈ qs, ¬ q.HoldsK) :
    ∀ α, E.alphaDB = some α → ∀ (mm : ℤ) (z : MO C n), z ≠ 0 →
      (letI : Differential (MO C n) := ⟨MDK C κ T'⟩;
        embK C κ n α = (mm : MO C n) * embK C κ n (T'.D b0) + z′ / z) → mm ≤ nD := by
  intro α hα mm z hz hm
  unfold bdStageK at hbd
  rw [hα] at hbd
  dsimp only at hbd
  rcases answer_caseK T' b0 orc C κ hc hreg α mm z hz hm with ⟨w, hw⟩ | ⟨hu, hl⟩
  · rw [hw] at hbd
    dsimp only at hbd
    split_ifs at hbd
    cases hbd
    exact le_max_right _ _
  · rw [hu] at hbd
    dsimp only at hbd
    cases hbd
    have := hq _ (List.mem_singleton_self _)
    rw [askAtK_holdsK] at this
    exact absurd hl this

end Risch.S2b
