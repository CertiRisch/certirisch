import Risch.P11b.Oracle
import Risch.P11b.Spec.ElemDescent
import Risch.P11b.Spec.ExpFrontExec
import Risch.Exp.Spec.OracleNo

/-!
# P11b: the questions' `m`-bounds from the oracle's answers (for `expFront_spec`)

At the p.221 (`sdStage`) and p.229 (`bdStage`) questions the oracle answers:
* `yes s z`, checked (`yesOkX`): `s` is the only `m` (Lemma 6.2.2, `expLogDeriv_m_unique`, in the
  model, where `η₀` is still not a radical log-derivative);
* `no`: correct by `OracleCorrectAll`; it descends to the model by L-2;
* `undecided`: the question is cited, and when it fails, L-2 again.
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run
open scoped Differential

universe u

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) (orc : ElemOracleFam) (C : Type u) [Field C]
  [IsAlgClosed C] [CharZero C]

/-- The common core: an answer that is not a wrong `no`/forged `yes`, with a failed question,
bounds every model `m`. -/
theorem answer_m (hc : OracleCorrectAll orc) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (α : Lvl n) (B : ℤ)
    (hyes : ∀ s' w, orc T' (T'.D b0) α = .yes s' w → B ≤ s')
    (hund : orc T' (T'.D b0) α = .undecided →
      letI : Differential (Lvl n) := ⟨T'.D⟩; ¬ IsExpLogDerivElt (T'.D b0) α)
    (mm : ℤ) (z : MO C n) (hz : z ≠ 0)
    (hm : letI : Differential (MO C n) := ⟨MD C T'⟩
      emb C n α = (mm : MO C n) * emb C n (T'.D b0) + z′ / z) :
    B ≤ mm := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  let _ : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreg' := IsRegularTower.of_snoc hreg
  have hη := Risch.Exp.OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hmodel : IsExpLogDerivElt (emb C n (T'.D b0)) (emb C n α) := ⟨mm, z, hz, hm⟩
  have hlvl := (isExpLogDerivElt_emb_iff T' hreg' C (T'.D b0) α).mp hmodel
  have hco := hc T' hreg' (T'.D b0) α hη
  dsimp only at hco
  cases hans : orc T' (T'.D b0) α with
  | yes s' w =>
    rw [hans] at hco
    obtain ⟨hw, hαw⟩ := hco
    have hwm : emb C n w ≠ 0 := (map_ne_zero _).mpr hw
    have hα' : emb C n α = (s' : MO C n) * emb C n (T'.D b0) + (emb C n w)′ / emb C n w := by
      show _ = _ + MD C T' (emb C n w) / _
      rw [← emb_D, ← map_intCast (emb C n), ← map_mul, ← map_div₀, ← map_add, ← hαw]
    have := expLogDeriv_m_unique (emb C n (T'.D b0)) hηm hz hwm hm hα'
    rw [this]; exact hyes s' w hans
  | no => rw [hans] at hco; exact absurd hlvl hco
  | undecided => exact absurd hlvl (hund hans)

/-- **The p.221 question's bound** (`hSDm` of `expFront_spec`). -/
theorem sdStage_m (hc : OracleCorrectAll orc) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    {m : ℕ} (F : ExpND n m) {nS : ℤ} {qs : List (PLDQ (T'.snoc (.exp b0)))}
    (hsd : sdStage orc T' b0 F = some (nS, qs)) (hq : ∀ q ∈ qs, ¬ q.Holds) :
    ∀ α, F.alphaSD = some α → ∀ (mm : ℤ) (z : MO C n), z ≠ 0 →
      (letI : Differential (MO C n) := ⟨MD C T'⟩;
        emb C n α = (mm : MO C n) * emb C n (T'.D b0) + z′ / z) → nS ≤ mm := by
  intro α hα mm z hz hm
  unfold sdStage at hsd
  rw [hα] at hsd
  dsimp only at hsd
  refine answer_m T' b0 orc C hc hreg α nS ?_ ?_ mm z hz hm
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
    rwa [askAt_holds] at this

/-- **The p.229 question's bound** (`hDBm` of `expFront_spec`). -/
theorem bdStage_m (hc : OracleCorrectAll orc) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    {m : ℕ} (E : ExpBD n m) {nD : ℤ} {qs : List (PLDQ (T'.snoc (.exp b0)))}
    (hbd : bdStage orc T' b0 E = some (nD, qs)) (hq : ∀ q ∈ qs, ¬ q.Holds) :
    ∀ α, E.alphaDB = some α → ∀ (mm : ℤ) (z : MO C n), z ≠ 0 →
      (letI : Differential (MO C n) := ⟨MD C T'⟩;
        emb C n α = (mm : MO C n) * emb C n (T'.D b0) + z′ / z) → mm ≤ nD := by
  intro α hα mm z hz hm
  unfold bdStage at hbd
  rw [hα] at hbd
  dsimp only at hbd
  -- `answer_m` bounds from below; here the bound is from above: use `−m`
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  let _ : Differential (MO C n) := ⟨MD C T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hreg' := IsRegularTower.of_snoc hreg
  have hη := Risch.Exp.OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hηm := not_isLogDerivRadical_emb T' b0 hreg C
  have hlvl := (isExpLogDerivElt_emb_iff T' hreg' C (T'.D b0) α).mp ⟨mm, z, hz, hm⟩
  have hco := hc T' hreg' (T'.D b0) α hη
  dsimp only at hco
  cases hans : orc T' (T'.D b0) α with
  | yes s' w =>
    rw [hans] at hco hbd
    obtain ⟨hw, hαw⟩ := hco
    have hwm : emb C n w ≠ 0 := (map_ne_zero _).mpr hw
    have hα' : emb C n α = (s' : MO C n) * emb C n (T'.D b0) + (emb C n w)′ / emb C n w := by
      show _ = _ + MD C T' (emb C n w) / _
      rw [← emb_D, ← map_intCast (emb C n), ← map_mul, ← map_div₀, ← map_add, ← hαw]
    have := expLogDeriv_m_unique (emb C n (T'.D b0)) hηm hz hwm hm hα'
    dsimp only at hbd
    split_ifs at hbd
    cases hbd
    rw [this]; exact le_max_right _ _
  | no => rw [hans] at hco; exact absurd hlvl hco
  | undecided =>
    rw [hans] at hbd
    dsimp only at hbd
    cases hbd
    have := hq _ (List.mem_singleton_self _)
    rw [askAt_holds] at this
    exact absurd hlvl this

end Risch.P11b
