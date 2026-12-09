import Risch.TB.MapRebase

/-!
# Known debt 27 (ADR 0051, the restart alternative): R2, unique coordinates

`spanQS g f` commutes with a coefficient map `φ` whenever `g` has **unique `ℚ`-coordinates**
(`QIndep g`): its answer is then the unique solution, or `none`, and `φ` (injective on the levels)
keeps both (`spanQS_mapF`). The two families the builder solves over:
- the tower's `w`s, unique in a regular tower (`w_QIndep`: each step's target is out of the span
  of the earlier `w`s, by the structure theorem's step check `stepCheckS_spec`);
- the ledger's exponents, unique when they are `ℚ`-independent in `K` (`ledger_QIndep`).
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

section Unique

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
  [Field K'] [DecidableEq K'] [CharZero K'] [ConstSpan K']

/-- A family with unique `ℚ`-coordinates. -/
def QIndep {k m : ℕ} (g : Fin m → LvlK K k) : Prop :=
  ∀ r r' : Fin m → ℚ, combQK r g = combQK r' g → r = r'

theorem combQK_mapF (φ : K →+* K') {k m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K k) :
    combQK r (fun j => LvlK.mapF φ k (g j)) = LvlK.mapF φ k (combQK r g) := by
  rw [← LvlK.mapRH_coe]
  unfold combQK
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_ratCast]

/-- **R2. `spanQS` commutes with a coefficient map** on a family with unique coordinates. -/
theorem spanQS_mapF (φ : K →+* K') {k m : ℕ} {g : Fin m → LvlK K k} (hg : QIndep g)
    (f : LvlK K k) :
    spanQS (fun j => LvlK.mapF φ k (g j)) (LvlK.mapF φ k f) = spanQS g f := by
  have hinj := LvlK.mapF_injective φ k
  cases h : spanQS g f with
  | some r =>
    have hr := (spanQS_spec g f).1 r h
    cases h' : spanQS (fun j => LvlK.mapF φ k (g j)) (LvlK.mapF φ k f) with
    | some r' =>
      have h2 := (spanQS_spec _ _).1 r' h'
      rw [combQK_mapF] at h2
      have h3 := hinj h2
      rw [← hr] at h3
      rw [hg _ _ h3]
    | none =>
      exact absurd (by rw [combQK_mapF, hr]) ((spanQS_spec _ _).2 h' r)
  | none =>
    cases h' : spanQS (fun j => LvlK.mapF φ k (g j)) (LvlK.mapF φ k f) with
    | some r' =>
      have h2 := (spanQS_spec _ _).1 r' h'
      rw [combQK_mapF] at h2
      exact absurd (hinj h2) ((spanQS_spec g f).2 h r')
    | none => rfl

/-- The mapped family keeps unique coordinates. -/
theorem QIndep.mapF (φ : K →+* K') {k m : ℕ} {g : Fin m → LvlK K k} (hg : QIndep g) :
    QIndep (fun j => LvlK.mapF φ k (g j)) := by
  intro r r' h
  rw [combQK_mapF, combQK_mapF] at h
  exact hg r r' (LvlK.mapF_injective φ k h)

theorem combQK_snoc {k m : ℕ} (r : Fin (m + 1) → ℚ) (g : Fin m → LvlK K k) (t : LvlK K k) :
    combQK r (Fin.lastCases t g) = combQK (fun j => r j.castSucc) g + (r (Fin.last m) : LvlK K k) * t := by
  unfold combQK
  rw [Fin.sum_univ_castSucc]
  simp

/-- A family extended by an element out of its span keeps unique coordinates. -/
theorem QIndep.snoc {k m : ℕ} {g : Fin m → LvlK K k} (hg : QIndep g) {t : LvlK K k}
    (ht : spanQS g t = none) : QIndep (Fin.lastCases t g : Fin (m + 1) → LvlK K k) := by
  intro r r' h
  rw [combQK_snoc, combQK_snoc] at h
  have hl : r (Fin.last m) = r' (Fin.last m) := by
    by_contra hne
    have hd : ((r' (Fin.last m) - r (Fin.last m) : ℚ) : LvlK K k) ≠ 0 := by
      rw [Rat.cast_ne_zero]; exact sub_ne_zero.mpr (Ne.symm hne)
    apply (spanQS_spec g t).2 ht (fun j => (r j.castSucc - r' j.castSucc) / (r' (Fin.last m) - r (Fin.last m)))
    unfold combQK at h ⊢
    have h2 : ∑ j, ((r j.castSucc - r' j.castSucc : ℚ) : LvlK K k) * g j =
        ((r' (Fin.last m) - r (Fin.last m) : ℚ) : LvlK K k) * t := by
      have e : ∑ j, ((r j.castSucc - r' j.castSucc : ℚ) : LvlK K k) * g j =
          ∑ j, ((r j.castSucc : ℚ) : LvlK K k) * g j - ∑ j, ((r' j.castSucc : ℚ) : LvlK K k) * g j := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
      rw [e]; push_cast; linear_combination h
    calc ∑ j, (((r j.castSucc - r' j.castSucc) / (r' (Fin.last m) - r (Fin.last m)) : ℚ) : LvlK K k) * g j
        = (∑ j, ((r j.castSucc - r' j.castSucc : ℚ) : LvlK K k) * g j) /
            ((r' (Fin.last m) - r (Fin.last m) : ℚ) : LvlK K k) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.cast_div]; ring
      _ = t := by rw [h2]; field_simp
  have hc : combQK (fun j => r j.castSucc) g = combQK (fun j => r' j.castSucc) g := by
    rw [hl] at h; exact add_right_cancel h
  have hcs := hg _ _ hc
  funext j
  refine Fin.lastCases hl (fun i => ?_) j
  exact congrFun hcs i

end Unique

section Tower

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem up_combQK {n m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K n) :
    combQK r (fun j => LvlK.up (g j)) = LvlK.up (combQK r g) := by
  unfold combQK
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_ratCast]

theorem QIndep.up {n m : ℕ} {g : Fin m → LvlK K n} (hg : QIndep g) :
    QIndep (fun j => LvlK.up (g j)) := by
  intro r r' h
  rw [up_combQK, up_combQK] at h
  exact hg r r' (LvlK.up.injective h)

theorem spanQS_up {n m : ℕ} {g : Fin m → LvlK K n} {t : LvlK K n} (ht : spanQS g t = none) :
    spanQS (fun j => LvlK.up (g j)) (LvlK.up t) = none := by
  cases hs : spanQS (fun j => LvlK.up (g j)) (LvlK.up t) with
  | none => rfl
  | some r =>
    have h1 := (spanQS_spec _ _).1 r hs
    rw [up_combQK] at h1
    exact absurd (LvlK.up.injective h1) ((spanQS_spec g t).2 ht r)

/-- **R2 (tower). A regular tower's `w`s have unique `ℚ`-coordinates.** -/
theorem w_QIndep : ∀ {n : ℕ} (T : TowerK K n), IsRegularTowerK T → QIndep T.w
  | 0, .base, _ => fun r r' _ => funext fun j => Fin.elim0 j
  | _, .snoc T st, hT => by
    have hTr := IsRegularTowerK.of_snoc hT
    have hnone : spanQS T.w (stepTargetS T st) = none := by
      by_contra hne
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
      have h1 := (stepCheckS_spec T hTr st).1.mpr hT
      unfold stepCheckS at h1
      rw [hq] at h1
      revert h1
      cases st <;> simp only [stepFromS] <;> (try split_ifs) <;> simp
    have hw : (T.snoc st).w = Fin.lastCases (LvlK.up (stepTargetS T st)) (fun j => LvlK.up (T.w j)) := by
      funext j
      cases st <;> rfl
    rw [hw]
    exact (w_QIndep T hTr).up.snoc (spanQS_up hnone)

end Tower

section Ledger

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **R2 (ledger).** `ℚ`-independent exponents give unique coordinates to their constants. -/
theorem ledger_QIndep {m : ℕ} (a : Fin m → K)
    (ha : ∀ r r' : Fin m → ℚ, ∑ j, (r j : K) * a j = ∑ j, (r' j : K) * a j → r = r') :
    QIndep (fun j => LvlK.cst 0 (a j)) := by
  intro r r' h
  apply ha
  apply (LvlK.cst (K := K) 0).injective
  unfold combQK at h
  rw [map_sum, map_sum]
  convert h using 2 <;> rw [map_mul, map_ratCast]

end Ledger

end Risch.TB
