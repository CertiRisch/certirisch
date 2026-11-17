import Risch.Spec.Tower.Interface
import Risch.Rational.LogDeriv

/-! # ADR 0036 amendment B tests (§13, Appendix C.2): the `prde` and `ld` classes' checkers, the
adversarial forgeries at levels 0 and 1 (`forged`, `forged1`), the rescaled basis (`scale2`), the
`ld` controls (`yes (2x)`, `yes 0`, `none`, the oracle `w ↦ 2w`), canonicity, non-vacuity, and the
re-review's spy (a non-ℚ-log `prde` question asks a non-ℚ-log `ld` one level down), and `libKind`'s
`prde`/`ld` cases (E5g, built at M3 with `Interface.lean`). -/


namespace Risch.S1.TB
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide

/-- A forged parametric answer for `y′ = c·1` at level 0: no basis, one constraint row `c = 0`.
It passes `Check` (rule 9b: built to satisfy the checked identity) but claims the only solution is
`c = 0`, while `y = x, c = 1` solves it: it does not span. -/
def forged : ParamRdeAns (Lvl 0) 1 := ⟨0, Fin.elim0, 1, fun _ _ => 1, fun _ => -1⟩

-- the library computes an answer; the checker accepts exactly it (honest control, item 12) and
-- rejects `none` and the forgery
#guard (prdeLib Tower.base 0 1 ![1]).isSome
#guard LChk Tower.base (.prde 0 1 ![1]) (prdeLib Tower.base 0 1 ![1])
#guard !LChk Tower.base (.prde 0 1 ![1]) none
-- the library's answer passes the checked identity itself (review L2: honest acceptance is not
-- only "equal to itself"), and so does the forgery (a checker reading `Check` alone accepts it)
#guard (letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  (prdeLib Tower.base 0 1 ![1]).any (ansCheckX 0 ![1]))
#guard (letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; ansCheckX 0 ![1] forged)
#guard !LChk Tower.base (.prde 0 1 ![1]) (some forged)
-- the forgery is not the library's: the library's basis is not empty (it contains a solution)
#guard (prdeLib Tower.base 0 1 ![1]).map (·.r) != some 0
-- `ld`: `1 = z′/z` has no solution in ℚ(x) (`no`); `1/x = x′/x` has one (`yes`)
#guard ldLib Tower.base 1 == some .no
#guard (match ldLib Tower.base (1 / x0) with | some (.yes _) => true | _ => false)
#guard LChk Tower.base (.ld (1 / x0)) (ldLib Tower.base (1 / x0))
#guard LChk Tower.base (.ld 1) (ldLib Tower.base 1)                  -- the library's `no`
#guard !LChk Tower.base (.ld (1 / x0)) (some .no)                    -- a false `no`
#guard !LChk Tower.base (.ld 1) (some (.yes 1))                      -- a false `yes`
-- v2 (review H1): `ld`'s `yes` is checked SEMANTICALLY, as `pld`'s: a correct, non-canonical `yes`
-- is accepted (`(2x)′/(2x) = 1/x`; rule 9c (a′)) ...
#guard ldLib Tower.base (1 / x0) != some (.yes (2 * x0))
#guard LChk Tower.base (.ld (1 / x0)) (some (.yes (2 * x0)))
-- ... and the degenerate witness `z = 0` is rejected although `0′/0 = 0` (rule 9b: `α = 0`)
#guard Tower.base.D 0 / 0 = (0 : Lvl 0)
#guard !LChk Tower.base (.ld 0) (some (.yes 0))
-- `none` is never accepted (review M1; rule 1 as written)
#guard !LChk Tower.base (.ld 1) none
#guard !LChk Tower.base (.ld (1 / x0)) none

-- degenerate settings (item 2): no right-hand side (`M = 0`, homogeneous); `α = 0` (`1′/1`, a `yes`)
#guard (prdeLib Tower.base 0 0 ![]).isSome
#guard LChk Tower.base (.prde 0 0 ![]) (prdeLib Tower.base 0 0 ![])
#guard (match ldLib Tower.base 0 with | some (.yes _) => true | _ => false)
-- the question's data matter (`1/x` vs `0`; coefficient `1 − 1/x` vs `1`)
#guard ldLib Tower.base (1 / x0) != ldLib Tower.base 0
#guard prdeLib Tower.base (1 - 1 / x0) 1 ![x0] != prdeLib Tower.base 1 1 ![x0]

/-! ### Level 1 (review L2): a forgery, the rescaled basis, and H1's exp-level control -/

theorem x0_ne' : x0 ≠ 0 := x0_ne
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a

/-- **A level-1 forgery** (review L2) for `y′ = c/x` over `ℚ(x)(log x)`: the basis `{1}` (the
`log x` element dropped) and the constraint row `c = 0`. It passes `Check`, but misses
`y = log x, c = 1`: it does not span. -/
def forged1 : ParamRdeAns (Lvl 1) 1 := ⟨1, ![1], 1, fun _ => ![1, 0], fun _ => -u (1 / x0)⟩

#guard (letI : Differential (Lvl 1) := ⟨Tlog.D⟩; ansCheckX 0 ![u (1 / x0)] forged1)
#guard (letI : Differential (Lvl 1) := ⟨Tlog.D⟩
  (prdeLib Tlog 0 1 ![u (1 / x0)]).any (ansCheckX 0 ![u (1 / x0)]))
#guard LChk Tlog (.prde 0 1 ![u (1 / x0)]) (prdeLib Tlog 0 1 ![u (1 / x0)])
#guard !LChk Tlog (.prde 0 1 ![u (1 / x0)]) (some forged1)
#guard !LChk Tlog (.prde 0 1 ![u (1 / x0)]) none
-- the library's basis contains `log x` (the element the forgery drops)
#guard (prdeLib Tlog 0 1 ![u (1 / x0)]).any fun a => (List.ofFn a.f).contains t1

/-- A correct but rescaled basis (`f` and its columns of `A` doubled; review L2's `scale2`). -/
def scale2 {k : Type} [Field k] {m : ℕ} (a : ParamRdeAns k m) : ParamRdeAns k m :=
  ⟨a.r, fun j => 2 * a.f j, a.s, fun l j => Fin.addCases (fun i => a.A l (Fin.castAdd a.r i))
    (fun j' => 2 * a.A l (Fin.natAdd m j')) j, a.W⟩

-- it passes `Check` (it is a correct basis) and differs from the library's, so canonicity rejects it
#guard (letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  ((prdeLib Tower.base 0 1 ![1]).map scale2).any (ansCheckX 0 ![1]))
#guard (prdeLib Tower.base 0 1 ![1]).map scale2 != prdeLib Tower.base 0 1 ![1]
#guard !LChk Tower.base (.prde 0 1 ![1]) ((prdeLib Tower.base 0 1 ![1]).map scale2)

/-- `combFam` with every `yes s w` replaced by the equally correct `yes s (2·w)` (review H1). -/
def orc2 : ElemOracleFam := fun T η α => match combFam T η α with
  | .yes s w => .yes s (2 * w)
  | a => a

/-- `α = (x·eˣ)′/(x·eˣ) = 1 + 1/x` at the exp level. -/
abbrev αe : Lvl 1 := u (1 + 1 / x0)

-- **H1's control, now accepted (v2):** the level-0 `pld` question `logDeriv3` asks, answered by
-- `combFam` and by the doubled oracle: both checked ...
#guard (match combFam Tower.base 1 (1 + 1 / x0) with | .yes 1 _ => true | _ => false)
#guard LChk Tower.base (.pld 1 (1 + 1 / x0)) (combFam Tower.base 1 (1 + 1 / x0))
#guard LChk Tower.base (.pld 1 (1 + 1 / x0)) (orc2 Tower.base 1 (1 + 1 / x0))
-- ... `logDeriv3` under the doubled answer gives an uncited `yes` that differs from the library's,
-- and the `ld` checker now ACCEPTS it (v1 rejected it: `step_decides` failed for this σ)
#guard (match logDeriv3 orc2 Texp αe with | some (.yes _, []) => true | _ => false)
#guard (logDeriv3 orc2 Texp αe).map (·.1) != ldLib Texp αe
#guard LChk Texp (.ld αe) ((logDeriv3 orc2 Texp αe).map (·.1))
#guard LChk Texp (.ld αe) (ldLib Texp αe)

/-- **The level-1 forgery's meaning is false**: `y = log x, c = 1` solves `y′ = c/x` in every
model, and no `d` meets the forgery's constraint row `c = 0`. -/
theorem forged1_not_means : ¬ PrdeMeans.{0} Tlog 0 1 ![u (1 / x0)] forged1 := by
  intro h
  obtain ⟨-, hs⟩ := h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 1) := ⟨MD (AlgebraicClosure ℚ) Tlog⟩
  obtain ⟨d, -, hrow, -⟩ := hs (fun _ => 1) (emb (AlgebraicClosure ℚ) 1 t1)
    (fun _ => by simp) (by
      show MD _ Tlog (emb _ 1 t1) + _ = _
      rw [← emb_D, Tower.D_log_t, Tower.D_base_x]; simp)
  have := hrow ⟨0, by show 0 < 1; omega⟩
  rw [Fin.sum_univ_add] at this
  simp [ParamRdeAns.map, forged1, Fin.append, Fin.addCases] at this

/-- **The forgery passes `Check`** (so a checker reading `Check` alone would accept it). -/
theorem forged_checks : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    forged.Check 0 (fun _ => 1) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨fun _ _ => ?_, fun j => ?_⟩
  · show Tower.base.D 1 = 0
    exact Tower.base.D.map_one_eq_zero
  · refine Fin.addCases (fun i => ?_) (fun j => j.elim0) j
    simp [forged, Fin.addCases]
    exact Finset.card_univ.trans (Fintype.card_fin 1)

/-- **The forgery's meaning is false** (it does not span): so the semantic `Ok` excludes it, and
only recomputation, not `Check`, can reject it. -/
theorem forged_not_means : ¬ PrdeMeans.{0} Tower.base 0 1 ![1] forged := by
  intro h
  obtain ⟨-, hs⟩ := h (AlgebraicClosure ℚ)
  let _ : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  obtain ⟨d, -, hrow, -⟩ := hs (fun _ => 1) (emb (AlgebraicClosure ℚ) 0 x0)
    (fun _ => by simp) (by
      show MD _ Tower.base (emb _ 0 x0) + _ = _
      rw [← emb_D, Tower.D_base_x]; simp)
  have := hrow ⟨0, by show 0 < 1; omega⟩
  rw [Fin.sum_univ_add] at this
  simp [ParamRdeAns.map, forged, Fin.append] at this
  simp [Fin.addCases] at this
  norm_cast at this
  have hcz : CharZero (MO (AlgebraicClosure ℚ) 0) :=
    charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) _).injective
  have hn := Nat.cast_eq_zero.mp this
  omega

/-- **The forgery is not a true answer** (`Ok`, on the regular base tower). -/
theorem forged_not_ok : ¬ LOk.{0} Tower.base (.prde 0 1 ![1]) (some forged) := by
  intro h
  obtain ⟨a, ha, hm⟩ := h IsRegularTower.base (by
    let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
    simpa using QLog.qlog_deriv (0 : Lvl 0))
  cases ha
  exact forged_not_means hm

/-- **`ld`'s `no` means something:** it is false for `1/x` (`x′/x`). -/
theorem ld_no_means_fails : ¬ LdMeans Tower.base (1 / x0) .no := by
  intro h
  apply h
  refine ⟨x0, x0_ne, ?_⟩
  have hx : Tower.base.D x0 = 1 := Tower.D_base_x
  rw [hx]

/-- **Canonical** (rule 9c (a)): the `prde` checker accepts at most one answer, the library's.
`ld`'s `yes` is checked semantically (rule 9c (a′), as `pld`'s; v2, review H1); its `no` is the
library's. -/
theorem prde_canonical {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (a b : LA T (.prde g M rhs)) (ha : LChk T (.prde g M rhs) a = true)
    (hb : LChk T (.prde g M rhs) b = true) : a = b := by
  rcases a with _ | a
  · cases ha
  rcases b with _ | b
  · cases hb
  simp only [LChk, decide_eq_true_eq] at ha hb
  rw [ha, hb]

/-- `ld`'s accepted `no` is the library's, and an accepted `no` excludes an accepted `yes` on a
regular tower for a ℚ-log `α` (so `ld`'s outcome kind is canonical there). -/
theorem ld_no_canonical {n : ℕ} (T : Tower n) (α : Lvl n)
    (h : LChk T (.ld α) (some .no) = true) : ldLib T α = some .no := by
  simpa [LChk] using h

theorem ld_no_excludes_yes {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n)
    (hα : letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) (z : Lvl n)
    (hn : LChk T (.ld α) (some .no) = true) : LChk T (.ld α) (some (.yes z)) = false := by
  have hno := LChk_sound T (.ld α) (some .no) hn hreg hα
  simp only [LChk, decide_eq_false_iff_not]
  exact fun hz => hno ⟨z, hz⟩

/-- `1/x` has ℚ-log form (it is `x′/x`). -/
theorem qlog_inv_x0 : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; QLog.IsQLogForm (1 / x0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  have h := QLog.qlog_logDeriv (1 : ℚ) x0 x0_ne
  have hx : Tower.base.D x0 = 1 := Tower.D_base_x
  have hx' : (x0′ : Lvl 0) = 1 := hx
  simpa [hx'] using h

/-- **`ld`'s meanings are not vacuous** (v2; each case of `LOk` for `ld`): a false `yes`, the
degenerate `yes 0`, a false `no`, and an unjustified `none` (regular tower, ℚ-log `α`) are not
true answers. -/
theorem ld_ok_nonvacuous : ¬ LOk.{0} Tower.base (.ld 1) (some (.yes 1)) ∧
    ¬ LOk.{0} Tower.base (.ld 0) (some (.yes 0)) ∧
    ¬ LOk.{0} Tower.base (.ld (1 / x0)) (some .no) ∧
    ¬ LOk.{0} Tower.base (.ld (1 / x0)) none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨-, h⟩
    rw [Tower.base.D.map_one_eq_zero] at h
    simp at h
  · rintro ⟨h, -⟩
    exact h rfl
  · intro h
    exact ld_no_means_fails (h IsRegularTower.base qlog_inv_x0)
  · intro h
    exact h IsRegularTower.base qlog_inv_x0

/-- **`prde`'s `none` is not a true answer** on a regular tower for a ℚ-log coefficient. -/
theorem prde_none_not_ok : ¬ LOk.{0} Tower.base (.prde 0 1 ![1]) none := by
  intro h
  obtain ⟨a, ha, -⟩ := h IsRegularTower.base (by
    let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
    simpa using QLog.qlog_deriv (0 : Lvl 0))
  cases ha

-- `libKind`'s new cases (v2, review M3): the library answers these questions uncited
#guard libKind Tower.base (.prde 0 1 ![1]) == some true
#guard libKind Tlog (.prde 0 1 ![u (1 / x0)]) == some true
#guard libKind Tower.base (.ld 1) == some true
#guard libKind Texp (.ld αe) == some true


/-- `Pess` for the recomputed classes is `False`: faithful (D13), since every question is answered
on a regular tower (B5, B6); a "Pess fails" case for each. -/
theorem prde_ld_pess_fails : ¬ LPess.{0} Tower.base (.prde 0 1 ![1]) ∧
    ¬ LPess.{0} Tower.base (.ld 1) := ⟨id, id⟩

/-! ### The re-review's spy (H1; permanent): a `prde` question with a non-ℚ-log coefficient makes
the library ask a non-ℚ-log `ld` question one level down, so `step_qlog`/`step_qlog_coeff` need the
hypothesis `QLogQ (T.snoc s) q` (the re-review's `Probe5.lean`). -/

abbrev g0 : Lvl 0 := 1 / (x0 ^ 2 + 1)
/-- `logDeriv3` at level 0, except that it fails exactly at `α = −1/(x²+1)`: a spy. -/
def ldSpy : Lvl 0 → Option (LogDerivAns (Lvl 0) × List (PLDQ Tower.base)) := fun α =>
  if α = -g0 then none else logDeriv3 combFam Tower.base α
/-- `paramPrimX` at `ℚ(x)(log x)` (`η = 1/x`) with a given level-0 `ld`. -/
def pp (ld : Lvl 0 → Option (LogDerivAns (Lvl 0) × List (PLDQ Tower.base))) (f g : Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  (paramPrimX (Tower.base.D x0 / x0) (drvs combFam Tower.base).li ld
      (drvs combFam Tower.base).param (ofL f) ![ofL g]).map (·.1)
-- the parametric RDE at `ℚ(x)(log x)` with coefficient `1/(x²+1)` answers with the library's `ld` ...
#guard (pp (logDeriv3 combFam Tower.base) (u g0) (u 1)).isSome
-- ... and fails with the spy: so it asks `ld (−1/(x²+1))` one level down
#guard (pp ldSpy (u g0) (u 1)).isNone
-- control: with the ℚ-log coefficient `1/x` the spy changes nothing
#guard (pp ldSpy (u (1 / x0)) (u 1)) == (pp (logDeriv3 combFam Tower.base) (u (1 / x0)) (u 1))


end Risch.S1.TB
