/-!
# ADR 0051, B-S5e as amended (the lead, 2026-12-01; stage S2b-E1): the signed statement

`rdeDynK`'s pin at `ℚ` gains `IsRegularTower T` (decision (B): B1 over `K₀` runs on S2b's own run, so
at `ℚ` the integrating run is not `runUW` and the pin is proved by uniqueness at `fc = i·Db`,
`i ≠ 0`, not by pins; the run calls `rdeDynK` only on checked regular towers). Supersedes the v3.4
draft's `rdeDynK_ofQ`. Read by the statement-check generator for `Test/S2bStatements.lean`. Not
compiled.
-/

theorem rdeDynK_ofQ {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (b g : Lvl n) (i : ℤ) (hi : i ≠ 0) :
    (∀ y, Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param ((i : Lvl n) * T.D b) g =
        .sol y → rdeDynK T b ((i : Lvl n) * T.D b) g = .sol y) ∧
    (Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param ((i : Lvl n) * T.D b) g =
        .no → rdeDynK T b ((i : Lvl n) * T.D b) g = .no) :=
  proved_in_the_repository
