/-!
# ADR 0051, B-D10's amendment (the lead, 2026-12-01; stage S2b-E): the signed statements

`ExpOps.posIntRoots` (the weak normalizer's exponents over `K₀`), its lawfulness
`ExpOps.PosIntRootsLawful` (sound; complete for `g(0) ≠ 0`, confirmed by the lead 2026-12-01), and
the lawfulness of both instances. The definitions are pinned from the repository
(`Risch/S2b/OpsCore.lean`, `Risch/S2b/Ops.lean`); the two theorems' signed statements are below,
read by the statement-check generator for `Test/S2bStatements.lean`. Proofs:
`Risch/S2b/PosIntRoots.lean`. Not compiled.
-/

theorem ExpOps.ofQ_lawful (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    (ExpOps.ofQ K).PosIntRootsLawful :=
  proved_in_the_repository

theorem ExpOps.span_lawful (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ToConst K₀ K]
    (ι : K₀ →+* K) : (ExpOps.span K₀ K ι).PosIntRootsLawful :=
  proved_in_the_repository
