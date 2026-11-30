# TB-S7 (absorbed_nonvacuous) is false as signed off (found 2026-11-25, stage 1 build)

TB-S7 claims, for every certificate `c` the checker accepts with a descent and no witness
generator (at real κ, where e₀ is defined in cS r), that `LedgerDefined` holds: every ledger
entry's data lift from K₀ (`∃ c₀ b₀, ι c₀ = c ∧ ι b₀ = b …` for log entries).

`repOfC` checks the ledger only with `ledgerOK` (indices, c ≠ 0, b ≠ 0, length ≤ J). An entry
the walk never uses may mention a symbol. Probe (`Probe.lean`, output `Probe.out`, against
`adr55-build1`):

- `e₀ = exp x` over FQ 0 (J = 1): visits (0, plain), (1, genE 1 [] 0 []), ledger [logK 0 1 σ₀],
  descent (1, base.snoc (exp x), t): accepted (n=1, descent, ledger 1, hasW false).
- `e₀ = exp(0)` (J = 1): visits (0, plain), (1, rwE [] []), same ledger, descent (0, base, 1):
  accepted (n=0, descent, ledger 1, hasW false). Here `Defined` is immediate (0 ∈ A).

`LedgerDefined` then needs `σ₀ = ι b₀` for some b₀ : FQ 0. Argued (not machine-checked): toFrac σ₀
is the variable X 1, toFrac (ι b₀) = liftFrac (toFrac b₀) ∈ the fractions of polynomials in X 0
only (renamed along Fin.castLE); X 1 · rename q = rename p is impossible by degreeOf 1 (1 + 0 vs 0).

Not checked: whether the builder's own certificates keep the ledger's data in K₀. Either way the gap
is the statement's quantification over all checked certificates (rule 9c: the checker should check what the
statement claims).

# TB-S10a (logIndepFQ_sound): the proof needs a multiplicatively independent base

`indepAt` certifies independence when the exponent vectors over `ps = cbase (8n²+8) ns` are
independent and every rational is reconstructed (`expVecs`'s `ok`). Soundness (`Π qᵢ^{mᵢ} = ±1 →
m = 0`) follows when `ps` is multiplicatively independent (e.g. pairwise coprime). `cbase` returns a
pairwise coprime list only when `refineStep` finds no pair; at fuel 0 it returns its current list
unchecked. The fuel can run out: for qs containing 2^1000 and 2^999 (ns of length 4, fuel 136),
refinement takes about 1000 steps ([2^1000, 2^999] → [2^999, 2] → [2, 2^998] → …). In that example the
reconstruction then fails (fail-closed), but no proof is known that reconstruction with a dependent
base always fails or stays faithful. Options: prove that, or add a pairwise-coprimality check to
`expVecs` (a TB-D8 definition change, for sign-off).
