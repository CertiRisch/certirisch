# Reserved ADR numbers

**Rule (lead, 2026-11-13):** before drafting an ADR, reserve its number here on `main`. Add a row in
a documentation-only merge (under the gate lock, CLAUDE.md rule 12), and take the next free number.
A number is free if it appears neither in `notes/decisions/` on `main` nor in this table. Why: two
sessions drafted at once, and ADR 0025 found 0024 taken by another session's unpushed draft
(2026-11-13).

When the ADR lands on `main`, its file becomes the record. The row may stay, with its status updated.

| number | topic | session / branch | reserved | status |
|---|---|---|---|---|
| 0001–0023 | (on `main`) | | | landed |
| 0024 | radicand normalization | the ADR 0022 session; branch `adr24-radnorm` (draft v1 `8b889fa`, pushed 2026-11-13) | 2026-11-13 (recorded from observation, by the ADR 0025 session) | draft v1, awaiting the lead's review (updated 2026-11-14) |
| 0025 | orders and places on general curves (roadmap G1+G2) | branch `adr25-orders-places` | 2026-11-13 | accepted (lead, 2026-11-13); landed as `0025-orders-places.md` |
| 0026 | transcendental constants for `integral` answers: interval layer (÷, exp, log, √, π) and constants as indeterminates with side conditions | branch `adr26-constants` (`~/scratch/wt-spike-interval-arithmetic`) | 2026-11-14 | drafting |
| 0027 | the complete torsion test for genus 2–3 (Theorem K: the kernel of reduction is torsion-free; one prime decides) | branch `adr27-torsion-complete` (`~/scratch/wt-adr27`) | 2026-11-14 | drafting |
