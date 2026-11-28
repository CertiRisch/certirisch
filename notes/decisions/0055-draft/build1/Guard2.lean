import Risch.TB.Interface
open Risch.TB
-- decision 2's guard: 2^1000 and 2^999 exhaust cbase's fuel (136 steps, ~1000 needed)
#eval (FQOps.cbase (8 * 4 * 4 + 8) [2^1000, 1, 2^999, 1]).length
#eval decide ((FQOps.cbase (8 * 4 * 4 + 8) [2^1000, 1, 2^999, 1]).Pairwise Nat.Coprime)
#eval (FQOps.expVecs [((2:ℚ)^1000), ((2:ℚ)^999)]).isSome
#eval (FQOps.expVecs [(2:ℚ), 3, 12]).isSome
