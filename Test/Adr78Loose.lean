import Risch.Display.Loose

/-!
# ADR 0078: the looser comparison (`looseSame`) and the strict one with `y` (`sameY`)

Pairs the tool's answers need are accepted; **negative controls:** pairs with another value, or the same value on
another domain, are refused, and `sameY` refuses every rewriting.
-/

namespace Risch.Display.Atoms.TestLoose
open Risch.Printed

abbrev third : DExpr := .mul (.rat 1) (.inv (.rat 3))
abbrev s3 : DExpr := .rpow (.rat 3) (1/2)

-- accepted: numbers, grouping, signs and numbers in a product, divisions last, 1/√3, u^q
#guard looseSame (.mul (.rat (1/3)) (.zpow .x 3)) (.mul third (.zpow .x 3))
#guard looseSame (.mul (.rat (-1)) (.mul (.cos .x) .x)) (.mul (.neg (.cos .x)) .x)
#guard looseSame (.add (.add .x (.log .x)) (.rat 1)) (.add .x (.add (.log .x) (.rat 1)))
#guard looseSame (.mul (.mul .x (.inv (.add .x (.rat 1)))) (.exp .x)) (.mul (.mul .x (.exp .x)) (.inv (.add .x (.rat 1))))
#guard looseSame (.mul (.mul (.rat (2/3)) (.exp (.mul (.rat (1/2)) (.log (.rat 3))))) .x) (.mul (.mul (.rat 2) (.inv s3)) .x)
#guard looseSame (.exp (.mul (.rat (1/3)) (.log .x))) (.rpow .x (1/3))
-- refused: same value, another domain
#guard !looseSame (.mul .x (.inv .x)) (.rat 1)
#guard !looseSame (.log .x) (.log (.abs .x))
#guard !looseSame (.zpow (.rpow .x (1/2)) 2) .x
#guard !looseSame (.mul (.rat 0) (.log .x)) (.rat 0)
#guard !looseSame (.mul .x (.inv (.rat 0))) (.rat 0)
#guard !looseSame (.exp (.log .x)) .x
#guard !looseSame (.exp (.mul (.rat (1/2)) (.log (.abs .x)))) (.rpow .x (1/2))
-- refused: another value
#guard !looseSame (.mul (.rat 2) .x) (.mul (.rat 3) .x)
#guard !looseSame (.neg (.add .x (.rat 1))) (.add (.neg .x) (.rat 1))
#guard !looseSame (.inv (.rpow (.rat 3) (1/3))) (.mul third (.rpow (.rat 3) (1/3)))
#guard !looseSame (.inv (.rpow (.rat (-3)) (1/2))) (.mul (.rat (-1/3)) (.rpow (.rat (-3)) (1/2)))
-- `sameY`: the same tree with `y`, and nothing else
#guard sameY (.mul (.rat 2) (.inv .y)) (.mul (.rat 2) (.inv .y))
#guard !sameY .y .x
#guard !sameY (.mul .x .y) (.mul .y .x)
#guard !sameY (.mul (.rat (1/3)) .y) (.mul third .y)
#guard !looseSame .y .y

end Risch.Display.Atoms.TestLoose
