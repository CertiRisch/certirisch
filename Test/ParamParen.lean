import Tool.Run

/-!
# Parametric answers: a product after `/` is parenthesized

`Param.unmark` replaced a coefficient marker after `/` by its text without parentheses, so `log|x + a/b|/b*c^6`
(read as `(log|x + a/b|/b)·c^6`) was printed for `(a + b*x)^5/(a*c + b*c*x)^6`, and the numerical check refused it
(analytic, 2026-12-24: 18 of the 45 parametric rational answers it refused were misprinted this way; all 18 are now
answered). The answers below are pinned, and `unmark` is checked directly.

**Negative controls:** a single factor after `/` (`c^6`) and a product not after `/` stay bare.
-/

open Risch.Tool

#guard (run "(a + b*x)^5/(a*c + b*c*x)^6").verdict == "integral"
#guard (run "(a + b*x)^5/(a*c + b*c*x)^6").display == some "log|x + a/b|/(b*c^6)"
#guard (run "(d + k*x)/(c*d^2 + 2*c*d*k*x + c*k^2*x^2)").display == some "log|x + d/k|/(k*c)"
-- `unmark` directly: a parenthesized and a bare marker after `/`
#guard Param.unmark #[("b*c^6", false)] ("log|u|/(" ++ Param.markerText 0 ++ ")") == "log|u|/(b*c^6)"
#guard Param.unmark #[("b*c^6", false)] ("log|u|/" ++ Param.markerText 0) == "log|u|/(b*c^6)"
-- controls
#guard Param.unmark #[("c^6", false)] ("log|u|/(" ++ Param.markerText 0 ++ ")") == "log|u|/c^6"
#guard Param.unmark #[("b*c^6", false)] ("2*" ++ Param.markerText 0 ++ "*x") == "2*b*c^6*x"
