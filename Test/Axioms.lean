import Risch

/-!
# Axiom audit

CI runs this file and fails if any headline declaration depends on `sorryAx`
or on an axiom outside the expected classical set.  Add new public theorems
here as they are proved.
-/

#print axioms Risch.HasDerivation.leibniz
#print axioms Risch.HasDerivation.map_ofNat
#print axioms Risch.Constants.deriv_eq_zero
