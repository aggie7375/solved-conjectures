module

import Verification

/-! Print definitions and theorem types, then inspect transitive axiom dependencies. -/

#print MertaStatement
#print Merta.digit
#print Merta.T
#print Merta.inverse
#print Merta.c
#check Merta.inverse_zero
#check Merta.right_inverse
#check Merta.left_inverse
#check Merta.inverse_unique
#check Merta.conjecture_2_15
#check merta_conjecture_2_15

#print axioms Merta.digit_equation
#print axioms Merta.quadratic
#print axioms Merta.support_bound
#print axioms Merta.square_factor
#print axioms Merta.conjecture_2_15
#print axioms merta_conjecture_2_15
