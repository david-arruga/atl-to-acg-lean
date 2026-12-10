import ACGFiniteDecisionPolynomialGrowth

/-!
Additional results: finite-model decision and the abstract operation counter.
This is separate from the primary semantic compilation theorem.

  lake build ACGFiniteDecisionPolynomialGrowth
  lake env lean Verification/FiniteDecision.lean

Print the actual contracts, including the supplied finite listing, Boolean
labels and abstract prices. A cost theorem is not a machine-time certificate.
-/

#check @ACGFiniteInputDecision.decideInputTimed
#check @ACGFiniteInputDecision.input_decision_certificate
#check @ACGFiniteExplicitDecisionBound.input_polynomial_certificate
#check @ACGFiniteExplicitDecisionBound.atl_polynomial_certificate
#check @ACGFiniteDecisionPolynomialGrowth.fixed_cgs_cubic_certificate

#print axioms ACGFiniteInputDecision.input_decision_certificate
#print axioms ACGFiniteExplicitDecisionBound.input_polynomial_certificate
#print axioms ACGFiniteExplicitDecisionBound.atl_polynomial_certificate
#print axioms ACGFiniteDecisionPolynomialGrowth.inputPolynomial_coefficients
#print axioms ACGFiniteDecisionPolynomialGrowth.fixed_cgs_cubic_certificate
