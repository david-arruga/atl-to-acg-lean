import ACGFiniteDecisionPolynomialGrowth

/-!
# Inspecting finite model checking

The declarations below expose the input hypotheses and the bounds on the operation counter
for the same decision. See `docs/VERIFY.md` for the reproduction commands.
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
