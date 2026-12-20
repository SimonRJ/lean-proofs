import Other02

/-! Statements and axiom reports for the main results. Run `lake env lean CheckAll.lean`.
The theorems take the explicit premises `GuptaInputs` and `TransferTables`; read their fields. -/

#print Miura8.GuptaInputs
#print Miura8.TransferTables
-- Theorem 1.1 (degree-eight remainder bound), with Mathlib polynomials
#check @Miura8.degree_eight_remainder_bound
#print axioms Miura8.degree_eight_remainder_bound
-- Theorem 1.1 in coefficient form
#check @Miura8.remainder_bound
#print axioms Miura8.remainder_bound
-- Propositions 6.1 and 7.1
#check @Miura8.aggregate_degree_five
#print axioms Miura8.aggregate_degree_five
#check @Miura8.E8_eq_p8hat
#print axioms Miura8.E8_eq_p8hat
-- Lemma 5.1 (six-row uniqueness) and Lemma 7.2 (growth bounds degree)
#check @Miura8.six_row_unique
#print axioms Miura8.six_row_unique
#check @Miura8.bivariate_low_degree
#print axioms Miura8.bivariate_low_degree
#check @Miura8.univariate_low_degree
#print axioms Miura8.univariate_low_degree
-- Equation (1) at d = 8, and transposition symmetry, proved from the definitions
#check @Miura8.Ecount_eight
#print axioms Miura8.Ecount_eight
#check @Miura8.Ecount_comm
#print axioms Miura8.Ecount_comm
