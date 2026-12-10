import ATLExecutable

/-!
Reader entry point: the primary ATL-to-ACG contribution.

Run from the repository root:
  lake build ATLExecutable
  lake env lean Verification/Compilation.lean

These commands inspect EXISTING declarations. They introduce no axioms,
replacement proofs or changes to the compiler. Read the full source definitions
linked in docs/READING_GUIDE.md to assess whether the statements match the prose.
Centraltheorem2 is not imported by this verification entry point.
-/

-- The scope and contract are definitions, not assumed correctness theorems.
#print CGS.InThesisScope
#print ATLCompilation.Correct

-- Primary theorem: indexed compilation, then its formula-labelled presentation.
#check @ATLCompilation.compile_correct
#check @ATLCompilation.compile_accepts_iff
#check @ATLCompilation.formula_compile_run_correct

-- Executable realization and the distinction between codes and logical encoding.
#check @ATLExecutable.boolean_input_run_correct
#check @ATLExecutable.atl_encoded_run_correct
#check @ATLExecutable.compileInput_table_size
#check @ATLExecutable.compileTimed_linear

#print axioms ATLCompilation.normalize_correct
#print axioms ATLCompilation.finite_correct
#print axioms ATLCompilation.compile_correct
#print axioms ATLCompilation.compile_accepts_iff
#print axioms ATLCompilation.formula_compile_run_correct
#print axioms ATLCompilation.formula_compile_accepts_iff
#print axioms ATLExecutable.compiled_run_correct
#print axioms ATLExecutable.boolean_input_run_correct
#print axioms ATLExecutable.atl_encoded_run_correct
#print axioms ATLExecutable.compileInput_table_size
#print axioms ATLExecutable.compileTimed_value
#print axioms ATLExecutable.compileTimed_linear
