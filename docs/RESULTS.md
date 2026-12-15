# Results, assumptions and evidence

[Home](../README.md) · [Mathematical guide](READING_GUIDE.md) · [Verification](VERIFY.md) · [Module map](PROJECT_MAP.md) · [References](REFERENCES.md)

The development follows an ATL formula through ACG compilation, acceptance-game
construction and a general Büchi solver to a finite-model-checking answer.
**Formal correctness of the ATL-to-ACG compilation** is the semantic foundation;
the decision and cost theorems complete the finite route.

## 1. Primary result: compilation preserves and reflects truth

For every ATL formula φ in the stated scope, compilation produces an ACG Aφ such that

$$ C\in L(A_\varphi)\quad\Longleftrightarrow\quad C,s_0\models\varphi. $$

The forward implication is soundness and the reverse implication is completeness. The compiler is defined independently of the particular model later checked.

| Declaration | What it proves | Source |
|---|---|---|
| `ATLCompilation.normalize_correct` | Normalization preserves the signed meaning of the input. | [ATLCompilation.lean](../Lean/ATLCompilation.lean#L51) |
| `ATLCompilation.finite_correct` | Run acceptance from an indexed candidate equals the truth of its formula label. This assembles the Boolean and temporal cases. | [ATLCompilation.lean](../Lean/ATLCompilation.lean#L3089) |
| `ATLCompilation.compile_correct` | The run-based compilation contract for every ATL formula. | [Final assembly](../Lean/ATLCompilation.lean#L3153) |
| `ATLCompilation.compile_accepts_iff` | The same compilation theorem at the model's initial state using `AcceptsCGS`. | [Acceptance statement](../Lean/ATLCompilation.lean#L3208) |
| `ATLCompilation.formula_compile_run_correct` | Correctness of the formula-labelled presentation, at any starting state. | [Formula-labelled result](../Lean/ATLCompilation.lean#L3607) |
| `ATLCompilation.formula_compile_accepts_iff` | Its initial-state `AcceptsCGS` counterpart. | [ATLCompilation.lean](../Lean/ATLCompilation.lean#L3620) |

The `InThesisScope` hypotheses are finite proposition and agent types, with a nonempty agent type. The `CGS` data already supplies positive finite local move counts and a total deterministic transition on legal joint moves. Its state type **need not be finite**. Strategies use state histories. See [CGS.lean](../Lean/CGS.lean) and [ATL.lean](../Lean/ATL.lean); the printed signatures, not this abbreviation, are authoritative.

## 2. Executable realization of the compilation

[ATLExecutable.lean](../Lean/ATLExecutable.lean) connects an occurrence-indexed executable representation to the mathematical automata. In particular:

| Declaration | Meaning |
|---|---|
| [`compiled_run_correct`](../Lean/ATLExecutable.lean#L1298) | The compiled occurrence representation has the correct normalized formula meaning. |
| [`boolean_input_run_correct`](../Lean/ATLExecutable.lean#L1449) | Coded input compilation accepts exactly the models satisfying the decoded ATL input. |
| [`atl_encoded_run_correct`](../Lean/ATLExecutable.lean#L1458) | Logical specialization to mathematical ATL through a coalition encoder. |
| [`compileInput_table_size`](../Lean/ATLExecutable.lean#L1612) | At most 4N signed entries and 20N transition-schema nodes for the symbolic table. |
| [`compileTimed_value`](../Lean/ATLExecutable.lean#L1796) | Removing the counter gives the verified root and symbolic table. |
| [`compileTimed_linear`](../Lean/ATLExecutable.lean#L1808) | Abstract table-construction counter at most (12+4κ)N when κ bounds coalition-complement charges. |

N counts coded input constructors before the formalized normalization, not characters or arbitrary formula-string lengths. The coded run theorem assumes finite agents; it does not require a finite state space. Actual executable inputs supply Boolean coalition codes. The classical `encodeCoal` bridge for predicate-valued coalitions does not decide arbitrary propositions.

The cost theorem bounds a specific source-level counter. Output size is not a peak-memory theorem, and a symbolic alphabet description is not explicit enumeration of every valuation.

## 3. Additional result: finite model checking

[ACGFiniteInputDecision.decideInputTimed](../Lean/ACGFiniteInputDecision.lean#L57) returns `Bool × Nat`. It compiles a program, constructs and packages the game, finds the concrete initial index and solves the game, sharing intermediate results.

[`input_decision_certificate`](../Lean/ACGFiniteInputDecision.lean#L102) establishes both the answer's equivalence to ATL satisfaction and a bound for that same run's counter. The interface supplies finite agent/state types, complete duplicate-free `Listing` enumerations, and a Boolean letter corresponding to mathematical labels. Reading a file and producing those proof-carrying inputs is outside this implementation contract.

The finite decision function uses [`compileInputProgramTimed`](../Lean/ACGFiniteInputDecision.lean#L17), which keeps the `Program` and costs at most 4N+1, hence at most 5N. This differs from the separately materialized-table interface [`compileTimed`](../Lean/ATLExecutable.lean#L1789): local transition preparation is charged later. **Do not add both complete compiler budgets to the same execution.**

## 4. Additional result: a closed bound for the composed counter

| Declaration | Guarantee |
|---|---|
| [`ACGFiniteExplicitDecisionBound.input_polynomial_certificate`](../Lean/ACGFiniteExplicitDecisionBound.lean#L175) | Correct answer and counter ≤ F(N,T,2^a,s;π). |
| [`ACGFiniteExplicitDecisionBound.atl_polynomial_certificate`](../Lean/ACGFiniteExplicitDecisionBound.lean#L190) | Logical ATL specialization of that certificate. |
| [`ACGFiniteDecisionPolynomialGrowth.inputPolynomial_coefficients`](../Lean/ACGFiniteDecisionPolynomialGrowth.lean#L54) | Exact nonnegative coefficients in N, with degree at most three. |
| [`ACGFiniteDecisionPolynomialGrowth.fixed_cgs_cubic_certificate`](../Lean/ACGFiniteDecisionPolynomialGrowth.lean#L99) | For a fixed CGS, listing and prices, counter ≤ F(1,T,2^a,s;π)N³. |

Here T is the sum of all complete joint-move profiles over model states, a the agent count, s the state count, and π the explicit operation prices. Several profiles leading to one successor still count separately in T. The full formula for F and its evidence are in [the definition](../Lean/ACGFiniteExplicitDecisionBound.lean#L85).

**The cubic corollary is an upper bound, not a lower bound or optimality result.** It fixes the whole CGS and prices, not just a. It does not replace the linear symbolic-compilation theorem. If a varies, 2^a is retained. The bound covers the expanded arena used here. A cost analysis for a reduced arena with different indexing assumptions would require a separate argument.

### Size and cost evidence

The [README summary](../README.md#complexity-at-a-glance) uses a for the agent
count, V for generated game vertices and M for stored edge occurrences. These summaries concern the existing counters and size bounds:

| Summary | Existing evidence | Interpretation |
| --- | --- | --- |
| Program compilation costs at most 4N + 1 | [`compileInputProgramTimed_bound`](../Lean/ACGFiniteInputDecision.lean#L37) | The actual compiler called by the complete decision entry. |
| At most 4N signed program states | [`compileInput_linear_states`](../Lean/ATLExecutable.lean#L1398) | Counts signed identifiers, not a fully enumerated alphabet. |
| V ≤ 32N·2ᵃ·T + 2 and M ≤ 76N·2ᵃ·T + 2 | [`compiled_arena_bounds`](../Lean/ACGFiniteExplicitDecisionBound.lean#L123) and the complete coalition-list cardinality used by [`input_polynomial_certificate`](../Lean/ACGFiniteExplicitDecisionBound.lean#L175) | Substitute H = 4N·2ᵃ·T into V ≤ 8H + 2 and M ≤ 19H + 2. |
| Solver counter ≤ 600VM | [`solveMaskTimed_nm`](../Lean/BuchiSolverIndexedCost.lean#L198); [`solveMaskTimed_arena_bound`](../Lean/ACGFiniteSolverPipelineCost.lean#L36) | The generated arena is nonempty and total. [Both adjacency representations have the same edge count](../Lean/ACGFiniteDirectSolver.lean#L87). This stage starts from materialized adjacency and a Büchi mask. |
| Complete counter ≤ F(N,T,2ᵃ,s;π) | [`input_polynomial_certificate`](../Lean/ACGFiniteExplicitDecisionBound.lean#L175) | The answer and bound concern the same execution. |
| Fixed-CGS complete counter is O(N³) | [`fixed_cgs_cubic_certificate`](../Lean/ACGFiniteDecisionPolynomialGrowth.lean#L99) | The whole CGS, listing and prices are fixed; the coefficient is independent of N. |

With a fixed agent count the generated game's size is O(NT), and the prepared
game's solver has an O(N²T²) upper bound. These observations do not make
construction free: the complete expanded implementation has the separate F
bound above. In particular, a size bound, a solver-only bound and the complete
decision bound must not be interchanged. The O-notation summarizes the displayed
inequalities under their assumptions; it is not an empirical timing result.

For comparison with the classical ATL model-checking bound, see
[Alur, Henzinger and Kupferman](REFERENCES.md#atl-and-concurrent-games).
For the solver on a prepared game, see [finite Büchi games](REFERENCES.md#finite-b%C3%BCchi-games).

## 5. What a successful check establishes

[The verification procedure](VERIFY.md) checks the selected declarations under
their stated hypotheses. The compiler route inspects 12 axiom reports. The full
route adds five finite decision and cost results and 854 supporting declarations.
For the mapping from formal definitions to the mathematical construction, see
[the reading guide](READING_GUIDE.md).

## 6. Scope of the implementation

The input is typed ATL syntax and a represented model. Parsing, external programs,
elapsed time, bit complexity and memory allocation lie outside the cost model.
ACG nonemptiness and ATL* compilation are separate problems. The expanded arena
does not yield a general linear-in-transition-volume bound for the complete
decision procedure.
