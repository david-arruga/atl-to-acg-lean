# ATL-to-ACG Compilation: A Lean Formalization

**David Arruga — _Compilation from Alternating-Time Temporal Logic to Automata over Concurrent Game Structures_**

How can a requirement about the strategic abilities of several agents be represented by an automaton? This project constructs an automaton over concurrent game structures (ACG) from an alternating-time temporal logic (ATL) formula, and verifies that the construction preserves **exactly** the meaning of the formula.

$$
\mathcal C\in\mathcal L(\mathcal A_\varphi)
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

**Soundness** says that an accepted system satisfies the requirement. **Completeness** says that every system satisfying it is accepted. The automaton is constructed from the formula, independently of the particular system to which it will later be applied.

[**Reading guide**](docs/READING_GUIDE.md) · [**Exact results and assumptions**](docs/RESULTS.md) · [**Verification instructions**](docs/VERIFY.md) · [**Documentation index**](docs/README.md)

**Accompanying manuscript:** In preparation. The reading and verification guides
linked above are available with the Lean sources in this repository.

## What is being constructed?

ATL describes what a coalition can guarantee, regardless of the compatible choices of the other agents. For example,

$$
\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done})
$$

requires one strategy for coalition A that reaches `done` on every compatible outcome, with `safe` true at every earlier state. A single favourable path is not enough.

The compiler turns this requirement into a finite collection of **formula obligations**. A transition explains how an obligation can be checked now or continued after the agents move. A Büchi condition rules out infinite postponement where progress is required. The correctness proof connects those local and infinite behaviours back to ATL's strategy semantics.

The central result is the formula-to-automaton correspondence. Supplying a finite
CGS then gives a further application: construct its acceptance game, solve the
Büchi objective and return the model-checking answer.

The [conceptual tour](docs/READING_GUIDE.md) follows the example through strategies, normalization, closure, Boolean and strategic transitions, the four temporal cases, and the two directions of correctness. Each stage points to the corresponding Lean definitions and proofs. No prior expertise in temporal logic is assumed; familiarity with sets, quantifiers and induction is sufficient to start.

## Main theorem and scope

The main statements are in [**ATLCompilation.lean**](Lean/ATLCompilation.lean):

| Declaration | Mathematical role |
|---|---|
| `compile_correct` | Run-based correctness of the compiled automaton, over models in scope and every starting state. |
| `compile_accepts_iff` | Acceptance of the model from its initial state is equivalent to ATL satisfaction. |
| `formula_compile_run_correct` | The corresponding result for the formula-labelled presentation. |

The semantic theorem uses perfect-information **state-history strategies**, a finite proposition type and a finite nonempty agent type. A CGS supplies an initial state, finite nonempty local move sets and a total deterministic transition on legal joint choices. **The CGS state space need not be finite.** Finiteness of the system's states is an additional condition for the later effective model checker, not for this semantic compilation theorem. [Read the actual statement and hypotheses](docs/READING_GUIDE.md#9-the-formal-statement-and-its-scope).

[**ATLExecutable.lean**](Lean/ATLExecutable.lean) connects the mathematical construction to an occurrence-indexed compiler through two-way run correspondences. Repeated formula occurrences may have different identifiers; their meanings and acceptance are related by proofs, not assumed identical.

## Additional verified results

| Result | What is established |
|---|---|
| Symbolic compilation size and cost | Linear output-size and abstract operation-count bounds, with normalization and coalition-operation charges specified by the selected interface. |
| Finite model checking | `ACGFiniteInputDecision.decideInputTimed` constructs and solves the acceptance game, finds its actual initial index and returns an answer and a counter. |
| Complete abstract cost | The same execution has a bound F(N,T,2^g,s;π), with a conservative cubic upper bound in formula size when the CGS and prices are fixed. |

These results extend the compilation theorem; they do not replace it. [RESULTS.md](docs/RESULTS.md) gives the declarations, variables, representations and hypotheses. A symbolic alphabet is not an enumeration of every valuation; a counter is not a wall-clock or peak-memory bound. This reference implementation is not claimed to be an optimal O(NT) model checker.

## Verify the central contribution

Install Git and Lean using the [official Lean instructions](https://lean-lang.org/install/).
From the extracted source directory, run:

```bash
lake exe cache get
python3 -B scripts/verify_claims.py --scope all
```

The source archive is sufficient: the checker does not require the original
repository, its Git history or any private credential. Git is used by Lake to
obtain public dependencies. Python 3.11 or later is required for package checks.

The repository pins Lean and mathlib to **4.33.1**. Preserve `lean-toolchain`
and `lake-manifest.json` when reproducing this version. The command builds all
72 library modules and inspects **17 selected declarations**, including 12 for
the compiler and five for the finite decision/cost extension. To check only the
compiler route, use `--scope compiler`.

Every selected report must occur and use only `propext`, `Classical.choice` and
`Quot.sound`. The helper rejects `sorryAx`, project-specific axioms and native-
evaluation axioms. It saves the source fingerprints, commands and full logs.

**Compiling ATL into an ACG and building the Lean project are different operations.** The first computes a mathematical representation; the second checks the implementation and proof terms. Successful checking establishes the formal statements under their stated definitions and assumptions. It is not a proof obtained merely by running some examples.

See [VERIFY.md](docs/VERIFY.md) for the commands, expected output and verification scope.

## Reading routes and source layout

| Your question | Start here |
|---|---|
| Why do closure, strategic atoms and Büchi have this form? | [Conceptual tour](docs/READING_GUIDE.md) |
| What does each intermediate theorem establish? | [Results inventory](docs/RESULTS.md) and [proof route](docs/READING_GUIDE.md#8-why-the-translation-is-correct) |
| How can I reproduce the checks? | [Verification guide](docs/VERIFY.md) |
| How are the modules connected? | [Repository map](docs/PROJECT_MAP.md) and [complete index](docs/MODULE_INDEX.md) |

All 74 project Lean files are grouped in [Lean/](Lean/README.md), including
the inspection entries in `Lean/Verification/`. The [module index](docs/MODULE_INDEX.md)
lists every file and its direct project imports. `docs/` supplies the mathematical
reading route; `scripts/` supplies package and verification tools.

The formal guarantees concern the supplied definitions and implementations.
They do not certify external parsing, physical runtime, memory, ACG nonemptiness
or ATL* compilation. [RESULTS.md](docs/RESULTS.md) gives the precise boundaries.

## Citation and contributions

Use [CITATION.cff](CITATION.cff) for software attribution and include the exact
Git commit used. This citation identifies the Lean development.
[CONTRIBUTING.md](CONTRIBUTING.md) explains the review and checking process.
The [documentation index](docs/README.md) lists the reader guides.

## License

The Lean sources, verification scripts and build/CI configuration are licensed
under the [Apache License 2.0](LICENSE). Copyright 2026 David Arruga.
See [NOTICE](NOTICE) for the licensing scope. Third-party dependencies retain
their own licenses. Accompanying thesis manuscripts are outside this grant.
