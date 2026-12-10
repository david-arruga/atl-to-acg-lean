# ATL-to-ACG Compilation: A Lean Formalization

**David Arruga — _Compilation from Alternating-Time Temporal Logic to Automata over Concurrent Game Structures_**

Given a strategic requirement and a system of interacting agents, does the
system satisfy the requirement? This project formalizes a complete route from
an alternating-time temporal logic (ATL) formula to a model-checking answer:
compile the formula into an automaton over concurrent game structures (ACG),
construct its acceptance game on a supplied finite system, and solve the game
with a general Büchi solver.

At the foundation is a compiler that preserves **exactly** the meaning of the
formula:

$$
\mathcal C\in\mathcal L(\mathcal A_\varphi)
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

**Soundness** says that an accepted system satisfies the requirement. **Completeness** says that every system satisfying it is accepted. The automaton is constructed from the formula, independently of the particular system to which it will later be applied.

[**Reading guide**](docs/READING_GUIDE.md) · [**Exact results and assumptions**](docs/RESULTS.md) · [**Verification instructions**](docs/VERIFY.md) · [**Documentation index**](docs/README.md)

**Accompanying manuscript:** In preparation. The reading and verification guides
linked above are available with the Lean sources in this repository.

## The model-checking problem

A **concurrent game structure (CGS)** describes a system by its states, initial
state, proposition labels, available actions and transition function. At each
step the agents choose actions simultaneously; their joint choice determines
the next state. Labels record facts such as whether the system is safe or a
task has finished.

**ATL** describes what a coalition of agents can guarantee, regardless of the
compatible choices of the other agents. For example,

$$
\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done})
$$

requires one strategy for coalition A that reaches `done` on every compatible
outcome, with `safe` true at every earlier state. A strategy chooses actions
from the history of system states. A single favourable path is not enough.

**Model checking** asks whether a given formula holds at the initial state of a
given system: does C, s₀ satisfy φ? For finite systems, the procedure returns a
Boolean answer, with the proved guarantee

$$
\operatorname{decide}(\varphi,\mathcal C)=\mathrm{true}
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

Here `decide` denotes the Boolean component of the formal decision entry. The
actual entry returns both the answer and an operation counter.

## From a formula to the verdict

The compiler turns this requirement into a finite collection of **formula obligations**. A transition explains how an obligation can be checked now or continued after the agents move. A Büchi condition rules out infinite postponement where progress is required. The correctness proof connects those local and infinite behaviours back to ATL's strategy semantics.

1. **Compile the formula.** Normalize its syntax and allocate the obligations
   and symbolic transition descriptions of Aφ. This stage is independent of C.
2. **Construct the acceptance game on C.** A configuration checks one automaton
   obligation at one system state. Intermediate vertices expose Boolean
   challenges and strategic choices between the players Accept and Reject.
3. **Solve the Büchi game.** The general solver computes attractors and eliminates
   regions until it identifies the winning region. The proof relates winning
   against every legal challenge to acceptance of the original CGS.
4. **Read the initial answer.** Find the generated game's actual initial index
   and return its winning label, together with the composed operation counter.

The final entry is
[`ACGFiniteInputDecision.decideInputTimed`](Lean/ACGFiniteInputDecision.lean).
It consumes a coded formula, a finite CGS, complete duplicate-free enumerations
and compatible Boolean labels. It builds the game and computes the winning
region internally. Parsing textual formulas or model files is outside this
typed-input interface.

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

## Complexity at a glance

The table concerns the supplied symbolic representation and instrumented
**source-operation counters**. For the simplified O-bounds, the number of agents
and the declared primitive prices are fixed; the last row additionally fixes
the entire CGS, its listing and prices.

| Stage or quantity | Bound | What is counted |
|---|---|---|
| Formula compilation used by the decision entry | At most 4N + 1; O(N) | Normalization and construction of the retained symbolic `Program`. Local transition preparation is charged later. |
| Signed program states | At most 4N | Automaton-obligation identifiers; this is a size bound. |
| Generated game vertices and edges | V ≤ 32N·2ᵃ·T + 2; M ≤ 76N·2ᵃ·T + 2; both O(NT) for fixed a | Size of the final arena, not the work needed to enumerate and construct it. |
| Büchi solver after the game is prepared | At most 600VM; O(VM) | Solving the supplied adjacency and Büchi mask. Formula and game construction are excluded from this row. |
| Complete decision entry | Counter ≤ F(N,T,2ᵃ,s;π) | Compilation, construction, packaging, initial lookup and solving under the supplied-input contract. |
| Complete entry with the whole CGS fixed | O(N³) | A conservative upper bound for the complete counter, not a lower bound. |

**Parameters:** N counts nodes in the coded input formula; T counts all complete
joint-action profiles over model states, including profiles with the same
successor; a is the agent count; s is the CGS state count; V and M count game
vertices and stored edge occurrences. π collects the declared operation prices.
F is the explicit polynomial defined in
[`ACGFiniteExplicitDecisionBound`](Lean/ACGFiniteExplicitDecisionBound.lean).

[The result inventory](docs/RESULTS.md#size-and-cost-evidence) links each row to
its formal evidence. The solver's O(N²T²) specialization for fixed agents does
not by itself bound the complete expanded implementation: game construction
also incurs work. The complete guarantee is F and its fixed-CGS cubic corollary.

Reproducing the verification checks these same formal inequalities. It does not
measure an asymptotic class from examples or guarantee identical elapsed time
on different computers. A symbolic alphabet does not enumerate every valuation,
and the counters do not bound physical runtime or peak memory. This development
does not claim an optimal O(NT) complete model checker.

## Reproduce the verification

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
