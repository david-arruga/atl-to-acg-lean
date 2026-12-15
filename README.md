# ATL-to-ACG compilation in Lean 4

**David Arruga** · *Compilation from Alternating-Time Temporal Logic to Automata over Concurrent Game Structures*

[Main theorem](Lean/ATLCompilation.lean#L3208-L3211) · [Reading guide](docs/READING_GUIDE.md) · [Results and bounds](docs/RESULTS.md) · [Verification](docs/VERIFY.md) · [References](docs/REFERENCES.md)

Given a formula of alternating-time temporal logic (ATL), the compiler constructs
a finite automaton over concurrent game structures (ACG). **The same automaton
works for every model in scope.** It accepts exactly those structures in which
the formula holds at the initial state.

$$
\mathcal C\in\mathcal L(\mathcal A_\varphi)
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

## Main theorem and scope

The [statement in Lean](Lean/ATLCompilation.lean#L3208-L3211) lives in the
`ATLCompilation` namespace.

```lean
theorem compile_accepts_iff {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) :
    AcceptsCGS C (compile f).automaton ↔ models C C.s0 f
```

The forward implication gives **soundness** and the reverse gives **completeness**.
Here [`AcceptsCGS`](Lean/ACG.lean#L258) uses the acceptance game.
The companion [`compile_correct`](Lean/ATLCompilation.lean#L3153)
establishes the [run-tree equivalence](Lean/ATLCompilation.lean#L193)
at every starting state.

**The state space may be infinite.** [The scope](Lean/CGS.lean#L30) requires
finite types of propositions and agents, with at least one agent. Each agent
has finitely many legal actions and at least one at every state. Joint actions
determine a unique successor. Strategies observe the full history of states.

## From a formula to a decision

Can a coalition A guarantee completion while keeping the system safe until then?

$$
\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done})
$$

One strategy must work against every choice of the other agents. The automaton
can check `done` immediately, or require `safe` now and continue the obligation
at the next step. A Büchi condition rules out postponing `done` forever.
[Follow this example through the proof](docs/READING_GUIDE.md#5-the-local-transition-rules).

| Stage | What Lean establishes |
| --- | --- |
| [Compile](Lean/ATLCompilation.lean#L437) | Normalization and the finite construction preserve the meaning of the formula. |
| [Represent the automaton](Lean/ATLExecutable.lean#L1449) | Executable references for formula occurrences give the correct run semantics for inputs with Boolean coalition codes. |
| [Construct and solve the game](Lean/ACGFiniteProgramDecision.lean#L136) | The indexed Büchi solver computes the winning region of the generated finite game. |
| [Read the initial answer](Lean/ACGFiniteInputDecision.lean#L102) | One certificate relates the answer to ATL truth and bounds the operation counter for that execution. |

The last two stages require a finite model. The [decision procedure](Lean/ACGFiniteInputDecision.lean#L57)
takes a typed formula, complete duplicate-free [listings](Lean/ACGFiniteEnumeration.lean#L65)
of states, coalitions and moves, Boolean labels agreeing with the model, and
operation prices. It returns `Bool × Nat`. Writing `decide` for the Boolean
component and φ for the decoded formula, its [guarantee](Lean/ACGFiniteInputDecision.lean#L91) is

$$
\mathrm{decide}(\varphi,\mathcal C)=\mathrm{true}
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models\varphi.
$$

## Complexity at a glance

Let **N** be the number of input formula nodes, **a** the number of agents,
**s** the number of states and **T** the number of joint-action profiles summed over states.
Different profiles leading to the same successor count separately.

| Quantity | Upper bound |
| --- | --- |
| [Symbolic program construction](Lean/ACGFiniteInputDecision.lean#L37) | 4N + 1 operations and at most [4N signed states](Lean/ATLExecutable.lean#L1398) |
| [Game size](Lean/ACGFiniteExplicitDecisionBound.lean#L123) | V ≤ 32N·2ᵃ·T + 2 vertices and M ≤ 76N·2ᵃ·T + 2 stored edge occurrences |
| [Solving the prepared game](Lean/BuchiSolverIndexedCost.lean#L198) | 600VM operations |
| [Complete decision](Lean/ACGFiniteExplicitDecisionBound.lean#L175) | [F(N,T,2ᵃ,s;π)](Lean/ACGFiniteExplicitDecisionBound.lean#L85) for the supplied prices π, hence [O(N³) for a fixed model, listing and prices](Lean/ACGFiniteDecisionPolynomialGrowth.lean#L99) |

The counters measure operations in the Lean definitions. The [full bound](docs/RESULTS.md#size-and-cost-evidence) includes game construction
and initial lookup. The cubic estimate is an upper bound. The development makes
no claim of an optimal linear-time model checker. Parsing, listing generation, wall-clock time,
peak memory and external implementations lie outside the guarantees.

## Build and verify

Install [Lean via elan](https://lean-lang.org/install/) and Git.
The project pins Lean and Mathlib to 4.33.1. From the repository root, build
the library and inspect the compiler statements with Lake.

```bash
lake exe cache get
lake build
lake env lean Lean/Verification/Compilation.lean
```

For the full check, including the build, use Python 3.11 or later.

```bash
python3 -B scripts/verify_claims.py --scope all
```

The [verification workflow](.github/workflows/verify.yml) builds 72 library
modules and checks the axiom dependencies of 871 selected declarations.
It compares Lean's printed reports with a traversal of compiled declarations.
[Reproduction instructions](docs/VERIFY.md) cover the shorter compiler check,
permitted axioms and evidence files.

## Explore and cite

- [Proof and module map](docs/PROJECT_MAP.md) · [Complete index](docs/MODULE_INDEX.md) · [All guides](docs/README.md)
- [Literature and formalization choices](docs/REFERENCES.md) · [Source history and migration](PROVENANCE.md)
- [Citation metadata](CITATION.cff) · [Contributing](CONTRIBUTING.md) · [Apache 2.0](LICENSE) · [License scope](NOTICE)

Cite the software version and exact Git commit used. Copyright 2026 David Arruga.
