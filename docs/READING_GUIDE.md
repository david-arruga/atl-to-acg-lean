# A conceptual tour of the ATL-to-ACG construction

[Home](../README.md) · [Exact results](RESULTS.md) · [Verify](VERIFY.md) · [Module map](PROJECT_MAP.md)

This guide explains **why the construction has its shape**. It is intended for a mathematical reader who is comfortable with sets, quantifiers and induction but need not know temporal logic or Lean. The source links below identify the formal objects and proofs.

The problem is to compile an ATL requirement into an ACG and, given a finite
CGS, decide whether that system satisfies the requirement. The compilation
theorem supplies the semantic foundation. The finite acceptance game and general
Büchi solver complete the route to a Boolean answer. This tour explains the
construction, the connections between these stages and the scope of their cost
bounds; the [complexity summary](../README.md#complexity-at-a-glance) provides a
compact overview.

| Route | Topics |
|---|---|
| [The question and the model](#1-from-a-requirement-to-an-automaton) | What must be preserved; agents, moves, strategies and outcomes. |
| [The finite collection of obligations](#3-normalization-and-closure) | Normalization, closure, polarities and continuation states. |
| [Local transitions](#5-the-local-transition-rules) | Boolean obligations, same-state checks and strategic choices. |
| [Infinite behaviour](#6-why-b%C3%BCchi-is-needed) | Büchi, progress, persistence and the four temporal cases. |
| [Correctness](#8-why-the-translation-is-correct) | Soundness, completeness and the intermediate proof obligations. |
| [Formalization and application](#10-from-formula-labels-to-executable-indices) | Executable representations, finite games and independent checking. |

## 1. From a requirement to an automaton

A temporal requirement describes not just a state's label, but what can be guaranteed as a system evolves. Consider

$$
h=\langle\langle A\rangle\rangle(\mathrm{safe}\ U\ \mathrm{done}).
$$

Read it as: **coalition A has one strategy such that every compatible outcome reaches `done`, and `safe` holds at every earlier state**. The time of reaching `done` may depend on the outcome; the formula does not supply a common deadline. `safe` need not hold at the state where `done` first discharges the until obligation.

The proposed representation of this requirement is an ACG, written A_h. A run of the automaton records the obligations needed to justify h. Correctness requires

$$
\mathcal C\in\mathcal L(\mathcal A_h)
\quad\Longleftrightarrow\quad
\mathcal C,s_0\models h.
$$

The compiler depends on h, not on a particular model for which we already know the answer. The same automaton may be interpreted on different compatible CGSs. Acceptance of one model does not assert that every model satisfies h; rejection of that model does not establish unsatisfiability.

**Formal objects:** `ATLForm` and `models` in [ATL.lean](../Lean/ATL.lean), `Correct` in [ATLCompilation.lean](../Lean/ATLCompilation.lean).

## 2. The model, strategies and the order of choices

A **concurrent game structure (CGS)** consists of system states, an initial state, proposition labels, legal actions for each agent at each state, and a successor function. At one step the agents choose simultaneously. The combined legal actions determine the next state.

Three kinds of state must be distinguished throughout the tour:

| Object | What it describes |
|---|---|
| System state x in S | The current situation of the agents' system. |
| Automaton state q in Q | A formula obligation to be checked. |
| Acceptance-game vertex | A configuration or an intermediate choice used to check an obligation on the system. |

The pair (q,x) means **check obligation q at system state x**. It is not a new physical system state.

### One strategy, all compatible outcomes

A strategy for A selects legal A-moves from a finite, nonempty **history of system states**. Under the project's semantics, agents have perfect information about that history. Satisfaction quantifies over every path compatible with the selected strategy; the other agents are not assumed to cooperate.

For one next-step obligation, the characteristic pattern is

$$
\exists\mu_A\;\forall\mu_{\overline A}:
\text{the resulting state satisfies the required obligation}.
$$

A *move* is one local choice; a *strategy* specifies choices over histories. Showing that a suitable move exists at one state is not yet a proof about all future outcomes of an until or globally formula.

### Why negation is delicate

Negating the next-step claim produces the pattern

$$
\forall\mu_A\;\exists\mu_{\overline A}:
\text{the resulting state violates the original obligation}.
$$

Here the responding move may depend on the A-move being answered. This is not the assertion that the complementary coalition selected one independent simultaneous strategy beforehand. In particular, we do not rewrite a negated strategic formula into a positive formula for the complementary coalition without proof. The construction records this order using a dual strategic atom, with the appropriate complement in its coalition argument.

Empty and full coalitions are included: the empty coalition has one empty move. Nonempty local action sets and total transitions avoid deadlocks being interpreted through accidental vacuous quantification.

**Formal objects:** `Strategy`, `CounterStrategy`, `moveOutcome` in [CGS.lean](../Lean/CGS.lean); `out_paths` and `models` in [ATL.lean](../Lean/ATL.lean). A positional strategy in the later acceptance game depends on the full game vertex; it does not redefine the original CGS semantics to ignore histories.

## 3. Normalization and closure

### First normalize the question, without changing it

The construction uses a controlled set of syntactic cases. Derived notation is expanded as specified by the input interface, Boolean negations are handled by polarity, and both positive and negative strategic obligations remain available. Eventually Fψ is read as `true U ψ`; X means next, G means globally/always, and U is strong until.

Writing φ for the normal form of the input θ, the required first fact is that φ and θ have the same truth. This is a semantic statement, not just a syntax-cleaning convention. `normalize_correct` proves the signed correspondence. Negation is not an instruction to swap the acting coalition indiscriminately.

### Why the initial formula is not enough

To check h = ⟨⟨A⟩⟩(safe U done), the automaton must be able to request checks of `safe`, `done`, and h itself at a successor state. Negative cases also require normalized negations of those obligations. Every requested destination must name a state available to the automaton.

The **closure** is the finite repertoire of obligations needed for this purpose. The formula-labelled closure cl(φ) is closed under subformulas and normalized negation. For a positive temporal obligation η of globally or until form, it also retains the next-continuation formulas ⟨⟨A⟩⟩Xη and their negations.

For our example, this repertoire contains h, its normalized negation, `safe`, `done`, their negations, and the prescribed next-continuation formulas. This is not a claim that all these labels are reached on every run. The transition from h can refer directly to h for its continuation; some next labels need not be reachable.

The closure is **not a set of system states or a set of winning states**. It organizes what the automaton can ask, not which answers are true. Nor is a strategic self-reference an instruction to expand δ(h) recursively forever while constructing the automaton: it is a finite destination reference.

### The finite-state justification

Only a bounded number of labels is added per syntactic occurrence. `closureCandidates` builds a finite list, retaining duplicates; `input_candidates_bound` bounds its length by four times the input syntax size. Candidate indices and their formula labels are distinguished. Equal labels need not be equal indices.

Closure under normalized negation and closure under transition targets are separate proof obligations. They ensure that negative branches and continuation references do not leave the declared state space. Counting the list alone would not prove that.

**Formal construction:** `normalize`, `negate`, `closureCandidates`, `candidateLabel` and the closure lemmas in [ATLCompilation.lean](../Lean/ATLCompilation.lean). The formula-labelled closure and the indexed presentations are connected by proofs rather than identified by definition.

## 4. What is inside the ACG?

The automaton has the familiar shape

$$
\mathcal A_\varphi=(\Sigma,Q,q_0,\delta,B).
$$

| Component | Meaning in the construction |
|---|---|
| Σ | Letters describe the propositions true at the currently inspected system state. A symbolic description does not enumerate every valuation. |
| Q | The finite formula obligations, or an indexed presentation related to them. |
| q₀ | The initial obligation representing the input formula after the specified normalization. |
| δ | A positive Boolean combination of requirements to be covered by child configurations. |
| B | The Büchi accepting states, used to distinguish legitimate persistence from infinite postponement. |

“Positive Boolean” means that transition expressions use conjunction, disjunction and constants, without Boolean negation on their atoms. A state name representing ¬ψ is still a positive atom when used as a destination. The polarity is part of the obligation's meaning.

### Three kinds of transition atom

| Atom | Requirement |
|---|---|
| (ψ, ε) | Check ψ at the **same** CGS state. |
| (ψ, □, A) | Choose an A-move and cover all compatible opponent outcomes with ψ. |
| (ψ, ◇, Ā) | Cover each A-move by a suitable responding Ā-move, with ψ at the resulting state. |

The last row writes the complementary coalition because it is the dual used for a negated A-modality. For an arbitrary coalition in a diamond atom, read its own definition rather than treating the table as a new quantifier convention.

The atom markers □ and ◇ denote strategic transition forms here, **not** the ATL temporal operators G and F. The silent marker ε is not a hidden action of the system and does not advance CGS time.

### A run is a tree of obligations

At a run node labelled (q,x), choose a set of atoms satisfying δ(q,label(x)) and supply children covering their requirements. Conjunction requires both obligations; disjunction permits a justified alternative. Strategic coverage preserves the quantifier patterns above.

A model is accepted when **there exists a valid run tree whose every infinite branch satisfies Büchi**. This combines existence of a suitable run with universal requirements inside that run. A favourable single branch is insufficient. Finite leaves must also satisfy the local run rules; the absence of an infinite branch does not excuse an invalid leaf.

**Formal objects:** strategic atoms and run/acceptance definitions in [ACG.lean](../Lean/ACG.lean); `deltaSpec` and `buchiSpec` in [ATLCompilation.lean](../Lean/ATLCompilation.lean).

## 5. The local transition rules

Let g = ⟨⟨A⟩⟩Gψ and h = ⟨⟨A⟩⟩(ψ₁ U ψ₂). Write ~ψ for the normalized negation of ψ.

| Formula obligation | What its transition asks for |
|---|---|
| True / false | Immediate success / impossibility of a valid local continuation. |
| p / ¬p | Test the current label for truth / falsity of p. |
| ψ₁ ∧ ψ₂ | Open both same-state checks. |
| ψ₁ ∨ ψ₂ | Open a suitable same-state alternative. |
| ⟨⟨A⟩⟩Xψ | Enforce ψ at the next state through the box atom for A. |
| ¬⟨⟨A⟩⟩Xψ | Use the dual response pattern with ~ψ and the complementary coalition. |
| g | Check ψ now **and** continue g after an A-move. |
| ¬g | Check ~ψ now **or** continue ¬g through the dual response pattern. |
| h | Check ψ₂ now **or** check ψ₁ now and continue h after an A-move. |
| ¬h | Check ~ψ₂ now **and** either check ~ψ₁ now or continue ¬h through the dual response pattern. |

These are local obligations, not complete semantic proofs. In particular, referring to a child labelled ψ does not assume that ψ is true: that child's sub-run must justify it.

### Following the running example

For h = ⟨⟨A⟩⟩(safe U done),

$$
\delta(h,\sigma)=
(\mathrm{done},\varepsilon)\ \lor\
\bigl((\mathrm{safe},\varepsilon)\land(h,\Box,A)\bigr).
$$

The two alternatives are “justify done now” and “justify safe now, then continue the same obligation at all required next states.” The transition has bounded local size because it refers to h rather than copying the entire formula again.

Consider an illustrative one-agent model. At a state `waiting`, `safe` is true and `done` is false. `wait` loops at `waiting`; `finish` reaches an absorbing `finished` state where `done` is true. The coalition controls that agent. Choosing `finish` gives a satisfying strategy. At the root of a corresponding run, the automaton checks `safe` silently and continues h to `finished`; there it opens the `done` check.

This illustration is derived from the definitions. It is **not an additional Lean regression or benchmark executed for this guide**. It also sets up the crucial question: why is the run that keeps choosing `wait` not a valid witness of h?

**Formal rules:** `deltaSpec` in [ATLCompilation.lean](../Lean/ATLCompilation.lean); executable local schemas in [ATLExecutable.lean](../Lean/ATLExecutable.lean). For the negated strategic cases, retain the order of choices explained in [section 2](#2-the-model-strategies-and-the-order-of-choices).

## 6. Why Büchi is needed

### Local recursion does not guarantee eventual fulfilment

At the `waiting` state, the `safe` check succeeds. Without a global acceptance requirement, one could keep selecting the continuation of h while `done` remains false forever. Local consistency alone cannot exclude this: an equation of the form x = false ∨ x permits x = true even when the intended eventuality is false.

Until must eventually discharge its right operand on each relevant outcome. Globally, by contrast, may continue forever while maintaining its invariant. These two kinds of recursion require different acceptance behaviour.

### The condition on infinite branches

For an infinite sequence of automaton states q₀,q₁,…, Büchi requires infinitely many visits to B:

$$
\forall n\in\mathbb N\;\exists m\geq n:\ q_m\in B.
$$

For an alternating run this is required on **every infinite branch** of the chosen valid run tree. An accepting state need not be terminal. Visiting B once is not enough; rejecting one possible run does not mean that no accepting run exists.

In this construction, B contains positive globally states and negative until states:

$$
B=\{q\in Q:q=\langle\langle A\rangle\rangle G\psi
\text{ or }q=\neg\langle\langle A\rangle\rangle(\psi_1 U\psi_2)\}.
$$

### The four temporal cases

| Obligation | Is indefinite self-continuation potentially legitimate? | In B? |
|---|---|---|
| Positive globally g | Yes, provided the required invariant and successor obligations continue to hold. | Yes |
| Positive until h | No: indefinitely postponing ψ₂ cannot witness strong until. | No |
| Negative globally ¬g | No: the demanded eventual failure cannot be postponed forever. | No |
| Negative until ¬h | Yes: a persistent refutation can be legitimate if all its local obligations hold. | Yes |

The table does **not** claim that a mark alone proves a formula. The transition rules and the run's strategic coverage remain mandatory. In fixed-point terminology, positive until and negative globally carry least-fixed-point/progress obligations; positive globally and negative until allow greatest-fixed-point persistence. The temporal correctness lemmas connect these obligations to strategy semantics.

For the run that continually chooses `wait`, there is an infinite h-continuation with no visit to B. That run is rejected, even though every separate `safe` test succeeds. In the `finish` run, the h obligation is eventually discharged by a justified `done` check. A formula may therefore be accepted even though its initial automaton state is not in B.

### Why this small accepting set suffices here

The written argument first prunes accepting runs to **supported runs**: only atoms occurring in a transition are retained, together with their coverage witnesses. It then shows that silent edges strictly decrease a formula measure; every other edge also decreases it except a temporal self-continuation. An infinite supported branch eventually stays with one temporal obligation. Its Büchi status is therefore exactly the persistent-versus-progress distinction above.

This is a property of these transition rules, not of arbitrary ACGs. The formal correctness development establishes the required temporal cases through the lemmas indexed in Section 8.

**Formal acceptance:** `buchiSpec` and the temporal correctness lemmas in [ATLCompilation.lean](../Lean/ATLCompilation.lean); [case index](#8-why-the-translation-is-correct).

## 7. What the construction has achieved so far

We now have a finite automaton with well-defined references, local strategic obligations, and a condition distinguishing allowed infinite continuation from unfulfilled promises. None of these facts alone proves the main theorem.

| Intermediate fact | Why it is needed | What it does not establish by itself |
|---|---|---|
| Normalization preserves meaning | The compiler may use its controlled syntax. | Correctness of the emitted automaton. |
| Closure contains transition targets | Every requested obligation has a state. | Truth of those obligations. |
| Local rules have correct coverage | Boolean checks and strategic quantifiers are represented correctly. | Eventual fulfilment of temporal obligations. |
| Acceptance handles continuation | Infinite postponement is not accepted where progress is required. | The two global semantic implications without their strategy arguments. |
| Index/label correspondences preserve runs | The executable records represent the mathematical automaton. | Runtime merely from the number of records. |

This is why the repository contains distinct families of lemmas rather than one assertion that a transition table “looks right.”

## 8. Why the translation is correct

### Soundness: acceptance implies satisfaction

Starting from an accepting run, recover the meaning of its initial obligation. The Boolean cases follow the chosen support and its child checks. Next uses strategic coverage. Globally needs an invariant valid along all appropriate outcomes. Until needs progress as well: infinite continuation of its unfulfilled obligation cannot survive the acceptance test.

The negative temporal cases require the corresponding dual/progress reasoning. One cannot infer them by replacing a coalition name and leaving the acceptance argument untouched.

### Completeness: satisfaction implies acceptance

Starting from the formula's truth, build a run whose children meet the local requirements. A witnessing strategy must account for **all** the relevant opposing choices. The construction then combines sub-runs and continuation witnesses so that every infinite branch meets the acceptance condition. Choosing one successful outcome would not suffice.

These are descriptions of proof directions, not executable procedures that enumerate all strategies. The finite model checker later computes winning regions; it does not search a list of all history-dependent strategies.

### Where to follow the Lean proof

The case proofs and assembly are in [ATLCompilation.lean](../Lean/ATLCompilation.lean).

| Proof stage | Declarations to look for |
|---|---|
| Meaning of normalization and normalized negation | `normalize_correct`, `negate_correct` |
| Boolean and next cases | `finite_truth_acceptance`, `finite_lit_acceptance`, `finite_conj_acceptance`, `finite_disj_acceptance`, `finite_next_correct_step` |
| Positive globally | [`finite_globally_sound`](../Lean/ATLCompilation.lean#L1942), [`finite_globally_complete`](../Lean/ATLCompilation.lean#L2193) |
| Positive until | [`finite_until_sound`](../Lean/ATLCompilation.lean#L1459), [`finite_until_complete`](../Lean/ATLCompilation.lean#L1814) |
| Negative globally | [`finite_neg_globally_sound`](../Lean/ATLCompilation.lean#L2312), [`finite_neg_globally_complete`](../Lean/ATLCompilation.lean#L2458) |
| Negative until | [`finite_neg_until_sound`](../Lean/ATLCompilation.lean#L2570), [`finite_neg_until_complete`](../Lean/ATLCompilation.lean#L2981) |
| Assemble the normalized-form cases | [`finite_correct`](../Lean/ATLCompilation.lean#L3223) |
| Return to arbitrary ATL input | [`compile_correct`](../Lean/ATLCompilation.lean#L3285), using normalization correctness |
| Relate runs to the acceptance-game formulation | `compile_history_correct`, `compile_positional_correct`, `compile_accepts_iff` |

Follow a selected case rather than reading thousands of lines in file order. An exact [results inventory](RESULTS.md) and [module map](PROJECT_MAP.md) provide the technical continuation of this conceptual route.


## 9. The formal statement and its scope

One existing statement, in namespace `ATLCompilation`, is:

```lean
theorem compile_accepts_iff {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) :
    AcceptsCGS C (compile f).automaton ↔ models C C.s0 f
```

`P`, `Agt` and `S` are the types of proposition names, agents and system states. The quantifiers range over formulas and compatible CGSs, not over an example chosen in advance. `(compile f).automaton` is the constructed automaton; `↔` states both implications. See [the declaration](../Lean/ATLCompilation.lean#L3362).

`CGS.InThesisScope` is `Finite P ∧ Finite Agt ∧ Nonempty Agt`. [CGS.lean](../Lean/CGS.lean) also supplies an initial state, positive finite local move counts and a total deterministic transition on legal joint profiles. The theorem **does not require S to be finite**. The run-based contract `Correct`, proved by [`compile_correct`](../Lean/ATLCompilation.lean#L3285), additionally makes the quantification over arbitrary starting states explicit.

The finite automaton does not make the input CGS finite. Local move sizes may vary across system states; do not silently impose one global action bound merely because each local set is finite. State-history strategies are not replaced by observation-history strategies.

## 10. From formula labels to executable indices

Readable mathematical labels are not automatically an efficient data representation. The project relates three presentations:

| Presentation | Role and connection |
|---|---|
| `finiteAutomaton` over candidate indices | The main run-based proof uses finite indices with associated formula labels. |
| `formulaAutomaton` over closure labels | `formula_indexed_run_iff` and `formula_compile_run_correct` connect this presentation to the indexed one. |
| Occurrence-based executable `Program` | `compiled_closure_run_iff` and `compiled_run_correct` in `ATLExecutable` provide the run correspondences for allocated references. |

Repeated occurrences need not share one identifier. Lifting and projecting runs requires a proof; equality of state counts would not suffice.

The genuinely executable input supplies coalition codes of type `Agt → Bool`. `boolean_input_run_correct` proves the correspondence with the decoded ATL formula. A logical specialization also uses `encodeCoal` for mathematical coalitions of type `Agt → Prop`; that bridge is noncomputable and is not an algorithm for deciding arbitrary propositions.

The symbolic-table interface proves output-size and abstract construction-cost bounds. The whole finite decision function uses a related `Program` interface and charges local transition preparation later. The two complete compiler budgets must not be added to the same execution. [RESULTS.md](RESULTS.md) identifies these interfaces separately.

**Formal implementation:** [ATLExecutable.lean](../Lean/ATLExecutable.lean).

## 11. The finite acceptance game as an application

Model checking asks whether C, s₀ satisfies the supplied formula. For an
explicitly enumerated finite CGS, compilation turns this into an acceptance
question, decided through a game between Accept and Reject. The vertex classes
expose the choices implicit in a run:

| Stage | What the game makes explicit |
|---|---|
| Configuration | Which automaton obligation is being checked at which system state. |
| Support | Accept chooses a satisfying collection of transition atoms. |
| Atom challenge | Reject selects an obligation from that support to challenge. |
| Move and response | Ownership and successor choices implement the box or dual strategic quantifier pattern. |
| Silent step and sinks | A silent check keeps the same CGS state; winning/losing sinks make the finite arena total. |

A run covers all required branches; a play follows one challenge. A winning strategy must withstand **every** legal challenge, which is why the game formulation captures run acceptance rather than just one favourable branch. The automaton's accepting states and the game's accepting vertices are different objects related by the construction.

The written reduced arena retains detailed origin labels. The Lean executable arena has a separate expanded enumeration and proved correspondences; their vertex counts, storage and costs are not assumed identical.

`ACGFiniteInputDecision.decideInputTimed` builds the finite arena, packages owners and the Büchi mask, finds the actual initial index and runs the verified reference solver. It returns `Bool × Nat`: answer and operation counter. Correctness requires complete duplicate-free finite listings and compatible Boolean labels. The counter uses explicit abstract prices and does not certify physical runtime or the independent Python program.

The general Büchi solver is one verified way of solving the game, not part of the definition of the main ATL-to-ACG equivalence. This release does not claim an optimized O(NT) complete route.

The proof obligations therefore connect the same answer across three changes
of representation: ATL truth to ACG acceptance, acceptance to the winning region
of the constructed finite game, and that winning region to the solver's Boolean.
Counting the vertices is a separate statement from bounding their construction.
The [size and cost evidence](RESULTS.md#size-and-cost-evidence) distinguishes
those claims and identifies the bound for the complete execution.

**Formal entry:** [ACGFiniteInputDecision.lean](../Lean/ACGFiniteInputDecision.lean); [results and cost limits](RESULTS.md).

## 12. How to know what has actually been checked

There are two different uses of “compilation.” **ATL-to-ACG compilation constructs the automaton. A Lean build checks source definitions and proof terms.** Neither should be mistaken for sampling some models and finding matching answers.

The [reproduction guide](VERIFY.md) gives commands for building the central compiler route and inspecting the actual theorem signatures and transitive axiom dependencies. The checking helper requires the selected reports and rejects `sorryAx`, project-specific axioms and native-evaluation axioms. Allowed logical foundations remain explicit. It does not replace Lean's kernel.

The reader must still examine whether `models`, the run semantics, the construction and the hypotheses express the intended mathematics. A theorem name, a diagram or a green badge is not enough by itself. The source definitions, proof terms, representation correspondences and reproducible dependency reports are the evidence.

A useful reading order is **this tour → the exact formal statement → the relevant proof family**. Use [Lean/Verification/Compilation.lean](../Lean/Verification/Compilation.lean) to start checking the primary contribution; the solver and cost extension can follow later.
