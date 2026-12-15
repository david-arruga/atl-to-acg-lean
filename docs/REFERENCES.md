# Literature and formalization choices

[Home](../README.md) · [Reading guide](READING_GUIDE.md) · [Formal results](RESULTS.md) · [Proof map](PROJECT_MAP.md)

The four sources below locate the mathematical ideas used in this development.
Each entry points to the relevant part of the publication and the corresponding
Lean definitions or results. For citation of the software itself, see
[`CITATION.cff`](../CITATION.cff).

## ATL and concurrent games

Rajeev Alur, Thomas A. Henzinger and Orna Kupferman (2002).
[Alternating-Time Temporal Logic](https://doi.org/10.1145/585265.585270).
*Journal of the ACM* **49**(5), 672–713.
[Author's copy](https://www.cis.upenn.edu/~alur/Jacm02.pdf)

**Semantics.** Sections 2 and 3 introduce concurrent game structures and
the interpretation of ATL. In particular, Section 3.2 describes strategies over
histories. In Lean, [`CGS`](../Lean/CGS.lean#L21) supplies the simultaneous
moves and transition, [`Strategy`](../Lean/CGS.lean#L181) chooses a coalition
move after a nonempty history, and [`models`](../Lean/ATL.lean#L290) interprets
next, globally and strong until. For next, [`models_ax_iff_strategy`](../Lean/ATL.lean#L313)
relates the one-step definition to the strategy formulation.

**Scope and cost.** The paper considers finite game structures.
[`compile_accepts_iff`](../Lean/ATLCompilation.lean#L3208) permits infinitely
many states under [the stated scope](../Lean/CGS.lean#L30). The executable
decision procedure requires a finite listing. The paper's Theorem 5.2 gives an
O(mℓ) model-checking algorithm in the number of transitions and formula length.
Here the [complete operation bound](RESULTS.md#size-and-cost-evidence) concerns
a different algorithm that constructs an explicit acceptance game. The two
bounds answer different implementation questions.

## Moves and countermoves

Valentin Goranko and Govert van Drimmelen (2006).
[Complete axiomatization and decidability of Alternating-time temporal logic](https://doi.org/10.1016/j.tcs.2005.07.043).
*Theoretical Computer Science* **353**(1–3), 93–117.

**Definition 11 and Proposition 13.** A countermove associates a compatible
outcome with each move of the coalition. This allows the response to depend
on the move it answers. The [Lean representation](../Lean/CGS.lean#L185)
enforces compatibility, and [`goranko_van_drimmelen`](../Lean/CGS.lean#L198)
proves the one-step duality for a target predicate. See also the
[diamond coverage lemma](../Lean/ACG.lean#L71).

The paper studies axiomatic completeness. In this repository, *completeness*
of compilation means that ATL satisfaction implies acceptance of the compiled
automaton. The [main equivalence](../Lean/ATLCompilation.lean#L3208) states both
directions of that semantic correspondence.

## Automata over concurrent game structures

Sven Schewe and Bernd Finkbeiner (2006).
[Satisfiability and Finite Model Property for the Alternating-Time μ-Calculus](https://doi.org/10.1007/11874683_39).
*Computer Science Logic (CSL 2006)*, 591–605.
[Authors' publication page](https://finkbeiner.groups.cispa.de/publications/2006-satisfiability-and-finite-model-property-for-the-alternating-time--calculus/)

**Section 3.** The ACG framework uses positive Boolean combinations of
silent, universal and existential transition atoms. Compare the
[three constructors](../Lean/ACG.lean#L13) with their
[coverage conditions](../Lean/ACG.lean#L28). A box chooses one coalition move
and covers all replies. A diamond supplies a response for each opposing move.

The article treats the alternating-time μ-calculus and parity acceptance.
This development compiles [ATL formulas](../Lean/ATL.lean#L277) using
[the transition rules](../Lean/ATLCompilation.lean#L166) and
[a Büchi set](../Lean/ATLCompilation.lean#L183) marking positive globally
and negative until. The [proof](READING_GUIDE.md#8-why-the-translation-is-correct)
concerns acceptance on a supplied structure. Language nonemptiness and
satisfiability are outside its scope.

## Finite Büchi games

Krishnendu Chatterjee and Monika Henzinger (2012).
[An O(n²) Time Algorithm for Alternating Büchi Games](https://doi.org/10.1137/1.9781611973099.109).
*ACM–SIAM Symposium on Discrete Algorithms (SODA 2012)*, 1386–1399.
[Preprint](https://arxiv.org/abs/1109.5018)

**Section 3.1, Algorithm 1 of the preprint.** The relevant comparison is the
classical elimination algorithm reviewed there. Within the active game, compute
the attractor of the Büchi vertices for the accepting player. Take the complement of that set within the active game, compute
the opposing player’s attractor to this complement and remove that attractor. Repeat until the removal set is empty.

[`removalMask`](../Lean/BuchiSolverIndexed.lean#L52) implements the two attractor
computations. [`solveMask_regions`](../Lean/BuchiSolverIndexed.lean#L175)
relates the resulting mask to winning regions. The
[indexed counter bound](../Lean/BuchiSolverIndexedCost.lean#L198) depends on both
vertices and edge occurrences. The faster algorithm announced in the paper's
title is a separate construction.

## What to inspect in this development

The [results inventory](RESULTS.md) distinguishes three contributions to check
in the source. These are the equivalence for the ATL compiler, the correspondence
between mathematical automata and executable references, and a decision certificate
that bounds the counter for the very execution whose answer it proves correct.
The [verification guide](VERIFY.md) explains how to inspect those statements
and their axiom dependencies.
