import ACGFiniteArenaRoundtrip

/-!
State/model pruning for the executable ACG × CGS arena.

At semantic state positions the acceptance game may choose an arbitrary
Prop-valued model `L` satisfying the positive transition.  The executable arena
keeps only exact minimal supports.  This module isolates the local pruning fact:
every satisfying semantic model contains the decoding of one executable minimal
support.

This is a local semantic statement.  It does not by itself transport an entire
Büchi winning strategy.
-/
namespace ACGFiniteStatePruning

open ATLExecutable ACGExecutableTransition
open ACGFiniteArena

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Any semantic satisfying model at a compiled state contains one exact
executable minimal support, provided the Boolean letter represents the CGS
labelling exactly. -/
theorem satisfying_model_has_executable_support
    (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (q : Q p) (s : S)
    (L : StrategicAtom (Q p) Agt → Prop)
    (hL : evalPosBool L
      ((programACG decodeCoal flipCoal p).delta q (C.labeling s))) :
    ∃ H ∈ programSupports flipCoal p q (letter s),
      ∀ a ∈ H, L (Atom.decode decodeCoal a) := by
  have hlabel : (fun a => letter s a = true) = C.labeling s := by
    funext a
    exact propext (hletter s a)
  rw [← hlabel] at hL
  exact (programSupports_coverage decodeCoal flipCoal p q (letter s) L).1 hL

#print axioms satisfying_model_has_executable_support

end ACGFiniteStatePruning
