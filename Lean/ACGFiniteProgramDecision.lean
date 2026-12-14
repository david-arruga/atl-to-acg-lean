import ACGFinitePackedArena

/-!
# Deciding acceptance of a compiled program

Arena packing and initial lookup share the generated vertex list. The solver computes the
winning mask, whose initial bit determines the answer.
-/
namespace ACGFiniteProgramDecision

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteInitialIndex ACGFinitePipeline ACGFiniteDirectAdjacency
open ACGFiniteDirectSolver ACGFiniteGlobalRowsCost ACGFiniteGlobalEnumeration
open ACGFinitePackedArena ACGFiniteDirectIndexCost
open BuchiSolver.Worklist BuchiSolver.Indexed

/-- The initial position belongs to the computed package's own dimension. -/
structure PointedInput (n : Nat) where
  input : SolverInput n
  initial : Fin n

/-- Only data already computed by the caller are placed in this record. -/
def attachInitial (d : Sigma SolverInput) (j : Nat) (h : j < d.1) :
    Sigma PointedInput :=
  ⟨d.1, ⟨d.2, ⟨j, h⟩⟩⟩

theorem attachInitial_eq (d : Sigma SolverInput) (j : Nat) (h : j < d.1)
    {n : Nat} (s : SolverInput n) (i : Fin n)
    (hd : d = ⟨n, s⟩) (hj : j = i.val) :
    attachInitial d j h = ⟨n, ⟨s, i⟩⟩ := by
  subst d
  subst j
  rfl

/-- Solve the game and read the winning mask at the certified initial index. -/
def solveInitialTimed (d : Sigma PointedInput) : Bool × Nat :=
  let r := Cost.solveMaskTimed d.2.input.arena d.2.input.buchi
  (r.1[d.2.initial.val], r.2 + 1)

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Packing and initial lookup use the same vertex list, with its canonical order certified
by the caller. -/
def pointKnownTimed (k : Nat) (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter) :
    (Sigma PointedInput) × Nat :=
  let d := packKnownTimed C p E letter vs rows hv hr
  let j := ListIndex.idxOfTimed k (initialVertex C p) vs
  have hj : j.1 = (initialIndex C p E letter).val := by
    dsimp [j]
    rw [ListIndex.idxOfTimed_value, hv]
    rfl
  have hn : d.1.1 = ArenaSize C p E letter :=
    congrArg (fun x : Sigma SolverInput => x.1)
      (packKnownTimed_value C p E letter vs rows hv hr)
  have hb : j.1 < d.1.1 := by
    rw [hj, hn]
    exact (initialIndex C p E letter).isLt
  (attachInitial d.1 j.1 hb, d.2 + j.2 + 4)

theorem pointKnownTimed_value (k : Nat) (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter) :
    (pointKnownTimed C p k E letter vs rows hv hr).1 =
      ⟨ArenaSize C p E letter,
        ⟨⟨directAdjacency C p E letter, buchiVector C p E letter⟩,
          initialIndex C p E letter⟩⟩ := by
  unfold pointKnownTimed
  apply attachInitial_eq
  · exact packKnownTimed_value C p E letter vs rows hv hr
  · rw [ListIndex.idxOfTimed_value, hv]
    rfl

theorem pointKnownTimed_bound (k : Nat) (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter) :
    (pointKnownTimed C p k E letter vs rows hv hr).2 ≤
      (16 + (32 + 4 * p.store.next) * ArenaSize C p E letter +
        3 * AdjacencyCost.edgeCount (adjacency C p E letter)) +
      (1 + (k + 3) * ArenaSize C p E letter) + 4 := by
  have hd := packKnownTimed_bound C p E letter vs rows hv hr
  have hj := ListIndex.idxOfTimed_bound k (initialVertex C p) vs
  have hl : vs.length = ArenaSize C p E letter := congrArg List.length hv
  rw [hl] at hj
  exact Nat.add_le_add_right (Nat.add_le_add hd hj) 4

/-- Global preparation happens once; the original list is not lost before the
initial search. The returned package includes the computed initial Fin index. -/
def preparePointedTimed (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : (Sigma PointedInput) × Nat :=
  let g := prepareIndexedRowsTimed C p k prep a row E letter
  let d := pointKnownTimed C p k E letter g.1.vertices g.1.rows
    (prepareIndexedRowsTimed_vertices C p k prep a row E letter)
    (prepareIndexedRowsTimed_rows C p k prep a row E letter)
  (d.1, g.2 + d.2 + 1)

@[simp] theorem preparePointedTimed_value (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (preparePointedTimed C p k prep a row E letter).1 =
      ⟨ArenaSize C p E letter,
        ⟨⟨directAdjacency C p E letter, buchiVector C p E letter⟩,
          initialIndex C p E letter⟩⟩ := by
  exact pointKnownTimed_value C p k E letter
    (prepareIndexedRowsTimed C p k prep a row E letter).1.vertices
    (prepareIndexedRowsTimed C p k prep a row E letter).1.rows
    (prepareIndexedRowsTimed_vertices C p k prep a row E letter)
    (prepareIndexedRowsTimed_rows C p k prep a row E letter)

/-- Add the initial lookup and attachment costs to the arena budget. The specification refers
to the same arena construction. -/
def pointedBudget (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : Nat :=
  arenaBudget C p k prep a row E letter + (1 + (k + 3) * ArenaSize C p E letter) + 4

theorem preparePointedTimed_bound (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (preparePointedTimed C p k prep a row E letter).2 ≤
      pointedBudget C p k prep a row E letter := by
  have hg := prepareIndexedRowsTimed_bound C p k prep a row E letter
  have hd := pointKnownTimed_bound C p k E letter
    (prepareIndexedRowsTimed C p k prep a row E letter).1.vertices
    (prepareIndexedRowsTimed C p k prep a row E letter).1.rows
    (prepareIndexedRowsTimed_vertices C p k prep a row E letter)
    (prepareIndexedRowsTimed_rows C p k prep a row E letter)
  simp only [preparePointedTimed, pointedBudget, arenaBudget]
  omega

/-- Program-to-decision execution. No reference construction is used in its
body: the solver reads the input and index produced by preparePointedTimed. -/
def runProgramTimed (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : Bool × Nat :=
  let d := preparePointedTimed C p k prep a row E letter
  let s := solveInitialTimed d.1
  (s.1, d.2 + s.2 + 1)

@[simp] theorem runProgramTimed_value (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (runProgramTimed C p k prep a row E letter).1 =
      (solveMask (directAdjacency C p E letter) (buchiVector C p E letter))[
        (initialIndex C p E letter).val] := by
  change (solveInitialTimed (preparePointedTimed C p k prep a row E letter).1).1 = _
  rw [preparePointedTimed_value C p k prep a row E letter]
  simp only [solveInitialTimed, Cost.solveMaskTimed_value]

theorem solveInitialTimed_canonical_bound (E : Listing C) (letter : S → P → Bool) :
    (solveInitialTimed ⟨ArenaSize C p E letter,
      ⟨⟨directAdjacency C p E letter, buchiVector C p E letter⟩,
        initialIndex C p E letter⟩⟩).2 ≤
      600 * (ArenaSize C p E letter *
        AdjacencyCost.edgeCount (adjacency C p E letter)) + 1 := by
  have h := Cost.solveMaskTimed_nm (directAdjacency C p E letter)
    (buchiVector C p E letter) (ACGFiniteSolverPipelineCost.arenaSize_pos C p E letter)
  simpa only [solveInitialTimed, direct_edgeCount_eq] using Nat.add_le_add_right h 1

def programDecisionBudget (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : Nat :=
  pointedBudget C p k prep a row E letter +
    600 * (ArenaSize C p E letter * AdjacencyCost.edgeCount (adjacency C p E letter)) + 2

theorem runProgramTimed_bound (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (runProgramTimed C p k prep a row E letter).2 ≤
      programDecisionBudget C p k prep a row E letter := by
  have hd := preparePointedTimed_bound C p k prep a row E letter
  have hs := solveInitialTimed_canonical_bound C p E letter
  simp only [runProgramTimed, preparePointedTimed_value, programDecisionBudget]
  omega

/-- The decision bit is true exactly when the program automaton accepts the game structure. -/
theorem runProgramTimed_iff_accepts (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    (runProgramTimed C p k prep a row E letter).1 = true ↔
      AcceptsCGS C (programACG decodeCoal flipCoal p) := by
  rw [runProgramTimed_value, direct_solveMask_bit_eq]
  exact solveMask_initialIndex_iff_accepts C p E letter hletter

/-- Logical specialization via the noncomputable coalition encoder. The executable interface
takes a concrete program. -/
theorem atl_program_decision_certificate (f : ATLForm P Agt) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    ((runProgramTimed C (encodedProgram f) k prep a row E letter).1 = true ↔
      models C C.s0 f) ∧
    (runProgramTimed C (encodedProgram f) k prep a row E letter).2 ≤
      programDecisionBudget C (encodedProgram f) k prep a row E letter := by
  constructor
  · rw [runProgramTimed_value]
    exact direct_atl_solveMask_iff_models C f E letter hletter
  · exact runProgramTimed_bound C (encodedProgram f) k prep a row E letter

#print axioms attachInitial_eq
#print axioms pointKnownTimed_value
#print axioms pointKnownTimed_bound
#print axioms preparePointedTimed_value
#print axioms preparePointedTimed_bound
#print axioms runProgramTimed_value
#print axioms solveInitialTimed_canonical_bound
#print axioms runProgramTimed_bound
#print axioms runProgramTimed_iff_accepts
#print axioms atl_program_decision_certificate

end ACGFiniteProgramDecision
