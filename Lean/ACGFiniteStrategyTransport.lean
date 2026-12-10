import ACGFiniteStatePruning

/-!
Infrastructure for transporting winning strategies between the solver-facing
finite arena and the full semantic ACG acceptance game.

The transport keeps one `VertexIndex` as explicit memory while following a
semantic play. Local edge round-trip and state-support pruning are converted
here into solver-indexed statements. Whole-game winning preservation is proved
in subsequent sub-blocks; it is not assumed by these bridge lemmas.
-/
namespace ACGFiniteStrategyTransport

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteArenaRoundtrip ACGFiniteStatePruning
open ACGExecutableTransition

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Every vertex occurring in the concrete duplicate-free list has an actual
solver index whose decoding is exactly that vertex. -/
theorem exists_index_of_mem
    (E : Listing C) (letter : S → P → Bool)
    {v : Vertex C p} (hv : v ∈ vertexList C p E letter) :
    ∃ i : VertexIndex C p E letter, vertexAt C p E letter i = v := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  exact ⟨i, hi⟩

/-- In particular every automaton/CGS state vertex has a solver index. -/
theorem state_index_exists
    (E : Listing C) (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    ∃ i : VertexIndex C p E letter,
      vertexAt C p E letter i = Vertex.state (q, s) := by
  exact exists_index_of_mem C p E letter
    (state_mem_vertexList C p E letter q s)

/-- Every executable support selected by `programSupports` has a solver index. -/
theorem support_index_exists
    (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S)
    (H : Finset (ACGFiniteArena.ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    ∃ i : VertexIndex C p E letter,
      vertexAt C p E letter i = Vertex.support (s, H) := by
  exact exists_index_of_mem C p E letter
    (support_mem_vertexList C p E letter q s H hH)

/-- The solver Büchi mask is exactly the semantic ACG Büchi predicate after
index decoding. -/
theorem indexed_buchi_semantic_iff
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter) ↔
      acgBuchiSet (programACG decodeCoal flipCoal p)
        (decodeVertex C p (vertexAt C p E letter i)) := by
  rw [BuchiSolver.Worklist.mem_maskSet]
  exact indexed_buchi_correct C p E letter i

/-- Away from state/model selection, every semantic successor of the decoded
indexed vertex has an actual finite successor index with exactly that semantic
decoding. -/
theorem indexed_successor_complete_nonstate
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter}
    (hstate : ∀ q s, vertexAt C p E letter i ≠ Vertex.state (q, s))
    {z : ACGGamePos C (ProgramState p)}
    (hz : acgE C (programACG decodeCoal flipCoal p)
      (decodeVertex C p (vertexAt C p E letter i)) z) :
    ∃ j : VertexIndex C p E letter,
      (adjacency C p E letter).toArena.toArena.E i j ∧
      decodeVertex C p (vertexAt C p E letter j) = z := by
  obtain ⟨w, hw, hdecode⟩ :=
    successor_complete_nonstate C p letter hstate hz
  have hwList : w ∈ vertexList C p E letter :=
    successors_mem_vertexList C p E letter hw
  obtain ⟨j, hj⟩ := exists_index_of_mem C p E letter hwList
  refine ⟨j, ?_, ?_⟩
  · change j ∈ (adjacency C p E letter).toArena.succ i
    apply (mem_toArena_succ C p E letter i j).2
    rw [hj]
    exact hw
  · rw [hj]
    exact hdecode

/-- A semantic Reject-owned decoded index cannot be a state vertex, since state
vertices are Accept-owned in the existing ACG arena. -/
theorem indexed_reject_not_state
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter}
    (hrej : (acgArena C (programACG decodeCoal flipCoal p)).V_rej
      (decodeVertex C p (vertexAt C p E letter i))) :
    ∀ q s, vertexAt C p E letter i ≠ Vertex.state (q, s) := by
  intro q s hi
  rw [hi] at hrej
  simp [decodeVertex, acgArena] at hrej

/-- Hence every semantic move made from a Reject-owned decoded index can be
followed by an actual finite successor index. -/
theorem indexed_reject_successor_complete
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter}
    (hrej : (acgArena C (programACG decodeCoal flipCoal p)).V_rej
      (decodeVertex C p (vertexAt C p E letter i)))
    {z : ACGGamePos C (ProgramState p)}
    (hz : acgE C (programACG decodeCoal flipCoal p)
      (decodeVertex C p (vertexAt C p E letter i)) z) :
    ∃ j : VertexIndex C p E letter,
      (adjacency C p E letter).toArena.toArena.E i j ∧
      decodeVertex C p (vertexAt C p E letter j) = z := by
  exact indexed_successor_complete_nonstate C p E letter
    (indexed_reject_not_state C p E letter hrej) hz

/-- A legal finite Accept strategy move decodes to a legal semantic move. -/
theorem indexed_accept_move_sound
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (sigma : MemorylessStrategy (VertexIndex C p E letter))
    (hsigma : validMemorylessStrategy
      (adjacency C p E letter).toArena.toArena
      (adjacency C p E letter).toArena.toArena.V_acc sigma)
    {i : VertexIndex C p E letter}
    (hi : (adjacency C p E letter).toArena.toArena.V_acc i) :
    acgE C (programACG decodeCoal flipCoal p)
      (decodeVertex C p (vertexAt C p E letter i))
      (decodeVertex C p (vertexAt C p E letter (sigma i))) := by
  apply indexed_edge_sound C p E letter hletter
  exact hsigma i hi

/-- State pruning plus concrete enumeration: an arbitrary semantic satisfying
model yields an indexed executable support whose every atom is allowed by that
model. -/
theorem satisfying_model_has_support_index
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (q : ProgramState p) (s : S)
    (L : StrategicAtom (ProgramState p) Agt → Prop)
    (hL : evalPosBool L
      ((programACG decodeCoal flipCoal p).delta q (C.labeling s))) :
    ∃ (H : Finset (ACGFiniteArena.ExecAtom p))
      (i : VertexIndex C p E letter),
      vertexAt C p E letter i = Vertex.support (s, H) ∧
      H ∈ programSupports flipCoal p q (letter s) ∧
      ∀ a ∈ H, L (ACGExecutableTransition.Atom.decode decodeCoal a) := by
  obtain ⟨H, hH, hsub⟩ :=
    satisfying_model_has_executable_support C p letter hletter q s L hL
  obtain ⟨i, hi⟩ := support_index_exists C p E letter q s H hH
  exact ⟨H, i, hi, hH, hsub⟩

#print axioms exists_index_of_mem
#print axioms state_index_exists
#print axioms support_index_exists
#print axioms indexed_buchi_semantic_iff
#print axioms indexed_successor_complete_nonstate
#print axioms indexed_reject_not_state
#print axioms indexed_reject_successor_complete
#print axioms indexed_accept_move_sound
#print axioms satisfying_model_has_support_index

end ACGFiniteStrategyTransport
