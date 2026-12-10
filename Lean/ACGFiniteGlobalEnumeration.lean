import ACGFiniteGlobalCostPrimitives

/-!
Global native vertex enumeration, with the previous canonical order preserved.
The program-state and atom lists are each constructed ONCE in prepareVerticesTimed.
The same computed lists feed all vertex families; the atom list is returned for
reuse by subsequent row preparation. Final vertex deduplication really executes.

INPUT CONTRACT: Program is already compiled; Listing supplies the state and
coalition lists and an external function for coalition-move lists. moveQuery
is the ASSIGNED ABSTRACT price of one call to that function; flipQuery prices
one coalition-complement query. These numbers are not derived bounds for an
arbitrary machine implementation of E.moves. Generating/parsing Listing itself
is outside the contract. All list traversals of the returned moves are charged.
No theorem assumes that an arbitrary move generator has constant runtime.

Fixed-size tags share their payloads. Vertex equality uses the separate abstract
price vertexEq. No bit complexity, backend allocation, GC or stack bound is claimed.
This constructor is additional; original arena/solver definitions are unchanged.
-/
namespace ACGFiniteGlobalEnumeration

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteListCost ACGFinitePreparationPrimitives ACGFiniteGlobalCostPrimitives
open ACGFiniteProgramSupportCost ACGFiniteAtomPreparationCost

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

structure AccessPrices where
  moveQuery : Nat
  flipQuery : Nat
  vertexEq : Nat

/-- Construct the support-vertex block of one program/CGS state pair. -/
def supportLeafTimed (prep : ACGFiniteProgramSupportCost.Prices)
    (letter : S → P → Bool) (s : S) (q : ProgramState p) : List (Vertex C p) × Nat :=
  let h := programSupportTimed prep p q (letter s)
  let vs := mapTimed 1 (fun H => Vertex.support (s, H)) h.1
  (vs.1, h.2 + vs.2 + 1)

@[simp] theorem supportLeafTimed_value (prep : ACGFiniteProgramSupportCost.Prices)
    (letter : S → P → Bool) (s : S) (q : ProgramState p) :
    (supportLeafTimed C p prep letter s q).1 =
      (programSupportList p q (letter s)).map (fun H => Vertex.support (s, H)) := by
  simp [supportLeafTimed]

def supportStateTimed (prep : ACGFiniteProgramSupportCost.Prices)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) :
    List (Vertex C p) × Nat :=
  flatMapTimed (supportLeafTimed C p prep letter s) qs

def supportFamilyTimed (prep : ACGFiniteProgramSupportCost.Prices)
    (E : Listing C) (letter : S → P → Bool) (qs : List (ProgramState p)) :
    List (Vertex C p) × Nat :=
  flatMapTimed (supportStateTimed C p prep letter qs) E.states

/-- Both polarities have the same safe access budget. In the box case the
unused complement price is an overcharge, not a hidden computation. -/
def choiceLeafTimed (a : AccessPrices) (E : Listing C) (dual : Bool)
    (s : S) (q : ProgramState p) (A : CoalitionCode Agt) : List (Vertex C p) × Nat :=
  if dual then
    let ms := E.moves (flipCoal A) s
    let vs := mapTimed 1 (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ms
    (vs.1, vs.2 + a.moveQuery + a.flipQuery + 1)
  else
    let ms := E.moves A s
    let vs := mapTimed 1 (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ms
    (vs.1, vs.2 + a.moveQuery + a.flipQuery + 1)

def choiceProgramTimed (a : AccessPrices) (E : Listing C) (dual : Bool)
    (s : S) (q : ProgramState p) : List (Vertex C p) × Nat :=
  flatMapTimed (choiceLeafTimed C p a E dual s q) E.coalitions

def choiceStateTimed (a : AccessPrices) (E : Listing C) (dual : Bool)
    (qs : List (ProgramState p)) (s : S) : List (Vertex C p) × Nat :=
  flatMapTimed (choiceProgramTimed C p a E dual s) qs

def choiceFamilyTimed (a : AccessPrices) (E : Listing C) (dual : Bool)
    (qs : List (ProgramState p)) : List (Vertex C p) × Nat :=
  flatMapTimed (choiceStateTimed C p a E dual qs) E.states

/-- Raw vertex families: only caches, not completed families, are inputs. -/
def rawFamiliesTimed (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (E : Listing C) (letter : S → P → Bool)
    (qs : List (ProgramState p)) (atoms : List (ACGFiniteEnumeration.ExecAtom p)) :
    List (Vertex C p) × Nat :=
  let st := gridTimed E.states qs (fun s q => Vertex.state (q, s))
  let su := supportFamilyTimed C p prep E letter qs
  let av := gridTimed E.states atoms (fun s x => Vertex.atom (s, x))
  let bx := choiceFamilyTimed C p a E false qs
  let di := choiceFamilyTimed C p a E true qs
  let all := flattenTimed [st.1, su.1, av.1, bx.1, di.1, [.top, .bot]]
  (all.1, st.2 + su.2 + av.2 + bx.2 + di.2 + all.2 + 7)

@[simp] theorem rawFamiliesTimed_value (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) :
    (rawFamiliesTimed C p prep a E letter (programStateList p) (atomCodeList C p E)).1 =
      rawVertexList C p E letter := by
  simp [rawFamiliesTimed, supportFamilyTimed, supportStateTimed,
    choiceFamilyTimed, choiceStateTimed, choiceProgramTimed, choiceLeafTimed,
    rawVertexList, stateVertexList, supportVertexList, atomVertexList,
    boxVertexList, diaVertexList, List.append_assoc]

/-- Construct atoms from the SAME already generated program-state list. -/
def atomsFromStatesTimed (E : Listing C) (qs : List (ProgramState p)) :
    List (ACGFiniteEnumeration.ExecAtom p) × Nat :=
  flatMapTimed (atomBlockTimed p E.coalitions) qs

@[simp] theorem atomsFromStatesTimed_value (E : Listing C) :
    (atomsFromStatesTimed C p E (programStateList p)).1 = atomCodeList C p E := by
  simp [atomsFromStatesTimed, atomCodeList]

/-- The atom cache is retained, so row preparation need not regenerate it. -/
structure PreparedVertices where
  atoms : List (ACGFiniteEnumeration.ExecAtom p)
  vertices : List (Vertex C p)

/-- All families use the computed caches; deduplication consumes the computed
raw list. This is not a wrapper assigning a cost to an uninstrumented vertexList. -/
def prepareVerticesTimed (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (E : Listing C) (letter : S → P → Bool) : PreparedVertices C p × Nat :=
  let qs := programStatesTimed p
  let atoms := atomsFromStatesTimed C p E qs.1
  let raw := rawFamiliesTimed C p prep a E letter qs.1 atoms.1
  let vs := dedupTimed a.vertexEq raw.1
  (⟨atoms.1, vs.1⟩, qs.2 + atoms.2 + raw.2 + vs.2 + 3)

@[simp] theorem prepareVerticesTimed_atoms (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) :
    (prepareVerticesTimed C p prep a E letter).1.atoms = atomCodeList C p E := by
  simp [prepareVerticesTimed]

@[simp] theorem prepareVerticesTimed_vertices (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) :
    (prepareVerticesTimed C p prep a E letter).1.vertices = vertexList C p E letter := by
  simp [prepareVerticesTimed, vertexList]

theorem prepareVerticesTimed_nodup (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) :
    (prepareVerticesTimed C p prep a E letter).1.vertices.Nodup := by
  rw [prepareVerticesTimed_vertices]
  exact vertexList_nodup C p E letter

#print axioms supportLeafTimed_value
#print axioms rawFamiliesTimed_value
#print axioms atomsFromStatesTimed_value
#print axioms prepareVerticesTimed_atoms
#print axioms prepareVerticesTimed_vertices
#print axioms prepareVerticesTimed_nodup

end ACGFiniteGlobalEnumeration
