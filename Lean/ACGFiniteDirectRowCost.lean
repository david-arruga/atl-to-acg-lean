import ACGFiniteListCost

/-!
Staged structural successor generation: ALL vertex constructors.

RowJob is the input boundary, not an oracle for a completed successor row.
It contains the selected local support/atom/move lists. runJobTimed then really
filters atoms, maps every move to an outcome, deduplicates response states,
constructs tagged vertices/sinks, and deduplicates the final vertex row.

jobOf describes how those inputs come from the existing arena. Its preparation
is NOT charged here: programSupportList, atomCodeList, obtaining Listing.moves,
and selecting the source vertex remain separate obligations. Prices give charges
for one support-membership, outcome (combineCodes + tau), state-equality, and
vertex-equality query. They are abstract operation prices, not derived runtime
bounds for these callbacks. No table-lookup, equality or transition is claimed
to have constant machine time. No original definition or semantic theorem changes.
-/
namespace ACGFiniteDirectRowCost

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteDirectSuccessors ACGFiniteListCost

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

structure Prices where
  supportTest : Nat
  outcome : Nat
  stateEq : Nat
  vertexEq : Nat

/-- Concrete local lists supplied BEFORE the timed stage. No completed response
states or final successor row are provided for either strategic-response case. -/
inductive RowJob where
  | state (s : S) (supports : List (Finset (ACGFiniteArena.ExecAtom p)))
  | support (s : S) (H : Finset (ACGFiniteArena.ExecAtom p))
      (atoms : List (ACGFiniteArena.ExecAtom p))
  | silent (s : S) (q : ProgramState p)
  | box (s : S) (q : ProgramState p) (A : CoalitionCode Agt)
      (moves : List (CoalitionMoveCode C A s))
  | diamond (s : S) (q : ProgramState p) (A : CoalitionCode Agt)
      (moves : List (CoalitionMoveCode C (flipCoal A) s))
  | boxResponse (s : S) (q : ProgramState p) (A : CoalitionCode Agt)
      (mu : CoalitionMoveCode C A s)
      (moves : List (CoalitionMoveCode C (flipCoal A) s))
  | diaResponse (s : S) (q : ProgramState p) (A : CoalitionCode Agt)
      (nu : CoalitionMoveCode C (flipCoal A) s)
      (moves : List (CoalitionMoveCode C A s))
  | top
  | bot

/-- Pure reference value of the raw row, before final vertex deduplication. -/
def rawJobValue : RowJob C p → List (Vertex C p)
  | .state s hs => hs.map (fun H => Vertex.support (s, H)) ++ [.bot]
  | .support s H atoms =>
      (atoms.filter (fun a => decide (a ∈ H))).map (fun a => Vertex.atom (s, a)) ++ [.top]
  | .silent s q => [.state (q, s)]
  | .box s q A ms => ms.map (fun mu => Vertex.boxChoice ⟨s, q, A, mu⟩) ++ [.bot]
  | .diamond s q A ms => ms.map (fun nu => Vertex.diaChoice ⟨s, q, A, nu⟩) ++ [.top]
  | .boxResponse s q A mu ms =>
      (ms.map (fun nu => C.tau s (combineCodes C A s mu nu))).dedup.map
        (fun t => Vertex.state (q, t)) ++ [.top]
  | .diaResponse s q A nu ms =>
      (ms.map (fun mu => C.tau s (combineCodes C A s mu nu))).dedup.map
        (fun t => Vertex.state (q, t)) ++ [.bot]
  | .top => [.top]
  | .bot => [.bot]

section Helpers
variable {α β γ : Type}

/-- Scan the whole supplied atom universe, not merely the selected support. -/
def filterSinkTimed (k : Nat) (test : α → Bool) (embed : α → β)
    (xs : List α) (sink : β) : List β × Nat :=
  let a := filterTimed k test xs
  let b := mapSinkTimed 1 embed a.1 sink
  (b.1, a.2 + b.2 + 1)

@[simp] theorem filterSinkTimed_value (k : Nat) (test : α → Bool)
    (embed : α → β) (xs : List α) (sink : β) :
    (filterSinkTimed k test embed xs sink).1 = (xs.filter test).map embed ++ [sink] := by
  simp [filterSinkTimed]

theorem filterSinkTimed_bound (k : Nat) (test : α → Bool)
    (embed : α → β) (xs : List α) (sink : β) :
    (filterSinkTimed k test embed xs sink).2 ≤ 7 + (k + 11) * xs.length := by
  have h := List.length_filter_le test xs
  simp only [filterSinkTimed, filterTimed_cost, mapSinkTimed_cost,
    filterTimed_value]
  nlinarith

/-- Both levels matter: response states are deduplicated here, and the final
vertex row is deduplicated by runJobTimed after adding the sink. -/
def responseSinkTimed [DecidableEq β] (keq kout : Nat) (out : α → β)
    (embed : β → γ) (xs : List α) (sink : γ) : List γ × Nat :=
  let a := mapDedupTimed keq kout out xs
  let b := mapSinkTimed 1 embed a.1 sink
  (b.1, a.2 + b.2 + 1)

@[simp] theorem responseSinkTimed_value [DecidableEq β]
    (keq kout : Nat) (out : α → β) (embed : β → γ) (xs : List α) (sink : γ) :
    (responseSinkTimed keq kout out embed xs sink).1 =
      (xs.map out).dedup.map embed ++ [sink] := by
  simp [responseSinkTimed]

theorem responseSinkTimed_bound [DecidableEq β]
    (keq kout : Nat) (out : α → β) (embed : β → γ) (xs : List α) (sink : γ) :
    (responseSinkTimed keq kout out embed xs sink).2 ≤
      mapDedupBudget keq kout xs.length + 6 + 7 * xs.length := by
  have hd := mapDedupTimed_bound keq kout out xs
  have hl : (mapDedupTimed keq kout out xs).1.length ≤ xs.length := by
    rw [mapDedupTimed_value]
    simpa only [List.length_map] using (List.dedup_sublist (xs.map out)).length_le
  simp only [responseSinkTimed, mapSinkTimed_cost]
  omega
end Helpers

/-- Timed raw row assembly. Each bounded-size tag/tuple embedding is assigned
unit charge; it shares the already supplied state, support, and move payloads. -/
def rawJobTimed (c : Prices) : RowJob C p → List (Vertex C p) × Nat
  | .state s hs => mapSinkTimed 1 (fun H => Vertex.support (s, H)) hs .bot
  | .support s H atoms =>
      filterSinkTimed c.supportTest (fun a => decide (a ∈ H))
        (fun a => Vertex.atom (s, a)) atoms .top
  | .silent s q => ([.state (q, s)], 2)
  | .box s q A ms => mapSinkTimed 1 (fun mu => Vertex.boxChoice ⟨s, q, A, mu⟩) ms .bot
  | .diamond s q A ms =>
      mapSinkTimed 1 (fun nu => Vertex.diaChoice ⟨s, q, A, nu⟩) ms .top
  | .boxResponse s q A mu ms =>
      responseSinkTimed c.stateEq c.outcome (fun nu => C.tau s (combineCodes C A s mu nu))
        (fun t => Vertex.state (q, t)) ms .top
  | .diaResponse s q A nu ms =>
      responseSinkTimed c.stateEq c.outcome (fun mu => C.tau s (combineCodes C A s mu nu))
        (fun t => Vertex.state (q, t)) ms .bot
  | .top => ([.top], 2)
  | .bot => ([.bot], 2)

@[simp] theorem rawJobTimed_value (c : Prices) (j : RowJob C p) :
    (rawJobTimed C p c j).1 = rawJobValue C p j := by
  cases j <;> simp [rawJobTimed, rawJobValue]

/-- Upper bound on raw row size. Responses count input MOVES, not distinct
states. A support row counts the entire atom list scanned. -/
def rawSize : RowJob C p → Nat
  | .state _ hs => hs.length + 1
  | .support _ _ atoms => atoms.length + 1
  | .silent _ _ => 1
  | .box _ _ _ ms => ms.length + 1
  | .diamond _ _ _ ms => ms.length + 1
  | .boxResponse _ _ _ _ ms => ms.length + 1
  | .diaResponse _ _ _ _ ms => ms.length + 1
  | .top | .bot => 1

theorem rawJobValue_length_le (j : RowJob C p) :
    (rawJobValue C p j).length ≤ rawSize C p j := by
  cases j with
  | support s H atoms =>
      simpa [rawJobValue, rawSize] using
        Nat.add_le_add_right (List.length_filter_le (fun a => decide (a ∈ H)) atoms) 1
  | boxResponse s q A mu ms =>
      simpa [rawJobValue, rawSize] using Nat.add_le_add_right
        (List.dedup_sublist (ms.map (fun nu => C.tau s (combineCodes C A s mu nu)))).length_le 1
  | diaResponse s q A nu ms =>
      simpa [rawJobValue, rawSize] using Nat.add_le_add_right
        (List.dedup_sublist (ms.map (fun mu => C.tau s (combineCodes C A s mu nu)))).length_le 1
  | _ => simp [rawJobValue, rawSize]

def rawBudget (c : Prices) : RowJob C p → Nat
  | .state _ hs => 5 + 7 * hs.length
  | .support _ _ atoms => 7 + (c.supportTest + 11) * atoms.length
  | .silent _ _ => 2
  | .box _ _ _ ms => 5 + 7 * ms.length
  | .diamond _ _ _ ms => 5 + 7 * ms.length
  | .boxResponse _ _ _ _ ms =>
      mapDedupBudget c.stateEq c.outcome ms.length + 6 + 7 * ms.length
  | .diaResponse _ _ _ _ ms =>
      mapDedupBudget c.stateEq c.outcome ms.length + 6 + 7 * ms.length
  | .top | .bot => 2

theorem rawJobTimed_bound (c : Prices) (j : RowJob C p) :
    (rawJobTimed C p c j).2 ≤ rawBudget C p c j := by
  cases j with
  | support s H atoms => exact filterSinkTimed_bound _ _ _ _ _
  | boxResponse s q A mu ms => exact responseSinkTimed_bound _ _ _ _ _ _
  | diaResponse s q A nu ms => exact responseSinkTimed_bound _ _ _ _ _ _
  | _ => simp [rawJobTimed, rawBudget, mapSinkTimed_cost]

/-- Finish a raw row with the second, vertex-level deduplication. -/
def runJobTimed (c : Prices) (j : RowJob C p) : List (Vertex C p) × Nat :=
  let r := rawJobTimed C p c j
  let d := dedupTimed c.vertexEq r.1
  (d.1, r.2 + d.2 + 1)

def jobBudget (c : Prices) (j : RowJob C p) : Nat :=
  rawBudget C p c j + dedupBudget c.vertexEq (rawSize C p j) + 1

@[simp] theorem runJobTimed_value (c : Prices) (j : RowJob C p) :
    (runJobTimed C p c j).1 = (rawJobValue C p j).dedup := by
  simp [runJobTimed]

theorem runJobTimed_bound (c : Prices) (j : RowJob C p) :
    (runJobTimed C p c j).2 ≤ jobBudget C p c j := by
  have hr := rawJobTimed_bound C p c j
  have hd := dedupTimed_bound c.vertexEq (rawJobTimed C p c j).1
  rw [rawJobTimed_value] at hd
  have hd' := hd.trans (dedupBudget_mono c.vertexEq (rawJobValue_length_le C p j))
  simp only [runJobTimed, jobBudget, rawJobTimed_value]
  omega

/-- Input preparation, OUTSIDE the runJobTimed cost boundary. The expensive
support-list and global atom-list computations are not declared free or solved. -/
def jobOf (E : Listing C) (letter : S → P → Bool) : Vertex C p → RowJob C p
  | .state qs => .state qs.2 (programSupportList p qs.1 (letter qs.2))
  | .support sh => .support sh.1 sh.2 (atomCodeList C p E)
  | .atom (s, .silent q) => .silent s q
  | .atom (s, .box q A) => .box s q A (E.moves A s)
  | .atom (s, .diamond q A) => .diamond s q A (E.moves (flipCoal A) s)
  | .boxChoice v => .boxResponse v.1 v.2.1 v.2.2.1 v.2.2.2 (E.moves (flipCoal v.2.2.1) v.1)
  | .diaChoice v => .diaResponse v.1 v.2.1 v.2.2.1 v.2.2.2 (E.moves v.2.2.1 v.1)
  | .top => .top
  | .bot => .bot

@[simp] theorem rawJobValue_jobOf (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) :
    rawJobValue C p (jobOf C p E letter v) = rawSuccessorList C p E letter v := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp [rawJobValue, jobOf, rawSuccessorList]
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp [rawJobValue, jobOf, rawSuccessorList, supportAtomList]
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a <;> simp [rawJobValue, jobOf, rawSuccessorList]
  | boxChoice v =>
      rcases v with ⟨s, q, A, mu⟩
      simp [rawJobValue, jobOf, rawSuccessorList, responseStateList]
  | diaChoice v =>
      rcases v with ⟨s, q, A, nu⟩
      simp [rawJobValue, jobOf, rawSuccessorList, diamondResponseStateList]
  | top => rfl
  | bot => rfl

/-- Exact LIST equality, including order, with the existing direct enumerator. -/
@[simp] theorem runJobTimed_jobOf (c : Prices) (E : Listing C)
    (letter : S → P → Bool) (v : Vertex C p) :
    (runJobTimed C p c (jobOf C p E letter v)).1 = successorList C p E letter v := by
  rw [runJobTimed_value, rawJobValue_jobOf]
  rfl

theorem runJobTimed_mem_iff (c : Prices) (E : Listing C) (letter : S → P → Bool)
    (v w : Vertex C p) :
    w ∈ (runJobTimed C p c (jobOf C p E letter v)).1 ↔ w ∈ successors C p letter v := by
  rw [runJobTimed_jobOf, mem_successorList_iff]

theorem runJobTimed_nodup (c : Prices) (j : RowJob C p) :
    (runJobTimed C p c j).1.Nodup := by
  rw [runJobTimed_value]
  exact List.nodup_dedup _

example (c : Prices) : runJobTimed C p c (.top : RowJob C p) =
    (([Vertex.top] : List (Vertex C p)), 8) := by rfl
example (c : Prices) : runJobTimed C p c (.bot : RowJob C p) =
    (([Vertex.bot] : List (Vertex C p)), 8) := by rfl

#print axioms filterSinkTimed_value
#print axioms filterSinkTimed_bound
#print axioms responseSinkTimed_value
#print axioms responseSinkTimed_bound
#print axioms rawJobTimed_value
#print axioms rawJobValue_length_le
#print axioms rawJobTimed_bound
#print axioms runJobTimed_value
#print axioms runJobTimed_bound
#print axioms rawJobValue_jobOf
#print axioms runJobTimed_jobOf
#print axioms runJobTimed_mem_iff
#print axioms runJobTimed_nodup

end ACGFiniteDirectRowCost
