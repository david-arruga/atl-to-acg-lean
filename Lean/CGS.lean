import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod

open Classical
variable (P Agt S : Type)
/-- Un movimiento válido para el agente 'a' en el estado 's' -/
def Move (num_moves : Agt → S → Nat) (a : Agt) (s : S) :=
  { m : Nat // 1 ≤ m ∧ m ≤ num_moves a s }

#check Move

/-- Decisión conjunta en el estado 's' (asigna un movimiento válido a cada agente) -/
def JointDecision (num_moves : Agt → S → Nat) (s : S) :=
  ∀ (a : Agt), Move Agt S num_moves a s

#check JointDecision

/-- Estructura de Juego Concurrente (CGS) -/
structure CGS (P Agt S : Type) where
  s0 : S
  labeling : S → P → Prop
  num_moves : Agt → S → Nat
  num_moves_pos : ∀ (a : Agt) (s : S), num_moves a s ≥ 1
  tau : (s : S) → JointDecision Agt S num_moves s → S

#check CGS

/-- Ámbito del teorema de la tesis: proposiciones y agentes finitos,
agentes no vacíos. No se impone finitud de estados.
La estructura CGS general se conserva para no restringir lemas que no
necesitan estas hipótesis. Los teoremas globales deberán exigirlas. -/
def CGS.InThesisScope {P Agt S : Type} (_C : CGS P Agt S) : Prop :=
  Finite P ∧ Finite Agt ∧ Nonempty Agt

variable {P Agt S : Type} (C : CGS P Agt S)

/-- Estado sucesor: s' es sucesor de s si existe una decisión conjunta d tal que tau(s, d) = s' -/
def IsSuccessor (s s' : S) : Prop :=
  ∃ (d : JointDecision Agt S C.num_moves s), C.tau s d = s'

#check IsSuccessor

/-- Movimiento de una coalición A (Agt → Prop) en el estado s -/
def CoalitionMove (A : Agt → Prop) (s : S) :=
  ∀ (a : Agt), A a → Move Agt S C.num_moves a s

#check CoalitionMove

/-- Restricción de una decisión conjunta a la coalición A -/
def restrictJoint (s : S) (d : JointDecision Agt S C.num_moves s) (A : Agt → Prop) : CoalitionMove C A s :=
  fun a _ => d a

#check restrictJoint

/-- Combinación (disjoint union ⊎) de un movimiento de A y uno del complemento (¬A) -/
noncomputable def combineMoves (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) : JointDecision Agt S C.num_moves s :=
  fun a => @dite _ (A a) (Classical.propDecidable (A a))
    (fun h => muA a h)
    (fun h => muAc a h)

#check combineMoves

/-- Conjunto de resultados de un A-move: definimos los estados s' que pertenecen a out(s, muA) -/
def moveOutcome (A : Agt → Prop) (s : S) (muA : CoalitionMove C A s) (s' : S) : Prop :=
  ∃ (d : JointDecision Agt S C.num_moves s), restrictJoint C s d A = muA ∧ C.tau s d = s'

#check moveOutcome

/-- El movimiento 1 siempre es legal: evita hipótesis de elección para
construir una decisión por defecto. -/
def defaultMove (a : Agt) (s : S) : Move Agt S C.num_moves a s :=
  ⟨1, Nat.le.refl, C.num_moves_pos a s⟩

def defaultJointDecision (s : S) : JointDecision Agt S C.num_moves s :=
  fun a => defaultMove C a s

def defaultCoalitionMove (A : Agt → Prop) (s : S) : CoalitionMove C A s :=
  restrictJoint C s (defaultJointDecision C s) A

theorem restrict_combine_left (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) :
    restrictJoint C s (combineMoves C A s muA muAc) A = muA := by
  funext a ha
  simp [restrictJoint, combineMoves, ha]

theorem restrict_combine_right (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) :
    restrictJoint C s (combineMoves C A s muA muAc) (fun a => ¬ A a) = muAc := by
  funext a ha
  simp [restrictJoint, combineMoves, ha]

theorem combine_restrictions (A : Agt → Prop) (s : S)
    (d : JointDecision Agt S C.num_moves s) :
    combineMoves C A s (restrictJoint C s d A)
      (restrictJoint C s d (fun a => ¬ A a)) = d := by
  funext a
  by_cases ha : A a
  · simp [combineMoves, restrictJoint, ha]
  · simp [combineMoves, restrictJoint, ha]

/-- Toda decisión parcial admite una extensión conjunta legal. -/
theorem coalitionMove_has_extension (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s) :
    ∃ d : JointDecision Agt S C.num_moves s, restrictJoint C s d A = muA := by
  let muAc := defaultCoalitionMove C (fun a => ¬ A a) s
  exact ⟨combineMoves C A s muA muAc, restrict_combine_left C A s muA muAc⟩

/-- La definición por extensión coincide con variar la decisión complementaria. -/
theorem moveOutcome_iff_complement (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s) (s' : S) :
    moveOutcome C A s muA s' ↔
      ∃ muAc : CoalitionMove C (fun a => ¬ A a) s,
        C.tau s (combineMoves C A s muA muAc) = s' := by
  constructor
  · intro h
    rcases h with ⟨d, hd, ht⟩
    refine ⟨restrictJoint C s d (fun a => ¬ A a), ?_⟩
    rw [← hd, combine_restrictions C A s d]
    exact ht
  · intro h
    rcases h with ⟨muAc, ht⟩
    exact ⟨combineMoves C A s muA muAc,
      restrict_combine_left C A s muA muAc, ht⟩

theorem moveOutcome_nonempty (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s) :
    ∃ s', moveOutcome C A s muA s' := by
  rcases coalitionMove_has_extension C A s muA with ⟨d, hd⟩
  exact ⟨C.tau s d, d, hd, rfl⟩

theorem successor_exists (s : S) : ∃ s', IsSuccessor C s s' :=
  ⟨C.tau s (defaultJointDecision C s), defaultJointDecision C s, rfl⟩



/-- Local move sets are finite independently of the size of the state space. -/
theorem finite_local_moves (a : Agt) (s : S) :
    Finite (Move Agt S C.num_moves a s) := by
  apply Finite.of_injective
    (fun m : Move Agt S C.num_moves a s =>
      (⟨m.val, Nat.lt_succ_of_le m.property.2⟩ : Fin (C.num_moves a s + 1)))
  intro m k h
  apply Subtype.ext
  exact congrArg Fin.val h

/-- Finitely many agents with finite local moves have finitely many coalition moves. -/
theorem finite_coalition_moves [Finite Agt] (A : Agt → Prop) (s : S) :
    Finite (CoalitionMove C A s) := by
  letI (a : Agt) : Finite (Move Agt S C.num_moves a s) := finite_local_moves C a s
  letI : Finite (JointDecision Agt S C.num_moves s) := by
    unfold JointDecision
    infer_instance
  apply Finite.of_injective (fun mu : CoalitionMove C A s =>
    combineMoves C A s mu (defaultCoalitionMove C (fun a => ¬ A a) s))
  intro mu nu h
  have hr := congrArg (fun d => restrictJoint C s d A) h
  simpa only [restrict_combine_left] using hr

#print axioms finite_local_moves
#print axioms finite_coalition_moves

/-- La coalición vacía tiene un único movimiento. -/
theorem emptyCoalitionMove_unique (s : S)
    (mu nu : CoalitionMove C (fun _ => False) s) : mu = nu := by
  funext a h
  exact False.elim h

theorem emptyCoalition_outcome_iff (s s' : S)
    (mu : CoalitionMove C (fun _ => False) s) :
    moveOutcome C (fun _ => False) s mu s' ↔ IsSuccessor C s s' := by
  constructor
  · rintro ⟨d, _, ht⟩
    exact ⟨d, ht⟩
  · rintro ⟨d, ht⟩
    exact ⟨d, emptyCoalitionMove_unique C s _ _, ht⟩

/-- La gran coalición determina exactamente un sucesor. -/
theorem fullCoalition_outcome_iff (s s' : S)
    (mu : CoalitionMove C (fun _ => True) s) :
    moveOutcome C (fun _ => True) s mu s' ↔
      C.tau s (fun a => mu a True.intro) = s' := by
  constructor
  · rintro ⟨d, hd, ht⟩
    have heq : d = (fun a => mu a True.intro) := by
      funext a
      exact congrFun (congrFun hd a) True.intro
    rw [← heq]
    exact ht
  · intro ht
    exact ⟨(fun a => mu a True.intro), rfl, ht⟩

/-- Estrategia para la coalición A: asigna un movimiento válido al último estado de la historia -/
def Strategy (A : Agt → Prop) :=
  (h : List S) → (h_nonempty : h ≠ []) → CoalitionMove C A (h.getLast h_nonempty)

#check Strategy

/-- Contramovimiento en el estado s: función que responde a cada A-move con un estado sucesor válido -/
def CounterMove (A : Agt → Prop) (s : S) :=
  { f : CoalitionMove C A s → S // ∀ (muA : CoalitionMove C A s), moveOutcome C A s muA (f muA) }

#check CounterMove

/-- Contraestrategia: asigna un contramovimiento al último estado de la historia -/
def CounterStrategy (A : Agt → Prop) :=
  (h : List S) → (h_nonempty : h ≠ []) → CounterMove C A (h.getLast h_nonempty)

#check CounterStrategy

/-- Conjunto de resultados de un contramovimiento (la imagen de la función) -/
def counterMoveOutcome (A : Agt → Prop) (s : S) (muc : CounterMove C A s) (s' : S) : Prop :=
  ∃ (muA : CoalitionMove C A s), muc.val muA = s'

#check counterMoveOutcome

/-- Proposición de Dualidad (Goranko & Van Drimmelen) -/
theorem goranko_van_drimmelen (A : Agt → Prop) (s : S) (Z : S → Prop) :
  (∃ (muA : CoalitionMove C A s), ∀ (s' : S), moveOutcome C A s muA s' → Z s') ↔
  ¬(∃ (muc : CounterMove C A s), ∀ (s' : S), counterMoveOutcome C A s muc s' → ¬ Z s') := by
  constructor
  · rintro ⟨muA, hgood⟩ ⟨muc, hbad⟩
    exact hbad (muc.val muA) ⟨muA, rfl⟩
      (hgood (muc.val muA) (muc.property muA))
  · intro hNoCounter
    apply Classical.byContradiction
    intro hNoGood
    have bad : ∀ muA : CoalitionMove C A s,
        ∃ s', moveOutcome C A s muA s' ∧ ¬ Z s' := by
      intro muA
      apply Classical.byContradiction
      intro hNoBad
      apply hNoGood
      refine ⟨muA, ?_⟩
      intro s' hs
      apply Classical.byContradiction
      intro hn
      exact hNoBad ⟨s', hs, hn⟩
    let f : CoalitionMove C A s → S := fun muA => Classical.choose (bad muA)
    have hf : ∀ muA, moveOutcome C A s muA (f muA) :=
      fun muA => (Classical.choose_spec (bad muA)).1
    let muc : CounterMove C A s := ⟨f, hf⟩
    apply hNoCounter
    refine ⟨muc, ?_⟩
    intro s' hs
    rcases hs with ⟨muA, heq⟩
    change f muA = s' at heq
    rw [← heq]
    exact (Classical.choose_spec (bad muA)).2

#check goranko_van_drimmelen

-- Auditoría de dependencias: no debe aparecer sorryAx ni axiomas del proyecto.
#print axioms goranko_van_drimmelen
#print axioms moveOutcome_iff_complement
#print axioms fullCoalition_outcome_iff


-- 1. Definición de los dominios (Proposiciones, Agentes y Estados)
inductive PlantProp
  | safe | start_p | operational | efficient_p | underpowered_p | danger_p | emergency

inductive PlantAgt
  | Reactor | Valve

inductive PlantState
  | start | efficient | underpowered | danger | shutdown

open PlantProp PlantAgt PlantState

-- 2. Función de etiquetado (Tabla SABROSA2)
def plantLabeling : PlantState → PlantProp → Prop
  | start, safe => True
  | start, start_p => True
  | efficient, safe => True
  | efficient, operational => True
  | efficient, efficient_p => True
  | underpowered, safe => True
  | underpowered, operational => True
  | underpowered, underpowered_p => True
  | danger, operational => True
  | danger, danger_p => True
  | shutdown, emergency => True
  | _, _ => False

-- Cada agente tiene exactamente 2 movimientos disponibles en cualquier estado
def plantMoves (_ : PlantAgt) (_ : PlantState) : Nat := 2

-- Prueba matemática de que 2 ≥ 1 (Directo desde el núcleo, sin tácticas)
theorem plantMoves_pos (a : PlantAgt) (s : PlantState) : plantMoves a s ≥ 1 :=
  Nat.le.step Nat.le.refl

-- 3. Función de transición (Tabla SABROSA)
def plantTau (s : PlantState) (d : JointDecision PlantAgt PlantState plantMoves s) : PlantState :=
  let r_move := (d Reactor).val
  let v_move := (d Valve).val
  match s, r_move, v_move with
  | start, 1, 2 => efficient
  | start, _, _ => start
  | efficient, 1, 1 => efficient
  | efficient, 1, 2 => danger
  | efficient, 2, _ => underpowered
  | underpowered, 1, 1 => underpowered
  | underpowered, 1, 2 => efficient
  | underpowered, 2, _ => start
  | danger, 1, 2 => shutdown
  | danger, 1, 1 => danger
  | danger, 2, 2 => efficient
  | danger, 2, 1 => underpowered
  | shutdown, _, _ => start
  | _, _, _ => start -- Comodín obligatorio para los Nat inalcanzables (0, 3, 4...)

#check plantTau

-- 4. Instanciación del CGS de la Central Nuclear
def PowerPlantCGS : CGS PlantProp PlantAgt PlantState where
  s0 := start
  labeling := plantLabeling
  num_moves := plantMoves
  num_moves_pos := plantMoves_pos
  tau := plantTau

-- 5. TEST DE COMPRENSIÓN FINAL
theorem heat_lock_triggers_efficient : IsSuccessor PowerPlantCGS start efficient := by
  -- Usamos 'let' en lugar de 'have' para que Lean pueda computar con estos valores
  let d : JointDecision PlantAgt PlantState plantMoves start := fun a =>
    match a with
    | Reactor => ⟨1, And.intro Nat.le.refl (Nat.le.step Nat.le.refl)⟩
    | Valve   => ⟨2, And.intro (Nat.le.step Nat.le.refl) Nat.le.refl⟩

  -- Ahora Lean sí puede entrar en 'd', ver el 1 y el 2, y evaluar la tabla
  exact ⟨d, rfl⟩

/--
  Simulador interactivo de la Central Nuclear.
  Toma un estado, el movimiento del Reactor (1 o 2) y el de la Valve (1 o 2).
  'by decide' le dice a Lean que calcule automáticamente las pruebas matemáticas
  para que tú no tengas que escribirlas nunca más.
-/
def simularPaso (s : PlantState) (r v : Nat)
    (hr : 1 ≤ r ∧ r ≤ 2 := by decide)
    (hv : 1 ≤ v ∧ v ≤ 2 := by decide) : PlantState :=
  PowerPlantCGS.tau s (fun a => match a with
    | Reactor => ⟨r, hr⟩
    | Valve   => ⟨v, hv⟩)

-- =====================================================================
-- 🎮 ZONA DE PRUEBAS: JUEGA CON LA CENTRAL EN TIEMPO REAL
-- =====================================================================

-- Prueba 1: (start) + (heat=1, lock=2) -> Debería salir 'efficient'
#reduce simularPaso start 1 2

-- Prueba 2: (efficient) + (heat=1, lock=2) -> Debería salir 'danger'
#reduce simularPaso efficient 1 2

-- Prueba 3: (danger) + (cool=2, open=1) -> Debería salir 'underpowered'
#reduce simularPaso danger 2 1

-- Prueba 4: (shutdown) + (lo que sea=2, lo que sea=1) -> Debería salir 'start'
#reduce simularPaso shutdown 2 1
