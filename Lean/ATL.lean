import CGS
open Classical

variable {P Agt S : Type}

-- =====================================================================
-- 1. CAMINOS INFINITOS E HISTORIALES (El out de la Estrategia)
-- =====================================================================

/-- Un camino infinito (λ) es una secuencia de estados -/
abbrev Path (S : Type) := Nat → S

/-- Extrae la historia del camino hasta el paso n: [λ[0], λ[1], ..., λ[n]] -/
def pathHistory (lambda : Path S) (n : Nat) : List S :=
  (List.range (n + 1)).map lambda

/-- Lema de utilidad: la historia hasta 'n' nunca está vacía porque siempre incluye λ[0] -/
theorem history_not_empty (lambda : Path S) (n : Nat) : pathHistory lambda n ≠ [] := by
  simp [pathHistory]

/-- La historia incluye exactamente los instantes de 0 a n. -/
@[simp] theorem pathHistory_length (lambda : Path S) (n : Nat) :
    (pathHistory lambda n).length = n + 1 := by
  simp [pathHistory]

/-- La historia inicial es un singleton, no la historia vacía. -/
@[simp] theorem pathHistory_zero (lambda : Path S) :
    pathHistory lambda 0 = [lambda 0] := by
  simp [pathHistory, List.range_succ]

/-- Un paso añade el nuevo estado al final de la historia. -/
theorem pathHistory_succ (lambda : Path S) (n : Nat) :
    pathHistory lambda (n + 1) = pathHistory lambda n ++ [lambda (n + 1)] := by
  simp only [pathHistory, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- El estado actual usado por Strategy coincide con el del camino.
La afirmación admite cualquier prueba de no vacuidad. -/
@[simp] theorem pathHistory_getLast (lambda : Path S) (n : Nat)
    (hne : pathHistory lambda n ≠ []) :
    (pathHistory lambda n).getLast hne = lambda n := by
  cases n with
  | zero => simp [pathHistory_zero]
  | succ n => simp [pathHistory_succ]

/-- La posición j de la historia conserva el estado del camino en j. -/
theorem pathHistory_getElem (lambda : Path S) (n j : Nat)
    (hj : j < (pathHistory lambda n).length) :
    (pathHistory lambda n)[j] = lambda j := by
  simp [pathHistory]


/--
  Formalización exacta de λ ∈ out(s, F_A).
  Un camino λ pertenece al resultado de la estrategia F_A si:
  1. Empieza en s.
  2. Cada paso λ[i+1] es un resultado válido (moveOutcome) del movimiento
     dictado por la estrategia F_A basándose en TODA la historia hasta 'i'.
-/
def out_paths (C : CGS P Agt S) (A : Agt → Prop) (s : S) (F_A : Strategy C A) (lambda : Path S) : Prop :=
  lambda 0 = s ∧
  ∀ (i : Nat),
    moveOutcome C A
      ((pathHistory lambda i).getLast (history_not_empty lambda i))
      (F_A (pathHistory lambda i) (history_not_empty lambda i))
      (lambda (i + 1))

/-- Cada paso de un resultado de estrategia es una transición legal del CGS. -/
theorem out_paths_isSuccessor (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) (lambda : Path S)
    (hout : out_paths C A s F_A lambda) (i : Nat) :
    IsSuccessor C (lambda i) (lambda (i + 1)) := by
  rcases hout.2 i with ⟨d, _, ht⟩
  have hs : IsSuccessor C
      ((pathHistory lambda i).getLast (history_not_empty lambda i))
      (lambda (i + 1)) := ⟨d, ht⟩
  simpa only [pathHistory_getLast] using hs

/-- Una estrategia legal existe también en historias que no son computaciones. -/
def defaultStrategy (C : CGS P Agt S) (A : Agt → Prop) : Strategy C A :=
  fun h hne => defaultCoalitionMove C A (h.getLast hne)

/-- Se elige un sucesor permitido por la estrategia en una historia no vacía. -/
noncomputable def strategyNext (C : CGS P Agt S) (A : Agt → Prop)
    (F_A : Strategy C A) (h : List S) (hne : h ≠ []) : S :=
  Classical.choose (moveOutcome_nonempty C A (h.getLast hne) (F_A h hne))

theorem strategyNext_spec (C : CGS P Agt S) (A : Agt → Prop)
    (F_A : Strategy C A) (h : List S) (hne : h ≠ []) :
    moveOutcome C A (h.getLast hne) (F_A h hne)
      (strategyNext C A F_A h hne) :=
  Classical.choose_spec (moveOutcome_nonempty C A (h.getLast hne) (F_A h hne))

/-- Prefijos compatibles construidos recursivamente; no se exige finitud de S. -/
noncomputable def strategyHistory (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) : Nat → {h : List S // h ≠ []}
  | 0 => ⟨[s], by simp⟩
  | n + 1 =>
      let h := strategyHistory C A s F_A n
      ⟨h.val ++ [strategyNext C A F_A h.val h.property], by simp⟩

/-- Camino obtenido tomando el último estado de cada prefijo construido. -/
noncomputable def strategyPath (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) : Path S :=
  fun n => (strategyHistory C A s F_A n).val.getLast
    (strategyHistory C A s F_A n).property

theorem strategyPath_history (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) (n : Nat) :
    pathHistory (strategyPath C A s F_A) n =
      (strategyHistory C A s F_A n).val := by
  induction n with
  | zero => simp [pathHistory_zero, strategyPath, strategyHistory]
  | succ n ih =>
      rw [pathHistory_succ, ih]
      simp [strategyPath, strategyHistory]

theorem strategyPath_is_outcome (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) :
    out_paths C A s F_A (strategyPath C A s F_A) := by
  constructor
  · rfl
  · intro i
    have hnext : strategyPath C A s F_A (i + 1) =
        strategyNext C A F_A (strategyHistory C A s F_A i).val
          (strategyHistory C A s F_A i).property := by
      simp [strategyPath, strategyHistory]
    rw [hnext]
    have htransport : ∀ (h : List S) (hne : h ≠ []),
        h = (strategyHistory C A s F_A i).val →
        moveOutcome C A (h.getLast hne) (F_A h hne)
          (strategyNext C A F_A (strategyHistory C A s F_A i).val
            (strategyHistory C A s F_A i).property) := by
      intro h hne heq
      subst h
      exact strategyNext_spec C A F_A (strategyHistory C A s F_A i).val
        (strategyHistory C A s F_A i).property
    exact htransport (pathHistory (strategyPath C A s F_A) i)
      (history_not_empty (strategyPath C A s F_A) i)
      (strategyPath_history C A s F_A i)

/-- La cuantificación sobre resultados nunca es vacía para una estrategia legal. -/
theorem out_paths_nonempty (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) :
    ∃ lambda : Path S, out_paths C A s F_A lambda :=
  ⟨strategyPath C A s F_A, strategyPath_is_outcome C A s F_A⟩

#print axioms out_paths_nonempty

-- =====================================================================
-- 1b. CONTINUACIONES DE ESTRATEGIAS Y EXTENSIÓN DE UN PRIMER PASO
-- =====================================================================

/-- Relación de un paso tras una historia, con su estado actual explícito. -/
def strategyAllows (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (h : List S) (hne : h ≠ []) (t : S) : Prop :=
  moveOutcome C A (h.getLast hne) (F h hne) t

/-- Transporte entre historias iguales, incluida la dependencia del movimiento. -/
theorem strategyAllows_congr (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) {h k : List S} (hh : h ≠ []) (hk : k ≠ [])
    (heq : h = k) (t : S) :
    strategyAllows C A F h hh t ↔ strategyAllows C A F k hk t := by
  subst k
  rfl

/-- Se antepone un estado a un camino infinito. -/
def prependPath (s : S) (lambda : Path S) : Path S
  | 0 => s
  | n + 1 => lambda n

/-- Sufijo tras el primer paso. -/
def tailPath (lambda : Path S) : Path S := fun n => lambda (n + 1)

theorem pathHistory_prepend (s : S) (lambda : Path S) (n : Nat) :
    pathHistory (prependPath s lambda) (n + 1) = s :: pathHistory lambda n := by
  induction n with
  | zero => simp [pathHistory_succ, pathHistory_zero, prependPath]
  | succ n ih =>
      rw [pathHistory_succ, ih, pathHistory_succ]
      rfl

/-- La continuación conserva el estado anterior como parte de la memoria.
No es un reinicio de la estrategia ni una restricción a estrategias sin memoria. -/
def strategyAfter (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) : Strategy C A :=
  fun h hne =>
    (List.getLast_cons hne) ▸ F (s :: h) (by simp)

theorem strategyAfter_allows (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (h : List S) (hne : h ≠ []) (t : S) :
    strategyAllows C A (strategyAfter C A F s) h hne t ↔
      strategyAllows C A F (s :: h) (by simp) t := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons a hs => rfl

/-- Separar el primer paso preserva exactamente la compatibilidad de un camino. -/
theorem out_paths_prepend_iff (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (lambda : Path S) :
    out_paths C A s F (prependPath s lambda) ↔
      moveOutcome C A s (F [s] (by simp)) (lambda 0) ∧
      out_paths C A (lambda 0) (strategyAfter C A F s) lambda := by
  have hzero :
      strategyAllows C A F (pathHistory (prependPath s lambda) 0)
        (history_not_empty _ _) (lambda 0) ↔
      moveOutcome C A s (F [s] (by simp)) (lambda 0) :=
    strategyAllows_congr C A F (history_not_empty _ _) (by simp)
      (pathHistory_zero (prependPath s lambda)) (lambda 0)
  have hstep (n : Nat) :
      strategyAllows C A F (pathHistory (prependPath s lambda) (n + 1))
        (history_not_empty _ _) (lambda (n + 1)) ↔
      strategyAllows C A (strategyAfter C A F s) (pathHistory lambda n)
        (history_not_empty _ _) (lambda (n + 1)) :=
    (strategyAllows_congr C A F (history_not_empty _ _) (by simp)
      (pathHistory_prepend s lambda n) (lambda (n + 1))).trans
      (strategyAfter_allows C A F s (pathHistory lambda n)
        (history_not_empty _ _) (lambda (n + 1))).symm
  constructor
  · intro hout
    refine ⟨hzero.mp (hout.2 0), rfl, ?_⟩
    intro n
    exact (hstep n).mp (hout.2 (n + 1))
  · rintro ⟨hfirst, htail⟩
    refine ⟨rfl, ?_⟩
    intro n
    cases n with
    | zero => exact hzero.mpr hfirst
    | succ n => exact (hstep n).mpr (htail.2 n)

theorem out_paths_first (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (lambda : Path S)
    (hout : out_paths C A s F lambda) :
    moveOutcome C A s (F [s] (by simp)) (lambda 1) := by
  have heq : pathHistory lambda 0 = [s] := by
    rw [pathHistory_zero, hout.1]
  exact (strategyAllows_congr C A F (history_not_empty _ _) (by simp)
    heq (lambda 1)).mp (hout.2 0)

/-- Todo sufijo de un resultado sigue la continuación que recuerda el primer estado. -/
theorem out_paths_tail (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (lambda : Path S)
    (hout : out_paths C A s F lambda) :
    out_paths C A (lambda 1) (strategyAfter C A F s) (tailPath lambda) := by
  have heq : prependPath s (tailPath lambda) = lambda := by
    funext n
    cases n with
    | zero => exact hout.1.symm
    | succ n => rfl
  have hp : out_paths C A s F (prependPath s (tailPath lambda)) := by
    rw [heq]
    exact hout
  exact ((out_paths_prepend_iff C A F s (tailPath lambda)).mp hp).2

/-- Cualquier primer sucesor permitido tiene una extensión infinita bajo la misma F. -/
theorem out_paths_extend_first (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s t : S)
    (hfirst : moveOutcome C A s (F [s] (by simp)) t) :
    ∃ lambda : Path S, out_paths C A s F lambda ∧ lambda 1 = t := by
  obtain ⟨lambda, hout⟩ := out_paths_nonempty C A t (strategyAfter C A F s)
  refine ⟨prependPath s lambda, ?_, hout.1⟩
  apply (out_paths_prepend_iff C A F s lambda).mpr
  constructor
  · simpa only [hout.1] using hfirst
  · simpa only [hout.1] using hout

/-- Una decisión inicial se extiende a una estrategia total sobre historias.
En las demás historias se usa un movimiento legal por defecto. -/
noncomputable def strategyWithInitialMove (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (mu : CoalitionMove C A s) : Strategy C A := by
  intro h hne
  by_cases heq : h = [s]
  · subst h
    exact mu
  · exact defaultCoalitionMove C A (h.getLast hne)

theorem strategyWithInitialMove_at_start (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (mu : CoalitionMove C A s) :
    strategyWithInitialMove C A s mu [s] (by simp) = mu := by
  simp [strategyWithInitialMove]

#print axioms out_paths_prepend_iff
#print axioms out_paths_tail
#print axioms out_paths_extend_first

-- =====================================================================
-- 2. SINTAXIS DE LA LÓGICA ATL
-- =====================================================================

/-- Gramática inductiva de ATL -/
inductive ATLForm (P Agt : Type)
  | top  : ATLForm P Agt
  | bot  : ATLForm P Agt
  | prop : P → ATLForm P Agt
  | neg  : ATLForm P Agt → ATLForm P Agt
  | or   : ATLForm P Agt → ATLForm P Agt → ATLForm P Agt
  | ax   : (Agt → Prop) → ATLForm P Agt → ATLForm P Agt
  | ag   : (Agt → Prop) → ATLForm P Agt → ATLForm P Agt
  | au   : (Agt → Prop) → ATLForm P Agt → ATLForm P Agt → ATLForm P Agt

-- =====================================================================
-- 3. SEMÁNTICA: RELACIÓN DE SATISFACCIÓN (s ⊨ φ)
-- =====================================================================

/-- Mapeo recursivo directo de la Definición Semántica de la tesis -/
def models (C : CGS P Agt S) (s : S) : ATLForm P Agt → Prop
  | ATLForm.top    => True
  | ATLForm.bot    => False
  | ATLForm.prop p => C.labeling s p
  | ATLForm.neg f  => ¬ models C s f
  | ATLForm.or f g => models C s f ∨ models C s g

  -- ⟨⟨A⟩⟩ X φ
  | ATLForm.ax A f =>
      ∃ (muA : CoalitionMove C A s),
        ∀ (s' : S), moveOutcome C A s muA s' → models C s' f

  -- ⟨⟨A⟩⟩ G φ
  | ATLForm.ag A f =>
      ∃ (F_A : Strategy C A),
        ∀ (lambda : Path S), out_paths C A s F_A lambda →
          ∀ (i : Nat), models C (lambda i) f

  -- ⟨⟨A⟩⟩ φ U ψ
  | ATLForm.au A f g =>
      ∃ (F_A : Strategy C A),
        ∀ (lambda : Path S), out_paths C A s F_A lambda →
          ∃ (i : Nat), models C (lambda i) g ∧
            ∀ (j : Nat), j < i → models C (lambda j) f

/-- La semántica de next con movimientos coincide con la de estrategias y caminos. -/
theorem models_ax_iff_strategy (C : CGS P Agt S) (s : S)
    (A : Agt → Prop) (f : ATLForm P Agt) :
    models C s (ATLForm.ax A f) ↔
      ∃ F : Strategy C A, ∀ lambda : Path S,
        out_paths C A s F lambda → models C (lambda 1) f := by
  constructor
  · rintro ⟨mu, hmu⟩
    refine ⟨strategyWithInitialMove C A s mu, ?_⟩
    intro lambda hout
    apply hmu (lambda 1)
    have hfirst := out_paths_first C A (strategyWithInitialMove C A s mu)
      s lambda hout
    rw [strategyWithInitialMove_at_start] at hfirst
    exact hfirst
  · rintro ⟨F, hF⟩
    refine ⟨F [s] (by simp), ?_⟩
    intro t ht
    obtain ⟨lambda, hout, hlast⟩ := out_paths_extend_first C A F s t ht
    rw [← hlast]
    exact hF lambda hout

#print axioms models_ax_iff_strategy

/-- Notación visual sin ambigüedad gramatical: (𝓒, s) ⊨ φ -/
notation "(" C ", " s ")" " ⊨ " f => models C s f

-- =====================================================================
-- 4. LÓGICA DERIVADA Y MODALIDAD DUAL ([[A]] φ)
-- =====================================================================

/-- Derivación del AND lógico (φ1 ∧ φ2) usando De Morgan -/
def ATLForm.and (f g : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.or (ATLForm.neg f) (ATLForm.neg g))

/-- Operador Eventually (◇): ⟨⟨A⟩⟩ ◇ φ := ⟨⟨A⟩⟩ ⊤ U φ -/
def ATLForm.af (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.au A ATLForm.top f

/-- Dual Next: [[A]] ◯ φ := ¬⟨⟨A⟩⟩ ◯ ¬φ -/
def dual_ax (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.ax A (ATLForm.neg f))

/-- Dual Globally: [[A]] □ φ := ¬⟨⟨A⟩⟩ ◇ ¬φ -/
def dual_ag (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.af A (ATLForm.neg f))

/-- Dual Eventually: [[A]] ◇ φ := ¬⟨⟨A⟩⟩ □ ¬φ -/
def dual_af (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.ag A (ATLForm.neg f))

-- =====================================================================
-- 5. DESPLIEGUE RECURSIVO (Invarianzas y Eventualidades)
-- =====================================================================

-- Las antiguas declaraciones axiomáticas de despliegue se conservan solo en Git.
-- La compilación revisada demuestra los pasos semánticos que necesita.

-- =====================================================================
-- 6. COALICIÓN COMPLEMENTARIA (Ω \ A) Y PRINCIPIO DE DUALIDAD
-- =====================================================================

/-- La coalición complementaria Ω \ A engloba a todos los agentes fuera de A -/
def complement (A : Agt → Prop) : Agt → Prop :=
  fun a => ¬ A a

/-- Principio Semántico de la Tesis -/
theorem enforce_implies_cannot_avoid (C : CGS P Agt S) (s : S)
    (A : Agt → Prop) (f : ATLForm P Agt) :
    ((C, s) ⊨ ATLForm.ax A f) → ((C, s) ⊨ dual_ax (complement A) f) := by
  intro h
  rcases h with ⟨muA, hgood⟩
  change ¬ (∃ muAc : CoalitionMove C (complement A) s,
    ∀ s', moveOutcome C (complement A) s muAc s' → ¬ models C s' f)
  rintro ⟨muAc, hbad⟩
  let d := combineMoves C A s muA muAc
  have hleft : moveOutcome C A s muA (C.tau s d) :=
    ⟨d, restrict_combine_left C A s muA muAc, rfl⟩
  have hright : moveOutcome C (complement A) s muAc (C.tau s d) :=
    ⟨d, restrict_combine_right C A s muA muAc, rfl⟩
  exact hbad (C.tau s d) hright (hgood (C.tau s d) hleft)

/-- El dual de next se caracteriza por respuestas dependientes del movimiento de A. -/
theorem models_dual_ax_iff_counterMove (C : CGS P Agt S) (s : S)
    (A : Agt → Prop) (f : ATLForm P Agt) :
    models C s (dual_ax A f) ↔
      ∃ muc : CounterMove C A s,
        ∀ s', counterMoveOutcome C A s muc s' → models C s' f := by
  simpa only [dual_ax, models, not_not] using
    (not_congr (goranko_van_drimmelen C A s (fun t => ¬ models C t f)))

#print axioms history_not_empty
#print axioms pathHistory_getLast
#print axioms out_paths_isSuccessor
#print axioms enforce_implies_cannot_avoid
#print axioms models_dual_ax_iff_counterMove

-- =====================================================================
-- 7. FORMA NORMAL DE ATL (ATL Normal Form: ∼φ)
-- =====================================================================

/-- Operador de negación normalizada (∼φ) de la Definición 8 -/
def sim : ATLForm P Agt → ATLForm P Agt
  | ATLForm.top      => ATLForm.bot
  | ATLForm.bot      => ATLForm.top
  | ATLForm.prop p   => ATLForm.neg (ATLForm.prop p)
  | ATLForm.neg f    => f
  | ATLForm.or f g   => ATLForm.and (sim f) (sim g)
  | ATLForm.ax A f   => ATLForm.neg (ATLForm.ax A f)
  | ATLForm.ag A f   => ATLForm.neg (ATLForm.ag A f)
  | ATLForm.au A f g => ATLForm.neg (ATLForm.au A f g)

-- =====================================================================
-- 8. DESPLIEGUE RECURSIVO DE FÓRMULAS NEGADAS
-- =====================================================================

-- Los axiomas históricos de despliegue negado fueron retirados del código activo.

-- =====================================================================
-- 9. VERIFICACIÓN DE EJEMPLOS DE LA TESIS (Central Nuclear Real)
-- =====================================================================

/-- Coalición de la Válvula -/
def isValve (a : PlantAgt) : Prop := a = PlantAgt.Valve

/-- Coalición del Reactor -/
def isReactor (a : PlantAgt) : Prop := a = PlantAgt.Reactor

-- ---------------------------------------------------------------------
-- EJEMPLO 1.1: ⟨⟨Valve⟩⟩ □ safe
-- ---------------------------------------------------------------------

def formula_valve_safe : ATLForm PlantProp PlantAgt :=
  ATLForm.ag isValve (ATLForm.prop PlantProp.safe)

/-- Estrategia para la Válvula: responde siempre con el movimiento 1 -/
noncomputable def strat_valve_move1 : Strategy PowerPlantCGS isValve :=
  fun hist h_nonempty a ha =>
    if h_eq : a = PlantAgt.Valve then
      ⟨1, ⟨Nat.le_refl 1, PowerPlantCGS.num_moves_pos a (hist.getLast h_nonempty)⟩⟩
    else
      False.elim (h_eq ha)

-- ---------------------------------------------------------------------
-- EJEMPLO 1.2: ⟨⟨Reactor⟩⟩ □ (danger → safe)
-- ---------------------------------------------------------------------

def formula_reactor_recovery : ATLForm PlantProp PlantAgt :=
  ATLForm.ag isReactor (
    ATLForm.or
      (ATLForm.neg (ATLForm.prop PlantProp.danger_p))
      (ATLForm.prop PlantProp.safe)
  )

/-- Estrategia para el Reactor: responde siempre con el movimiento 2 -/
noncomputable def strat_reactor_move2 : Strategy PowerPlantCGS isReactor :=
  fun _ _ a ha =>
    if h_eq : a = PlantAgt.Reactor then
      ⟨2, ⟨Nat.le_succ_of_le (Nat.le_refl 1), Nat.le_refl 2⟩⟩
    else
      False.elim (h_eq ha)

-- ---------------------------------------------------------------------
-- EJEMPLO 1.3: ¬⟨⟨Valve⟩⟩ □ ¬efficient
-- ---------------------------------------------------------------------

def formula_valve_cannot_block_efficient : ATLForm PlantProp PlantAgt :=
  ATLForm.neg (ATLForm.ag isValve (ATLForm.neg (ATLForm.prop PlantProp.efficient_p)))

-- ---------------------------------------------------------------------
-- EJEMPLO 2: [[Reactor]] □ ¬efficient
-- ---------------------------------------------------------------------

def formula_dual_reactor_efficient : ATLForm PlantProp PlantAgt :=
  dual_ag isReactor (ATLForm.neg (ATLForm.prop PlantProp.efficient_p))

-- ---------------------------------------------------------------------
-- COMPROBACIÓN DE TIPOS EN EL INFOVIEW (NO PRUEBAS DE SATISFACCIÓN)
-- ---------------------------------------------------------------------

#check (PowerPlantCGS, PlantState.start) ⊨ formula_valve_safe
#check (PowerPlantCGS, PlantState.start) ⊨ formula_reactor_recovery
#check (PowerPlantCGS, PlantState.start) ⊨ formula_valve_cannot_block_efficient
#check (PowerPlantCGS, PlantState.start) ⊨ formula_dual_reactor_efficient


-- =====================================================================
-- 10 CLAUSURA DE UNA FÓRMULA (Closure: cl(φ))
-- =====================================================================

/--
  Predicado inductivo que define si una fórmula 'psi' pertenece
  a la clausura cl(phi) de una fórmula original 'phi'.
  Representa el "smallest set of formulas" de la Definición de la tesis.
-/
inductive InClosure {P Agt : Type} : ATLForm P Agt → ATLForm P Agt → Prop
  -- 1. La fórmula original pertenece a su propia clausura
  | self (phi : ATLForm P Agt) : InClosure phi phi

  -- Subfórmulas directas (simplificado para ilustrar la idea de "subfórmulas")
  | sub_neg {phi psi : ATLForm P Agt} : InClosure phi (ATLForm.neg psi) → InClosure phi psi
  | sub_and_left {phi f g : ATLForm P Agt} : InClosure phi (ATLForm.and f g) → InClosure phi f
  | sub_and_right {phi f g : ATLForm P Agt} : InClosure phi (ATLForm.and f g) → InClosure phi g

  -- 2. Si ⟨⟨A⟩⟩ ◯ ψ ∈ cl(φ), entonces ¬⟨⟨A⟩⟩ ◯ ψ ∈ cl(φ)
  | next_neg {phi A psi} :
      InClosure phi (ATLForm.ax A psi) →
      InClosure phi (ATLForm.neg (ATLForm.ax A psi))

  -- 3. Si ¬⟨⟨A⟩⟩ □ ψ ∈ cl(φ), entonces ⟨⟨A⟩⟩ □ ψ ∈ cl(φ)
  | box_pos {phi A psi} :
      InClosure phi (ATLForm.neg (ATLForm.ag A psi)) →
      InClosure phi (ATLForm.ag A psi)

  -- 4. Si ⟨⟨A⟩⟩ ψ1 U ψ2 ∈ cl(φ), entonces ¬⟨⟨A⟩⟩ ψ1 U ψ2 ∈ cl(φ)
  | until_neg {phi A f g} :
      InClosure phi (ATLForm.au A f g) →
      InClosure phi (ATLForm.neg (ATLForm.au A f g))

  -- 5. Si ¬⟨⟨A⟩⟩ ψ1 U ψ2 ∈ cl(φ), entonces ⟨⟨A⟩⟩ ◯ (ψ1 U ψ2) ∈ cl(φ)
  | until_next {phi A f g} :
      InClosure phi (ATLForm.neg (ATLForm.au A f g)) →
      InClosure phi (ATLForm.ax A (ATLForm.au A f g))

  -- 6. Si ψ ∈ cl(φ), entonces su forma normal ~ψ ∈ cl(φ)
  | normal_form {phi psi} :
      InClosure phi psi →
      InClosure phi (sim psi)
