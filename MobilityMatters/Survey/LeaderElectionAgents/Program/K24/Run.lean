module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Defs
public import MobilityMatters.Techniques.GraphDFS.IDDFSRun

@[expose] public section

/-!
# The K24 program: the abstract synchronous run, the clock and the away discipline
(hub task 2006, contract file (g))

`KRun` is a synchronous run of `rule` (`Defs.lean`) on a port-labelled graph without loops, from
the start where every record is `{}`, with `k = n` agents of distinct labels below `k + k²` (the
label space `powTeam 2`), as `IDDFS.IRun` and `MisAgents.Program.DRun`.

This file proves the phase facts every later lemma uses:

* the step never touches the round counter (`step_rd`); the rule adds one except at a frozen
  agent (a non-candidate or the leader: `rule_rd`); a frozen agent stays frozen and never moves
  (`step_frozen`, `KRun.frozen_succ`, `KRun.frozen_le`);
* **the clock** (`KRun.rd_eq`): an agent that is not frozen in round `t` has `rd = t`, so all
  agents agree on the slot `t % 3`;
* **the away discipline** (`AwayOK`, `KRun.away_ok`): in round `t`, an agent is away only if it
  is a global walker (`gwalk`, `lose`, always away) or a candidate on a visit, and a candidate is
  on a visit only in slot 2.  So walkers deciding in slot 0 see every candidate at home.

| object | Lean name | status |
|---|---|---|
| the run (labels, positions, records) | `kobs`, `kout`, `KRun` | DEFINED |
| the step keeps the counter; the rule moves it unless frozen | `step_rd`, `rule_rd`, `rule_sts`, `rule_fst` | PROVED |
| a frozen agent stays frozen and stays put | `step_frozen`, `KRun.frozen_succ`, `KRun.frozen_le` | PROVED |
| the clock | `KRun.rd_eq` | PROVED |
| the away discipline is kept by a step | `step_ok` | PROVED |
| the away discipline in every round | `KRun.away_ok` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

/-! ## Frozen agents and walking statuses -/

/-- A **frozen** agent: a non-candidate or the leader (it stops counting rounds). -/
def Frozen (s : St) : Prop := s.sts = .nonc ∨ s.sts = .lead

/-- A walking status: away from home on the global walk. -/
def Sts.walk : Sts → Bool
  | .gwalk => true
  | .lose => true
  | _ => false

/-- **The away discipline** in a round of slot `sl`: an agent away from home is a global
walker, or a candidate on a visit in slot 2; a global walker is away. -/
def AwayOK (sl : ℕ) (s : St) : Prop :=
  (s.away = true → s.sts.walk = true ∨ (s.sts.cand = true ∧ sl = 2)) ∧
    (s.sts.walk = true → s.away = true)

theorem awayOK_of_false {sl : ℕ} {s : St} (ha : s.away = false) (hw : s.sts.walk = false) :
    AwayOK sl s :=
  ⟨fun h => by simp [ha] at h, fun h => by simp [hw] at h⟩

theorem awayOK_of_walk {sl : ℕ} {s : St} (ha : s.away = true) (hw : s.sts.walk = true) :
    AwayOK sl s :=
  ⟨fun _ => Or.inl hw, fun _ => ha⟩

theorem awayOK_of_visit {sl : ℕ} {s : St} (ha : s.away = true) (hc : s.sts.cand = true)
    (hsl : sl = 2) : AwayOK sl s :=
  ⟨fun _ => Or.inr ⟨hc, hsl⟩, fun _ => ha⟩

/-- An agent that is neither a walker nor a candidate is at home. -/
theorem AwayOK.away_false {sl : ℕ} {s : St} (h : AwayOK sl s) (hw : s.sts.walk = false)
    (hc : s.sts.cand = false) : s.away = false := by
  cases ha : s.away
  · rfl
  · rcases h.1 ha with h' | ⟨h', -⟩
    · rw [hw] at h'
      exact absurd h' (by decide)
    · rw [hc] at h'
      exact absurd h' (by decide)

/-! ## The parts of a step -/

section steps

variable (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : St) (O : Multiset (ℕ × St))

theorem dispStep_rd : (dispStep deg arr x s O).1.rd = s.rd := by
  dsimp only [dispStep]
  split_ifs
  · rfl
  · split <;> rfl

theorem dispStep_away : (dispStep deg arr x s O).1.away = s.away := by
  dsimp only [dispStep]
  split_ifs
  · rfl
  · split <;> rfl

theorem dispStep_walk (h : s.sts.walk = false) : (dispStep deg arr x s O).1.sts.walk = false := by
  dsimp only [dispStep]
  split_ifs
  · rfl
  · split <;> exact h

theorem atNbr_rd : (atNbr deg x s O).rd = s.rd := by
  unfold atNbr
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

theorem atNbr_walk (h : s.sts.walk = false) : (atNbr deg x s O).sts.walk = false := by
  unfold atNbr
  split_ifs
  · rfl
  · split
    · exact h
    · split_ifs
      · exact h
      · rfl
      · exact h

theorem candHome_rd : (candHome deg x s O).rd = s.rd := by
  unfold candHome
  split_ifs <;> rfl

theorem candHome_away : (candHome deg x s O).away = s.away := by
  unfold candHome
  split_ifs <;> rfl

theorem candHome_walk (h : s.sts.walk = false) : (candHome deg x s O).sts.walk = false := by
  unfold candHome
  split_ifs
  · rfl
  · exact h

theorem comeBack_walk (t : St) (h : t.sts.walk = false) : (comeBack s t).sts.walk = false := by
  unfold comeBack
  split_ifs <;> first
    | rfl
    | exact h

theorem candStep_rd : (candStep deg arr x s O).1.rd = s.rd := by
  dsimp only [candStep]
  split_ifs <;> first
    | rfl
    | simp [comeBack, atNbr_rd, candHome_rd, resident]

theorem loseStep_rd : (loseStep s).1.rd = s.rd := by
  unfold loseStep
  split <;> rfl

theorem walkStep_rd : (walkStep deg arr x s O).1.rd = s.rd := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_rd _
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- A candidate's step keeps the away discipline. -/
theorem candStep_ok {sl : ℕ} (hc : s.sts.cand = true) (h : AwayOK sl s) (hsl : s.rd % 3 = sl) :
    AwayOK ((sl + 1) % 3) (candStep deg arr x s O).1 := by
  have hw : s.sts.walk = false := by
    cases hs : s.sts <;> simp_all [Sts.cand, Sts.walk]
  dsimp only [candStep]
  split_ifs
  · exact awayOK_of_false rfl (comeBack_walk s _ (atNbr_walk deg x s O hw))
  · exfalso
    rename_i ha hb
    rcases h.1 ha with h' | ⟨-, h'⟩
    · rw [hw] at h'
      exact absurd h' (by decide)
    · omega
  · exact awayOK_of_walk rfl rfl
  · exact awayOK_of_false (by simpa [resident] using ‹¬ s.away = true›) hw
  · exact awayOK_of_visit rfl hc (by omega)
  · exact awayOK_of_false (by simpa [resident] using ‹¬ s.away = true›) rfl
  · exact awayOK_of_visit rfl hc (by omega)
  · exact awayOK_of_false (by simpa [resident] using ‹¬ s.away = true›) hw
  · exact awayOK_of_false
      (by rw [candHome_away]; simpa [resident] using ‹¬ s.away = true›)
      (candHome_walk deg x (resident deg O s) O hw)

/-- A walker's way home keeps the away discipline. -/
theorem loseStep_ok {sl : ℕ} (h : s.sts = .lose ∧ s.away = true) : AwayOK sl (loseStep s).1 := by
  unfold loseStep
  split
  · exact awayOK_of_walk h.2 (by simp [h.1, Sts.walk])
  · exact awayOK_of_false rfl rfl

/-- A global walker's step keeps the away discipline. -/
theorem walkStep_ok {sl : ℕ} (h : s.sts = .gwalk ∧ s.away = true) :
    AwayOK sl (walkStep deg arr x s O).1 := by
  dsimp only [walkStep]
  split_ifs
  · exact loseStep_ok _ ⟨rfl, h.2⟩
  · exact awayOK_of_false rfl rfl
  · split
    · exact awayOK_of_walk h.2 (by simp [h.1, Sts.walk])
    · split
      · exact awayOK_of_walk h.2 (by simp [h.1, Sts.walk])
      · exact awayOK_of_walk h.2 (by simp [h.1, Sts.walk])

end steps

/-! ## One step -/

section step

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

/-- **The step never touches the round counter.** -/
theorem step_rd : (step deg arr me O).1.rd = me.2.rd := by
  unfold step
  split
  · split_ifs
    · exact dispStep_rd _ _ _ _ _
    · rfl
  · exact candStep_rd _ _ _ _ _
  · exact candStep_rd _ _ _ _ _
  · rfl
  · split_ifs <;> rfl
  · split_ifs
    · exact walkStep_rd _ _ _ _ _
    · rfl
  · split_ifs
    · exact loseStep_rd _
    · rfl

/-- **A frozen agent stays frozen and stays put.** -/
theorem step_frozen (h : Frozen me.2) :
    Frozen (step deg arr me O).1 ∧ (step deg arr me O).2 = .stay ∧
      (step deg arr me O).1.away = me.2.away := by
  rcases h with h | h
  · have hs : step deg arr me O = (resident deg O me.2, .stay) := by
      unfold step
      rw [h]
    rw [hs]
    exact ⟨Or.inl h, rfl, rfl⟩
  · have hs : step deg arr me O =
        (if me.1 < (resident deg O me.2).mx then { resident deg O me.2 with sts := .nonc }
         else resident deg O me.2, .stay) := by
      unfold step
      rw [h]
    rw [hs]
    split_ifs
    · exact ⟨Or.inl rfl, rfl, rfl⟩
    · exact ⟨Or.inr h, rfl, rfl⟩

/-- **The away discipline is kept by a step** (the slot of an agent that is not frozen is its
counter modulo 3). -/
theorem step_ok {sl : ℕ} (h : AwayOK sl me.2) (hsl : ¬ Frozen me.2 → me.2.rd % 3 = sl) :
    AwayOK ((sl + 1) % 3) (step deg arr me O).1 := by
  cases hst : me.2.sts with
  | init =>
    have hw : me.2.sts.walk = false := by rw [hst]; rfl
    have hna : me.2.away = false := h.away_false hw (by rw [hst]; rfl)
    simp only [step, hst]
    split_ifs
    · exact awayOK_of_false (by rw [dispStep_away]; exact hna)
        (dispStep_walk _ _ _ _ _ hw)
    · exact awayOK_of_false hna hw
  | survey =>
    simp only [step, hst]
    exact candStep_ok _ _ _ _ _ (by rw [hst]; rfl) h (hsl (by simp [Frozen, hst]))
  | sched =>
    simp only [step, hst]
    exact candStep_ok _ _ _ _ _ (by rw [hst]; rfl) h (hsl (by simp [Frozen, hst]))
  | nonc =>
    have hna : me.2.away = false := h.away_false (by rw [hst]; rfl) (by rw [hst]; rfl)
    simp only [step, hst]
    exact awayOK_of_false hna (by simp [resident, hst, Sts.walk])
  | lead =>
    have hna : me.2.away = false := h.away_false (by rw [hst]; rfl) (by rw [hst]; rfl)
    simp only [step, hst]
    split_ifs
    · exact awayOK_of_false hna rfl
    · exact awayOK_of_false hna (by simp [resident, hst, Sts.walk])
  | gwalk =>
    have ha : me.2.away = true := h.2 (by rw [hst]; rfl)
    simp only [step, hst]
    split_ifs
    · exact walkStep_ok _ _ _ _ _ ⟨hst, ha⟩
    · exact awayOK_of_walk ha (by rw [hst]; rfl)
  | lose =>
    have ha : me.2.away = true := h.2 (by rw [hst]; rfl)
    simp only [step, hst]
    split_ifs
    · exact loseStep_ok _ ⟨hst, ha⟩
    · exact awayOK_of_walk ha (by rw [hst]; rfl)

/-- The rule changes only the counter of the step's record. -/
theorem rule_fst :
    (rule deg arr me O).1 = { (step deg arr me O).1 with rd := (rule deg arr me O).1.rd } := by
  unfold rule
  dsimp only
  split_ifs <;> rfl

/-- The status after the rule is the status after the step. -/
theorem rule_sts : (rule deg arr me O).1.sts = (step deg arr me O).1.sts := by
  rw [rule_fst]

/-- The action of the rule is the action of the step. -/
theorem rule_act : (rule deg arr me O).2 = (step deg arr me O).2 := rfl

/-- **The rule moves the counter on** unless the step's record is frozen. -/
theorem rule_rd (h : ¬ Frozen (step deg arr me O).1) : (rule deg arr me O).1.rd = me.2.rd + 1 := by
  unfold rule
  dsimp only
  split_ifs with hc
  · exact absurd hc h
  · rfl

end step

/-! ## The run -/

variable {n D k : ℕ}

/-- What an agent reads of the co-located agents: their labels and records. -/
noncomputable def kobs (lab : Fin k → ℕ) (pos : Fin k → Fin n) (rc : Fin k → St) (i : Fin k) :
    Multiset (ℕ × St) :=
  (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i)).val.map (fun a => (lab a, rc a))

/-- The outcome of the rule for the agent `i`. -/
noncomputable def kout (G : PortGraph (Fin n) D) (lab : Fin k → ℕ) (pos : Fin k → Fin n)
    (rc : Fin k → St) (i : Fin k) : St × AgentAct ℕ :=
  rule (G.degree (pos i)) (rv G (pos i)) (lab i, rc i) (kobs lab pos rc i)

/-- **A synchronous run of the K24 rule** from the start where every record is `{}`, with no
faults, on a port graph with no loops, `k = n` agents with distinct labels below `k + k²`. -/
structure KRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  rc : ℕ → Fin k → St
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabk : ∀ a, lab a < k + k ^ 2
  hstep : ∀ t i,
    pos (t + 1) i = mv G (pos t i) (kout G lab (pos t) (rc t) i).2 ∧
    rc (t + 1) i = (kout G lab (pos t) (rc t) i).1
  hinit : ∀ i, rc 0 i = {}
  hloop : ∀ v q, q < G.degree v → nb G v q ≠ v
  hkn : k = n
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace KRun

variable (R : KRun n D k)

/-- The step of the record. -/
theorem rc_succ (t : ℕ) (i : Fin k) : R.rc (t + 1) i = (kout R.G R.lab (R.pos t) (R.rc t) i).1 :=
  (R.hstep t i).2

/-- The step of the position. -/
theorem pos_succ (t : ℕ) (i : Fin k) :
    R.pos (t + 1) i = mv R.G (R.pos t i) (kout R.G R.lab (R.pos t) (R.rc t) i).2 :=
  (R.hstep t i).1

/-- **A frozen agent stays frozen, at home, and stays put.** -/
theorem frozen_succ {t : ℕ} {i : Fin k} (h : Frozen (R.rc t i)) :
    Frozen (R.rc (t + 1) i) ∧ R.pos (t + 1) i = R.pos t i ∧
      (R.rc (t + 1) i).away = (R.rc t i).away := by
  have hf := step_frozen (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
    (kobs R.lab (R.pos t) (R.rc t) i) h
  refine ⟨?_, ?_, ?_⟩
  · rw [R.rc_succ]
    unfold kout Frozen
    rw [rule_sts]
    exact hf.1
  · rw [R.pos_succ]
    unfold kout
    rw [rule_act, hf.2.1]
    rfl
  · rw [R.rc_succ]
    unfold kout
    rw [rule_fst]
    exact hf.2.2

/-- A frozen agent stays frozen and stays put in every later round. -/
theorem frozen_le {t : ℕ} {i : Fin k} (h : Frozen (R.rc t i)) :
    ∀ s, t ≤ s → Frozen (R.rc s i) ∧ R.pos s i = R.pos t i := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2, -⟩ := R.frozen_succ ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- **The clock**: an agent that is not frozen in round `t` counts `t`. -/
theorem rd_eq : ∀ (t : ℕ) (i : Fin k), ¬ Frozen (R.rc t i) → (R.rc t i).rd = t
  | 0, i, _ => by rw [R.hinit]
  | t + 1, i, h => by
    have h0 : ¬ Frozen (R.rc t i) := fun hf => h (R.frozen_succ hf).1
    have hs : ¬ Frozen (step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
        (kobs R.lab (R.pos t) (R.rc t) i)).1 := by
      intro hf
      apply h
      rw [R.rc_succ]
      unfold kout Frozen
      rw [rule_sts]
      exact hf
    rw [R.rc_succ]
    unfold kout
    rw [rule_rd _ _ _ _ hs]
    exact congrArg (· + 1) (rd_eq t i h0)

/-- **The away discipline in every round.** -/
theorem away_ok : ∀ (t : ℕ) (i : Fin k), AwayOK (t % 3) (R.rc t i)
  | 0, i => by
    rw [R.hinit]
    exact awayOK_of_false rfl rfl
  | t + 1, i => by
    have hs := step_ok (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i) (away_ok t i)
      (fun hf => by
        show (R.rc t i).rd % 3 = t % 3
        rw [R.rd_eq t i hf])
    have e : (t % 3 + 1) % 3 = (t + 1) % 3 := by omega
    rw [e] at hs
    rw [R.rc_succ]
    unfold kout
    rw [rule_fst]
    exact hs

/-- A candidate is at home in the rounds of slots 0 and 1. -/
theorem cand_home {t : ℕ} {i : Fin k} (hc : (R.rc t i).sts.cand = true) (hsl : t % 3 ≠ 2) :
    (R.rc t i).away = false := by
  cases ha : (R.rc t i).away
  · rfl
  · rcases (R.away_ok t i).1 ha with h' | ⟨-, h'⟩
    · have hw : (R.rc t i).sts.walk = false := by
        cases hs : (R.rc t i).sts <;> simp_all [Sts.cand, Sts.walk]
      rw [hw] at h'
      exact absurd h' (by decide)
    · exact absurd h' hsl

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
