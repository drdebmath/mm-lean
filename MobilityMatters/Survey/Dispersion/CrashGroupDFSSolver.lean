module

public import MobilityMatters.Survey.Dispersion.CrashGroupDFS
public import MobilityMatters.Survey.Dispersion.Models.Crash
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.MemoryFacts
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# The crash-tolerant group DFS in the generated model of `dispersion` / `crash`

Hub task 418 (split, 20 Nov 2026).  The engine runs of `CrashGroupDFS.cgProgram` on an admitted
instance of the variant `crash` (`axes_crash`: synchronous, unique labels, `k ≤ n`, connected
topology, at most one crash) with a **rooted** start are `CrashGroupDFS.CRun`s; hence
`cg_solves` and `cg_time_le` from `CRun.disperses`.  `cg_bits_le` is the memory of the program:
one state, five data values and the port register.

| source | Lean name | status |
|---|---|---|
| the crash-tolerant group DFS as a uniform algorithm of `axes_crash` | `cgAlg` | DEFINED |
| engine runs on admitted rooted instances meet the dispersion goal (via `CRun.disperses`, hub task 498) | `cg_solves` | PROVED |
| time ≤ `2·min(2m, min(kD, k²)) + 8`, uniform | `cg_time_le` | PROVED |
| memory: one state, five data values, the port register | `cg_bits_le` | PROVED |

Rooted starts only: the hypothesis `Graphs.Rooted w.start` is the instance class of the source
algorithm (the #202 rooted-start ruling); arbitrary starts are not formalised here.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGroupDFSSolver

open MobilityMatters.Survey.Dispersion.EngineMask
open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CrashGroupDFS

/-- The uniform algorithm of the crash-tolerant group DFS for the axes of the variant `crash`. -/
noncomputable def cgAlg : (partsOf axes_crash familyGoal).UniformAlgo :=
  ⟨cgProgram, fun hc => cgProgram_admissible axes_crash (by decide)
    (cast (communicationOf_isNone _) hc)⟩

/-- The uniform program instantiated with the team size. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := cgProgram.runProgram k

/-- An engine execution of the crash-tolerant group DFS. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- The position in an engine execution. -/
def ePos {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1

/-- The visible memory in an engine execution. -/
def eLt {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) : CMem w.D := (e.conf t i).1.2

/-- The engine view before the round's computation. -/
noncomputable def eView {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) :
    Graphs.AgentsRound.AgentSnap (Fin (P k).agents) (CMem w.D) (Fin w.D) ℕ ℕ :=
  (graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i

/-- All co-located agents remain visible, including a crashed agent. -/
noncomputable def eO {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) : Multiset (CMem w.D) :=
  (collapseView (eView e t i)).others

/-- Engine motion is port motion (UniformRotorSolver, copied to avoid a new import). -/
theorem cg_sys_move {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (act : Graphs.AgentsRound.AgentAct (Fin w.D)) :
    (graphAgentSystem w p).move env c i act = UniformRotor.moveTo (maskG w.G) (c i).1 act := by
  cases act <;> rfl

/-- The abstract observations are exactly the co-located visible memories. -/
theorem mem_eO {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) (m : CMem w.D) :
    m ∈ eO e t i ↔ ∃ a, a ≠ i ∧ ePos e t a = ePos e t i ∧ eLt e t a = m := by
  unfold eO collapseView
  simp only [Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and, id]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, hx⟩
    rw [hx] at ha
    exact ⟨a, (GraphFacts.look_others_some (P k) _ _ i a m).1 ha⟩
  · rintro ⟨a, h⟩
    exact ⟨_, ⟨a, (GraphFacts.look_others_some (P k) _ _ i a m).2 h⟩, rfl⟩

/-- Settling or waiting preserves the label. -/
theorem settleOrWait_label (D : ℕ) (p : Bool) (me : CMem D) (O : Multiset (CMem D)) :
    (settleOrWait D p me O).1.label = me.label := by
  unfold settleOrWait
  split <;> rfl

/-- Every branch of the group rule preserves the label. -/
theorem crule_label (D deg : ℕ) (arr : Fin D → Fin D) (me : CMem D)
    (O : Multiset (CMem D)) : (crule D deg arr me O).1.label = me.label := by
  unfold crule
  split
  · rfl
  · split
    · exact settleOrWait_label _ _ _ _
    · split <;> rfl
  · split
    · exact settleOrWait_label _ _ _ _
    · split
      · split <;> rfl
      · rfl

/-- Replacing a label by its current value changes no memory. -/
theorem light_with_label {D : ℕ} (m : CMem D) (l : Option ℕ) (h : m.label = l) :
    ({ m with label := l } : CMem D) = m := by
  cases m; cases h; rfl

/-- One synchronous engine step is precisely the abstract crash-group rule. -/
theorem engine_step {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = UniformRotor.moveTo (maskG w.G) (ePos e t i)
        (crule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i =
        (crule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).1 := by
  unfold RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (P k)).move (e.adv t) (fun j => (e.conf t j).1) i
        (crule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i) (eO e t i)).2,
        ({ (crule w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i)
            (eO e t i)).1 with label := (eLt e t i).label } : CMem w.D)), (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  constructor
  · change (e.conf (t + 1) i).1.1 = _
    rw [hs, cg_sys_move]
    rfl
  · change (e.conf (t + 1) i).1.2 = _
    rw [hs]
    exact light_with_label _ _ (crule_label _ _ _ _ _)

/-- Connectedness transfers to the port graph (UniformRotorSolver). -/
theorem cg_padj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (UniformRotor.PAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

/-- The crash data of the model has at most one crashed agent, all outside the good team. -/
theorem cg_faults_of_ok (w : GraphAgentInstance) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hok : (partsOf axes_crash familyGoal).execOk axes_crash w h e) :
    ∃ d : CrashData e, d.crashed.Subsingleton ∧
      ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.team) (w := w) := by
  obtain ⟨d, hat, hgood⟩ : ∃ d : CrashData e, AtMostFaulty 1 d.crashed ∧
      ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.team) (w := w) := hok.1
  refine ⟨d, ?_, hgood⟩
  obtain ⟨hfin, hcard⟩ := hat
  exact (Set.ncard_le_one hfin).1 hcard

/-- An admitted rooted engine execution is an abstract crash-group DFS run. -/
noncomputable def toCRun (w : GraphAgentInstance)
    (hw : (partsOf axes_crash familyGoal).instanceOk axes_crash w)
    (hr : Graphs.Rooted w.start) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (partsOf axes_crash familyGoal).initialConf w (P w.team) h)
    (d : CrashData e) (hsub : d.crashed.Subsingleton) : CRun w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := ePos e
  lt := eLt e
  O := eO e
  hO := mem_eO e
  crashed := d.crashed
  hsub := hsub
  tc := d.crashAt
  hstep := by
    intro t i hf
    refine engine_step e t i ?_ (by rw [hsync t]; trivial)
    by_cases hi : i ∈ d.crashed
    · exact (d.crashes i hi).1 t (hf.resolve_left (not_not.2 hi))
    · exact d.correct t i hi
  hfrozen := by
    intro t i hi ht
    have hh := (d.crashes i hi).2 t ht
    exact ⟨congrArg (fun c => c.1.1) hh, congrArg (fun c => c.1.2) hh⟩
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlab0 := by
    intro i
    unfold eLt; rw [h0]
    rfl
  hinit := by
    intro i
    unfold eLt; rw [h0]
    exact ⟨rfl, rfl⟩
  root := w.start ⟨0, w.hteam⟩
  hroot := by
    intro i
    unfold ePos; rw [h0]
    exact hr _ _
  hk := by rw [h]; exact w.hteam
  hconn := cg_padj_of_connected w (hw.2.2.2.2.2.2.1 trivial)

/-- Transfer the abstract dispersion theorem to the model's good agents and edge measure.
The abstract theorem is supplied by sibling task 498; this bridge adds no assumption.
Sources: Pattanayak2021Tolerating, Definition 2.1 and rooted starts, p. 3;
Chand2023FaultTolerant, Theorem 5.6, p. 7. GA-budget and GA-crash-vis apply.

Source → Lean name → status:
* Abstract `CRun.disperses` (#498) → `cg_run_final`, `cg_solves`, `cg_time_le` →
  PROVED (the abstract theorem `CRun.disperses` is proved, #498).
* The program's one state, five data values, and port register → `cg_bits_le` → PROVED.
The time bound is transferred from the abstract traversal theorem, with handshaking
converting its degree sum to the edge measure; it is not assumed by the engine. -/
theorem cg_run_final (w : GraphAgentInstance)
    (hw : (partsOf axes_crash familyGoal).instanceOk axes_crash w)
    (hr : Graphs.Rooted w.start) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (htime : (timingOf axes_crash.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes_crash familyGoal).initialConf w (P w.team) h)
    (hok : (partsOf axes_crash familyGoal).execOk axes_crash w h e) :
    ∃ T, T ≤ 2 * min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)) + 8 ∧
      (∀ a b, a ∈ goodTeamOf (p := P w.team) (w := w) →
        b ∈ goodTeamOf (p := P w.team) (w := w) → a ≠ b → ePos e T a ≠ ePos e T b) ∧
      ∀ t, T ≤ t → ∀ a, a ∈ goodTeamOf (p := P w.team) (w := w) →
        ePos e t a = ePos e T a := by
  obtain ⟨d, hsub, hgood⟩ := cg_faults_of_ok w h e hok
  let R := toCRun w hw hr h e htime h0 d hsub
  have hkn : (P w.team).agents ≤ w.n := by
    rw [h]
    exact hw.1.2
  obtain ⟨T, hT, hd, hs⟩ := R.disperses hkn
  have hbound : T ≤ 2 * min (∑ v, w.G.degree v)
      (min (w.team * w.D) (w.team * w.team)) + 8 := by
    simpa only [R, toCRun, h, maskG_degree] using hT
  refine ⟨T, hbound.trans ?_, ?_, ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (min_le_min (GraphFacts.sum_degree_le w) le_rfl)) 8
  · intro a b ha hb hab
    exact hd a b (fun hac => hgood a hac ha) (fun hbc => hgood b hbc hb) hab
  · intro t ht a ha
    exact hs t ht a (fun hac => hgood a hac ha)

/-- The bound holds uniformly over admitted synchronous executions. -/
theorem cg_timeBound (w : GraphAgentInstance)
    (hw : (partsOf axes_crash familyGoal).instanceOk axes_crash w)
    (hr : Graphs.Rooted w.start) (h : (P w.team).agents = w.team) :
    (partsOf axes_crash familyGoal).TimeBound axes_crash
      ((partsOf axes_crash familyGoal).uniformRun (axes := axes_crash)
        (goal := familyGoal) (epochs := false) cgAlg () w.team).1 w h
      (2 * min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)) + 8) := by
  intro e htime h0 hok
  obtain ⟨T, hT, hd, hs⟩ := cg_run_final w hw hr h e htime h0 hok
  exact ⟨T, by omega, hd, hs⟩

/-- **The crash-tolerant group DFS meets the goal** on every admitted instance of the variant
`crash` with a rooted start (the good agents end on pairwise distinct nodes and stay there). -/
theorem cg_solves (w : GraphAgentInstance)
    (hw : (partsOf axes_crash familyGoal).instanceOk axes_crash w)
    (hr : MobilityMatters.Graphs.Rooted w.start) :
    (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).Solves cgAlg w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes_crash familyGoal).graphTask axes_crash
    ((partsOf axes_crash familyGoal).uniformRun (axes := axes_crash)
      (goal := familyGoal) (epochs := false) cgAlg () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent cgProgram cgAlg.2 w.team,
    (partsOf axes_crash familyGoal).regBoundedOn_of_not_usesReg axes_crash w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, _, hd, hs⟩ := cg_run_final w hw hr h e htime h0 hok
  exact ⟨T, hd, hs⟩

/-- **The time bound**: at most `2 min (2 m) (min (k D) (k²)) + 8` rounds on every admitted
instance with a rooted start, and it is a uniform bound over the admitted runs. -/
theorem cg_time_le (w : GraphAgentInstance)
    (hw : (partsOf axes_crash familyGoal).instanceOk axes_crash w)
    (hr : MobilityMatters.Graphs.Rooted w.start) :
    (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).time cgAlg w ≤
        2 * min (2 * instanceEdges w) (min (w.team * w.D) (w.team * w.team)) + 8 ∧
      (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).timeBounded cgAlg w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT := cg_timeBound w hw hr hag
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

/-- **The memory**: at most `⌈log₂ (5 (D + 1))⌉` bits, one state, five data values and the port
register (the label is charged by `composeTCounted`, not here). -/
theorem cg_bits_le (w : GraphAgentInstance) :
    (composeU axes_crash familyGoal false (partsOf axes_crash familyGoal)).bits cgAlg w ≤
      Nat.clog 2 (5 * (w.D + 1)) := by
  change (partsOf axes_crash familyGoal).instanceBits axes_crash w (cgProgram.runProgram w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes_crash familyGoal).registerBits_of_not_usesReg axes_crash w
    (cgProgram.runProgram w.team) rfl, Nat.add_zero]
  change (knowledgeOf axes_crash.knowledge).control _ _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ (by decide)]
  apply Nat.clog_mono_right
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_option, Fintype.card_fin]
  show 1 * (5 * (w.D + 1)) ≤ 5 * (w.D + 1)
  omega

end MobilityMatters.Survey.Dispersion.CrashGroupDFSSolver
