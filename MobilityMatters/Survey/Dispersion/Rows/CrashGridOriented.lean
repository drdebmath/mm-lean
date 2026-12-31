module

public import MobilityMatters.Survey.Dispersion.CrashGridOriented.Team
public import MobilityMatters.Survey.Dispersion.Models.CrashGridOriented
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask
public import MobilityMatters.Formalization.Bound.Dispersion.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

@[expose] public section

/-!
# The rows of the variant `crash_grid_oriented` of `dispersion` (hub task 6076)

Over the generated model `model_crash_grid_oriented` (synchronous, unique labels in `[0, k)`,
`k ≤ n`, arbitrary start, square grid with a local straight-through rule, crash faults with budget
one), exactly as bound in `Formalization/Bound/Dispersion/CrashGridOriented.lean`.

| Source | Lean name | Status |
|---|---|---|
| [Banerjee2024UnorientedGrids] Thm 1 (§4, p. 7): `O(log n)` bits, `O(√n)` rounds | `obligation_Banerjee2024UnorientedGrids_crash_grid_oriented_0_at_model` | PROVED (own algorithm, `f = 1`) |
| [Banerjee2025OrientedGridsFT] Thm 1 (p. 8): `O(log n)` bits, `O(√n)` rounds | `obligation_Banerjee2025OrientedGridsFT_crash_grid_oriented_1_at_model` | PROVED (own algorithm, `f = 1`) |
| survey optimality, memory: the row above and `Ω(log k)` ([Kshemkalyani2020Grids] Thm 1.2) | `obligation_optimal_memory_crash_grid_oriented_at_model` | PROVED (the lower half is `CrashGridLabelSymmetry.needsOmega_log`) |
| engine bridge (no source): an admitted run is a `TRun` | `engine_step`, `toRun` | PROVED |
| engine bridge: goal, time, memory | `solves`, `time_le`, `bits_le` | PROVED |

**The program** (`prog`; its rule is `CrashGridWalk.rule`, its correctness theorem
`CrashGridWalk.TRun.disperses`) has one control state and keeps its memory in the register.  Time
`≤ CT · √n + CT` rounds, memory `≤ CM · log₂ n + CM` bits plus the identifier charge `⌈log₂ k⌉`.

**Declared deviations**
* The program is **not** the algorithm of either source; the rows assert that an algorithm with
  these bounds exists.
* GA-budget: the model admits at most one crash (`crashes := 1`), the sources any number.  The
  abstract theorem `TRun.disperses` bounds no number of crashes, but only the model's rows are
  claimed.
* GA-crash-vis: a crashed agent stays visible with its memory frozen, the sources' robots vanish.
* The goal is stabilisation of the good agents; the sources also ask for termination.
* The model gives the straight-through rule only as an existing local rule, so the program tries
  every table on ports `0 … 3`.  This makes the constants `CT` and `CM` very large.
* The `Ω(log k)` half rests on the identifier charge of the counted model, not on the source's
  counting argument.  Labels are in `[0, k)`, a narrower range than the sources'.

Non-vacuity: `oneInst_ok` (the grid with one node and one agent is admitted).
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The helper files are `CrashGridOriented/Walk.lean` (walks on the grid), `Tour.lean` (the rule for
one agent) and `Team.lean` (the team); this file has the engine bridge and the rows.
-/

/-! ## The engine bridge and the rows -/

namespace MobilityMatters.Survey.Dispersion.RowsCrashGridOriented

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.EngineMask
open MobilityMatters.Survey.Dispersion.CrashGridWalk

attribute [local irreducible] wdOf Wd.code mu obO

/-- The light of the program: one data value and a register. -/
abbrev Lt (D : ℕ) : Type := GraphAgentMem 1 D ℕ

/-- The light that holds the memory `W`; the entry field is not used. -/
def ltOf {D : ℕ} (l : Option ℕ) (W : Wd) : Lt D := ⟨⟨none, 0⟩, l, W.code⟩

/-- The memory and the label a light shows. -/
def rd {D : ℕ} (m : Lt D) : Wd × ℕ := (wdOf m.reg, m.label.getD 0)

/-- The reverse ports of the view as numbers. -/
def arr {D : ℕ} (a : Fin D → Fin D) (p : ℕ) : ℕ := if h : p < D then (a ⟨p, h⟩).val else p

/-- The action of a port number. -/
def actOf (D : ℕ) : Option ℕ → AgentAct (Fin D)
  | none => .stay
  | some p => if h : p < D then .leave ⟨p, h⟩ else .stay

/-- One round of the program: the new memory and the port. -/
noncomputable def cp {D : ℕ} (deg : ℕ) (a : Fin D → Fin D) (m : Lt D) (O : Multiset (Lt D)) :
    Wd × Option ℕ :=
  mu deg (arr a) (rd m).1 (obO (rd m).1.M.x (rd m).2 (O.map rd))

/-- **The uniform program**: one control state, one data value, and the register. -/
noncomputable def prog : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ltOf none ⟨Rg0, 0, 0, 0⟩
  compute := fun D s v => (s, ltOf v.own.label (cp v.degree v.arrival v.own v.others).1,
    actOf D (cp v.degree v.arrival v.own v.others).2)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program run by a team of `k` agents. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := prog.runProgram k

/-- An engine execution. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- The position in an engine execution. -/
def ePos {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :
    Fin w.n := (e.conf t i).1.1

/-- The light in an engine execution. -/
def eLt {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :
    Lt w.D := (e.conf t i).1.2

/-- What the co-located agents show. -/
noncomputable def eO {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (P k).agents) : Multiset (Lt w.D) :=
  (collapseView ((graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i)).others

/-- A guarded map is a map after a filter. -/
theorem filterMap_ite {α β : Type*} (s : Multiset α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    s.filterMap (fun a => if p a then some (f a) else none) = (s.filter p).map f := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    by_cases h : p a
    · rw [Multiset.filterMap_cons_some _ _ _ (by simp only [h, ite_true]; rfl), ih,
        Multiset.filter_cons_of_pos _ h, Multiset.map_cons]
    · rw [Multiset.filterMap_cons_none _ _ (by simp [h]), ih, Multiset.filter_cons_of_neg _ h]

/-- The uniform view shows the co-located lights. -/
theorem eO_eq {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :
    eO e t i = (Finset.univ.filter fun a => a ≠ i ∧ ePos e t a = ePos e t i).val.map
      (eLt e t) := by
  have hf : (id ∘ ((graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i).others) =
      fun a => if a ≠ i ∧ ePos e t a = ePos e t i then some (eLt e t a) else none := by
    funext a
    show ((graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i).others a = _
    by_cases h1 : a ≠ i ∧ ePos e t a = ePos e t i
    · rw [ite_eq_left h1]
      exact (GraphFacts.look_others_some (P k) _ _ i a _).2 ⟨h1.1, h1.2, rfl⟩
    · rw [ite_eq_right h1]
      cases hx : ((graphAgentSystem w (P k)).look (e.adv t)
        (fun j => (e.conf t j).1) i).others a with
      | none => rfl
      | some m =>
        exact absurd ((GraphFacts.look_others_some (P k) _ _ i a m).1 hx) fun h => h1 ⟨h.1, h.2.1⟩
  show (Finset.univ.val.map ((graphAgentSystem w (P k)).look (e.adv t)
    (fun j => (e.conf t j).1) i).others).filterMap id = _
  rw [Multiset.filterMap_map, hf]
  exact filterMap_ite _ _ _

/-- The port numbers of the engine are those of `ngOf`. -/
theorem arr_eq (w : GraphAgentInstance) (v : Fin w.n) :
    arr ((maskG w.G).rev v) = (ngOf w.G).rv v := by
  funext p
  have hd := w.G.degree_le v
  unfold arr ngOf maskG
  by_cases h : p < w.G.degree v
  · simp [h, h.trans_le hd]
  · by_cases h2 : p < w.D <;> simp [h, h2]

/-- The move of the engine is that of `ngOf`. -/
theorem move_eq {w : GraphAgentInstance} {k : ℕ} (env : (graphAgentSystem w (P k)).Adv)
    (c : Fin (P k).agents → (graphAgentSystem w (P k)).Pos × (graphAgentSystem w (P k)).Light)
    (i : Fin (P k).agents) (o : Option ℕ) :
    (graphAgentSystem w (P k)).move env c i (actOf w.D o) =
      (match o with | none => (c i).1 | some p => (ngOf w.G).nb (c i).1 p : Fin w.n) := by
  cases o with
  | none => rfl
  | some p =>
    have hd := w.G.degree_le (c i).1
    by_cases h : p < w.D
    · have e : actOf w.D (some p) = .leave ⟨p, h⟩ := by simp [actOf, h]
      rw [e]; rfl
    · have e : actOf w.D (some p) = .stay := by simp [actOf, h]
      have h2 : ¬ p < w.G.degree (c i).1 := by omega
      rw [e]
      show (c i).1 = (ngOf w.G).nb (c i).1 p
      simp [ngOf, h2]

/-- **One engine round of an agent that follows the program.** -/
theorem engine_step {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (P k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (ePos e (t + 1) i, wdOf (eLt e (t + 1) i).reg) =
      mus (ngOf w.G) (obO (rd (eLt e t i)).1.M.x (rd (eLt e t i)).2 ((eO e t i).map rd))
        (ePos e t i, (rd (eLt e t i)).1) ∧
    ∃ W, eLt e (t + 1) i = ltOf (eLt e t i).label W := by
  unfold RelaxedExecution.FollowsStep at hf
  set c := cp (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i)) (eLt e t i)
    (eO e t i) with hc
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (P k)).move (e.adv t) (fun j => (e.conf t j).1) i (actOf w.D c.2),
        (ltOf (eLt e t i).label c.1 : Lt w.D)), (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  have h1 : ePos e (t + 1) i =
      (match c.2 with | none => ePos e t i | some p => (ngOf w.G).nb (ePos e t i) p) := by
    change (e.conf (t + 1) i).1.1 = _
    rw [hs]
    exact move_eq (e.adv t) (fun j => (e.conf t j).1) i c.2
  have h2 : eLt e (t + 1) i = ltOf (eLt e t i).label c.1 := by
    change (e.conf (t + 1) i).1.2 = _
    rw [hs]
  refine ⟨?_, _, h2⟩
  rw [h1, h2]
  show (_, wdOf (Wd.code c.1)) = _
  rw [wdOf_code, hc]
  unfold cp mus
  rw [arr_eq]
  rfl

/-- The crash data of the model. -/
theorem faults_of_ok (w : GraphAgentInstance) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hok : (partsOf axes_crash_grid_oriented familyGoal).execOk
      axes_crash_grid_oriented w h e) :
    ∃ d : CrashData e, ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.team) (w := w) := by
  obtain ⟨d, -, hgood⟩ : ∃ d : CrashData e, AtMostFaulty 1 d.crashed ∧
      ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.team) (w := w) := hok.1
  exact ⟨d, hgood⟩

/-- An agent follows the program in round `t`: it has not crashed. -/
def Fol {w : GraphAgentInstance} {k : ℕ} {e : Exec w k} (d : CrashData e) (t : ℕ)
    (i : Fin (P k).agents) : Prop := i ∈ d.crashed → t < d.crashAt i

/-- An agent that has not crashed follows the engine step. -/
theorem fol_step {w : GraphAgentInstance} {k : ℕ} {e : Exec w k} (d : CrashData e) {t : ℕ}
    {i : Fin (P k).agents} (h : Fol d t i) : e.FollowsStep t i := by
  by_cases hi : i ∈ d.crashed
  · exact (d.crashes i hi).1 t (h hi)
  · exact d.correct t i hi

/-- A crashed agent keeps its configuration. -/
theorem fol_not {w : GraphAgentInstance} {k : ℕ} {e : Exec w k} (d : CrashData e) {t : ℕ}
    {i : Fin (P k).agents} (h : ¬ Fol d t i) : e.conf (t + 1) i = e.conf t i := by
  unfold Fol at h
  push Not at h
  exact (d.crashes i h.1).2 t h.2

/-- **The light**: its entry field is empty, its label is the agent's, its register is a code. -/
theorem light_form (w : GraphAgentInstance) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (partsOf axes_crash_grid_oriented familyGoal).initialConf w (P w.team) h)
    (d : CrashData e) (t : ℕ) (i : Fin (P w.team).agents) :
    ∃ W, eLt e t i = ltOf (some (w.labels (Fin.cast h i))) W := by
  induction t with
  | zero => refine ⟨⟨Rg0, 0, 0, 0⟩, ?_⟩; unfold eLt; rw [h0]; rfl
  | succ t ih =>
    by_cases hf : Fol d t i
    · obtain ⟨W, hW⟩ := (engine_step e t i (fol_step d hf) (by rw [hsync]; trivial)).2
      obtain ⟨W', hW'⟩ := ih
      exact ⟨W, by rw [hW, hW']; rfl⟩
    · unfold eLt; rw [fol_not d hf]; exact ih

/-- **An admitted engine execution is an abstract run.** -/
noncomputable def toRun (w : GraphAgentInstance)
    (hw : (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w)
    (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (partsOf axes_crash_grid_oriented familyGoal).initialConf w (P w.team) h)
    (d : CrashData e) : TRun (ngOf w.G) (P w.team).agents where
  pos := ePos e
  mem := fun t i => wdOf (eLt e t i).reg
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlk := by
    intro i
    have h1 := Parts.instanceOk_labels_lt_team hw rfl (Fin.cast h i)
    omega
  fol := Fol d
  hfol := fun t i hf hi => by have := hf hi; omega
  hinit := by
    intro i
    have : eLt e 0 i = ltOf (some (w.labels (Fin.cast h i))) ⟨Rg0, 0, 0, 0⟩ := by
      unfold eLt; rw [h0]; rfl
    show wdOf (eLt e 0 i).reg = _
    rw [this]; exact wdOf_code _
  O := fun t i => (eO e t i).map rd
  hO := by
    intro t i
    show (eO e t i).map rd = _
    rw [eO_eq, Multiset.map_map]
    have hr : rd ∘ eLt e t = fun a => (wdOf (eLt e t a).reg, w.labels (Fin.cast h a)) := by
      funext a
      obtain ⟨W, hW⟩ := light_form w h e hsync h0 d t a
      show rd (eLt e t a) = _
      rw [hW]; rfl
    rw [hr]
    congr!
  hstep := by
    intro t i hf
    have := (engine_step e t i (fol_step d hf) (by rw [hsync]; trivial)).1
    obtain ⟨W, hW⟩ := light_form w h e hsync h0 d t i
    have h2 : (rd (eLt e t i)).2 = w.labels (Fin.cast h i) := by rw [hW]; rfl
    rw [h2] at this
    exact this
  hfro := by
    intro t i hf
    have := fol_not d hf
    exact ⟨congrArg (fun c => c.1.1) this, congrArg (fun c => wdOf c.1.2.reg) this⟩

/-- **The end of an admitted run**: the good agents are on distinct nodes and stay there. -/
theorem run_final (w : GraphAgentInstance)
    (hw : (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w)
    (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hsync : ∀ t, e.sched t = Set.univ)
    (h0 : e.conf 0 = (partsOf axes_crash_grid_oriented familyGoal).initialConf w (P w.team) h)
    (hok : (partsOf axes_crash_grid_oriented familyGoal).execOk axes_crash_grid_oriented w h e) :
    ∃ T, T ≤ CT * Nat.sqrt w.n + CT ∧
      (∀ a b, a ∈ goodTeamOf (p := P w.team) (w := w) →
        b ∈ goodTeamOf (p := P w.team) (w := w) → a ≠ b → ePos e T a ≠ ePos e T b) ∧
      ∀ t, T ≤ t → ∀ a, a ∈ goodTeamOf (p := P w.team) (w := w) → ePos e t a = ePos e T a := by
  obtain ⟨d, hgood⟩ := faults_of_ok w h e hok
  obtain ⟨N, F, φ, hc, hn⟩ := chart_of_ok hw.2.2.2.2.2.1
  have hk : (P w.team).agents ≤ (N + 1) ^ 2 := by rw [h, ← hn]; exact hw.1.2
  have hF : ∀ a, a ∈ goodTeamOf (p := P w.team) (w := w) → ∀ t, Fol d t a :=
    fun a ha t hi => absurd ha (hgood a hi)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hs1 : ∀ a b : Fin w.n, a = b := fun a b => Fin.ext (by omega)
    refine ⟨0, Nat.zero_le _, fun a b _ _ hab => absurd (Fin.ext (by omega)) hab,
      fun t _ a _ => hs1 _ _⟩
  · obtain ⟨h1, h2⟩ := (toRun w hw h e hsync h0 d).disperses hc hN hk
    refine ⟨TRun.TF N, ?_, fun a b ha hb hab => h1 a b (hF a ha) (hF b hb) hab,
      fun t ht a ha => h2 a (hF a ha) t ht⟩
    have : Nat.sqrt w.n = N + 1 := by rw [hn, sq, Nat.sqrt_eq]
    rw [this]
    exact (TF_le N).trans (Nat.le_add_right _ _)

/-- The uniform algorithm for the axes of the variant `crash_grid_oriented`. -/
noncomputable def alg : (partsOf axes_crash_grid_oriented familyGoal).UniformAlgo :=
  ⟨prog, fun hc => absurd (cast (communicationOf_isNone _) hc) (by decide)⟩

/-- **The registers** have `O(log n)` bits. -/
theorem reg_bound (w : GraphAgentInstance)
    (hw : (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w) :
    (partsOf axes_crash_grid_oriented familyGoal).RegBoundedOn axes_crash_grid_oriented w
        (P w.team) ∧
      (partsOf axes_crash_grid_oriented familyGoal).registerBits axes_crash_grid_oriented w
        (P w.team) ≤ CM * Nat.log2 w.n + CM := by
  have hb : ∀ z ∈ (P w.team).regBits ''
      (partsOf axes_crash_grid_oriented familyGoal).usedRegs axes_crash_grid_oriented w (P w.team),
      z ≤ CM * Nat.log2 w.n + CM := by
    rintro _ ⟨r, ⟨h, e, t, i, hsync, h0, hok, -, -, hr⟩, rfl⟩
    have hsync' : ∀ t, e.sched t = Set.univ := hsync
    obtain ⟨d, -⟩ := faults_of_ok w h e hok
    obtain ⟨N, F, φ, hc, hn⟩ := chart_of_ok hw.2.2.2.2.2.1
    have hk : (P w.team).agents ≤ (N + 1) ^ 2 := by rw [h, ← hn]; exact hw.1.2
    have h1 := (toRun w hw h e hsync' h0 d).size_le hc hk t i
    obtain ⟨W, hW⟩ := light_form w h e hsync' h0 d t i
    have h2 : ((toRun w hw h e hsync' h0 d).mem t i).code = (eLt e t i).reg := by
      show (wdOf (eLt e t i).reg).code = _
      rw [hW]
      show (wdOf W.code).code = W.code
      rw [wdOf_code]
    rw [h2, ← hn, ← Nat.log2_eq_log_two] at h1
    change Nat.size r ≤ _
    rw [← hr]
    exact h1
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

/-- **The program disperses the agents** on every admitted instance. -/
theorem solves (w : GraphAgentInstance)
    (hw : (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w) :
    (composeU axes_crash_grid_oriented familyGoal false
      (partsOf axes_crash_grid_oriented familyGoal)).Solves alg w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes_crash_grid_oriented familyGoal).graphTask axes_crash_grid_oriented
    ((partsOf axes_crash_grid_oriented familyGoal).uniformRun (axes := axes_crash_grid_oriented)
      (goal := familyGoal) (epochs := false) alg () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent prog alg.2 w.team, (reg_bound w hw).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨T, _, hd, hs⟩ := run_final w hw h e htime h0 hok
  exact ⟨T, hd, hs⟩

/-- **The time** is `O(√n)` rounds, uniformly over the admitted runs. -/
theorem time_le (w : GraphAgentInstance)
    (hw : (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w) :
    (composeU axes_crash_grid_oriented familyGoal false
        (partsOf axes_crash_grid_oriented familyGoal)).time alg w ≤ CT * Nat.sqrt w.n + CT ∧
      (composeU axes_crash_grid_oriented familyGoal false
        (partsOf axes_crash_grid_oriented familyGoal)).timeBounded alg w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT : (partsOf axes_crash_grid_oriented familyGoal).TimeBound axes_crash_grid_oriented
      ((partsOf axes_crash_grid_oriented familyGoal).uniformRun (axes := axes_crash_grid_oriented)
        (goal := familyGoal) (epochs := false) alg () w.team).1 w hag
      (CT * Nat.sqrt w.n + CT) := by
    intro e htime h0 hok
    obtain ⟨T, hT, hd, hs⟩ := run_final w hw hag e htime h0 hok
    exact ⟨T, by omega, hd, hs⟩
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

/-- **The memory** is `O(log n)` bits, the identifier charge apart. -/
theorem bits_le (w : GraphAgentInstance)
    (hw : (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w) :
    (composeU axes_crash_grid_oriented familyGoal false
      (partsOf axes_crash_grid_oriented familyGoal)).bits alg w ≤
        CM * Nat.log2 w.n + CM := by
  change (partsOf axes_crash_grid_oriented familyGoal).instanceBits axes_crash_grid_oriented w
    (P w.team) ≤ _
  unfold Parts.instanceBits
  change (knowledgeOf axes_crash_grid_oriented.knowledge).control _ _ + _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ (by decide)]
  have h1 : ((partsOf axes_crash_grid_oriented familyGoal).usedMemory axes_crash_grid_oriented w
      (P w.team)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    have key : ∀ x ∈ (partsOf axes_crash_grid_oriented familyGoal).usedMemory
        axes_crash_grid_oriented w (P w.team), x.2.2 = none := by
      intro x hx
      unfold Parts.usedMemory at hx
      obtain ⟨h, e, t, i, hsync, h0, hok, -, rfl⟩ := (Finset.mem_filter.1 hx).2
      obtain ⟨d, -⟩ := faults_of_ok w h e hok
      obtain ⟨W, hW⟩ := light_form w h e hsync h0 d t i
      show (eLt e t i).mem.entry = none
      rw [hW]; rfl
    intro a ha b hb
    have h1 : ∀ x y : Fin 1, x = y := fun x y => Subsingleton.elim x y
    exact Prod.ext (h1 _ _) (Prod.ext (h1 _ _) ((key a ha).trans (key b hb).symm))
  have h2 : Nat.clog 2 ((partsOf axes_crash_grid_oriented familyGoal).usedMemory
      axes_crash_grid_oriented w (P w.team)).card = 0 := Nat.clog_of_right_le_one h1 2
  rw [h2, Nat.zero_add]
  exact (reg_bound w hw).2

/-! ## The rows -/

/-- The one-node grid with one agent is an admitted instance. -/
theorem oneInst_ok : (partsOf axes_crash_grid_oriented familyGoal).instanceOk
    axes_crash_grid_oriented (CrashGridLabelSymmetry.gridInst 1 1 (by omega) le_rfl) :=
  CrashGridLabelSymmetry.gridInst_ok' axes_crash_grid_oriented 1 1 (by omega) le_rfl (by omega)
    rfl rfl rfl rfl rfl

/-- `⌈log₂ k⌉ ≤ log₂ n + 1` for `k ≤ n`. -/
theorem clog_team_le {k n : ℕ} (h : k ≤ n) : Nat.clog 2 k ≤ Nat.log2 n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  exact h.trans (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n).le

/-- **The upper bound of both rows**: `O(log n)` bits and `O(√n)` rounds on every instance. -/
theorem claim_upper :
    ClaimT model_crash_grid_oriented Bound.finite Bound.finite
      (Bound.bigO fun w => Nat.log2 (model_crash_grid_oriented.size w))
      (Bound.bigO fun w => Nat.sqrt (model_crash_grid_oriented.size w)) := by
  have hadm : ∀ w : GraphAgentInstance, Covers (composeTCounted axes_crash_grid_oriented familyGoal
      false (partsOf axes_crash_grid_oriented familyGoal)) .finite 0 alg w →
      (partsOf axes_crash_grid_oriented familyGoal).instanceOk axes_crash_grid_oriented w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨(alg : (composeTCounted axes_crash_grid_oriented familyGoal false
    (partsOf axes_crash_grid_oriented familyGoal)).Algo), 0,
    ⟨⟨CrashGridLabelSymmetry.gridInst 1 1 (by omega) le_rfl, ?_⟩, trivial,
      ⟨CM + 1, fun w hw => ?_⟩, ⟨⟨CT, fun w hw => ?_⟩, fun w hw => ?_⟩,
      fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits axes_crash_grid_oriented familyGoal false
      (partsOf axes_crash_grid_oriented familyGoal) alg _).2 oneInst_ok)
  · have hi := hadm w hw
    have h1 := composeTCounted_bits_le axes_crash_grid_oriented familyGoal false
      (partsOf axes_crash_grid_oriented familyGoal) alg w
    have h2 := bits_le w hi
    have h3 : Nat.clog 2 w.team ≤ Nat.log2 w.n + 1 := clog_team_le hi.1.2
    change _ ≤ (composeU axes_crash_grid_oriented familyGoal false
      (partsOf axes_crash_grid_oriented familyGoal)).bits alg w + Nat.clog 2 w.team at h1
    show (composeTCounted axes_crash_grid_oriented familyGoal false
      (partsOf axes_crash_grid_oriented familyGoal)).bits alg w ≤
        (CM + 1) * Nat.log2 w.n + (CM + 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · exact (time_le w (hadm w hw)).1
  · exact (time_le w (hadm w hw)).2
  · exact solves w (hadm w hw)

/-- **Row 0** ([Banerjee2024UnorientedGrids] Thm 1, §4, p. 7): `O(log n)` bits, `O(√n)` rounds. -/
theorem obligation_Banerjee2024UnorientedGrids_crash_grid_oriented_0_at_model :
    Claims.dispersion.obligation_Banerjee2024UnorientedGrids_crash_grid_oriented_0_at_model :=
  claim_upper

/-- **Row 1** ([Banerjee2025OrientedGridsFT] Thm 1, p. 8): `O(log n)` bits, `O(√n)` rounds. -/
theorem obligation_Banerjee2025OrientedGridsFT_crash_grid_oriented_1_at_model :
    Claims.dispersion.obligation_Banerjee2025OrientedGridsFT_crash_grid_oriented_1_at_model :=
  claim_upper

/-- **The optimality row, memory**: row 1 and the lower bound `Ω(log k)`
([Kshemkalyani2020Grids]). -/
theorem obligation_optimal_memory_crash_grid_oriented_at_model :
    Claims.dispersion.obligation_optimal_memory_crash_grid_oriented_at_model :=
  ⟨claim_upper, CrashGridLabelSymmetry.needsOmega_log axes_crash_grid_oriented rfl rfl rfl rfl rfl⟩

end MobilityMatters.Survey.Dispersion.RowsCrashGridOriented
