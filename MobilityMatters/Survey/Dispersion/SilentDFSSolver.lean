module

public import MobilityMatters.Survey.Dispersion.Models.Silent
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.SilentDFS
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# A silent dispersion program for rooted starts over `model_silent` (subtask of hub task 422)

The row `obligation_Gorain2022Silent_silent_0` ([Gorain2022Silent] Thm 2.2 p. 33, rooted starts
§1.3 p. 3; audit hub task 214) is proved in `Survey/Dispersion/Rows/Silent.lean` from the
theorem below.  It asks for **one uniform program** of the variant `silent` (communication
`none`: the program must be `Silent`, it reads the number of agents at its node but not their
memories, `Assemble/GraphAgents/Core.lean` l. 1621) that, on every admitted instance of
`axes_silent` whose start is **rooted** (`Graphs.Rooted w.start`), disperses (the model's
`Solves`), within `8 (k log₂ k + k² log₂ D) + 8 k + 8` rounds (a uniform bound,
`timeBounded`), with at most `64 log₂ (k + D) + 64` bits of memory before the identifier
charge (`composeU`'s `bits`; the row adds `⌈log₂ k⌉`).

A design that meets it (posted on hub task 422): a group DFS in which the settled agent of a
node sends its parent port to the group by count signals (`O(log D)` rounds per backtrack), so
time `O(k² + k log D)`; `D ≤ 1` forces `n ≤ 2` (`GraphFacts.n_le_two`), hence `k ≤ 2`.
Any other program meeting the statement is equally good (e.g. [Gorain2022Silent]'s own,
whose time `O(k log k + k² log D)` also fits once the constants are checked).
-/

namespace MobilityMatters.Survey.Dispersion.SilentDFSSolver

open MobilityMatters.Survey.Dispersion.EngineMask
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- **Source → Lean name → status** (hub task 506; the abstract run is subtask 513).

| Source | Lean name | Status |
|---|---|---|
| [Gorain2022Silent] Thm 2.2 p. 33, rooted starts §1.3 p. 3: silent rooted dispersion, time O(k log k + k² log D) (D for Δ), memory O(log(k + D)) | `silent_rooted_solver` | PROVED (CONDITIONAL: `SilentDFS.SRun.disperses`, `SilentDFS.SRun.reg_size`, subtask 513) |
| engine bridge: an admitted rooted execution of `SilentDFS.silentProgram` is an `SRun` | `toSRun`, `engine_step`, `run_final` | PROVED |
| the program is `Silent` (reads the count `extra`, not the co-located lights) | `SilentDFS.silentProgram_silent` | PROVED |
| `D ≤ 1` forces `n ≤ 2` | `n_le_two_of_ports` | PROVED |
| memory: `clog₂ (D + 1)` for the unused port field plus the register `8 · size (k + 2 D + 8)` | `s_bits_le`, `bits_arith` | PROVED (from `reg_size`) |

The program is not [Gorain2022Silent]'s: a group DFS whose settled agents send their parent port
by count signals (time `3 k² + (k - 1) (2 log₂ D + 12) + 4 ≤ 8 (k log₂ k + k² log₂ D) + 8 k + 8`).
It reads the exact count (GA-silent-count, a declared deviation that makes the row easier);
the time is stabilisation time.  Pairing is invertible: `enc ∘ dec = id`. -/
theorem enc_dec (r : ℕ) : SilentDFS.enc (SilentDFS.dec r) = r := by
  simp [SilentDFS.enc, SilentDFS.dec, Nat.pair_unpair]

/-- The uniform algorithm. -/
noncomputable def sAlg : (partsOf axes_silent familyGoal).UniformAlgo :=
  ⟨SilentDFS.silentProgram, fun _ => SilentDFS.silentProgram_silent⟩

/-- The program with the team size. -/
noncomputable abbrev P (k : ℕ) : GraphAgentProgram := SilentDFS.silentProgram.runProgram k

open MobilityMatters.Common in
/-- An engine execution. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- Position. -/
def ePos {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :
    Fin w.n := (e.conf t i).1.1

/-- Light. -/
def eLt {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :
    (P k).Mem w.D := (e.conf t i).1.2

/-- The engine's `move` of agent `i` for an action `act` is `SilentDFS.moveTo` from its current node:
`stay` and `terminate` keep the node, `leave q` follows port `q`.  The adversary `env` plays no
part.  Used in `engine_step`. -/
theorem sys_move {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (act : Graphs.AgentsRound.AgentAct (Fin w.D)) :
    (graphAgentSystem w p).move env c i act = SilentDFS.moveTo (maskG w.G) (c i).1 act := by
  cases act <;> rfl

/-- The view the engine gives agent `i` in `graphAgentSystem w p`, field by field: `extra` is
`SilentDFS.cnt` (the number of agents at its node, itself included), `degree` and `arrival` are
those of the node (`w.G.degree`, `w.G.rev`), and `own` is its own light.  Holds by `rfl`
for any program `p` and adversary `env`.  Used in `engine_step`. -/
theorem sys_look {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) :
    ((graphAgentSystem w p).look env c i).extra = SilentDFS.cnt (fun a => (c a).1) i ∧
    ((graphAgentSystem w p).look env c i).degree = w.G.degree (c i).1 ∧
    ((graphAgentSystem w p).look env c i).arrival = (maskG w.G).rev (c i).1 ∧
    ((graphAgentSystem w p).look env c i).own = (c i).2 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The engine's compute of the program, on any view. -/
theorem compute_eq (w : GraphAgentInstance) (k : ℕ) (s : Fin (P k).states)
    (v : Graphs.AgentsRound.AgentSnap (Fin (P k).agents) ((P k).Mem w.D) (Fin w.D) ℕ ℕ) :
    ((P k).toAlgorithm w).compute s v =
      (s, (⟨⟨none, ⟨0, (P k).hdata⟩⟩, v.own.label, SilentDFS.enc (SilentDFS.step w.D v.degree
        v.arrival v.extra (v.own.label.getD 0) (SilentDFS.dec v.own.reg)).1⟩ : (P k).Mem w.D),
        (SilentDFS.step w.D v.degree v.arrival v.extra (v.own.label.getD 0)
          (SilentDFS.dec v.own.reg)).2) := by
  unfold GraphAgentProgram.toAlgorithm
  dsimp only
  unfold GraphAgentProgram.computeFixed
  dsimp only
  have pc : (P k).compute w.D s v = SilentDFS.silentProgram.compute w.D s (collapseView v) := rfl
  rw [pc]
  rfl

open MobilityMatters.Common in
/-- **One engine round of the silent group DFS.**  If agent `i` is scheduled at round `t` and
follows the step of the algorithm there, then its position at `t + 1` is `moveTo` applied to the
action of `SilentDFS.step`, its register becomes `enc` of the new record, and its label is
unchanged; the step is evaluated on the node's degree and reverse port, the count `cnt` of agents
at the node, the label (default `0`) and the decoded register.  This is the hypothesis `hstep` of
`SilentDFS.SRun` for `toSRun`, and gives `label_eq`. -/
theorem engine_step {w : GraphAgentInstance} {k : ℕ} (e : Exec w k)
    (t : ℕ) (i : Fin (P k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t + 1) i = SilentDFS.moveTo (maskG w.G) (ePos e t i)
        (SilentDFS.step w.D (w.G.degree (ePos e t i)) ((maskG w.G).rev (ePos e t i))
          (SilentDFS.cnt (ePos e t) i) ((eLt e t i).label.getD 0)
          (SilentDFS.dec (eLt e t i).reg)).2 ∧
      (eLt e (t + 1) i).reg = SilentDFS.enc (SilentDFS.step w.D (w.G.degree (ePos e t i))
          ((maskG w.G).rev (ePos e t i)) (SilentDFS.cnt (ePos e t) i) ((eLt e t i).label.getD 0)
          (SilentDFS.dec (eLt e t i).reg)).1 ∧
      (eLt e (t + 1) i).label = (eLt e t i).label := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eLt
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  erw [compute_eq]
  obtain ⟨h1, h2, h3, h4⟩ := sys_look (P k) (e.adv t) (fun j => (e.conf t j).1) i
  rw [h1, h2, h3, h4, sys_move]
  exact ⟨rfl, rfl, rfl⟩

/-- Connectedness transfers to the port graph (copied from `CrashGroupDFSSolver`). -/
theorem padj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (SilentDFS.PAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

/-- The labels of an admitted engine execution never change. -/
theorem label_eq (w : GraphAgentInstance) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hsync : ∀ t, e.sched t = Set.univ)
    (hnf : MobilityMatters.Common.NoFaults e)
    (h0 : e.conf 0 = (partsOf axes_silent familyGoal).initialConf w (P w.team) h) :
    ∀ t i, (eLt e t i).label = some (w.labels (Fin.cast h i)) := by
  intro t i
  induction t with
  | zero => unfold eLt; rw [h0]; rfl
  | succ t ih =>
    rw [(engine_step e t i (hnf t i) (by rw [hsync t]; trivial)).2.2, ih]

/-- **An admitted rooted engine execution is an abstract run** of the silent group DFS. -/
noncomputable def toSRun (w : GraphAgentInstance)
    (hw : (partsOf axes_silent familyGoal).instanceOk axes_silent w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hsync : ∀ t, e.sched t = Set.univ)
    (hnf : MobilityMatters.Common.NoFaults e)
    (h0 : e.conf 0 = (partsOf axes_silent familyGoal).initialConf w (P w.team) h) :
    SilentDFS.SRun w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := ePos e
  st := fun t i => SilentDFS.dec (eLt e t i).reg
  lab := fun i => w.labels (Fin.cast h i)
  hstep := by
    intro t i
    obtain ⟨h1, h2, -⟩ := engine_step e t i (hnf t i) (by rw [hsync t]; trivial)
    rw [label_eq w h e hsync hnf h0 t i] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, SilentDFS.dec_enc]
    rfl
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlabk := by
    intro i
    have h1 := hw.2.2.1 (Fin.cast h i)
    have h2 : w.labelBound ≤ 0 := hw.2.2.2.2.2.2.2.2.2.2.2
    have h3 : w.labels (Fin.cast h i) < w.team := by omega
    calc _ < w.team := h3
      _ = (P w.team).agents := h.symm
  hinit := by
    intro i
    show SilentDFS.dec (eLt e 0 i).reg = {}
    have : (eLt e 0 i).reg = SilentDFS.enc {} := by unfold eLt; rw [h0]; rfl
    rw [this, SilentDFS.dec_enc]
  root := w.start ⟨0, w.hteam⟩
  hroot := by
    intro i
    unfold ePos; rw [h0]
    exact hr _ _
  hk := by rw [h]; exact w.hteam
  hconn := padj_of_connected w (hw.2.2.2.2.2.2.1 trivial)
  hloop := by
    intro v p hp he
    rw [maskG_nbr w.G _ _ hp] at he
    exact w.H.irrefl ((w.compat v v).2 ⟨p, hp, he⟩)

/-- The run of an admitted execution disperses within the abstract bound. -/
theorem run_final (w : GraphAgentInstance)
    (hw : (partsOf axes_silent familyGoal).instanceOk axes_silent w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (htime : (timingOf axes_silent.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes_silent familyGoal).initialConf w (P w.team) h)
    (hok : (partsOf axes_silent familyGoal).execOk axes_silent w h e) :
    ∃ T, T ≤ 3 * w.team * w.team + (w.team - 1) * (2 * Nat.log2 w.D + 12) + 4 ∧
      (∀ a b, a ≠ b → ePos e T a ≠ ePos e T b) ∧
      ∀ t, T ≤ t → ∀ a, ePos e t a = ePos e T a := by
  have hnf : MobilityMatters.Common.NoFaults e := execOk_noFaults (by rfl) hok
  let R := toSRun w hw hr h e htime hnf h0
  have hkn : (P w.team).agents ≤ w.n := by rw [h]; exact hw.1.2
  obtain ⟨T, hT, hd, hs⟩ := R.disperses hkn
  rw [h] at hT
  exact ⟨T, hT, hd, hs⟩

/-- The abstract bound as a uniform time bound of the model. -/
theorem timeBound (w : GraphAgentInstance)
    (hw : (partsOf axes_silent familyGoal).instanceOk axes_silent w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (h : (P w.team).agents = w.team) :
    (partsOf axes_silent familyGoal).TimeBound axes_silent
      ((partsOf axes_silent familyGoal).uniformRun (axes := axes_silent)
        (goal := familyGoal) (epochs := false) sAlg () w.team).1 w h
      (3 * w.team * w.team + (w.team - 1) * (2 * Nat.log2 w.D + 12) + 4) := by
  intro e htime h0 hok
  obtain ⟨T, hT, hd, hs⟩ := run_final w hw hr h e htime h0 hok
  exact ⟨T, by omega, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩

/-- The register of every counted run is within `8 · size (k + 2 D + 8)` bits. -/
theorem usedRegs_size (w : GraphAgentInstance)
    (hw : (partsOf axes_silent familyGoal).instanceOk axes_silent w)
    (hr : MobilityMatters.Graphs.Rooted w.start)
    (r : (P w.team).Reg) (hrr : r ∈ (partsOf axes_silent familyGoal).usedRegs axes_silent w (P w.team)) :
    (P w.team).regBits r ≤ 8 * Nat.size (w.team + 2 * w.D + 8) := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hreg⟩ := hrr
  have hnf : MobilityMatters.Common.NoFaults e := execOk_noFaults (by rfl) hok
  let R := toSRun w hw hr h e htime hnf h0
  have hkn : (P w.team).agents ≤ w.n := by rw [h]; exact hw.1.2
  have hb := R.reg_size hkn t i
  have he : SilentDFS.enc (R.st t i) = r := by
    exact (enc_dec (eLt e t i).reg).trans hreg
  rw [he, h] at hb
  exact hb

/-- **The silent group DFS meets the goal** on every admitted rooted instance. -/
theorem s_solves (w : GraphAgentInstance)
    (hw : (partsOf axes_silent familyGoal).instanceOk axes_silent w)
    (hr : MobilityMatters.Graphs.Rooted w.start) :
    (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).Solves sAlg w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes_silent familyGoal).graphTask axes_silent
    ((partsOf axes_silent familyGoal).uniformRun (axes := axes_silent)
      (goal := familyGoal) (epochs := false) sAlg () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent SilentDFS.silentProgram sAlg.2 w.team,
    ⟨8 * Nat.size (w.team + 2 * w.D + 8), fun z hz => ?_⟩⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  · obtain ⟨r, hr', rfl⟩ := hz
    exact usedRegs_size w hw hr r hr'
  · intro h e htime h0 hok
    obtain ⟨T, _, hd, hs⟩ := run_final w hw hr h e htime h0 hok
    exact ⟨T, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩

/-- **The memory** before the identifier charge. -/
theorem s_bits_le (w : GraphAgentInstance)
    (hw : (partsOf axes_silent familyGoal).instanceOk axes_silent w)
    (hr : MobilityMatters.Graphs.Rooted w.start) :
    (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).bits sAlg w ≤
      Nat.clog 2 (w.D + 1) + 8 * Nat.size (w.team + 2 * w.D + 8) := by
  change (partsOf axes_silent familyGoal).instanceBits axes_silent w
    (SilentDFS.silentProgram.runProgram w.team) ≤ _
  unfold Parts.instanceBits
  have hreg : (partsOf axes_silent familyGoal).registerBits axes_silent w (P w.team) ≤
      8 * Nat.size (w.team + 2 * w.D + 8) := by
    apply csSup_le'
    rintro _ ⟨r, hr', rfl⟩
    exact usedRegs_size w hw hr r hr'
  have hc : (knowledgeOf axes_silent.knowledge).control (programBits (P w.team))
      ((partsOf axes_silent familyGoal).usedMemory axes_silent w (P w.team)).card ≤
      Nat.clog 2 (w.D + 1) := by
    rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ (by decide)]
    apply Nat.clog_mono_right
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin]
    show 1 * (1 * (w.D + 1)) ≤ w.D + 1
    omega
  exact Nat.add_le_add hc hreg

/-- With at most one port per node, a port-connected graph has at most two nodes. -/
theorem n_le_two_of_ports {n D : ℕ} (G : Graphs.AgentsRound.PortGraph (Fin n) D) (hD : D ≤ 1)
    (hconn : ∀ u v, Relation.ReflTransGen (SilentDFS.PAdj G) u v) : n ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · omega
  let v0 : Fin n := ⟨0, hn⟩
  have hsub : ∀ (p q : Fin D), p = q := fun p q => Fin.ext (by have := p.isLt; have := q.isLt; omega)
  by_cases hd : ∃ q : Fin D, q.val < G.degree v0
  · obtain ⟨q0, hq0⟩ := hd
    have hcl : ∀ x, Relation.ReflTransGen (SilentDFS.PAdj G) v0 x → x = v0 ∨ x = G.nbr v0 q0 := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | tail _ hyz ih =>
        obtain ⟨q, hq, rfl⟩ := hyz
        rcases ih with h1 | h1
        · right; rw [h1, hsub q q0]
        · left; rw [h1, hsub q (G.rev v0 q0)]; exact G.rev_spec v0 q0 hq0
    have hs : (Finset.univ : Finset (Fin n)) ⊆ {v0, G.nbr v0 q0} := fun x _ => by
      rcases hcl x (hconn v0 x) with h1 | h1 <;> simp [h1]
    have h1 := Finset.card_le_card hs
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans Finset.card_le_two
  · have hcl : ∀ x, Relation.ReflTransGen (SilentDFS.PAdj G) v0 x → x = v0 := by
      intro x hx
      induction hx with
      | refl => rfl
      | tail _ hyz ih =>
        obtain ⟨q, hq, rfl⟩ := hyz
        subst ih
        exact absurd ⟨q, hq⟩ hd
    have hs : (Finset.univ : Finset (Fin n)) ⊆ {v0} := fun x _ => by
      simp [hcl x (hconn v0 x)]
    have h1 := Finset.card_le_card hs
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1
    omega

/-- Arithmetic of the time bound: for `1 ≤ k` and `D ≤ 1 → k ≤ 2` (the latter holds by
`n_le_two_of_ports`),
`3 k² + (k - 1) (2 log₂ D + 12) + 4 ≤ 8 (k log₂ k + k² log₂ D) + 8 k + 8`.  The case `D ≤ 1`
is checked for `k ∈ {1, 2}`; otherwise `log₂ D ≥ 1`.  Used in `silent_rooted_solver`. -/
theorem time_arith (k D : ℕ) (hk : 1 ≤ k) (h2 : D ≤ 1 → k ≤ 2) :
    3 * k * k + (k - 1) * (2 * Nat.log2 D + 12) + 4 ≤
      8 * (k * Nat.log2 k + k ^ 2 * Nat.log2 D) + 8 * k + 8 := by
  by_cases hD : D ≤ 1
  · have hL : Nat.log2 D = 0 := by interval_cases D <;> rfl
    have hk2 := h2 hD
    rw [hL]
    interval_cases k
    · simp [Nat.log2]
    · simp [Nat.log2]; decide
  · have hL : 1 ≤ Nat.log2 D := (Nat.le_log2 (by omega)).2 (by omega)
    set L := Nat.log2 D
    have h1 : (k - 1) * (2 * L + 12) ≤ k * (2 * L + 12) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 0 ≤ k * Nat.log2 k := Nat.zero_le _
    nlinarith [Nat.mul_le_mul hk hL, Nat.mul_le_mul (Nat.mul_le_mul hk hk) hL]

/-- Arithmetic of the memory bound: for `1 ≤ k`,
`⌈log₂ (D + 1)⌉ + 8 · size (k + 2 D + 8) ≤ 64 log₂ (k + D) + 64`, the right side of
`silent_rooted_solver`'s `bits` conjunct.  Used there with `s_bits_le`. -/
theorem bits_arith (k D : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (D + 1) + 8 * Nat.size (k + 2 * D + 8) ≤ 64 * Nat.log2 (k + D) + 64 := by
  set L := Nat.log2 (k + D)
  have hlt : k + D < 2 ^ (L + 1) := Nat.lt_log2_self
  have hc : Nat.clog 2 (D + 1) ≤ L + 1 := Nat.clog_le_of_le_pow (by omega)
  have hs : Nat.size (k + 2 * D + 8) ≤ L + 5 := by
    rw [Nat.size_le]
    have : 2 ^ (L + 5) = 16 * 2 ^ (L + 1) := by ring
    have hp : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    omega
  omega

/-- **A silent rooted dispersion program**: one uniform program of `axes_silent` that, on every
admitted instance with a rooted start, disperses within `8 (k log₂ k + k² log₂ D) + 8 k + 8`
rounds (a uniform bound) with at most `64 log₂ (k + D) + 64` bits (identifier not counted). -/
theorem silent_rooted_solver :
    ∃ alg : (partsOf axes_silent familyGoal).UniformAlgo,
      ∀ w : GraphAgentInstance, (partsOf axes_silent familyGoal).instanceOk axes_silent w →
        MobilityMatters.Graphs.Rooted w.start →
        (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).Solves alg w ∧
        (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).time alg w ≤
          8 * (w.team * Nat.log2 w.team + w.team ^ 2 * Nat.log2 w.D) + 8 * w.team + 8 ∧
        (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).timeBounded
          alg w ∧
        (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).bits alg w ≤
          64 * Nat.log2 (w.team + w.D) + 64 := by
  refine ⟨sAlg, fun w hw hr => ⟨s_solves w hw hr, ?_, ?_, ?_⟩⟩
  · have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
    have hT := timeBound w hw hr hag
    have h1 : (composeU axes_silent familyGoal false (partsOf axes_silent familyGoal)).time sAlg w ≤
        3 * w.team * w.team + (w.team - 1) * (2 * Nat.log2 w.D + 12) + 4 :=
      leastTime_le hag _ hT
    have h2 : w.D ≤ 1 → w.team ≤ 2 := fun hD =>
      (hw.1.2).trans (n_le_two_of_ports (maskG w.G) hD (padj_of_connected w (hw.2.2.2.2.2.2.1 trivial)))
    exact h1.trans (time_arith w.team w.D w.hteam h2)
  · have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
    exact ⟨hag, _, timeBound w hw hr hag⟩
  · exact (s_bits_le w hw hr).trans (bits_arith w.team w.D w.hteam)

end MobilityMatters.Survey.Dispersion.SilentDFSSolver
