module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeCertificate
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows

@[expose] public section

/-!
# Byzantine gathering, strong faults, unknown size, `f + 2` good agents (hub task #7074)

[Bouchard2016Byzantine], Theorem 4.3 (p. 18): if the agents know the bound `f` but not the size of the
graph, at least `f + 2` good agents gather in the presence of at most `f` strongly Byzantine agents;
all good agents stop in the same round at the same node. [Dieudonne2014Mischief], Theorem 4.6
(p. 1:25), is the same claim for at least `4f + 2` good agents, and Theorem 3.10 (p. 1:14), without its
time bound, is the claim for weakly Byzantine agents. Statements:
`Survey/GatheringGraphs/FaultBudgetRows.lean` (readings V1 to V5 there). No time bound is proved here.

**The theorem is proved by a simplified algorithm** (contract approved on #7074, 25 Dec 2026). The
printed algorithm Byz-Unknown-Size (pp. 20-23) and its procedure EST are NOT FORMALISED. The rule `dec`
works in phases; phase `p` tests the hypothesis `hyp p`: a map of the graph (`SizeCertificate.Table`,
its number of rows is the supposed size `size p`) and a list of pairs (label, number of steps). Let `T`
be the length of EXPLO(`size p`) and `G = startClock p + T`. The threshold is
`thr f p = max (|keys p|) (f + 1)`.
* The second half of a phase is the way back, along the stored ports. So a phase has a fixed length.
* An agent walks EXPLO, then its number of steps of a second EXPLO. If its label is in the hypothesis
  it is then a builder. In a window of length `G` a builder is "orange" (`Ready`). A builder that sees
  `thr` orange builders enters a group of age 0.
* A group is red for `redLen = 2G + 1` rounds: a member that sees fewer than `thr` agents of its phase
  and age waits. Then the labels of the hypothesis take turns.
* In its turn an agent walks the script of the map (`SizeCertificate.script`) and compares degrees and
  ports; the token is a set of at least `f + 1` OTHER agents that show its phase and its age. This
  replaces EST: a passed script shows that the graph has at most `size p` nodes. After a failed check
  the agent waits where it stands.
* After the turns the group walks EXPLO as a tower. A waiting agent that sees `thr` agents of one tower
  age joins them. At the end of EXPLO a tower of `thr` agents stops.

No label seen on another agent is stored, so forged labels do not enter the register (G3 of
`Shared.lean`).

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| [Bouchard2016Byzantine] Thm 4.3 (p. 18), simultaneous stop | `bouchard43_strict` | PROVED by the simplified algorithm; no hypothesis |
| [Bouchard2016Byzantine] Thm 4.3 (p. 18), gathering | `bouchard43_holds` | PROVED, from `bouchard43_strict` |
| [Dieudonne2014Mischief] Thm 4.6 (p. 1:25), simultaneous stop | `dieudonne46_strict` | PROVED, from `bouchard43_strict` |
| [Dieudonne2014Mischief] Thm 4.6 (p. 1:25), gathering | `dieudonne46_holds` | PROVED, from `dieudonne46_strict` |
| [Dieudonne2014Mischief] Thm 3.10 (p. 1:14) without its time bound, simultaneous stop | `dieudonne310_strict` | PROVED, from `bouchard43_strict`: a weak run is a strong run |
| [Dieudonne2014Mischief] Thm 3.10 (p. 1:14) without its time bound, gathering | `dieudonne310_holds` | PROVED, from `dieudonne310_strict` |
| the polynomial time of [Dieudonne2014Mischief] Thm 3.10 | none here | proved in `WeakUnknown.lean` (`dieudonne310_time`, `dieudonne310_strictTime`), by another algorithm |
| [Bouchard2016Byzantine] Algorithm Byz-Unknown-Size, EST (pp. 20-23) | none | NOT FORMALISED |

The lemmas are about the simplified algorithm; the source column names the step of the paper that each
one replaces. Hypotheses: `R` = admitted wake run with faulty set `F` (`ByzRun False f h e F`);
"running" = no nonfaulty agent has stopped by round `t`; "size" = connected graph with `n ≤ size p`;
"labels" = distinct labels.

| Step of [Bouchard2016Byzantine] | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Prop. 4.1 (p. 24), home at the start of a phase | `home_at_phase_start` | PROVED; `R`, nonfaulty agent, not stopped, at the start of a phase (offset 0) |
| Lemma 4.1 (p. 24), clock | `clock_eq_age`, `phase_at` | PROVED; `R`, nonfaulty agent, not stopped; `phase_at`: the age lies in the interval of phase `p` (`startClock p ≤ age e t i < startClock p + 2 * actLen p`) |
| Prop. 4.2 (p. 24), all awake, clocks close | `clock_gap` | PROVED; `R`, size, two nonfaulty agents, the older not stopped |
| Lemma 4.3 (p. 25), one phase for all | `window`, `window_phase` | PROVED; `R`, running, size, an orange nonfaulty builder in round `a`; `window_phase`: at most `T + 3G + turns + 10` rounds later |
| count of Lemma 3.4 (p. 14) | `no_two_groups` | PROVED; `R`, injective labels, the nonfaulty agents counted have labels in a set `K` with `K.card ≤ κ`, `f + 1 ≤ κ`, different nodes or disjoint kinds, and each count is at least `κ` |
| Lemma 4.2 (p. 25), a nonfaulty witness | `witness`, `witness_other` | PROVED; `R`, more than `f` agents of a kind at the node |
| how a group forms (used in Lemmas 4.4, 4.5) | `group_origin` | PROVED; `R`, nonfaulty agent, age at most `towerAge` |
| equal phase and age: one group (replaces a count in Lemma 4.5) | `same_group` | PROVED; `R`, labels, two nonfaulty agents, age at most `towerAge`; NO size hypothesis |
| Lemmas 4.4 (p. 25), 4.6 (p. 27), one tower | `one_tower` | PROVED; `R`, running, size, labels, a nonfaulty agent of age `towerAge` |
| state explorer (pp. 21-22) | `turn_position`, `turns_over` | PROVED; `R`, labels, nonfaulty agent, age at most `towerAge`; NO size hypothesis |
| Lemma 4.5 (pp. 25-27), no tower for a size below `n` | `size_right` | PROVED; `R`, labels, connected graph, a nonfaulty agent in a tower. It gives `n ≤ size p`, not equality |
| Lemma 4.7 (p. 28), common stop | `tower_step`, `tower_of_status`, `stop_together` | PROVED; `tower_step`: `R`, `TowerAt e F p v t c`, `c < lenT p`; `tower_of_status`: running, size, labels; `stop_together`: running, connected graph, labels |
| true hypothesis | `exists_good_phase` | PROVED; connected graph, labels |
| Lemma 4.8 (p. 30), some agent stops | `some_stop` | PROVED; connected graph, labels, at least `f + 2` good agents; the age bound is the same for all runs |
| register (model, V2) | `dec_capped` | PROVED; no hypothesis |

**Points of the printed proofs.** They are repairable and Theorem 4.3 is not affected. The repairs are
argued, not formalised.
* U1. The proof of Lemma 4.7, p. 29, refers to the last two paragraphs of the proof of Lemma 3.6 for an agent `B`
  that waits when `C` becomes explorer or token. They treat an agent that enters state failure as if it
  came from wait-for-a-tower; `B` may also have failed out of state tower. Repair: by Lemma 4.6 `B` is
  then in the tower of `C`, sees its `f + 1` agents and does not fail.
* U2. Lemma 4.5, Claim 1, Case 1, p. 26: `B` is explorer in round `t''` and is said to be red or token
  in round `t'' - T(EST(n_i)) - 1`. State explorer lasts `2 T(EST(n_i))` rounds (p. 22), so `B` may
  still be explorer then. Repair: a red period that is longer by `T(EST(n_i))`, or ages as here.
* U3. EXPLO steps relative to the entry port are undefined for a tower whose members entered by
  different ports; `exploSeq` reads a step modulo the degree (G2 of `Shared.lean`).
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongUnknown
open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeCertificate

/-! ### Runs of any rule -/
section anyRule
variable {S : Type} [Denumerable S] {ini : S} {ru : GroupRule S} {sto : S → Bool}
  {w : GraphAgentInstance} {k : ℕ} {e : GroupRun ini ru sto k w} {weak : Prop} {f : ℕ}
  {h : ((groupProgram ini ru sto).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent ini ru sto k)}

/-- among more than `f` other agents of a kind at the node of `i` one is nonfaulty -/
theorem witness_other (R : ByzRun weak f h e F) {t : ℕ} {i : Agent ini ru sto k}
    (P : Option ℕ × S → Prop) [DecidablePred P] (h1 : f + 1 ≤ ((others e t i).filter P).card) :
    ∃ j ∉ F, j ≠ i ∧ agentPosition e t j = agentPosition e t i ∧ P (shown e t j) := by
  classical
  unfold others at h1
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val] at h1
  obtain ⟨j, hj, hjF⟩ := nonfaulty_mem R _ h1
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
  obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 h2
  exact ⟨j, hjF, h4, h5, h3⟩

/-- an agent counts itself at most once -/
theorem cnt_le_others (t : ℕ) (i : Agent ini ru sto k) (P : Option ℕ × S → Prop)
    [DecidablePred P] : cnt e t (agentPosition e t i) P ≤ ((others e t i).filter P).card + 1 := by
  unfold cnt
  rw [← cons_others]
  by_cases hP : P (shown e t i)
  · rw [Multiset.filter_cons_of_pos _ hP, Multiset.card_cons]
  · rw [Multiset.filter_cons_of_neg _ hP]; exact Nat.le_succ _

/-- the count of the good agents -/
theorem good_le_cnt (h : ((groupProgram ini ru sto).runAlgorithm k).program.agents = w.team)
    {t : ℕ} {u : Fin w.n} (P : Option ℕ × S → Prop) [DecidablePred P]
    (hall : ∀ i : Agent ini ru sto k, i.val < w.goodCount →
      agentPosition e t i = u ∧ P (shown e t i)) : w.goodCount ≤ cnt e t u P := by
  classical
  rw [cnt_eq]
  have h2 : (Finset.univ : Finset (Fin w.goodCount)).card = w.goodCount := Finset.card_fin _
  rw [← h2]
  refine Finset.card_le_card_of_injOn (fun x => Fin.cast h.symm
    (Fin.castLE w.hgoodCount x)) (fun x _ => ?_) (fun x _ y _ hxy => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hall _ x.isLt⟩
  · have := congrArg Fin.val hxy
    exact Fin.ext this

/-- an agent of positive age is active -/
theorem awake_of_age {i : Agent ini ru sto k} {t : ℕ}
    (ha : age e t i ≠ 0) : ∃ s < t, i ∈ e.sched s := by
  classical
  unfold age at ha
  obtain ⟨s, hs⟩ := Finset.card_ne_zero.1 ha
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  exact ⟨s, Finset.mem_range.1 h1, h2⟩

/-- the age of an active agent counts the rounds -/
theorem age_run (hw : IsWakeSchedule e.sched) {i : Agent ini ru sto k} {a t : ℕ} (hat : a ≤ t)
    (hs : i ∈ e.sched a) : age e t i = age e a i + (t - a) := by
  induction t, hat using Nat.le_induction with
  | base => simp
  | succ t hat ih => rw [(age_succ t i).1 (hw.mono hat hs), ih]; omega

/-- the age grows by at most one per round -/
theorem age_step (t : ℕ) (i : Agent ini ru sto k) :
    age e t i ≤ age e (t + 1) i ∧ age e (t + 1) i ≤ age e t i + 1 := by
  by_cases hs : i ∈ e.sched t
  · rw [(age_succ t i).1 hs]; omega
  · rw [(age_succ t i).2 hs]; omega

/-- the age does not decrease -/
theorem age_mono {a t : ℕ} (hat : a ≤ t) (i : Agent ini ru sto k) : age e a i ≤ age e t i := by
  induction t, hat using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (age_step t i).1

/-- a dormant agent is in the initial state -/
theorem asleep (R : ByzRun weak f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∉ e.sched t) :
    (shown e t i).2 = ini := by
  have h1 : e.conf t i = e.conf 0 i := dormant_conf (fun s _ => R.follows s i hi)
    fun s hst hs' => hs (R.wake.1.mono hst.le hs')
  have h2 : shown e t i = shown e 0 i := by unfold shown reportedLabel; rw [h1]
  rw [h2, (R.start_facts i).2]
end anyRule

/-! ### The algorithm -/
/-- phase, round of the phase, status (0 wait, 1 builder, 2 stopped, c+3 group of age c), way back -/
abbrev St : Type := ℕ × ℕ × ℕ × List ℕ
/-- a hypothesis: a map, and for each supposed good label a number of steps of EXPLO -/
abbrev Hyp : Type := Table × List (ℕ × ℕ)
/-- hypothesis `p` -/
def hyp (p : ℕ) : Hyp := Denumerable.ofNat Hyp p
/-- the supposed size: the number of rows of the map -/
def size (p : ℕ) : ℕ := (rows (hyp p).1).length
/-- the supposed good labels, each once -/
def keys (p : ℕ) : List ℕ := ((hyp p).2.map Prod.fst).dedup
/-- the number of steps of the second EXPLO that hypothesis `p` gives to label `l` -/
def steps (p l : ℕ) : ℕ := ((hyp p).2.lookup l).getD 0
/-- the threshold of hypothesis `p` -/
def thr (f p : ℕ) : ℕ := max (keys p).length (f + 1)
/-- the checks of one turn -/
def checks (p : ℕ) : List Instr := script (hyp p).1
/-- the length of one turn -/
def turn (p : ℕ) : ℕ := (checks p).length
/-- the length of all turns -/
def turns (p : ℕ) : ℕ := (keys p).length * turn p

noncomputable section
/-- `T`, the length of EXPLO for the supposed size -/
def lenT (p : ℕ) : ℕ := (exploSeq (size p)).length
/-- length of the active part of phase `p` if the phase starts at clock `s` -/
def actLenFrom (p s : ℕ) : ℕ := 3 * lenT p + 6 * (s + lenT p) + turns p + 12
/-- the clock at which phase `p` starts -/
def startClock : ℕ → ℕ
  | 0 => 0
  | p + 1 => startClock p + 2 * actLenFrom p (startClock p)
/-- length of the active part of phase `p` -/
def actLen (p : ℕ) : ℕ := actLenFrom p (startClock p)
/-- bound on the clock differences once a phase with `n ≤ size p` has done EXPLO -/
def gap (p : ℕ) : ℕ := startClock p + lenT p
/-- the first round of a phase with builders -/
def arrive (p : ℕ) : ℕ := 2 * lenT p + 1
/-- the number of rounds a group stays red -/
def redLen (p : ℕ) : ℕ := 2 * gap p + 1
/-- the age at which a group becomes a tower -/
def towerAge (p : ℕ) : ℕ := redLen p + turns p

/-- the "orange" builders of phase `p` -/
def Ready (p : ℕ) (x : Option ℕ × St) : Prop := x.2.1 = p ∧ x.2.2.2.1 = 1 ∧
  arrive p + gap p ≤ x.2.2.1 ∧ x.2.2.1 ≤ arrive p + 2 * gap p
/-- decidable, since it compares numbers -/
instance (p : ℕ) : DecidablePred (Ready p) := fun _ => by unfold Ready; infer_instance
/-- the agents that show a group of phase `p` and age `c` -/
def InGroup (p c : ℕ) (x : Option ℕ × St) : Prop := x.2.1 = p ∧ x.2.2.2.1 = c + 3
/-- decidable, since it compares numbers -/
instance (p c : ℕ) : DecidablePred (InGroup p c) := fun _ => by unfold InGroup; infer_instance

/-- next status and action -/
abbrev Out (D : ℕ) : Type := ℕ × AgentAct (Fin D)

section rule
variable (f D l d : ℕ) (arr : Fin D → Fin D) (o all : Multiset (Option ℕ × St)) (p r : ℕ)
/-- step `j` of EXPLO for the supposed size -/
def explo (j : ℕ) : AgentAct (Fin D) := portAct D d ((exploSeq (size p)).getD j 0)
/-- a tower walks EXPLO, then its agents stop -/
def towerAct (c : ℕ) : Out D :=
  if c < towerAge p + lenT p then (c + 4, explo D d p (c - towerAge p)) else (2, .stay)
/-- one check of the explorer; a failed check sends it to state wait, where it stands -/
def checkAct (c : ℕ) : Instr → Out D
  | .go a b => if h : a < D then
      if a < d ∧ (arr ⟨a, h⟩).val = b then (c + 4, .leave ⟨a, h⟩) else (0, .stay) else (0, .stay)
  | .deg d' => if d = d' then (c + 4, .stay) else (0, .stay)
  | .tok => if f + 1 ≤ (o.filter (InGroup p c)).card then (c + 4, .stay) else (0, .stay)
/-- the check of a group of age `c` -/
def instr (c : ℕ) : Instr := (checks p).getD ((c - redLen p) % turn p) .tok
/-- a group member of age `c`: red, then the turns in the order of the labels, then the tower -/
def groupAct (c : ℕ) : Out D :=
  if c < redLen p then
    if thr f p ≤ (all.filter (InGroup p c)).card then (c + 4, .stay) else (0, .stay)
  else if c < towerAge p then
    if (c - redLen p) / turn p = (keys p).idxOf l then checkAct f D d arr o p c (instr p c)
    else (c + 4, .stay)
  else if thr f p ≤ (all.filter (InGroup p c)).card then towerAct D d p c else (0, .stay)
/-- the rule after the two walks, by the status -/
def late (s : ℕ) : Out D :=
  match s with
  | 0 => match (List.range (lenT p + 1)).find?
          (fun j => decide (thr f p ≤ (all.filter (InGroup p (towerAge p + j))).card)) with
        | some j => towerAct D d p (towerAge p + j)
        | none => (0, .stay)
  | 1 => if thr f p ≤ (all.filter (Ready p)).card then (3, .stay)
        else if r < arrive p + 2 * gap p then (1, .stay) else (0, .stay)
  | 2 => (2, .stay)
  | c + 3 => groupAct f D l d arr o all p c
/-- **The rule of the active part**: in round `r` of phase `p`, from label, degree, arrival ports, the
lights of the others and of all agents at the node, and the status -/
def rule (s : ℕ) : Out D :=
  if r < lenT p then (0, explo D d p r)
  else if r < 2 * lenT p then (0, if r - lenT p < steps p l then explo D d p (r - lenT p) else .stay)
  else if r = 2 * lenT p then (if l ∈ keys p then 1 else 0, .stay)
  else late f D l d arr o all p r s
end rule

/-- **The algorithm**: the active part follows `rule` and stores the way back; then the way back is
played -/
def dec (f : ℕ) : GroupRule St := fun l D d arr o s =>
  if s.2.2.1 = 2 then (s, .stay)
  else if s.2.1 < actLen s.1 then
    let a := rule f D l d arr o ((some l, s) ::ₘ o) s.1 s.2.1 s.2.2.1
    ((s.1, s.2.1 + 1, a.1, pushOf d arr a.2 :: s.2.2.2), a.2)
  else
    ((if s.2.1 + 1 < 2 * actLen s.1 then (s.1, s.2.1 + 1, 0, s.2.2.2.tail)
      else (s.1 + 1, 0, 0, s.2.2.2.tail)), popAct D (s.2.2.2.headD 0))

/-- the initial state -/
def init : St := (0, 0, 0, [])
/-- an agent declares iff its status is 2 -/
def stop : St → Bool := fun s => decide (s.2.2.1 = 2)

/-! ### Arithmetic of the phases -/
/-- all lengths of a phase in terms of `T`, the clock of its start and the turns -/
theorem lens (p : ℕ) : 1 ≤ lenT p ∧ gap p = startClock p + lenT p ∧ arrive p = 2 * lenT p + 1 ∧
    redLen p = 2 * gap p + 1 ∧ towerAge p = redLen p + turns p ∧
    actLen p = 3 * lenT p + 6 * gap p + turns p + 12 ∧
    startClock (p + 1) = startClock p + 2 * actLen p := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold lenT
  rw [exploSeq_isUXS.2.1]
  exact Nat.mul_pos exploSeq_isUXS.1 (by positivity)

/-- `lenT` is the length of the sequence -/
theorem lenT_eq (p : ℕ) : (exploSeq (size p)).length = lenT p := rfl

attribute [local irreducible] hyp lenT startClock

/-- a phase ends before the later ones start -/
theorem startClock_le {q p : ℕ} (hqp : q < p) : startClock q + 2 * actLen q ≤ startClock p := by
  induction p, hqp using Nat.le_induction with
  | base => exact (lens q).2.2.2.2.2.2.ge
  | succ p _ ih => have := (lens p).2.2.2.2.2.2; omega

/-- a turn has at least one check -/
theorem turn_pos (p : ℕ) : 0 < turn p := List.length_pos_iff.2 (script_ne_nil _)
/-- a full turn is the whole script -/
theorem take_turn (p : ℕ) : (checks p).take (turn p) = checks p := List.take_length
/-- the threshold exceeds the number of Byzantine agents -/
theorem thr_pos (f p : ℕ) : f + 1 ≤ thr f p := le_max_right _ _
/-- the threshold is at least the number of supposed good labels -/
theorem keys_card (f p : ℕ) : (keys p).toFinset.card ≤ thr f p := by
  rw [List.toFinset_card_of_nodup (show (keys p).Nodup from List.nodup_dedup _)]
  exact le_max_left _ _

/-- the number of checks that label `l` has done when its group has age `c` -/
def prog (p c l : ℕ) : ℕ := min (c - redLen p - (keys p).idxOf l * turn p) (turn p)

/-- in the turn of `l` one more check is done -/
theorem prog_own {p c l : ℕ} (hc : redLen p ≤ c) (hq : (c - redLen p) / turn p = (keys p).idxOf l) :
    prog p c l = (c - redLen p) % turn p ∧ prog p (c + 1) l = (c - redLen p) % turn p + 1 ∧
      (c - redLen p) % turn p < turn p := by
  have h1 := Nat.div_add_mod' (c - redLen p) (turn p)
  have h2 := Nat.mod_lt (c - redLen p) (turn_pos p)
  rw [hq] at h1
  unfold prog
  refine ⟨?_, ?_, h2⟩ <;> omega

/-- outside the turn of `l` it has done no check or all, and does none -/
theorem prog_other {p c l : ℕ} (hq : redLen p ≤ c → (c - redLen p) / turn p ≠ (keys p).idxOf l) :
    prog p (c + 1) l = prog p c l ∧ (prog p c l = 0 ∨ prog p c l = turn p) := by
  have h0 := turn_pos p
  unfold prog
  rcases Nat.lt_or_ge c (redLen p) with hc | hc
  · omega
  · have h1 := Nat.div_add_mod' (c - redLen p) (turn p)
    have h2 := Nat.mod_lt (c - redLen p) h0
    rcases Nat.lt_or_gt_of_ne (hq hc) with h3 | h3
    · have h4 := Nat.mul_le_mul_right (turn p) h3
      rw [Nat.succ_mul] at h4
      omega
    · have h4 := Nat.mul_le_mul_right (turn p) h3
      rw [Nat.succ_mul] at h4
      omega

/-- before the turns no check is done -/
theorem prog_red {p c l : ℕ} (hc : c ≤ redLen p) : prog p c l = 0 := by
  unfold prog; omega

/-- after the turns all checks are done -/
theorem prog_end {p l : ℕ} (hl : l ∈ keys p) : prog p (towerAge p) l = turn p := by
  have h1 := Nat.mul_le_mul_right (turn p) (List.idxOf_lt_length_iff.2 hl)
  rw [Nat.succ_mul] at h1
  have h2 : towerAge p = redLen p + (keys p).length * turn p := rfl
  unfold prog
  omega

/-! ### The rule, read forwards and backwards -/
section rules
variable {f D l d : ℕ} {arr : Fin D → Fin D} {o all : Multiset (Option ℕ × St)} {p r s : ℕ}

/-- the first walk -/
theorem rule_a (h1 : r < lenT p) : rule f D l d arr o all p r s = (0, explo D d p r) := ite_eq_left h1
/-- the second walk -/
theorem rule_b (h1 : lenT p ≤ r) (h2 : r < 2 * lenT p) : rule f D l d arr o all p r s =
    (0, if r - lenT p < steps p l then explo D d p (r - lenT p) else .stay) := by
  unfold rule; rw [ite_eq_right (by omega), ite_eq_left h2]
/-- the arrival -/
theorem rule_c (h1 : r = 2 * lenT p) : rule f D l d arr o all p r s =
    (if l ∈ keys p then 1 else 0, .stay) := by
  have := (lens p).1
  unfold rule; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]
/-- after the arrival -/
theorem rule_d (h1 : 2 * lenT p < r) : rule f D l d arr o all p r s =
    late f D l d arr o all p r s := by
  unfold rule; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- a tower goes on -/
theorem towerAct_lt {c : ℕ} (hc : c < towerAge p + lenT p) :
    towerAct D d p c = (c + 4, explo D d p (c - towerAge p)) := ite_eq_left hc
/-- a tower stops -/
theorem towerAct_ge {c : ℕ} (hc : towerAge p + lenT p ≤ c) :
    towerAct D d p c = (2, .stay) := ite_eq_right (by omega)

/-- the rule of a builder -/
theorem late_one : late f D l d arr o all p r 1 =
    if thr f p ≤ (all.filter (Ready p)).card then (3, .stay)
      else if r < arrive p + 2 * gap p then (1, .stay) else (0, .stay) := rfl
/-- the rule of a red agent -/
theorem late_red {c : ℕ} (hc : c < redLen p) : late f D l d arr o all p r (c + 3) =
    if thr f p ≤ (all.filter (InGroup p c)).card then (c + 4, .stay) else (0, .stay) :=
  ite_eq_left hc
/-- the rule during the turns -/
theorem late_turn {c : ℕ} (hc : redLen p ≤ c) (hc2 : c < towerAge p) :
    late f D l d arr o all p r (c + 3) =
    if (c - redLen p) / turn p = (keys p).idxOf l then checkAct f D d arr o p c (instr p c)
      else (c + 4, .stay) := by
  show groupAct f D l d arr o all p c = _
  unfold groupAct; rw [ite_eq_right (by omega), ite_eq_left hc2]
/-- the rule of a tower agent -/
theorem late_tower {c : ℕ} (hc : towerAge p ≤ c) : late f D l d arr o all p r (c + 3) =
    if thr f p ≤ (all.filter (InGroup p c)).card then towerAct D d p c else (0, .stay) := by
  have := (lens p).2.2.2.2.1
  show groupAct f D l d arr o all p c = _
  unfold groupAct; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- a waiting agent joins a tower that is large enough, or waits -/
theorem late_wait :
    (∃ j ≤ lenT p, thr f p ≤ (all.filter (InGroup p (towerAge p + j))).card ∧
      late f D l d arr o all p r 0 = towerAct D d p (towerAge p + j)) ∨
    ((∀ j ≤ lenT p, ¬ thr f p ≤ (all.filter (InGroup p (towerAge p + j))).card) ∧
      late f D l d arr o all p r 0 = (0, .stay)) := by
  unfold late
  cases hf : (List.range (lenT p + 1)).find?
      (fun j => decide (thr f p ≤ (all.filter (InGroup p (towerAge p + j))).card)) with
  | some j =>
    left
    have h1 := List.find?_some hf
    have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    exact ⟨j, by omega, of_decide_eq_true h1, rfl⟩
  | none =>
    right
    refine ⟨fun j hj h1 => ?_, rfl⟩
    exact List.find?_eq_none.1 hf j (List.mem_range.2 (by omega)) (decide_eq_true h1)

/-- a check passes, or the agent waits -/
theorem checkAct_fst (c : ℕ) (I : Instr) :
    (checkAct f D d arr o p c I).1 = c + 4 ∨ (checkAct f D d arr o p c I).1 = 0 := by
  cases I <;> unfold checkAct <;> dsimp only <;> split_ifs <;> simp

/-- where an outcome of `late` comes from -/
def Inv (f D l d : ℕ) (arr : Fin D → Fin D) (o all : Multiset (Option ℕ × St)) (p r s : ℕ)
    (x : Out D) : Prop :=
  (x.1 = 1 → s = 1 ∧ r < arrive p + 2 * gap p) ∧
  (∀ c, x.1 = c + 3 →
    (c = 0 ∧ s = 1 ∧ thr f p ≤ (all.filter (Ready p)).card ∧ x.2 = .stay) ∨
    (∃ c0, c = c0 + 1 ∧ s = c0 + 3 ∧ c0 < redLen p ∧
      thr f p ≤ (all.filter (InGroup p c0)).card ∧ x.2 = .stay) ∨
    (∃ c0, c = c0 + 1 ∧ s = c0 + 3 ∧ redLen p ≤ c0 ∧ c0 < towerAge p ∧
      (((c0 - redLen p) / turn p = (keys p).idxOf l ∧ x = checkAct f D d arr o p c0 (instr p c0)) ∨
        ((c0 - redLen p) / turn p ≠ (keys p).idxOf l ∧ x.2 = .stay))) ∨
    (∃ c0, c = c0 + 1 ∧ (s = c0 + 3 ∨ s = 0) ∧ towerAge p ≤ c0 ∧ c0 < towerAge p + lenT p ∧
      thr f p ≤ (all.filter (InGroup p c0)).card ∧ x.2 = explo D d p (c0 - towerAge p))) ∧
  (x.1 = 2 → x.2 = .stay ∧ ∃ c0, towerAge p + lenT p ≤ c0 ∧
    thr f p ≤ (all.filter (InGroup p c0)).card)

/-- where the statuses come from -/
theorem late_inv (h2 : s ≠ 2) :
    Inv f D l d arr o all p r s (late f D l d arr o all p r s) := by
  have zero : ∀ s, Inv f D l d arr o all p r s (0, .stay) := fun s =>
    ⟨fun h6 => absurd h6 (by simp), fun c h6 => absurd h6 (by simp), fun h6 => absurd h6 (by simp)⟩
  have tow : ∀ c0 s, towerAge p ≤ c0 → thr f p ≤ (all.filter (InGroup p c0)).card →
      (s = c0 + 3 ∨ s = 0) → Inv f D l d arr o all p r s (towerAct D d p c0) := by
    intro c0 s h3 h4 h5
    rcases Nat.lt_or_ge c0 (towerAge p + lenT p) with h1 | h1
    · rw [towerAct_lt h1]
      refine ⟨fun h6 => absurd h6 (by simp), fun c hc => ?_, fun h6 => absurd h6 (by simp)⟩
      exact Or.inr (Or.inr (Or.inr ⟨c0, by simp only at hc; omega, h5, h3, h1, h4, rfl⟩))
    · rw [towerAct_ge h1]
      exact ⟨fun h6 => absurd h6 (by simp), fun c hc => absurd hc (by simp),
        fun _ => ⟨rfl, c0, h1, h4⟩⟩
  match s, h2 with
  | 0, _ =>
    rcases late_wait (f := f) (D := D) (l := l) (d := d) (arr := arr) (o := o) (all := all) (p := p)
      (r := r) with ⟨j, -, h3, h4⟩ | ⟨-, h4⟩
    · rw [h4]; exact tow _ _ (Nat.le_add_right _ _) h3 (Or.inr rfl)
    · rw [h4]; exact zero _
  | 1, _ =>
    rw [late_one]
    split_ifs with h1 h3
    · exact ⟨fun h6 => absurd h6 (by simp),
        fun c hc => Or.inl ⟨by simp only at hc; omega, rfl, h1, rfl⟩, fun h6 => absurd h6 (by simp)⟩
    · exact ⟨fun _ => ⟨rfl, h3⟩, fun c hc => absurd hc (by simp), fun h6 => absurd h6 (by simp)⟩
    · exact zero _
  | c0 + 3, _ =>
    have hR := (lens p).2.2.2.2.1
    rcases Nat.lt_or_ge c0 (redLen p) with h1 | h1
    · rw [late_red h1]
      split_ifs with h3
      · exact ⟨fun h6 => absurd h6 (by simp), fun c hc => Or.inr (Or.inl
          ⟨c0, by simp only at hc; omega, rfl, h1, h3, rfl⟩), fun h6 => absurd h6 (by simp)⟩
      · exact zero _
    rcases Nat.lt_or_ge c0 (towerAge p) with h3 | h3
    · rw [late_turn h1 h3]
      split_ifs with h4
      · have h5 := checkAct_fst (f := f) (D := D) (d := d) (arr := arr) (o := o) (p := p) c0
          (instr p c0)
        exact ⟨fun h6 => by omega, fun c hc => Or.inr (Or.inr (Or.inl
          ⟨c0, by omega, rfl, h1, h3, Or.inl ⟨h4, rfl⟩⟩)), fun h6 => by omega⟩
      · exact ⟨fun h6 => absurd h6 (by simp), fun c hc => Or.inr (Or.inr (Or.inl
          ⟨c0, by simp only at hc; omega, rfl, h1, h3, Or.inr ⟨h4, rfl⟩⟩)),
          fun h6 => absurd h6 (by simp)⟩
    · rw [late_tower h3]
      split_ifs with h4
      · exact tow _ _ h3 h4 (Or.inl rfl)
      · exact zero _

/-- the next status is bounded, whatever the agent sees -/
theorem rule_le : (rule f D l d arr o all p r s).1 ≤ s + towerAge p + lenT p + 5 := by
  by_contra h1
  have hr : 2 * lenT p < r := by
    by_contra h0
    refine h1 ?_
    rcases Nat.lt_or_ge r (lenT p) with h3 | h3
    · rw [rule_a h3]; exact Nat.zero_le _
    rcases Nat.lt_or_ge r (2 * lenT p) with h4 | h4
    · rw [rule_b h3 h4]; exact Nat.zero_le _
    · rw [rule_c (by omega)]; dsimp only; split_ifs <;> omega
  rw [rule_d hr] at h1
  by_cases h2 : s = 2
  · subst h2; exact h1 (by show 2 ≤ _; omega)
  · obtain ⟨c, hc⟩ : ∃ c, (late f D l d arr o all p r s).1 = c + 3 :=
      ⟨(late f D l d arr o all p r s).1 - 3, by omega⟩
    rcases (late_inv h2).2.1 c hc with h3 | ⟨c0, h3, h4, -⟩ | ⟨c0, h3, h4, -⟩ | ⟨c0, h3, h4, h5, h6, -⟩ <;>
      omega
end rules

section checkRules
variable {V : Type*} {D : ℕ} {G : PortGraph V D} {f p c : ℕ} {o : Multiset (Option ℕ × St)}

/-- a passed check of the agent is a passed check of the port graph -/
theorem check_sound {x v : V} (I : Instr)
    (h1 : (checkAct f D (G.degree x) ((PortGraph.mask G).rev x) o p c I).1 = c + 4)
    (ht : f + 1 ≤ (o.filter (InGroup p c)).card → x = v) : Check G v x I ∧
      RetraceWalk.actMove G x (checkAct f D (G.degree x) ((PortGraph.mask G).rev x) o p c I).2 =
        moveI G x I := by
  cases I with
  | go a b =>
    unfold checkAct at h1 ⊢
    by_cases hD : a < D
    · simp only [dite_eq_left hD] at h1 ⊢
      by_cases h2 : a < G.degree x ∧ ((PortGraph.mask G).rev x ⟨a, hD⟩).val = b
      · have hr : (PortGraph.mask G).rev x ⟨a, hD⟩ = G.rev x ⟨a, hD⟩ := ite_eq_left h2.1
        rw [ite_eq_left h2]
        refine ⟨⟨h2.1, hD, by rw [← hr]; exact h2.2⟩, ?_⟩
        rw [RetraceWalk.actMove, ite_eq_left h2.1, moveI, dite_eq_left hD]
      · rw [ite_eq_right h2] at h1; exact absurd h1 (by simp)
    · simp only [dite_eq_right hD] at h1; exact absurd h1 (by simp)
  | deg d' =>
    unfold checkAct at h1 ⊢
    dsimp only at h1 ⊢
    by_cases h2 : G.degree x = d'
    · rw [ite_eq_left h2]; exact ⟨h2, rfl⟩
    · rw [ite_eq_right h2] at h1; exact absurd h1 (by simp)
  | tok =>
    unfold checkAct at h1 ⊢
    dsimp only at h1 ⊢
    by_cases h2 : f + 1 ≤ (o.filter (InGroup p c)).card
    · rw [ite_eq_left h2]; exact ⟨ht h2, rfl⟩
    · rw [ite_eq_right h2] at h1; exact absurd h1 (by simp)

/-- a check that holds in the port graph passes, if the token is there -/
theorem check_complete {x v : V} {I : Instr} (h1 : Check G v x I)
    (ht : I = .tok → f + 1 ≤ (o.filter (InGroup p c)).card) :
    (checkAct f D (G.degree x) ((PortGraph.mask G).rev x) o p c I).1 = c + 4 := by
  cases I with
  | go a b =>
    obtain ⟨h2, hD, h3⟩ := h1
    have hr : (PortGraph.mask G).rev x ⟨a, hD⟩ = G.rev x ⟨a, hD⟩ := ite_eq_left h2
    unfold checkAct
    simp only [dite_eq_left hD]
    rw [ite_eq_left ⟨h2, by rw [hr]; exact h3⟩]
  | deg d' =>
    unfold checkAct
    dsimp only
    rw [ite_eq_left (show G.degree x = d' from h1)]
  | tok =>
    unfold checkAct
    dsimp only
    rw [ite_eq_left (ht rfl)]
end checkRules

variable {f : ℕ}
variable {w : GraphAgentInstance} {k : ℕ} {e : GroupRun init (dec f) stop k w}
  {h : ((groupProgram init (dec f) stop).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent init (dec f) stop k)}

/-! ### One round of one agent -/
/-- the phase that agent `i` shows in round `t` -/
abbrev phase (e : GroupRun init (dec f) stop k w) (t : ℕ) (i : Agent init (dec f) stop k) : ℕ :=
  (shown e t i).2.1
/-- the round of its phase that agent `i` shows in round `t` -/
abbrev off (e : GroupRun init (dec f) stop k w) (t : ℕ) (i : Agent init (dec f) stop k) : ℕ :=
  (shown e t i).2.2.1
/-- the status that agent `i` shows in round `t` -/
abbrev status (e : GroupRun init (dec f) stop k w) (t : ℕ) (i : Agent init (dec f) stop k) : ℕ :=
  (shown e t i).2.2.2.1
/-- the stored way back that agent `i` shows in round `t` -/
abbrev stack (e : GroupRun init (dec f) stop k w) (t : ℕ) (i : Agent init (dec f) stop k) :
    List ℕ := (shown e t i).2.2.2.2
/-- no nonfaulty agent has stopped by round `t` -/
def Running (e : GroupRun init (dec f) stop k w) (F : Set (Agent init (dec f) stop k)) (t : ℕ) :
    Prop := ∀ i ∉ F, status e t i ≠ 2

/-- the outcome of the rule in the active part of a phase -/
def out (h : ((groupProgram init (dec f) stop).runAlgorithm k).program.agents = w.team)
    (e : GroupRun init (dec f) stop k w) (t : ℕ) (i : Agent init (dec f) stop k) : Out w.D :=
  rule f w.D (lab h i) (w.G.degree (agentPosition e t i))
    ((PortGraph.mask w.G).rev (agentPosition e t i)) (others e t i)
    (here e t (agentPosition e t i)) (phase e t i) (off e t i) (status e t i)
/-- the outcome of the rule after the arrival -/
def lateOut (h : ((groupProgram init (dec f) stop).runAlgorithm k).program.agents = w.team)
    (e : GroupRun init (dec f) stop k w) (t : ℕ) (i : Agent init (dec f) stop k) : Out w.D :=
  late f w.D (lab h i) (w.G.degree (agentPosition e t i))
    ((PortGraph.mask w.G).rev (agentPosition e t i)) (others e t i)
    (here e t (agentPosition e t i)) (phase e t i) (off e t i) (status e t i)

/-- the decision in the active part -/
theorem dec_act (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St)
    (h2 : ¬ s.2.2.1 = 2) (hτ : s.2.1 < actLen s.1) (a : Out D)
    (ha : a = rule f D l d arr o ((some l, s) ::ₘ o) s.1 s.2.1 s.2.2.1) :
    dec f l D d arr o s = ((s.1, s.2.1 + 1, a.1, pushOf d arr a.2 :: s.2.2.2), a.2) := by
  subst ha
  unfold dec
  rw [ite_eq_right h2]
  exact ite_eq_left hτ
/-- the decision on the way back -/
theorem dec_back (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St)
    (h2 : ¬ s.2.2.1 = 2) (hτ : ¬ s.2.1 < actLen s.1) :
    dec f l D d arr o s = ((if s.2.1 + 1 < 2 * actLen s.1 then (s.1, s.2.1 + 1, 0, s.2.2.2.tail)
      else (s.1 + 1, 0, 0, s.2.2.2.tail)), popAct D (s.2.2.2.headD 0)) := by
  unfold dec
  rw [ite_eq_right h2]
  exact ite_eq_right hτ
/-- the decision of a stopped agent -/
theorem dec_stopped (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St)
    (h2 : s.2.2.1 = 2) : dec f l D d arr o s = (s, .stay) := by
  unfold dec
  exact ite_eq_left h2

/-- the decision of a nonfaulty agent in the active part -/
theorem decision_act (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h2 : status e t i ≠ 2)
    (hτ : off e t i < actLen (phase e t i)) :
    decision e t i = ((phase e t i, off e t i + 1, (out h e t i).1,
      pushOf (w.G.degree (agentPosition e t i)) ((PortGraph.mask w.G).rev (agentPosition e t i))
        (out h e t i).2 :: stack e t i), (out h e t i).2) := by
  have h1 : ((some (lab h i), (shown e t i).2) : Option ℕ × St) ::ₘ others e t i =
      here e t (agentPosition e t i) := by
    rw [← cons_others]
    exact congrArg (· ::ₘ others e t i) (Prod.ext (R.label_true t hi).symm rfl)
  unfold decision
  rw [R.label_true t hi, Option.getD_some]
  refine dec_act _ _ _ _ _ _ h2 hτ _ ?_
  unfold out
  rw [← h1]

/-- one round of the active part -/
theorem step_act (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∈ e.sched t)
    (h2 : status e t i ≠ 2) (hτ : off e t i < actLen (phase e t i)) :
    phase e (t + 1) i = phase e t i ∧ off e (t + 1) i = off e t i + 1 ∧
      status e (t + 1) i = (out h e t i).1 ∧
      agentPosition e (t + 1) i = RetraceWalk.actMove w.G (agentPosition e t i) (out h e t i).2 ∧
      (stack e (t + 1) i).length = (stack e t i).length + 1 ∧
      RetraceWalk.retrace w.G (agentPosition e (t + 1) i) (stack e (t + 1) i) =
        RetraceWalk.retrace w.G (agentPosition e t i) (stack e t i) := by
  obtain ⟨h3, h4⟩ := step_awake (R.follows t i hi) hs
  rw [decision_act R hi h2 hτ] at h3 h4
  unfold phase off status stack
  rw [h4, h3]
  exact ⟨rfl, rfl, rfl, rfl, rfl, retrace_push _ _ _ _⟩

/-- one round of the way back -/
theorem step_back (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∈ e.sched t)
    (h2 : status e t i ≠ 2) (hτ : actLen (phase e t i) ≤ off e t i) :
    ((off e t i + 1 < 2 * actLen (phase e t i) ∧ phase e (t + 1) i = phase e t i ∧
        off e (t + 1) i = off e t i + 1) ∨
      (2 * actLen (phase e t i) ≤ off e t i + 1 ∧ phase e (t + 1) i = phase e t i + 1 ∧
        off e (t + 1) i = 0)) ∧
      status e (t + 1) i = 0 ∧ (stack e (t + 1) i).length = (stack e t i).length - 1 ∧
      RetraceWalk.retrace w.G (agentPosition e (t + 1) i) (stack e (t + 1) i) =
        RetraceWalk.retrace w.G (agentPosition e t i) (stack e t i) := by
  obtain ⟨h3, h4⟩ := step_awake (R.follows t i hi) hs
  have h5 : decision e t i = _ := dec_back _ _ _ _ _ _ h2 (not_lt.2 hτ)
  rw [h5] at h3 h4
  have h6 : RetraceWalk.retrace w.G (agentPosition e (t + 1) i) (stack e t i).tail =
      RetraceWalk.retrace w.G (agentPosition e t i) (stack e t i) := by
    rw [h3]
    show RetraceWalk.retrace w.G (RetraceWalk.actMove w.G _ (popAct w.D ((stack e t i).headD 0))) _ = _
    cases stack e t i with
    | nil => rfl
    | cons c st => exact retrace_pop _ _ _ _
  unfold phase off status stack at *
  rw [h4]
  by_cases h7 : (shown e t i).2.2.1 + 1 < 2 * actLen (shown e t i).2.1
  · rw [ite_eq_left h7]
    exact ⟨Or.inl ⟨h7, rfl, rfl⟩, rfl, List.length_tail, h6⟩
  · rw [ite_eq_right h7]
    exact ⟨Or.inr ⟨not_lt.1 h7, rfl, rfl⟩, rfl, List.length_tail, h6⟩

/-- the state at round 0 -/
theorem at_zero (R : ByzRun False f h e F) (i) :
    phase e 0 i = 0 ∧ off e 0 i = 0 ∧ status e 0 i = 0 ∧ stack e 0 i = [] := by
  unfold phase off status stack
  rw [(R.start_facts i).2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- a dormant agent waits in round 0 of phase 0 -/
theorem asleep' (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∉ e.sched t) :
    phase e (t + 1) i = 0 ∧ off e (t + 1) i = 0 ∧ status e (t + 1) i = 0 ∧
      status e t i = 0 := by
  unfold phase off status
  rw [(step_sleep R hi hs).1, asleep R hi hs]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- a stopped agent does not change -/
theorem step_stopped (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h2 : status e t i = 2) :
    (shown e (t + 1) i).2 = (shown e t i).2 ∧ agentPosition e (t + 1) i = agentPosition e t i := by
  by_cases hs : i ∈ e.sched t
  · obtain ⟨h3, h4⟩ := step_awake (R.follows t i hi) hs
    have h5 : decision e t i = ((shown e t i).2, .stay) := dec_stopped _ _ _ _ _ _ h2
    rw [h5] at h3 h4
    exact ⟨congrArg Prod.snd h4, h3⟩
  · obtain ⟨h3, h4⟩ := step_sleep R hi hs
    exact ⟨congrArg Prod.snd h3, h4⟩

/-! ### A. The clock (Prop. 4.1, Lemma 4.1, Prop. 4.2) -/
/-- a stopped agent keeps its state and its node -/
theorem stopped_stays (R : ByzRun False f h e F) {i} (hi : i ∉ F) {s t : ℕ} (hst : s ≤ t)
    (h2 : status e s i = 2) : (shown e t i).2 = (shown e s i).2 ∧
      agentPosition e t i = agentPosition e s i := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t _ ih =>
    have h3 : status e t i = 2 := by unfold status; rw [ih.1]; exact h2
    obtain ⟨h4, h5⟩ := step_stopped R hi h3
    exact ⟨h4.trans ih.1, h5.trans ih.2⟩

/-- an agent that has not stopped had not stopped before -/
theorem not_stopped_before (R : ByzRun False f h e F) {i} (hi : i ∉ F) {s t : ℕ} (hst : s ≤ t)
    (h2 : status e t i ≠ 2) : status e s i ≠ 2 := fun h3 => h2 (by
  unfold status; rw [(stopped_stays R hi hst h3).1]; exact h3)

/-- `Running` holds in every earlier round -/
theorem Running.mono (R : ByzRun False f h e F) {s t : ℕ} (hst : s ≤ t) (hr : Running e F t) :
    Running e F s := fun i hi => not_stopped_before R hi hst (hr i hi)

/-- Lemma 4.1: the clock of a running agent, start of its phase plus round of the phase, is the number
of its active rounds -/
theorem clock_eq_age (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (ht : status e t i ≠ 2) :
    startClock (phase e t i) + off e t i = age e t i ∧ off e t i < 2 * actLen (phase e t i) := by
  induction t with
  | zero =>
    obtain ⟨h1, h2, -⟩ := at_zero R i
    have := (lens 0).2.2.2.2.2.1
    rw [h1, h2]
    exact ⟨by unfold startClock; simp [age], by omega⟩
  | succ t ih =>
    have h2 := not_stopped_before R hi (Nat.le_succ t) ht
    obtain ⟨i1, i2⟩ := ih h2
    by_cases hs : i ∈ e.sched t
    · rw [(age_succ t i).1 hs]
      rcases Nat.lt_or_ge (off e t i) (actLen (phase e t i)) with hτ | hτ
      · obtain ⟨s1, s2, -⟩ := step_act R hi hs h2 hτ
        rw [s1, s2]; omega
      · rcases (step_back R hi hs h2 hτ).1 with ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩
        · rw [s1, s2]; omega
        · have h3 := (lens (phase e t i)).2.2.2.2.2.2
          have h4 := (lens (phase e t i + 1)).2.2.2.2.2.1
          rw [s1, s2]; omega
    · rw [(age_succ t i).2 hs]
      unfold phase off at *
      rw [(step_sleep R hi hs).1]; exact ⟨i1, i2⟩

/-- the age determines the phase -/
theorem phase_at (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t p : ℕ} (ht : status e t i ≠ 2)
    (h1 : startClock p ≤ age e t i) (h2 : age e t i < startClock p + 2 * actLen p) :
    phase e t i = p ∧ startClock p + off e t i = age e t i := by
  obtain ⟨c1, c2⟩ := clock_eq_age R hi ht
  have h3 : phase e t i = p := by
    rcases lt_trichotomy (phase e t i) p with h4 | h4 | h4
    · have := startClock_le h4; omega
    · exact h4
    · have := startClock_le h4; omega
  exact ⟨h3, by rw [← h3]; exact c1⟩

/-- Prop. 4.1: at the start of a phase an agent is on its start node, and waits -/
theorem home_at_phase_start (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ}
    (ht : status e t i ≠ 2) (h0 : off e t i = 0) :
    agentPosition e t i = agentPosition e 0 i ∧ status e t i = 0 := by
  have key : ∀ t, status e t i ≠ 2 →
      RetraceWalk.retrace w.G (agentPosition e t i) (stack e t i) = agentPosition e 0 i ∧
      (stack e t i).length = (if off e t i < actLen (phase e t i) then off e t i
        else 2 * actLen (phase e t i) - off e t i) ∧ (off e t i = 0 → status e t i = 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨h1, h2, h3, h4⟩ := at_zero R i
      have := (lens 0).2.2.2.2.2.1
      rw [h1, h2, h3, h4, ite_eq_left (by omega)]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | succ t ih =>
      intro ht
      have h2 := not_stopped_before R hi (Nat.le_succ t) ht
      obtain ⟨i1, i2, i3⟩ := ih h2
      have c2 := (clock_eq_age R hi h2).2
      by_cases hs : i ∈ e.sched t
      · rcases Nat.lt_or_ge (off e t i) (actLen (phase e t i)) with hτ | hτ
        · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := step_act R hi hs h2 hτ
          rw [ite_eq_left hτ] at i2
          rw [s1, s2, s5, s6, i1, i2]
          refine ⟨rfl, ?_, fun h0 => by omega⟩
          split_ifs <;> omega
        · obtain ⟨s1, s2, s4, s5⟩ := step_back R hi hs h2 hτ
          rw [ite_eq_right (by omega)] at i2
          rw [s2, s4, s5, i1, i2]
          refine ⟨rfl, ?_, fun _ => rfl⟩
          rcases s1 with ⟨s0, s1, s3⟩ | ⟨s0, s1, s3⟩
          · rw [s1, s3, ite_eq_right (by omega)]; omega
          · have := (lens (phase e t i + 1)).2.2.2.2.2.1
            rw [s1, s3, ite_eq_left (by omega)]; omega
      · obtain ⟨s1, s2⟩ := step_sleep R hi hs
        unfold off status stack phase at *
        rw [s1, s2]
        exact ⟨i1, i2, i3⟩
  obtain ⟨h1, h2, h3⟩ := key t ht
  have := (lens (phase e t i)).2.2.2.2.2.1
  rw [h0, ite_eq_left (by omega)] at h2
  rw [List.eq_nil_of_length_eq_zero h2] at h1
  exact ⟨h1, h3 h0⟩

/-- Prop. 4.2: in a phase with `n ≤ size p` a running agent `i` that has done EXPLO of phase
`p` has woken everybody, so no agent is much younger than `i` -/
theorem clock_gap (R : ByzRun False f h e F) (hc : w.H.Connected) {p : ℕ} (hn : w.n ≤ size p) {i j}
    (hi : i ∉ F) (hj : j ∉ F) {t : ℕ} (ht : status e t i ≠ 2) :
    age e t i ≤ age e t j + gap p ∧ (gap p ≤ age e t i → j ∈ e.sched t) := by
  obtain ⟨l1, l2, -, -, -, l6, -⟩ := lens p
  by_cases hg : gap p ≤ age e t i
  swap
  · exact ⟨by omega, fun h0 => absurd h0 hg⟩
  obtain ⟨s, -, hs⟩ := awake_of_age (e := e) (i := i) (t := t) (by omega)
  obtain ⟨r, -, hr, hr0⟩ := first_wake hs
  have hage := age_eq_sub (e := e) R.wake.1 hr hr0
  rw [hage t] at hg
  have h2 : ∀ x < lenT p, status e (r + startClock p + x) i ≠ 2 ∧
      phase e (r + startClock p + x) i = p ∧ off e (r + startClock p + x) i = x := fun x hx => by
    have h3 := not_stopped_before R hi (show r + startClock p + x ≤ t by omega) ht
    have h4 := hage (r + startClock p + x)
    obtain ⟨h5, h6⟩ := phase_at R hi (p := p) h3 (by omega) (by omega)
    exact ⟨h3, h5, by omega⟩
  have hv := explo_visits (e := e) (i := i) (s := r + startClock p) (N := size p) hc hn
    (fun t => R.follows t i hi) (fun x _ => R.wake.1.mono (by omega) hr) (fun x hx => by
      have hx' : x < lenT p := lenT_eq p ▸ hx
      obtain ⟨h3, h4, h5⟩ := h2 x hx'
      rw [decision_act R hi h3 (by rw [h4, h5]; omega), out, h4, h5, rule_a hx', explo,
        List.getD_eq_getElem _ _ hx])
  have h5 : j ∈ e.sched (r + startClock p + lenT p) :=
    lenT_eq p ▸ R.all_awake (R.wake.1.mono (Nat.le_add_right _ _) hr) hv hj
  have h6 := age_run (e := e) R.wake.1 (show r + startClock p + lenT p ≤ t by omega) h5
  exact ⟨by rw [hage t]; omega, fun _ => R.wake.1.mono (by omega) h5⟩

/-! ### Where a status comes from -/
/-- the round before a round with a status other than 0 -/
theorem pred (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h0 : status e (t + 1) i ≠ 0)
    (h2 : status e t i ≠ 2) : i ∈ e.sched t ∧ phase e (t + 1) i = phase e t i ∧
      off e (t + 1) i = off e t i + 1 ∧
      ((off e t i = 2 * lenT (phase e t i) ∧ lab h i ∈ keys (phase e t i) ∧
          status e (t + 1) i = 1 ∧ agentPosition e (t + 1) i = agentPosition e t i) ∨
        (2 * lenT (phase e t i) < off e t i ∧ status e (t + 1) i = (lateOut h e t i).1 ∧
          agentPosition e (t + 1) i =
            RetraceWalk.actMove w.G (agentPosition e t i) (lateOut h e t i).2)) := by
  by_cases hs : i ∈ e.sched t
  swap
  · exact absurd (asleep' R hi hs).2.2.1 h0
  rcases Nat.lt_or_ge (off e t i) (actLen (phase e t i)) with hτ | hτ
  swap
  · exact absurd (step_back R hi hs h2 hτ).2.1 h0
  obtain ⟨s1, s2, s3, s4, -⟩ := step_act R hi hs h2 hτ
  refine ⟨hs, s1, s2, ?_⟩
  rw [s3] at h0 ⊢
  rw [s4]
  unfold out at h0 ⊢
  rcases Nat.lt_or_ge (off e t i) (lenT (phase e t i)) with h3 | h3
  · rw [rule_a h3] at h0; exact absurd rfl h0
  rcases Nat.lt_or_ge (off e t i) (2 * lenT (phase e t i)) with h4 | h4
  · rw [rule_b h3 h4] at h0; exact absurd rfl h0
  rcases Nat.eq_or_lt_of_le h4 with h5 | h5
  · rw [rule_c h5.symm] at h0 ⊢
    by_cases h6 : lab h i ∈ keys (phase e t i)
    · exact Or.inl ⟨h5.symm, h6, ite_eq_left h6, rfl⟩
    · exact absurd (ite_eq_right h6) h0
  · rw [rule_d h5]; exact Or.inr ⟨h5, rfl, rfl⟩

/-- a builder has a label of the hypothesis and its round lies in the building period -/
theorem builder_inv (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : status e t i = 1) :
    lab h i ∈ keys (phase e t i) ∧ arrive (phase e t i) ≤ off e t i ∧
      off e t i ≤ arrive (phase e t i) + 2 * gap (phase e t i) := by
  induction t with
  | zero => have := (at_zero R i).2.2.1; omega
  | succ t ih =>
    have h2 : status e t i ≠ 2 := fun h2 => by
      have h3 := (step_stopped R hi h2).1
      unfold status at *
      rw [h3] at hs; omega
    obtain ⟨-, h3, h4, h5⟩ := pred R hi (by omega) h2
    have l3 := (lens (phase e t i)).2.2.1
    rw [h3, h4]
    rcases h5 with ⟨h5, h6, -⟩ | ⟨h5, h6, -⟩
    · exact ⟨h6, by omega, by omega⟩
    · rw [hs] at h6
      obtain ⟨h7, h8⟩ := (late_inv h2).1 h6.symm
      obtain ⟨h9, h10, -⟩ := ih h7
      exact ⟨h9, by omega, by omega⟩

/-- where a group status comes from: the formation, the red period, a turn, or the tower -/
theorem group_inv (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t c p : ℕ}
    (hp : phase e (t + 1) i = p) (hs : status e (t + 1) i = c + 3) :
    phase e t i = p ∧ status e t i ≠ 2 ∧
    ((c = 0 ∧ status e t i = 1 ∧ thr f p ≤ cnt e t (agentPosition e t i) (Ready p) ∧
        agentPosition e (t + 1) i = agentPosition e t i) ∨
      (∃ c0, c = c0 + 1 ∧ status e t i = c0 + 3 ∧ c0 < redLen p ∧
        thr f p ≤ cnt e t (agentPosition e t i) (InGroup p c0) ∧
        agentPosition e (t + 1) i = agentPosition e t i) ∨
      (∃ c0, c = c0 + 1 ∧ status e t i = c0 + 3 ∧ redLen p ≤ c0 ∧ c0 < towerAge p ∧
        (((c0 - redLen p) / turn p = (keys p).idxOf (lab h i) ∧
            ∀ v, (f + 1 ≤ ((others e t i).filter (InGroup p c0)).card → agentPosition e t i = v) →
              Check w.G v (agentPosition e t i) (instr p c0) ∧
              agentPosition e (t + 1) i = moveI w.G (agentPosition e t i) (instr p c0)) ∨
          ((c0 - redLen p) / turn p ≠ (keys p).idxOf (lab h i) ∧
            agentPosition e (t + 1) i = agentPosition e t i))) ∨
      (∃ c0, c = c0 + 1 ∧ (status e t i = c0 + 3 ∨ status e t i = 0) ∧ towerAge p ≤ c0 ∧
        c0 < towerAge p + lenT p ∧
        thr f p ≤ cnt e t (agentPosition e t i) (InGroup p c0))) := by
  have h2 : status e t i ≠ 2 := fun h2 => by
    have h3 := (step_stopped R hi h2).1
    unfold status at *
    rw [h3] at hs; omega
  obtain ⟨-, h3, -, h5⟩ := pred R hi (by omega) h2
  rw [hp] at h3
  refine ⟨h3.symm, h2, ?_⟩
  rcases h5 with ⟨-, -, h5, -⟩ | ⟨-, h5, h6⟩
  · omega
  rw [hs] at h5
  have h7 := (show Inv f w.D (lab h i) _ _ (others e t i) (here e t (agentPosition e t i))
    (phase e t i) (off e t i) (status e t i) (lateOut h e t i) from late_inv h2).2.1 c h5.symm
  rw [← h3] at h7
  rcases h7 with ⟨a1, a2, a3, a4⟩ | ⟨c0, a1, a2, a3, a4, a5⟩ | ⟨c0, a1, a2, a3, a4, a5⟩ |
    ⟨c0, a1, a2, a3, a4, a5, -⟩
  · exact Or.inl ⟨a1, a2, a3, by rw [h6, a4]; rfl⟩
  · exact Or.inr (Or.inl ⟨c0, a1, a2, a3, a4, by rw [h6, a5]; rfl⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨c0, a1, a2, a3, a4, ?_⟩))
    rcases a5 with ⟨a5, a6⟩ | ⟨a5, a6⟩
    · refine Or.inl ⟨a5, fun v hv => ?_⟩
      rw [a6] at h5 h6
      rw [h6]
      exact check_sound (instr p c0) (by omega) hv
    · refine Or.inr ⟨a5, ?_⟩
      rw [h6, a6]; rfl
  · exact Or.inr (Or.inr (Or.inr ⟨c0, a1, a2, a3, a4, a5⟩))

/-- where a stop comes from -/
theorem stop_inv (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h2 : status e t i ≠ 2)
    (hs : status e (t + 1) i = 2) : agentPosition e (t + 1) i = agentPosition e t i ∧
      ∃ c0, towerAge (phase e t i) + lenT (phase e t i) ≤ c0 ∧
        thr f (phase e t i) ≤ cnt e t (agentPosition e t i) (InGroup (phase e t i) c0) := by
  obtain ⟨-, -, -, h5⟩ := pred R hi (by omega) h2
  rcases h5 with ⟨-, -, h5, -⟩ | ⟨-, h5, h6⟩
  · omega
  rw [hs] at h5
  obtain ⟨a1, a2⟩ := (late_inv h2).2.2 h5.symm
  have h8 : (lateOut h e t i).2 = .stay := a1
  exact ⟨by rw [h6, h8]; rfl, a2⟩

/-- the age of a group is at most the age at which its tower stops -/
theorem group_le (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t c p : ℕ} (hp : phase e t i = p)
    (hs : status e t i = c + 3) : c ≤ towerAge p + lenT p := by
  have := (lens p).2.2.2.2.1
  cases t with
  | zero => have := (at_zero R i).2.2.1; omega
  | succ t =>
    obtain ⟨-, -, h3 | ⟨c0, h3, h4, h5, -⟩ | ⟨c0, h3, h4, h5, h6, -⟩ | ⟨c0, h3, h4, h5, h6, -⟩⟩ :=
      group_inv R hi hp hs <;> omega

/-! ### B. One group (Lemmas 4.3, 4.4, 4.6) -/
/-- A group member of age `c`, up to the start of the tower, was a builder at a node with
enough orange builders, and in its red period its group was large enough at that node -/
theorem group_origin (R : ByzRun False f h e F) {i} (hi : i ∉ F) {p c : ℕ} (hcT : c ≤ towerAge p)
    {t : ℕ} (hp : phase e t i = p) (hs : status e t i = c + 3) :
    ∃ a, t = a + 1 + c ∧ lab h i ∈ keys p ∧
      thr f p ≤ cnt e a (agentPosition e a i) (Ready p) ∧
      (c ≤ redLen p → agentPosition e t i = agentPosition e a i) ∧
      ∀ c' < c, c' < redLen p → thr f p ≤ cnt e (a + 1 + c') (agentPosition e a i) (InGroup p c') := by
  induction c generalizing t with
  | zero =>
    cases t with
    | zero => have := (at_zero R i).2.2.1; omega
    | succ t =>
      obtain ⟨g1, -, ⟨-, h1, h2, h3⟩ | ⟨c0, h3, -⟩ | ⟨c0, h3, -⟩ | ⟨c0, h3, -⟩⟩ :=
        group_inv R hi hp hs
      · exact ⟨t, rfl, by rw [← g1]; exact (builder_inv R hi h1).1, h2, fun _ => h3,
          fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
      all_goals omega
  | succ c ih =>
    cases t with
    | zero => have := (at_zero R i).2.2.1; omega
    | succ t =>
      obtain ⟨g1, -, ⟨h1, -⟩ | ⟨c0, h1, h2, h3, h4, h5⟩ | ⟨c0, h1, h2, h3, -⟩ |
        ⟨c0, h1, h2, h3, -⟩⟩ := group_inv R hi hp hs
      · omega
      · obtain rfl : c = c0 := by omega
        obtain ⟨a, a1, a2, a3, a4, a5⟩ := ih (by omega) g1 h2
        refine ⟨a, by omega, a2, a3, fun _ => h5.trans (a4 (by omega)), fun c' hc' hr => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h6 | rfl
        · exact a5 c' h6 hr
        · rw [← a4 (by omega), ← a1]; exact h4
      · obtain rfl : c = c0 := by omega
        obtain ⟨a, a1, a2, a3, a4, a5⟩ := ih (by omega) g1 h2
        exact ⟨a, by omega, a2, a3, fun h6 => by omega, fun c' hc' hr => a5 c' (by omega) hr⟩
      · omega

/-- an agent that is orange or in a group before its tower has a label of the hypothesis -/
theorem key_of (R : ByzRun False f h e F) {p a : ℕ} {j} (hj : j ∉ F)
    (hs : Ready p (shown e a j) ∨ ∃ c ≤ towerAge p, InGroup p c (shown e a j)) :
    lab h j ∈ (keys p).toFinset := by
  rw [List.mem_toFinset]
  rcases hs with ⟨h1, h2, -⟩ | ⟨c, hc, h1, h2⟩
  · have := (builder_inv R hj h2).1
    rwa [show phase e a j = p from h1] at this
  · obtain ⟨a, -, h3, -⟩ := group_origin R hj hc h1 h2
    exact h3

/-- Equal phase and equal age: one group. It holds in EVERY phase, also when `size p < n`, where the
clocks are not synchronised. -/
theorem same_group (R : ByzRun False f h e F) (hinj : Function.Injective w.labels) {i j} (hi : i ∉ F)
    (hj : j ∉ F) {a c p : ℕ} (hpi : phase e (a + 1 + c) i = p) (hpj : phase e (a + 1 + c) j = p)
    (hc : c ≤ towerAge p) (hsi : status e (a + 1 + c) i = c + 3)
    (hsj : status e (a + 1 + c) j = c + 3) : agentPosition e a j = agentPosition e a i := by
  obtain ⟨a1, h1, -, h2, -⟩ := group_origin R hi hc hpi hsi
  obtain ⟨a2, h3, -, h4, -⟩ := group_origin R hj hc hpj hsj
  obtain rfl : a = a1 := by omega
  obtain rfl : a = a2 := by omega
  by_contra hne
  exact no_two_groups R hinj (keys_card f p) (thr_pos f p) (Ready p) (Ready p) (Or.inl hne)
    (fun l hl hls => key_of R hl (Or.inl (hls.elim id id))) h4 h2

/-- a red group and enough orange builders in one round are impossible -/
theorem clash (R : ByzRun False f h e F) (hinj : Function.Injective w.labels) {a c p : ℕ}
    {u v : Fin w.n} (hc : c ≤ towerAge p) (h1 : thr f p ≤ cnt e a u (InGroup p c))
    (h2 : thr f p ≤ cnt e a v (Ready p)) : False := by
  refine no_two_groups R hinj (keys_card f p) (thr_pos f p) (InGroup p c) (Ready p)
    (Or.inr fun x hx hx' => ?_)
    (fun j hj hjs => key_of R hj (hjs.elim (fun h3 => Or.inr ⟨c, hc, h3⟩) Or.inl)) h1 h2
  have h3 := hx.2
  have h4 := hx'.2.1
  omega

/-! ### C. The size is right (Lemma 4.5) -/
/-- the check of a turn is an element of the script -/
theorem instr_eq {p c l : ℕ} (hc : redLen p ≤ c) (hq : (c - redLen p) / turn p = (keys p).idxOf l) :
    (checks p).take (prog p (c + 1) l) = (checks p).take (prog p c l) ++ [instr p c] ∧
      ∃ hx : prog p c l < (checks p).length, instr p c = (checks p)[prog p c l] := by
  obtain ⟨h1, h2, h3⟩ := prog_own hc hq
  have h4 : prog p c l < (checks p).length := by rw [h1]; exact h3
  have h5 : instr p c = (checks p)[prog p c l] := by
    unfold instr
    rw [← h1, List.getD_eq_getElem _ _ h4]
  exact ⟨by rw [h2, ← h1, List.take_succ_eq_append_getElem h4, h5], h4, h5⟩

/-- **Position in the turns.** A group member stands where the passed part of the script leads: at the
node of its group before and after its turn. A passed token check means that it is at that node: among
`f + 1` other agents that show its phase and age one is nonfaulty, by `same_group` it belongs to the
group, and it is not in its turn, because the labels differ. -/
theorem turn_position (R : ByzRun False f h e F) (hinj : Function.Injective w.labels) {p a c : ℕ}
    (hc : c ≤ towerAge p) : ∀ i ∉ F, phase e (a + 1 + c) i = p → status e (a + 1 + c) i = c + 3 →
      Passes w.G (agentPosition e a i) (agentPosition e a i)
          ((checks p).take (prog p c (lab h i))) ∧
        agentPosition e (a + 1 + c) i =
          run w.G (agentPosition e a i) ((checks p).take (prog p c (lab h i))) := by
  induction c with
  | zero =>
    intro i hi hp hs
    obtain ⟨a1, h1, -, -, h2, -⟩ := group_origin R hi hc hp hs
    obtain rfl : a = a1 := by omega
    rw [prog_red (Nat.zero_le _), List.take_zero]
    exact ⟨trivial, h2 (Nat.zero_le _)⟩
  | succ c ih =>
    intro i hi hp hs
    have hp' : phase e (a + 1 + c + 1) i = p := hp
    obtain ⟨g1, -, ⟨h1, -⟩ | ⟨c0, h1, h2, h3, h4, h5⟩ | ⟨c0, h1, h2, h3, h4, h5⟩ |
      ⟨c0, h1, h2, h3, -⟩⟩ := group_inv R hi hp' hs
    · omega
    · obtain rfl : c = c0 := by omega
      obtain ⟨-, i2⟩ := ih (by omega) i hi g1 h2
      rw [prog_red (by omega), List.take_zero] at i2 ⊢
      exact ⟨trivial, h5.trans i2⟩
    · obtain rfl : c = c0 := by omega
      obtain ⟨i1, i2⟩ := ih (by omega) i hi g1 h2
      rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · obtain ⟨h7, -⟩ := instr_eq h3 h5
        obtain ⟨h8, h9⟩ := h6 (agentPosition e a i) fun hcard => by
          obtain ⟨j, hj, hji, hjp, hj1, hj2⟩ := witness_other R _ hcard
          have h10 := same_group R hinj hi hj g1 hj1 (by omega) h2 hj2
          obtain ⟨j1, j2⟩ := ih (by omega) j hj hj1 hj2
          have h11 : (c - redLen p) / turn p ≠ (keys p).idxOf (lab h j) := fun h12 => by
            rw [h5] at h12
            obtain ⟨_, -, h13, -⟩ := group_origin R hi (by omega) g1 h2
            have h14 := (List.idxOf_inj h13).1 h12
            exact hji (Fin.cast_injective h (hinj h14.symm))
          rw [← hjp, j2, h10]
          rw [h10] at j1
          rcases (prog_other fun _ => h11).2 with h12 | h12
          · rw [h12, List.take_zero]; rfl
          · rw [h12, take_turn] at j1 ⊢
            exact run_script j1
        rw [h7, passes_append, run_append, ← i2]
        exact ⟨⟨i1, h8, trivial⟩, h9⟩
      · rw [(prog_other fun _ => h5).1]
        exact ⟨i1, h6.trans i2⟩
    · omega

/-- when the turns are over a group member has passed the whole script and is at the node of its group -/
theorem turns_over (R : ByzRun False f h e F) (hinj : Function.Injective w.labels) {p t : ℕ} {i}
    (hi : i ∉ F) (hp : phase e t i = p) (hs : status e t i = towerAge p + 3) :
    ∃ a, t = a + 1 + towerAge p ∧ agentPosition e t i = agentPosition e a i ∧
      Passes w.G (agentPosition e a i) (agentPosition e a i) (checks p) := by
  obtain ⟨a, rfl, h1, -⟩ := group_origin R hi le_rfl hp hs
  obtain ⟨h2, h3⟩ := turn_position R hinj le_rfl i hi hp hs
  rw [prog_end h1, take_turn] at h2 h3
  exact ⟨a, rfl, h3.trans (run_script h2), h2⟩

/-- a tower of index `δ` had the age `towerAge` exactly `δ` rounds ago -/
theorem tower_origin (R : ByzRun False f h e F) {p δ : ℕ} : ∀ {t : ℕ} {i}, i ∉ F → phase e t i = p →
    status e t i = towerAge p + δ + 3 → ∃ t0, t = t0 + δ ∧ ∃ j ∉ F, phase e t0 j = p ∧
      status e t0 j = towerAge p + 3 := by
  have hR := (lens p).2.2.2.2.1
  induction δ with
  | zero => intro t i hi hp hs; exact ⟨t, rfl, i, hi, hp, hs⟩
  | succ δ ih =>
    intro t i hi hp hs
    cases t with
    | zero => have := (at_zero R i).2.2.1; omega
    | succ t =>
      obtain ⟨g1, -, ⟨h1, -⟩ | ⟨c0, h1, h2, h3, -⟩ | ⟨c0, h1, h2, h3, h4, -⟩ |
        ⟨c0, h1, h2, h3, h4, h5⟩⟩ := group_inv R hi hp hs
      · omega
      · omega
      · omega
      · obtain ⟨j, hj, -, hj1, hj2⟩ := witness R (thr_pos f p) _ h5
        obtain ⟨t0, h6, h7⟩ := ih hj hj1 (hj2.trans (by omega))
        exact ⟨t0, by omega, h7⟩

/-- Lemma 4.5: **no tower in a phase with `size p < n`** -/
theorem size_right (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) {t c p : ℕ} {i} (hi : i ∉ F) (hp : phase e t i = p) (hct : towerAge p ≤ c)
    (hs : status e t i = c + 3) : w.n ≤ size p := by
  obtain ⟨t0, -, j, hj, h1, h2⟩ := tower_origin R (δ := c - towerAge p) hi hp (by omega)
  obtain ⟨a, -, -, h3⟩ := turns_over R hinj hj h1 h2
  exact card_le_of_passes w.G w.H w.compat hc _ _ h3

/-- around an orange builder of a phase with `n ≤ size p` all nonfaulty agents are active, and their
clocks are close -/
theorem window (R : ByzRun False f h e F) (hc : w.H.Connected) {p : ℕ} (hn : w.n ≤ size p) {m}
    (hm : m ∉ F) {a t : ℕ} (hat : a ≤ t) (hr : Running e F t) (hrd : Ready p (shown e a m)) :
    ∀ j ∉ F, j ∈ e.sched a ∧ startClock p + arrive p + (t - a) ≤ age e t j ∧
      age e t j ≤ startClock p + arrive p + 3 * gap p + (t - a) := by
  intro j hj
  have l3 := (lens p).2.2.1
  have hra := Running.mono R hat hr
  obtain ⟨h1, -, h3, h4⟩ := hrd
  have h1' : phase e a m = p := h1
  have h3' : arrive p + gap p ≤ off e a m := h3
  have h4' : off e a m ≤ arrive p + 2 * gap p := h4
  have h5 := (clock_eq_age R hm (hra m hm)).1
  rw [h1'] at h5
  have g1 := (clock_gap R hc hn hm hj (hra m hm)).1
  have g2 := (clock_gap R hc hn hj hm (hra j hj)).1
  have hs := (clock_gap R hc hn hm hj (hra m hm)).2 (by omega)
  have h6 := age_run (e := e) R.wake.1 hat hs
  exact ⟨hs, by omega, by omega⟩

/-- Lemma 4.3: for some time after an orange builder all nonfaulty agents are still in its phase -/
theorem window_phase (R : ByzRun False f h e F) (hc : w.H.Connected) {p : ℕ} (hn : w.n ≤ size p) {m}
    (hm : m ∉ F) {a t : ℕ} (hat : a ≤ t) (hr : Running e F t) (hrd : Ready p (shown e a m))
    (hlt : t - a ≤ lenT p + 3 * gap p + turns p + 10) : ∀ j ∉ F, j ∈ e.sched t ∧ phase e t j = p ∧
      arrive p + (t - a) ≤ off e t j ∧ off e t j ≤ arrive p + 3 * gap p + (t - a) := by
  intro j hj
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := lens p
  obtain ⟨h1, h2, h3⟩ := window R hc hn hm hat hr hrd j hj
  obtain ⟨h4, h5⟩ := phase_at R hj (p := p) (hr j hj) (by omega) (by omega)
  exact ⟨R.wake.1.mono hat h1, h4, by omega, by omega⟩

/-- Lemmas 4.4 and 4.6: in a phase with `n ≤ size p`, when a group starts its tower, every other
nonfaulty agent is in the same group at the same node, or waits; `a` is the round of the formation -/
theorem one_tower (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) {t p : ℕ} (hr : Running e F t) {i} (hi : i ∉ F) (hn : w.n ≤ size p)
    (hp : phase e t i = p) (hs : status e t i = towerAge p + 3) :
    (∃ a, t = a + 1 + towerAge p ∧ ∃ m ∉ F, Ready p (shown e a m)) ∧ ∀ j ∉ F,
      (status e t j = towerAge p + 3 ∧ agentPosition e t j = agentPosition e t i) ∨
        status e t j = 0 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := lens p
  obtain ⟨a, ha, -, h2, -, h3⟩ := group_origin R hi le_rfl hp hs
  obtain ⟨m, hm, -, hrd⟩ := witness R (thr_pos f p) _ h2
  refine ⟨⟨a, ha, m, hm, hrd⟩, fun j hj => ?_⟩
  obtain ⟨-, w1, w2, w3⟩ := window_phase R hc hn hm (by omega) hr hrd (by omega) j hj
  rcases Nat.lt_or_ge (status e t j) 3 with h4 | h4
  · have h5 := hr j hj
    rcases Nat.eq_zero_or_pos (status e t j) with h6 | h6
    · exact Or.inr h6
    · have h7 := (builder_inv R hj (t := t) (by omega)).2.2
      rw [w1] at h7
      omega
  left
  obtain ⟨c, hcs⟩ : ∃ c, status e t j = c + 3 := ⟨status e t j - 3, by omega⟩
  -- two formations of the phase are at most `2 G` rounds apart
  have near : ∀ {a a' m m'}, m ∉ F → m' ∉ F → a ≤ a' → a' ≤ t → Ready p (shown e a m) →
      Ready p (shown e a' m') → a' - a ≤ 2 * gap p := by
    intro a a' m m' hm hm' h1 h2 h3 h4
    have hra := Running.mono R h2 hr
    have h5 := (window R hc hn hm h1 hra h3 m' hm').2.1
    have h6 := (clock_eq_age R hm' (hra m' hm')).1
    have h7 : phase e a' m' = p := h4.1
    have h8 : off e a' m' ≤ arrive p + 2 * gap p := h4.2.2.2
    rw [h7] at h6
    omega
  rcases Nat.lt_or_ge (towerAge p) c with hcR | hcR
  · -- an older tower: its red period meets the formation
    exfalso
    obtain ⟨t0, h5, j', hj', h6, h7⟩ :=
      tower_origin R (δ := c - towerAge p) hj w1 (by omega)
    obtain ⟨a0, ha0, -, b2, -, b3⟩ := group_origin R hj' le_rfl h6 h7
    obtain ⟨m0, hm0, -, hrd0⟩ := witness R (thr_pos f p) _ b2
    have h8 := near hm0 hm (show a0 ≤ a by omega) (by omega) hrd0 hrd
    have b4 := b3 (a - a0 - 1) (by omega) (by omega)
    rw [show a0 + 1 + (a - a0 - 1) = a by omega] at b4
    exact clash R hinj (by omega) b4 h2
  · obtain ⟨a', ha', -, b2, -⟩ := group_origin R hj hcR w1 hcs
    rcases Nat.lt_or_ge c (towerAge p) with hlt | hge
    · -- a younger group: it formed in the red period
      exfalso
      obtain ⟨m', hm', -, hrd'⟩ := witness R (thr_pos f p) _ b2
      have h8 := near hm hm' (show a ≤ a' by omega) (by omega) hrd hrd'
      have b4 := h3 (a' - a - 1) (by omega) (by omega)
      rw [show a + 1 + (a' - a - 1) = a' by omega] at b4
      exact clash R hinj (by omega) b4 b2
    · obtain rfl : c = towerAge p := by omega
      refine ⟨hcs, ?_⟩
      obtain ⟨a1, h5, h6, -⟩ := turns_over R hinj hi hp hs
      obtain ⟨a2, h7, h8, -⟩ := turns_over R hinj hj w1 hcs
      obtain rfl : a2 = a1 := by omega
      subst h5
      rw [h6, h8]
      exact same_group R hinj hi hj hp w1 le_rfl hs hcs

/-! ### D. The tower (Lemma 4.7) -/
/-- the node of a tower of index `c` that started at `v` -/
def towerNode (w : GraphAgentInstance) (p : ℕ) (v : Fin w.n) (c : ℕ) : Fin w.n :=
  RetraceWalk.follow w.G v ((exploSeq (size p)).take c)

/-- one step of EXPLO -/
theorem follow_succ {p y : ℕ} (hy : y < lenT p) (v : Fin w.n) :
    RetraceWalk.actMove w.G (towerNode w p v y) (explo w.D (w.G.degree (towerNode w p v y)) p y) =
      towerNode w p v (y + 1) := by
  rw [← lenT_eq] at hy
  unfold explo
  rw [actMove_portAct]
  unfold towerNode
  rw [List.take_succ_eq_append_getElem hy, RetraceWalk.follow_append, List.getD_eq_getElem _ _ hy]

/-- a tower of index `c`: all nonfaulty agents are in it, or wait at nodes it has not visited -/
def TowerAt (e : GroupRun init (dec f) stop k w) (F : Set (Agent init (dec f) stop k)) (p : ℕ)
    (v : Fin w.n) (t c : ℕ) : Prop :=
  (∃ i ∉ F, status e t i = towerAge p + c + 3) ∧
  (∀ j ∉ F, j ∈ e.sched t ∧ phase e t j = p ∧ arrive p + 2 * gap p < off e t j ∧
    off e t j ≤ arrive p + 3 * gap p + 1 + towerAge p + c) ∧
  ∀ j ∉ F, (status e t j = towerAge p + c + 3 ∧ agentPosition e t j = towerNode w p v c) ∨
    (status e t j = 0 ∧ ∀ c' < c, agentPosition e t j ≠ towerNode w p v c')

/-- a node with enough agents of a tower status is the node of the tower, and the index is `c` -/
theorem TowerAt.at_tower (R : ByzRun False f h e F) {t c c1 p : ℕ} {u v : Fin w.n}
    (ht : TowerAt e F p v t c) (h1 : thr f p ≤ cnt e t u (InGroup p c1)) :
    c1 = towerAge p + c ∧ u = towerNode w p v c := by
  obtain ⟨j, hj, hu, -, hj2⟩ := witness R (thr_pos f p) _ h1
  have hj3 : status e t j = c1 + 3 := hj2
  rcases ht.2.2 j hj with ⟨h2, h3⟩ | ⟨h2, -⟩
  · exact ⟨by omega, hu.symm.trans h3⟩
  · omega

/-- one round after the arrival -/
theorem step_late (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∈ e.sched t)
    (h2 : status e t i ≠ 2) (hτ : off e t i < actLen (phase e t i))
    (hl : 2 * lenT (phase e t i) < off e t i) :
    phase e (t + 1) i = phase e t i ∧ off e (t + 1) i = off e t i + 1 ∧
      status e (t + 1) i = (lateOut h e t i).1 ∧ agentPosition e (t + 1) i =
        RetraceWalk.actMove w.G (agentPosition e t i) (lateOut h e t i).2 := by
  obtain ⟨s1, s2, s3, s4, -⟩ := step_act R hi hs h2 hτ
  unfold out at s3 s4
  rw [rule_d hl] at s3 s4
  exact ⟨s1, s2, s3, s4⟩

/-- what the agents of a tower round do: with enough agents all at the node of the tower act as the
group, the others wait; without, everybody waits -/
theorem TowerAt.act (R : ByzRun False f h e F) {t c p : ℕ} {v : Fin w.n} (hcT : c ≤ lenT p)
    (ht : TowerAt e F p v t c) : ∀ j ∉ F, phase e (t + 1) j = p ∧ off e (t + 1) j = off e t j + 1 ∧
      ((thr f p ≤ cnt e t (towerNode w p v c) (InGroup p (towerAge p + c)) ∧
          agentPosition e t j = towerNode w p v c ∧
          status e (t + 1) j =
            (towerAct w.D (w.G.degree (towerNode w p v c)) p (towerAge p + c)).1 ∧
          agentPosition e (t + 1) j = RetraceWalk.actMove w.G (towerNode w p v c)
            (towerAct w.D (w.G.degree (towerNode w p v c)) p (towerAge p + c)).2) ∨
        (thr f p ≤ cnt e t (towerNode w p v c) (InGroup p (towerAge p + c)) ∧
          agentPosition e t j ≠ towerNode w p v c ∧ status e t j = 0 ∧
          status e (t + 1) j = 0 ∧ agentPosition e (t + 1) j = agentPosition e t j) ∨
        (¬ thr f p ≤ cnt e t (towerNode w p v c) (InGroup p (towerAge p + c)) ∧
          status e (t + 1) j = 0)) := by
  intro j hj
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := lens p
  obtain ⟨hs, k1, k2, k3⟩ := ht.2.1 j hj
  have h2 : status e t j ≠ 2 := by rcases ht.2.2 j hj with h1 | h1 <;> omega
  obtain ⟨s1, s2, s3, s4⟩ := step_late R hj hs h2 (by rw [k1]; omega) (by rw [k1]; omega)
  refine ⟨s1.trans k1, s2, ?_⟩
  unfold lateOut at s3 s4
  rw [k1] at s3 s4
  rcases ht.2.2 j hj with ⟨h1, h3⟩ | ⟨h1, -⟩
  · rw [h1, h3, late_tower (Nat.le_add_right _ _)] at s3 s4
    by_cases hκ : thr f p ≤ cnt e t (towerNode w p v c) (InGroup p (towerAge p + c))
    · left
      rw [ite_eq_left (show _ ≤ (Multiset.filter _ _).card from hκ)] at s3 s4
      exact ⟨hκ, h3, s3, s4⟩
    · right; right
      rw [ite_eq_right (show ¬ _ ≤ (Multiset.filter _ _).card from hκ)] at s3
      exact ⟨hκ, s3⟩
  · rw [h1] at s3 s4
    rcases late_wait (f := f) (D := w.D) (l := lab h j) (d := w.G.degree (agentPosition e t j))
      (arr := (PortGraph.mask w.G).rev (agentPosition e t j)) (o := others e t j)
      (all := here e t (agentPosition e t j)) (p := p) (r := off e t j) with
      ⟨j1, h4, h5, h6⟩ | ⟨h5, h6⟩
    · left
      obtain ⟨h7, h8⟩ := ht.at_tower R h5
      rw [h6, h7, h8] at s3 s4
      refine ⟨?_, h8, s3, s4⟩
      rw [← h8, ← h7]; exact h5
    · right
      rw [h6] at s3 s4
      by_cases hκ : thr f p ≤ cnt e t (towerNode w p v c) (InGroup p (towerAge p + c))
      · left
        refine ⟨hκ, fun h7 => h5 c hcT ?_, h1, s3, s4⟩
        rw [h7]; exact hκ
      · exact Or.inr ⟨hκ, s3⟩

/-- one round of a tower: it goes on with all agents of its node, or all nonfaulty agents wait -/
theorem tower_step (R : ByzRun False f h e F) {t c p : ℕ} {v : Fin w.n} (hcT : c < lenT p)
    (ht : TowerAt e F p v t c) :
    TowerAt e F p v (t + 1) (c + 1) ∨ ∀ i ∉ F, status e (t + 1) i = 0 := by
  have hact := ht.act R hcT.le
  by_cases hκ : thr f p ≤ cnt e t (towerNode w p v c) (InGroup p (towerAge p + c))
  swap
  · right
    intro j hj
    rcases (hact j hj).2.2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 hκ
    · exact absurd h1 hκ
    · exact h1
  left
  have hg := towerAct_lt (D := w.D) (d := w.G.degree (towerNode w p v c))
    (show towerAge p + c < towerAge p + lenT p by omega)
  rw [Nat.add_sub_cancel_left] at hg
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj, hv, -⟩ := witness R (thr_pos f p) _ hκ
    refine ⟨j, hj, ?_⟩
    rcases (hact j hj).2.2 with ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩
    · rw [h1, hg]; show _ + 4 = _; omega
    · exact absurd hv h1
    · exact absurd hκ h1
  · obtain ⟨k0, k1, k2, k3⟩ := ht.2.1 j hj
    obtain ⟨h1, h2, -⟩ := hact j hj
    exact ⟨R.wake.1.mono (Nat.le_succ t) k0, h1, by omega, by omega⟩
  · rcases (hact j hj).2.2 with ⟨-, h0, h1, h2⟩ | ⟨-, h1, h2, h3, h4⟩ | ⟨h1, -⟩
    · left
      rw [h1, h2, hg]
      exact ⟨by show _ + 4 = _; omega, follow_succ hcT v⟩
    · right
      refine ⟨h3, fun c' hc' => ?_⟩
      rw [h4]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h6 | rfl
      · rcases ht.2.2 j hj with ⟨h7, -⟩ | ⟨-, h7⟩
        · omega
        · exact h7 c' h6
      · exact h1
    · exact absurd hκ h1

/-- a nonfaulty agent with a tower age is in a tower that contains or misses all others -/
theorem tower_of_status (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) {p : ℕ} (hn : w.n ≤ size p) {c : ℕ} : ∀ {t : ℕ} {i}, Running e F t → i ∉ F →
      phase e t i = p → status e t i = towerAge p + c + 3 → ∃ v, TowerAt e F p v t c := by
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := lens p
  induction c with
  | zero =>
    intro t i hr hi hp hs
    obtain ⟨⟨a, ha, m, hm, hrd⟩, h1⟩ := one_tower R hinj hc hr hi hn hp hs
    refine ⟨agentPosition e t i, ⟨i, hi, hs⟩, fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨h2, h3, h4, h5⟩ := window_phase R hc hn hm (by omega) hr hrd (by omega) j hj
      exact ⟨h2, h3, by omega, by omega⟩
    · rcases h1 j hj with ⟨h2, h3⟩ | h2
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h2, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro t i hr hi hp hs
    cases t with
    | zero => have := (at_zero R i).2.2.1; omega
    | succ t =>
      obtain ⟨g1, -, ⟨h1, -⟩ | ⟨c0, h1, h2, h3, -⟩ | ⟨c0, h1, h2, h3, h4, -⟩ |
        ⟨c0, h1, h2, h3, h4, h5⟩⟩ := group_inv R hi hp hs
      · omega
      · omega
      · omega
      · obtain ⟨j, hj, -, hj1, hj2⟩ := witness R (thr_pos f p) _ h5
        have hj3 : status e t j = c0 + 3 := hj2
        obtain ⟨v, hv⟩ := ih (Running.mono R (Nat.le_succ t) hr) hj hj1 (by omega)
        refine ⟨v, (tower_step R (by omega) hv).resolve_right fun h0 => ?_⟩
        have := h0 i hi
        omega

/-- Lemma 4.7: the first nonfaulty agents that stop are all nonfaulty agents, at one node -/
theorem stop_together (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) {t : ℕ} (hr : Running e F t) {i} (hi : i ∉ F)
    (hs : status e (t + 1) i = 2) : ∀ j ∉ F, status e (t + 1) j = 2 ∧ j ∈ e.sched (t + 1) ∧
      agentPosition e (t + 1) j = agentPosition e (t + 1) i := by
  obtain ⟨h1, c0, h2, h3⟩ := stop_inv R hi (hr i hi) hs
  obtain ⟨m, hm, -, hm1, hm2⟩ := witness R (thr_pos f _) _ h3
  generalize phase e t i = p at h2 h3 hm1
  have hm3 : status e t m = c0 + 3 := hm2
  have hle := group_le R hm hm1 hm3
  obtain rfl : c0 = towerAge p + lenT p := by omega
  have hn := size_right R hinj hc hm hm1 (Nat.le_add_right _ _) hm3
  obtain ⟨v, hv⟩ := tower_of_status R hinj hc hn hr hm hm1 hm3
  have hg := towerAct_ge (D := w.D) (d := w.G.degree (towerNode w p v (lenT p)))
    (le_refl (towerAge p + lenT p))
  have hact := hv.act R le_rfl
  have hat : ∀ j ∉ F, agentPosition e t j = towerNode w p v (lenT p) := by
    intro j hj
    rcases hv.2.2 j hj with ⟨-, h4⟩ | ⟨-, h4⟩
    · exact h4
    · obtain ⟨x, hx, hxv⟩ := exploSeq_isUXS.2.2 (size p) w.G w.H w.compat hc (by simpa using hn) v
        (agentPosition e t j)
      rw [lenT_eq] at hx
      rcases Nat.lt_or_ge x (lenT p) with h5 | h5
      · exact absurd hxv.symm (h4 x h5)
      · obtain rfl : x = lenT p := by omega
        exact hxv.symm
  have hκ : thr f p ≤ cnt e t (towerNode w p v (lenT p)) (InGroup p (towerAge p + lenT p)) := by
    rcases (hact i hi).2.2 with ⟨h4, -⟩ | ⟨h4, -⟩ | ⟨-, h4⟩
    · exact h4
    · exact h4
    · omega
  have key : ∀ j ∉ F, status e (t + 1) j = 2 ∧
      agentPosition e (t + 1) j = towerNode w p v (lenT p) := by
    intro j hj
    rcases (hact j hj).2.2 with ⟨-, -, h5, h6⟩ | ⟨-, h5, -⟩ | ⟨h5, -⟩
    · rw [h5, h6, hg]; exact ⟨rfl, rfl⟩
    · exact absurd (hat j hj) h5
    · exact absurd hκ h5
  intro j hj
  exact ⟨(key j hj).1, R.wake.1.mono (Nat.le_succ t) (hv.2.1 j hj).1,
    (key j hj).2.trans (key i hi).2.symm⟩

/-! ### E. The right hypothesis (Lemma 4.8) -/
/-- a phase whose hypothesis is true for the good agents; it depends on the instance only -/
theorem exists_good_phase (w : GraphAgentInstance) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) : ∃ p v, size p = w.n ∧ Passes w.G v v (checks p) ∧
      (∀ l, l ∈ keys p ↔ ∃ i : Fin w.team, i.val < w.goodCount ∧ w.labels i = l) ∧
      ∀ i : Fin w.team, i.val < w.goodCount → steps p (w.labels i) ≤ lenT p ∧
        towerNode w p (towerNode w p (w.start i) (lenT p)) (steps p (w.labels i)) = v := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨m, hm, hpass⟩ := exists_passes w.G w.H w.compat hc v
  have h1 : ∀ i : Fin w.team, ∃ j ≤ (exploSeq w.n).length,
      RetraceWalk.follow w.G (RetraceWalk.follow w.G (w.start i) (exploSeq w.n))
        ((exploSeq w.n).take j) = v := fun i =>
    exploSeq_isUXS.2.2 w.n w.G w.H w.compat hc (by simp) _ v
  choose b hb1 hb2 using h1
  let I : List (Fin w.team) := (List.finRange w.team).filter fun i => decide (i.val < w.goodCount)
  have hI : ∀ i, i ∈ I ↔ i.val < w.goodCount := fun i => by simp [I]
  let x : Hyp := (m, I.map fun i => (w.labels i, b i))
  have hx : hyp (Encodable.encode x) = x := by unfold hyp; exact Denumerable.ofNat_encode x
  have hsz : size (Encodable.encode x) = w.n := by unfold size; rw [hx]; exact hm
  refine ⟨Encodable.encode x, v, hsz, ?_, fun l => ?_, fun i hi => ?_⟩
  · unfold checks; rw [hx]; exact hpass
  · unfold keys
    rw [hx]
    simp only [x, List.map_map, List.mem_dedup, List.mem_map, Function.comp, hI]
  · have h2 : steps (Encodable.encode x) (w.labels i) = b i := by
      unfold steps
      rw [hx, lookup_map w.labels b hinj i I ((hI i).2 hi)]
      rfl
    rw [h2, ← lenT_eq]
    unfold towerNode
    rw [List.take_length, hsz]
    exact ⟨hb1 i, hb2 i⟩

/-- the two walks at the start of a phase -/
theorem early_pos (R : ByzRun False f h e F) {i} (hi : i ∉ F) {p : ℕ}
    (hst : steps p (lab h i) ≤ lenT p) {x : ℕ} (hx : x ≤ 2 * lenT p) : ∀ t, status e t i ≠ 2 →
      phase e t i = p → off e t i = x → agentPosition e t i =
        towerNode w p (towerNode w p (agentPosition e 0 i) (min x (lenT p)))
          (min (x - lenT p) (steps p (lab h i))) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := lens p
  induction x with
  | zero =>
    intro t h2 _ h0
    rw [(home_at_phase_start R hi h2 h0).1, Nat.zero_sub, Nat.zero_min, Nat.zero_min]
    rfl
  | succ x ih =>
    intro t h2 hp h0
    cases t with
    | zero => have := (at_zero R i).2.1; omega
    | succ t =>
      have hs : i ∈ e.sched t := by
        by_contra hs
        have := (asleep' R hi hs).2.1
        omega
      have h3 := not_stopped_before R hi (Nat.le_succ t) h2
      rcases Nat.lt_or_ge (off e t i) (actLen (phase e t i)) with hτ | hτ
      swap
      · rcases (step_back R hi hs h3 hτ).1 with ⟨-, h4, h5⟩ | ⟨-, -, h5⟩
        · rw [← h4, hp] at hτ; omega
        · omega
      obtain ⟨s1, s2, -, s4, -⟩ := step_act R hi hs h3 hτ
      have h4 : phase e t i = p := s1.symm.trans hp
      have h5 : off e t i = x := by omega
      have h6 := ih (by omega) t h3 h4 h5
      unfold out at s4
      rw [h4, h5] at s4
      rcases Nat.lt_or_ge x (lenT p) with h7 | h7
      · rw [rule_a h7, h6] at s4
        rw [s4, Nat.min_eq_left h7.le, Nat.min_eq_left h7, Nat.sub_eq_zero_of_le h7.le,
          Nat.sub_eq_zero_of_le h7, Nat.zero_min]
        exact follow_succ h7 _
      · rw [rule_b h7 (by omega)] at s4
        rw [Nat.min_eq_right h7] at h6
        rw [Nat.min_eq_right (show lenT p ≤ x + 1 by omega)]
        by_cases h8 : x - lenT p < steps p (lab h i)
        · rw [ite_eq_left h8, h6, Nat.min_eq_left h8.le] at s4
          rw [s4, Nat.min_eq_left (by omega), show x + 1 - lenT p = x - lenT p + 1 by omega]
          exact follow_succ (by omega) _
        · rw [ite_eq_right h8] at s4
          rw [Nat.min_eq_right (by omega)] at h6 ⊢
          exact s4.trans h6

/-- Lemma 4.8, with the age that bounds the register; the only use of `f + 2` good agents: in the turn
of one of them `f + 1` others remain as the token -/
theorem some_stop (w : GraphAgentInstance) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) (hg : f + 2 ≤ w.goodCount) : ∃ K, ∀ (k : ℕ)
      (h : ((groupProgram init (dec f) stop).runAlgorithm k).program.agents = w.team)
      (e : GroupRun init (dec f) stop k w) F, ByzRun False f h e F →
      ∃ t, ∃ i ∉ F, status e t i = 2 ∧ ∀ j ∉ F, age e t j ≤ K := by
  classical
  obtain ⟨p, v, hsz, hpass, hkeys, hsteps⟩ := exists_good_phase w hinj hc
  have hn : w.n ≤ size p := hsz.ge
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := lens p
  refine ⟨startClock p + 2 * actLen p + gap p, fun k h e F R => ?_⟩
  by_contra hno
  have hno' : ∀ t, (∀ j ∉ F, age e t j ≤ startClock p + 2 * actLen p + gap p) → Running e F t :=
    fun t ha i hi h2 => hno ⟨t, i, hi, h2, ha⟩
  -- the good team
  let G : Agent init (dec f) stop k → Prop := fun i => i.val < w.goodCount
  have hGF : ∀ i, G i → i ∉ F := fun i hi hiF =>
    R.good i hiF (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hGk : ∀ i, G i → lab h i ∈ keys p := fun i hi => (hkeys _).2 ⟨Fin.cast h i, hi, rfl⟩
  have hthr : thr f p ≤ w.goodCount := by
    refine max_le ?_ (by omega)
    rw [← List.toFinset_card_of_nodup (show (keys p).Nodup from List.nodup_dedup _)]
    have h3 : (keys p).toFinset ⊆ (Finset.univ : Finset (Fin w.goodCount)).image
        fun x => w.labels (Fin.castLE w.hgoodCount x) := fun l hl => by
      obtain ⟨i, hi, rfl⟩ := (hkeys l).1 (List.mem_toFinset.1 hl)
      exact Finset.mem_image.2 ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card h3).trans (Finset.card_image_le.trans (Finset.card_fin _).le)
  have hcard : ∀ t u (P : Option ℕ × St → Prop) [DecidablePred P],
      (∀ i, G i → agentPosition e t i = u ∧ P (shown e t i)) → thr f p ≤ cnt e t u P :=
    fun t u P _ hall => hthr.trans (good_le_cnt h P hall)
  -- the first wake-up of one good agent
  obtain ⟨r1, i0, hi0, hr1⟩ := R.wake.2.2
  have hG0 : G i0 := (Finset.mem_filter.1 hi0).2
  have hF0 := hGF i0 hG0
  obtain ⟨r, -, hr, hr0⟩ := first_wake hr1
  have hage0 : ∀ t, age e t i0 = t - r := age_eq_sub R.wake.1 hr hr0
  have hrun : ∀ t, t ≤ r + startClock p + 2 * actLen p → Running e F t := by
    intro t
    induction t with
    | zero => intro _ i _ h2; have := (at_zero R i).2.2.1; omega
    | succ t ih =>
      intro hle
      have h1 := ih (by omega)
      refine hno' _ fun j hj => ?_
      have h2 := (clock_gap R hc hn hj hF0 (h1 j hj)).1
      have h3 := (age_step (e := e) t j).2
      rw [hage0] at h2
      omega
  -- the round in which all good agents can be orange
  have hX : ∀ j, G j → startClock p + arrive p + gap p ≤
      age e (r + startClock p + arrive p + 2 * gap p) j := fun j hj => by
    have h1 := (clock_gap R hc hn hF0 (hGF j hj)
      (hrun (r + startClock p + arrive p + 2 * gap p) (by omega) i0 hF0)).1
    rw [hage0] at h1; omega
  have hex : ∃ t, ∀ j, G j → startClock p + arrive p + gap p ≤ age e t j := ⟨_, hX⟩
  obtain ⟨t1, ht1, hmin⟩ : ∃ t1, (∀ j, G j → startClock p + arrive p + gap p ≤ age e t1 j) ∧
      ∀ s < t1, ¬ ∀ j, G j → startClock p + arrive p + gap p ≤ age e s j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have ht1le : t1 ≤ r + startClock p + arrive p + 2 * gap p := by
    by_contra hlt
    exact hmin _ (by omega) hX
  have ht1up : ∀ j ∉ F, age e t1 j ≤ startClock p + arrive p + 2 * gap p := by
    intro j hj
    cases t1 with
    | zero => simp [age]
    | succ s =>
      have h1 := hmin s (Nat.lt_succ_self s)
      push Not at h1
      obtain ⟨j1, hj1, h2⟩ := h1
      have h3 := (clock_gap R hc hn hj (hGF j1 hj1) (hrun (s + 1) (by omega) j hj)).1
      have h4 := (age_step (e := e) s j1).2
      omega
  -- builders before the first formation
  have hb : ∀ t ≤ t1, (∀ s < t, ∀ j, G j → phase e s j = p → status e s j = 1 →
      ¬ thr f p ≤ cnt e s (agentPosition e s j) (Ready p)) → ∀ j, G j →
      startClock p + arrive p ≤ age e t j → status e t j = 1 ∧ agentPosition e t j = v := by
    intro t
    induction t with
    | zero => intro _ _ j _ hx; simp [age] at hx; omega
    | succ t ih =>
      intro hle hnf j hj hx
      have hjF := hGF j hj
      have hrt := hrun t (by omega) j hjF
      have hs : j ∈ e.sched t := by
        by_contra hs
        have h1 := (age_succ (e := e) t j).2 hs
        obtain ⟨s, hst, hs'⟩ := awake_of_age (e := e) (i := j) (t := t) (by omega)
        exact hs (R.wake.1.mono hst.le hs')
      have h1 := (age_succ (e := e) t j).1 hs
      have h2 := (age_mono (e := e) hle j).trans (ht1up j hjF)
      obtain ⟨h3, h4⟩ := phase_at R hjF (p := p) hrt (by omega) (by omega)
      obtain ⟨-, -, s3, s4, -⟩ := step_act R hjF hs hrt (by rw [h3]; omega)
      unfold out at s3 s4
      rw [h3] at s3 s4
      rcases Nat.lt_or_ge (2 * lenT p) (off e t j) with h5 | h5
      · obtain ⟨h6, h7⟩ := ih (by omega) (fun s hs => hnf s (by omega)) j hj (by omega)
        have h8 := hnf t (Nat.lt_succ_self t) j hj h3 h6
        rw [rule_d h5, h6, late_one, ite_eq_right (show ¬ _ ≤ (Multiset.filter _ _).card from h8),
          ite_eq_left (by omega)] at s3 s4
        exact ⟨s3, s4.trans h7⟩
      · have h6 : off e t j = 2 * lenT p := by omega
        obtain ⟨h7, h8⟩ := hsteps (Fin.cast h j) hj
        have h9 := early_pos R hjF (p := p) h7 le_rfl t hrt h3 h6
        rw [Nat.min_eq_right (by omega), show 2 * lenT p - lenT p = lenT p by omega,
          Nat.min_eq_right h7, (R.start_facts j).1, h8] at h9
        rw [rule_c h6, ite_eq_left (hGk j hj)] at s3 s4
        exact ⟨s3, s4.trans h9⟩
  -- a formation takes place
  have hform : ∃ t, t ≤ t1 ∧ ∃ j, G j ∧ phase e t j = p ∧ status e t j = 1 ∧
      thr f p ≤ cnt e t (agentPosition e t j) (Ready p) := by
    by_contra hnf
    have h1 := hb t1 le_rfl fun s hs j hj h2 h3 h4 => hnf ⟨s, hs.le, j, hj, h2, h3, h4⟩
    have h2 : ∀ j, G j → agentPosition e t1 j = v ∧ Ready p (shown e t1 j) := by
      intro j hj
      have h3 := ht1 j hj
      have h4 := ht1up j (hGF j hj)
      obtain ⟨h5, h6⟩ := h1 j hj (by omega)
      obtain ⟨h7, h8⟩ := phase_at R (hGF j hj) (p := p) (hrun t1 (by omega) j (hGF j hj)) (by omega)
        (by omega)
      refine ⟨h6, h7, h5, ?_, ?_⟩
      · show arrive p + gap p ≤ off e t1 j
        omega
      · show off e t1 j ≤ arrive p + 2 * gap p
        omega
    refine hnf ⟨t1, le_rfl, i0, hG0, (h2 i0 hG0).2.1, (h2 i0 hG0).2.2.1, ?_⟩
    rw [(h2 i0 hG0).1]
    exact hcard _ _ _ h2
  obtain ⟨a, ⟨hat1, j0, hj0, -, -, hct0⟩, hamin⟩ : ∃ a, (a ≤ t1 ∧ ∃ j, G j ∧
      phase e a j = p ∧ status e a j = 1 ∧
      thr f p ≤ cnt e a (agentPosition e a j) (Ready p)) ∧ ∀ s < a, ¬ (s ≤ t1 ∧ ∃ j, G j ∧
      phase e s j = p ∧ status e s j = 1 ∧
      thr f p ≤ cnt e s (agentPosition e s j) (Ready p)) :=
    ⟨Nat.find hform, Nat.find_spec hform, fun s hs => Nat.find_min hform hs⟩
  obtain ⟨m, hm, -, hrd⟩ := witness R (thr_pos f p) _ hct0
  have hba : ∀ j, G j → status e a j = 1 ∧ agentPosition e a j = v := fun j hj =>
    hb a hat1 (fun s hs j hj h2 h3 h4 => hamin s hs ⟨by omega, j, hj, h2, h3, h4⟩) j hj (by
      have := (window R hc hn hm le_rfl (hrun a (by omega)) hrd j (hGF j hj)).2.1
      omega)
  rw [(hba j0 hj0).2] at hct0
  -- one round after the formation
  have hstep : ∀ t, a ≤ t → t - a ≤ towerAge p + lenT p + 1 → ∀ j, G j →
      status e (t + 1) j = (late f w.D (lab h j) (w.G.degree (agentPosition e t j))
        ((PortGraph.mask w.G).rev (agentPosition e t j)) (others e t j)
        (here e t (agentPosition e t j)) p (off e t j) (status e t j)).1 ∧
      phase e t j = p ∧ agentPosition e (t + 1) j = RetraceWalk.actMove w.G (agentPosition e t j)
        (late f w.D (lab h j) (w.G.degree (agentPosition e t j))
        ((PortGraph.mask w.G).rev (agentPosition e t j)) (others e t j)
        (here e t (agentPosition e t j)) p (off e t j) (status e t j)).2 := by
    intro t hat hta j hj
    have hrt := hrun t (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := window_phase R hc hn hm hat hrt hrd (by omega) j (hGF j hj)
    obtain ⟨-, -, s3, s4⟩ := step_late R (hGF j hj) h1 (hrt j (hGF j hj)) (by rw [h2]; omega)
      (by rw [h2]; omega)
    unfold lateOut at s3 s4
    rw [h2] at s3 s4
    exact ⟨s3, h2, s4⟩
  -- the good agents stay one group until the turns are over
  have hgrp : ∀ c ≤ towerAge p, ∀ j, G j → status e (a + 1 + c) j = c + 3 ∧
      agentPosition e (a + 1 + c) j = run w.G v ((checks p).take (prog p c (lab h j))) := by
    intro c
    induction c with
    | zero =>
      intro _ j hj
      obtain ⟨s3, -, s4⟩ := hstep a le_rfl (by omega) j hj
      rw [(hba j hj).1, (hba j hj).2, late_one,
        ite_eq_left (show _ ≤ (Multiset.filter _ _).card from hct0)] at s3 s4
      rw [prog_red (Nat.zero_le _), List.take_zero]
      exact ⟨s3, s4⟩
    | succ c ih =>
      intro hcle j hj
      have hu := ih (by omega)
      have hph : ∀ l, G l → InGroup p c (shown e (a + 1 + c) l) := fun l hl =>
        ⟨(hstep (a + 1 + c) (by omega) (by omega) l hl).2.1, (hu l hl).1⟩
      obtain ⟨s3, -, s4⟩ := hstep (a + 1 + c) (by omega) (by omega) j hj
      rw [(hu j hj).1] at s3 s4
      rcases Nat.lt_or_ge c (redLen p) with h1 | h1
      · have h2 : thr f p ≤ cnt e (a + 1 + c) (agentPosition e (a + 1 + c) j) (InGroup p c) := by
          refine hcard _ _ _ fun l hl => ⟨?_, hph l hl⟩
          rw [(hu l hl).2, (hu j hj).2, prog_red h1.le, prog_red h1.le]
        rw [late_red h1, ite_eq_left (show _ ≤ (Multiset.filter _ _).card from h2)] at s3 s4
        have h3 := (hu j hj).2
        rw [prog_red h1.le] at h3
        rw [prog_red (show c + 1 ≤ redLen p by omega)]
        exact ⟨s3, s4.trans h3⟩
      · rw [late_turn h1 (by omega)] at s3 s4
        by_cases h2 : (c - redLen p) / turn p = (keys p).idxOf (lab h j)
        · rw [ite_eq_left h2] at s3 s4
          obtain ⟨h3, h4, h5⟩ := instr_eq h1 h2
          have h6 := (passes_iff_getElem w.G v v (checks p)).1 hpass _ h4
          rw [← h5, ← (hu j hj).2] at h6
          have h7 : instr p c = .tok →
              f + 1 ≤ ((others e (a + 1 + c) j).filter (InGroup p c)).card := by
            intro htok
            rw [htok] at h6
            have h8 : agentPosition e (a + 1 + c) j = v := h6
            have h9 : w.goodCount ≤ cnt e (a + 1 + c) (agentPosition e (a + 1 + c) j)
                (InGroup p c) := by
              refine good_le_cnt h _ fun l hl => ⟨?_, hph l hl⟩
              rw [h8]
              by_cases hlj : l = j
              · rw [hlj, h8]
              · have h10 : (c - redLen p) / turn p ≠ (keys p).idxOf (lab h l) := fun h12 => by
                  rw [h2] at h12
                  exact hlj (Fin.cast_injective h
                    (hinj ((List.idxOf_inj (hGk j hj)).1 h12).symm))
                rw [(hu l hl).2]
                rcases (prog_other fun _ => h10).2 with h12 | h12
                · rw [h12, List.take_zero]; rfl
                · rw [h12, take_turn]; exact run_script hpass
            have h11 := cnt_le_others (e := e) (a + 1 + c) j (InGroup p c)
            omega
          have h8 := check_complete (f := f) (p := p) (c := c) (o := others e (a + 1 + c) j) h6 h7
          have h9 := check_sound (v := agentPosition e (a + 1 + c) j) (instr p c) h8 fun _ => rfl
          refine ⟨s3.trans h8, ?_⟩
          rw [h3, run_append, ← (hu j hj).2]
          exact s4.trans h9.2
        · rw [ite_eq_right h2] at s3 s4
          rw [(prog_other fun _ => h2).1]
          exact ⟨s3, s4.trans (hu j hj).2⟩
  -- the tower
  have htow : ∀ c ≤ lenT p, ∀ j, G j → status e (a + 1 + towerAge p + c) j = towerAge p + c + 3 ∧
      agentPosition e (a + 1 + towerAge p + c) j = towerNode w p v c := by
    intro c
    induction c with
    | zero =>
      intro _ j hj
      obtain ⟨h1, h2⟩ := hgrp _ le_rfl j hj
      rw [prog_end (hGk j hj), take_turn] at h2
      exact ⟨h1, h2.trans (run_script hpass)⟩
    | succ c ih =>
      intro hcle j hj
      have hu := ih (by omega)
      obtain ⟨s3, -, s4⟩ := hstep (a + 1 + towerAge p + c) (by omega) (by omega) j hj
      rw [(hu j hj).1, (hu j hj).2, late_tower (Nat.le_add_right _ _), ite_eq_left (show
        _ ≤ (Multiset.filter (InGroup p (towerAge p + c)) _).card from
          hcard (a + 1 + towerAge p + c) (towerNode w p v c) _ fun l hl => ⟨(hu l hl).2,
            (hstep (a + 1 + towerAge p + c) (by omega) (by omega) l hl).2.1, (hu l hl).1⟩),
        towerAct_lt (by omega), Nat.add_sub_cancel_left] at s3 s4
      exact ⟨s3.trans (by show _ + 4 = _; omega), s4.trans (follow_succ (by omega) v)⟩
  have hu := htow _ le_rfl
  obtain ⟨s3, -, -⟩ := hstep (a + 1 + towerAge p + lenT p) (by omega) (by omega) i0 hG0
  rw [(hu i0 hG0).1, (hu i0 hG0).2, late_tower (Nat.le_add_right _ _), ite_eq_left (show
    _ ≤ (Multiset.filter (InGroup p (towerAge p + lenT p)) _).card from
      hcard (a + 1 + towerAge p + lenT p) (towerNode w p v (lenT p)) _ fun l hl => ⟨(hu l hl).2,
        (hstep (a + 1 + towerAge p + lenT p) (by omega) (by omega) l hl).2.1, (hu l hl).1⟩),
    towerAct_ge le_rfl] at s3
  exact hrun _ (by omega) i0 hF0 s3

/-! ### F. Assembly -/
/-- one decision has finitely many next states, whatever the Byzantine agents show -/
theorem dec_capped : Capped (dec f) False w := by
  intro j d arr s
  refine Set.Finite.subset (s := {s} ∪ ((fun q : ℕ × ℕ =>
      ((s.1, s.2.1 + 1, q.1, q.2 :: s.2.2.2) : St)) ''
      (Set.Iic (s.2.2.1 + towerAge s.1 + lenT s.1 + 5) ×ˢ Set.Iic w.D)) ∪
      {(if s.2.1 + 1 < 2 * actLen s.1 then (s.1, s.2.1 + 1, 0, s.2.2.2.tail)
        else (s.1 + 1, 0, 0, s.2.2.2.tail) : St)})
    (((Set.finite_singleton _).union (((Set.finite_Iic _).prod (Set.finite_Iic _)).image _)).union
      (Set.finite_singleton _)) ?_
  rintro _ ⟨o, -, rfl⟩
  dsimp only
  by_cases h2 : s.2.2.1 = 2
  · rw [dec_stopped _ _ _ _ _ _ h2]; exact Or.inl (Or.inl rfl)
  by_cases hτ : s.2.1 < actLen s.1
  · rw [dec_act _ _ _ _ _ _ h2 hτ _ rfl]
    exact Or.inl (Or.inr ⟨(_, _), ⟨rule_le, pushOf_le _ _ _⟩, rfl⟩)
  · rw [dec_back _ _ _ _ _ _ h2 hτ]; exact Or.inr rfl
/-- all nonfaulty agents stop in one round at one node, at an age that depends on the instance only -/
theorem common_stop (hinj : Function.Injective w.labels) (hc : w.H.Connected)
    (hg : f + 2 ≤ w.goodCount) : ∃ K, ∀ (k : ℕ)
      (h : ((groupProgram init (dec f) stop).runAlgorithm k).program.agents = w.team)
      (e : GroupRun init (dec f) stop k w) F, ByzRun False f h e F →
      ∃ S v, (∀ i ∉ F, status e S i = 2 ∧ i ∈ e.sched S ∧ agentPosition e S i = v ∧ age e S i ≤ K) ∧
        ∀ t < S, Running e F t := by
  classical
  obtain ⟨K, hK⟩ := some_stop (f := f) w hinj hc hg
  refine ⟨K, fun k h e F R => ?_⟩
  obtain ⟨t, i, hi, hs, ha⟩ := hK k h e F R
  have hex : ∃ t, ∃ i ∉ F, status e t i = 2 := ⟨t, i, hi, hs⟩
  obtain ⟨i0, hi0, hs0⟩ := Nat.find_spec hex
  have hmin : ∀ s < Nat.find hex, Running e F s := fun s hs j hj h2 =>
    Nat.find_min hex hs ⟨j, hj, h2⟩
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨i, hi, hs⟩
  obtain ⟨S, hS⟩ : ∃ S, Nat.find hex = S + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hs0
    have := (R.start_facts i0).2
    rw [status, this] at hs0
    exact (show ¬ (0 : ℕ) = 2 by decide) hs0
  rw [hS] at hs0 hmin hle
  have key := stop_together R hinj hc (hmin S (Nat.lt_succ_self S)) hi0 hs0
  refine ⟨S + 1, _, fun j hj => ⟨(key j hj).1, (key j hj).2.1, (key j hj).2.2, ?_⟩, hmin⟩
  refine le_trans ?_ (ha j hj)
  unfold age
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))

/-- **[Bouchard2016Byzantine], Theorem 4.3 (p. 18), with simultaneous stop**: size unknown, `f` known, at
most `f` strongly Byzantine agents, at least `f + 2` good agents. Proved by the simplified algorithm `dec` -/
theorem bouchard43_strict : bouchard43Strict := by
  intro f hf
  let alg : (FsUW.model f).Algo :=
    ⟨groupProgram init (dec f) stop, groupProgram_admissible _ _ _ rfl⟩
  refine ⟨alg, coversEvery_FsUW f (f + 2) (Nat.succ_pos _) alg, ?_⟩
  rintro w ⟨hag, hok⟩ ⟨hg, ht, -⟩
  have hinj : Function.Injective w.labels := hok.2.1
  have hc : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  obtain ⟨K, hK⟩ := common_stop (f := f) (w := w) hinj hc hg
  have hstop : SimultaneousStop parts_strongU (axes_strongU f)
      ((groupProgram init (dec f) stop).runAlgorithm w.team) w := by
    intro h e h1 h2 h3
    obtain ⟨F, R⟩ := (strong_iff f h).1 ⟨h1, h2, h3⟩
    obtain ⟨S, v, hS, hr⟩ := hK _ h e F R
    have hgF : ∀ i ∈ goodTeamOf (p := ((groupProgram init (dec f) stop).runAlgorithm
        w.team).program) (w := w), i ∉ F := fun i hi hiF => R.good i hiF hi
    refine ⟨S, ⟨v, fun t ht i hi => ?_⟩, fun i hi => ⟨(hS i (hgF i hi)).2.1, ?_⟩, fun t ht i hi _ => ?_⟩
    · rw [(stopped_stays R (hgF i hi) ht (hS i (hgF i hi)).1).2]
      exact (hS i (hgF i hi)).2.2.1
    · exact decide_eq_true (hS i (hgF i hi)).1
    · exact decide_eq_false (hr t ht i (hgF i hi))
  have hreg : parts_strongU.RegBoundedOnW (axes_strongU f) w
      ((groupProgram init (dec f) stop).runAlgorithm w.team).program := by
    refine regBounded_strong init (dec f) stop w f w.team K dec_capped ?_
    intro h e F R i hi t
    obtain ⟨S, v, hS, hr⟩ := hK _ h e F R
    obtain ⟨h1, -, -, h4⟩ := hS i hi
    rcases le_total t S with hle | hle
    · refine ⟨t, le_rfl, le_trans ?_ h4, rfl⟩
      classical
      unfold age
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
    · exact ⟨S, hle, h4, (stopped_stays R hi hle h1).1⟩
  refine ⟨⟨?_, ⟨(fun h => by cases h), hreg⟩, (fun h => by cases h), (fun h => by cases h),
    fun h e h1 h2 h3 => ?_⟩, simultaneousStopWithin_top.2 hstop⟩
  · exact hag.symm ▸ rfl
  · obtain ⟨S, ⟨v, hv⟩, hd, _⟩ := hstop h e h1 h2 h3
    exact ⟨S, v, hv, fun i hi => (hd i hi).2⟩

/-- [Bouchard2016Byzantine], Theorem 4.3 (p. 18), gathering -/
theorem bouchard43_holds : bouchard43 := bouchard43_of_strict bouchard43_strict
/-- [Dieudonne2014Mischief], Theorem 4.6, with simultaneous stop: a smaller class of teams -/
theorem dieudonne46_strict : dieudonne46Strict := dieudonne46Strict_of_bouchard43Strict bouchard43_strict
/-- [Dieudonne2014Mischief], Theorem 4.6, gathering -/
theorem dieudonne46_holds : dieudonne46 := dieudonne46_of_strict dieudonne46_strict
/-- [Dieudonne2014Mischief], Theorem 3.10, with simultaneous stop: weak faults; a weak run is a strong run -/
theorem dieudonne310_strict : dieudonne310Strict :=
  dieudonne310Strict_of_bouchard43Strict bouchard43_strict
/-- [Dieudonne2014Mischief], Theorem 3.10, gathering -/
theorem dieudonne310_holds : dieudonne310 := dieudonne310_of_strict dieudonne310_strict
end

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongUnknown
