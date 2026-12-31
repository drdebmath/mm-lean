module

public import MobilityMatters.Assemble.CollisionFree

@[expose] public section

/-!
# Collision-free exploration on labelled graphs: the phase algorithm (6 Nov 2026)

The algorithms of [Czyzowicz2017Collisionfree], Section 4, in the model of
`Assemble/CollisionFree.lean`, for the settings with **labelled nodes, no vision, no pebbles,
a simultaneous start** (the variants `map-trees`, `map-graphs`, `labelled-trees`, `labelled`).

## The algorithm

An **instruction** is a partial matching of the labels: a map `f : ℕ → ℕ` with `f (f a) = a`
whenever `f a ≠ 0` (`Invol`).  An agent on a node of label `a` obeys `f` by crossing to the
neighbour of label `f a`, when there is one, and stays otherwise (`moveBy`).  Two agents never
compete for a node: obeying `f` is an involution of the nodes (`nstep_nstep`), hence injective.

A **schedule** `σ` gives, for every bound `L`, a list of instructions `σ L`.  Phase `j` uses the
bound `L = 2 ^ j` and is the list `σ L`, then the same list reversed (every agent retraces its
moves and is back on its start node), then one **decision round**: an agent stops for good if
every label it has ever seen (its nodes and their neighbours) is at most `L`, and stays
otherwise (`flowAct`).  The phases follow one another on a fixed timetable (`startOf`,
`locate`), the same for every agent, which only counts its rounds.

## What is proved

* `run_eq`: while no agent has stopped, every agent is where the **lone walker** of its start
  node is (`walk`): the agents do not see one another, so each moves as if it were alone.
* `flow_solves`: when the schedule **covers** (`Cov`: from every node of label `≤ L`, the list
  `σ L` visits every node reachable through nodes of label `≤ L`), the algorithm solves every
  well-formed instance (no collision, every agent visits every node and stops on its start
  node) and every agent has stopped by the round `startOf σ (jf + 1)`, where `jf` is the first
  phase with `n ≤ 2 ^ jf`.  The decision is unanimous: in a phase with `L < n` every agent
  meets a label above `L` (`Cov` and connectivity), and in the phase `jf` no agent does.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Flow

open MobilityMatters.Assemble.CollisionFree

/-! ## Instructions and schedules -/

/-- An **instruction**: the label each label is matched with (`0`: none). -/
abbrev Instr := ℕ → ℕ

/-- The empty instruction. -/
def zeroI : Instr := fun _ => 0

/-- An instruction is a **partial matching** of the labels. -/
def Invol (f : Instr) : Prop := ∀ a, f a ≠ 0 → f (f a) = a

/-- A **schedule**: the forward instructions of the phase with the bound `L`. -/
abbrev Sched := ℕ → List Instr

/-- The bound of phase `j`. -/
def bnd (j : ℕ) : ℕ := 2 ^ j

/-- Phase `j`: forward, backward, and the decision round. -/
def phaseList (σ : Sched) (j : ℕ) : List Instr :=
  σ (bnd j) ++ (σ (bnd j)).reverse ++ [zeroI]

/-- The length of phase `j`. -/
def plen (σ : Sched) (j : ℕ) : ℕ := (phaseList σ j).length

/-- The length of phase `j` is twice the length of the forward list `σ (bnd j)` plus one (the decision round). -/
theorem plen_eq (σ : Sched) (j : ℕ) : plen σ j = 2 * (σ (bnd j)).length + 1 := by
  simp only [plen, phaseList, List.length_append, List.length_reverse, List.length_singleton]
  omega

/-- Every phase has at least one round, so the timetable always advances. -/
theorem plen_pos (σ : Sched) (j : ℕ) : 0 < plen σ j := by rw [plen_eq]; omega

/-- The first round of phase `j`. -/
def startOf (σ : Sched) : ℕ → ℕ
  | 0 => 0
  | j + 1 => startOf σ j + plen σ j

/-- The first round of a phase is monotone in the phase: `a ≤ b` gives `startOf σ a ≤ startOf σ b`. -/
theorem startOf_mono (σ : Sched) {a b : ℕ} (h : a ≤ b) : startOf σ a ≤ startOf σ b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact le_trans (ih (by omega)) (by simp [startOf])
    · rw [show a = b + 1 by omega]

/-- The **phase and offset** of round `t`, counting from phase `j`. -/
def locate (σ : Sched) (j t : ℕ) : ℕ × ℕ :=
  if t < plen σ j then (j, t) else locate σ (j + 1) (t - plen σ j)
termination_by t
decreasing_by have := plen_pos σ j; omega

/-- Specification of `locate`: the round `startOf σ j + t` equals the start of the located phase plus the located offset, and the offset is inside that phase. -/
theorem locate_spec (σ : Sched) (j t : ℕ) :
    startOf σ j + t = startOf σ (locate σ j t).1 + (locate σ j t).2 ∧
      (locate σ j t).2 < plen σ (locate σ j t).1 := by
  induction t using Nat.strong_induction_on generalizing j with
  | _ t ih =>
    rw [locate]
    split_ifs with h
    · exact ⟨rfl, h⟩
    · have hp := plen_pos σ j
      obtain ⟨h1, h2⟩ := ih (t - plen σ j) (by omega) (j + 1)
      refine ⟨?_, h2⟩
      rw [← h1]; simp only [startOf]; omega

/-- Phase and offset are unique. -/
theorem phase_unique (σ : Sched) {j j' o o' : ℕ} (ho : o < plen σ j) (ho' : o' < plen σ j')
    (h : startOf σ j + o = startOf σ j' + o') : j = j' ∧ o = o' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := startOf_mono σ (show j + 1 ≤ j' from hj)
    simp only [startOf] at this; omega
  · subst hj; omega
  · have := startOf_mono σ (show j' + 1 ≤ j from hj)
    simp only [startOf] at this; omega

/-- Locating the round `startOf σ j + o`, with `o` inside phase `j`, returns the pair `(j, o)`. -/
theorem locate_start (σ : Sched) {j o : ℕ} (ho : o < plen σ j) :
    locate σ 0 (startOf σ j + o) = (j, o) := by
  obtain ⟨h1, h2⟩ := locate_spec σ 0 (startOf σ j + o)
  rw [show startOf σ 0 = 0 from rfl, zero_add] at h1
  obtain ⟨e1, e2⟩ := phase_unique σ ho h2 h1
  exact Prod.ext e1.symm e2.symm

/-- The instruction in force in round `t`. -/
def instrAt (σ : Sched) (t : ℕ) : Instr :=
  (phaseList σ (locate σ 0 t).1).getD (locate σ 0 t).2 zeroI

/-! ## Obeying an instruction -/

/-- The view of an agent on node `v` that sees only labels, having entered `v` by the port `e`
(`View.entry`, hub task 187, finding E3; the rule below does not read it). -/
def lviewE (g : CFGraph) (v : Fin g.n) (e : Option ℕ) : View :=
  viewCore .labelled .none g (fun _ => 0) v (fun _ => false) e

/-- The view of an agent on node `v` that sees only labels, with no entry port. -/
def lview (g : CFGraph) (v : Fin g.n) : View := lviewE g v none

/-- The label seen by `lview` on node `v` is `v.val + 1`. -/
theorem lview_label (g : CFGraph) (v : Fin g.n) : (lview g v).label = v.val + 1 := rfl

/-- The neighbour labels seen by `lview` on `v` are the labels `(g.nbr v p).val + 1` of its neighbours, in port order. -/
theorem lview_nbrLabels (g : CFGraph) (v : Fin g.n) :
    (lview g v).nbrLabels = (List.range (g.deg v)).map (fun p => (g.nbr v p).val + 1) := rfl

/-- The label seen by `lviewE` on node `v` is `v.val + 1`, whatever the entry port `e`. -/
theorem lviewE_label (g : CFGraph) (v : Fin g.n) (e : Option ℕ) :
    (lviewE g v e).label = v.val + 1 := rfl

/-- The neighbour labels seen by `lviewE` on `v` are the labels of its neighbours in port order, whatever the entry port `e`. -/
theorem lviewE_nbrLabels (g : CFGraph) (v : Fin g.n) (e : Option ℕ) :
    (lviewE g v e).nbrLabels = (List.range (g.deg v)).map (fun p => (g.nbr v p).val + 1) := rfl

/-- **Obey** the instruction `f` from the view `v`. -/
def moveBy (f : Instr) (v : View) : CFAction :=
  if f v.label ≠ 0 ∧ f v.label ∈ v.nbrLabels then .move (v.nbrLabels.idxOf (f v.label))
  else .stay

/-- The node after obeying `f` from `v`. -/
def nstep (g : CFGraph) (f : Instr) (v : Fin g.n) : Fin g.n :=
  g.after v (moveBy f (lview g v))

/-- The index of a member of a list of port images. -/
theorem idx_spec (d : ℕ) (F : ℕ → ℕ) (b : ℕ) (hb : b ∈ (List.range d).map F) :
    ((List.range d).map F).idxOf b < d ∧ F (((List.range d).map F).idxOf b) = b := by
  have hlt := List.idxOf_lt_length_of_mem hb
  have hget := List.getElem_idxOf hlt
  simp only [List.length_map, List.length_range] at hlt
  refine ⟨hlt, ?_⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  exact hget

/-- What obeying does: stay, or cross to a neighbour of label `f a`. -/
theorem nstep_spec (g : CFGraph) (f : Instr) (v : Fin g.n) :
    nstep g f v = v ∨ (f (v.val + 1) ≠ 0 ∧ (nstep g f v).val + 1 = f (v.val + 1) ∧
      ∃ p, p < g.deg v ∧ g.nbr v p = nstep g f v) := by
  unfold nstep moveBy
  rw [lview_label, lview_nbrLabels]
  split_ifs with h
  · right
    obtain ⟨h0, hm⟩ := h
    obtain ⟨hlt, hget⟩ := idx_spec _ _ _ hm
    simp only [CFGraph.after, hlt, ite_true]
    exact ⟨h0, hget, _, hlt, rfl⟩
  · left; rfl

/-- Obeying moves to the neighbour of label `f a` when there is one. -/
theorem nstep_moves (g : CFGraph) (f : Instr) (v : Fin g.n) (h0 : f (v.val + 1) ≠ 0)
    (hp : ∃ p, p < g.deg v ∧ (g.nbr v p).val + 1 = f (v.val + 1)) :
    (nstep g f v).val + 1 = f (v.val + 1) := by
  obtain ⟨p, hp, hpl⟩ := hp
  have hm : f (v.val + 1) ∈ (List.range (g.deg v)).map (fun p => (g.nbr v p).val + 1) :=
    List.mem_map.2 ⟨p, List.mem_range.2 hp, hpl⟩
  obtain ⟨hlt, hget⟩ := idx_spec _ _ _ hm
  unfold nstep moveBy
  rw [lview_label, lview_nbrLabels, if_pos ⟨h0, hm⟩]
  simp only [CFGraph.after, hlt, ite_true]
  exact hget

/-- Obeying the empty instruction `zeroI` leaves every node where it is. -/
theorem nstep_zero (g : CFGraph) (v : Fin g.n) : nstep g zeroI v = v := by
  rcases nstep_spec g zeroI v with h | ⟨h, -⟩
  · exact h
  · exact absurd rfl h

/-- **Obeying an instruction twice comes back**: obeying is an involution of the nodes. -/
theorem nstep_nstep (g : CFGraph) (hg : g.PortsOk) (f : Instr) (hf : Invol f) (v : Fin g.n) :
    nstep g f (nstep g f v) = v := by
  rcases nstep_spec g f v with h | ⟨h0, hl, p, hp, hx⟩
  · rw [h, h]
  · set x := nstep g f v
    have h1 : f (x.val + 1) = v.val + 1 := by rw [hl]; exact hf _ h0
    have h2 : f (x.val + 1) ≠ 0 := by omega
    have hb := hg.1 v p hp
    have h3 := nstep_moves g f x h2 ⟨g.back v p, by rw [← hx]; exact hb.1,
      by rw [h1, ← hx, hb.2.1]⟩
    exact Fin.ext (by omega)

/-- For well-formed ports and a partial matching `f`, obeying `f` is injective on nodes (it is an involution by `nstep_nstep`), so two agents never compete for a node. -/
theorem nstep_injective (g : CFGraph) (hg : g.PortsOk) (f : Instr) (hf : Invol f) :
    Function.Injective (nstep g f) := fun a b h => by
  rw [← nstep_nstep g hg f hf a, h, nstep_nstep g hg f hf b]

/-- Obey a list of instructions, in order. -/
def applyL (g : CFGraph) (fs : List Instr) (v : Fin g.n) : Fin g.n :=
  fs.foldl (fun v f => nstep g f v) v

/-- Obeying a concatenation of lists is obeying the first list, then the second. -/
theorem applyL_append (g : CFGraph) (l1 l2 : List Instr) (v : Fin g.n) :
    applyL g (l1 ++ l2) v = applyL g l2 (applyL g l1 v) := by
  simp [applyL, List.foldl_append]

/-- Obeying `f :: l` is obeying `f` once, then the list `l`. -/
theorem applyL_cons (g : CFGraph) (f : Instr) (l : List Instr) (v : Fin g.n) :
    applyL g (f :: l) v = applyL g l (nstep g f v) := rfl

/-- Obeying the one-element list `[f]` is a single `nstep`. -/
theorem applyL_single (g : CFGraph) (f : Instr) (v : Fin g.n) :
    applyL g [f] v = nstep g f v := rfl

/-- **Retracing**: a list of matchings followed by its reverse brings every node back. -/
theorem applyL_retrace (g : CFGraph) (hg : g.PortsOk) (fs : List Instr)
    (hfs : ∀ f ∈ fs, Invol f) (v : Fin g.n) : applyL g (fs ++ fs.reverse) v = v := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    have hf := hfs f (by simp)
    have ih' := ih (fun f' hf' => hfs f' (by simp [hf'])) (nstep g f v)
    rw [List.reverse_cons, show f :: fs ++ (fs.reverse ++ [f]) = [f] ++ (fs ++ fs.reverse) ++ [f]
      by simp, applyL_append, applyL_append]
    simp only [applyL_single]
    rw [ih', nstep_nstep g hg f hf]

/-- For well-formed ports and a list of partial matchings, obeying the list is injective on nodes. -/
theorem applyL_injective (g : CFGraph) (hg : g.PortsOk) (fs : List Instr)
    (hfs : ∀ f ∈ fs, Invol f) : Function.Injective (applyL g fs) := by
  induction fs with
  | nil => exact fun a b h => h
  | cons f fs ih =>
    intro a b h
    rw [applyL_cons, applyL_cons] at h
    exact nstep_injective g hg f (hfs f (by simp))
      (ih (fun f' hf' => hfs f' (by simp [hf'])) h)

/-! ## The lone walker -/

/-- The **lone walker** from `ρ`: where an agent started on `ρ` is, while nobody stops. -/
def walk (σ : Sched) (g : CFGraph) (ρ : Fin g.n) : ℕ → Fin g.n
  | 0 => ρ
  | t + 1 => nstep g (instrAt σ t) (walk σ g ρ t)

/-- The port by which the lone walker from `ρ` entered its node (`none` before its first move),
as `applyAct` records it. -/
def wentry (σ : Sched) (g : CFGraph) (ρ : Fin g.n) : ℕ → Option ℕ
  | 0 => none
  | t + 1 => match moveBy (instrAt σ t) (lview g (walk σ g ρ t)) with
    | .move p => if p < g.deg (walk σ g ρ t) then some (g.back (walk σ g ρ t) p)
        else wentry σ g ρ t
    | _ => wentry σ g ρ t

/-- Obeying an instruction never yields the action `stop`: it either moves or stays. -/
theorem moveBy_ne_stop (f : Instr) (v : View) : moveBy f v ≠ .stop := by
  unfold moveBy; split_ifs <;> simp

/-- One step of the lone walker, as the execution records it (`applyAct`). -/
theorem applyAct_walk (σ : Sched) (g : CFGraph) (ρ : Fin g.n) (t : ℕ) (h : List View) :
    applyAct g (walk σ g ρ t) (wentry σ g ρ t) h (moveBy (instrAt σ t) (lview g (walk σ g ρ t))) =
      ⟨walk σ g ρ (t + 1), h, false, wentry σ g ρ (t + 1)⟩ := by
  have hne := moveBy_ne_stop (instrAt σ t) (lview g (walk σ g ρ t))
  show _ = (⟨nstep g (instrAt σ t) (walk σ g ρ t), h, false, wentry σ g ρ (t + 1)⟩ : AState g.n)
  unfold nstep
  simp only [wentry]
  generalize moveBy (instrAt σ t) (lview g (walk σ g ρ t)) = m at hne ⊢
  cases m <;> first | rfl | exact absurd rfl hne

/-- Every instruction of the schedule is a matching. -/
def SchedOk (σ : Sched) : Prop := ∀ L, ∀ f ∈ σ L, Invol f

/-- If every instruction of the schedule is a matching, so is every instruction of phase `j` (the forward list, its reverse, and the empty decision instruction). -/
theorem phaseList_invol {σ : Sched} (hσ : SchedOk σ) (j : ℕ) : ∀ f ∈ phaseList σ j, Invol f := by
  intro f hf
  simp only [phaseList, List.mem_append, List.mem_reverse, List.mem_singleton] at hf
  rcases hf with (hf | hf) | hf
  · exact hσ _ f hf
  · exact hσ _ f hf
  · subst hf; intro a h; exact absurd rfl h

/-- If every instruction of the schedule is a matching, the instruction in force in any round `t` is a matching. -/
theorem instrAt_invol {σ : Sched} (hσ : SchedOk σ) (t : ℕ) : Invol (instrAt σ t) := by
  unfold instrAt
  rw [List.getD_eq_getElem?_getD]
  cases h : (phaseList σ (locate σ 0 t).1)[(locate σ 0 t).2]? with
  | none => intro a h; exact absurd rfl h
  | some f => exact phaseList_invol hσ _ f (List.mem_of_getElem? h)

/-- For a matching schedule and well-formed ports, at each round `t` distinct start nodes give distinct lone-walker positions. -/
theorem walk_injective (σ : Sched) (hσ : SchedOk σ) (g : CFGraph) (hg : g.PortsOk) (t : ℕ) :
    Function.Injective (fun ρ => walk σ g ρ t) := by
  induction t with
  | zero => exact fun a b h => h
  | succ t ih =>
    intro a b h
    exact ih (nstep_injective g hg _ (instrAt_invol hσ t) h)

/-- At round `startOf σ j + o` with `o` inside phase `j`, the instruction in force is the `o`-th entry of `phaseList σ j`. -/
theorem instrAt_start (σ : Sched) {j o : ℕ} (ho : o < plen σ j) :
    instrAt σ (startOf σ j + o) = (phaseList σ j)[o]'ho := by
  unfold instrAt
  rw [locate_start σ ho]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]

/-- Inside phase `j` the walker obeys the phase's list. -/
theorem walk_phase (σ : Sched) (g : CFGraph) (ρ : Fin g.n) (j : ℕ) :
    ∀ o, o ≤ plen σ j →
      walk σ g ρ (startOf σ j + o) = applyL g ((phaseList σ j).take o) (walk σ g ρ (startOf σ j))
  | 0, _ => by simp [applyL]
  | o + 1, ho => by
    have ih := walk_phase σ g ρ j o (by omega)
    have hlt : o < (phaseList σ j).length := by unfold plen at ho; omega
    rw [show startOf σ j + (o + 1) = (startOf σ j + o) + 1 by omega, walk, ih,
      instrAt_start σ hlt, List.take_succ_eq_append_getElem hlt, applyL_append, applyL_single]

/-- **Back home at the start of every phase.** -/
theorem walk_startOf (σ : Sched) (hσ : SchedOk σ) (g : CFGraph) (hg : g.PortsOk) (ρ : Fin g.n) :
    ∀ j, walk σ g ρ (startOf σ j) = ρ
  | 0 => rfl
  | j + 1 => by
    have h := walk_phase σ g ρ j (plen σ j) le_rfl
    rw [show (phaseList σ j).take (plen σ j) = phaseList σ j from List.take_of_length_le le_rfl,
      walk_startOf σ hσ g hg ρ j] at h
    show walk σ g ρ (startOf σ j + plen σ j) = ρ
    rw [h, phaseList, applyL_append, applyL_retrace g hg _ (hσ _), applyL_single, nstep_zero]

/-- In the forward part of phase `j` the walker obeys the prefixes of `σ (bnd j)`. -/
theorem walk_fwd (σ : Sched) (hσ : SchedOk σ) (g : CFGraph) (hg : g.PortsOk) (ρ : Fin g.n)
    (j o : ℕ) (ho : o ≤ (σ (bnd j)).length) :
    walk σ g ρ (startOf σ j + o) = applyL g ((σ (bnd j)).take o) ρ := by
  rw [walk_phase σ g ρ j o (by rw [plen_eq]; omega), walk_startOf σ hσ g hg ρ j, phaseList,
    List.append_assoc, List.take_append_of_le_length ho]

/-- At the decision round of phase `j` the walker is home. -/
theorem walk_decide (σ : Sched) (hσ : SchedOk σ) (g : CFGraph) (hg : g.PortsOk) (ρ : Fin g.n)
    (j : ℕ) : walk σ g ρ (startOf σ j + 2 * (σ (bnd j)).length) = ρ := by
  rw [walk_phase σ g ρ j _ (by rw [plen_eq]; omega), walk_startOf σ hσ g hg ρ j, phaseList,
    List.take_append_of_le_length (by simp only [List.length_append, List.length_reverse]; omega),
    List.take_of_length_le (by simp only [List.length_append, List.length_reverse]; omega),
    applyL_retrace g hg _ (hσ _)]

/-! ## The algorithm -/

/-- The agent has seen only labels at most `L`. -/
def seen (L : ℕ) (v : View) : Bool := decide (v.label ≤ L ∧ ∀ x ∈ v.nbrLabels, x ≤ L)

/-- The **rule**: obey the instruction of the round; in the decision round of phase `j`, stop
if every label seen so far is at most `2 ^ j`. -/
def flowAct (σ : Sched) (_ : Know) (h : List View) : CFAction :=
  match h.getLast? with
  | none => .stay
  | some v =>
    if (locate σ 0 (h.length - 1)).2 = 2 * (σ (bnd (locate σ 0 (h.length - 1)).1)).length then
      (if h.all (seen (bnd (locate σ 0 (h.length - 1)).1)) then .stop else .stay)
    else moveBy (instrAt σ (h.length - 1)) v

/-- The **algorithm**: no pebbles, the rule `flowAct`. -/
def flowAlg (σ : Sched) : CFAlgo where
  colours := 0
  oracle := fun _ _ => 0
  act := flowAct σ

/-- The phase algorithm is admissible for any axes: it uses no pebble colours and its oracle is constant. -/
theorem flowAlg_admissible (axes : CFAxes) (σ : Sched) : Admissible axes (flowAlg σ) :=
  ⟨fun _ _ => le_rfl, fun _ => rfl⟩

/-! ## Coverage, and the decisive phase -/

/-- Adjacent through a port, both ends of label at most `L` (value `< L`). -/
def hAdj (g : CFGraph) (L : ℕ) (u v : Fin g.n) : Prop :=
  u.val < L ∧ v.val < L ∧ ∃ p, p < g.deg u ∧ g.nbr u p = v

/-- The schedule **covers** with the bound `L`: from every node of label at most `L`, the
list `σ L` visits every node reachable through nodes of label at most `L`. -/
def Cov (σ : Sched) (g : CFGraph) (L : ℕ) : Prop :=
  ∀ ρ : Fin g.n, ρ.val < L → ∀ v, Relation.ReflTransGen (hAdj g L) ρ v →
    ∃ o ≤ (σ L).length, applyL g ((σ L).take o) ρ = v

/-- For every `n` some phase bound `2 ^ j` is at least `n`; this makes `jf` well defined. -/
theorem exists_bnd (n : ℕ) : ∃ j, n ≤ bnd j := ⟨n, (Nat.lt_two_pow_self).le⟩

/-- The **decisive phase**: the first with `n ≤ 2 ^ j`. -/
noncomputable def jf (n : ℕ) : ℕ := Nat.find (exists_bnd n)

/-- A node reachable through nodes of label below `L` from a start node of label below `L` itself has label below `L`. -/
theorem reach_lt {g : CFGraph} {L : ℕ} {ρ x : Fin g.n} (hρ : ρ.val < L)
    (h : Relation.ReflTransGen (hAdj g L) ρ x) : x.val < L := by
  induction h with
  | refl => exact hρ
  | tail _ hab _ => exact hab.2.1

/-- A walk of ports from a node reachable through small labels to a node of large label
crosses an edge from a reachable node to a node of large label. -/
theorem exists_exit (g : CFGraph) (L : ℕ) (ρ : Fin g.n) (hρ : ρ.val < L) :
    ∀ (ws : List ℕ) (x : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ),
      Relation.ReflTransGen (hAdj g L) ρ x → g.walkEnd x i ws = some (u, j) → L ≤ u.val →
      ∃ y : Fin g.n, Relation.ReflTransGen (hAdj g L) ρ y ∧
        ∃ p, p < g.deg y ∧ L ≤ (g.nbr y p).val
  | [], x, i, u, j, hx, he, hu => by
    simp [CFGraph.walkEnd] at he
    have := reach_lt hρ hx
    rw [he.1] at this; omega
  | p :: ps, x, i, u, j, hx, he, hu => by
    simp only [CFGraph.walkEnd] at he
    split_ifs at he with hp
    by_cases hy : L ≤ (g.nbr x p).val
    · exact ⟨x, hx, p, hp, hy⟩
    · exact exists_exit g L ρ hρ ps (g.nbr x p) _ u j
        (hx.tail ⟨reach_lt hρ hx, by omega, p, hp, rfl⟩) he hu

/-- With all labels small, a connected graph is reachable through small labels. -/
theorem reach_all (g : CFGraph) (L : ℕ) (hL : g.n ≤ L) :
    ∀ (ws : List ℕ) (x : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ),
      g.walkEnd x i ws = some (u, j) → Relation.ReflTransGen (hAdj g L) x u
  | [], x, i, u, j, he => by
    simp [CFGraph.walkEnd] at he
    rw [he.1]
  | p :: ps, x, i, u, j, he => by
    simp only [CFGraph.walkEnd] at he
    split_ifs at he with hp
    exact Relation.ReflTransGen.head ⟨by omega, by omega, p, hp, rfl⟩
      (reach_all g L hL ps _ _ u j he)

/-! ## The execution -/

/-- The views of the lone walker in the rounds before `t`. -/
def views (σ : Sched) (g : CFGraph) (ρ : Fin g.n) (t : ℕ) : List View :=
  (List.range t).map (fun r => lviewE g (walk σ g ρ r) (wentry σ g ρ r))

/-- The views of the lone walker through round `t + 1` are those through round `t` followed by the view at round `t`. -/
theorem views_succ (σ : Sched) (g : CFGraph) (ρ : Fin g.n) (t : ℕ) :
    views σ g ρ (t + 1) = views σ g ρ t ++ [lviewE g (walk σ g ρ t) (wentry σ g ρ t)] := by
  simp [views, List.range_succ]

/-- The axes of the phase algorithm: labelled nodes, no vision. -/
structure FlowAxes (axes : CFAxes) : Prop where
  ids : axes.nodeIds = .labelled
  vis : axes.vision = .none
  cov : axes.coverage = .each

/-- Under the `FlowAxes` (labelled nodes, no vision), the view the execution gives agent `i` at node `posf i` with entry port `e` is `lviewE w.g (posf i) e`. -/
theorem viewAt_flow {axes : CFAxes} (ha : FlowAxes axes) (σ : Sched) (w : CFInstance)
    (posf : Fin w.k → Fin w.g.n) (i : Fin w.k) (e : Option ℕ) :
    viewAt axes (flowAlg σ) w posf i e = lviewE w.g (posf i) e := by
  unfold viewAt lviewE
  rw [ha.ids, ha.vis]
  rfl

section Run

variable {axes : CFAxes} (ha : FlowAxes axes) (σ : Sched) (hσ : SchedOk σ) (w : CFInstance)
  (hw : WellFormed axes w) (hwake : ∀ i, w.wake i = 0) (hcov : ∀ j, Cov σ w.g (bnd j))

/-- The **decision round** of the decisive phase. -/
noncomputable def Tstar (σ : Sched) (w : CFInstance) : ℕ :=
  startOf σ (jf w.g.n) + 2 * (σ (bnd (jf w.g.n))).length

include hσ hw hcov in
/-- **Before the decisive phase, every agent meets a large label**: its history does not pass
the test. -/
theorem not_all_seen (ρ : Fin w.g.n) (j : ℕ) (hj : j < jf w.g.n) :
    (views σ w.g ρ (startOf σ j + 2 * (σ (bnd j)).length + 1)).all (seen (bnd j)) = false := by
  have hn : bnd j < w.g.n := by
    have := Nat.find_min (exists_bnd w.g.n) hj
    omega
  rw [List.all_eq_false]
  -- some view in the history mentions a label above the bound
  by_cases hρ : bnd j ≤ ρ.val
  · refine ⟨lviewE w.g ρ none, ?_, ?_⟩
    · exact List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩
    · intro h
      have h' := (of_decide_eq_true h).1
      rw [lviewE_label] at h'
      omega
  · push_neg at hρ
    obtain ⟨ws, hws⟩ := hw.2.1 ρ ⟨w.g.n - 1, by omega⟩
    obtain ⟨⟨u, j'⟩, he⟩ : ∃ x, w.g.walkEnd ρ 0 ws = some x := by
      unfold CFGraph.endNode at hws
      cases h : w.g.walkEnd ρ 0 ws with
      | none => rw [h] at hws; simp at hws
      | some x => exact ⟨x, rfl⟩
    have hu : u = ⟨w.g.n - 1, by omega⟩ := by
      unfold CFGraph.endNode at hws; rw [he] at hws; simpa using hws
    obtain ⟨y, hy, p, hp, hpL⟩ := exists_exit w.g (bnd j) ρ hρ ws ρ 0 u j'
      Relation.ReflTransGen.refl he (by rw [hu]; simp; omega)
    obtain ⟨o, ho, hoy⟩ := hcov j ρ hρ y hy
    refine ⟨lviewE w.g y (wentry σ w.g ρ (startOf σ j + o)), ?_, ?_⟩
    · refine List.mem_map.2 ⟨startOf σ j + o, List.mem_range.2 (by omega), ?_⟩
      rw [walk_fwd σ hσ w.g hw.1 ρ j o ho, hoy]
    · intro h
      have h' := (of_decide_eq_true h).2
      rw [lviewE_nbrLabels] at h'
      have := h' _ (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩)
      omega

/-- In the decisive phase every label passes the test. -/
theorem all_seen_jf (ρ : Fin w.g.n) (t : ℕ) :
    (views σ w.g ρ t).all (seen (bnd (jf w.g.n))) = true := by
  have hn : w.g.n ≤ bnd (jf w.g.n) := Nat.find_spec (exists_bnd w.g.n)
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hv
  apply decide_eq_true
  rw [lviewE_label, lviewE_nbrLabels]
  refine ⟨by have := (walk σ w.g ρ r).isLt; omega, ?_⟩
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  have := (w.g.nbr (walk σ w.g ρ r) p).isLt
  omega

include ha hσ hw hwake hcov in
/-- **While nobody has stopped, every agent is its lone walker.** -/
theorem run_eq : ∀ t, t ≤ Tstar σ w → ∀ i,
    run axes (flowAlg σ) w t i =
      ⟨walk σ w.g (w.start i) t, views σ w.g (w.start i) t, false, wentry σ w.g (w.start i) t⟩
  | 0, _, i => rfl
  | t + 1, ht, i => by
    have ih := run_eq t (by omega)
    have hpos : pos axes (flowAlg σ) w t = fun j => walk σ w.g (w.start j) t := by
      funext j; unfold pos; rw [ih j]
    rw [run_succ_of_awake axes (flowAlg σ) w t i (by rw [hwake]; omega) (by rw [ih i]),
      viewAt_flow ha, hpos, ih i]
    simp only
    rw [← views_succ]
    set h := views σ w.g (w.start i) (t + 1)
    have hlast : h.getLast? =
        some (lviewE w.g (walk σ w.g (w.start i) t) (wentry σ w.g (w.start i) t)) := by
      simp [h, views_succ]
    have hlen : h.length - 1 = t := by simp [h, views]
    have hact : (flowAlg σ).act (know axes w i) h =
        moveBy (instrAt σ t) (lview w.g (walk σ w.g (w.start i) t)) := by
      show flowAct σ (know axes w i) h = _
      unfold flowAct
      rw [hlast]
      simp only [hlen]
      obtain ⟨hs1, hs2⟩ := locate_spec σ 0 t
      rw [show startOf σ 0 = 0 from rfl, zero_add] at hs1
      set j := (locate σ 0 t).1
      set o := (locate σ 0 t).2
      split_ifs with hd hall
      · -- a decision round before the decisive one
        exfalso
        have hj : j < jf w.g.n := by
          rcases lt_trichotomy j (jf w.g.n) with h1 | h1 | h1
          · exact h1
          · exfalso; unfold Tstar at ht; rw [← h1] at ht; omega
          · exfalso
            have := startOf_mono σ (show jf w.g.n + 1 ≤ j from h1)
            simp only [startOf] at this
            unfold Tstar at ht; rw [plen_eq] at this; omega
        have := not_all_seen σ hσ w hw hcov (w.start i) j hj
        rw [show startOf σ j + 2 * (σ (bnd j)).length + 1 = t + 1 by omega] at this
        rw [this] at hall; exact absurd hall (by simp)
      · -- a decision round, staying: the instruction is empty
        have hz : instrAt σ t = zeroI := by
          unfold instrAt
          rw [List.getD_eq_getElem?_getD]
          have hlt : o < (phaseList σ j).length := hs2
          rw [List.getElem?_eq_getElem hlt]
          simp only [Option.getD_some, phaseList]
          rw [List.getElem_append_right (by simp; omega)]
          simp [hd]
        rw [hz]
        unfold moveBy; simp [zeroI]
      · rfl
    rw [hact]
    exact applyAct_walk σ w.g (w.start i) t h

include ha hσ hw hwake hcov in
/-- In the decisive decision round every agent stops, at home. -/
theorem run_Tstar_succ (i : Fin w.k) :
    run axes (flowAlg σ) w (Tstar σ w + 1) i = ⟨w.start i, views σ w.g (w.start i)
      (Tstar σ w + 1), true, wentry σ w.g (w.start i) (Tstar σ w)⟩ := by
  have ih := run_eq ha σ hσ w hw hwake hcov (Tstar σ w) le_rfl
  have hpos : pos axes (flowAlg σ) w (Tstar σ w) = fun j => walk σ w.g (w.start j) (Tstar σ w) := by
    funext j; unfold pos; rw [ih j]
  rw [run_succ_of_awake axes (flowAlg σ) w _ i (by rw [hwake]; omega) (by rw [ih i]),
    viewAt_flow ha, hpos, ih i]
  simp only
  rw [← views_succ]
  set T := Tstar σ w
  set h := views σ w.g (w.start i) (T + 1)
  have hhome : walk σ w.g (w.start i) T = w.start i := walk_decide σ hσ w.g hw.1 _ _
  have hlast : h.getLast? =
      some (lviewE w.g (walk σ w.g (w.start i) T) (wentry σ w.g (w.start i) T)) := by
    simp [h, views_succ]
  have hlen : h.length - 1 = T := by simp [h, views]
  have hloc : locate σ 0 T = (jf w.g.n, 2 * (σ (bnd (jf w.g.n))).length) :=
    locate_start σ (by rw [plen_eq]; omega)
  have hact : (flowAlg σ).act (know axes w i) h = .stop := by
    show flowAct σ (know axes w i) h = _
    unfold flowAct
    rw [hlast]
    simp only [hlen, hloc, ite_true]
    rw [if_pos (all_seen_jf σ w _ _)]
  rw [hact, hhome]
  rfl

include ha hσ hw hwake hcov in
/-- Under the standing hypotheses of the run (simultaneous start, covering schedule, well-formed instance), the position of agent `i` at round `t` is the lone walker position while `t ≤ Tstar`, and its start node afterwards (it has stopped at home). -/
theorem pos_eq (t : ℕ) (i : Fin w.k) :
    pos axes (flowAlg σ) w t i =
      if t ≤ Tstar σ w then walk σ w.g (w.start i) t else w.start i := by
  split_ifs with ht
  · unfold pos; rw [run_eq ha σ hσ w hw hwake hcov t ht i]
  · unfold pos
    obtain ⟨s, rfl⟩ : ∃ s, t = Tstar σ w + 1 + s := ⟨t - (Tstar σ w + 1), by omega⟩
    rw [run_add_of_stopped axes (flowAlg σ) w _ i
      (by rw [run_Tstar_succ ha σ hσ w hw hwake hcov i]) s,
      run_Tstar_succ ha σ hσ w hw hwake hcov i]

include ha hσ hw hwake hcov in
/-- **The phase algorithm solves the instance**, and every agent has stopped by the round
`startOf σ (jf + 1)`. -/
theorem flow_solves :
    Solves axes (flowAlg σ) w ∧ StoppedBy axes (flowAlg σ) w (startOf σ (jf w.g.n + 1)) := by
  have hT : startOf σ (jf w.g.n + 1) = Tstar σ w + 1 := by
    simp only [startOf, Tstar, plen_eq]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- no collision
    intro t i j hij
    rw [pos_eq ha σ hσ w hw hwake hcov, pos_eq ha σ hσ w hw hwake hcov]
    split_ifs
    · exact fun h => hij (hw.2.2.1 (walk_injective σ hσ w.g hw.1 t h))
    · exact fun h => hij (hw.2.2.1 h)
  · -- coverage: in the decisive phase every agent visits every node
    unfold Covers; rw [ha.cov]
    intro i v
    have hn : w.g.n ≤ bnd (jf w.g.n) := Nat.find_spec (exists_bnd w.g.n)
    obtain ⟨ws, hws⟩ := hw.2.1 (w.start i) v
    obtain ⟨⟨u, j'⟩, he⟩ : ∃ x, w.g.walkEnd (w.start i) 0 ws = some x := by
      unfold CFGraph.endNode at hws
      cases h : w.g.walkEnd (w.start i) 0 ws with
      | none => rw [h] at hws; simp at hws
      | some x => exact ⟨x, rfl⟩
    have hu : u = v := by
      unfold CFGraph.endNode at hws; rw [he] at hws; simpa using hws
    have hr := reach_all w.g _ hn ws (w.start i) 0 u j' he
    rw [hu] at hr
    obtain ⟨o, ho, hov⟩ := hcov (jf w.g.n) (w.start i) (by have := (w.start i).isLt; omega) v hr
    refine ⟨startOf σ (jf w.g.n) + o, ?_⟩
    rw [pos_eq ha σ hσ w hw hwake hcov, if_pos (by unfold Tstar; omega),
      walk_fwd σ hσ w.g hw.1 _ _ _ ho, hov]
  · -- every agent stops at home
    intro i
    refine ⟨Tstar σ w + 1, by rw [run_Tstar_succ ha σ hσ w hw hwake hcov i], fun _ => ?_⟩
    rw [pos_eq ha σ hσ w hw hwake hcov, if_neg (by omega)]
  · intro i
    have hl : lastWake w = 0 := by
      unfold lastWake
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by rw [hwake])
    rw [hl, zero_add, hT, run_Tstar_succ ha σ hσ w hw hwake hcov i]

end Run

end MobilityMatters.Survey.CollisionFreeExploration.Flow
