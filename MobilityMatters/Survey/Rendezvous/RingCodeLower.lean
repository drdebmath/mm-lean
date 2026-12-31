module

public import MobilityMatters.Survey.Rendezvous.LabelledArbitrary
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Survey.Rendezvous.Models.LabelledRingsSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledRingsSimultaneous

@[expose] public section

/-!
# Rendezvous of labelled agents on rings: `Ω(d log λ)` (behaviour codes)

[Dessmark2006Deterministic] Theorem 3.1: on rings, with a simultaneous start, rendezvous of
two labelled agents at initial distance `d` takes time `Ω(d log λ)`, `λ` the smaller label.
The generated row `obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` is
`NeedsOmegaTimeT M (fun w => startDistance w * (⌊log₂ (minLabel w)⌋ + 1))` over
`model_labelled_rings_simultaneous` (`GraphAgentsArbitraryLabels`).

The argument (lemma plan: `proof/cheap-rows-2026-11-11.md` §11.1) is made on rings whose ports
are **consistent** (port `0` leads clockwise at every node), which the variant admits (its
ring is unoriented: the port numbering is the instance's):

* a lone agent's view is the same at every node, so its states and its displacement are a
  function of its **label** alone (its *solo run*);
* cut the first `y h` rounds into `y` blocks of `h` rounds and record, at the end of each
  block, the block in which the agent's displacement lies: a **code** in `3^y` values; among
  `2^{2y}` labels two share a code;
* two agents whose labels share a code stay less than `3h` apart in displacement, so placed at
  distance `d = 4h` they do not meet before round `y h`.

With `y = N`, `h = N`: `d = 4N`, `λ ≥ 2^{2N}`, and the time is at least `N²` while
`d (⌊log₂ λ⌋ + 1) = 4N (2N + 1)` — both factors of the source's bound grow together.

This file: **group 1**, the ring and the instance.
-/

namespace MobilityMatters.Survey.Rendezvous.RingCodeLower

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open SimpleGraph
open Fin.NatCast Fin.CommRing
open MobilityMatters.Schedule

/-! ## 1. The ring with consistent ports -/

/-- The neighbour through a port: port `0` clockwise (`+1`), port `1` counter-clockwise. -/
def rnbr (m : ℕ) (v : Fin (m + 3)) (p : Fin 2) : Fin (m + 3) :=
  if p.val = 0 then v + 1 else v - 1

/-- On a ring of at least three nodes the clockwise neighbour `v + 1` and the counter-clockwise neighbour `v - 1` differ, so the two ports of a node lead to distinct nodes (used for `nbr_inj`). -/
theorem succ_ne_pred (m : ℕ) (v : Fin (m + 3)) : v + 1 ≠ v - 1 := by
  intro h
  have h2 : (v + 1) - (v - 1) = (1 : Fin (m + 3)) + 1 := by ring
  rw [h, sub_self] at h2
  have h4 := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h4
  omega

/-- **The ring of `m + 3` nodes with consistent ports.** -/
def ringPG (m : ℕ) : PortGraph (Fin (m + 3)) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := rnbr m
  nbr_inj := by
    intro v p q _ _ hpq
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · simpa [rnbr] using succ_ne_pred m v
    · simpa [rnbr] using (succ_ne_pred m v).symm
    · exact absurd rfl hpq
  rev := fun _ p => ⟨1 - p.val, by have := p.isLt; omega⟩
  rev_valid := by intro v p _; show 1 - p.val < 2; omega
  rev_spec := by
    intro v p _
    fin_cases p <;> simp [rnbr]

/-- Compatibility of the port graph with the cycle graph: nodes `v` and `w` are adjacent in `cycleGraph (m + 3)` exactly when some port `p` of `v` (with `p < 2`) leads to `w` through `rnbr`. -/
theorem ring_adj_iff (m : ℕ) (v w : Fin (m + 3)) :
    (cycleGraph (m + 3)).Adj v w ↔ ∃ p : Fin 2, p.val < 2 ∧ rnbr m v p = w := by
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · refine ⟨1, by decide, ?_⟩
      simp only [rnbr]
      simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [sub_eq_iff_eq_add] at h ⊢
      rw [h]; abel
    · refine ⟨0, by decide, ?_⟩
      simp only [rnbr, Fin.isValue, Fin.val_zero, ↓reduceIte]
      rw [sub_eq_iff_eq_add] at h
      rw [h]; abel
  · rintro ⟨p, -, hp⟩
    fin_cases p
    · right; simp only [rnbr, Fin.isValue, Fin.val_zero, ↓reduceIte] at hp
      rw [← hp]; abel
    · left; simp only [rnbr, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte] at hp
      rw [← hp]; abel

/-- The cycle graph on `m + 3` nodes is a ring in the library sense (`Graphs.IsRing`): it is connected and every node has degree at most three. -/
theorem ring_isRing (m : ℕ) : Graphs.IsRing (cycleGraph (m + 3)) :=
  ⟨cycleGraph_connected, fun _ => cycleGraph_degree_three_le⟩

/-- On the ring the distance from `v` to `v + j` is at most `j`. -/
theorem dist_add_le (m : ℕ) (v : Fin (m + 3)) (j : ℕ) :
    (cycleGraph (m + 3)).dist v (v + (j : Fin (m + 3))) ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hadj : (cycleGraph (m + 3)).Adj (v + (j : Fin (m + 3))) (v + ((j + 1 : ℕ) : Fin (m + 3))) := by
      rw [cycleGraph_adj]; right; push_cast; abel
    have htri : (cycleGraph (m + 3)).dist v (v + ((j + 1 : ℕ) : Fin (m + 3))) ≤
        (cycleGraph (m + 3)).dist v (v + (j : Fin (m + 3))) +
          (cycleGraph (m + 3)).dist (v + (j : Fin (m + 3))) (v + ((j + 1 : ℕ) : Fin (m + 3))) :=
      (cycleGraph_connected (n := m + 2)).dist_triangle
    have h1 := SimpleGraph.dist_le hadj.toWalk
    simp only [Walk.length_cons, Walk.length_nil] at h1
    omega

/-! ## 2. The instance: two agents at distance `d`, labels `a` and `b` -/

/-- **The instance**: the ring of `m + 3` nodes with consistent ports, agent `0` on node `0`
with label `a`, agent `1` on node `d` with label `b`. -/
def codeRing (m d a b : ℕ) : GraphAgentInstance where
  n := m + 3
  D := 2
  G := ringPG m
  H := cycleGraph (m + 3)
  hAdj := inferInstance
  compat := ring_adj_iff m
  team := 2
  hteam := by norm_num
  start := fun i => if i.val = 0 then 0 else (d : Fin (m + 3))
  labels := fun i => if i.val = 0 then a else b
  blackHole := 0
  goodCount := 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- **The instance is admitted** when the labels are distinct and positive. -/
theorem codeRing_ok (m d a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (partsOf Models.axes_labelled_rings_simultaneous Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled_rings_simultaneous (codeRing m d a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ring_isRing m, ?_, ?_, ?_, ?_⟩
  · show Graphs.AnyCount (codeRing m d a b).team (codeRing m d a b).n
    simp [Graphs.AnyCount, codeRing]
  · show Graphs.UniqueIds (codeRing m d a b).labels
    simp only [codeRing, Graphs.UniqueIds]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    show 0 < (if i.val = 0 then a else b)
    split_ifs <;> assumption
  · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [codeRing]
  · show Graphs.ArbitraryStart (codeRing m d a b).start
    simp [Graphs.ArbitraryStart]
  · intro _
    exact cycleGraph_connected
  · intro _ u v huv
    exact huv.symm
  · show 1 ≤ (codeRing m d a b).team
    simp [codeRing]
  · exact ⟨partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The smallest label is `min a b`. -/
theorem codeRing_minLabel (m d a b : ℕ) :
    Assemble.GraphAgentsArbitraryLabels.minLabel (codeRing m d a b) = min a b := by
  obtain ⟨i, hi⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained (codeRing m d a b)
  have h0 := Assemble.GraphAgentsArbitraryLabels.minLabel_le (codeRing m d a b) ⟨0, by show 0 < 2; norm_num⟩
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le (codeRing m d a b) ⟨1, by show 1 < 2; norm_num⟩
  have e0 : (codeRing m d a b).labels ⟨0, by show 0 < 2; norm_num⟩ = a := rfl
  have e1 : (codeRing m d a b).labels ⟨1, by show 1 < 2; norm_num⟩ = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  fin_cases i
  · have : (codeRing m d a b).labels ⟨0, by show 0 < 2; norm_num⟩ = a := rfl
    rw [← hi]; rw [this] at hi ⊢; omega
  · have : (codeRing m d a b).labels ⟨1, by show 1 < 2; norm_num⟩ = b := rfl
    rw [← hi]; rw [this] at hi ⊢; omega

/-- **The initial distance is at most `d`**, and at least one when `1 ≤ d < m + 3`. -/
theorem codeRing_startDistance (m d a b : ℕ) (hd1 : 1 ≤ d) (hd : d < m + 3) :
    1 ≤ Assemble.GraphAgentsArbitraryLabels.startDistance (codeRing m d a b) ∧
      Assemble.GraphAgentsArbitraryLabels.startDistance (codeRing m d a b) ≤ d := by
  have hne : (0 : Fin (m + 3)) ≠ (d : Fin (m + 3)) := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_natCast, Nat.mod_eq_of_lt hd] at this
    omega
  have hdist : (cycleGraph (m + 3)).dist 0 (d : Fin (m + 3)) ≤ d := by
    have := dist_add_le m 0 d
    simpa using this
  constructor
  · have hle := Finset.le_sup (f := fun ij : Fin (codeRing m d a b).team × Fin (codeRing m d a b).team =>
      (codeRing m d a b).H.dist ((codeRing m d a b).start ij.1) ((codeRing m d a b).start ij.2))
      (Finset.mem_univ (⟨0, by show 0 < 2; norm_num⟩, ⟨1, by show 1 < 2; norm_num⟩))
    refine le_trans ?_ hle
    show 1 ≤ (cycleGraph (m + 3)).dist 0 (d : Fin (m + 3))
    exact Nat.one_le_iff_ne_zero.2 (fun h0 =>
      hne ((cycleGraph_connected (n := m + 2)).dist_eq_zero_iff.1 h0))
  · apply Finset.sup_le
    rintro ⟨i, j⟩ -
    show (cycleGraph (m + 3)).dist (if i.val = 0 then 0 else (d : Fin (m + 3)))
      (if j.val = 0 then 0 else (d : Fin (m + 3))) ≤ d
    have hi := i.isLt
    have hj := j.isLt
    change i.val < 2 at hi
    change j.val < 2 at hj
    split_ifs
    · simp
    · exact hdist
    · rw [SimpleGraph.dist_comm]; exact hdist
    · simp

/-! ## 3. The solo run: a lone agent's run depends on its label only -/

section solo

variable (p : GraphAgentProgram)

/-- What a lone agent sees on the ring with consistent ports: its entry port, degree two, the
arrival ports `q ↦ 1 − q`, its own light, nobody, an empty whiteboard, one agent. -/
def soloView (l : p.Mem 2) : AgentSnap (Fin p.agents) (p.Mem 2) (Fin 2) ℕ ℕ where
  entry := l.mem.entry
  degree := 2
  arrival := fun q => ⟨1 - q.val, by have := q.isLt; omega⟩
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- The displacement of an action on the ring with consistent ports. -/
def dispOf : AgentAct (Fin 2) → ℤ
  | .stay => 0
  | .leave q => if q.val = 0 then 1 else -1
  | .terminate => 0

/-- Every action moves the agent by at most one node: `dispOf act` lies between `-1` and `1`. -/
theorem dispOf_abs (act : AgentAct (Fin 2)) : -1 ≤ dispOf act ∧ dispOf act ≤ 1 := by
  cases act with
  | stay => simp [dispOf]
  | leave q => by_cases hq : q.val = 0 <;> simp [dispOf, hq]
  | terminate => simp [dispOf]

/-- The initial light of an agent of label `ℓ`. -/
def light0 (ℓ : ℕ) : p.Mem 2 := ⟨(p.initLight 2).mem, some ℓ, (p.initLight 2).reg⟩

/-- **The solo run** of the label `ℓ`: state, light and displacement after `t` rounds. -/
noncomputable def solo (ℓ : ℕ) : ℕ → Fin p.states × p.Mem 2 × ℤ
  | 0 => (p.init, light0 p ℓ, 0)
  | t + 1 =>
    let o := p.computeFixed 2 (solo ℓ t).1 (soloView p (solo ℓ t).2.1)
    (o.1, o.2.1, (solo ℓ t).2.2 + dispOf o.2.2)

/-- The displacement of the solo run. -/
noncomputable def X (ℓ t : ℕ) : ℤ := (solo p ℓ t).2.2

/-- The solo displacement is `0` at round `0`: the lone agent starts at its start node. -/
theorem X_zero (ℓ : ℕ) : X p ℓ 0 = 0 := rfl

/-- In one round the solo displacement changes by at most one: `X ℓ (t + 1)` lies in `[X ℓ t - 1, X ℓ t + 1]`, because the action of a round has displacement in `[-1, 1]` (`dispOf_abs`). -/
theorem X_step (ℓ t : ℕ) : X p ℓ t - 1 ≤ X p ℓ (t + 1) ∧ X p ℓ (t + 1) ≤ X p ℓ t + 1 := by
  have := dispOf_abs (p.computeFixed 2 (solo p ℓ t).1 (soloView p (solo p ℓ t).2.1)).2.2
  show X p ℓ t - 1 ≤ X p ℓ t + _ ∧ X p ℓ t + _ ≤ X p ℓ t + 1
  omega

/-- The displacement changes by at most one per round. -/
theorem X_lip (ℓ s t : ℕ) (hst : s ≤ t) :
    X p ℓ t - X p ℓ s ≤ (t - s : ℕ) ∧ X p ℓ s - X p ℓ t ≤ (t - s : ℕ) := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst this; simp
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with h | h
    · subst h; simp
    · have := ih (by omega)
      have := X_step p ℓ t
      constructor <;> push_cast [Nat.sub_add_comm (by omega : s ≤ t)] <;> omega

end solo

/-! ## 4. The synchronous run of a program on the instance -/

section sync

variable (m d a b : ℕ) (p : GraphAgentProgram) (h : p.agents = (codeRing m d a b).team)

/-- The environment: empty whiteboards. -/
def env0 : (graphAgentSystem (codeRing m d a b) p).Adv := ⟨fun _ => 0, ()⟩

/-- **The fully synchronous run** of the program on the instance. -/
noncomputable def syncConf :
    ℕ → Common.Configuration (graphAgentSystem (codeRing m d a b) p) p.stateType
  | 0 => (partsOf Models.axes_labelled_rings_simultaneous Models.familyGoal).initialConf (codeRing m d a b) p h
  | t + 1 => Common.step (graphAgentSystem (codeRing m d a b) p)
      (p.toAlgorithm (codeRing m d a b)) Set.univ (env0 m d a b p) (syncConf t)

/-- The start of agent `i`, as a node of the ring. -/
def startPos (i : Fin 2) : Fin (m + 3) := if i.val = 0 then 0 else (d : Fin (m + 3))

/-- The label of agent `i`. -/
def lab (i : Fin p.agents) : ℕ := (codeRing m d a b).labels (Fin.cast h i)

/-- **The view of an agent that is alone** is the solo view of its light. -/
theorem look_alone (c : Fin p.agents → (graphAgentSystem (codeRing m d a b) p).Pos ×
      (graphAgentSystem (codeRing m d a b) p).Light) (i : Fin p.agents)
    (hapart : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) :
    (graphAgentSystem (codeRing m d a b) p).look (env0 m d a b p) c i = soloView p (c i).2 := by
  show AgentSnap.mk _ _ _ _ _ _ _ _ = soloView p (c i).2
  unfold soloView
  congr 1
  all_goals first
    | rfl
    | (funext q; exact ite_eq_left q.isLt)
    | (funext j
       split_ifs with h1 h2
       · rfl
       · exact absurd h2 (hapart j h1)
       · rfl)
    | (dsimp only
       rw [Finset.card_eq_one]
       refine ⟨i, ?_⟩
       ext j
       simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
       exact ⟨fun hj => Classical.byContradiction fun hne => hapart j hne hj,
         fun hj => hj ▸ rfl⟩)

/-- A move on the ring with consistent ports is the displacement of the action. -/
theorem move_disp (c : Fin p.agents → Fin (m + 3) × p.Mem 2) (i : Fin p.agents)
    (act : AgentAct (Fin 2)) :
    ((graphAgentSystem (codeRing m d a b) p).move (env0 m d a b p) c i act : Fin (m + 3)) =
      (c i).1 + ((dispOf act : ℤ) : Fin (m + 3)) := by
  cases act with
  | stay => show (c i).1 = _; simp [dispOf]
  | terminate => show (c i).1 = _; simp [dispOf]
  | leave q =>
    -- both ports of each node are valid (degree 2)
    refine (ite_eq_left (show q.val < 2 from q.isLt)).trans ?_
    show rnbr m (c i).1 q = _
    obtain ⟨qv, hq⟩ := q
    interval_cases qv
    · simp [rnbr, dispOf]
    · simp [rnbr, dispOf, sub_eq_add_neg]

/-- **Before the agents meet, the synchronous run is the two solo runs**: agent `i` stands at
its start shifted by the solo displacement of its label, with the solo light and state. -/
theorem sync_solo (t : ℕ)
    (hapart : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncConf m d a b p h s i).1.1 ≠ (syncConf m d a b p h s j).1.1)
    (i : Fin p.agents) :
    ((syncConf m d a b p h t i).1.1 : Fin (m + 3)) =
        startPos m d (Fin.cast h i) + ((X p (lab m d a b p h i) t : ℤ) : Fin (m + 3)) ∧
      ((syncConf m d a b p h t i).1.2 : p.Mem 2) = (solo p (lab m d a b p h i) t).2.1 ∧
      (syncConf m d a b p h t i).2 = (solo p (lab m d a b p h i) t).1 := by
  induction t generalizing i with
  | zero =>
    refine ⟨?_, rfl, rfl⟩
    show startPos m d (Fin.cast h i) = startPos m d (Fin.cast h i) + _
    simp [X, solo]
  | succ t ih =>
    have hih : ∀ j, _ := fun j => ih (fun s hs => hapart s (by omega)) j
    set c := syncConf m d a b p h t with hc
    have hlook : (graphAgentSystem (codeRing m d a b) p).look (env0 m d a b p)
        (fun j => (c j).1) i = soloView p (solo p (lab m d a b p h i) t).2.1 := by
      rw [look_alone m d a b p (fun j => (c j).1) i (fun j hj => hapart t (by omega) j i hj)]
      rw [(hih i).2.1]
    have hcomp : (p.toAlgorithm (codeRing m d a b)).compute (c i).2
        ((graphAgentSystem (codeRing m d a b) p).look (env0 m d a b p) (fun j => (c j).1) i) =
        p.computeFixed 2 (solo p (lab m d a b p h i) t).1
          (soloView p (solo p (lab m d a b p h i) t).2.1) := by
      rw [hlook, (hih i).2.2]; rfl
    have hpos := Common.step_active_position (graphAgentSystem (codeRing m d a b) p)
      (p.toAlgorithm (codeRing m d a b)) Set.univ (env0 m d a b p) c (Set.mem_univ i)
    have hlight := Common.step_active_light (graphAgentSystem (codeRing m d a b) p)
      (p.toAlgorithm (codeRing m d a b)) Set.univ (env0 m d a b p) c (Set.mem_univ i)
    have hst := Common.step_active (graphAgentSystem (codeRing m d a b) p)
      (p.toAlgorithm (codeRing m d a b)) Set.univ (env0 m d a b p) c (Set.mem_univ i)
    have hpos' : ((Common.step (graphAgentSystem (codeRing m d a b) p)
        (p.toAlgorithm (codeRing m d a b)) Set.univ (env0 m d a b p) c i).1.1 : Fin (m + 3)) =
        @id (Fin (m + 3)) (c i).1.1 + ((dispOf (p.computeFixed 2 (solo p (lab m d a b p h i) t).1
          (soloView p (solo p (lab m d a b p h i) t).2.1)).2.2 : ℤ) : Fin (m + 3)) := by
      rw [hpos, ← hcomp]
      exact move_disp m d a b p (fun j => (c j).1) i _
    refine ⟨?_, ?_, ?_⟩
    · show ((Common.step _ _ Set.univ (env0 m d a b p) c i).1.1 : Fin (m + 3)) = _
      rw [hpos', (hih i).1]
      show _ = _ + ((X p (lab m d a b p h i) t + _ : ℤ) : Fin (m + 3))
      simp only [id_eq]
      push_cast
      abel
    · show (Common.step _ _ Set.univ (env0 m d a b p) c i).1.2 = _
      rw [hlight]
      exact congrArg (fun o => o.2.1) hcomp
    · show (Common.step _ _ Set.univ (env0 m d a b p) c i).2 = _
      rw [hst]
      exact congrArg (fun o => o.1) hcomp

end sync

/-! ## 5. Block codes, and the pigeonhole -/

section codes

variable (p : GraphAgentProgram)

/-- Two integers at most `h` apart have quotients by `h` at most one apart. -/
theorem quot_close (x y h : ℤ) (hh : 0 < h) (hxy : x - y ≤ h) (hyx : y - x ≤ h) :
    -1 ≤ x / h - y / h ∧ x / h - y / h ≤ 1 := by
  have ex := Int.mul_ediv_add_emod x h
  have ey := Int.mul_ediv_add_emod y h
  have rx0 := Int.emod_nonneg x hh.ne'
  have ry0 := Int.emod_nonneg y hh.ne'
  have rx1 := Int.emod_lt_of_pos x hh
  have ry1 := Int.emod_lt_of_pos y hh
  constructor
  · by_contra hc
    have : x / h - y / h ≤ -2 := by omega
    nlinarith
  · by_contra hc
    have : 2 ≤ x / h - y / h := by omega
    nlinarith

/-- Two integers with the same quotient by `h` are less than `h` apart. -/
theorem same_quot_close (x y h : ℤ) (hh : 0 < h) (hq : x / h = y / h) :
    x - y < h ∧ y - x < h := by
  have ex := Int.mul_ediv_add_emod x h
  have ey := Int.mul_ediv_add_emod y h
  have rx0 := Int.emod_nonneg x hh.ne'
  have ry0 := Int.emod_nonneg y hh.ne'
  have rx1 := Int.emod_lt_of_pos x hh
  have ry1 := Int.emod_lt_of_pos y hh
  rw [hq] at ex
  constructor <;> linarith

/-- The **block** of the displacement at the end of block `i`: `⌊X (i h) / h⌋`. -/
noncomputable def blk (h ℓ i : ℕ) : ℤ := X p ℓ (i * h) / (h : ℤ)

/-- The **code** of a label: the moves between consecutive blocks, for `N` blocks. -/
noncomputable def code (N h ℓ : ℕ) : Fin N → ℤ := fun i => blk p h ℓ (i.val + 1) - blk p h ℓ i.val

/-- Each entry of a code is `-1`, `0` or `1`, for a block length `h > 0`: within `h` rounds the displacement moves by at most `h` (`X_lip`), so the quotients by `h` at the two block ends differ by at most one (`quot_close`). -/
theorem code_mem (N h ℓ : ℕ) (hh : 0 < h) (i : Fin N) :
    code p N h ℓ i ∈ ({-1, 0, 1} : Finset ℤ) := by
  have hl := X_lip p ℓ (i.val * h) ((i.val + 1) * h) (by nlinarith)
  have e : (i.val + 1) * h - i.val * h = h := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [e] at hl
  have := quot_close (X p ℓ ((i.val + 1) * h)) (X p ℓ (i.val * h)) h (by exact_mod_cast hh)
    hl.1 hl.2
  simp only [code, blk, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **The pigeonhole**: among the `4^N` labels `4^N, …, 2·4^N − 1`, two distinct ones have the
same code (there are at most `3^N` codes). -/
theorem exists_same_code (N h : ℕ) (hN : 1 ≤ N) (hh : 0 < h) :
    ∃ a b : ℕ, 4 ^ N ≤ a ∧ a < 2 * 4 ^ N ∧ 4 ^ N ≤ b ∧ b < 2 * 4 ^ N ∧ a ≠ b ∧
      code p N h a = code p N h b := by
  classical
  set S : Finset ℕ := Finset.Ico (4 ^ N) (2 * 4 ^ N) with hS
  set T : Finset (Fin N → ℤ) := Fintype.piFinset (fun _ : Fin N => ({-1, 0, 1} : Finset ℤ)) with hT
  have hTc : T.card = 3 ^ N := by
    rw [hT, Fintype.card_piFinset]
    simp
  have hSc : S.card = 4 ^ N := by
    rw [hS, Nat.card_Ico]; omega
  have hlt : T.card < S.card := by
    rw [hTc, hSc]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hmaps : ∀ ℓ ∈ S, code p N h ℓ ∈ T := by
    intro ℓ _
    rw [hT, Fintype.mem_piFinset]
    exact fun i => code_mem p N h ℓ hh i
  obtain ⟨a, ha, b, hb, hab, hcode⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  rw [hS, Finset.mem_Ico] at ha hb
  exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hab, hcode⟩

/-- Labels with the same code have the same block at the end of every block `i ≤ N`. -/
theorem blk_eq_of_code (N h a b : ℕ) (hc : code p N h a = code p N h b) :
    ∀ i, i ≤ N → blk p h a i = blk p h b i := by
  intro i
  induction i with
  | zero => intro _; simp [blk, X_zero]
  | succ i ih =>
    intro hi
    have h1 := congrFun hc ⟨i, by omega⟩
    simp only [code] at h1
    have := ih (by omega)
    linarith

/-- **Two labels with the same code stay less than `3h` apart** in displacement during the
first `N h` rounds. -/
theorem close_of_code (N h a b : ℕ) (hh : 0 < h) (hc : code p N h a = code p N h b)
    (t : ℕ) (ht : t ≤ N * h) : X p a t - X p b t < 3 * h ∧ X p b t - X p a t < 3 * h := by
  have hiN : t / h ≤ N := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  have hih : t / h * h ≤ t := Nat.div_mul_le_self t h
  have hrem : t - t / h * h < h := by
    have := Nat.mod_lt t hh
    have e := Nat.div_add_mod' t h
    omega
  have hb := blk_eq_of_code p N h a b hc (t / h) hiN
  have hq := same_quot_close (X p a (t / h * h)) (X p b (t / h * h)) h (by exact_mod_cast hh) hb
  have la := X_lip p a (t / h * h) t hih
  have lb := X_lip p b (t / h * h) t hih
  have hrem' : ((t - t / h * h : ℕ) : ℤ) < h := by exact_mod_cast hrem
  constructor <;> omega

end codes

/-! ## 6. No meeting before round `N²` -/

/-- Two agents whose displacements stay less than `3N` apart, started at distance `4N` on the
ring of `8N + 3` nodes, are never on the same node. -/
theorem no_eq (N : ℕ) (hN : 1 ≤ N) (x y : ℤ) (h1 : x - y < 3 * N) (h2 : y - x < 3 * N) :
    (0 : Fin (8 * N + 3)) + (x : Fin (8 * N + 3)) ≠
      ((4 * N : ℕ) : Fin (8 * N + 3)) + (y : Fin (8 * N + 3)) := by
  intro e
  have hz : (((((4 * N : ℕ) : ℤ) + y - x : ℤ)) : Fin (8 * N + 3)) = 0 := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    rw [zero_add] at e
    rw [← e, sub_self]
  have hdvd := (CharP.intCast_eq_zero_iff (Fin (8 * N + 3)) (8 * N + 3) _).1 hz
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by push_cast; omega)
  push_cast at h0
  omega

section nomeet

variable (N a b : ℕ) (p : GraphAgentProgram) (h : p.agents = (codeRing (8 * N) (4 * N) a b).team)

/-- **The agents are apart up to round `N²`** when their labels share a code. -/
theorem apart (hN : 1 ≤ N) (hc : code p N N a = code p N N b) :
    ∀ t, t ≤ N * N → ∀ i j : Fin p.agents, i ≠ j →
      (syncConf (8 * N) (4 * N) a b p h t i).1.1 ≠ (syncConf (8 * N) (4 * N) a b p h t j).1.1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht i j hij heq
  have hprev : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncConf (8 * N) (4 * N) a b p h s i).1.1 ≠ (syncConf (8 * N) (4 * N) a b p h s j).1.1 :=
    fun s hs => ih s hs (by omega)
  have hi := (sync_solo (8 * N) (4 * N) a b p h t hprev i).1
  have hj := (sync_solo (8 * N) (4 * N) a b p h t hprev j).1
  have e : startPos (8 * N) (4 * N) (Fin.cast h i) +
        ((X p (lab (8 * N) (4 * N) a b p h i) t : ℤ) : Fin (8 * N + 3)) =
      startPos (8 * N) (4 * N) (Fin.cast h j) +
        ((X p (lab (8 * N) (4 * N) a b p h j) t : ℤ) : Fin (8 * N + 3)) := by
    rw [← hi, ← hj]; exact heq
  have hcl := close_of_code p N N a b (by omega) hc t ht
  have h2 : p.agents = 2 := h
  have hiv : i.val < 2 := h2 ▸ i.isLt
  have hjv : j.val < 2 := h2 ▸ j.isLt
  have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  have hsi : startPos (8 * N) (4 * N) (Fin.cast h i) =
      if i.val = 0 then 0 else ((4 * N : ℕ) : Fin (8 * N + 3)) := rfl
  have hsj : startPos (8 * N) (4 * N) (Fin.cast h j) =
      if j.val = 0 then 0 else ((4 * N : ℕ) : Fin (8 * N + 3)) := rfl
  have hli : lab (8 * N) (4 * N) a b p h i = if i.val = 0 then a else b := rfl
  have hlj : lab (8 * N) (4 * N) a b p h j = if j.val = 0 then a else b := rfl
  rw [hsi, hsj, hli, hlj] at e
  rcases Nat.lt_succ_iff.mp hiv |>.lt_or_eq with hi0 | hi1
  · have hi0' : i.val = 0 := by omega
    have hj1 : j.val ≠ 0 := by omega
    simp only [hi0', hj1, ↓reduceIte] at e
    exact no_eq N hN _ _ hcl.1 hcl.2 e
  · have hi1' : i.val ≠ 0 := by omega
    have hj0 : j.val = 0 := by omega
    simp only [hi1', hj0, ↓reduceIte] at e
    exact no_eq N hN _ _ hcl.1 hcl.2 e.symm

end nomeet

/-! ## 7. The row -/

/-- A ring instance for any team (used to show that a solver has a team of two). -/
def ringK (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 0 + 3
  D := 2
  G := ringPG 0
  H := cycleGraph (0 + 3)
  hAdj := inferInstance
  compat := ring_adj_iff 0
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val + 1
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The instance `ringK k hk` is admitted by `model_labelled_rings_simultaneous` for every team size `k ≥ 1`: the labels `1, …, k` are distinct and positive, all agents start on node `0` (an arbitrary start), and the ring is connected. -/
theorem ringK_ok (k : ℕ) (hk : 1 ≤ k) :
    (partsOf Models.axes_labelled_rings_simultaneous Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled_rings_simultaneous (ringK k hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ring_isRing 0, ?_, ?_, ?_, ?_⟩
  · show Graphs.AnyCount (ringK k hk).team (ringK k hk).n
    simpa [Graphs.AnyCount, ringK] using hk
  · show Graphs.UniqueIds (ringK k hk).labels
    simp only [ringK, Graphs.UniqueIds]
    intro i j hij
    exact Fin.ext (by simpa using hij)
  · intro i; exact Nat.succ_pos _
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · show Graphs.ArbitraryStart (ringK k hk).start
    simp [Graphs.ArbitraryStart]
  · intro _; exact cycleGraph_connected
  · intro _ u v huv; exact huv.symm
  · exact hk
  · exact ⟨partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- **[Dessmark2006Deterministic] Theorem 3.1, the generated row**: every solver of
`model_labelled_rings_simultaneous` takes at least `N²` rounds on the ring of `8N + 3` nodes
with two agents at distance `4N` whose labels (in `[4^N, 2·4^N)`) share a block code, where
`d · (⌊log₂ λ⌋ + 1) ≤ 4N (2N + 1)`: the bound `Ω(d log λ)` with `d` and `λ` growing together. -/
theorem lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0 :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0
      Models.model_labelled_rings_simultaneous
      Models.model_labelled_rings_simultaneous_assumptions := by
  intro A hsol
  refine ⟨12, by norm_num, fun N0 => ?_⟩
  by_cases hA : A.1.program.agents = 2
  · obtain ⟨N, hNdef⟩ : ∃ N, N = N0 + 1 := ⟨_, rfl⟩
    have hN : 1 ≤ N := by omega
    obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hc⟩ :=
      exists_same_code A.1.program N N hN (by omega)
    have h4 : 0 < 4 ^ N := by positivity
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hadm : Models.model_labelled_rings_simultaneous.admits A (codeRing (8 * N) (4 * N) a b) :=
      ⟨hA.symm, codeRing_ok _ _ _ _ ha0 hb0 hab⟩
    have hsd := codeRing_startDistance (8 * N) (4 * N) a b (by omega) (by omega)
    have hml := codeRing_minLabel (8 * N) (4 * N) a b
    have h4N : 4 ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
    have hmin1 : 2 ^ (2 * N) ≤ min a b := by rw [← h4N]; exact le_min ha1 hb1
    have hmin2 : min a b < 2 ^ (2 * N + 1) := by
      rw [pow_succ, ← h4N]; exact lt_of_le_of_lt (min_le_left a b) (by omega)
    have hlog1 : 2 * N ≤ Nat.log2 (min a b) := (Nat.le_log2 (by omega)).2 hmin1
    have hlog2 : Nat.log2 (min a b) < 2 * N + 1 := (Nat.log2_lt (by omega)).2 hmin2
    have hf : Models.model_labelled_rings_simultaneous.startDistance (codeRing (8 * N) (4 * N) a b) *
        (Nat.log2 (Models.model_labelled_rings_simultaneous.minLabel
          (codeRing (8 * N) (4 * N) a b)) + 1) =
        Assemble.GraphAgentsArbitraryLabels.startDistance (codeRing (8 * N) (4 * N) a b) *
          (Nat.log2 (min a b) + 1) := by
      have e1 : Models.model_labelled_rings_simultaneous.startDistance
          (codeRing (8 * N) (4 * N) a b) =
          Assemble.GraphAgentsArbitraryLabels.startDistance (codeRing (8 * N) (4 * N) a b) := rfl
      have e2 : Models.model_labelled_rings_simultaneous.minLabel (codeRing (8 * N) (4 * N) a b) =
          Assemble.GraphAgentsArbitraryLabels.minLabel (codeRing (8 * N) (4 * N) a b) := rfl
      rw [e1, e2, hml]
    refine ⟨codeRing (8 * N) (4 * N) a b, hadm, trivial, ?_, ?_⟩
    · show N0 ≤ Models.model_labelled_rings_simultaneous.startDistance (codeRing (8 * N) (4 * N) a b) *
        (Nat.log2 (Models.model_labelled_rings_simultaneous.minLabel
          (codeRing (8 * N) (4 * N) a b)) + 1)
      rw [hf]
      have := Nat.mul_le_mul hsd.1 (le_refl (Nat.log2 (min a b) + 1))
      omega
    · by_cases hb : Models.model_labelled_rings_simultaneous.timeBounded A
          (codeRing (8 * N) (4 * N) a b)
      · right
        obtain ⟨h, t, ht⟩ : ∃ h : A.1.program.agents = (codeRing (8 * N) (4 * N) a b).team,
            ∃ t, (partsOf Models.axes_labelled_rings_simultaneous Models.familyGoal).TimeBound Models.axes_labelled_rings_simultaneous A.1
              (codeRing (8 * N) (4 * N) a b) h t := hb
        have hex : ∃ t, (partsOf Models.axes_labelled_rings_simultaneous Models.familyGoal).TimeBound Models.axes_labelled_rings_simultaneous A.1
            (codeRing (8 * N) (4 * N) a b) h t := ⟨t, ht⟩
        have hkey : N * N + 1 ≤ leastTime ((partsOf Models.axes_labelled_rings_simultaneous
            Models.familyGoal).TimeBound Models.axes_labelled_rings_simultaneous A.1
              (codeRing (8 * N) (4 * N) a b)) := by
          let e : Common.RelaxedExecution (graphAgentSystem (codeRing (8 * N) (4 * N) a b) A.1.program)
              (A.1.program.toAlgorithm (codeRing (8 * N) (4 * N) a b)) :=
            { conf := syncConf (8 * N) (4 * N) a b A.1.program h
              sched := fun _ => Set.univ
              adv := fun _ => env0 (8 * N) (4 * N) a b A.1.program }
          have hfs : IsFSync e.sched := fun _ => rfl
          obtain ⟨r, hr, hmeet⟩ := leastTime_spec h hex e hfs rfl
            ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun hf => absurd hf (by decide)⟩
          rw [execDelay_of_FSync e hfs, zero_add] at hr
          obtain ⟨i, j, -, -, hij, hpos⟩ := hmeet
          by_contra hlt
          exact apart N a b A.1.program h hN hc r (by omega) i j hij hpos
        have htime : Models.model_labelled_rings_simultaneous.time A (codeRing (8 * N) (4 * N) a b) =
            leastTime ((partsOf Models.axes_labelled_rings_simultaneous Models.familyGoal).TimeBound
              Models.axes_labelled_rings_simultaneous A.1 (codeRing (8 * N) (4 * N) a b)) := rfl
        show Models.model_labelled_rings_simultaneous.startDistance (codeRing (8 * N) (4 * N) a b) *
            (Nat.log2 (Models.model_labelled_rings_simultaneous.minLabel
              (codeRing (8 * N) (4 * N) a b)) + 1) ≤
          12 * Models.model_labelled_rings_simultaneous.time A (codeRing (8 * N) (4 * N) a b) + 12
        rw [hf, htime]
        have h1 := Nat.mul_le_mul hsd.2 (show Nat.log2 (min a b) + 1 ≤ 2 * N + 1 by omega)
        have h2 : 4 * N * (2 * N + 1) ≤ 12 * (N * N) := by nlinarith
        omega
      · left; exact hb
  · exfalso
    have hk : 1 ≤ A.1.program.agents := A.1.program.hagents
    have hS := hsol (ringK A.1.program.agents hk) ⟨rfl, ringK_ok _ hk⟩ trivial
    have h2 : (ringK A.1.program.agents hk).team = 2 := hS.2.2.2.1 rfl
    exact hA h2

/-- **Not vacuous**: an algorithm of the same model solves every instance it admits
(`LabelBits`, the label-bit walker), and admits one. -/
theorem lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_solver :
    ∃ alg : Models.model_labelled_rings_simultaneous.Algo,
      (∃ w, Models.model_labelled_rings_simultaneous.admits alg w) ∧
        ∀ w, Models.model_labelled_rings_simultaneous.admits alg w →
          Models.model_labelled_rings_simultaneous.Solves alg w := by
  obtain ⟨alg, -, -, -, -, hw, hall⟩ :=
    LabelBits.obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_finite_time
  exact ⟨alg, hw, hall⟩

end MobilityMatters.Survey.Rendezvous.RingCodeLower

#print axioms MobilityMatters.Survey.Rendezvous.RingCodeLower.lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0
#print axioms MobilityMatters.Survey.Rendezvous.RingCodeLower.lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_solver
