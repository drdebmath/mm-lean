module

public import MobilityMatters.Survey.Exploration.KnownCycleWitness
public import MobilityMatters.Graphs.BoundedPortEncoding
public import MobilityMatters.Survey.Exploration.Models.KnownN

@[expose] public section

/-!
# Executing a finite port word under every fair schedule

The program stores a counter into a fixed finite word. Invalid ports cause a stay;
valid ports traverse the corresponding edge. After the last letter the program
terminates. This provides the operational adapter for a universal covering word.
-/

namespace MobilityMatters.Survey.Exploration.FiniteWordProgram

open Classical
open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Common MobilityMatters.Problems MobilityMatters.Schedule
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.KnownCycleWitness

variable {N : ℕ}

/-- A finite counter program which attempts the ports in the given word. -/
def wordProgram (word : List (Fin N)) : GraphAgentProgram where
  agents := 1
  hagents := by omega
  states := word.length + 1
  hstates := by omega
  dataStates := 1
  hdata := by omega
  init := ⟨0, by omega⟩
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none }
  compute := fun D s snap =>
    if h : s.val < word.length then
      let a := word.get ⟨s.val, h⟩
      (⟨s.val + 1, by omega⟩, snap.own,
        if a.val < snap.degree then
          if hD : a.val < D then .leave ⟨a.val, hD⟩ else .stay
        else .stay)
    else (s, snap.own, .terminate)

def wordAlgorithm (word : List (Fin N)) : GraphAgentAlgorithm where
  program := wordProgram word
  output := fun _ => ⟨fun _ _ => { bfs := none, mst := none, flag := none, count := none }⟩

/-- The word program is silent: its single robot never writes anything other than its own light back,
so it sends no messages to other robots (`compute` returns `snap.own` as the new light). -/
theorem wordProgram_silent (word : List (Fin N)) : (wordProgram word).Silent := by
  intro D s snap
  rfl

/-- The word program is admissible in the known-`n` model: when that model forbids communication
(`communication.isNone`), the program satisfies the required `Silent` condition. Follows from
`wordProgram_silent`; used by `KnownGraphWitness` to package `wordAlgorithm (coveringWord N)` as an
admissible algorithm. -/
theorem wordProgram_admissible (word : List (Fin N)) :
    parts_known_n.communication.isNone → (wordProgram word).Silent := fun _ => wordProgram_silent word

/-- The node after attempting a prefix of the word. -/
def wordNode (w : GraphAgentInstance) (word : List (Fin N)) (start : Fin w.n)
    (k : ℕ) : Fin w.n :=
  UniversalCoverWord.eval (portAction w.G) start (word.take k)

/-- Attempting more than `word.length` letters changes nothing: `wordNode` after `k` letters equals
`wordNode` after `min k word.length` letters, since `word.take k = word` once `k` reaches the length. -/
theorem wordNode_min (w : GraphAgentInstance) (word : List (Fin N)) (start : Fin w.n)
    (k : ℕ) : wordNode w word start (min k word.length) = wordNode w word start k := by
  by_cases hk : k ≤ word.length
  · rw [Nat.min_eq_left hk]
  · have hl : word.length ≤ k := by omega
    simp [wordNode, Nat.min_eq_right hl, List.take_of_length_le hl]

/-- One activation step of the word program. If robot `i` follows the step at round `t` and is in the
schedule, its counter becomes `min (counter + 1) word.length`, and its node moves along
`portAction` of the current letter (or stays when the counter is already at the end of the word).
Used in `word_run_rank` for the induction on rounds. -/
theorem word_active_step (w : GraphAgentInstance) (word : List (Fin N))
    (e : Common.RelaxedExecution (graphAgentSystem w (wordProgram word))
      ((wordProgram word).toAlgorithm w))
    (t : ℕ) (i : Fin (wordProgram word).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).2.val = min ((e.conf t i).2.val + 1) word.length ∧
    (e.conf (t + 1) i).1.1 =
      if h : (e.conf t i).2.val < word.length then
        portAction w.G (e.conf t i).1.1 (word.get ⟨(e.conf t i).2.val, h⟩)
      else (e.conf t i).1.1 := by
  let p := wordProgram word
  let c := e.conf t
  let s := (c i).2
  let view := (graphAgentSystem w p).look (e.adv t) (fun j => (c j).1) i
  have hsbound : s.val ≤ word.length := by have := s.isLt; change s.val < word.length + 1 at this; omega
  have hstate : (e.conf (t + 1) i).2 = ((p.toAlgorithm w).compute s view).1 := by
    rw [hf]
    exact Common.step_active (graphAgentSystem w p) (p.toAlgorithm w)
      (e.sched t) (e.adv t) c ha
  have hposition : (e.conf (t + 1) i).1.1 =
      (graphAgentSystem w p).move (e.adv t) (fun j => (c j).1) i
        (((p.toAlgorithm w).compute s view).2.2) := by
    rw [hf]
    exact Common.step_active_position (graphAgentSystem w p) (p.toAlgorithm w)
      (e.sched t) (e.adv t) c ha
  by_cases hs : s.val < word.length
  · constructor
    · rw [hstate]
      simp [p, GraphAgentProgram.toAlgorithm, wordProgram, hs]
      dsimp [s, c] at hs ⊢
      omega
    · rw [hposition]
      change _ = if h : s.val < word.length then _ else _
      simp only [hs, ↓reduceDIte]
      let a := word.get ⟨s.val, hs⟩
      have hout : (((p.toAlgorithm w).compute s view).2.2) =
          (if a.val < w.G.degree (c i).1.1 then
            if hD : a.val < w.D then AgentAct.leave ⟨a.val, hD⟩ else .stay
          else .stay) := by
        simp only [p, GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed,
          wordProgram, hs, ↓reduceDIte]
        rfl
      rw [hout]
      change _ = portAction w.G (c i).1.1 a
      dsimp only [graphAgentSystem, labelledAgentSystem]
      by_cases hv : a.val < w.G.degree (c i).1.1
      · have hD : a.val < w.D := lt_of_lt_of_le hv (w.G.degree_le _)
        simp [hv, hD, portAction]
      · simp [hv, portAction]
  · constructor
    · rw [hstate]
      simp [p, GraphAgentProgram.toAlgorithm, wordProgram, hs]
      dsimp [s, c] at hs hsbound ⊢
      omega
    · rw [hposition]
      change _ = if h : s.val < word.length then _ else _
      simp [p, view, GraphAgentProgram.toAlgorithm, wordProgram, hs,
        graphAgentSystem, labelledAgentSystem]
      rfl

/-- Actual rounds follow the word, with the number of activations as their clock. -/
theorem word_run_rank (w : GraphAgentInstance) (word : List (Fin N))
    (e : Common.RelaxedExecution (graphAgentSystem w (wordProgram word))
      ((wordProgram word).toAlgorithm w))
    (h : (wordProgram word).agents = w.team)
    (h0 : e.conf 0 = parts_known_n.initialConf w (wordProgram word) h)
    (i : Fin (wordProgram word).agents) (hf : ∀ t, e.FollowsStep t i) (t : ℕ) :
    (e.conf t i).2.val = min (activationCount i e.sched t) word.length ∧
    (e.conf t i).1.1 = wordNode w word (w.start (Fin.cast h i))
      (activationCount i e.sched t) := by
  induction t with
  | zero =>
      rw [h0]
      change 0 = min 0 word.length ∧ w.start (Fin.cast h i) = w.start (Fin.cast h i)
      simp
  | succ t ih =>
      by_cases ha : i ∈ e.sched t
      · have hstep := word_active_step w word e t i (hf t) ha
        constructor
        · rw [hstep.1, ih.1]
          simp only [activationCount_succ, ha, ↓reduceIte]
          omega
        · rw [hstep.2]
          by_cases hk : activationCount i e.sched t < word.length
          · have hs : (e.conf t i).2.val < word.length := by rw [ih.1]; omega
            simp only [hs, ↓reduceDIte]
            have hi : (e.conf t i).2.val = activationCount i e.sched t := by rw [ih.1]; omega
            rw [ih.2]
            simp only [activationCount_succ, ha, ↓reduceIte]
            unfold wordNode
            rw [UniversalCoverWord.eval_take_succ _ _ _ _ hk]
            congr 2
            exact Fin.ext hi
          · have hc : word.length ≤ activationCount i e.sched t := by omega
            have hs : ¬ (e.conf t i).2.val < word.length := by rw [ih.1]; omega
            simp only [hs, ↓reduceDIte]
            rw [ih.2]
            simp only [activationCount_succ, ha, ↓reduceIte]
            simp [wordNode, List.take_of_length_le hc,
              List.take_of_length_le (by omega : word.length ≤ activationCount i e.sched t + 1)]
            rfl
      · have hsame := Common.RelaxedExecution.inactive_unchanged (hf t) ha
        rw [hsame]
        simpa [activationCount_succ, ha] using ih

/-- Coverage of the finite word gives terminating exploration for every fair run. -/
theorem word_run_explores_stop (w : GraphAgentInstance) (word : List (Fin N))
    (e : Common.RelaxedExecution (graphAgentSystem w (wordProgram word))
      ((wordProgram word).toAlgorithm w))
    (h : (wordProgram word).agents = w.team)
    (h0 : e.conf 0 = parts_known_n.initialConf w (wordProgram word) h)
    (i : Fin (wordProgram word).agents) (hf : ∀ t, e.FollowsStep t i)
    (hfair : e.sched.Fair)
    (hcover : ∀ v, UniversalCoverWord.Visits (portAction w.G) word
      (w.start (Fin.cast h i)) v) : ExploreStop (fun t => (e.conf t i).1.1) := by
  obtain ⟨T, hT⟩ := fair_activationCount_unbounded i e.sched hfair word.length
  refine ⟨T, ?_, ?_⟩
  · intro v
    obtain ⟨pre, suffix, hw, hv⟩ := hcover v
    have hlen : pre.length ≤ word.length := by rw [hw, List.length_append]; omega
    obtain ⟨t, ht, hcount⟩ := activationCount_reaches i e.sched
      (T := T) (k := pre.length) (by omega)
    refine ⟨t, ht, ?_⟩
    change (e.conf t i).1.1 = v
    rw [(word_run_rank w word e h h0 i hf t).2, hcount]
    change UniversalCoverWord.eval (portAction w.G) (w.start (Fin.cast h i))
      (word.take pre.length) = v
    rw [hw, List.take_left]
    exact hv
  · intro t ht
    have hct : word.length ≤ activationCount i e.sched t :=
      le_trans hT (activationCount_mono i e.sched ht)
    change (e.conf t i).1.1 = (e.conf T i).1.1
    rw [(word_run_rank w word e h h0 i hf t).2,
      (word_run_rank w word e h h0 i hf T).2]
    simp [wordNode, List.take_of_length_le hct, List.take_of_length_le hT]
    rfl

end MobilityMatters.Survey.Exploration.FiniteWordProgram
