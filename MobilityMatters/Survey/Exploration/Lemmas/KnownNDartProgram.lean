module

public import MobilityMatters.Survey.Exploration.Lemmas.KnownNDartWord
public import MobilityMatters.Survey.Exploration.KnownCycleWitness
public import MobilityMatters.Survey.Exploration.Models.KnownN

@[expose] public section

/-!
# Executing a dart word in the known-bound exploration model

| Source | Lean name | Status |
|---|---|---|
| Dart walk of [Das2025Collisionfree] §2.3; graph-agent implementation | `wordAlgorithm_correct` | PROVED (CONDITIONAL: `hcover`, the coverage of the word, supplied by `KnownNDartWord.dartWord_covers`) |

By induction on rounds (`word_run_rank`), after `k` activations of the agent the pair
(position, virtual port) is `DartUXS.dartWalk (asCFGraph w) (word.take (min k word.length)) (start, 0)`:
a valid crossing stores the true reverse port (`snap.arrival`) and data 0, a turn stores the
turned port plus one (it fits in `Fin (N + 1)` since a degree is below `w.n ≤ N`), an invalid dart
stays, and the agent terminates after the word. Each epoch contains an activation
(`activationCount_of_epochs`), so `word.length + 1` epochs suffice for `CoversBy ∧ HaltsAt`.
-/

namespace MobilityMatters.Survey.Exploration.KnownNDartProgram

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollisionFreeExploration
open MobilityMatters.Survey.Exploration.KnownNDartWord
open MobilityMatters.Survey.Exploration.Models

/-- Follow the fixed word, one letter per activation. The virtual port is the entry register
when the data value is 0 (port 0 before the first move), and the data value minus one otherwise.
On a crossing (`none`) the program stores the arrival port of the port it leaves by
(`snap.arrival`, the engine's arrival ports, `Graphs/AgentsRound.lean:44-54`) in the entry
register and resets the data to 0, so after the move the virtual port is the dart's back port.
On a turn (`some offset`) it stores the turned port plus one in the data and keeps the entry.
(Coordinator ruling of 21 Nov 2026 on #596: the earlier program kept the old entry on a crossing
and was refuted on a three-node path, `ownscratch/lane2/Task596Counterexample.lean`.) -/
def wordProgram (N : ℕ) (word : List (Option ℕ)) : GraphAgentProgram where
  agents := 1
  hagents := by omega
  states := word.length + 1
  hstates := by omega
  dataStates := N + 1
  hdata := by omega
  init := ⟨0, by omega⟩
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none }
  compute := fun D s snap =>
    if hs : s.val < word.length then
      let next : Fin (word.length + 1) := ⟨s.val + 1, by omega⟩
      let port := if snap.own.mem.data.val = 0 then (snap.entry.map Fin.val).getD 0
        else snap.own.mem.data.val - 1
      if port < snap.degree then
        match word.get ⟨s.val, hs⟩ with
        | none =>
          if hD : port < D then
            (next, { snap.own with mem := { snap.own.mem with
              entry := some (snap.arrival ⟨port, hD⟩), data := 0 } }, .leave ⟨port, hD⟩)
          else (next, snap.own, .stay)
        | some offset =>
          let turned := (offset + snap.degree - port) % snap.degree
          if hN : turned < N then
            (next, { snap.own with mem := { snap.own.mem with data := ⟨turned + 1, by omega⟩ } },
              .stay)
          else (next, snap.own, .stay)
      else (next, snap.own, .stay)
    else (s, snap.own, .terminate)

/-- The exploration goal needs no output channel. -/
def wordAlgorithm (N : ℕ) (word : List (Option ℕ)) : GraphAgentAlgorithm where
  program := wordProgram N word
  output := fun _ => ⟨fun _ _ => { bfs := none, mst := none, flag := none, count := none }⟩

/-- If the known-bound model allows no communication (`parts_known_n.communication.isNone`), then `wordProgram N word` is `Silent`; this holds by `rfl` because its compute step never reads or writes messages. -/
theorem wordProgram_admissible (N : ℕ) (word : List (Option ℕ)) :
    parts_known_n.communication.isNone → (wordProgram N word).Silent := by
  intro _ D s snap
  rfl

def virtualPort {N D : ℕ} (m : GraphAgentMem (N + 1) D) : ℕ :=
  if m.mem.data.val = 0 then (m.mem.entry.map Fin.val).getD 0 else m.mem.data.val - 1

noncomputable def executionDart {N : ℕ} {word : List (Option ℕ)}
    {w : GraphAgentInstance} (e : GraphAgentExecution (wordAlgorithm N word) w)
    (t : ℕ) (i : Fin (wordAlgorithm N word).program.agents) : Fin w.n × ℕ :=
  ((e.conf t i).1.1, virtualPort (N := N) (e.conf t i).1.2)

private theorem walk_append_letter (w : GraphAgentInstance) (xs : List (Option ℕ))
    (letter : Option ℕ) (x : Fin w.n × ℕ) :
    DartUXS.dartWalk (asCFGraph w) (xs ++ [letter]) x =
      DartUXS.dartStep (asCFGraph w) letter (DartUXS.dartWalk (asCFGraph w) xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => exact ih (DartUXS.dartStep (asCFGraph w) a x)

private theorem walk_take_next (w : GraphAgentInstance) (word : List (Option ℕ))
    (k : ℕ) (hk : k < word.length) (x : Fin w.n × ℕ) :
    DartUXS.dartWalk (asCFGraph w) (word.take (k + 1)) x =
      DartUXS.dartStep (asCFGraph w) (word.get ⟨k, hk⟩)
        (DartUXS.dartWalk (asCFGraph w) (word.take k) x) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, walk_append_letter,
    List.get_eq_getElem]

open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound in
private theorem step_eq_of_compute {N : ℕ} {word : List (Option ℕ)} {w : GraphAgentInstance}
    (e : GraphAgentExecution (wordAlgorithm N word) w) (t : ℕ)
    (i : Fin (wordAlgorithm N word).program.agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t)
    (out : (wordProgram N word).stateType × (graphAgentSystem w (wordProgram N word)).Light ×
      (graphAgentSystem w (wordProgram N word)).Act)
    (hc : ((wordProgram N word).toAlgorithm w).compute (e.conf t i).2
        ((graphAgentSystem w (wordProgram N word)).look (e.adv t)
          (fun j => (e.conf t j).1) i) = out) :
    e.conf (t + 1) i =
      (((graphAgentSystem w (wordProgram N word)).move (e.adv t) (fun j => (e.conf t j).1) i
        out.2.2, out.2.1), out.1) := by
  have hstep : e.conf (t + 1) i = Common.step _ _ (e.sched t) (e.adv t) (e.conf t) i := hf
  rw [hstep, ← hc]
  exact Prod.ext (Prod.ext (Common.step_active_position _ _ _ _ _ ha)
    (Common.step_active_light _ _ _ _ _ ha)) (Common.step_active _ _ _ _ _ ha)

open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound in
private theorem word_active_step {N : ℕ} {word : List (Option ℕ)}
    {w : GraphAgentInstance} (hsize : w.n ≤ N)
    (e : GraphAgentExecution (wordAlgorithm N word) w)
    (t : ℕ) (i : Fin (wordAlgorithm N word).program.agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).2.val = min ((e.conf t i).2.val + 1) word.length ∧
      executionDart e (t + 1) i =
        (if hs : (e.conf t i).2.val < word.length then
          DartUXS.dartStep (asCFGraph w) (word.get ⟨_, hs⟩) (executionDart e t i)
        else executionDart e t i) := by
  let p := wordProgram N word
  let s := (e.conf t i).2
  let v := (e.conf t i).1.1
  let m := (e.conf t i).1.2
  let port := virtualPort (N := N) m
  let snap := (graphAgentSystem w p).look (e.adv t) (fun j => (e.conf t j).1) i
  have hport : (if snap.own.mem.data.val = 0 then (snap.entry.map Fin.val).getD 0
      else snap.own.mem.data.val - 1) = port := rfl
  have hdegree : snap.degree = w.G.degree v := rfl
  have hsbound : s.val < word.length + 1 := s.isLt
  change (e.conf (t + 1) i).2.val = min (s.val + 1) word.length ∧
    ((e.conf (t + 1) i).1.1, virtualPort (N := N) (e.conf (t + 1) i).1.2) =
      (if hs : s.val < word.length then
        DartUXS.dartStep (asCFGraph w) (word.get ⟨s.val, hs⟩) (v, port)
      else (v, port))
  have hstep : e.conf (t + 1) i =
      Common.step (graphAgentSystem w p) (p.toAlgorithm w) (e.sched t) (e.adv t)
        (e.conf t) i := hf
  by_cases hs : s.val < word.length
  · rw [dite_eq_left hs, min_eq_left (show s.val + 1 ≤ word.length by omega)]
    let next : Fin p.states := ⟨s.val + 1, by
      change s.val + 1 < word.length + 1
      omega⟩
    by_cases hp : port < w.G.degree v
    · have hx : port < (asCFGraph w).deg v := hp
      cases hletter : word.get ⟨s.val, hs⟩ with
      | none =>
          have hD := port_lt_D w v port hp
          let q : Fin w.D := ⟨port, hD⟩
          let l : p.Mem w.D := { m with mem := { m.mem with entry := some (w.G.rev v q), data := (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) } }
          have harr : ∀ h, snap.arrival ⟨port, h⟩ = w.G.rev v q := fun _ => ite_eq_left hp
          have hcompute : (p.toAlgorithm w).compute s snap = (next, l, .leave q) := by
            change (wordProgram N word).computeFixed w.D s snap = _
            simp only [GraphAgentProgram.computeFixed, wordProgram, dite_eq_left hs, hport,
              hdegree, ite_eq_left hp, hletter, dite_eq_left hD, harr]; rfl
          have hn : (asCFGraph w).nbr v port = w.G.nbr v q := asCFGraph_nbr w v port hD
          have hb : (asCFGraph w).back v port = (w.G.rev v q).val := asCFGraph_back w v port hD
          have hq : q.val < w.G.degree v := hp
          rw [step_eq_of_compute e t i hf ha _ hcompute]
          refine ⟨rfl, ?_⟩
          simp only [DartUXS.dartStep, ite_eq_left hx, hn, hb]
          apply Prod.ext
          · exact ite_eq_left hq
          · rfl
      | some offset =>
          let turned := (offset + w.G.degree v - port) % w.G.degree v
          have hcard : w.G.degree v ≤ w.n := by
            exact Nat.le_of_lt (DartUXS.deg_lt (asCFGraph w) (asCFGraph_portsOk w) v)
          have hdpos : 0 < w.G.degree v := by omega
          have hturn : turned < N :=
            lt_of_lt_of_le (Nat.mod_lt _ hdpos) (le_trans hcard hsize)
          let newData : Fin (N + 1) := ⟨turned + 1, by omega⟩
          let l : p.Mem w.D := { m with mem := { m.mem with data := newData } }
          have hcompute : (p.toAlgorithm w).compute s snap = (next, l, .stay) := by
            change (wordProgram N word).computeFixed w.D s snap = _
            simp only [GraphAgentProgram.computeFixed, wordProgram, dite_eq_left hs, hport,
              hdegree, ite_eq_left hp, hletter,
              dite_eq_left (show (offset + w.G.degree v - port) % w.G.degree v < N from hturn)]; rfl
          rw [step_eq_of_compute e t i hf ha _ hcompute]
          refine ⟨rfl, ?_⟩
          simp only [DartUXS.dartStep, ite_eq_left hx]
          change (v, virtualPort (N := N) l) = (v, turned)
          simp [virtualPort, l, newData]
    · have hcompute : (p.toAlgorithm w).compute s snap = (next, m, .stay) := by
        change (wordProgram N word).computeFixed w.D s snap = _
        simp only [GraphAgentProgram.computeFixed, wordProgram, dite_eq_left hs, hport,
          hdegree, ite_eq_right hp]; rfl
      have hx : ¬ port < (asCFGraph w).deg v := hp
      have hdart : DartUXS.dartStep (asCFGraph w) (word.get ⟨s.val, hs⟩) (v, port) =
          (v, port) := by
        cases word.get ⟨s.val, hs⟩ <;> simp [DartUXS.dartStep, hx] <;> rfl
      rw [hdart]
      rw [step_eq_of_compute e t i hf ha _ hcompute]
      exact ⟨rfl, rfl⟩
  · have hlast : s.val = word.length := by omega
    have hcompute : (p.toAlgorithm w).compute s snap = (s, m, .terminate) := by
      change (wordProgram N word).computeFixed w.D s snap = _
      simp only [GraphAgentProgram.computeFixed, wordProgram, dite_eq_right hs]; rfl
    rw [dite_eq_right hs, min_eq_right (show word.length ≤ s.val + 1 by omega)]
    rw [step_eq_of_compute e t i hf ha _ hcompute]
    exact ⟨hlast, rfl⟩

private theorem word_run_rank {N : ℕ} {word : List (Option ℕ)}
    {w : GraphAgentInstance} (hsize : w.n ≤ N)
    (e : GraphAgentExecution (wordAlgorithm N word) w)
    (h : (wordAlgorithm N word).program.agents = w.team)
    (h0 : e.conf 0 = parts_known_n.initialConf w (wordAlgorithm N word).program h)
    (i : Fin (wordAlgorithm N word).program.agents) (hf : ∀ t, e.FollowsStep t i) (t : ℕ) :
    (e.conf t i).2.val = min (KnownCycleWitness.activationCount i e.sched t) word.length ∧
      executionDart e t i = DartUXS.dartWalk (asCFGraph w)
        (word.take (e.conf t i).2.val) ((e.conf 0 i).1.1, 0) := by
  classical
  induction t with
  | zero =>
      simp [h0, Compose.Parts.initialConf, wordAlgorithm, wordProgram, executionDart,
        virtualPort, DartUXS.dartWalk]
      exact ⟨(Nat.zero_min word.length).symm, rfl⟩
  | succ t ih =>
      by_cases ha : i ∈ e.sched t
      · have hstep := word_active_step hsize e t i (hf t) ha
        constructor
        · rw [hstep.1, ih.1, KnownCycleWitness.activationCount_succ, ite_eq_left ha]
          omega
        · by_cases hk : (e.conf t i).2.val < word.length
          · have hn : (e.conf (t + 1) i).2.val = (e.conf t i).2.val + 1 :=
              hstep.1.trans (min_eq_left (by omega))
            rw [hstep.2, hn]
            simp only [hk, ↓reduceDIte]
            rw [ih.2]
            exact (walk_take_next w word _ hk _).symm
          · have hb : (e.conf t i).2.val < word.length + 1 := (e.conf t i).2.isLt
            have hn : (e.conf (t + 1) i).2.val = (e.conf t i).2.val := by
              rw [hstep.1]
              omega
            rw [hstep.2, hn, ← ih.2]
            simp only [hk, ↓reduceDIte]
      · have hsame := Common.RelaxedExecution.inactive_unchanged (hf t) ha
        simpa only [executionDart, hsame, KnownCycleWitness.activationCount_succ,
          ite_eq_right ha, Nat.add_zero] using ih

private theorem activationCount_of_epochs {A : Type*} (i : A) (σ : Schedule.RoundSchedule A)
    {j r : ℕ} (h : EpochsBy σ j r) : j ≤ KnownCycleWitness.activationCount i σ r := by
  classical
  induction j generalizing r with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      change ∃ s ≤ r, EpochsBy σ j s ∧ ∀ a, ∃ u, s ≤ u ∧ u < r ∧ a ∈ σ u at h
      obtain ⟨s, _, hs, hall⟩ := h
      obtain ⟨u, hsu, hur, hu⟩ := hall i
      have hj : j ≤ KnownCycleWitness.activationCount i σ s := by
        apply ih
        exact hs
      have hbefore := KnownCycleWitness.activationCount_mono i σ hsu
      have hafter := KnownCycleWitness.activationCount_mono i σ (show u + 1 ≤ r by omega)
      have hstep : KnownCycleWitness.activationCount i σ (u + 1) =
          KnownCycleWitness.activationCount i σ u + 1 := by
        simp only [KnownCycleWitness.activationCount_succ, ite_eq_left hu]
      omega

private theorem word_covers_and_halts {N : ℕ} {word : List (Option ℕ)}
    {w : GraphAgentInstance} (hsize : w.n ≤ N)
    (hcover : ∀ s v : Fin w.n, ∃ k ≤ word.length,
      (DartUXS.dartWalk (asCFGraph w) (word.take k) (s, 0)).1 = v)
    (e : GraphAgentExecution (wordAlgorithm N word) w)
    (h : (wordAlgorithm N word).program.agents = w.team)
    (h0 : e.conf 0 = parts_known_n.initialConf w (wordAlgorithm N word).program h)
    (i : Fin (wordAlgorithm N word).program.agents) (hf : ∀ t, e.FollowsStep t i)
    (T : ℕ) (hT : word.length ≤ KnownCycleWitness.activationCount i e.sched T) :
    Problems.CoversBy (fun t => (e.conf t i).1.1) T ∧
      Problems.HaltsAt (fun t => (e.conf t i).1.1) T := by
  have hpos (t : ℕ) : (e.conf t i).1.1 = (DartUXS.dartWalk (asCFGraph w)
      (word.take (min (KnownCycleWitness.activationCount i e.sched t) word.length))
      ((e.conf 0 i).1.1, 0)).1 := by
    have hr := word_run_rank hsize e h h0 i hf t
    rw [← hr.1]
    exact congrArg Prod.fst hr.2
  constructor
  · intro v
    obtain ⟨k, hk, hv⟩ := hcover (e.conf 0 i).1.1 v
    obtain ⟨t, ht, hc⟩ :=
      KnownCycleWitness.activationCount_reaches i e.sched (T := T) (le_trans hk hT)
    have hp := hpos t
    rw [hc, min_eq_left hk] at hp
    exact ⟨t, ht, hp.trans hv⟩
  · intro t ht
    have hc := le_trans hT (KnownCycleWitness.activationCount_mono i e.sched ht)
    change (e.conf t i).1.1 = (e.conf T i).1.1
    rw [hpos t, hpos T, min_eq_right hc, min_eq_right hT]

/-- Correctness of the dart-word algorithm in the known-bound model. For an instance `w` with `w.n ≤ N`, a single team agent (`w.team = 1`), `parts_known_n.instanceOk axes_known_n w`, and a word whose dart walk from every start node visits every node (`hcover`), `wordAlgorithm N word` solves the graph task (`graphTask`) on `w`, and, with the agent count matching the team, meets the epoch time bound `word.length + 1` (`EpochTimeBound`): within that many epochs the agent has covered all nodes and halted. -/
theorem wordAlgorithm_correct (N : ℕ) (word : List (Option ℕ)) (w : GraphAgentInstance)
    (hsize : w.n ≤ N) (hteam : w.team = 1) (hok : parts_known_n.instanceOk axes_known_n w)
    (hcover : ∀ s v : Fin w.n, ∃ k ≤ word.length,
      (DartUXS.dartWalk (asCFGraph w) (word.take k) (s, 0)).1 = v) :
    parts_known_n.graphTask axes_known_n (wordAlgorithm N word) w
      (fun e => parts_known_n.read (wordAlgorithm N word) w e) ∧
      ∃ h : (wordAlgorithm N word).program.agents = w.team,
        parts_known_n.EpochTimeBound axes_known_n (wordAlgorithm N word) w h (word.length + 1) := by
  have hmatch : (wordAlgorithm N word).program.agents = w.team := hteam.symm
  let i : Fin (wordAlgorithm N word).program.agents := ⟨0, Nat.zero_lt_one⟩
  -- `Parts.instanceOk` has no named accessor; this is the first part of its good-count
  -- conjunct (`Assemble/GraphAgents/Compose.lean:159`).
  have hgoodCount : 1 ≤ w.goodCount := hok.2.2.2.1.1
  have hgood : i ∈ goodTeamOf (p := (wordAlgorithm N word).program) (w := w) := by
    change i ∈ Finset.univ.filter (fun j => j.val < w.goodCount)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgoodCount⟩
  have hf (h : (wordAlgorithm N word).program.agents = w.team)
      (e : GraphAgentExecution (wordAlgorithm N word) w)
      (he : parts_known_n.execOk axes_known_n w h e) : ∀ t, e.FollowsStep t i := by
    obtain ⟨F, _, hfol, hgoodF, -⟩ := he.1
    exact fun t => hfol t i (fun hi => hgoodF i hi hgood)
  constructor
  · refine ⟨hmatch, ⟨wordProgram_admissible N word, ?_⟩, fun _ => hteam, ?_, ?_⟩
    · exact Compose.Parts.regBoundedOn_of_regBits_zero parts_known_n axes_known_n w
        (wordProgram N word) (fun _ => rfl)
    · intro hr
      change GraphAgentFamily.exploration = GraphAgentFamily.rendezvous at hr
      cases hr
    · intro h e htiming h0 he
      have hfair : e.sched.Fair := htiming
      obtain ⟨T, hT⟩ :=
        KnownCycleWitness.fair_activationCount_unbounded i e.sched hfair (word.length + 1)
      change Problems.ExploreStop (fun t => (e.conf t i).1.1)
      exact ⟨T, word_covers_and_halts hsize hcover e h h0 i (hf h e he) T (by omega)⟩
  · refine ⟨hmatch, ?_⟩
    intro e _ h0 he r hr
    have hc := activationCount_of_epochs i e.sched hr
    refine ⟨r, le_rfl, ?_⟩
    change Problems.CoversBy (fun t => (e.conf t i).1.1) r ∧
      Problems.HaltsAt (fun t => (e.conf t i).1.1) r
    exact word_covers_and_halts hsize hcover e hmatch h0 i (hf hmatch e he) r (by omega)


end MobilityMatters.Survey.Exploration.KnownNDartProgram
