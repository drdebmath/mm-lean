module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsync
public import MobilityMatters.Survey.ExplorationLuminous.GeneratedRing
public import MobilityMatters.Papers.Ooshita2022RingAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.RingThreeStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncStop

@[expose] public section

/-!
# The rows of the variant "Rings, ASYNC, terminating, φ = 1" of `exploration-luminous`, over the generated model

Since 5 Nov 2026 the generated model `model_ring_async_stop` is assembled on the paper's model
with its **ASYNC** executions and **ASYNC termination** (`Assemble/LuminousRingAsync.lean`,
`assembleStop`; `Papers/Ooshita2022RingAsyncStop.lean`): every ring `C_n` with `n ≥ 3`; robots
whose only memory is their light, which do not know `n`, see the paper's view and have no
chirality; a designated start; Look, end of Compute and Move are separate events, a robot may
move on an outdated snapshot, every robot Looks infinitely often; an execution terminates when
every node has been visited and, from some instant on, no robot is enabled **and no robot has a
pending action** (`ExploresTerminatingA`).

| obligation | status | theorem |
|---|---|---|
| `Ooshita2022Ring_ring_async_stop_0`: 4 robots, 2 colours | PROVED | `result_async_stop` (a sequential variant of Algorithm 4, `algorithm4Seq`; the paper's Algorithm 4 itself is not formalised) |
| `lb_Ooshita2022Ring_ring_async_stop_0`: at least 4 robots (uniform) | PROVED | `lb_async_stop` (one or two robots: `fewer_than_three_fail_async_stop`; three robots: Theorem 15 under SSYNC, `three_fail_async_stop`); non-vacuity witness `lb_async_stop_met` |
| `optimal_agents_ring_async_stop`: four | PROVED | `optimal_agents_async_stop` (upper half `optimal_agents_async_stop_upper`) |
| `optimal_colours_ring_async_stop`: two | open here | upper half `optimal_colours_async_stop_upper`; lower half reduced to `OneColourGap` (one colour, at least four robots; `optimal_colours_async_stop_of_gap`), which is open in this model: [Datta2013Local] covers towerless starts only |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsyncStop

open MobilityMatters.Formalization
open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Assemble.LuminousRingAsync
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.PaperRing
open MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsync

/-! ## Renaming the colours preserves ASYNC termination -/

section Transport

variable {Col Col' : Type} {G : Type} [CommRing G] [DecidableEq G] {k : ℕ}

/-- Renaming the colours preserves "solves terminating exploration" under ASYNC. -/
theorem solvesASYNC_terminating_map (e : Col ≃ Col') {A : Algo Col} {c₀ : Config G Col k}
    (h : SolvesASYNC A c₀ ExploresTerminatingA) :
    SolvesASYNC (mapAlgo e A) (mapConf e c₀) ExploresTerminatingA := by
  intro x
  obtain ⟨hv, t₀, ht⟩ := h (mapAsync e x)
  refine ⟨fun y => ?_, t₀, fun t htt => ?_⟩
  · obtain ⟨t, i, hi⟩ := hv y
    exact ⟨t, i, hi⟩
  · obtain ⟨hne, hq⟩ := ht t htt
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hc : x.conf t = mapConf e (mapConf e.symm (x.conf t)) := (mapConf_symm' e _).symm
      rw [hc, act_map, show act A (mapConf e.symm (x.conf t)) i = none from hne i]
      rfl
    · rcases hq i with h0 | hp
      · exact Or.inl h0
      · right
        have h1 := congrArg Prod.fst hp
        have h2 := congrArg Prod.snd hp
        simp only [mapAsync, mapConf] at h1 h2
        exact Prod.ext h1 (e.symm.injective h2)

end Transport

/-! ## The algorithm -/

/-- **The sequential variant of Algorithm 4**: four robots, two colours, from `WWGG`. -/
noncomputable def algorithm4SeqRing : RingAlgo where
  colours := 2
  robots := 4
  robots_pos := by norm_num
  rule := mapAlgo colourEquiv algorithm4Seq
  well := mapAlgo_wellDefined _ algorithm4Seq_wellDefined
  start := fun n => mapConf colourEquiv (q0 (0 : ZMod n))

/-- **It explores every ring `C_n`, `n ≥ 3`, and terminates, under ASYNC.** -/
theorem algorithm4SeqRing_solves_async {n : ℕ} (hn : 3 ≤ n) :
    SolvesTermAsync algorithm4SeqRing n := by
  rcases Nat.lt_or_ge n 5 with h | h
  · exact solvesASYNC_terminating_map colourEquiv (algorithm4Seq_async_small (by omega))
  · exact solvesASYNC_terminating_map colourEquiv (algorithm4Seq_async h 0)

/-! ## The obligations -/

/-- **[Ooshita2022Ring] (Theorem 16): four robots and two colours explore every ring and
terminate under ASYNC — PROVED over the generated model**, with a sequential variant of
Algorithm 4 (`algorithm4Seq`: the rules of Algorithm 3 and one start rule). -/
theorem result_async_stop :
    Claims.exploration_luminous.obligation_Ooshita2022Ring_ring_async_stop_0
      model_ring_async_stop model_ring_async_stop_assumptions :=
  ⟨algorithm4SeqRing, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨⟨6, by norm_num⟩, trivial⟩,
    fun w _ => algorithm4SeqRing_solves_async w.2⟩

/-- **Fewer than three robots fail under ASYNC**: an ASYNC solution is an FSYNC one, and one
or two robots do not explore every ring and terminate under FSYNC (`fewer_than_three_fail`:
the bounce, and Theorem 8 of [Ooshita2022Ring]).  Three robots: `three_fail_async_stop`
(Theorem 15). -/
theorem fewer_than_three_fail_async_stop (alg : RingAlgo) (hk : alg.robots < 3)
    (hall : ∀ n, 3 ≤ n → SolvesTermAsync alg n) : False :=
  GeneratedRing.fewer_than_three_fail alg hk
    (fun n hn => solvesFSYNC_term_of_solvesASYNC (hall n hn))

/-- **The class of the lower bound is met**: the variant of Algorithm 4 meets the ASYNC goal
on the ring of six nodes (and on every admitted ring).  (The witness of non-vacuity for the
lower bound, once it is proved.) -/
theorem lb_async_stop_met :
    QuestionOn.Met model_ring_async_stop (fun _ => True) :=
  ⟨algorithm4SeqRing, GeneratedRingAsync.ring6, trivial, trivial,
    algorithm4SeqRing_solves_async GeneratedRingAsync.ring6.2⟩

/-- **The upper half of the agent complexity**: four robots suffice. -/
theorem optimal_agents_async_stop_upper :
    ∃ alg : model_ring_async_stop.Algo, model_ring_async_stop.agents alg ≤ 4 ∧
      (∃ w, model_ring_async_stop.admits alg w) ∧
      ∀ w, model_ring_async_stop.admits alg w → model_ring_async_stop.Solves alg w :=
  ⟨algorithm4SeqRing, le_rfl, ⟨⟨6, by norm_num⟩, trivial⟩, fun w _ => algorithm4SeqRing_solves_async w.2⟩

/-- **The upper half of the colour complexity**: two colours suffice. -/
theorem optimal_colours_async_stop_upper :
    ∃ alg : model_ring_async_stop.Algo, model_ring_async_stop.colours alg ≤ 2 ∧
      (∃ w, model_ring_async_stop.admits alg w) ∧
      ∀ w, model_ring_async_stop.admits alg w → model_ring_async_stop.Solves alg w :=
  ⟨algorithm4SeqRing, le_rfl, ⟨⟨6, by norm_num⟩, trivial⟩, fun w _ => algorithm4SeqRing_solves_async w.2⟩

/-- **Three robots fail under ASYNC**: an ASYNC solution is an SSYNC one, and three robots (any
number of colours, any start per ring) do not explore every ring and terminate under SSYNC
(Theorem 15 of [Ooshita2022Ring], `RingThreeStop.three_robots_not_terminate`). -/
theorem three_fail_async_stop (alg : RingAlgo) (hk : alg.robots = 3)
    (hall : ∀ n, 3 ≤ n → SolvesTermAsync alg n) : False := by
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk
  subst hk
  obtain ⟨n, hn, hnot⟩ := RingThreeStop.three_robots_not_terminate A hA st
  exact hnot (solvesSSYNC_term_of_solvesASYNC (hall n (by omega)))

/-- **Fewer than four robots fail under ASYNC** (every team of at most three robots, any number
of colours). -/
theorem fewer_than_four_fail_async_stop (alg : RingAlgo) (hk : alg.robots ≤ 3)
    (hall : ∀ n, 3 ≤ n → SolvesTermAsync alg n) : False := by
  rcases Nat.lt_or_ge alg.robots 3 with h | h
  · exact fewer_than_three_fail_async_stop alg h hall
  · exact three_fail_async_stop alg (by omega) hall

/-- **[Ooshita2022Ring] (Theorem 15, with Theorem 8 and the bounce): at least four robots for
terminating exploration under ASYNC (uniform) — PROVED over the generated model**: no
algorithm with at most three robots (and any number of colours) explores every admitted ring
and terminates.  Not vacuous: `lb_async_stop_met` (four robots meet the goal). -/
theorem lb_async_stop :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_async_stop_0
      model_ring_async_stop model_ring_async_stop_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : (alg : RingAlgo).robots ≤ 3 := ha GeneratedRingAsync.ring6
  exact fewer_than_four_fail_async_stop alg hk (fun n hn => hall ⟨n, hn⟩ trivial trivial)

/-- **The agent complexity of terminating exploration under ASYNC is four — PROVED over the
generated model** (upper half: the sequential variant of Algorithm 4; lower half: Theorem 15,
Theorem 8 and the bounce). -/
theorem optimal_agents_async_stop :
    Claims.exploration_luminous.obligation_optimal_agents_ring_async_stop
      model_ring_async_stop model_ring_async_stop_assumptions := by
  refine ⟨optimal_agents_async_stop_upper, fun alg hall => ?_⟩
  by_contra hlt
  push Not at hlt
  exact fewer_than_four_fail_async_stop alg (by change (alg : RingAlgo).robots < 4 at hlt; omega)
    (fun n hn => hall ⟨n, hn⟩ trivial)

/-! ## The lower half of the colour complexity, reduced to one gap

The lower half of `optimal_colours_ring_async_stop` says that no algorithm with at most one
colour, **whatever its team** (the team is the algorithm's: `RingAlgo.robots`), explores every
ring `C_n`, `n ≥ 3`, from the start it designates on that ring and terminates under ASYNC.
Zero colours admit no configuration of a positive team, and at most three robots fail with any
number of colours (`fewer_than_four_fail_async_stop`).  What remains is **one colour with four
robots or more** (`OneColourGap`).  It is not proved here, and the literature does not settle
it in this model: [Datta2013Local] (Theorem 3.1) proves the SSYNC impossibility for protocols
that must work from **every towerless** start, while the starts here are designated and may
contain towers, and in the FSYNC analogue that difference changes the answer
(`RingStopFourOblivious.walker4Ring_solves`: four one-colour robots from a start with a tower).
See `proof/ring-async-stop-one-colour.md`. -/

/-- **The remaining gap** of the colour lower bound: no algorithm with one colour and at least
four robots explores every ring and terminates under ASYNC. -/
def OneColourGap : Prop :=
  ∀ alg : RingAlgo, alg.colours = 1 → 4 ≤ alg.robots → ¬ ∀ n, 3 ≤ n → SolvesTermAsync alg n

/-- The same gap under SSYNC, a stronger statement (an ASYNC solution is an SSYNC one). -/
def OneColourGapSSYNC : Prop :=
  ∀ alg : RingAlgo, alg.colours = 1 → 4 ≤ alg.robots →
    ¬ ∀ n, 3 ≤ n → SolvesSSYNC alg.rule (alg.start n) ExploresTerminating

theorem oneColourGap_of_ssync (h : OneColourGapSSYNC) : OneColourGap :=
  fun alg hc hk hall => h alg hc hk fun n hn => solvesSSYNC_term_of_solvesASYNC (hall n hn)

/-- **No algorithm with zero colours exists** with a positive team: its start on any ring
would give a colour in `Fin 0`. -/
theorem colours_pos (alg : RingAlgo) : 0 < alg.colours := by
  rcases Nat.eq_zero_or_pos alg.colours with h | h
  · obtain ⟨_, c⟩ := alg.start 3 ⟨0, alg.robots_pos⟩
    exact absurd c.2 (by omega)
  · exact h

/-- **The lower half of the colour complexity, given the gap**: an algorithm that explores
every ring and terminates under ASYNC has at least two colours, provided `OneColourGap`. -/
theorem lb_colours_async_stop_of_gap (H : OneColourGap) (alg : RingAlgo)
    (hall : ∀ n, 3 ≤ n → SolvesTermAsync alg n) : 2 ≤ alg.colours := by
  by_contra hlt
  have hc : alg.colours = 1 := by have := colours_pos alg; omega
  rcases Nat.lt_or_ge alg.robots 4 with hk | hk
  · exact fewer_than_four_fail_async_stop alg (by omega) hall
  · exact H alg hc hk hall

/-- **The colour complexity of terminating exploration under ASYNC is two, conditionally on
`OneColourGap`** (upper half: the sequential variant of Algorithm 4; lower half: zero colours
are impossible, at most three robots fail, and the gap). -/
theorem optimal_colours_async_stop_of_gap (H : OneColourGap) :
    Claims.exploration_luminous.obligation_optimal_colours_ring_async_stop
      model_ring_async_stop model_ring_async_stop_assumptions :=
  ⟨optimal_colours_async_stop_upper, fun alg hall =>
    lb_colours_async_stop_of_gap H alg (fun n hn => hall ⟨n, hn⟩ trivial)⟩

#print axioms result_async_stop
#print axioms three_fail_async_stop
#print axioms lb_async_stop
#print axioms optimal_agents_async_stop
#print axioms fewer_than_three_fail_async_stop
#print axioms lb_async_stop_met
#print axioms optimal_agents_async_stop_upper
#print axioms optimal_colours_async_stop_upper
#print axioms optimal_colours_async_stop_of_gap
#print axioms lb_colours_async_stop_of_gap
#print axioms oneColourGap_of_ssync

end MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsyncStop
