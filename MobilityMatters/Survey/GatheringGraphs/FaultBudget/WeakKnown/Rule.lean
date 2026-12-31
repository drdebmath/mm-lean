module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Count

@[expose] public section

/-!
# Weak Byzantine gathering: the rule of the replacement algorithm (hub task #7076)

Part P1 of #7072, whose target is `dieudonne36StrictTime` of
`Survey/GatheringGraphs/FaultBudgetRows.lean`. The rule has parameters, so that the algorithm for unknown
size (#7075) can use it too.

**The algorithm is ours, not the source's.** [Dieudonne2014Mischief], Theorem 3.6 (p. 1:10), states
that good agents that know `n` gather and stop together in at most `4 n^4 P(n, |λ|)` rounds. Its
printed proof rests on Lemma 3.4 (p. 1:9), which is false
(`FaultBudget/BlacklistCounterexample.lean`, #7079). The theorem is not refuted. This file defines
another algorithm for the same statement; the printed algorithm is NOT FORMALISED. The model is that
of the source (p. 1:3); the length of a label is that of its binary representation (p. 1:7).

**The parameters** (`Par`). `N` is a bound on the number `n` of nodes, `D` a bound on the difference of
the clocks of two nonfaulty agents, `U` the port list of EXPLO, `X` its length, `T` the own clock at
which the schedule starts, `s₀` its first stage, and `E` the number of idle rounds after the last window
of a phase. Known size (#7072) is `known n`: `N = n`, `D = X`, `E = 0`, `T = 0`, `s₀ = 1`.

**The rule.** `L = N (D + 1) + D + 3 (X + 1) + 5` is the length of a slot, `(n + 4)(X + 1) + 4` for `known n`.
* Start. In slot `0` an agent walks EXPLO and goes back. No label matches in it (label `0` too).
* Ends of slots. An agent ends slot `i - 1` in the first round in which it is at its base and the clocks
  claimed at its node have a gap: some `θ` with `P.due i ≤ θ ≤` own clock and no claim in `[θ - D, θ)`.
  Here `P.due i = T + i L + E ·` (number of tails before).
* Phases `(s, q, r)`, with `s = s₀, s₀ + 1, …`, `1 ≤ q ≤ 2sN` and `r < 2sN` (nothing matches if
  `r ≥ q`). A label matches if its binary length is at most `s` and it is `r` modulo `q`. A phase has
  `K = 1 + G + N (G + 1)` windows, `G = 4N + 2`; a window has a slot for each bit `j < s` and each value
  of it.
* Hosts. An agent whose label matches is its own host. An agent with host `h` waits at its base in
  the slots whose value is the bit `j` of `h`; in the others it walks EXPLO and returns. It checks
  in every round that `h` is present, and drops it otherwise.
* Choice. An agent without a host explores in every slot, notes the first label on offer, goes back
  to the node where it saw it, and takes it as its host. On offer are the labels that match, wait in
  this slot and were not dropped in this phase within the last `C = 2N` windows.
* Decision. `last` is the last window in which the agent had no host, took or dropped one, or saw
  another matching label. At the end of the last window of a phase the decision `agree` is true iff the
  numbers `K - 1 - last` claimed at the node have a gap with distance `G` and threshold `G`.
* Tail. Then the agent counts `E` rounds and begins the next phase. A program that plays the rule
  (`Plays`) may use these rounds: in them the rule changes only the clock and the counter. The round of
  the decision and the round in which the next phase begins are extra, also for `E = 0`; `Par.slot_fits`
  has room for them.
* Stop and freeze are not in the rule. For known size they are in the wrapper `capped`: an agent declares
  when its decision is true, and freezes at that moment or at its `horizon`.

**Choices of detail** (rulings of 25 Dec 2026 on #7076).
* (a) The count of `N - 2` labels in L3 uses that the labels are distinct and the team has at most
  `N` agents: the fields `labels` and `team` of `Setting` (the second from `weak_start_injective`).
* (b) A label already held in the first of the `2N - 1` windows counts as one interval.
* (c) If several labels are on offer in one round, the agent notes the smallest (`note`).
* (d) An agent that drops its host in the middle of a walk goes on with the walk, as simulated: it may
  note a label in the rest of the same walk, and then takes it in the same slot. The label that it
  dropped is not on offer (cooldown). An agent that drops its host on the way back or at its base takes
  no label before the next slot.
* (e) For known size an agent freezes when its clock reaches one slot after the end of stage
  `max 1 |own label|` (`horizon`). By L2 and L4 the good agents have stopped before. **This freeze was not
  simulated**; `lt_horizon` proves only the arithmetic behind it.

**Simulations** (evidence for `SafetyStatement`, NOT proofs). In the first version of the rule an agent
without a host took the label that it had dropped least recently. On the triangle with EXPLO = port
`0` twice, good agents `4` at node `0` and `8` at node `1`, and one Byzantine agent `2` at node `2`
with true clocks and legal moves, agent `4` stops alone in round 324025: in every window agent `8`
takes label `2` in slot `(0, 0)`, drops it in slot `(1, 1)`, and takes it again in slot `(2, 0)`, in
which `4` explores too. With the cooldown the same run ends in a common stop.
* `N = n`, `D = X`, `E = 0`: rings, cliques and random graphs with 3 to 5 nodes, stages up to 3, false
  clocks and window numbers, hosts that leave. No bad stop in 5663 runs, and none in 1426 further runs
  with the tie rule (c). Only about 60 % of the runs check the host in every round, as `look` does (840
  of the 1426); the others check it only while the agent waits. Most runs use shortened phases (fewer than
  `K` windows, at least `G + 2`) and a selection of the phases.
* `N = n + 1` or `n + 2`, `X < D ≤ 3X + 3`, `1 ≤ E ≤ 60`, starts up to `D` rounds apart, the rule as
  below (host checked in every round, the tail with its two extra rounds, tie rule (c)), the same graphs,
  stages and Byzantine behaviour: 3094 runs of up to four shortened phases, no violation of L3 and no split
  decision; 1470 of them reach a common decision. The same campaign finds 8 violations in 976 runs of
  the first version. The tail was idle in these runs.
  `rule` and the simulated rule agree on 1500 random single steps.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| the algorithm (ours) | `Par`, `St`, `rule`, `capped`, `known`, `prog` | DEFINED |
| admissible program | `prog_admissible` | PROVED |
| A1, equal decisions (ours) | `Gap.transfer`, `hasGap_congr`, `starts_congr`, `stops_congr` | PROVED; same multiset at the node; `starts_congr`: same slot, clocks at most `D` apart; `stops_congr`: quiet windows at most `G` apart |
| A2, a gap exists (ours) | `Gap.exists`, `starts_of_le`, `stops_of_last_zero` | PROVED; fewer than `N` others at the node; own clock late enough, or `last = 0` |
| clock and freezing | `rule_clock`, `rule_idle_stay`, `capped_eq`, `capped_frozen`, `capped_clock_le` | PROVED; `capped_eq`: no true decision, clock below the cap |
| the schedule | `coord_slotOf`, `Par.coord_slotOf`, `stageOf_eq`, `not_matches_slot_zero`, `Par.slot_fits`, `Par.due_succ` | PROVED; `coord_slotOf`: `N ≥ 1`, coordinates in range |
| clocks of slots and phases of stage `s₀` | `Par.due_stage`, `Par.start_phase` | PROVED; `N ≥ 1`, `s₀ ≥ 1`, slot or phase of stage `s₀` |
| A3 (ours) | `exists_not_dvd` | PROVED; `0 < N < centralBinom m` |
| L1, isolation (ours) | `exists_isolating`, `exists_isolating_phase`, `Par.exists_isolating` | PROVED; `s ≥ 1`, label of length at most `s`, distinct labels, at most `N` agents |
| a separating bit (ours) | `exists_bit_ne` | PROVED; two different labels of length at most `s` |
| L5, length, known size (for the time of D14 Thm 3.6, p. 1:10) | `lt_horizon`, `horizonLen_le`, `timeP_poly`, `horizon_le_time` | PROVED; `horizon_le_time`: `n ≥ 1`, `g ≤ l` |
| one round of an agent that plays the rule | `Setting.st_succ`, `Setting.pos_succ` | PROVED; nonfaulty, `Live`; `pos_succ`: not in a tail |
| the runs of #7072 are in the setting | `known_plays`, `KnownRun.setting`, `KnownRun.close` | `known_plays` PROVED; the other two PROVED (CONDITIONAL: `WakeStatement`) |
| P2, one agent (#7077) | `ClockStatement`, `BaseStatement`, `TripStatement`; known size: `WakeStatement`, `RegisterStatement` | stated here, PROVED in `Agent.lean` |
| P3, lockstep and L3 (#7078) | `CommonStartStatement`, `KeepStatement`, `SafetyStatement` | stated here for `n ≤ N` and starts at most `D` apart (`Close`), PROVED in `Safety.lean` |
| from L3 to the common decision | `safety_applies`, `quiet_le_of_last_le` | PROVED; arithmetic only |
| D14 Thm 3.6, p. 1:10 | none here | PROVED in `FaultBudget/WeakKnown.lean` |

D14 = [Dieudonne2014Mischief].
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

/-! ## A. The gap rule (A1, A2) -/

/-- `θ` separates the claims: `T ≤ θ ≤ c`, and no claim lies in `[θ - D, θ)`. -/
def Gap (D T : ℕ) (cl : Finset ℕ) (c θ : ℕ) : Prop :=
  T ≤ θ ∧ θ ≤ c ∧ ∀ x ∈ cl, θ ≤ x ∨ x + D < θ

/-- Some `θ` separates the claims. Written over an interval, so that the rule can decide it. -/
def HasGap (D T : ℕ) (cl : Finset ℕ) (c : ℕ) : Prop :=
  ∃ θ ∈ Finset.Icc T c, ∀ x ∈ cl, θ ≤ x ∨ x + D < θ

instance (D T : ℕ) (cl : Finset ℕ) (c : ℕ) : Decidable (HasGap D T cl c) := by
  unfold HasGap; infer_instance

theorem hasGap_iff {D T : ℕ} {cl : Finset ℕ} {c : ℕ} : HasGap D T cl c ↔ ∃ θ, Gap D T cl c θ := by
  simp only [HasGap, Gap, Finset.mem_Icc, and_assoc]

/-- **A1**: two agents whose own claims differ by at most `D` have the same witnesses. -/
theorem Gap.transfer {D T : ℕ} {cl : Finset ℕ} {c c' θ : ℕ} (hc' : c' ∈ cl) (h1 : c ≤ c' + D)
    (h : Gap D T cl c θ) : Gap D T cl c' θ := by
  obtain ⟨a, b, d⟩ := h
  exact ⟨a, by rcases d c' hc' with h | h <;> omega, d⟩

/-- **A1 for the decision**: on one set of claims, two agents whose own claims are in the set and
differ by at most `D` decide alike. -/
theorem hasGap_congr {D T : ℕ} {cl : Finset ℕ} {c c' : ℕ} (hc : c ∈ cl) (hc' : c' ∈ cl)
    (h1 : c ≤ c' + D) (h2 : c' ≤ c + D) : HasGap D T cl c ↔ HasGap D T cl c' := by
  rw [hasGap_iff, hasGap_iff]
  exact ⟨fun ⟨θ, h⟩ => ⟨θ, h.transfer hc' h1⟩, fun ⟨θ, h⟩ => ⟨θ, h.transfer hc h2⟩⟩

/-- **A2**: a witness exists as soon as `c ≥ T + card * (D + 1)`. -/
theorem Gap.exists {D T : ℕ} {cl : Finset ℕ} {c : ℕ} (h : T + cl.card * (D + 1) ≤ c) :
    ∃ θ, Gap D T cl c θ := by
  by_contra hn
  have H : ∀ k ∈ Finset.range (cl.card + 1), ∃ x ∈ cl, x < T + k * (D + 1) ∧
      T + k * (D + 1) ≤ x + D := by
    intro k hk
    by_contra hx
    refine hn ⟨T + k * (D + 1), Nat.le_add_right _ _, ?_, fun x hxc => ?_⟩
    · have := Nat.mul_le_mul_right (D + 1) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)); omega
    · by_contra h'; exact hx ⟨x, hxc, by omega, by omega⟩
  choose! f hf hf1 hf2 using H
  obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : cl.card < (Finset.range (cl.card + 1)).card) hf
  have a1 := hf1 a ha; have a2 := hf2 a ha; have b1 := hf1 b hb; have b2 := hf2 b hb
  rw [he] at a1 a2
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := Nat.mul_le_mul_right (D + 1) (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (D + 1) (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at this; omega

/-- A2 for the decision, with at most `n` claims. -/
theorem hasGap_of_le {D T n : ℕ} {cl : Finset ℕ} {c : ℕ} (hn : cl.card ≤ n)
    (h : T + n * (D + 1) ≤ c) : HasGap D T cl c :=
  hasGap_iff.2 (Gap.exists ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) T).trans h))

/-! ## B. The constants and the schedule -/

/-- the cooldown `C = 2N`: windows that must pass before a dropped label may be taken again -/
def cool (N : ℕ) : ℕ := 2 * N

/-- the distance and threshold `G = 4N + 2` of the stop decision -/
def gapG (N : ℕ) : ℕ := 4 * N + 2

/-- the number `K = 1 + G + N (G + 1)` of windows of a phase -/
def windows (N : ℕ) : ℕ := 1 + gapG N + N * (gapG N + 1)

/-- the length of a slot, for the size bound `N`, clocks of nonfaulty agents at most `D` apart, and an
EXPLO of length `X`: room for the start delay `N (D + 1)`, the trip and the difference `D` of two
clocks (`slot_fits`). For `D = X` it is `(N + 4)(X + 1) + 4` (`slotLen_self`). -/
def slotLen (N D X : ℕ) : ℕ := N * (D + 1) + D + 3 * (X + 1) + 5

/-- the number of slots of stage `s`: `(2sN)²` pairs `(q, r)`, `K` windows, `2s` pairs `(j, β)` -/
def stageLen (N s : ℕ) : ℕ := (2 * s * N) ^ 2 * (2 * s * windows N)

/-- the first slot of stage `s`; slot `0` is the wake-up slot, so stage `1` starts at slot `1` -/
def stageStart (N s : ℕ) : ℕ := 1 + ∑ t ∈ Finset.range s, stageLen N t

/-- the coordinates of a slot: stage `s`, modulus `q`, residue `r`, window (from `0`), bit `j`, the
value `side` of the bit whose hosts wait, and whether the slot is the first one of its phase -/
structure Coord where
  /-- the stage -/
  s : ℕ
  /-- the modulus -/
  q : ℕ
  /-- the residue -/
  r : ℕ
  /-- the window, counted from `0` -/
  win : ℕ
  /-- the number of the bit -/
  j : ℕ
  /-- the value of the bit for which an agent waits -/
  side : Bool
  /-- the first slot of a phase -/
  first : Bool

/-- the stage of slot `i`; it is `0` for the wake-up slot `0` only -/
def stageOf (N i : ℕ) : ℕ := Nat.findGreatest (fun s => stageStart N s ≤ i) i

/-- **The coordinates of slot `i`**, by division with remainder inside the stage. -/
def coord (N i : ℕ) : Coord :=
  let s := stageOf N i
  let off := i - stageStart N s
  { s := s
    q := off / (2 * s) / windows N / (2 * s * N) + 1
    r := off / (2 * s) / windows N % (2 * s * N)
    win := off / (2 * s) % windows N
    j := off % (2 * s) / 2
    side := decide (off % (2 * s) % 2 = 1)
    first := decide (1 ≤ s ∧ off % (2 * s * windows N) = 0) }

/-- the slot with given coordinates -/
def slotOf (N s q r win j : ℕ) (side : Bool) : ℕ :=
  stageStart N s + ((((q - 1) * (2 * s * N) + r) * windows N + win) * (2 * s) + (2 * j + side.toNat))

/-- **The labels of a phase**: `x` matches in stage `s ≥ 1` if its binary length is at most `s` and
`x % q = r`. The guard `1 ≤ s` is there for label `0`: its length is `0`, so without the guard it would
match in the wake-up slot. From stage `1` on label `0` needs no special treatment. -/
def Coord.Matches (c : Coord) (x : ℕ) : Prop := 1 ≤ c.s ∧ Nat.size x ≤ c.s ∧ x % c.q = c.r

instance (c : Coord) (x : ℕ) : Decidable (c.Matches x) := by unfold Coord.Matches; infer_instance

/-- does an agent with this host wait in the slot? Without a host it explores. -/
def Coord.waits (c : Coord) : Option ℕ → Bool
  | none => false
  | some h => h.testBit c.j == c.side

/-- **The parameters of the rule.** -/
structure Par where
  /-- `N`, a bound on the number of nodes -/
  N : ℕ
  /-- `D`, a bound on the difference of the clocks of two nonfaulty agents -/
  D : ℕ
  /-- `E`, the number of idle rounds after the last window of a phase, its tail -/
  E : ℕ
  /-- `T`, the own clock at which the schedule starts, with the EXPLO of slot `0` -/
  T : ℕ
  /-- the first stage of the schedule -/
  s₀ : ℕ
  /-- the port list of EXPLO -/
  U : List ℕ

namespace Par

/-- the length of EXPLO -/
def X (P : Par) : ℕ := P.U.length

/-- the length of a slot -/
def L (P : Par) : ℕ := slotLen P.N P.D P.X

/-- the coordinates of slot `i`: slot `0` is the EXPLO at the start, slot `1` the first one of stage
`s₀` -/
def coord (P : Par) (i : ℕ) : Coord :=
  WeakKnown.coord P.N (if i = 0 then 0 else stageStart P.N P.s₀ + (i - 1))

/-- slot `i` begins a phase that follows another phase, so a tail comes before it -/
def Tailed (P : Par) (i : ℕ) : Prop := 2 ≤ i ∧ (P.coord i).first = true

instance (P : Par) : DecidablePred P.Tailed := fun i => by unfold Tailed; infer_instance

/-- the own clock from which slot `i - 1` may end: slot `i` begins, or the tail before it -/
def due (P : Par) (i : ℕ) : ℕ := P.T + i * P.L + P.E * Nat.count P.Tailed i

/-- the own clock from which slot `i` may begin -/
def start (P : Par) (i : ℕ) : ℕ := P.due i + if P.Tailed i then P.E else 0

end Par

/-- the clock value at which an agent whose label has binary length `b` freezes in the algorithm for
known size: one slot after the end of stage `max 1 b` -/
def horizonLen (n X b : ℕ) : ℕ := (stageStart n (max 1 b + 1) + 1) * slotLen n X X

/-- the clock value at which an agent with label `l` freezes -/
def horizon (n X l : ℕ) : ℕ := horizonLen n X (Nat.size l)

/-! ## C. The state and the rule -/

/-- what the agent does inside a slot: it is at its base, it has made `k` steps of EXPLO, or it goes
back by the stored ports, or `k` rounds of the tail of a phase are over -/
inductive Mode
  /-- at the base, until the next slot starts -/
  | idle
  /-- `k` steps of EXPLO are done -/
  | walk (k : ℕ)
  /-- on the way back -/
  | back
  /-- the phase is over and decided, `k` rounds of its tail are over -/
  | tail (k : ℕ)
  deriving DecidableEq

namespace Mode

/-- a code of a mode -/
def code : Mode → ℕ ⊕ ℕ ⊕ Bool
  | walk k => .inl k
  | tail k => .inr (.inl k)
  | idle => .inr (.inr false)
  | back => .inr (.inr true)

/-- the mode of a code -/
def decode : ℕ ⊕ ℕ ⊕ Bool → Mode
  | .inl k => walk k
  | .inr (.inl k) => tail k
  | .inr (.inr false) => idle
  | .inr (.inr true) => back

theorem decode_code : ∀ m : Mode, decode (code m) = m
  | idle => rfl
  | back => rfl
  | walk _ => rfl
  | tail _ => rfl

instance : Encodable Mode := Encodable.ofLeftInverse code decode decode_code

end Mode

/-- **The state of an agent.** -/
structure St where
  /-- the own clock: the number of active rounds since the wake-up -/
  clock : ℕ
  /-- the number of the present slot -/
  slot : ℕ
  /-- what the agent does in the slot -/
  mode : Mode
  /-- the label of the host -/
  host : Option ℕ
  /-- the last window of the phase in which the agent had no host, took or dropped one, or saw a
  matching label other than its host (the `w` of the contract) -/
  last : ℕ
  /-- the labels dropped in this phase, each with the window of its last drop -/
  drops : List (ℕ × ℕ)
  /-- the label noted in this slot, with the number of steps from the base to the node it was seen on -/
  cand : Option (ℕ × ℕ)
  /-- the ports of the way back, the next one first -/
  stack : List ℕ
  /-- the stop decision at the end of the present phase; a wrapper of the rule acts on it -/
  agree : Bool
  deriving DecidableEq

namespace St

/-- a state as a tuple -/
def toTuple (s : St) :
    ℕ × ℕ × Mode × Option ℕ × ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ) × List ℕ × Bool :=
  (s.clock, s.slot, s.mode, s.host, s.last, s.drops, s.cand, s.stack, s.agree)

/-- the state of a tuple -/
def ofTuple :
    ℕ × ℕ × Mode × Option ℕ × ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ) × List ℕ × Bool → St
  | (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩

instance : Encodable St := Encodable.ofLeftInverse toTuple ofTuple fun _ => rfl

/-- **The state of a dormant agent**: clock `0`, and slot `0` starts with EXPLO. -/
def init : St := ⟨0, 0, .walk 0, none, 0, [], none, [], false⟩

/-- the state in which an agent starts the schedule at own clock `T` -/
def start (T : ℕ) : St := { init with clock := T }

instance : Infinite St :=
  Infinite.of_injective (fun c : ℕ => { init with clock := c }) fun _ _ h => congrArg St.clock h

instance : Denumerable St := Denumerable.ofEncodableOfInfinite St

end St

/-- the labels shown by the other agents at the node -/
def labelsOf {S : Type} (o : Multiset (Option ℕ × S)) : Finset ℕ := (o.filterMap Prod.fst).toFinset

/-- the clocks claimed at the node, the own one included -/
def clocksOf (s : St) (o : Multiset (Option ℕ × St)) : Finset ℕ :=
  ((s ::ₘ o.map Prod.snd).map St.clock).toFinset

/-- the number of quiet windows at the end of a phase: the windows after `last` -/
def quiet (N : ℕ) (s : St) : ℕ := windows N - 1 - s.last

/-- the numbers of quiet windows claimed at the node, the own one included -/
def quietsOf (N : ℕ) (s : St) (o : Multiset (Option ℕ × St)) : Finset ℕ :=
  ((s ::ₘ o.map Prod.snd).map (quiet N)).toFinset

/-- **R1, the cooldown**: a label may be taken in window `v` if it was not dropped in this phase, or
if more than `C = 2N` windows have passed since its last drop. -/
def Free (N : ℕ) (drops : List (ℕ × ℕ)) (v x : ℕ) : Prop :=
  ∀ p ∈ drops, p.1 = x → p.2 + cool N < v

instance (n : ℕ) (drops : List (ℕ × ℕ)) (v x : ℕ) : Decidable (Free n drops v x) := by
  unfold Free; infer_instance

/-- the labels on offer to an agent without a host: they match, they wait in this slot, they are free -/
def offer (N : ℕ) (c : Coord) (drops : List (ℕ × ℕ)) (L : Finset ℕ) : Finset ℕ :=
  L.filter fun x => c.Matches x ∧ c.waits (some x) = true ∧ Free N drops c.win x

/-- **What every round does first** (R3, R4): the clock ticks; an agent without a host sets `last` to
the present window; a host that is absent is dropped and its window stored, in every round and not
only while the agent waits; a matching label other than the host sets `last`. -/
def look (l : ℕ) (c : Coord) (L : Finset ℕ) (s : St) : St :=
  match s.host with
  | none => { s with clock := s.clock + 1, last := c.win }
  | some h =>
    if h ≠ l ∧ h ∉ L then
      { s with
        clock := s.clock + 1
        host := none
        last := c.win
        drops := (h, c.win) :: s.drops.filter fun p => p.1 ≠ h }
    else if ∃ x ∈ L, x ≠ h ∧ c.Matches x then { s with clock := s.clock + 1, last := c.win }
    else { s with clock := s.clock + 1 }

/-- an agent without a host notes the first label on offer in the slot; if several are on offer in one
round, the smallest -/
def note (N : ℕ) (c : Coord) (L : Finset ℕ) (s : St) : St :=
  if h : s.host = none ∧ s.cand = none ∧ (offer N c s.drops L).Nonempty then
    { s with cand := some ((offer N c s.drops L).min' h.2.2, s.stack.length) }
  else s

/-- the start of slot `s.slot + 1`, with coordinates `c`; a new phase clears the host, the drops
and the decision, and an agent whose own label matches is its own host -/
def enter (l : ℕ) (c : Coord) (s : St) : St :=
  let host := if c.first then (if c.Matches l then some l else none) else s.host
  { s with
    slot := s.slot + 1
    mode := if c.waits host then .idle else .walk 0
    host := host
    last := if c.first then 0 else s.last
    drops := if c.first then [] else s.drops
    cand := none
    stack := []
    agree := if c.first then false else s.agree }

/-- the end of a trip: the agent takes the label that it noted, if any -/
def settle (c : Coord) (s : St) : St :=
  match s.cand with
  | none => { s with mode := .idle, stack := [] }
  | some x => { s with mode := .idle, host := some x.1, last := c.win, cand := none, stack := [] }

/-- the number of stored ports at which the way back ends: `0` is the base -/
def target (s : St) : ℕ := (s.cand.map Prod.snd).getD 0

/-- the end condition of the present slot -/
def Starts (P : Par) (s : St) (o : Multiset (Option ℕ × St)) : Prop :=
  HasGap P.D (P.due (s.slot + 1)) (clocksOf s o) s.clock

/-- the stop condition, read at the end of the last window of a phase -/
def Stops (N : ℕ) (s : St) (o : Multiset (Option ℕ × St)) : Prop :=
  HasGap (gapG N) (gapG N) (quietsOf N s o) (quiet N s)

instance (P : Par) (s : St) (o : Multiset (Option ℕ × St)) : Decidable (Starts P s o) := by
  unfold Starts; infer_instance

instance (N : ℕ) (s : St) (o : Multiset (Option ℕ × St)) : Decidable (Stops N s o) := by
  unfold Stops; infer_instance

/-- **The rule** with parameters `P`: a function of the label, the local view and the own state. It
neither stops nor freezes: at the end of the last window of a phase it stores the stop decision in
`agree`, waits the `E` rounds of the tail, in which only the clock and the counter of the tail change,
and begins the next phase. What a true decision means is left to the program that plays the rule. -/
def rule (P : Par) : GroupRule St := fun l D d arr o s =>
  let c := P.coord s.slot
  let L := labelsOf o
  let s₁ := look l c L s
  match s.mode with
  | .idle =>
    if Starts P s o then
      if P.Tailed (s.slot + 1) then
        ({ s₁ with mode := .tail 0, agree := decide (Stops P.N s o) }, .stay)
      else (enter l (P.coord (s.slot + 1)) s₁, .stay)
    else (s₁, .stay)
  | .walk k =>
    let s₂ := note P.N c L s₁
    if hk : k < P.U.length then
      ({ s₂ with
          mode := .walk (k + 1)
          stack := pushOf d arr (portAct D d P.U[k]) :: s₂.stack }, portAct D d P.U[k])
    else ({ s₂ with mode := .back }, .stay)
  | .back =>
    if target s₁ < s₁.stack.length then
      ({ s₁ with stack := s₁.stack.tail }, popAct D (s₁.stack.headD 0))
    else (settle c s₁, .stay)
  | .tail k =>
    if k < P.E then ({ s with clock := s.clock + 1, mode := .tail (k + 1) }, .stay)
    else (enter l (P.coord (s.slot + 1)) { s with clock := s.clock + 1 }, .stay)

/-- **The freeze, outside the rule**: the rule until the stop decision is true or the clock reaches the
cap `h l` of the own label `l`; from then on nothing changes. -/
def capped (P : Par) (h : ℕ → ℕ) : GroupRule St := fun l D d arr o s =>
  if s.agree = true ∨ h l ≤ s.clock then (s, .stay) else rule P l D d arr o s

/-! ## D. First facts about the rule -/

section facts
variable {P : Par} {h : ℕ → ℕ} {l D d : ℕ} {arr : Fin D → Fin D}
  {o : Multiset (Option ℕ × St)} {s : St}

theorem look_clock (c : Coord) (L : Finset ℕ) : (look l c L s).clock = s.clock + 1 := by
  unfold look; split <;> (try split_ifs) <;> rfl

theorem note_clock (N : ℕ) (c : Coord) (L : Finset ℕ) : (note N c L s).clock = s.clock := by
  unfold note; split_ifs <;> rfl

theorem settle_clock (c : Coord) : (settle c s).clock = s.clock := by
  unfold settle; split <;> rfl

/-- **The clock counts the rounds.** -/
theorem rule_clock : (rule P l D d arr o s).1.clock = s.clock + 1 := by
  unfold rule
  dsimp only
  split
  · split_ifs
    · exact look_clock _ _
    · exact look_clock _ _
    · exact look_clock _ _
  · split_ifs
    · exact (note_clock _ _ _).trans (look_clock _ _)
    · exact (note_clock _ _ _).trans (look_clock _ _)
  · split_ifs
    · exact look_clock _ _
    · exact (settle_clock _).trans (look_clock _ _)
  · split_ifs <;> rfl

/-- An agent at its base does not move by the rule. -/
theorem rule_idle_stay (h : s.mode = .idle) : (rule P l D d arr o s).2 = .stay := by
  unfold rule
  dsimp only
  split
  · split_ifs <;> rfl
  all_goals (rename_i hk; rw [h] at hk; cases hk)

/-- Before the decision is true and the cap is reached, the capped rule is the rule. -/
theorem capped_eq (h1 : s.agree = false) (h2 : s.clock < h l) :
    capped P h l D d arr o s = rule P l D d arr o s := by
  unfold capped; exact ite_eq_right (by rw [h1]; simp; omega)

/-- After a true decision, or with the clock at the cap, an agent changes nothing and stays. -/
theorem capped_frozen (h1 : s.agree = true ∨ h l ≤ s.clock) :
    capped P h l D d arr o s = (s, .stay) := by
  unfold capped; exact ite_eq_left h1

/-- The clock never passes the cap. -/
theorem capped_clock_le (h1 : s.clock ≤ h l) : (capped P h l D d arr o s).1.clock ≤ h l := by
  by_cases h2 : s.agree = true ∨ h l ≤ s.clock
  · rw [capped_frozen h2]; exact h1
  · rw [not_or, not_le] at h2
    rw [capped_eq (by simpa using h2.1) h2.2, rule_clock]; exact h2.2

end facts

section views
variable {P : Par} {N : ℕ} {a a' : Option ℕ} {s s' : St} {o o' : Multiset (Option ℕ × St)}

theorem states_eq (h : (a, s) ::ₘ o = (a', s') ::ₘ o') :
    s ::ₘ o.map Prod.snd = s' ::ₘ o'.map Prod.snd := by
  simpa using congrArg (Multiset.map Prod.snd) h

/-- **A1 in the rule**: two agents on one node (the multiset of the node, own light included, is the
same) in the same slot, with clocks at most `D` apart, end the slot in the same round, whatever the
Byzantine agents show. -/
theorem starts_congr (h : (a, s) ::ₘ o = (a', s') ::ₘ o') (hs : s.slot = s'.slot)
    (h1 : s.clock ≤ s'.clock + P.D) (h2 : s'.clock ≤ s.clock + P.D) :
    Starts P s o ↔ Starts P s' o' := by
  have e : clocksOf s o = clocksOf s' o' := by unfold clocksOf; rw [states_eq h]
  unfold Starts
  rw [← hs, ← e]
  exact hasGap_congr (by simp [clocksOf]) (by rw [e]; simp [clocksOf]) h1 h2

/-- **A1 for the stop** (used for L4): two agents on one node whose numbers of quiet windows are at
most `G` apart take the same stop decision. -/
theorem stops_congr (h : (a, s) ::ₘ o = (a', s') ::ₘ o')
    (h1 : quiet N s ≤ quiet N s' + gapG N) (h2 : quiet N s' ≤ quiet N s + gapG N) :
    Stops N s o ↔ Stops N s' o' := by
  have e : quietsOf N s o = quietsOf N s' o' := by unfold quietsOf; rw [states_eq h]
  unfold Stops
  rw [← e]
  exact hasGap_congr (by simp [quietsOf]) (by rw [e]; simp [quietsOf]) h1 h2

/-- An agent whose stop decision is true had at least `G` quiet windows. -/
theorem Stops.le (h : Stops N s o) : gapG N ≤ quiet N s := by
  obtain ⟨θ, h, -⟩ := h
  exact (Finset.mem_Icc.1 h).1.trans (Finset.mem_Icc.1 h).2

theorem card_clocksOf_le : (clocksOf s o).card ≤ o.card + 1 := by
  refine (Multiset.toFinset_card_le _).trans ?_
  simp

theorem card_quietsOf_le : (quietsOf N s o).card ≤ o.card + 1 := by
  refine (Multiset.toFinset_card_le _).trans ?_
  simp

/-- **A2 in the rule**: with fewer than `N` other agents at the node, a slot ends at the latest
`N (D + 1)` rounds after the first possible round. -/
theorem starts_of_le (ho : o.card < P.N) (h : P.due (s.slot + 1) + P.N * (P.D + 1) ≤ s.clock) :
    Starts P s o :=
  hasGap_of_le (card_clocksOf_le.trans ho) h

/-- **A2 for the stop** (used for L2): the decision of an agent with `last = 0`, so with
`K - 1 = G + N (G + 1)` quiet windows, is true. -/
theorem stops_of_last_zero (ho : o.card < N) (h : s.last = 0) : Stops N s o :=
  hasGap_of_le (card_quietsOf_le.trans ho) (by unfold quiet windows; omega)

end views

/-! ## E. The arithmetic of the schedule -/

theorem windows_pos (n : ℕ) : 0 < windows n := by unfold windows; omega

theorem stageStart_succ (n s : ℕ) : stageStart n (s + 1) = stageStart n s + stageLen n s := by
  unfold stageStart; rw [Finset.sum_range_succ, Nat.add_assoc]

theorem stageStart_one (n : ℕ) : stageStart n 1 = 1 := by
  simp [stageStart, stageLen]

theorem stageStart_mono (n : ℕ) : Monotone (stageStart n) :=
  monotone_nat_of_le_succ fun s => by rw [stageStart_succ]; exact Nat.le_add_right _ _

theorem stageLen_pos {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) : 0 < stageLen n s := by
  have := windows_pos n
  unfold stageLen; positivity

theorem le_stageStart {n : ℕ} (hn : 1 ≤ n) : ∀ s, s ≤ stageStart n s
  | 0 => Nat.zero_le _
  | 1 => (stageStart_one n).ge
  | s + 2 => by
    have h1 := le_stageStart hn (s + 1)
    have h2 := stageLen_pos hn (Nat.le_add_left 1 s)
    rw [stageStart_succ]; omega

/-- The stage of a slot between two stage starts. -/
theorem stageOf_eq {n s i : ℕ} (hn : 1 ≤ n) (h1 : stageStart n s ≤ i) (h2 : i < stageStart n (s + 1)) :
    stageOf n i = s := by
  refine (Nat.findGreatest_eq_iff).2 ⟨(le_stageStart hn s).trans h1, fun _ => h1, fun t ht _ h => ?_⟩
  exact absurd (h2.trans_le ((stageStart_mono n ht).trans h)) (lt_irrefl _)

/-- The wake-up slot has stage `0`. -/
theorem stageOf_zero (n : ℕ) : stageOf n 0 = 0 := rfl

/-- **R5**: in the wake-up slot no label matches, label `0` included. -/
theorem not_matches_slot_zero (n x : ℕ) : ¬ (coord n 0).Matches x := fun h => absurd h.1 (by
  show ¬ 1 ≤ stageOf n 0
  rw [stageOf_zero]; omega)

/-- the offset of a slot inside its stage is smaller than the length of the stage -/
theorem slotOf_lt {n s q r win j : ℕ} {side : Bool} (hq1 : 1 ≤ q) (hq : q ≤ 2 * s * n)
    (hr : r < 2 * s * n) (hw : win < windows n) (hj : j < s) :
    slotOf n s q r win j side < stageStart n (s + 1) := by
  have hb : side.toNat ≤ 1 := Bool.toNat_le side
  have a1 : (q - 1) * (2 * s * n) + r + 1 ≤ (2 * s * n) * (2 * s * n) := by
    calc (q - 1) * (2 * s * n) + r + 1 ≤ (q - 1) * (2 * s * n) + 2 * s * n := by omega
      _ = (q - 1 + 1) * (2 * s * n) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have key : ∀ a b c : ℕ, a + 1 ≤ b → a * c + c ≤ b * c := fun a b c h => by
    have := Nat.mul_le_mul_right c h; rwa [Nat.succ_mul] at this
  have a2 : ((q - 1) * (2 * s * n) + r) * windows n + win + 1 ≤
      (2 * s * n) * (2 * s * n) * windows n := by
    have := key _ _ (windows n) a1
    omega
  have a3 := key _ _ (2 * s) a2
  rw [stageStart_succ]
  have a4 : stageLen n s = (2 * s * n) * (2 * s * n) * windows n * (2 * s) := by
    unfold stageLen; ring
  unfold slotOf
  omega

/-- **Decoding**: `coord` finds the coordinates of `slotOf`; the first slot of a phase is the one with
window `0`, bit `0` and `side = false`. -/
theorem coord_slotOf {n s q r win j : ℕ} {side : Bool} (hn : 1 ≤ n) (hq1 : 1 ≤ q)
    (hq : q ≤ 2 * s * n) (hr : r < 2 * s * n) (hw : win < windows n) (hj : j < s) :
    coord n (slotOf n s q r win j side) =
      ⟨s, q, r, win, j, side, decide (win = 0 ∧ j = 0 ∧ side = false)⟩ := by
  have hb : side.toNat ≤ 1 := Bool.toNat_le side
  have hst : stageOf n (slotOf n s q r win j side) = s :=
    stageOf_eq hn (Nat.le_add_right _ _) (slotOf_lt hq1 hq hr hw hj)
  have hA : 0 < 2 * s := by omega
  have hlt : 2 * j + side.toNat < 2 * s := by omega
  have hoff : slotOf n s q r win j side - stageStart n s =
      (((q - 1) * (2 * s * n) + r) * windows n + win) * (2 * s) + (2 * j + side.toNat) := by
    unfold slotOf; exact Nat.add_sub_cancel_left _ _
  have d1 : ((((q - 1) * (2 * s * n) + r) * windows n + win) * (2 * s) + (2 * j + side.toNat)) / (2 * s)
      = ((q - 1) * (2 * s * n) + r) * windows n + win := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have d2 : ((((q - 1) * (2 * s * n) + r) * windows n + win) * (2 * s) + (2 * j + side.toNat)) % (2 * s)
      = 2 * j + side.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have d3 : (((q - 1) * (2 * s * n) + r) * windows n + win) / windows n = (q - 1) * (2 * s * n) + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (windows_pos n), Nat.div_eq_of_lt hw, Nat.zero_add]
  have d4 : (((q - 1) * (2 * s * n) + r) * windows n + win) % windows n = win := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  have d5 : ((q - 1) * (2 * s * n) + r) / (2 * s * n) = q - 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
  have d6 : ((q - 1) * (2 * s * n) + r) % (2 * s * n) = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have d7 : ((((q - 1) * (2 * s * n) + r) * windows n + win) * (2 * s) + (2 * j + side.toNat)) %
      (2 * s * windows n) = win * (2 * s) + (2 * j + side.toNat) := by
    rw [Nat.mod_mul, d2, d1, d4]; ring
  unfold coord
  dsimp only
  rw [hst, hoff, d1, d2, d3, d4, d5, d6, d7]
  have e1 : q - 1 + 1 = q := by omega
  have e2 : (2 * j + side.toNat) / 2 = j := by omega
  have e3 : decide ((2 * j + side.toNat) % 2 = 1) = side := by
    cases side
    · simp
    · simp [Nat.add_mod]
  have e4 : (win * (2 * s) + (2 * j + side.toNat) = 0) ↔ (win = 0 ∧ j = 0 ∧ side = false) := by
    rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero]
    cases side <;> simp; omega
  rw [e1, e2, e3, decide_eq_decide.2 ((and_iff_right (by omega : 1 ≤ s)).trans e4)]

namespace Par
variable (P : Par)

/-- **A slot is long enough**: the start delay `N (D + 1)`, the two rounds in which a tail begins and
ends, the trip (`2X + 3` rounds) and the difference `D` of two clocks fit into one slot. -/
theorem slot_fits : P.N * (P.D + 1) + 2 + (2 * P.X + 3) + P.D < P.L := by
  unfold L slotLen; omega

theorem due_zero : P.due 0 = P.T := by simp [due]

/-- Slot `i` ends `L` clock units after it begins, at the earliest. -/
theorem due_succ (i : ℕ) : P.due (i + 1) = P.start i + P.L := by
  unfold start due
  rw [Nat.count_succ]
  split_ifs <;> ring

theorem due_le_start (i : ℕ) : P.due i ≤ P.start i := Nat.le_add_right _ _

/-- The coordinates of a slot of the first stage, by the offset. -/
theorem coord_offset (off : ℕ) :
    P.coord (1 + off) = WeakKnown.coord P.N (stageStart P.N P.s₀ + off) := by
  unfold coord; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- the slot of stage `s₀` with given coordinates -/
def slotOf (q r win j : ℕ) (side : Bool) : ℕ :=
  1 + ((((q - 1) * (2 * P.s₀ * P.N) + r) * windows P.N + win) * (2 * P.s₀) + (2 * j + side.toNat))

variable {P}

/-- **Decoding** in the schedule of `P`. -/
theorem coord_slotOf {q r win j : ℕ} {side : Bool} (hN : 1 ≤ P.N) (hq1 : 1 ≤ q)
    (hq : q ≤ 2 * P.s₀ * P.N) (hr : r < 2 * P.s₀ * P.N) (hw : win < windows P.N) (hj : j < P.s₀) :
    P.coord (P.slotOf q r win j side) =
      ⟨P.s₀, q, r, win, j, side, decide (win = 0 ∧ j = 0 ∧ side = false)⟩ :=
  (P.coord_offset _).trans (WeakKnown.coord_slotOf hN hq1 hq hr hw hj)

/-- In stage `s₀` a phase begins every `2 s₀ K` slots. -/
theorem first_iff (hN : 1 ≤ P.N) (hs : 1 ≤ P.s₀) {off : ℕ} (h : off < stageLen P.N P.s₀) :
    (P.coord (1 + off)).first = true ↔ 2 * P.s₀ * windows P.N ∣ off := by
  have h1 : stageOf P.N (stageStart P.N P.s₀ + off) = P.s₀ :=
    stageOf_eq hN (Nat.le_add_right _ _) (by rw [stageStart_succ]; omega)
  rw [coord_offset]
  unfold WeakKnown.coord
  dsimp only
  rw [h1, Nat.add_sub_cancel_left, decide_eq_true_iff, and_iff_right hs, Nat.dvd_iff_mod_eq_zero]

theorem count_tailed (hN : 1 ≤ P.N) (hs : 1 ≤ P.s₀) : ∀ {off : ℕ}, off ≤ stageLen P.N P.s₀ →
    Nat.count P.Tailed (1 + off) = (off - 1) / (2 * P.s₀ * windows P.N)
  | 0, _ => by simp [Nat.count_succ, Tailed]
  | 1, _ => by simp [Nat.count_succ, Tailed]
  | m + 2, h => by
    have ih := count_tailed hN hs (off := m + 1) (by omega)
    have h1 : P.Tailed (1 + (m + 1)) ↔ 2 * P.s₀ * windows P.N ∣ m + 1 :=
      (and_iff_right (by omega)).trans (first_iff hN hs (by omega))
    rw [show 1 + (m + 2) = 1 + (m + 1) + 1 by omega, Nat.count_succ, ih,
      show m + 2 - 1 = m + 1 by omega, Nat.succ_div, Nat.add_sub_cancel]
    simp only [h1]

/-- **The clocks of the first stage**: slot `1 + off` may begin, or the tail before it, from own clock
`T + (1 + off) L + E ⌊(off - 1) / (2 s₀ K)⌋` on. With `off = stageLen` this is the end of the last window of
the stage. -/
theorem due_stage (hN : 1 ≤ P.N) (hs : 1 ≤ P.s₀) {off : ℕ} (h : off ≤ stageLen P.N P.s₀) :
    P.due (1 + off) = P.T + (1 + off) * P.L + P.E * ((off - 1) / (2 * P.s₀ * windows P.N)) := by
  unfold due; rw [count_tailed hN hs h]

/-- **The own clock at which a phase starts**: phase number `m` (from `0`) of stage `s₀` may begin from
own clock `T + L + m (2 s₀ K L + E)` on. -/
theorem start_phase (hN : 1 ≤ P.N) (hs : 1 ≤ P.s₀) {m : ℕ} (h : m < (2 * P.s₀ * P.N) ^ 2) :
    P.start (1 + m * (2 * P.s₀ * windows P.N)) =
      P.T + P.L + m * (2 * P.s₀ * windows P.N * P.L + P.E) := by
  have hB : 0 < 2 * P.s₀ * windows P.N := by have := windows_pos P.N; positivity
  have hlt : m * (2 * P.s₀ * windows P.N) < stageLen P.N P.s₀ := by
    unfold stageLen; exact Nat.mul_lt_mul_of_pos_right h hB
  have hf := first_iff hN hs hlt
  unfold start
  rw [due_stage hN hs hlt.le]
  set B := 2 * P.s₀ * windows P.N with hBd
  rcases m with _ | m
  · rw [ite_eq_right (by simp [Tailed])]; simp
  · have h1 : 0 < (m + 1) * B := by positivity
    rw [ite_eq_left ⟨by omega, hf.2 (Dvd.intro_left _ rfl)⟩]
    have h2 : ((m + 1) * B - 1) / B = m := by
      rw [show (m + 1) * B - 1 = (B - 1) + m * B by rw [Nat.succ_mul]; omega,
        Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h2]; ring

end Par

/-! ## F. Isolation (A3, L1) -/

/-- **A3**: a number `N` with `0 < N < centralBinom m` is not divisible by some `q ∈ [1, 2m]`. -/
theorem exists_not_dvd {m N : ℕ} (hN : N ≠ 0) (h : N < Nat.centralBinom m) :
    ∃ q, 1 ≤ q ∧ q ≤ 2 * m ∧ ¬ q ∣ N := by
  by_contra hn
  have hall : ∀ q, 1 ≤ q → q ≤ 2 * m → q ∣ N := fun q h1 h2 => by
    by_contra hq; exact hn ⟨q, h1, h2, hq⟩
  have hd : Nat.centralBinom m ∣ N := by
    rw [← Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero m) hN]
    intro p
    by_cases hp : p.Prime
    · refine (hp.pow_dvd_iff_le_factorization hN).1
        (hall _ (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)) ?_)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd h (by simp [Nat.centralBinom]; omega)
      · exact Nat.pow_factorization_choose_le (by omega)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd) (by omega)

theorem two_mul_le_two_pow : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m
  | 1, _ => le_rfl
  | m + 2, _ => by
    have := two_mul_le_two_pow (m + 1) (by omega)
    rw [pow_succ]; omega

theorem two_pow_le_centralBinom {m : ℕ} (hm : 1 ≤ m) : 2 ^ m ≤ Nat.centralBinom m := by
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm
  have h2 : 2 ^ m * 2 ^ m ≤ 2 ^ m * Nat.centralBinom m := by
    calc 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
      _ ≤ 2 * m * Nat.centralBinom m := h1
      _ ≤ _ := Nat.mul_le_mul_right _ (two_mul_le_two_pow m hm)
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- **L1, isolation.** A label `g` of binary length at most `s` and fewer than `n` other labels: in
some phase `(s, q, r)` with `1 ≤ q ≤ 2sn` and `r < 2sn` the label `g` matches and no other one does.
Labels longer than `s` never match. -/
theorem exists_isolating {n s g : ℕ} {Y : Finset ℕ} (hs : 1 ≤ s) (hY : Y.card < n)
    (hg : Nat.size g ≤ s) (hgY : g ∉ Y) :
    ∃ q r, 1 ≤ q ∧ q ≤ 2 * s * n ∧ r < 2 * s * n ∧ g % q = r ∧
      ∀ y ∈ Y, ¬ (Nat.size y ≤ s ∧ y % q = r) := by
  classical
  set Z := Y.filter fun y => Nat.size y ≤ s with hZ
  have hsn : 1 ≤ s * n := Nat.mul_pos hs (by omega)
  have hN0 : ∏ y ∈ Z, ((g : ℤ) - y).natAbs ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun y hy h => hgY ?_
    have : g = y := by omega
    exact this ▸ (Finset.mem_filter.1 hy).1
  have hlt : ∏ y ∈ Z, ((g : ℤ) - y).natAbs < Nat.centralBinom (s * n) := by
    refine lt_of_lt_of_le ?_ (two_pow_le_centralBinom hsn)
    calc ∏ y ∈ Z, ((g : ℤ) - y).natAbs ≤ ∏ _y ∈ Z, 2 ^ s := by
          refine Finset.prod_le_prod fun y hy => ?_
          have h1 := Nat.size_le.1 hg
          have h2 := Nat.size_le.1 (Finset.mem_filter.1 hy).2
          omega
      _ = 2 ^ (s * Z.card) := by rw [Finset.prod_const, ← pow_mul]
      _ < 2 ^ (s * n) := Nat.pow_lt_pow_right (by omega)
          ((Nat.mul_lt_mul_left (by omega)).2 ((Finset.card_filter_le _ _).trans_lt hY))
  obtain ⟨q, h1, h2, h3⟩ := exists_not_dvd hN0 hlt
  rw [← Nat.mul_assoc] at h2
  refine ⟨q, g % q, h1, h2, (Nat.mod_lt _ h1).trans_le h2, rfl, fun y hy h => h3 ?_⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hy, h.1⟩))
  have h5 : (q : ℤ) ∣ (g : ℤ) - y := (Nat.modEq_iff_dvd (a := y) (b := g)).1 h.2
  exact Int.natCast_dvd.1 h5

/-- **L1 for a team**: distinct labels, at most `n` agents. In every slot of some phase of stage `s`
the label of agent `i` is the only matching label of the world. -/
theorem exists_isolating_phase {n s m : ℕ} (hs : 1 ≤ s) (labels : Fin m → ℕ)
    (hinj : Function.Injective labels) (hm : m ≤ n) (i : Fin m) (hi : Nat.size (labels i) ≤ s) :
    ∃ q r, 1 ≤ q ∧ q ≤ 2 * s * n ∧ r < 2 * s * n ∧
      ∀ win < windows n, ∀ j < s, ∀ side k,
        (coord n (slotOf n s q r win j side)).Matches (labels k) ↔ k = i := by
  classical
  have him := i.pos
  obtain ⟨q, r, h1, h2, h3, h4, h5⟩ := exists_isolating (n := n) (g := labels i)
    (Y := (Finset.univ.erase i).image labels) hs
    (by
      refine Finset.card_image_le.trans_lt ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega) hi
    (by
      intro h
      obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h
      exact (Finset.mem_erase.1 hk).1 (hinj he))
  refine ⟨q, r, h1, h2, h3, fun win hw j hj side k => ?_⟩
  rw [coord_slotOf (by omega) h1 h2 h3 hw hj]
  constructor
  · intro h
    by_contra hk
    exact h5 _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)) h.2
  · rintro rfl
    exact ⟨hs, hi, h4⟩

/-- Two different labels of binary length at most `s` differ in a bit `j < s`: in a phase of stage `s`
some slot has the one waiting and the other exploring (step (i) of L3). -/
theorem exists_bit_ne {s x y : ℕ} (hx : Nat.size x ≤ s) (hy : Nat.size y ≤ s) (h : x ≠ y) :
    ∃ j < s, x.testBit j ≠ y.testBit j := by
  by_contra hn
  refine h (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < s
  · by_contra hb; exact hn ⟨j, hj, hb⟩
  · have hp : 2 ^ s ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow ((Nat.size_le.1 hx).trans_le hp),
      Nat.testBit_lt_two_pow ((Nat.size_le.1 hy).trans_le hp)]

/-! ## G. The length of the schedule (L5) -/

theorem slotLen_self (n X : ℕ) : slotLen n X X = (n + 4) * (X + 1) + 4 := by
  unfold slotLen; ring

theorem horizonLen_mono (n X : ℕ) : Monotone (horizonLen n X) := fun a b h => by
  unfold horizonLen
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (stageStart_mono n (by omega)) 1)

/-- The latest start of a slot up to the end of stage `max 1 |l|`, one trip and `X` rounds more
included, comes before the horizon of label `l`: an agent does not freeze before the end of its stage. -/
theorem lt_horizon {n X l i : ℕ} (hi : i ≤ stageStart n (max 1 (Nat.size l) + 1)) :
    i * slotLen n X X + n * (X + 1) + 2 + (2 * X + 3) + X < horizon n X l := by
  have h2 := Nat.mul_le_mul_right (slotLen n X X) hi
  have h1 : n * (X + 1) + 2 + (2 * X + 3) + X < slotLen n X X := by unfold slotLen; omega
  unfold horizon horizonLen
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem windows_le {n A : ℕ} (h : n + 1 ≤ A) : windows n ≤ 14 * A ^ 2 := by
  have h1 : n * (4 * n + 3) ≤ A * (4 * A) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : A * 1 ≤ A * A := Nat.mul_le_mul_left A (by omega)
  have h3 : A * (4 * A) = 4 * (A * A) := by ring
  unfold windows gapG
  rw [pow_two]
  have h4 : n * (4 * n + 2 + 1) = n * (4 * n + 3) := rfl
  omega

theorem stageLen_le {n s A : ℕ} (hn : n + 1 ≤ A) (hs : s ≤ A) : stageLen n s ≤ 112 * A ^ 7 := by
  calc stageLen n s ≤ (2 * A * A) ^ 2 * (2 * A * (14 * A ^ 2)) := by
        unfold stageLen
        have := windows_le hn
        gcongr
        omega
    _ = 112 * A ^ 7 := by ring

/-- The number of slots up to the end of stage `max 1 b` is polynomial. -/
theorem stageStart_le {n b : ℕ} : stageStart n (max 1 b + 1) + 1 ≤ 226 * (n + b + 1) ^ 8 := by
  set A := n + b + 1 with hA
  have h1 : ∑ t ∈ Finset.range (max 1 b + 1), stageLen n t ≤ (max 1 b + 1) * (112 * A ^ 7) := by
    refine (Finset.sum_le_card_nsmul _ _ (112 * A ^ 7) fun t ht => ?_).trans (by simp)
    have := Finset.mem_range.1 ht
    exact stageLen_le (by omega) (by omega)
  have h2 : (max 1 b + 1) * (112 * A ^ 7) ≤ (2 * A) * (112 * A ^ 7) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (2 * A) * (112 * A ^ 7) = 224 * A ^ 8 := by ring
  have h4 : 1 ≤ A ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold stageStart
  omega

/-- **L5**: if EXPLO has length `C (n + 1)^6`, the horizon is at most `904 (C + 2) (n + b + 1)^15`, `b` the
binary length of the label. -/
theorem horizonLen_le (C n b : ℕ) :
    horizonLen n (C * (n + 1) ^ 6) b ≤ 904 * (C + 2) * (n + b + 1) ^ 15 := by
  have h1 := stageStart_le (n := n) (b := b)
  set A := n + b + 1 with hA
  have p6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ (by omega)
  have p7 : 1 ≤ A ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h2 : C * (n + 1) ^ 6 + 1 ≤ (C + 1) * A ^ 6 := by
    have : (n + 1) ^ 6 ≤ A ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have := Nat.mul_le_mul_left C this
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : slotLen n (C * (n + 1) ^ 6) (C * (n + 1) ^ 6) ≤ 4 * (C + 2) * A ^ 7 := by
    rw [slotLen_self]
    calc (n + 4) * (C * (n + 1) ^ 6 + 1) + 4 ≤ (4 * A) * ((C + 1) * A ^ 6) + 4 * A ^ 7 := by
          exact Nat.add_le_add (Nat.mul_le_mul (by omega) h2) (by omega)
      _ = _ := by ring
  calc horizonLen n (C * (n + 1) ^ 6) b ≤ (226 * A ^ 8) * (4 * (C + 2) * A ^ 7) := Nat.mul_le_mul h1 h3
    _ = _ := by ring

/-- the function `P` for the time bound: the horizon with the EXPLO of the shared layer -/
noncomputable def timeP (n b : ℕ) : ℕ := horizonLen n (exploSeq n).length b

/-- **L5, first half**: `timeP` is at most a polynomial in its two arguments. The statement is
`PolyBounded timeP` of `FaultBudgetRows.lean`, unfolded, so that this file need not import it. -/
theorem timeP_poly : ∃ c d, ∀ a b, timeP a b ≤ c * (a + b + 1) ^ d :=
  ⟨904 * (exploC + 2), 15, fun a b => by
    unfold timeP; rw [exploSeq_isUXS.2.1 a]; exact horizonLen_le exploC a b⟩

/-- **L5, second half**: the horizon of a label `g ≤ l` is at most `4 n^4 P(n, |l|)`, for `n ≥ 1`. -/
theorem horizon_le_time {n g l : ℕ} (hn : 1 ≤ n) (h : g ≤ l) :
    horizon n (exploSeq n).length g ≤ 4 * n ^ 4 * timeP n (Nat.size l) := by
  have h1 : 1 ≤ 4 * n ^ 4 := by have := Nat.one_le_pow 4 n hn; omega
  exact (horizonLen_mono _ _ (Nat.size_le_size h)).trans (Nat.le_mul_of_pos_left _ h1)

/-! ## H. A run that plays the rule -/

/-- **L1 in the schedule of `P`**: distinct labels, at most `N` agents, a label of length at most `s₀`.
In every slot of some phase of stage `s₀` it is the only matching label. -/
theorem Par.exists_isolating {P : Par} {m : ℕ} (hs : 1 ≤ P.s₀) (labels : Fin m → ℕ)
    (hinj : Function.Injective labels) (hm : m ≤ P.N) (i : Fin m)
    (hi : Nat.size (labels i) ≤ P.s₀) :
    ∃ q r, 1 ≤ q ∧ q ≤ 2 * P.s₀ * P.N ∧ r < 2 * P.s₀ * P.N ∧
      ∀ win < windows P.N, ∀ j < P.s₀, ∀ side k,
        (P.coord (P.slotOf q r win j side)).Matches (labels k) ↔ k = i := by
  obtain ⟨q, r, h1, h2, h3, h4⟩ := exists_isolating_phase hs labels hinj hm i hi
  refine ⟨q, r, h1, h2, h3, fun win hw j hj side k => ?_⟩
  have := h4 win hw j hj side k
  unfold Par.slotOf
  rwa [P.coord_offset]

/-- the lights at a node, each state read by `π` -/
def lift {S : Type} (π : S → St) (o : Multiset (Option ℕ × S)) : Multiset (Option ℕ × St) :=
  o.map fun x => (x.1, π x.2)

theorem lift_id (o : Multiset (Option ℕ × St)) : lift (fun s => s) o = o := by
  unfold lift; exact Multiset.map_id' o

theorem labelsOf_lift {S : Type} (π : S → St) (o : Multiset (Option ℕ × S)) :
    labelsOf (lift π o) = labelsOf o := by
  unfold labelsOf lift; rw [Multiset.filterMap_map]; rfl

theorem card_lift {S : Type} (π : S → St) (o : Multiset (Option ℕ × S)) :
    (lift π o).card = o.card := Multiset.card_map _ _

/-- **A program plays the rule** with parameters `P`: its state contains, by `π`, a state of the rule,
and as long as `On l s` holds (`l` the own label) this part changes by the rule and the agent acts by the
rule. In the tail of a phase the action is free: the program may use these `E` rounds. -/
structure Plays {S : Type} (P : Par) (dec : GroupRule S) (π : S → St) (On : ℕ → S → Prop) :
    Prop where
  state : ∀ l D d arr o s, On l s →
    π (dec l D d arr o s).1 = (rule P l D d arr (lift π o) (π s)).1
  act : ∀ l D d arr o s, On l s → (∀ k, (π s).mode ≠ .tail k) →
    (dec l D d arr o s).2 = (rule P l D d arr (lift π o) (π s)).2

/-- **The setting of P2 and P3**: an admitted wake run `e` with faulty set `F` under weak faults, of a
program that plays the rule with parameters `P`, on a connected graph with at most `N` nodes, with
distinct labels and at most `N` agents. Every nonfaulty agent `i` starts the schedule in its round
`enter i`, at own clock `T`, and is active from then on. That the labels are distinct and the team has at
most `N` agents is what the count "at most `N - 2` labels other than `h` and `y`" of L3 rests on. -/
structure Setting (P : Par) where
  /-- the states of the program -/
  S : Type
  [den : Denumerable S]
  /-- the first state -/
  init : S
  /-- the rule of the program -/
  dec : GroupRule S
  /-- when the program declares -/
  stop : S → Bool
  /-- the number of agents of the program -/
  k : ℕ
  /-- the instance -/
  w : GraphAgentInstance
  /-- the fault budget -/
  f : ℕ
  agents : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team
  /-- the run -/
  e : GroupRun init dec stop k w
  /-- the faulty agents -/
  F : Set (Agent init dec stop k)
  /-- the state of the rule inside a state of the program -/
  π : S → St
  /-- when the program plays the rule -/
  On : ℕ → S → Prop
  /-- the round in which an agent starts the schedule -/
  enter : Agent init dec stop k → ℕ
  run : ByzRun True f agents e F
  plays : Plays P dec π On
  explo : P.U = exploSeq P.N
  size : w.n ≤ P.N
  connected : w.H.Connected
  labels : Function.Injective w.labels
  team : w.team ≤ P.N
  active : ∀ i ∉ F, ∀ t, enter i ≤ t → i ∈ e.sched t
  fresh : ∀ i ∉ F, π (shown e (enter i) i).2 = St.start P.T

namespace Setting

attribute [instance] Setting.den

variable {P : Par} (R : Setting P)

/-- the agents of the run -/
abbrev Ag : Type := Agent R.init R.dec R.stop R.k

/-- the true label of an agent -/
noncomputable def lab (i : R.Ag) : ℕ := R.w.labels (Fin.cast R.agents i)

/-- the state of the rule of an agent at the start of round `t` -/
noncomputable def st (t : ℕ) (i : R.Ag) : St := R.π (shown R.e t i).2

/-- the node of an agent at the start of round `t` -/
noncomputable def pos (t : ℕ) (i : R.Ag) : Fin R.w.n := agentPosition R.e t i

/-- the labels of the other agents at the node of `i` -/
noncomputable def near (t : ℕ) (i : R.Ag) : Finset ℕ := labelsOf (others R.e t i)

/-- agent `i` has started the schedule by round `t` and has played the rule in every round since then
and before round `t` -/
def Live (t : ℕ) (i : R.Ag) : Prop :=
  R.enter i ≤ t ∧ ∀ u, R.enter i ≤ u → u < t → R.On (R.lab i) (shown R.e u i).2

/-- **The hypothesis on the clocks**: two nonfaulty agents start the schedule at most `D` rounds apart, so
their clocks differ by at most `D` while both play the rule. -/
def Close : Prop := ∀ i ∉ R.F, ∀ j ∉ R.F, R.enter i ≤ R.enter j + P.D

/-- the agent ends its slot in round `t`: the next slot begins, or the tail of the phase -/
def EndsSlot (t : ℕ) (i : R.Ag) : Prop :=
  (R.st (t + 1) i).slot = (R.st t i).slot + 1 ∨ (R.st (t + 1) i).mode = .tail 0

/-- **Lockstep**: one node, one slot, one mode, one host, one way back. The clocks, the drops, the
number `last` and the decision `agree` may differ. -/
def Lockstep (t : ℕ) (i j : R.Ag) : Prop :=
  R.pos t i = R.pos t j ∧ (R.st t i).slot = (R.st t j).slot ∧ (R.st t i).mode = (R.st t j).mode ∧
    (R.st t i).host = (R.st t j).host ∧ (R.st t i).stack = (R.st t j).stack

/-- One round of a nonfaulty agent that plays the rule: its new state is that of the rule on its view. -/
theorem st_succ {t : ℕ} {i : R.Ag} (hi : i ∉ R.F) (h : R.Live (t + 1) i) (ht : R.enter i ≤ t) :
    R.st (t + 1) i = (rule P (R.lab i) R.w.D (R.w.G.degree (R.pos t i))
      ((PortGraph.mask R.w.G).rev (R.pos t i)) (lift R.π (others R.e t i)) (R.st t i)).1 := by
  have h1 := (step_awake (R.run.follows t i hi) (R.active i hi t ht)).2
  unfold st
  rw [h1]
  unfold decision
  rw [R.run.label_true t hi]
  exact R.plays.state _ _ _ _ _ _ (h.2 t ht (Nat.lt_succ_self t))

/-- One round outside a tail: the agent moves by the action of the rule. -/
theorem pos_succ {t : ℕ} {i : R.Ag} (hi : i ∉ R.F) (h : R.Live (t + 1) i) (ht : R.enter i ≤ t)
    (hm : ∀ k, (R.st t i).mode ≠ .tail k) :
    R.pos (t + 1) i = RetraceWalk.actMove R.w.G (R.pos t i)
      (rule P (R.lab i) R.w.D (R.w.G.degree (R.pos t i))
        ((PortGraph.mask R.w.G).rev (R.pos t i)) (lift R.π (others R.e t i)) (R.st t i)).2 := by
  have h1 := (step_awake (R.run.follows t i hi) (R.active i hi t ht)).1
  unfold pos
  rw [h1]
  unfold decision
  rw [R.run.label_true t hi]
  exact congrArg _ (R.plays.act _ _ _ _ _ _ (h.2 t ht (Nat.lt_succ_self t)) hm)

end Setting

/-! ## I. The statements for one agent (P2, #7077) -/

/-- **P2.1, clock and slot.** The clock of a nonfaulty agent that plays the rule is `T` plus the number of
rounds since it started. Slot `σ` begins at own clock `P.start σ` or later, and outside the tail it lasts
until clock `P.due (σ + 1) + N (D + 1)` at the latest; the state `tail k` comes at most `k + 1` rounds
after that. Proved in `Agent.lean`. -/
def ClockStatement : Prop :=
  ∀ (P : Par) (R : Setting P), ∀ i ∉ R.F, ∀ t, R.Live t i →
    (R.st t i).clock = P.T + (t - R.enter i) ∧
    P.start (R.st t i).slot ≤ (R.st t i).clock ∧
    ((∀ k, (R.st t i).mode ≠ .tail k) →
      (R.st t i).clock ≤ P.due ((R.st t i).slot + 1) + P.N * (P.D + 1)) ∧
    ∀ k, (R.st t i).mode = .tail k → k ≤ P.E ∧ P.Tailed ((R.st t i).slot + 1) ∧
      (R.st t i).clock ≤ P.due ((R.st t i).slot + 1) + P.N * (P.D + 1) + (k + 1)

/-- **P2.2, the base.** A nonfaulty agent in mode `idle` that plays the rule stays where it is; in the
modes `idle` and `tail` it has nothing noted and no stored port; an agent with a host has nothing
noted. Proved in `Agent.lean`. -/
def BaseStatement : Prop :=
  ∀ (P : Par) (R : Setting P), ∀ i ∉ R.F, ∀ t, R.Live t i →
    ((R.st t i).mode = .idle → R.Live (t + 1) i → R.pos (t + 1) i = R.pos t i) ∧
    ((R.st t i).mode = .idle ∨ (∃ k, (R.st t i).mode = .tail k) →
      (R.st t i).cand = none ∧ (R.st t i).stack = []) ∧
    ((R.st t i).host ≠ none → (R.st t i).cand = none)

/-- **P2.3, the trip.** A nonfaulty agent in mode `walk 0` in round `t` (it has just begun an exploring
slot, or the schedule), which plays the rule for `2X + 2` rounds, walks EXPLO, visits every node, and is
again at a base after `d ≤ 2X + 2` rounds, in the same slot: at its old base, or on the node where it saw
the host that it takes. If it had no host in round `t`, it takes the smallest label of the first round
that offers one, and none if no round does. Proved in `Agent.lean`. -/
def TripStatement : Prop :=
  ∀ (P : Par) (R : Setting P), ∀ i ∉ R.F, ∀ t, R.enter i ≤ t → R.Live (t + (2 * P.X + 2)) i →
    (R.st t i).mode = .walk 0 →
    (∀ j ≤ P.X, (R.st (t + j) i).mode = .walk j ∧
      R.pos (t + j) i = RetraceWalk.follow R.w.G (R.pos t i) (P.U.take j)) ∧
    (∀ v, ∃ j ≤ P.X, R.pos (t + j) i = v) ∧
    ∃ d ≤ 2 * P.X + 2, (R.st (t + d) i).mode = .idle ∧
      (∀ j < d, (R.st (t + j) i).mode ≠ .idle) ∧
      (∀ j ≤ d, (R.st (t + j) i).slot = (R.st t i).slot) ∧
      (R.pos (t + d) i = R.pos t i ∨
        ∃ j ≤ P.X, ∃ x ∈ R.near (t + j) i, (R.st (t + d) i).host = some x ∧
          R.pos (t + d) i = R.pos (t + j) i) ∧
      ((R.st t i).host = none →
        let off := fun j => offer P.N (P.coord (R.st t i).slot) (R.st t i).drops (R.near (t + j) i)
        (∀ j ≤ P.X, ∀ hj : (off j).Nonempty, (∀ j' < j, off j' = ∅) →
          (R.st (t + d) i).host = some ((off j).min' hj) ∧ R.pos (t + d) i = R.pos (t + j) i) ∧
        ((∀ j ≤ P.X, off j = ∅) →
          (R.st (t + d) i).host = none ∧ R.pos (t + d) i = R.pos t i))

/-! ## J. The statements for lockstep and safety (P3, #7078) -/

/-- **P3.1, common ends of slots.** Two nonfaulty agents that play the rule, at their bases on one node and
in one slot, end the slot in the same round. The pure part is `starts_congr`. Proved in `Safety.lean`. -/
def CommonStartStatement : Prop :=
  ∀ (P : Par) (R : Setting P), R.Close → ∀ i ∉ R.F, ∀ j ∉ R.F, ∀ t, R.enter i ≤ t → R.enter j ≤ t →
    R.Live (t + 1) i → R.Live (t + 1) j → R.pos t i = R.pos t j →
    (R.st t i).slot = (R.st t j).slot → (R.st t i).mode = .idle → (R.st t j).mode = .idle →
    (R.EndsSlot t i ↔ R.EndsSlot t j)

/-- **P3.2, lockstep is kept.** Two nonfaulty agents that play the rule, in lockstep with a host and not in
a tail, are in lockstep one round later. If the host is absent both drop it in this round. In a tail the
program may move the agents, and after it a new phase begins with new hosts. Proved in `Safety.lean`. -/
def KeepStatement : Prop :=
  ∀ (P : Par) (R : Setting P), R.Close → ∀ i ∉ R.F, ∀ j ∉ R.F, ∀ t, R.enter i ≤ t → R.enter j ≤ t →
    R.Live (t + 1) i → R.Live (t + 1) j → R.Lockstep t i j → (R.st t i).host ≠ none →
    (∀ k, (R.st t i).mode ≠ .tail k) → R.Lockstep (t + 1) i j

/-- **P3.3, safety (L3).** Let every nonfaulty agent have played the rule up to round `t`, and let the
nonfaulty agent `b` not be in a tail. If more than `4N` windows have begun since the window `last` of `b`,
then every nonfaulty agent `y` is in lockstep with `b`, and its `last` is at most `4N` windows later.

At the end of a phase the window is `K - 1`, so the hypothesis holds if `b` has at least `G = 4N + 2`
quiet windows (`safety_applies`); then `stops_congr` gives the common decision (L4).

Proof on paper (notes 34217 and 34218 and the ruling on #7076, there for `N = n`, `D = X`, `E = 0`). Let
`h` be the host of `b`, `w = last`. (i) If `y` holds `x ≠ h`, take `j` with `bit_j(x) ≠ bit_j(h)`
(`exists_bit_ne`): in slot `(j, bit_j(x))` the agent `y` waits and `b` walks past it, so `x` is absent
in that round or `b` sees it. As `y` checks its host in every round, a label taken in window `v` is
dropped by the end of window `v + 1`, and touches at most two windows. (ii) `h` is with `b` in every
round, so `y` can hold `h` only together with `b`; the last drop of `h` by `y` is in a window `≤ w + 1`,
and `h` is free from window `w + C + 2` on. (iii) In the `2N - 1` windows from `w + C + 2` on each label is
held in at most one interval, by the cooldown `C = 2N`; a label that is already held in the first of
these windows counts as one interval. At most `N - 2` labels are neither `h` nor that of `y` (labels
distinct, at most `N` agents), so they touch at most `2N - 4` of the windows. In an untouched window `y`
has no host in a slot in which `b` waits, sees `h` at the base of `b` and takes a label, so it takes
`h`. (iv) So `y` joins `b` in a window `≤ w + 4N`. The sizes `n`, `D` and `X` enter only through
`team ≤ N`, `Close` and `Par.slot_fits`; the tail lies between two phases. Proved in `Safety.lean`. -/
def SafetyStatement : Prop :=
  ∀ (P : Par) (R : Setting P), R.Close → ∀ b ∉ R.F, ∀ t, (∀ y ∉ R.F, R.Live t y) →
    (∀ k, (R.st t b).mode ≠ .tail k) →
    (R.st t b).last + 4 * P.N < (P.coord (R.st t b).slot).win →
    ∀ y ∉ R.F, R.Lockstep t b y ∧ (R.st t y).last ≤ (R.st t b).last + 4 * P.N

/-- At least `G` quiet windows at the end of a phase give the window condition of `SafetyStatement`. -/
theorem safety_applies {N : ℕ} {s : St} (h : gapG N ≤ quiet N s) :
    s.last + 4 * N < windows N - 1 := by
  unfold quiet at h; unfold gapG at h; omega

/-- The two bounds on `last` of `SafetyStatement` give the distance that `stops_congr` asks for. -/
theorem quiet_le_of_last_le {N : ℕ} {s s' : St} (h : s'.last ≤ s.last + 4 * N) :
    quiet N s ≤ quiet N s' + gapG N := by
  unfold quiet gapG; omega

/-! ## K. The instance for known size (#7072): `N = n`, `D = X`, `E = 0` -/

/-- the length of EXPLO for `n` nodes -/
noncomputable def lenX (n : ℕ) : ℕ := (exploSeq n).length

/-- **The parameters for known size `n`**: `N = n`, `D = X`, no tail, own clock `0`, stages from `1`. -/
noncomputable def known (n : ℕ) : Par := ⟨n, lenX n, 0, 0, 1, exploSeq n⟩

/-- **The program** for `n` nodes: the rule with the freeze at `horizon`; it declares when the stop
decision is true. -/
noncomputable def prog (n : ℕ) : GraphUniformProgram :=
  groupProgram St.init (capped (known n) (horizon n (lenX n))) St.agree

/-- The program is admissible in the weak Byzantine model with known size. -/
theorem prog_admissible (n : ℕ) : parts_weakK.uniformAdmissible (prog n) :=
  groupProgram_admissible _ _ _ rfl

/-- For known size, slot `i` may begin from own clock `i L` on. -/
theorem known_due (n i : ℕ) : (known n).due i = i * slotLen n (lenX n) (lenX n) := by
  show 0 + i * slotLen n (lenX n) (lenX n) + 0 * _ = _
  rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]

/-- For known size the coordinates are those of the schedule with the stages `1, 2, …`. -/
theorem known_coord (n i : ℕ) : (known n).coord i = coord n i := by
  show coord n (if i = 0 then 0 else stageStart n 1 + (i - 1)) = _
  rw [stageStart_one]
  split_ifs with h
  · rw [h]
  · rw [show 1 + (i - 1) = i by omega]

/-- a run of the program for `n` nodes by `k` agents -/
abbrev Run (n k : ℕ) (w : GraphAgentInstance) : Type :=
  GroupRun St.init (capped (known n) (horizon n (lenX n))) St.agree k w

/-- an agent of such a run -/
abbrev Ag (n k : ℕ) : Type := Agent St.init (capped (known n) (horizon n (lenX n))) St.agree k

/-- **The runs of #7072**: an admitted wake run of the program for `n` nodes with faulty set `F` under weak
faults, on a connected graph with `n` nodes, with distinct labels and at most `n` agents (in the model the
agents start on distinct nodes, `weak_start_injective`). -/
structure KnownRun {n k : ℕ} {w : GraphAgentInstance} (f : ℕ)
    (h : ((prog n).runAlgorithm k).program.agents = w.team) (e : Run n k w) (F : Set (Ag n k)) :
    Prop where
  run : ByzRun True f h e F
  size : w.n = n
  connected : w.H.Connected
  labels : Function.Injective w.labels
  team : w.team ≤ n

/-- **P2.4, the wake-up, known size.** Once a nonfaulty agent is active, every nonfaulty agent is active `X`
rounds later, so the ages of two of them differ by at most `X`. It gives `Close` (`KnownRun.close`).
Proved in `Agent.lean`. -/
def WakeStatement : Prop :=
  ∀ (n k f : ℕ) (w : GraphAgentInstance)
    (h : ((prog n).runAlgorithm k).program.agents = w.team) (e : Run n k w) (F : Set (Ag n k)),
    KnownRun f h e F → ∀ i ∉ F, ∀ j ∉ F, ∀ t,
      (i ∈ e.sched t → j ∈ e.sched (t + lenX n)) ∧ age e t i ≤ age e t j + lenX n

/-- **P2.5, the bounded register (L6), known size**, for every instance and every agent that has followed
the program so far, whether the model calls it good or not. By `regBounded_weakK` the same holds in the
model with known size. Proved in `Agent.lean`. -/
def RegisterStatement : Prop :=
  ∀ (n k f : ℕ) (w : GraphAgentInstance),
    parts_weakU.RegBoundedOnW (axes_weakU f) w ((prog n).runAlgorithm k).program

/-- The program for known size plays the rule until its decision is true or its clock is at the horizon. -/
theorem known_plays (n : ℕ) : Plays (known n) (capped (known n) (horizon n (lenX n))) (fun s => s)
    fun l s => s.agree = false ∧ s.clock < horizon n (lenX n) l where
  state l D d arr o s h := by rw [lift_id, capped_eq h.1 h.2]
  act l D d arr o s h _ := by rw [lift_id, capped_eq h.1 h.2]

namespace KnownRun
variable {n k f : ℕ} {w : GraphAgentInstance}
  {h : ((prog n).runAlgorithm k).program.agents = w.team} {e : Run n k w} {F : Set (Ag n k)}

/-- the first active round of an agent -/
noncomputable def wakeRound (e : Run n k w) (i : Ag n k) : ℕ := sInf {t | i ∈ e.sched t}

/-- Every nonfaulty agent is woken, by `WakeStatement`. -/
theorem woken (hw : WakeStatement) (K : KnownRun f h e F) (i : Ag n k) (hi : i ∉ F) :
    i ∈ e.sched (wakeRound e i) := by
  obtain ⟨t, g, hg, ht⟩ := K.run.wake.2.2
  have hgF : g ∉ F := fun hF => K.run.good g hF hg
  exact Nat.sInf_mem (s := {t | i ∈ e.sched t})
    ⟨_, (hw n k f w h e F K g hgF i hi t).1 ht⟩

/-- **The runs of #7072 are in the setting**, with `N = n` and `D = X`, once P2.4 is proved. -/
noncomputable def setting (hw : WakeStatement) (K : KnownRun f h e F) : Setting (known n) where
  S := St
  init := St.init
  dec := capped (known n) (horizon n (lenX n))
  stop := St.agree
  k := k
  w := w
  f := f
  agents := h
  e := e
  F := F
  π := fun s => s
  On := fun l s => s.agree = false ∧ s.clock < horizon n (lenX n) l
  enter := wakeRound e
  run := K.run
  plays := known_plays n
  explo := rfl
  size := K.size.le
  connected := K.connected
  labels := K.labels
  team := K.team
  active := fun i hi _ ht => K.run.wake.1.mono ht (woken hw K i hi)
  fresh := fun i hi => by
    have h1 : e.conf (wakeRound e i) i = e.conf 0 i :=
      dormant_conf (fun s _ => K.run.follows s i hi) fun s hs hm =>
        absurd (Nat.sInf_le (s := {t | i ∈ e.sched t}) hm) (not_le.2 hs)
    have h2 : shown e (wakeRound e i) i = shown e 0 i := by
      unfold shown reportedLabel; rw [h1]
    show (shown e (wakeRound e i) i).2 = St.init
    rw [h2, (K.run.start_facts i).2]

/-- The clock hypothesis of P3 for the runs of #7072, by `WakeStatement`. -/
theorem close (hw : WakeStatement) (K : KnownRun f h e F) : (K.setting hw).Close :=
  fun i hi j hj => Nat.sInf_le (s := {t | i ∈ e.sched t})
    ((hw n k f w h e F K j hj i hi _).1 (woken hw K j hj))

end KnownRun

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
