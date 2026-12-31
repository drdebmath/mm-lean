module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.Delay
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Theorems.UniversalExploration.RetraceWalk

@[expose] public section

/-!
# Labelled rendezvous in every connected graph, for every start delay (13 Nov 2026)

A lemma file of the family `rendezvous` for rows 1 and 7 of `verify/survey/rendezvous.md`
(`labelled`, `infinite-degrees`): their generated models are `Assemble.GraphAgentsDelay.assemble`
(timing `sync` with `start = delay`: each agent wakes in a round chosen by the adversary,
`IsDelayedFSync`; a dormant agent stays on its start and can be met).  The label-bit program of
`LabelBits` (`LabelledArbitrary.lean`) needs its blocks aligned, which a delay breaks.  This file
gives a program that meets under **every** delay, on every connected port-labelled graph, with
the register bounded over all delayed runs of an instance.

**The program `dProgram`** (two agents, one state, one data value, a register).  The run of an
agent is cut into **phases** `k = 0, 1, 2, …`; phase `k` has `k + 1` **segments** `i = 0, …, k`;
a segment has two **halves**; a half is the sequence of **blocks** `j = 0, …, k`.  In block `j`
the agent either **walks** the port list `portList j` (forward, reading the number `p` at a node
of degree `d` as the port `p mod d`, pushing the arrival ports, then back along the stack) or
**waits** exactly as long (`1 + 2 |portList j|` rounds).  It walks in every block of segment `i`
iff `code ℓ i` holds, where `code ℓ 0 = true` and `code ℓ (i + 1)` is bit `i` of its label `ℓ`.
An agent stops for good as soon as it sees the other agent at its node.

Every length depends only on the indices (`bl`, `off`, `E`, `S`, `U`), not on the graph, the
start or the label, and the agent is at its start at every block boundary.

**Meeting** (`solo_meet_delay`).  Let `A` wake first, `τ` rounds before `B`; `ℓ_AB` a list from
`A`'s start to `B`'s and `ℓ_BA` back (the graph is connected), with codes `m_AB, m_BA ≤ K₀`; and
`j₀` an index where the codes of the two labels differ.
* If `τ` is at least `U (K₀ + 1)`, `A`'s segment `0` of phase `K₀` (always walking) passes `B`'s
  start while `B` is still dormant there.
* Otherwise take the phase `k = max (max K₀ j₀) (U (K₀ + 1))`, whose half length `E k ≥ k + 1`
  exceeds `τ`.  In segment `j₀` one agent walks and the other waits; the walking agent's half
  (the second half for `A`, the first for `B`) lies inside the waiting agent's segment, and in its
  block `m_AB` (resp. `m_BA`) it stands on the other's start.

The meeting round, counted in each agent's own rounds, is at most `U (k + 1)`, which depends only
on the instance: so the register is bounded over every delayed run, whatever the delay.  This is
the source's idea ([Dessmark2006Deterministic]: segments of equal length per label symbol, a full
exploration inside the other agent's waiting segment), with the enumerating walk in place of the
source's exploration procedure and phases in place of the known bound; no time bound is claimed
(the generated rows have none).
-/

namespace MobilityMatters.Survey.Rendezvous.DelayRows

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Schedule

/-! ## 1. The plan -/

/-- **The code of a label**: segment `0` walks, segment `i + 1` walks iff bit `i` is set. -/
def code (ℓ i : ℕ) : Bool := if i = 0 then true else Nat.testBit ℓ (i - 1)

/-- The state: phase `k`, segment `i`, half `h`, block `j`, the ports still to follow, and the
stack (`r + 1`: leave by `r`; `0`: stay). -/
abbrev St : Type := ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ

/-- The state before the first round. -/
def sInit : St := (0, 0, 0, 0, portList 0, [])

/-- The first block after the block `j` of the half `h` of the segment `i` of the phase `k`. -/
def adv (k i h j : ℕ) : St :=
  if j < k then (k, i, h, j + 1, portList (j + 1), [])
  else if h = 0 then (k, i, 1, 0, portList 0, [])
  else if i < k then (k, i + 1, 0, 0, portList 0, [])
  else (k + 1, 0, 0, 0, portList 0, [])

/-- **One decision**, from the label, the degree `d`, the arrival ports and the state. -/
def dDecide (lab D d : ℕ) (arr : Fin D → Fin D) : St → St × AgentAct (Fin D)
  | (k, i, h, j, p :: rest, st) =>
    if code lab i then
      if hp : p % d < d ∧ p % d < D then
        ((k, i, h, j, rest, ((arr ⟨p % d, hp.2⟩).val + 1) :: st), .leave ⟨p % d, hp.2⟩)
      else ((k, i, h, j, rest, 0 :: st), .stay)
    else ((k, i, h, j, rest, 0 :: st), .stay)
  | (k, i, h, j, [], (r + 1) :: st) =>
    if hr : r < D then ((k, i, h, j, [], st), .leave ⟨r, hr⟩) else ((k, i, h, j, [], st), .stay)
  | (k, i, h, j, [], 0 :: st) => ((k, i, h, j, [], st), .stay)
  | (k, i, h, j, [], []) => (adv k i h j, .stay)

/-- A decision reads the arrival ports only below the degree `d`: two arrival functions that
agree there give the same decision.  (The engine masks the arrival port at ports `≥ d`.) -/
theorem dDecide_congr (lab D d : ℕ) (arr arr' : Fin D → Fin D)
    (h : ∀ q : Fin D, q.val < d → arr q = arr' q) (s : St) :
    dDecide lab D d arr s = dDecide lab D d arr' s := by
  obtain ⟨k, i, hh, j, l, st⟩ := s
  rcases l with _ | ⟨p, rest⟩
  · rcases st with _ | ⟨_ | r, st⟩ <;> rfl
  · simp only [dDecide]
    split_ifs with h1 h2
    · rw [h _ h2.1]
    · rfl
    · rfl

/-- The length of a block. -/
def bl (j : ℕ) : ℕ := 1 + (portList j).length + (portList j).length

/-- The start of the block `m` inside a half. -/
def off : ℕ → ℕ
  | 0 => 0
  | m + 1 => bl m + off m

/-- The length of a half of phase `k`. -/
def E (k : ℕ) : ℕ := off (k + 1)

/-- The length of a segment of phase `k`. -/
def S (k : ℕ) : ℕ := E k + E k

/-- The start of phase `k`. -/
def U : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * S k + U k

/-- Every block start is at least its block index: for all `m`, `m ≤ off m`,
where `off m` is the start of block `m` inside a half, summed from the block
lengths `bl`. -/
theorem off_ge : ∀ m, m ≤ off m
  | 0 => le_rfl
  | m + 1 => by have := off_ge m; simp only [off, bl]; omega

/-- `off` is monotone: if `h : m ≤ n`, then the start of block `m`,
`off m`, does not exceed the start of block `n`, `off n`. -/
theorem off_mono {m n : ℕ} (h : m ≤ n) : off m ≤ off n := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.of_le_succ h with h | h
    · have := ih h; simp only [off]; omega
    · rw [h]

/-- A half of phase `k` has length at least `k + 1`: `k + 1 ≤ E k`, where
`E k = off (k + 1)`. -/
theorem E_ge (k : ℕ) : k + 1 ≤ E k := off_ge _

/-- The forward part of block `m` ends inside the half. -/
theorem len_off_le (m k : ℕ) (hm : m ≤ k) : (portList m).length + off m ≤ E k := by
  have h1 : (portList m).length + off m ≤ off (m + 1) := by simp only [off, bl]; omega
  exact le_trans h1 (off_mono (by omega))

/-- The start of phase `k + 1` is the start of phase `k` plus the `k + 1`
segments of phase `k`: `U k + (k + 1) * S k = U (k + 1)`, by the definition
of `U`. -/
theorem U_succ_ge (k : ℕ) : U k + (k + 1) * S k = U (k + 1) := by
  simp only [U]; omega

/-- `U` is monotone: if `h : k ≤ l`, then the start of phase `k`,
`U k`, does not exceed the start of phase `l`, `U l`. -/
theorem U_mono {k l : ℕ} (h : k ≤ l) : U k ≤ U l := by
  induction l with
  | zero => rw [Nat.le_zero.1 h]
  | succ l ih =>
    rcases Nat.of_le_succ h with h | h
    · have := ih h; simp only [U]; omega
    · rw [h]

/-- Phase `k + 1` starts no earlier than `k`: `k ≤ U (k + 1)`, since each
segment of phase `k` has length `S k ≥ 1`. -/
theorem le_U_succ (k : ℕ) : k ≤ U (k + 1) := by
  have h1 : 1 ≤ S k := by have := E_ge k; unfold S; omega
  have : k * 1 ≤ k * S k := Nat.mul_le_mul_left _ h1
  simp only [U]; nlinarith

/-! ## 2. The walk on a port-labelled graph -/

section walker

variable {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ)

/-- **One step of the solo run**, on the graph. -/
def dStep (x : V × St) : V × St :=
  (actMove G x.1 (dDecide lab D (G.degree x.1) (G.rev x.1) x.2).2,
    (dDecide lab D (G.degree x.1) (G.rev x.1) x.2).1)

/-- One forward step in a walking segment. From `(u, (k, i, h, j, p :: rest, st))`,
with `hc : code lab i = true`, `dStep G lab` consumes the head port `p` and
leaves `rest` and the indices `k, i, h, j` unchanged. If `p % G.degree u`
is a valid port at `u` (below both `G.degree u` and `D`), the agent moves to
`G.nbr u ⟨p % G.degree u, hp.2⟩` and pushes the arrival port plus one onto
`st`; otherwise it stays at `u` and pushes `0` onto `st`. -/
theorem step_walk_fwd (u : V) (k i h j p : ℕ) (rest st : List ℕ) (hc : code lab i = true) :
    dStep G lab (u, (k, i, h, j, p :: rest, st)) =
      if hp : p % G.degree u < G.degree u ∧ p % G.degree u < D then
        (G.nbr u ⟨p % G.degree u, hp.2⟩,
          (k, i, h, j, rest, ((G.rev u ⟨p % G.degree u, hp.2⟩).val + 1) :: st))
      else (u, (k, i, h, j, rest, 0 :: st)) := by
  unfold dStep
  simp only [dDecide, hc, ite_true]
  split_ifs with hp
  · exact Prod.ext (ite_eq_left hp.1) rfl
  · rfl

/-- One forward step in a waiting segment. From `(u, (k, i, h, j, p :: rest, st))`,
with `hc : code lab i = false`, `dStep G lab` stays at `u` regardless of
`p`, consumes the head port `p`, leaves the indices `k, i, h, j` unchanged,
and pushes `0` onto `st`. -/
theorem step_wait_fwd (u : V) (k i h j p : ℕ) (rest st : List ℕ) (hc : code lab i = false) :
    dStep G lab (u, (k, i, h, j, p :: rest, st)) = (u, (k, i, h, j, rest, 0 :: st)) := by
  unfold dStep
  simp only [dDecide, hc]
  rfl

/-- One backward step on a stack entry `r + 1`, with the port list empty.
From `(x, (k, i, h, j, [], (r + 1) :: st))`, `dStep G lab` pops the stack
entry and leaves the indices `k, i, h, j` unchanged. If `r < D` and `r` is a port of `x`
(`r < G.degree x`), the agent moves to `G.nbr x ⟨r, hr.1⟩`; otherwise it stays at `x`. -/
theorem step_back_succ (x : V) (k i h j r : ℕ) (st : List ℕ) :
    dStep G lab (x, (k, i, h, j, [], (r + 1) :: st)) =
      if hr : r < D ∧ r < G.degree x then (G.nbr x ⟨r, hr.1⟩, (k, i, h, j, [], st))
      else (x, (k, i, h, j, [], st)) := by
  unfold dStep
  simp only [dDecide]
  by_cases hD : r < D
  · rw [dite_eq_left hD]
    by_cases hd : r < G.degree x
    · rw [dite_eq_left ⟨hD, hd⟩]
      exact Prod.ext (ite_eq_left hd) rfl
    · rw [dite_eq_right (fun h => hd h.2)]
      exact Prod.ext (ite_eq_right hd) rfl
  · rw [dite_eq_right hD, dite_eq_right (fun h => hD h.1)]
    rfl

/-- One backward step on a stack entry `0`, with the port list empty.
From `(x, (k, i, h, j, [], 0 :: st))`, `dStep G lab` stays at `x`, pops the
stack entry, and leaves the indices `k, i, h, j` unchanged. -/
theorem step_back_zero (x : V) (k i h j : ℕ) (st : List ℕ) :
    dStep G lab (x, (k, i, h, j, [], 0 :: st)) = (x, (k, i, h, j, [], st)) := rfl

/-- One step with both lists empty. From `(x, (k, i, h, j, [], []))`,
`dStep G lab` stays at `x` and advances the state to `adv k i h j`. -/
theorem step_adv (x : V) (k i h j : ℕ) :
    dStep G lab (x, (k, i, h, j, [], [])) = (x, adv k i h j) := rfl

/-- In a walking segment, `hc : code lab i = true`, iterating `dStep G lab`
`ℓ.length` times from `(u, (k, i, h, j, ℓ, st))` ends at `follow G u ℓ`,
with the indices `k, i, h, j` unchanged, the port list empty, and the
stack `fwdStack G u ℓ ++ st`. -/
theorem iterate_fwd_walk (k i h j : ℕ) (hc : code lab i = true) :
    ∀ (ℓ : List ℕ) (u : V) (st : List ℕ),
    (dStep G lab)^[ℓ.length] (u, (k, i, h, j, ℓ, st)) =
      (follow G u ℓ, (k, i, h, j, [], fwdStack G u ℓ ++ st))
  | [], u, st => rfl
  | p :: ℓ, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, step_walk_fwd G lab u k i h j p ℓ st hc]
    by_cases hp : p % G.degree u < G.degree u ∧ p % G.degree u < D
    · rw [dite_eq_left hp, iterate_fwd_walk k i h j hc ℓ, follow, fwdStack, dite_eq_left hp,
        dite_eq_left hp]
      simp
    · rw [dite_eq_right hp, iterate_fwd_walk k i h j hc ℓ, follow, fwdStack, dite_eq_right hp,
        dite_eq_right hp]
      simp

/-- In a waiting segment, `hc : code lab i = false`, iterating `dStep G lab`
`ℓ.length` times from `(u, (k, i, h, j, ℓ, st))` stays at `u`, with the
indices `k, i, h, j` unchanged, the port list empty, and the stack
`List.replicate ℓ.length 0 ++ st`. -/
theorem iterate_fwd_wait (k i h j : ℕ) (hc : code lab i = false) :
    ∀ (ℓ : List ℕ) (u : V) (st : List ℕ),
    (dStep G lab)^[ℓ.length] (u, (k, i, h, j, ℓ, st)) =
      (u, (k, i, h, j, [], List.replicate ℓ.length 0 ++ st))
  | [], u, st => rfl
  | p :: ℓ, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, step_wait_fwd G lab u k i h j p ℓ st hc,
      iterate_fwd_wait k i h j hc ℓ, List.replicate_succ']
    simp

/-- The backward part of a block: iterating `dStep G lab` `st.length`
times from `(x, (k, i, h, j, [], st ++ rest))` ends at `retrace G x st`,
with the indices `k, i, h, j` unchanged, the port list empty, and the
stack `rest`. -/
theorem iterate_back (k i h j : ℕ) : ∀ (st : List ℕ) (x : V) (rest : List ℕ),
    (dStep G lab)^[st.length] (x, (k, i, h, j, [], st ++ rest)) =
      (retrace G x st, (k, i, h, j, [], rest))
  | [], x, rest => rfl
  | 0 :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, step_back_zero,
      iterate_back k i h j st, retrace]
  | (r + 1) :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, step_back_succ]
    by_cases hr : r < D ∧ r < G.degree x
    · rw [dite_eq_left hr, iterate_back k i h j st, retrace, dite_eq_left hr]
    · rw [dite_eq_right hr, iterate_back k i h j st, retrace, dite_eq_right hr]

/-- **A block returns to its start**, and the next block begins there. -/
theorem iterate_block (u : V) (k i h j : ℕ) :
    (dStep G lab)^[bl j] (u, (k, i, h, j, portList j, [])) = (u, adv k i h j) := by
  unfold bl
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  cases hc : code lab i
  · rw [iterate_fwd_wait G lab k i h j hc]
    have h' := iterate_back G lab k i h j (List.replicate (portList j).length 0) u []
    rw [List.length_replicate, List.append_nil] at h'
    rw [List.append_nil, h', retrace_zeros]
    rfl
  · rw [iterate_fwd_walk G lab k i h j hc]
    have h' := iterate_back G lab k i h j (fwdStack G u (portList j)) (follow G u (portList j)) []
    rw [fwdStack_length, List.append_nil] at h'
    rw [List.append_nil, h', retrace_fwd]
    rfl

/-- **The blocks of a half**, at their start times. -/
theorem reach_block (u : V) (k i h : ℕ) : ∀ m, m ≤ k →
    (dStep G lab)^[off m] (u, (k, i, h, 0, portList 0, [])) = (u, (k, i, h, m, portList m, []))
  | 0, _ => rfl
  | m + 1, hm => by
    rw [off, Function.iterate_add_apply, reach_block u k i h m (by omega), iterate_block, adv,
      ite_eq_left (by omega)]

/-- **A half.** -/
theorem iterate_half (u : V) (k i h : ℕ) :
    (dStep G lab)^[E k] (u, (k, i, h, 0, portList 0, [])) = (u, adv k i h k) := by
  rw [E, off, Function.iterate_add_apply, reach_block G lab u k i h k le_rfl, iterate_block]

/-- The start of the next segment. -/
def nextSeg (k i : ℕ) : St :=
  if i < k then (k, i + 1, 0, 0, portList 0, []) else (k + 1, 0, 0, 0, portList 0, [])

/-- **A segment.** -/
theorem iterate_seg (u : V) (k i : ℕ) :
    (dStep G lab)^[S k] (u, (k, i, 0, 0, portList 0, [])) = (u, nextSeg k i) := by
  rw [S, Function.iterate_add_apply, iterate_half, adv, ite_eq_right (lt_irrefl k), ite_eq_left rfl,
    iterate_half, adv, ite_eq_right (lt_irrefl k), ite_eq_right (by omega)]
  rfl

/-- **The segments of a phase**, at their start times. -/
theorem reach_seg (u : V) (k : ℕ) : ∀ i, i ≤ k →
    (dStep G lab)^[i * S k] (u, (k, 0, 0, 0, portList 0, [])) = (u, (k, i, 0, 0, portList 0, []))
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | i + 1, hi => by
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, reach_seg u k i (by omega),
      iterate_seg, nextSeg, ite_eq_left (by omega)]

/-- **The phases**, at their start times. -/
theorem reach_phase (u : V) : ∀ k,
    (dStep G lab)^[U k] (u, sInit) = (u, (k, 0, 0, 0, portList 0, []))
  | 0 => rfl
  | k + 1 => by
    rw [U, Nat.succ_mul, Nat.add_comm (k * S k), Function.iterate_add_apply,
      Function.iterate_add_apply, reach_phase u k, reach_seg G lab u k k le_rfl, iterate_seg,
      nextSeg, ite_eq_right (lt_irrefl k)]

/-- **A walking block reaches the end of its list**, in the first half. -/
theorem explore_at0 (u : V) (k i m : ℕ) (hi : i ≤ k) (hm : m ≤ k) (hc : code lab i = true) :
    ((dStep G lab)^[(portList m).length + off m + i * S k + U k] (u, sInit)).1 =
      follow G u (portList m) := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    reach_phase, reach_seg G lab u k i hi, reach_block G lab u k i 0 m hm,
    iterate_fwd_walk G lab k i 0 m hc]

/-- **A walking block reaches the end of its list**, in the second half. -/
theorem explore_at1 (u : V) (k i m : ℕ) (hi : i ≤ k) (hm : m ≤ k) (hc : code lab i = true) :
    ((dStep G lab)^[(portList m).length + off m + E k + i * S k + U k] (u, sInit)).1 =
      follow G u (portList m) := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, reach_phase, reach_seg G lab u k i hi, iterate_half, adv,
    ite_eq_right (lt_irrefl k), ite_eq_left rfl, reach_block G lab u k i 1 m hm,
    iterate_fwd_walk G lab k i 1 m hc]

/-- In a waiting segment, the agent stays where it is until the end of its block. -/
theorem stay_all (u : V) (k i h j : ℕ) (hc : code lab i = false) :
    ∀ n (rest st : List ℕ), (∀ r ∈ st, r = 0) → n ≤ 2 * rest.length + st.length + 1 →
      ((dStep G lab)^[n] (u, (k, i, h, j, rest, st))).1 = u
  | 0, _, _, _, _ => rfl
  | n + 1, p :: rest, st, hz, hn => by
    rw [Function.iterate_succ_apply, step_wait_fwd G lab u k i h j p rest st hc]
    refine stay_all u k i h j hc n rest (0 :: st) ?_ ?_
    · intro r hr
      rcases List.mem_cons.1 hr with h | h
      · exact h
      · exact hz r h
    · simp only [List.length_cons] at hn ⊢; omega
  | n + 1, [], r :: st, hz, hn => by
    have hr : r = 0 := hz r (List.mem_cons_self ..)
    subst hr
    rw [Function.iterate_succ_apply, step_back_zero]
    refine stay_all u k i h j hc n [] st (fun r hr => hz r (List.mem_cons_of_mem _ hr)) ?_
    simp only [List.length_cons, List.length_nil] at hn ⊢; omega
  | n + 1, [], [], _, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    rfl

/-- In a waiting segment the agent stays on its node for the whole half. -/
theorem wait_half (u : V) (k i h : ℕ) (hc : code lab i = false) :
    ∀ m, m ≤ k + 1 → ∀ n ≤ off m,
      ((dStep G lab)^[n] (u, (k, i, h, 0, portList 0, []))).1 = u
  | 0, _, n, hn => by rw [Nat.le_zero.1 hn]; rfl
  | m + 1, hm, n, hn => by
    by_cases hle : n ≤ off m
    · exact wait_half u k i h hc m (by omega) n hle
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + off m := ⟨n - off m, by omega⟩
      rw [Function.iterate_add_apply, reach_block G lab u k i h m (by omega)]
      refine stay_all G lab u k i h m hc n' _ [] (by simp) ?_
      simp only [off, bl] at hn
      simp only [List.length_nil]; omega

/-- **In a waiting segment the agent stays on its start** for the whole segment. -/
theorem wait_at (u : V) (k i n : ℕ) (hi : i ≤ k) (hn : n ≤ S k) (hc : code lab i = false) :
    ((dStep G lab)^[n + i * S k + U k] (u, sInit)).1 = u := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, reach_phase,
    reach_seg G lab u k i hi]
  by_cases hle : n ≤ E k
  · exact wait_half G lab u k i 0 hc (k + 1) le_rfl n hle
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + E k := ⟨n - E k, by omega⟩
    rw [Function.iterate_add_apply, iterate_half, adv, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
    exact wait_half G lab u k i 1 hc (k + 1) le_rfl n' (by unfold S at hn; exact (by unfold E at hn; omega))

end walker

/-! ## 3. The solo runs meet, for every delay -/

section solo

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- **One direction**: `A` (label `la`, start `sa`) wakes at `wa`, `B` at `wb ≥ wa`. -/
theorem solo_meet_dir (la lb : ℕ) (sa sb : V) (mab mba K0 j0 : ℕ)
    (hab : follow G sa (portList mab) = sb) (hba : follow G sb (portList mba) = sa)
    (hmab : mab ≤ K0) (hmba : mba ≤ K0) (hj0 : code la j0 ≠ code lb j0)
    (wa wb : ℕ) (hw : wa ≤ wb) :
    ∃ g, g - wa ≤ U (max (max K0 j0) (U (K0 + 1)) + 1) ∧
      g - wb ≤ U (max (max K0 j0) (U (K0 + 1)) + 1) ∧
      ((dStep G la)^[g - wa] (sa, sInit)).1 = ((dStep G lb)^[g - wb] (sb, sInit)).1 := by
  set k := max (max K0 j0) (U (K0 + 1)) with hk
  have hKk : K0 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hjk : j0 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hUk : U (K0 + 1) ≤ k := le_max_right _ _
  have hUmono : U (K0 + 1) ≤ U (k + 1) := U_mono (by omega)
  have hEk := E_ge k
  have hUs := U_succ_ge k
  have hj0S : (j0 + 1) * S k ≤ (k + 1) * S k := Nat.mul_le_mul_right _ (by omega)
  have hla0 : code la 0 = true := rfl
  set t1 := (portList mab).length + off mab + 0 * S K0 + U K0 with ht1
  have ht1le : t1 ≤ U (K0 + 1) := by
    have := len_off_le mab K0 hmab
    have h2 := U_succ_ge K0
    have h3 : E K0 ≤ (K0 + 1) * S K0 := by
      have : 1 * S K0 ≤ (K0 + 1) * S K0 := Nat.mul_le_mul_right _ (by omega)
      unfold S at this ⊢; omega
    rw [ht1, Nat.zero_mul]; omega
  by_cases hlong : wb - wa ≥ t1
  · -- the long delay: `A` passes `B`'s start while `B` is dormant
    refine ⟨wa + t1, by omega, by omega, ?_⟩
    rw [show wa + t1 - wa = t1 by omega, show wa + t1 - wb = 0 by omega, ht1,
      explore_at0 G la sa K0 0 mab (Nat.zero_le _) hmab hla0, hab]
    rfl
  · have hτ : wb - wa ≤ E k := by omega
    generalize hP : j0 * S k = P at *
    have hP' : P + S k ≤ (k + 1) * S k := by rw [← hP, ← Nat.succ_mul]; exact hj0S
    have hS : S k = E k + E k := rfl
    clear hj0S
    generalize hQ : (k + 1) * S k = Q at *
    cases hA : code la j0
    · have hB : code lb j0 = true := by
        cases h : code lb j0
        · rw [hA, h] at hj0; exact absurd rfl hj0
        · rfl
      -- `B` walks segment `j0`, `A` waits: `B`'s first half lies in `A`'s segment
      have hlo := len_off_le mba k (by omega)
      refine ⟨wb + ((portList mba).length + off mba + P + U k), ?_, ?_, ?_⟩
      · omega
      · omega
      · have e1 := explore_at0 G lb sb k j0 mba hjk (by omega) hB
        rw [hP] at e1
        rw [show wb + ((portList mba).length + off mba + P + U k) - wb =
          (portList mba).length + off mba + P + U k by omega, e1, hba]
        have e2 := wait_at G la sa k j0 ((wb - wa) + (portList mba).length + off mba) hjk
          (by omega) hA
        rw [hP] at e2
        rw [show wb + ((portList mba).length + off mba + P + U k) - wa =
          (wb - wa) + (portList mba).length + off mba + P + U k by omega, e2]
    · have hB : code lb j0 = false := by
        cases h : code lb j0
        · rfl
        · rw [hA, h] at hj0; exact absurd rfl hj0
      -- `A` walks segment `j0`, `B` waits: `A`'s second half lies in `B`'s segment
      have hlo := len_off_le mab k (by omega)
      refine ⟨wa + ((portList mab).length + off mab + E k + P + U k), ?_, ?_, ?_⟩
      · omega
      · omega
      · have e1 := explore_at1 G la sa k j0 mab hjk (by omega) hA
        rw [hP] at e1
        rw [show wa + ((portList mab).length + off mab + E k + P + U k) - wa =
          (portList mab).length + off mab + E k + P + U k by omega, e1, hab]
        have e2 := wait_at G lb sb k j0 ((portList mab).length + off mab + E k - (wb - wa)) hjk
          (by omega) hB
        rw [hP] at e2
        rw [show wa + ((portList mab).length + off mab + E k + P + U k) - wb =
          (portList mab).length + off mab + E k - (wb - wa) + P + U k by omega, e2]

/-- **Distinct labels have distinct codes somewhere.** -/
theorem exists_code {x y : ℕ} (h : x ≠ y) : ∃ j, code x j ≠ code y j := by
  by_contra hc
  push Not at hc
  exact h (Nat.eq_of_testBit_eq fun i => by simpa [code] using hc (i + 1))

/-- **The solo runs of two distinct labels meet, for every pair of wake-up rounds, within a
number of own rounds that depends only on the graph, the labels and the starts.** -/
theorem solo_meet_delay (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (la lb : ℕ) (hne : la ≠ lb) (sa sb : V) :
    ∃ K, ∀ wa wb, ∃ g, g - wa ≤ K ∧ g - wb ≤ K ∧
      ((dStep G la)^[g - wa] (sa, sInit)).1 = ((dStep G lb)^[g - wb] (sb, sInit)).1 := by
  obtain ⟨ℓab, hℓab⟩ := exists_follow G H compat hconn sa sb
  obtain ⟨ℓba, hℓba⟩ := exists_follow G H compat hconn sb sa
  obtain ⟨j0, hj0⟩ := exists_code hne
  set mab := Encodable.encode ℓab
  set mba := Encodable.encode ℓba
  have hab : follow G sa (portList mab) = sb := by rw [portList_encode]; exact hℓab
  have hba : follow G sb (portList mba) = sa := by rw [portList_encode]; exact hℓba
  refine ⟨U (max (max (max mab mba) j0) (U (max mab mba + 1)) + 1), fun wa wb => ?_⟩
  rcases le_total wa wb with hw | hw
  · exact solo_meet_dir G la lb sa sb mab mba (max mab mba) j0 hab hba (le_max_left _ _)
      (le_max_right _ _) hj0 wa wb hw
  · obtain ⟨g, h1, h2, h3⟩ := solo_meet_dir G lb la sb sa mba mab (max mab mba) j0 hba hab
      (le_max_right _ _) (le_max_left _ _) (Ne.symm hj0) wb wa hw
    exact ⟨g, h2, h1, h3.symm⟩

end solo

/-! ## 4. The program in the engine -/

attribute [local irreducible] dDecide sInit

/-- **The program**: two agents, one state, one data value, a register holding the encoded state
`St`.  An agent that sees the other one stays for ever. -/
def dProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode sInit : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (dDecide (snap.own.label.getD 0) D snap.degree snap.arrival
            (Denumerable.ofNat St snap.own.reg)).1 : ℕ) },
        (dDecide (snap.own.label.getD 0) D snap.degree snap.arrival
          (Denumerable.ofNat St snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def dAlgorithm : GraphAgentAlgorithm where
  program := dProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents (it reads only their number). -/
theorem d_admissible (axes : GraphAgentAxes) : axes.communication = .none → dProgram.Silent :=
  fun _ _ _ _ => rfl

section step

variable {w : GraphAgentInstance} (active : Set (Fin dProgram.agents))
  (adv : (graphAgentSystem w dProgram).Adv) (c : GraphAgentConf w dProgram)

/-- The (node, state) of an agent. -/
def dpOf (c : GraphAgentConf w dProgram) (i : Fin dProgram.agents) : Fin w.n × St :=
  ((c i).1.1, Denumerable.ofNat St (c i).1.2.reg)

/-- The `extra` count seen by agent `i` in the look `adv` of configuration
`c` is the number of agents at `i`'s node: the cardinality of the filter
of `Finset.univ` by `(c a).1.1 = (c i).1.1`. -/
theorem d_look_extra (i : Fin dProgram.agents) :
    ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

/-- If `a ≠ b` and `a` and `b` are at different nodes
(`(c a).1.1 ≠ (c b).1.1`), then `b`'s look has `extra < 2`: only `b`
itself is counted. -/
theorem d_extra_lt_two {a b : Fin dProgram.agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [d_look_extra]
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := by
        have h1 := x.isLt; have h2 := a.isLt; have h3 := b.isLt
        have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have h5 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        change x.val < 2 at h1; change a.val < 2 at h2; change b.val < 2 at h3
        exact Fin.ext (by omega)
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

/-- If `a ≠ b` and `a` and `b` are at the same node
(`(c a).1.1 = (c b).1.1`), then `b`'s look has `2 ≤ extra`: both `a`
and `b` are counted. -/
theorem d_two_le_extra {a b : Fin dProgram.agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) b).extra := by
  rw [d_look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

theorem d_step_label (i : Fin dProgram.agents) :
    (Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- An agent that sees another agent at its node keeps its node and its light. -/
theorem d_step_still (i : Fin dProgram.agents)
    (hs : 2 ≤ ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : dProgram.compute w.D (c i).2
        ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i) =
        (⟨0, dProgram.hstates⟩,
          ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

theorem d_move_eq (pos : Fin dProgram.agents → (graphAgentSystem w dProgram).Pos ×
      (graphAgentSystem w dProgram).Light) (i : Fin dProgram.agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w dProgram).move adv pos i act = actMove w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active agent that is alone makes one step of its solo run. -/
theorem d_step_walk (i : Fin dProgram.agents) (hi : i ∈ active) (lab : ℕ)
    (hl : (c i).1.2.label = some lab)
    (hx : ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).extra < 2) :
    dpOf (Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w)
      active adv c) i = dStep w.G lab (dpOf c i) := by
  unfold dpOf Common.step
  simp only [hi, ite_true]
  have hc : dProgram.compute w.D (c i).2
      ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i) =
      (⟨0, dProgram.hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (dDecide lab w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
            (Denumerable.ofNat St (c i).1.2.reg)).1 : ℕ) },
        (dDecide lab w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
          (Denumerable.ofNat St (c i).1.2.reg)).2) := by
    have h1 : ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).own.label.getD 0
        = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1, dDecide_congr lab w.D
      ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).degree
      ((graphAgentSystem w dProgram).look adv (fun j => (c j).1) i).arrival
      (w.G.rev (c i).1.1) (fun q hq => ite_eq_left hq)]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold dStep
  rw [Denumerable.ofNat_encode, d_move_eq]

theorem d_step_idle (i : Fin dProgram.agents) (hi : i ∉ active) :
    Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w) active adv c i = c i := by
  unfold Common.step
  simp only [hi, ite_false]

end step

/-! ## 5. The delayed runs -/

section run

variable {w : GraphAgentInstance}
  (e : Common.RelaxedExecution (graphAgentSystem w dProgram) (dProgram.toAlgorithm w))
  (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin dProgram.agents → ℕ)
  (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t)
include hfol

theorem d_conf_succ_eq (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

theorem d_label_const (i : Fin dProgram.agents) :
    ∀ t, (e.conf t i).1.2.label = (e.conf 0 i).1.2.label
  | 0 => rfl
  | t + 1 => by rw [d_conf_succ_eq e hfol, d_step_label, d_label_const i t]

variable (a b : Fin dProgram.agents) (hab : a ≠ b) (la lb : ℕ)
  (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
  (r0 : ℕ)
  (hr0 : ((dStep w.G la)^[r0 - wake a] (dpOf (e.conf 0) a)).1 =
    ((dStep w.G lb)^[r0 - wake b] (dpOf (e.conf 0) b)).1)
  (hmin : ∀ r < r0, ((dStep w.G la)^[r - wake a] (dpOf (e.conf 0) a)).1 ≠
    ((dStep w.G lb)^[r - wake b] (dpOf (e.conf 0) b)).1)
include hds hab hla hlb hr0 hmin

/-- **The run follows the solo runs, each from its wake-up round, until their first common node,
and stays there.** -/
theorem d_run_eq : ∀ t,
    dpOf (e.conf t) a = (dStep w.G la)^[min t r0 - wake a] (dpOf (e.conf 0) a) ∧
    dpOf (e.conf t) b = (dStep w.G lb)^[min t r0 - wake b] (dpOf (e.conf 0) b)
  | 0 => by simp
  | t + 1 => by
    obtain ⟨ha, hb⟩ := d_run_eq t
    have hla' : (e.conf t a).1.2.label = some la := (d_label_const e hfol a t).trans hla
    have hlb' : (e.conf t b).1.2.label = some lb := (d_label_const e hfol b t).trans hlb
    have hpa : (e.conf t a).1.1 = (dpOf (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (dpOf (e.conf t) b).1 := rfl
    rw [d_conf_succ_eq e hfol]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      have one : ∀ (i j : Fin dProgram.agents) (lab : ℕ), i ≠ j →
          (e.conf t i).1.2.label = some lab → (e.conf t i).1.1 ≠ (e.conf t j).1.1 →
          dpOf (e.conf t) i = (dStep w.G lab)^[min t r0 - wake i] (dpOf (e.conf 0) i) →
          dpOf (Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t)) i =
            (dStep w.G lab)^[min (t + 1) r0 - wake i] (dpOf (e.conf 0) i) := by
        intro i j lab hij hl hn hi
        rw [min_eq_left (show t + 1 ≤ r0 by omega)]
        rw [min_eq_left ht.le] at hi
        by_cases hw : wake i ≤ t
        · rw [d_step_walk _ _ _ i ((hds t i).2 hw) lab hl
            (d_extra_lt_two _ _ (Ne.symm hij) (Ne.symm hn)), hi,
            show t + 1 - wake i = (t - wake i) + 1 by omega, Function.iterate_succ_apply']
        · have hidle := d_step_idle (e.sched t) (e.adv t) (e.conf t) i
            (fun h => hw ((hds t i).1 h))
          unfold dpOf at hi ⊢
          rw [hidle, hi, show t + 1 - wake i = t - wake i by omega]
      exact ⟨one a b la hab hla' hne ha, one b a lb (Ne.symm hab) hlb' (Ne.symm hne) hb⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have keep : ∀ (i j : Fin dProgram.agents), i ≠ j → (e.conf t i).1.1 = (e.conf t j).1.1 →
          (Common.step (graphAgentSystem w dProgram) (dProgram.toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t) i).1 = (e.conf t i).1 := by
        intro i j hij hq
        by_cases hact : i ∈ e.sched t
        · exact d_step_still (e.sched t) (e.adv t) (e.conf t) i
            (d_two_le_extra _ _ (Ne.symm hij) hq.symm)
        · rw [d_step_idle (e.sched t) (e.adv t) (e.conf t) i hact]
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold dpOf at ha ⊢; rw [keep a b hab heq]; exact ha
      · unfold dpOf at hb ⊢; rw [keep b a (Ne.symm hab) heq.symm]; exact hb

/-- **The two agents meet at the round `r0`.** -/
theorem d_meets : (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
  have h := d_run_eq e hfol wake hds a b hab la lb hla hlb r0 hr0 hmin r0
  rw [min_self] at h
  change (dpOf (e.conf r0) a).1 = (dpOf (e.conf r0) b).1
  rw [h.1, h.2]; exact hr0

end run

/-! ## 6. The discharge, for any synchronous axes with unique labels and fault budget `0` -/

section generic

variable (axes : GraphAgentAxes)

/-- The algorithm, in the generated model with a delay. -/
def dAlgoOf : (composeDelay axes familyGoal (partsOf axes familyGoal)).Algo :=
  ⟨dAlgorithm, fun _ _ _ _ => rfl⟩

theorem d_follows_of_execOk (hfaults : axes.faults = .none)
    {w : GraphAgentInstance} (h : dProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w dProgram) (dProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e) : ∀ t i, e.FollowsStep t i := by
  -- `dProgram` is silent, so it takes the same step in the global view (hub task 362)
  cases hc : (communicationOf axes.communication).glob
  · exact execOk_noFaults hfaults hok hc
  · exact (noFaults_viewAs_of_silent (fun _ _ _ => rfl) true e).1
      (execOk_noFaults_global hfaults hok hc)

theorem d_initial_label (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (h : dProgram.agents = w.team) (i : Fin dProgram.agents) :
    ((partsOf axes familyGoal).initialConf w dProgram h i).1.2.label =
      some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

theorem d_initial_dp (w : GraphAgentInstance) (h : dProgram.agents = w.team)
    (i : Fin dProgram.agents) :
    dpOf ((partsOf axes familyGoal).initialConf w dProgram h) i = (w.start (Fin.cast h i), sInit) := by
  have hreg : ((partsOf axes familyGoal).initialConf w dProgram h i).1.2.reg =
      Encodable.encode sInit := rfl
  have hpos : ((partsOf axes familyGoal).initialConf w dProgram h i).1.1 =
      w.start (Fin.cast h i) := rfl
  unfold dpOf
  rw [hreg, hpos, Denumerable.ofNat_encode]

/-- The two agents of the team of two. -/
theorem two_agents (a b i : Fin dProgram.agents) (hab : a ≠ b) : i = a ∨ i = b := by
  have h1 := i.isLt; have h2 := a.isLt; have h3 := b.isLt
  have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  change i.val < 2 at h1; change a.val < 2 at h2; change b.val < 2 at h3
  rcases Nat.lt_or_ge i.val 1 with h5 | h5
  · by_cases h6 : a.val = 0
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  · by_cases h6 : a.val = 1
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))

omit axes in
/-- **The facts of a two-agent instance**: a bound `K` on the own rounds, the same for every
pair of wake-up rounds, and for each pair the first meeting round of the solo runs. -/
theorem d_instance_facts (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected) :
    ∃ K, ∀ wake : Fin dProgram.agents → ℕ,
    ∃ (a b : Fin dProgram.agents) (r0 : ℕ), a ≠ b ∧ r0 - wake a ≤ K ∧ r0 - wake b ≤ K ∧
      ((dStep w.G (w.labels (Fin.cast hteam.symm a)))^[r0 - wake a]
          (w.start (Fin.cast hteam.symm a), sInit)).1 =
        ((dStep w.G (w.labels (Fin.cast hteam.symm b)))^[r0 - wake b]
          (w.start (Fin.cast hteam.symm b), sInit)).1 ∧
      ∀ r < r0, ((dStep w.G (w.labels (Fin.cast hteam.symm a)))^[r - wake a]
          (w.start (Fin.cast hteam.symm a), sInit)).1 ≠
        ((dStep w.G (w.labels (Fin.cast hteam.symm b)))^[r - wake b]
          (w.start (Fin.cast hteam.symm b), sInit)).1 := by
  classical
  let a : Fin dProgram.agents := ⟨0, by decide⟩
  let b : Fin dProgram.agents := ⟨1, by decide⟩
  have hab : a ≠ b := by decide
  have hne : w.labels (Fin.cast hteam.symm a) ≠ w.labels (Fin.cast hteam.symm b) :=
    fun he => hab (Fin.cast_injective _ (hinj he))
  obtain ⟨K, hK⟩ := solo_meet_delay w.G w.H w.compat hconn _ _ hne
    (w.start (Fin.cast hteam.symm a)) (w.start (Fin.cast hteam.symm b))
  refine ⟨K, fun wake => ?_⟩
  obtain ⟨g, hga, hgb, hg⟩ := hK (wake a) (wake b)
  have hex : ∃ t, ((dStep w.G (w.labels (Fin.cast hteam.symm a)))^[t - wake a]
          (w.start (Fin.cast hteam.symm a), sInit)).1 =
        ((dStep w.G (w.labels (Fin.cast hteam.symm b)))^[t - wake b]
          (w.start (Fin.cast hteam.symm b), sInit)).1 := ⟨g, hg⟩
  have hle := Nat.find_min' hex hg
  exact ⟨a, b, Nat.find hex, hab, le_trans (Nat.sub_le_sub_right hle _) hga,
    le_trans (Nat.sub_le_sub_right hle _) hgb, Nat.find_spec hex,
    fun r hr => Nat.find_min hex hr⟩

variable (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
include hids hfaults

/-- **The program solves every two-agent instance with distinct labels on a connected graph,
whatever the delay**: the agents meet in every delayed run, and the register is bounded over all
delayed runs of the instance. -/
theorem d_solves (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected) :
    (composeDelay axes familyGoal (partsOf axes familyGoal)).Solves (dAlgoOf axes) w := by
  obtain ⟨K, hK⟩ := d_instance_facts w hteam hinj hconn
  have hrun : ∀ (h' : dProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w dProgram) (dProgram.toAlgorithm w))
      (wake : Fin dProgram.agents → ℕ), (∀ t i, i ∈ e.sched t ↔ wake i ≤ t) →
      e.conf 0 = (partsOf axes familyGoal).initialConf w dProgram h' →
      (partsOf axes familyGoal).execOk axes w h' e →
      (∃ (a' b' : Fin dProgram.agents) (r0 : ℕ), a' ≠ b' ∧
          (e.conf r0 a').1.1 = (e.conf r0 b').1.1) ∧
        ∀ t i, ∃ j ≤ K, (e.conf t i).1.2.reg =
            Encodable.encode ((dStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
              (w.start (Fin.cast hteam.symm i), sInit)).2 := by
    intro h' e wake hds h0 hok
    obtain ⟨a', b', r0, hab', hka, hkb, hr0, hmin⟩ := hK wake
    have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast hteam.symm i)) := fun i => by
      rw [h0]; exact d_initial_label axes hids w h' i
    have hp : ∀ i, dpOf (e.conf 0) i = (w.start (Fin.cast hteam.symm i), sInit) := fun i => by
      rw [h0]; exact d_initial_dp axes w h' i
    have hfol := d_follows_of_execOk axes hfaults h' e hok
    have hR := d_run_eq e hfol wake hds a' b' hab' _ _ (hl a') (hl b') r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
    refine ⟨⟨a', b', r0, hab', d_meets e hfol wake hds a' b' hab' _ _ (hl a') (hl b') r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)⟩, fun t i => ?_⟩
    obtain ⟨hA, hB⟩ := hR t
    have hreg : (e.conf t i).1.2.reg = Encodable.encode (dpOf (e.conf t) i).2 :=
      (Denumerable.encode_ofNat _).symm
    rcases two_agents a' b' i hab' with hi | hi
    · subst hi
      refine ⟨min t r0 - wake i, le_trans (Nat.sub_le_sub_right (min_le_right _ _) _) hka, ?_⟩
      rw [hreg, hA, hp]
    · subst hi
      refine ⟨min t r0 - wake i, le_trans (Nat.sub_le_sub_right (min_le_right _ _) _) hkb, ?_⟩
      rw [hreg, hB, hp]
  refine ⟨hteam.symm, ⟨fun _ _ _ _ => rfl, ?_⟩,
    fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam, ?_⟩
  · -- the register is bounded over the delayed runs
    refine ⟨Finset.univ.sup (fun i : Fin dProgram.agents => (Finset.range (K + 1)).sup
      (fun j => Nat.size (Encodable.encode ((dStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
        (w.start (Fin.cast hteam.symm i), sInit)).2))), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    have hT' : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched := hT
    obtain ⟨wake, hds⟩ := hT'
    obtain ⟨j, hjK, hjr⟩ := (hrun h' e wake hds h0 hok).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjr]
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin dProgram.agents =>
      (Finset.range (K + 1)).sup (fun j =>
        Nat.size (Encodable.encode ((dStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
          (w.start (Fin.cast hteam.symm i), sInit)).2))) (Finset.mem_univ i))
    exact Finset.le_sup (f := fun j =>
      Nat.size (Encodable.encode ((dStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
        (w.start (Fin.cast hteam.symm i), sInit)).2)) (Finset.mem_range.2 (by omega))
  · intro h' e hT h0 hok
    obtain ⟨wake, hds⟩ := hT
    obtain ⟨⟨a', b', r0, hab', hmeet⟩, -⟩ := hrun h' e wake hds h0 hok
    exact ⟨r0, a', b', hab', hmeet⟩

end generic

/-! ## 7. A witness instance: the two-node path, labels `1, 2` -/

/-- The two-node path of the engine with the labels `1` and `2`. -/
def twoPathL : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with labels := fun i => i.val + 1 }

/-- **The witness is an instance of the arbitrary-label model** of every axes with unique labels,
an arbitrary topology and start, any team, anonymous nodes and fault budget `0`. -/
theorem twoPathL_ok (axes : GraphAgentAxes) (hcount : axes.count = .any)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (hinit : axes.initial = .arbitrary) (htopo : axes.topology = .arbitrary)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous) :
    (partsOf axes familyGoal).arbitraryInstanceOk axes twoPathL := by
  refine ⟨?_, ?_, fun i => Nat.succ_pos _, ⟨by decide, le_rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_,
    graphSizeOf_ok_all _ _, ?_, ?_⟩
  · show (countOf axes.count).ok _ _
    rw [hcount]
    show 1 ≤ 2
    decide
  · show (idsOf axes.ids).admits _
    rw [hids]
    intro i j hij
    exact Fin.ext (by simpa [twoPathL] using hij)
  · show (initialOf axes.initial).ok _
    rw [hinit]
    trivial
  · show (topologyOf axes.topology).ok _
    rw [htopo]
    exact ComposeFacts.twoPath_connected
  · intro _
    exact ComposeFacts.twoPath_connected
  · intro _ u v huv
    exact huv.symm
  · show (teamOf axes.team).ok _ _
    rw [hteam]
    show 1 ≤ 2
    decide
  · show (nodeIdsOf axes.nodeIds).ok _
    rw [hnode]
    rfl
  · cases h : axes.labelSpace <;>
      simp [LabelSpaceOk, twoPathL, ComposeFacts.twoPathInstance]

end MobilityMatters.Survey.Rendezvous.DelayRows
