module

public import MobilityMatters.Theorems.UniversalExploration.RetraceWalk

@[expose] public section

/-!
# Definitions for the polynomial labelled rendezvous of hub task #2136 (Kowalski–Malinowski row)

Shared definitions for the pieces of hub task #2136 (row
`obligation_Kowalski2008Meet_labelled_1` at `model_labelled`).

* `IsUXS U C`: `U N` is a list of ports of length exactly `C (N + 1)^6` that, followed from any
  start (port `p` read as `p mod deg`, `DelayRows.follow`), passes through every node of every
  connected port-labelled graph with at most `N` nodes (a universal exploration sequence; exists
  by [Aleliunas1979Random]).
* The schedule `kStep G U lab` of one agent with label `lab`: phases `k = 0, 1, …`, phase `k` has
  segments `i = 0, …, 8^k`, a segment has two halves, a half is one block: walk `U (2^k)` forward
  and back along the arrival-port stack (`1 + 2 |U (2^k)|` rounds), or wait as long.  Segment `0`
  always walks; segment `i + 1` walks iff `codeW lab i` (a prefix-distinguishing code of the
  label: two distinct positive labels differ at an index `< 2 size(min) + 2`).
* `SoloMeetBound U c`: the solo runs of two agents with distinct positive labels, woken at any
  rounds `wA, wB`, are at a common node at some round `r` with `r - wA` and `r - wB` at most
  `kB c n λ = c ((log₂ λ + 1)^3 + n^15 (log₂ n)^12) + c`.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs

open MobilityMatters.Graphs.AgentsRound

/-- The code word of a label `ℓ` of `s = size ℓ` bits: at `2t` the bit `s - 1 - t` (most
significant first), at `2t + 1` the marker `1`, for `t < s`; `0` afterwards. -/
def codeW (ℓ i : ℕ) : Bool :=
  if i % 2 = 1 then decide (i / 2 < Nat.size ℓ)
  else decide (i / 2 < Nat.size ℓ) && Nat.testBit ℓ (Nat.size ℓ - 1 - i / 2)

/-- Segment `0` walks; segment `i + 1` walks iff `codeW ℓ i`. -/
def walks (ℓ i : ℕ) : Bool := if i = 0 then true else codeW ℓ (i - 1)

/-- The last segment index of phase `k`. -/
def M (k : ℕ) : ℕ := 8 ^ k

/-- The state: phase `k`, segment `i`, half `h`, ports still to follow, stack of return ports
(`r + 1`: leave by `r`; `0`: stay). -/
abbrev St : Type := ℕ × ℕ × ℕ × List ℕ × List ℕ

/-- The state before the first round. -/
def kInit (U : ℕ → List ℕ) : St := (0, 0, 0, U 1, [])

/-- The first block after the half `h` of segment `i` of phase `k`. -/
def kAdv (U : ℕ → List ℕ) (k i h : ℕ) : St :=
  if h = 0 then (k, i, 1, U (2 ^ k), [])
  else if i < M k then (k, i + 1, 0, U (2 ^ k), [])
  else (k + 1, 0, 0, U (2 ^ (k + 1)), [])

/-- **One decision**, from the label, the degree `d`, the arrival ports and the state. -/
def kDecide (U : ℕ → List ℕ) (lab D d : ℕ) (arr : Fin D → Fin D) : St → St × AgentAct (Fin D)
  | (k, i, h, p :: rest, st) =>
    if walks lab i then
      if hp : p % d < d ∧ p % d < D then
        ((k, i, h, rest, ((arr ⟨p % d, hp.2⟩).val + 1) :: st), .leave ⟨p % d, hp.2⟩)
      else ((k, i, h, rest, 0 :: st), .stay)
    else ((k, i, h, rest, 0 :: st), .stay)
  | (k, i, h, [], (r + 1) :: st) =>
    if hr : r < D then ((k, i, h, [], st), .leave ⟨r, hr⟩) else ((k, i, h, [], st), .stay)
  | (k, i, h, [], 0 :: st) => ((k, i, h, [], st), .stay)
  | (k, i, h, [], []) => (kAdv U k i h, .stay)

section walker

variable {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)

/-- **One step of the solo run**, on the graph. -/
def kStep (x : V × St) : V × St :=
  (DelayRows.actMove G x.1 (kDecide U lab D (G.degree x.1) (G.rev x.1) x.2).2,
    (kDecide U lab D (G.degree x.1) (G.rev x.1) x.2).1)

/-- The node of the solo run of an agent woken at round `w` (dormant at its start before), at the
global round `r`. -/
def posAt (s : V) (w r : ℕ) : V := ((kStep G U lab)^[r - w] (s, kInit U)).1

end walker

/-- The length of a block (a half) of phase `k`: forward, back, and one step to the next block. -/
def bl (U : ℕ → List ℕ) (k : ℕ) : ℕ := 1 + 2 * (U (2 ^ k)).length

/-- The start of phase `k`, in the agent's own rounds. -/
def P (U : ℕ → List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => P U k + (M k + 1) * (2 * bl U k)

/-- The start of the half `h` of segment `i` of phase `k`, in the agent's own rounds. -/
def segStart (U : ℕ → List ℕ) (k i h : ℕ) : ℕ := P U k + i * (2 * bl U k) + h * bl U k

/-- **The schedule facts**: in a walking half the agent is at `follow s (take j (U (2^k)))` after
`j` steps; through a waiting segment it stays at its start. -/
def ScheduleFacts (U : ℕ → List ℕ) : Prop :=
  (∀ {V : Type} {D : ℕ} (G : PortGraph V D) (lab : ℕ) (s : V) (k i h j : ℕ), i ≤ M k → h ≤ 1 →
      walks lab i = true → j ≤ (U (2 ^ k)).length →
      ((kStep G U lab)^[segStart U k i h + j] (s, kInit U)).1 =
        DelayRows.follow G s ((U (2 ^ k)).take j)) ∧
  (∀ {V : Type} {D : ℕ} (G : PortGraph V D) (lab : ℕ) (s : V) (k i t : ℕ), i ≤ M k →
      walks lab i = false → t < 2 * bl U k →
      ((kStep G U lab)^[segStart U k i 0 + t] (s, kInit U)).1 = s)

/-- The time bound of the row, with a constant `c`. -/
def kB (c n l : ℕ) : ℕ := c * ((Nat.log2 l + 1) ^ 3 + n ^ 15 * Nat.log2 n ^ 12) + c

/-- **A universal exploration sequence family** of length exactly `C (N + 1)^6`. -/
def IsUXS (U : ℕ → List ℕ) (C : ℕ) : Prop :=
  1 ≤ C ∧ (∀ N, (U N).length = C * (N + 1) ^ 6) ∧
    ∀ (N : ℕ) {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      Fintype.card V ≤ N → ∀ s v : V, ∃ j ≤ (U N).length, DelayRows.follow G s ((U N).take j) = v

/-- **The solo runs meet within `kB c n (min la lb)` own rounds of each agent, for every pair of
wake-up rounds.** -/
def SoloMeetBound (U : ℕ → List ℕ) (c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
    (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
    ∀ la lb : ℕ, 1 ≤ la → 1 ≤ lb → la ≠ lb → ∀ (sA sB : V) (wA wB : ℕ), ∃ r,
      r - wA ≤ kB c (Fintype.card V) (min la lb) ∧ r - wB ≤ kB c (Fintype.card V) (min la lb) ∧
      posAt G U la sA wA r = posAt G U lb sB wB r

/-- `codeW` of `0` is all `false` (a sanity fact; labels are positive). -/
theorem codeW_zero (i : ℕ) : codeW 0 i = false := by
  simp [codeW]

/-- Phase `0` starts at round `0`, in its segment `0`, half `0`. -/
theorem segStart_zero (U : ℕ → List ℕ) : segStart U 0 0 0 = 0 := by
  simp [segStart, P]

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs
