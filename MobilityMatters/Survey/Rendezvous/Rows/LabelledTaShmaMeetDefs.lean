module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaDefs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Definitions for the meeting rule of hub task #2303 (Ta-Shma–Zwick row, #2137 piece)

Shared definitions (no proofs) for the pieces of hub task #2303.

* `code ℓ i`: the code word of a label `ℓ` (MSB first, a marker `1` after every bit, `0` after the
  end; two distinct positive labels differ at an index `< 2 size(min) + 2`). Index `1` is `true`
  for every positive label.
* The schedule of one agent: budgets `t = 0, 1, …`; budget `t` runs the levels `k = 0, 1, …` with
  `wgt k = 32^k (k + 1)^3 ≤ 2^t` (a prefix, level `0` always); level `k` of budget `t` has the
  segments `i = 0, …, M t k` (`M t k + 1 = 2^t / wgt k` of them); a segment has two halves; a half
  is one block: walk `U (2^k)` forward and back along the arrival-port stack (`bl U k` rounds), or
  wait as long. Segment `i` walks iff `code lab i`. Block lengths do not depend on the label.
* Times (own rounds): `B U t` start of budget `t`, `Q U t k` offset of level `k` inside it,
  `segStart U t k i h` start of half `h` of segment `i`.
* Parameter choices for a graph of `n` nodes and smaller label `l`: `k0 n` (a level with
  `n < 2^k0`), `t1 n` (a budget where level `k0` has two segments), `k1 n` (a level whose block is
  longer than the end of budget `t1`), `mB l` (bound on the first code difference), `t2 n l`
  (a budget where level `k1` has `mB l` segments).
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.TaShmaMeetDefs

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs

/-- The code word of a label `ℓ` of `s = size ℓ` bits: at `2t` the bit `s - 1 - t` (most
significant first), at `2t + 1` the marker `1`, for `t < s`; `0` afterwards. -/
def code (ℓ i : ℕ) : Bool :=
  if i % 2 = 1 then decide (i / 2 < Nat.size ℓ)
  else decide (i / 2 < Nat.size ℓ) && Nat.testBit ℓ (Nat.size ℓ - 1 - i / 2)

/-- The weight of level `k`: level `k` runs in budget `t` iff `wgt k ≤ 2^t`. -/
def wgt (k : ℕ) : ℕ := 32 ^ k * (k + 1) ^ 3

/-- The last segment index of level `k` in budget `t`. -/
def M (t k : ℕ) : ℕ := 2 ^ t / wgt k - 1

/-- The state: budget `t`, level `k`, segment `i`, half `h`, ports still to follow, stack of
return ports (`r + 1`: leave by `r`; `0`: stay). -/
abbrev St : Type := ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ

/-- The state before the first round. -/
def tzInit (U : ℕ → List ℕ) : St := (0, 0, 0, 0, U (2 ^ 0), [])

/-- The first block after the half `h` of segment `i` of level `k` of budget `t`. -/
def tzAdv (U : ℕ → List ℕ) (t k i h : ℕ) : St :=
  if h = 0 then (t, k, i, 1, U (2 ^ k), [])
  else if i < M t k then (t, k, i + 1, 0, U (2 ^ k), [])
  else if wgt (k + 1) ≤ 2 ^ t then (t, k + 1, 0, 0, U (2 ^ (k + 1)), [])
  else (t + 1, 0, 0, 0, U (2 ^ 0), [])

/-- **One decision**, from the label, the port bound `D`, the degree `d`, the arrival ports and
the state. -/
def tzDecide (U : ℕ → List ℕ) (lab D d : ℕ) (arr : Fin D → Fin D) : St → St × AgentAct (Fin D)
  | (t, k, i, h, p :: rest, st) =>
    if code lab i then
      if hp : p % d < d ∧ p % d < D then
        ((t, k, i, h, rest, ((arr ⟨p % d, hp.2⟩).val + 1) :: st), .leave ⟨p % d, hp.2⟩)
      else ((t, k, i, h, rest, 0 :: st), .stay)
    else ((t, k, i, h, rest, 0 :: st), .stay)
  | (t, k, i, h, [], (r + 1) :: st) =>
    if hr : r < D then ((t, k, i, h, [], st), .leave ⟨r, hr⟩) else ((t, k, i, h, [], st), .stay)
  | (t, k, i, h, [], 0 :: st) => ((t, k, i, h, [], st), .stay)
  | (t, k, i, h, [], []) => (tzAdv U t k i h, .stay)

/-- The length of a block (a half) of level `k`: forward, back, and one step to the next block. -/
def bl (U : ℕ → List ℕ) (k : ℕ) : ℕ := 1 + 2 * (U (2 ^ k)).length

/-- The length of level `k` in budget `t` (`0` if the level does not run). -/
def sp (U : ℕ → List ℕ) (t k : ℕ) : ℕ :=
  if wgt k ≤ 2 ^ t then (M t k + 1) * (2 * bl U k) else 0

/-- The offset of level `k` inside budget `t`. -/
def Q (U : ℕ → List ℕ) (t k : ℕ) : ℕ := ∑ j ∈ Finset.range k, sp U t j

/-- The start of budget `t`, in the agent's own rounds. -/
def B (U : ℕ → List ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => B U t + Q U t (t + 1)

/-- The start of the half `h` of segment `i` of level `k` of budget `t`, in own rounds. -/
def segStart (U : ℕ → List ℕ) (t k i h : ℕ) : ℕ :=
  B U t + Q U t k + i * (2 * bl U k) + h * bl U k

/-- A level with `n < 2^k0 n`. -/
def k0 (n : ℕ) : ℕ := Nat.log2 n + 1

/-- A budget in which level `k0 n` has at least two segments. -/
def t1 (n : ℕ) : ℕ := Nat.log2 (wgt (k0 n)) + 2

/-- A level whose block is longer than the whole of budgets `0..t1 n`. -/
def k1 (n : ℕ) : ℕ := k0 n + 3 + Nat.log2 (k0 n + 1)

/-- A bound on the first index where the codes of two labels with minimum `l` differ. -/
def mB (l : ℕ) : ℕ := 2 * (Nat.log2 l + 1) + 2

/-- A budget in which level `k1 n` has at least `mB l` segments. -/
def t2 (n l : ℕ) : ℕ := Nat.log2 (wgt (k1 n) * mB l) + 1

end MobilityMatters.Survey.Rendezvous.Rows.TaShmaMeetDefs
