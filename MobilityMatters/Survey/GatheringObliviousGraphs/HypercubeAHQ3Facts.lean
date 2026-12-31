module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHQ3

@[expose] public section

/-!
# Algorithm `A_H` on `Q_3`, step 3b: the finite facts of Task T1 (13 Nov 2026)

The facts are checked by `decide +kernel` on the computable copy `movesN` of
`HypercubeAHQ3.lean`, over all 256 occupied sets of `Q_3` (this file holds only the checks, about a
minute of kernel time; they are unpacked as `factRank`, … and read back into `ahFlips` /
`ahNext` in `HypercubeAHT1.lean`):

* **`rank_step`** (the classes form a DAG apart from self-loops): a move from `p` to `q` changes
  the occupied set `S` into `insert q S` (another robot stays on `p`) or `insert q (S.erase p)`
  (it was alone); either it does not change `S`, or it lowers `rank S`, a number at most `9` on
  every set but the full cube (the longest path of the class DAG, read off by the simulation and
  checked here, not trusted).  `rank_eq_zero`: `rank S = 0` only when `|S| ≤ 1`.
* **`mover_lands`** (a mover never lands on a mover node): if `|S| ≠ 2`, a robot that moves onto
  an occupied node lands on a node whose robots do not move.  It is **false for `|S| = 2`**: in
  class 2.1 (two adjacent nodes) the only move is onto the other node (`moves_P2`).
* **`exists_mover`**: for `2 ≤ |S| ≤ 7` some robot moves.
* the shapes the phase argument for class 2.1 needs: `moves_P2` (two adjacent nodes: each
  robot's only move is onto the other node), `moves_P3` (a path of three nodes: the centre stays,
  each end moves onto the centre), `moves_dist2` (two nodes at distance two: a move goes to a
  common neighbour).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-! ## The facts on masks -/

/-- The rank table (four bits per mask), from the longest paths of the class DAG. -/
def rankBig : ℕ :=
  174523287312183170743889892928089207241494823131850494223436918790802428089844176792637615500095857449279645699653066589490558807720072930501866526530488218132326577105791769079161381431320393837924325994013041948919698114377133576702520751138457572013595315249306111125870448696659780455313508155568237318144

/-- The rank of a mask. -/
def rankN (m : ℕ) : ℕ := (rankBig >>> (4 * m)) % 2 ^ 4

/-- The mask after a robot at `p` moves to `q`: `q` joins, and `p` stays occupied (`keep`) or
not. -/
def stepN (m p q : ℕ) (keep : Bool) : ℕ := (if keep then m else m ^^^ 2 ^ p) ||| 2 ^ q

/-- `∀ n < k, P n` as a Boolean. -/
def allLt (k : ℕ) (P : ℕ → Bool) : Bool := (List.range k).all P

theorem allLt_iff (k : ℕ) (P : ℕ → Bool) : allLt k P = true ↔ ∀ n < k, P n = true := by
  simp [allLt, List.all_eq_true, List.mem_range]

/-- `∃ n < k, P n` as a Boolean. -/
def anyLt (k : ℕ) (P : ℕ → Bool) : Bool := (List.range k).any P

theorem anyLt_iff (k : ℕ) (P : ℕ → Bool) : anyLt k P = true ↔ ∃ n < k, P n = true := by
  simp [anyLt, List.any_eq_true, List.mem_range]

/-- The check of `factRank`. -/
def chkRank : Bool :=
  allLt 256 fun m => allLt 8 fun p => !m.testBit p || allLt 3 fun j =>
    !(movesN m p).testBit j || ([true, false].all fun keep =>
      stepN m p (p ^^^ 2 ^ j) keep == m || decide (rankN (stepN m p (p ^^^ 2 ^ j) keep) < rankN m))

theorem chkRank_eq : chkRank = true := by decide +kernel

theorem factRankZero : ∀ m < 256, rankN m = 0 → cardN m ≤ 1 := by decide +kernel

/-- The check of `factLand`. -/
def chkLand : Bool :=
  allLt 256 fun m => allLt 8 fun p => !m.testBit p || allLt 3 fun j =>
    !(movesN m p).testBit j || !m.testBit (p ^^^ 2 ^ j) ||
      movesN m (p ^^^ 2 ^ j) == 0 || m == (2 ^ p ||| 2 ^ (p ^^^ 2 ^ j))

theorem chkLand_eq : chkLand = true := by decide +kernel

theorem factMover : ∀ m < 256, 2 ≤ cardN m → cardN m ≤ 7 →
    ∃ p < 8, m.testBit p = true ∧ ∃ j < 3, (movesN m p).testBit j = true := by
  decide +kernel

/-- The check of `factP2`. -/
def chkP2 : Bool :=
  allLt 256 fun m => cardN m != 2 || allLt 8 fun p => !m.testBit p || allLt 3 fun j =>
    !m.testBit (p ^^^ 2 ^ j) || movesN m p == 2 ^ j

theorem chkP2_eq : chkP2 = true := by decide +kernel

/-- The check of `factP3`. -/
def chkP3 : Bool :=
  allLt 256 fun m => cardN m != 3 || allLt 8 fun c => !m.testBit c || allLt 3 fun i =>
    allLt 3 fun k => i == k || !m.testBit (c ^^^ 2 ^ i) || !m.testBit (c ^^^ 2 ^ k) ||
      (movesN m c == 0 && movesN m (c ^^^ 2 ^ i) == 2 ^ i)

theorem chkP3_eq : chkP3 = true := by decide +kernel

/-- Two nodes at distance two: `p ⊕ e_a ⊕ e_b` with `a ≠ b`. -/
def dist2N (m p : ℕ) : Bool :=
  anyLt 3 fun a => anyLt 3 fun b => a != b && m.testBit ((p ^^^ 2 ^ a) ^^^ 2 ^ b)

/-- The check of `factDist2`. -/
def chkDist2 : Bool :=
  allLt 256 fun m => cardN m != 2 || allLt 8 fun p => !m.testBit p || !dist2N m p ||
    allLt 3 fun j => !(movesN m p).testBit j ||
      anyLt 3 (fun k => k != j && m.testBit ((p ^^^ 2 ^ j) ^^^ 2 ^ k))

theorem chkDist2_eq : chkDist2 = true := by decide +kernel

/-- Two adjacent nodes (class 2.1). -/
def isP2N (m : ℕ) : Bool :=
  cardN m == 2 && anyLt 8 fun x => m.testBit x && anyLt 3 fun i => m.testBit (x ^^^ 2 ^ i)

/-- A path of three nodes (class 3.3). -/
def isP3N (m : ℕ) : Bool :=
  cardN m == 3 && anyLt 8 fun c => m.testBit c && anyLt 3 fun i => anyLt 3 fun k =>
    i != k && m.testBit (c ^^^ 2 ^ i) && m.testBit (c ^^^ 2 ^ k)

/-- The check of `factEntry`: a move that creates a `P₃` comes from two nodes at distance two,
onto a new node; a move that creates a `P₂` comes from two nodes at distance two onto a new
node, or from a `P₃` onto an occupied node. -/
def chkEntry : Bool :=
  allLt 256 fun m => allLt 8 fun p => !m.testBit p || allLt 3 fun j =>
    !(movesN m p).testBit j || ([true, false].all fun keep =>
      let m' := stepN m p (p ^^^ 2 ^ j) keep
      m' == m ||
        ((!isP3N m' || (cardN m == 2 && dist2N m p && !m.testBit (p ^^^ 2 ^ j))) &&
         (!isP2N m' || (cardN m == 2 && dist2N m p && !m.testBit (p ^^^ 2 ^ j)) ||
            (isP3N m && m.testBit (p ^^^ 2 ^ j)))))

theorem chkEntry_eq : chkEntry = true := by decide +kernel

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
