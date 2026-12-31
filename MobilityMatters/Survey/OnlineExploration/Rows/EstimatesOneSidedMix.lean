module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesOneSidedNest

@[expose] public section

/-!
# Online exploration, variant `estimates`: a ratio below `2` at `ϑ = 2` on rows with one-sided and open cuts side by side, nested to any depth, of any length, at growth `9/5`

Hub task #7601 (continues #7598, `EstimatesOneSidedNest`, and #7592, `EstimatesRowLengths`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that one more family of graphs cannot prove it at `ϑ = 2`.

## Results

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`), and *one-sided* if, on one side at least, all its links are at one port (`MissKind.into`, `out`, `one`).

1. **Most of item (1)** (`OneSidedMixLayout.good`, `oneSidedMix_nested`, `oneSidedMix_tree`, `oneSidedMix_levels`): a row may have inner cuts of all six kinds, any number of parts, and parts of different lengths, depths and weights; the cuts beside a row weigh at least
   `9/5` of its own cuts.  `EstimatesFullCuts.fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`.  Neither this constant nor the growth depends on a length or on the depth.
   **One restriction on the order**: a run of open cuts (of any length) begins after an `out` cut or at the first end of the row, and ends before an `into` cut or at the last end (`OneSidedMixLayout.before`, `after`).  One-sided cuts may stand in any order.
2. **Item (2)** (`oneSidedMix_exists`, `oneSidedMix_six`): the instances exist at every depth, with any lengths and any allowed patterns side by side.  In `oneSidedMix_six` every row of the two upper levels has inner cuts of all six kinds: one link, `out`, full, pair, three links, `into`.
3. **Item (3), but for the width of the band** (`OneSidedMixTree`): one inductive definition, with one invariant (`OneSidedMixInv`), contains all trees of `EstimatesRowLengths` (`oneSidedMix_tree_open`), and those trees of `EstimatesOneSidedNest` whose lower ends lie in
   `[o, (1 + 10^-10) o]` (`oneSidedMix_tree_sided`).  `EstimatesOneSidedNest` allows `[o, 1001/1000 o]`.
4. **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`** (`oneSidedMix_no_family`).

**Not reached.**
* A run of open cuts that begins or ends at a *door* behind a single link, that is, right after a single link or right before a single link: now in `EstimatesDoorWalks`, as a block (`doorWalks_run` and its mirror image), for any length and depth.  `oneSidedMix_tree` itself keeps the fields `before` and `after` of `OneSidedMixLayout`.  A run at a door *without* such a link, and a run with a door at both ends, are still not reached here; no family that forces more is known either.
* The wider band `1001/1000` for rows with one-sided cuts.  Here a node with two links is passed with a gain of about `2 · 10^-5 o`, so the two upper ends may not differ by `o / 1000`.

## Why it works

*Blocks.*  A one-sided cut has an articulation node.  So the row is a chain of blocks with one common node each: a part, a node with links to both ports of a part (`OneSidedMixGood.fan`), a single link (`oneSidedMix_link`), or a whole run of open cuts between two nodes (`oneSidedMix_run`).
In such a chain all costs and all numbers add up (`OneSidedMixPiece.series`), so nothing is lost with the length.

*Walks.*  The numbers are those of `EstimatesFullCuts`: a round trip costs `L` more, and a walk `g` less, than twice the offline bound, and closed offline tours cost `κ` more than a walk.  The invariant is `L ≥ 0`, `2/10^5 L ≤ g`, `3/10^5 (L - κ/2) ≤ g`, `-H ≤ κ`.
The third condition is weaker than `1/100 (L - κ) ≤ g` in `RowLengthsInv`: it has to survive a chain, where a closed tour must pass every block, but two closed tours need not.  It still pays for the parts of a run (`OneSidedMixInv.gain_gap`, `gain_odd`).

*Round trips* need no number of their own.  They have a ratio, `2 - 1/(2 · 10^10)`, against **every** closed offline tour (`OneSidedMixPiece.lr`).  In a run the robot walks through every part and uses each cut there and back (`oneSidedMix_circle`).  Offline a part may be cheaper by two
closed tours, one from each port; but then a cut beside it is passed from both ports, or more than twice (`oneSidedMix_state`, by `decide`), and there the robot gains more than it loses in the part (`oneSidedMix_against`).

*Two offline bounds.*  A part that hangs at one port is passed by a round trip (`OneSidedMixBlock.close`).  The true optimum `Yh` of closed tours keeps the ratio; the bound `Y` of the plans lies a little below it.  With one bound only, the constant would get worse at each level.

*Two closed tours for a whole run* cost at most `o` less than the least-link bound for a walk if there are at least two cuts (`oneSidedMix_split_ge`).

## Program, not a Lean proof

Exact integers, minimax over all online strategies and all weights in `{ℓ, 2 ℓ}`, true offline optimum; cuts `9`, single links as parts `5`; nodes at both ends.  All 96 words of four cuts with one open and one one-sided inner cut (three parts: single links, or two links and a row of
two cuts): the worst ratio for a walk is `1.313`, for a closed tour `1.140`.  Rows with two inner open cuts: at most `1.296` and `1.093`.  Limits: extreme weights only, at most four cuts, one level of nesting.  The program was used to choose the invariant; no theorem depends on it.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) round trips through a run of open cuts, online | `oneSidedMix_circle` | PROVED (hypotheses: `ThreeRowRun` with one weight `o` and `t ≤ 201/100 o`; plans of cost `W i` between the ports of every part, both ways) |
| (none) round trips against closed offline tours, for any payments `K i` | `oneSidedMix_against_any`, `oneSidedMix_against_aux` | PROVED (hypotheses: `MissFrame`, the ports `p i`, `q i` in `S i` for `i ≤ N`, `GrowthOk`, `1999/1000 ≤ β`, `0 ≤ ρ ≤ β o`, `W i ≤ β X i`, `W i ≤ β C i`, `W i ≤ β D i + ρ` for `i ≤ N`, `K i ≤ β` times twice the least link for `i < N`, and `K i ≤ β` times the two port links less `ρ` for `i < N` with `i ≠ 0`; `oneSidedMix_against_aux` is the case `ρ = 9/8 o`) |
| (none) the same against closed offline tours | `oneSidedMix_against`, `oneSidedMix_run_loop` | PROVED (hypotheses: `MissFrame`, the ports `p i`, `q i` in `S i`, `GrowthOk`, links between the ports of neighbouring cuts `≤ 4 o`, `1999/1000 ≤ β ≤ 2`, `W i ≤ β X i`, `β C i`, `β D i + 9/8 o`; for the second: `ThreeLayout`, parts `OneSidedMixPiece` with `-o ≤ κ i`) |
| (none) two closed tours of a run | `oneSidedMix_split_ge` | PROVED (hypotheses: `MissFrame`, the ports `p i`, `q i` in `S i`, `GrowthOk`, `N ≥ 2`, `Z i ≤ X i`, `Z i ≤ C i`, `Z i - o ≤ D i`) |
| (none) blocks in a chain, a hanging block | `OneSidedMixPiece.series`, `OneSidedMixBlock.series`, `OneSidedMixBlock.close` | PROVED (hypotheses: one common node, no other link between the pieces; for `close`: `OneSidedMixSpan`, that is `0 < ℓ ≤ u ≤ 201/100 ℓ` for all intervals, and `o > 0`) |
| (none) a node with two links to a part; a single link | `OneSidedMixGood.fan`, `oneSidedMix_link` | PROVED (hypotheses: links in `[o, 2 (1 + 10^-10) o]`, `o > 0`; for `fan`: the part is `OneSidedMixGood` with `H ≤ o`, `c ∉ S`, `p ≠ q`, `c` adjacent to `p` and to `q`, and adjacent only to `p` and `q` inside `S`, and the two links from `c` lie in `[o, 2 (1 + 10^-10) o]`) |
| (none) a run of open cuts between two nodes, any length | `oneSidedMix_numbers`, `oneSidedMix_run` | PROVED (hypotheses: `ThreeLayout` with upper ends `≤ 2 (1 + 10^-10) o`, at least one inner part, inner parts `OneSidedMixGood` with two ports, single nodes at both ends) |
| (none) item (1): a row with inner cuts of six kinds is a part | `OneSidedMixLayout.good` | PROVED (hypotheses: `OneSidedMixSpan`; `OneSidedMixLayout`, that is `MissFrame` with one lower end `o`, upper ends `≤ 2 (1 + 10^-10) o`, `H i ≤ o`, `9/5 o ≤ H'`, two ports at inner parts, `before`, `after`; parts `OneSidedMixGood`) |
| (none) nested rows; ratio at most `2 - 1/(1.5 · 10^11)` | `OneSidedMixNest.good`, `oneSidedMix_nested` | PROVED (hypothesis: `OneSidedMixNested`, that is `OneSidedMixSpan` and `OneSidedMixNest`) |
| (none) item (1): trees of rows, and levels, at growth `9/5` | `oneSidedMix_box`, `oneSidedMix_tree`, `oneSidedMix_levels` | PROVED (hypotheses: `OneSidedMixTree`; or `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `OneSidedMixLevels`; lower ends in `[o, (1 + 10^-10) o]`, upper ends twice the lower ones; `OneSidedMixPattern`) |
| (none) item (2): the instances exist, both sorts of cuts in one row | `oneSidedMix_exists`, `oneSidedMix_six` | PROVED (hypotheses: the growth as above; for the first also `M ≥ 1`, all lengths `≥ 1`, `OneSidedMixPattern` for every row) |
| (none) item (3): one definition for the older trees | `oneSidedMix_tree_open`, `oneSidedMix_tree_sided` | PROVED (hypotheses: `RowLengthsTree`; `OneSidedMixSided`, that is `OneSidedNestTree` with the band `1 + 10^-10`) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `oneSidedMix_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (1) for runs of open cuts that begin or end at a door; item (3) for the band `1001/1000` | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedMix

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
open MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
open MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSided
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest

/-! ## A round trip through a row of open cuts, measured against closed offline tours -/

section Circle

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Z W : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H : ℝ} {i : ℕ} {a a' b b' c e x : V} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C : (Sym2 V → ℝ) → ℝ}

/-- The least link of cut `i` at the node `x`; a missing link counts `4 o`. -/
noncomputable def oneSidedMixPort (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) (x : V) : ℝ :=
  min (missWeight G (4 * o) w s(x, p (i + 1))) (missWeight G (4 * o) w s(x, q (i + 1)))

/-- **What a cut costs there and back**: less than four least links, and less than twice one link at each port before the cut. -/
noncomputable def oneSidedMixCut (G : SimpleGraph V) (p q : ℕ → V) (H o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  min (4 * missCut G p q H (fun _ => o) i w - 2 / 5 * o) (2 * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 6 / 5 * o)

theorem oneSidedMix_port_ge {m : ℝ} (h : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → m ≤ w s(x, y)) (hm : m ≤ 4 * o) : m ≤ oneSidedMixPort G p q o i w x := by
  have key : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → m ≤ missWeight G (4 * o) w s(x, y) := fun y hy => by
    by_cases hxy : G.Adj x y
    · rw [missWeight_adj hxy]; exact h y hy hxy
    · rw [missWeight_not hxy]; exact hm
  exact le_min (key _ (Or.inl rfl)) (key _ (Or.inr rfl))

theorem oneSidedMix_port_le (h : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → w s(x, y) ≤ 4 * o) : oneSidedMixPort G p q o i w x ≤ 4 * o := by
  refine (min_le_left _ _).trans ?_
  by_cases hxy : G.Adj x (p (i + 1))
  · rw [missWeight_adj hxy]; exact h _ (Or.inl rfl) hxy
  · rw [missWeight_not hxy]

theorem oneSidedMix_ports (h : GrowthPair p q i a a') : oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i) = oneSidedMixPort G p q o i w a + oneSidedMixPort G p q o i w a' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, add_comm _ _]

/-- There and back at a port with two links, after a walk through the part. -/
theorem oneSidedMix_rich {o t A B c c' n n' z y u v : ℝ} (h0 : 0 < o) (t1 : t ≤ 201 / 100 * o) (hc : (A + B) / 2 + 5 / 2 * o < c + ((c + B) + (c' + B)) / 2) (c0 : o ≤ c)
    (c1 : c' ≤ t) (e : n + n' = c + c') (n1 : n' ≤ t) (z0 : o ≤ z) (z1 : z ≤ t) (hy : 9 / 5 * o ≤ y ∨ c ≤ y ∨ z ≤ y) (hu : c ≤ u) (hv : z ≤ v) :
    z + (min (n + A) (z + B) + (n' + A)) / 2 ≤ (A + B) / 2 + min (4 * y - 2 / 5 * o) (2 * (u + v) - 6 / 5 * o) := by
  have m1 := min_le_left (n + A) (z + B)
  have m2 := min_le_right (n + A) (z + B)
  rw [← sub_le_iff_le_add']
  refine le_min ?_ (by linarith)
  rcases hy with hy | hy | hy <;> linarith

/-- There and back at a port with one link. -/
theorem oneSidedMix_poor {o t A B n z z' y u v : ℝ} (h0 : 0 < o) (t1 : t ≤ 201 / 100 * o) (n0 : o ≤ n) (n1 : n ≤ t) (z0 : o ≤ z) (z1 : z ≤ z') (z2 : z' ≤ t)
    (hy : 9 / 5 * o ≤ y ∨ n ≤ y ∨ z ≤ y) (hu : n ≤ u) (hv : z ≤ v) : z + ((n + A) + (z' + B)) / 2 ≤ (A + B) / 2 + min (4 * y - 2 / 5 * o) (2 * (u + v) - 6 / 5 * o) := by
  rw [← sub_le_iff_le_add']
  refine le_min ?_ (by linarith)
  rcases hy with hy | hy | hy <;> linarith

/-- What the parts and cuts from part `i` on cost there and back, if the walks through the parts cost `W`. -/
noncomputable def oneSidedMixRest (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (W : ℕ → (Sym2 V → ℝ) → ℝ) (H o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (W j w + oneSidedMixCut G p q H o j w) + W N w

theorem oneSidedMix_rest_succ (hN : i < N) : oneSidedMixRest G N p q W H o i w = (W i w + oneSidedMixCut G p q H o i w) + oneSidedMixRest G N p q W H o (i + 1) w := by
  unfold oneSidedMixRest; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

variable [DecidableEq V]

/-- On from part `i` and back to `e`, when there are ways home from both ports. -/
def OneSidedMixTwo (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (W : ℕ → (Sym2 V → ℝ) → ℝ) (H o : ℝ) (e : V) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ), MissPast G B Kn a a' e U T EA EB →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + oneSidedMixRest G N p q W H o i w

variable (R : ThreeRowRun G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H) (P : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (W i))

include R P

/-- **One cut there and back**, whatever its neighbours are.  The robot walks through every part; it leaves the part for the way back only at a port with two links, and only if this costs at most `5/2 o`. -/
theorem oneSidedMix_two (up : t ≤ 201 / 100 * o) (hN : i < N) (F : OneSidedMixTwo G B lo hi N S p q W H o e (i + 1)) : OneSidedMixTwo G B lo hi N S p q W H o e i := by
  intro a a' h Kn hK U T EA EB P'
  obtain ⟨Q, p1, p2, hQ⟩ := P'
  have o0 : 0 < o := R.pos i hN
  have t0 : t ≤ 4 * o := by linarith
  -- through a part and on; back over a link and through the part
  have enter : ∀ {Kn a a' U C}, GrowthPair p q i a a' → (∀ w, Kn w → GrowthOk G B lo hi w) → GrowthPlan G B Kn a' e U C → GrowthPlan G B Kn a e (U ∪ S i) fun w => W i w + C w := fun {Kn a a' U C} h hK P' =>
    ((P i hN.le h).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => P'.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm
  have ports : ∀ {w}, Kn w → ∀ {x}, (x = p i ∨ x = q i) → o ≤ oneSidedMixPort G p q o i w x := fun {w} hw {x} hx =>
    oneSidedMix_port_ge (fun y hy hxy => (R.lim hN (hK w hw) hx hy hxy).1) (by linarith)
  have low : ∀ {w}, Kn w → 5 / 2 * o ≤ oneSidedMixCut G p q H o i w := fun {w} hw => by
    have h1 : o ≤ missCut G p q H (fun _ => o) i w :=
      (miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN (hK w hw) hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).1
    exact le_min (by linarith) (by linarith [ports hw (Or.inl rfl), ports hw (Or.inr rfl)])
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  rcases R.ends hN h with ⟨b₀, b₀', hb₀, l1, l2, l3⟩ | ⟨b, b', hb, l1, l2, l3⟩
  · -- the port of entry has two links
    have adj : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y := fun hy => by
      rcases miss_port hb₀ hy with rfl | rfl <;> assumption
    obtain ⟨c, c', hc, hcc⟩ := growth_pick p q (i + 1) a ν
    by_cases hl : ν s(a, c) + ((ν s(a, c) + EB) + (ν s(a, c') + EB)) / 2 ≤ (EA + EB) / 2 + 5 / 2 * o
    · refine growth_cross (R.link hN h.left hc.left (adj hc.left)) fun ν₂ => ?_
      refine (F c c' hc _ (fun w hw => hK w hw.1.1) (U ∪ S i) (fun w => Q w + W i w + ((ν s(a, c) + EB) + (ν s(a, c') + EB)) / 2) (ν s(a, c) + EB) (ν s(a, c') + EB)
        ⟨fun w => Q w + W i w, ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
      · refine (R.cross hN h.left hc.left (adj hc.left) (enter h (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a c)]; linarith
      · refine (R.cross hN h.left hc.right (adj hc.right) (enter h (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a c')]; linarith
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        rw [oneSidedMix_rest_succ hN, hν _ (Sym2.mem_mk_left a c)]
        linarith [hQ w hw, low hw]
    have hl := not_le.1 hl
    refine ((P i hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨x, x', hx, hax, hxx⟩ := MissRow.near (G := G) hb₀.left l3 ν₁
    refine growth_cross (R.link hN h.right hx.left hax) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    refine (F x x' hx _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB) + (ν s(a, x') + EA)) / 2) (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB)) (ν s(a, x') + EA)
      ⟨Q, miss_better ?_ ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
    · refine (R.cross hN h.left hx.left (adj hx.left) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a x)]; linarith
    · refine (R.cross hN h.right hx.left hax (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' x)]; linarith
    · refine (R.cross hN h.left hx.right (adj hx.right) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a x')]; linarith
    · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have ho := hK w hw
      rw [oneSidedMix_rest_succ hN]
      rw [← hν _ (Sym2.mem_mk_left a c), ← hν _ (Sym2.mem_mk_left a c')] at hl hcc
      rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')] at hxx
      rw [← hν _ (Sym2.mem_mk_left a x), ← hν _ (Sym2.mem_mk_left a x'), ← hν₁ _ (Sym2.mem_mk_left a' x)]
      have all : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, c) ≤ w s(a, y) := fun hy _ => by
        rcases miss_port hc hy with rfl | rfl
        exacts [le_rfl, hcc]
      obtain ⟨-, hy⟩ := R.least hN ho h hx (all hx.left) (all hx.right) hxx
      have sum : w s(a, x) + w s(a, x') = w s(a, c) + w s(a, c') := by
        rcases miss_pair_eq hx hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, add_comm _ _]
      have z := R.lim hN ho h.right hx.left hax
      have c0 := R.lim hN ho h.left hc.left (adj hc.left)
      have hu : w s(a, c) ≤ oneSidedMixPort G p q o i w a := oneSidedMix_port_ge (fun y hy h => all hy h) (c0.2.trans t0)
      have hv : w s(a', x) ≤ oneSidedMixPort G p q o i w a' := oneSidedMix_port_ge (fun y hy h => by
        rcases miss_port hx hy with rfl | rfl
        exacts [le_rfl, hxx h]) (z.2.trans t0)
      have := oneSidedMix_rich o0 up hl c0.1 (R.lim hN ho h.left hc.right (adj hc.right)).2 sum (R.lim hN ho h.left hx.right (adj hx.right)).2 z.1 z.2 hy hu hv
      rw [← oneSidedMix_ports h] at this
      unfold oneSidedMixCut
      linarith [hQ w hw]
  · -- the port of entry has one link
    refine ((P i hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨x, x', hx, hax, hxx⟩ := MissRow.near (G := G) hb.right l2 ν₁
    refine growth_cross (R.link hN h.right hx.left hax) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    have q1 : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) b e U fun w => (ν s(a, b) + EA) + Q w := by
      refine (R.cross hN h.left hb.left l1 (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a b)]; linarith
    have q2 : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) b' e U fun w => (ν₁ s(a', b') + EB) + Q w := by
      refine (R.cross hN h.right hb.right l2 (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' b')]; linarith
    have go : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) x e (U ∪ (Finset.Icc (i + 1) N).biUnion S)
        fun w => (Q w + ((ν s(a, b) + EA) + (ν₁ s(a', b') + EB)) / 2) + oneSidedMixRest G N p q W H o (i + 1) w := by
      rcases miss_pair_eq hx hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact F _ _ hx _ (fun w hw => hK w (hm w hw)) U _ _ _ ⟨Q, q1, q2, fun _ _ => le_rfl⟩
      · exact F _ _ hx _ (fun w hw => hK w (hm w hw)) U _ _ _ ⟨Q, q2, q1, fun _ _ => by linarith⟩
    refine go.mono (fun _ h => h) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
    have ho := hK w hw
    rw [oneSidedMix_rest_succ hN]
    rw [← hν _ (Sym2.mem_mk_left a b)]
    rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')] at hxx
    rw [← hν₁ _ (Sym2.mem_mk_left a' b')]
    have one : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, b) ≤ w s(a, y) := fun hy hh => by
      rcases miss_port hb hy with rfl | rfl
      exacts [le_rfl, absurd hh l3]
    obtain ⟨-, hy⟩ := R.least hN ho h hx (one hx.left) (one hx.right) hxx
    have near : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a' y → w s(a', x) ≤ w s(a', y) := fun y hy h => by
      rcases miss_port hx hy with rfl | rfl
      exacts [le_rfl, hxx h]
    have n := R.lim hN ho h.left hb.left l1
    have z := R.lim hN ho h.right hx.left hax
    have := oneSidedMix_poor (A := EA) (B := EB) o0 up n.1 n.2 z.1 (near _ hb.right l2) (R.lim hN ho h.right hb.right l2).2 hy
      (oneSidedMix_port_ge (o := o) (fun y hy h => one hy h) (n.2.trans t0)) (oneSidedMix_port_ge (o := o) near (z.2.trans t0))
    rw [← oneSidedMix_ports h] at this
    unfold oneSidedMixCut
    linarith [hQ w hw]

/-- **A round trip through a row of open cuts.** -/
theorem oneSidedMix_circle (up : t ≤ 201 / 100 * o) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => ∑ j ∈ Finset.range (N + 1), W j w + ∑ j ∈ Finset.range N, oneSidedMixCut G p q H o j w := by
  have turn : ∀ d i, i + d = N → OneSidedMixTwo G B lo hi N S p q W H o (p 0) i := by
    intro d
    induction d with
    | zero =>
      intro i hd
      obtain rfl : i = N := by omega
      intro a a' h Kn hK U T EA EB P'
      obtain ⟨rfl, rfl⟩ := R.pair_last h
      refine (((P _ le_rfl h).mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => T w + W i w) (fun _ => P'.home.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith)
        fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => ?_
      simp [oneSidedMixRest]
    | succ d ih => exact fun i hd => oneSidedMix_two R P up (by omega) (ih (i + 1) (by omega))
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (R.mem (Nat.zero_le _) (Or.inl rfl)) (by simp) fun _ _ => le_rfl
  refine ((turn N 0 (by omega)) (p 0) (p 0) (Or.inl ⟨rfl, R.first⟩) _ (fun w hw => hw) ∅ (fun _ => 0) 0 0 (MissPast.single st)).mono (fun _ h => h)
    (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  simp only [oneSidedMixRest, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib]
  linarith

end Circle

/-! ### Against the offline cost, state by state -/

section Against

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {H' o β : ℝ}
  {X C D : ℕ → (Sym2 V → ℝ) → ℝ} {W K : ℕ → ℝ} {w : Sym2 V → ℝ} {i : ℕ}

/-- The cut is passed twice, from different ports before it. -/
def oneSidedMixTwin : ClosedCross → Bool
  | .two x _ x' _ => x ^^ x'
  | _ => false

/-- The cut is passed more than twice. -/
def oneSidedMixMore : ClosedCross → Bool
  | .more _ _ => true
  | _ => false

/-- **Two closed tours at a part need a dear cut beside it**: one that is passed from both ports of the part, or more than twice. -/
theorem oneSidedMix_state : ∀ σ σ' : ClosedCross, σ.fits false = true → σ'.fits false = true → (σ.head ^^ σ'.tail) = false → (σ.headSolo && σ'.tailSolo) = false →
    oneSidedMixTwin σ' = true ∨ oneSidedMixMore σ' = true ∨ oneSidedMixMore σ = true := by decide

/-- **Round trips against closed offline tours, for any payments `K i` at the cuts**: `K i` is at most `β` times twice the least link and, behind a part with two ports, at most `β` times one link from each port, less `ρ`.
Here `ρ` is what a walk through a part may cost more than `β` times two closed tours there, at most `β o`. -/
theorem oneSidedMix_against_any (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (β1 : 1999 / 1000 ≤ β) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ β * o)
    (h : ∀ i ≤ N, W i ≤ β * X i w ∧ W i ≤ β * C i w ∧ W i ≤ β * D i w + ρ) (K1 : ∀ i < N, K i ≤ β * (2 * missCut G p q H' (fun _ => o) i w))
    (K2 : ∀ i < N, i ≠ 0 → K i ≤ β * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - ρ) :
    ∑ j ∈ Finset.range (N + 1), W j + ∑ j ∈ Finset.range N, K j ≤ β * closedRound G N p q H' (fun _ => o) X C D w := by
  obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q false N (missCut G p q H' (fun _ => o) i w) w i) (N := N)
  have o0 : 0 < o := F.pos 0 F.some
  have hc := fun i => closed_mem.1 (hc i)
  let I : Bool → ℝ := fun b => if b = true then 1 else 0
  have I0 : ∀ b, 0 ≤ I b := fun b => by simp only [I]; split_ifs <;> norm_num
  have I1 : ∀ {b}, b = true → I b = 1 := fun h => by simp only [I, h, ite_true]
  let T : ℕ → ℝ := fun i => if i = 0 then 0 else I (oneSidedMixTwin (c (i + 1)))
  let M : ℕ → ℝ := fun i => I (oneSidedMixMore (c (i + 1)))
  let E : ℕ → ℝ := fun i => if i = 0 then 0 else I (oneSidedMixMore (c i))
  have T0 : ∀ i, 0 ≤ T i := fun i => by simp only [T]; split_ifs; exacts [le_rfl, I0 _]
  have E0 : ∀ i, 0 ≤ E i := fun i => by simp only [E]; split_ifs; exacts [le_rfl, I0 _]
  have part : ∀ i < N, W i ≤ β * closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w) (c i) (c (i + 1)) + ρ * (T i + M i + E i) := fun i hi' => by
    obtain ⟨h1, h2, h3⟩ := h i hi'.le
    have r := mul_nonneg ρ0 (add_nonneg (add_nonneg (T0 i) (I0 (oneSidedMixMore (c (i + 1))))) (E0 i))
    unfold closedPay
    split_ifs with u1 u2 u3
    · linarith
    · linarith
    · linarith
    · have i0 : i ≠ 0 := fun i0 => u1 (i0 ▸ F.first)
      have one : 1 ≤ T i + M i + E i := by
        have a1 := T0 i
        have a2 : 0 ≤ M i := I0 _
        have a3 := E0 i
        rcases oneSidedMix_state (c i) (c (i + 1)) (hc i) (hc (i + 1)) (by simpa using u2) (by by_contra v; exact u3 ⟨by simpa using v, i0⟩) with v | v | v
        · have : T i = 1 := by simp only [T, i0, ite_false, I1 v]
          linarith
        · have : M i = 1 := I1 v
          linarith
        · have : E i = 1 := by simp only [E, i0, ite_false, I1 v]
          linarith
      have := mul_le_mul_of_nonneg_left one ρ0
      linarith
  have last : W N ≤ β * closedPay (p N = q N) (N = 0) (X N w) (C N w) (D N w) (c N) .zero := by
    unfold closedPay; rw [ite_eq_left F.last]; exact (h N le_rfl).2.1
  have cut : ∀ i < N, K i + ρ * (T i + 2 * M i) ≤ β * closedCut G p q false N (missCut G p q H' (fun _ => o) i w) w i (c (i + 1)) := fun i hi' => by
    have m1 : o ≤ missCut G p q H' (fun _ => o) i w := closed_miss_ge F hm hw hi'
    have k1 := K1 i hi'
    have k2 := K2 i hi'
    set m := missCut G p q H' (fun _ => o) i w with hm'
    have βm := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ m)
    have ρm := ρ1.trans (mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ β))
    have hf := hc (i + 1)
    have none : ∀ {σ}, c (i + 1) = σ → oneSidedMixTwin σ = false → oneSidedMixMore σ = false → T i = 0 ∧ M i = 0 := fun u v v' => by simp [T, M, I, u, v, v']
    cases u : c (i + 1) with
    | zero =>
      obtain ⟨t1, t2⟩ := none u rfl rfl
      simp only [closedCut, ite_eq_right (by omega : ¬ i = N), t1, t2]; linarith
    | one x y => rw [u] at hf; cases hf
    | more x y =>
      have t1 : T i = 0 := by simp [T, I, u, oneSidedMixTwin]
      have t2 : M i = 1 := I1 (by rw [u]; rfl)
      simp only [closedCut, t1, t2]; norm_num; linarith
    | two x y x' y' =>
      have l1 : m ≤ closedLink G p q m w i x y := closed_link_ge (by rw [← hm']; linarith)
      have l2 : m ≤ closedLink G p q m w i x' y' := closed_link_ge (by rw [← hm']; linarith)
      have t2 : M i = 0 := by simp [M, I, u, oneSidedMixMore]
      have port : ∀ x y, oneSidedMixPort G p q o i w (closedPort p q i x) ≤ closedLink G p q m w i x y := fun x y => by
        have s : missWeight G (4 * o) w s(closedPort p q i x, closedPort p q (i + 1) y) ≤ closedLink G p q m w i x y := by
          unfold closedLink
          by_cases v : G.Adj (closedPort p q i x) (closedPort p q (i + 1) y)
          · rw [missWeight_adj v, missWeight_adj v]
          · rw [missWeight_not v, missWeight_not v]; linarith
        refine le_trans ?_ s
        cases y
        exacts [min_le_left _ _, min_le_right _ _]
      simp only [closedCut, t2]
      set s := closedLink G p q m w i x y
      set s' := closedLink G p q m w i x' y'
      by_cases v : i ≠ 0 ∧ (x ^^ x') = true
      · have t1 : T i = 1 := by simp only [T, v.1, ite_false]; exact I1 (by rw [u]; exact v.2)
        have hs : oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i) ≤ s + s' := by
          have v1 := port x y
          have v2 := port x' y'
          have v3 := v.2
          cases x <;> cases x' <;> simp only [closedPort] at v1 v2 v3 <;> simp at v1 v2 v3 <;> linarith
        have := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ β)
        rw [t1]; linarith [k2 v.1]
      · have t1 : T i = 0 := by
          by_cases i0 : i = 0
          · simp [T, i0]
          · have v' : (x ^^ x') = false := by simpa using fun h => v ⟨i0, h⟩
            simp [T, I, u, oneSidedMixTwin, v']
        have := mul_le_mul_of_nonneg_left (add_le_add l1 l2) (by linarith : 0 ≤ β)
        rw [t1]; linarith
  have shift : ∑ i ∈ Finset.range N, E i ≤ ∑ i ∈ Finset.range N, M i := by
    have e1 : ∑ i ∈ Finset.range (N + 1), E i = ∑ i ∈ Finset.range N, M i := by rw [Finset.sum_range_succ']; simp [E, M]
    rw [Finset.sum_range_succ] at e1
    linarith [E0 N]
  have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => part i (Finset.mem_range.1 hi')
  have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => cut i (Finset.mem_range.1 hi')
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s2
  have s3 := mul_le_mul_of_nonneg_left shift ρ0
  unfold closedRound closedRow
  rw [e, closedSum, Finset.sum_range_succ, Finset.sum_add_distrib]
  linarith

/-- **Round trips against closed offline tours, for any payments `K i` at the cuts**: `K i` is at most `β` times twice the least link and, behind a part with two ports, at most `β` times one link from each port, less `9/8 o`.
`oneSidedMix_against` is the case `K = oneSidedMixCut`; `doorRuns_against` keeps this statement available in `EstimatesDoorRuns`.  There the first cut is charged like the others, which is `6/5 o` too much for a pendant link. -/
theorem oneSidedMix_against_aux (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (β1 : 1999 / 1000 ≤ β)
    (h : ∀ i ≤ N, W i ≤ β * X i w ∧ W i ≤ β * C i w ∧ W i ≤ β * D i w + 9 / 8 * o) (K1 : ∀ i < N, K i ≤ β * (2 * missCut G p q H' (fun _ => o) i w))
    (K2 : ∀ i < N, i ≠ 0 → K i ≤ β * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 9 / 8 * o) :
    ∑ j ∈ Finset.range (N + 1), W j + ∑ j ∈ Finset.range N, K j ≤ β * closedRound G N p q H' (fun _ => o) X C D w := by
  have o0 : 0 < o := F.pos 0 F.some
  exact oneSidedMix_against_any F hm hw β1 (by linarith) (by linarith [mul_le_mul_of_nonneg_right β1 o0.le]) h K1 K2

/-- **The round trip has ratio `β` against closed offline tours**: `W i` is what the walk through part `i` costs, and it may be `9/8 o` more than `β` times two closed tours there.  This is `oneSidedMix_against_aux` with `K = oneSidedMixCut`. -/
theorem oneSidedMix_against (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (top : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → w s(x, y) ≤ 4 * o) (β1 : 1999 / 1000 ≤ β) (β2 : β ≤ 2)
    (h : ∀ i ≤ N, W i ≤ β * X i w ∧ W i ≤ β * C i w ∧ W i ≤ β * D i w + 9 / 8 * o) :
    ∑ j ∈ Finset.range (N + 1), W j + ∑ j ∈ Finset.range N, oneSidedMixCut G p q H' o j w ≤ β * closedRound G N p q H' (fun _ => o) X C D w := by
  have K1 : ∀ i < N, oneSidedMixCut G p q H' o i w ≤ β * (2 * missCut G p q H' (fun _ => o) i w) := fun i hi => by
    have m1 : o ≤ missCut G p q H' (fun _ => o) i w := closed_miss_ge F hm hw hi
    have m2 : missCut G p q H' (fun _ => o) i w ≤ 2 * o := (min_le_right _ _).trans (min_le_right _ _)
    have mc : oneSidedMixCut G p q H' o i w ≤ 4 * missCut G p q H' (fun _ => o) i w - 2 / 5 * o := min_le_left _ _
    have m0 : 0 ≤ missCut G p q H' (fun _ => o) i w := by linarith
    have hβ : 4 - 2 * β ≤ 1 / 500 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hβ m0
    have h2 := mul_le_mul_of_nonneg_left m2 (by norm_num : (0 : ℝ) ≤ 1 / 500)
    nlinarith
  have K2 : ∀ i < N, i ≠ 0 → oneSidedMixCut G p q H' o i w ≤ β * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 9 / 8 * o := fun i hi _ => by
    have o0 : 0 < o := F.pos 0 F.some
    have mc : oneSidedMixCut G p q H' o i w ≤ 2 * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 6 / 5 * o := min_le_right _ _
    have p1 : oneSidedMixPort G p q o i w (p i) ≤ 4 * o := oneSidedMix_port_le fun y hy hxy => top i hi (p i) y (Or.inl rfl) hy hxy
    have p2 : oneSidedMixPort G p q o i w (q i) ≤ 4 * o := oneSidedMix_port_le fun y hy hxy => top i hi (q i) y (Or.inr rfl) hy hxy
    have hβ0 : 0 ≤ 2 - β := by linarith
    have hA : (2 - β) * oneSidedMixPort G p q o i w (p i) ≤ (2 - β) * (4 * o) := mul_le_mul_of_nonneg_left p1 hβ0
    have hB : (2 - β) * oneSidedMixPort G p q o i w (q i) ≤ (2 - β) * (4 * o) := mul_le_mul_of_nonneg_left p2 hβ0
    have hβo : (2 - β) * o ≤ (1 / 1000) * o := mul_le_mul_of_nonneg_right (by linarith : 2 - β ≤ 1 / 1000) o0.le
    nlinarith
  exact oneSidedMix_against_aux F hm hw β1 h K1 K2

end Against

/-! ### Two closed tours cost nearly as much as a walk -/

section Split

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {H' o : ℝ}
  {X C D Z : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ} {i : ℕ}

/-- The cut is passed twice, to different ports behind it. -/
def oneSidedMixFork : ClosedCross → Bool
  | .two _ y _ y' => y ^^ y'
  | _ => false

theorem oneSidedMix_state' : ∀ σ σ' : ClosedCross, σ.fits false = true → σ'.fits false = true → (σ.head ^^ σ'.tail) = false → (σ.headSolo && σ'.tailSolo) = false →
    oneSidedMixFork σ = true ∨ oneSidedMixMore σ = true ∨ oneSidedMixMore σ' = true := by decide

/-- **Two closed tours, one from each end of a row with at least two cuts, cost at most `o` less than the least-link bound for a walk**, if each part loses at most `o` in the same way. -/
theorem oneSidedMix_split_ge (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (N2 : 2 ≤ N)
    (h : ∀ i ≤ N, Z i w ≤ X i w ∧ Z i w ≤ C i w ∧ Z i w - o ≤ D i w) : missLow G N p q H' (fun _ => o) Z w - o ≤ closedSplit G N p q H' (fun _ => o) X C D w := by
  have o0 : 0 < o := F.pos 0 F.some
  let I : Bool → ℝ := fun b => if b = true then 1 else 0
  have I0 : ∀ b, 0 ≤ I b := fun b => by simp only [I]; split_ifs <;> norm_num
  have I1 : ∀ {b}, b = true → I b = 1 := fun h => by simp only [I, h, ite_true]
  -- the cost of a cut
  have cut : ∀ (j i : ℕ), i < N → ∀ σ : ClosedCross, σ.fits false = true → missCut G p q H' (fun _ => o) i w + o * (1 + 2 * I (oneSidedMixMore σ)) - (if i = j then 3 * o else 0) ≤
      closedCut G p q false j (missCut G p q H' (fun _ => o) i w) w i σ := fun j i hi' σ hf => by
    have m1 : o ≤ missCut G p q H' (fun _ => o) i w := closed_miss_ge F hm hw hi'
    have m2 : missCut G p q H' (fun _ => o) i w ≤ 2 * o := (min_le_right _ _).trans (min_le_right _ _)
    have r : 0 ≤ if i = j then 3 * o else 0 := by split_ifs <;> linarith
    cases σ with
    | zero => simp only [oneSidedMixMore, closedCut, I]; split_ifs <;> simp_all <;> linarith
    | one x y => cases hf
    | more x y => simp only [oneSidedMixMore, closedCut, I]; norm_num; linarith
    | two x y x' y' =>
      have l1 : missCut G p q H' (fun _ => o) i w ≤ closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y := closed_link_ge (by linarith)
      have l2 : missCut G p q H' (fun _ => o) i w ≤ closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x' y' := closed_link_ge (by linarith)
      simp only [oneSidedMixMore, closedCut, I]; norm_num; linarith
  have zero : ∀ (j i : ℕ), i < N → ∀ σ : ClosedCross, σ.fits false = true → oneSidedMixTwin σ = true ∨ oneSidedMixFork σ = true ∨ oneSidedMixMore σ = true → i = j →
      missCut G p q H' (fun _ => o) i w + o * (1 + 2 * I (oneSidedMixMore σ)) ≤ closedCut G p q false j (missCut G p q H' (fun _ => o) i w) w i σ := fun j i hi' σ hf ht ij => by
    have := cut N i hi' σ hf
    rw [ite_eq_right (by omega), sub_zero] at this
    refine this.trans (le_of_eq ?_)
    cases σ with
    | zero => simp [oneSidedMixTwin, oneSidedMixFork, oneSidedMixMore] at ht
    | _ => rfl
  -- the row, when each part is charged to the cut behind it
  have right : ∀ j l, j ≠ 0 → (j = N ∨ l = 0) → missLow G N p q H' (fun _ => o) Z w - o ≤ closedRow G N p q H' (fun _ => o) X C D false j l w := fun j l j0 hjl => by
    obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q false j (missCut G p q H' (fun _ => o) i w) w i) (N := N)
    have hc := fun i => closed_mem.1 (hc i)
    let E : ℕ → ℝ := fun i => if i = 0 then 0 else I (oneSidedMixMore (c i))
    let T : ℕ → ℝ := fun i => if i = 0 then 0 else I (oneSidedMixTwin (c (i + 1)))
    have E0 : ∀ i, 0 ≤ E i := fun i => by simp only [E]; split_ifs; exacts [le_rfl, I0 _]
    have T0 : ∀ i, 0 ≤ T i := fun i => by simp only [T]; split_ifs; exacts [le_rfl, I0 _]
    have part : ∀ i < N, Z i w - o * (T i + I (oneSidedMixMore (c (i + 1))) + E i + if i = l ∧ i ≠ 0 then 1 else 0) ≤ closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w) (c i) (c (i + 1)) := fun i hi' => by
      obtain ⟨h1, h2, h3⟩ := h i hi'.le
      have l0 : (0 : ℝ) ≤ if i = l ∧ i ≠ 0 then 1 else 0 := by split_ifs <;> norm_num
      have a1 := T0 i
      have a2 := I0 (oneSidedMixMore (c (i + 1)))
      have a3 := E0 i
      have r := mul_nonneg o0.le (add_nonneg (add_nonneg (add_nonneg a1 a2) a3) l0)
      unfold closedPay
      by_cases u1 : p i = q i
      · rw [ite_eq_left u1]; linarith
      rw [ite_eq_right u1]
      have i0 : i ≠ 0 := fun i0 => u1 (i0 ▸ F.first)
      by_cases u2 : ((c i).head ^^ (c (i + 1)).tail) = true
      · rw [ite_eq_left u2]; linarith
      rw [ite_eq_right u2]
      by_cases u3 : ((c i).headSolo && (c (i + 1)).tailSolo) = true ∧ ¬ i = l
      · rw [ite_eq_left u3]; linarith
      rw [ite_eq_right u3]
      have one : 1 ≤ T i + I (oneSidedMixMore (c (i + 1))) + E i + if i = l ∧ i ≠ 0 then 1 else 0 := by
        by_cases v : i = l
        · rw [ite_eq_left ⟨v, i0⟩]; linarith
        · rcases oneSidedMix_state (c i) (c (i + 1)) (hc i) (hc (i + 1)) (by simpa using u2) (by by_contra x; exact u3 ⟨by simpa using x, v⟩) with x | x | x
          · have : T i = 1 := by simp only [T, i0, ite_false, I1 x]
            linarith
          · rw [I1 x] at a2 ⊢; linarith
          · have : E i = 1 := by simp only [E, i0, ite_false, I1 x]
            linarith
      have := mul_le_mul_of_nonneg_left one o0.le
      linarith
    have last : Z N w ≤ closedPay (p N = q N) (N = l) (X N w) (C N w) (D N w) (c N) .zero := by
      unfold closedPay; rw [ite_eq_left F.last]; exact (h N le_rfl).2.1
    have K : ∀ i < N, missCut G p q H' (fun _ => o) i w + o * (T i + 2 * I (oneSidedMixMore (c (i + 1))) + (if i = 0 then 1 else 0) - if i = j then 2 else 0) ≤
        closedCut G p q false j (missCut G p q H' (fun _ => o) i w) w i (c (i + 1)) := fun i hi' => by
      have h1 := cut j i hi' _ (hc (i + 1))
      by_cases i0 : i = 0
      · subst i0
        simp only [T, ite_true, ite_eq_right (Ne.symm j0)] at h1 ⊢; linarith
      · simp only [T, i0, ite_false]
        by_cases x : oneSidedMixTwin (c (i + 1)) = true
        · rw [I1 x]
          by_cases ij : i = j
          · have := zero j i hi' _ (hc (i + 1)) (Or.inl x) ij
            rw [ite_eq_left ij]; linarith
          · rw [ite_eq_right ij] at h1 ⊢; linarith
        · have : I (oneSidedMixTwin (c (i + 1))) = 0 := by simp only [I, x]; simp
          rw [this]
          split_ifs at h1 ⊢ <;> linarith
    have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => part i (Finset.mem_range.1 hi')
    have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => K i (Finset.mem_range.1 hi')
    have shift : ∑ i ∈ Finset.range N, E i ≤ ∑ i ∈ Finset.range N, I (oneSidedMixMore (c (i + 1))) := by
      have e1 : ∑ i ∈ Finset.range (N + 1), E i = ∑ i ∈ Finset.range N, I (oneSidedMixMore (c (i + 1))) := by rw [Finset.sum_range_succ']; simp [E]
      rw [Finset.sum_range_succ] at e1
      linarith [E0 N]
    have n0 : ∑ i ∈ Finset.range N, (if i = 0 then (1 : ℝ) else 0) = 1 := by rw [Finset.sum_ite_eq']; simp; omega
    have nj : ∑ i ∈ Finset.range N, (if i = j then (2 : ℝ) else 0) = if j < N then 2 else 0 := by rw [Finset.sum_ite_eq']; simp
    have nl : ∑ i ∈ Finset.range N, (if i = l ∧ i ≠ 0 then (1 : ℝ) else 0) ≤ if j < N then 0 else 1 := by
      by_cases l0 : l = 0
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)]; split_ifs <;> norm_num
      · rw [ite_eq_right (by omega : ¬ j < N)]
        refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ if i = l then (1 : ℝ) else 0)).trans ?_
        · by_cases x : i = l
          · simp only [x, true_and, ite_true]; split_ifs <;> norm_num
          · simp [x]
        · rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, n0, nj] at s1 s2
    have s3 := mul_le_mul_of_nonneg_left shift o0.le
    have s4 := mul_le_mul_of_nonneg_left nl o0.le
    unfold closedRow missLow
    rw [e, closedSum, Finset.sum_range_succ, Finset.sum_add_distrib]
    split_ifs at s2 s4 <;> linarith
  -- the row, when each part is charged to the cut before it
  have left : missLow G N p q H' (fun _ => o) Z w - o ≤ closedRow G N p q H' (fun _ => o) X C D false 0 0 w := by
    obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q false 0 (missCut G p q H' (fun _ => o) i w) w i) (N := N)
    have hc := fun i => closed_mem.1 (hc i)
    let J : ClosedCross → ℝ := fun σ => I (oneSidedMixFork σ) + I (oneSidedMixMore σ)
    have J0 : ∀ σ, 0 ≤ J σ := fun σ => add_nonneg (I0 _) (I0 _)
    have part : ∀ i < N, Z i w - o * ((if i = 0 then 0 else J (c i)) + I (oneSidedMixMore (c (i + 1)))) ≤ closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w) (c i) (c (i + 1)) := fun i hi' => by
      obtain ⟨h1, h2, h3⟩ := h i hi'.le
      have a1 : 0 ≤ if i = 0 then 0 else J (c i) := by split_ifs; exacts [le_rfl, J0 _]
      have a2 := I0 (oneSidedMixMore (c (i + 1)))
      have r := mul_nonneg o0.le (add_nonneg a1 a2)
      unfold closedPay
      by_cases u1 : p i = q i
      · rw [ite_eq_left u1]; linarith
      rw [ite_eq_right u1]
      have i0 : i ≠ 0 := fun i0 => u1 (i0 ▸ F.first)
      by_cases u2 : ((c i).head ^^ (c (i + 1)).tail) = true
      · rw [ite_eq_left u2]; linarith
      rw [ite_eq_right u2]
      by_cases u3 : ((c i).headSolo && (c (i + 1)).tailSolo) = true ∧ ¬ i = 0
      · rw [ite_eq_left u3]; linarith
      rw [ite_eq_right u3]
      have one : 1 ≤ (if i = 0 then 0 else J (c i)) + I (oneSidedMixMore (c (i + 1))) := by
        rw [ite_eq_right i0] at a1 ⊢
        have b1 := I0 (oneSidedMixFork (c i))
        have b2 := I0 (oneSidedMixMore (c i))
        rcases oneSidedMix_state' (c i) (c (i + 1)) (hc i) (hc (i + 1)) (by simpa using u2) (by by_contra x; exact u3 ⟨by simpa using x, i0⟩) with x | x | x
        · simp only [J, I1 x] at *; linarith
        · simp only [J, I1 x] at *; linarith
        · rw [I1 x]; linarith
      have := mul_le_mul_of_nonneg_left one o0.le
      linarith
    have last : Z N w ≤ closedPay (p N = q N) (N = 0) (X N w) (C N w) (D N w) (c N) .zero := by
      unfold closedPay; rw [ite_eq_left F.last]; exact (h N le_rfl).2.1
    have K : ∀ i < N, missCut G p q H' (fun _ => o) i w + o * ((if i + 1 < N then J (c (i + 1)) else 1) + I (oneSidedMixMore (c (i + 1))) - if i = 0 then 2 else 0) ≤
        closedCut G p q false 0 (missCut G p q H' (fun _ => o) i w) w i (c (i + 1)) := fun i hi' => by
      have h1 := cut 0 i hi' _ (hc (i + 1))
      have a2 := I0 (oneSidedMixMore (c (i + 1)))
      have a3 := mul_nonneg o0.le a2
      by_cases i1 : i + 1 < N
      · rw [ite_eq_left i1]
        by_cases x : oneSidedMixFork (c (i + 1)) = true
        · simp only [J, I1 x]
          by_cases i0 : i = 0
          · have := zero 0 i hi' _ (hc (i + 1)) (Or.inr (Or.inl x)) i0
            rw [ite_eq_left i0]; linarith
          · rw [ite_eq_right i0] at h1 ⊢; linarith
        · have : I (oneSidedMixFork (c (i + 1))) = 0 := by simp only [I, x]; simp
          simp only [J, this]
          split_ifs at h1 ⊢ <;> linarith
      · rw [ite_eq_right i1]
        have i0 : ¬ i = 0 := by omega
        rw [ite_eq_right i0] at h1 ⊢; linarith
    have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => part i (Finset.mem_range.1 hi')
    have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => K i (Finset.mem_range.1 hi')
    have shift : ∑ i ∈ Finset.range N, (if i + 1 < N then J (c (i + 1)) else 1) = ∑ i ∈ Finset.range N, (if i = 0 then 0 else J (c i)) + 1 := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun i hi => ite_eq_left (by have := Finset.mem_range.1 hi; omega)]
      simp
    have n0 : ∑ i ∈ Finset.range N, (if i = 0 then (2 : ℝ) else 0) = 2 := by rw [Finset.sum_ite_eq']; simp; omega
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, n0, shift] at s1 s2
    unfold closedRow missLow
    rw [e, closedSum, Finset.sum_range_succ, Finset.sum_add_distrib]
    linarith
  refine le_min (Finset.le_inf' _ _ fun j _ => ?_) (Finset.le_inf' _ _ fun l _ => right N l (by omega) (Or.inl rfl))
  by_cases j0 : j = 0
  · subst j0; exact left
  · exact right j 0 j0 (Or.inr rfl)

end Split

/-! ## The invariant -/

section Parts

/-- The ratio of closed tours and of walks in this file; it is a little less than `fullCutsRatio`. -/
noncomputable def oneSidedMixRatio : ℝ := 2 - 1 / 20000000000

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S T B : Finset V} {p q a b c h v : V} {r' E A Ah L g κc κ A₁ Ah₁ L₁ g₁ κc₁ κ₁ A₂ Ah₂ L₂ g₂ κc₂ κ₂ H H' o r r₁ r₂ : ℝ}
  {Y Yh F R R' Y₁ Yh₁ F₁ R₁ R₁' Y₂ Yh₂ F₂ R₂ R₂' : (Sym2 V → ℝ) → ℝ} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- **A piece of a row**, with two kinds of plans.

* `run`, `off`, `two`: the numbers of `FullCutsPart`, but with a number `κc` of its own for round trips.  With them the piece can stand in the rows of `EstimatesFullCuts` and `EstimatesRowLengths`.
* `low`, `one`: a second offline bound `Yh`, against which the robot's walk has the ratio `oneSidedMixRatio`.  With a second number `Ah` instead of `A` it has the properties of `Y` too (`posAh`, `cap`, `gap`).
* `F`: what a walk really costs, against `Yh`, and against two closed tours, one from each port: at most `E` more than the ratio allows.
* `loop`, `pool`: round trips from both ports; they have the ratio `oneSidedMixRatio` against **every** closed offline tour (`lr`, `pr`). -/
structure OneSidedMixPiece (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (E A Ah L g κc κ : ℝ) (Y Yh F R R' : (Sym2 V → ℝ) → ℝ) : Prop where
  run : ∀ B, S ⊆ B → MixedRun G B lo hi S p q A (threeW g) L Y
  off : ClosedPart G lo hi S p q Y (fun w => Y w + κc) (fun w => Y w + κ)
  two : ∀ w, GrowthOk G S lo hi w → Y w ≤ 30000000 * A
  low : ClosedPart G lo hi S p q Yh (fun w => Yh w + κc) (fun w => Yh w + κ)
  posAh : 0 ≤ Ah
  cap : ∀ w, GrowthOk G S lo hi w → Yh w ≤ 30000000 * Ah
  gap : ∀ w, GrowthOk G S lo hi w → 2 * Y w - A / 5000 ≤ 2 * Yh w - Ah / 5000
  one : ∀ w, GrowthOk G S lo hi w → 2 * Y w - A / 5000 ≤ oneSidedMixRatio * Yh w
  thru : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S F
  back : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S F
  walk : ∀ w, GrowthOk G S lo hi w → F w ≤ oneSidedMixRatio * Yh w
  split : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → F w ≤ oneSidedMixRatio * closedCost S μ w + E
  loop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S R
  pool : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S R'
  lr : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → R w ≤ oneSidedMixRatio * closedCost S μ w
  pr : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → R' w ≤ oneSidedMixRatio * closedCost S μ w

/-- **What the numbers of a part keep**, whatever its length and depth are; `H` is what a cut beside it weighs at least.  Compare `RowLengthsInv`. -/
def OneSidedMixInv (H L g κ : ℝ) : Prop := 0 ≤ L ∧ 2 / 100000 * L ≤ g ∧ 3 / 100000 * (L - κ / 2) ≤ g ∧ -H ≤ κ

/-- **A part**, beside cuts that weigh at least `H`. -/
def OneSidedMixGood (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H : ℝ) : Prop :=
  ∃ A Ah L g κ Y Yh F R R', OneSidedMixInv H L g κ ∧ OneSidedMixPiece G lo hi S p q (9 / 8 * H) A Ah L g (max 0 κ) κ Y Yh F R R'

/-- **A block inside a row** with cuts of weight `o`: its numbers add up over a chain of blocks.  `r` is a reserve. -/
def OneSidedMixBlock (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (S : Finset V) (p q : V) (r : ℝ) : Prop :=
  ∃ A Ah L g κc κ Y Yh F R R', (0 ≤ L ∧ 2 / 100000 * L ≤ g ∧ 3 / 100000 * (L - κc / 2) + r ≤ g ∧ 0 ≤ κc ∧ κ ≤ κc ∧ κc - 4 * o ≤ κ ∧ -(9 / 5 * o) ≤ κ) ∧ OneSidedMixPiece G lo hi S p q (81 / 40 * o) A Ah L g κc κ Y Yh F R R'

theorem oneSidedMix_ratio : 1999 / 1000 ≤ oneSidedMixRatio ∧ oneSidedMixRatio ≤ 2 ∧ oneSidedMixRatio ≤ fullCutsRatio := by
  unfold oneSidedMixRatio fullCutsRatio; norm_num

omit [DecidableEq V] in
theorem OneSidedMixPiece.weaken (P : OneSidedMixPiece G lo hi S p q E A Ah L g κc κ Y Yh F R R') {E' κc' κ' : ℝ} (h1 : E ≤ E') (h2 : κc' ≤ κc) (h3 : κ' ≤ κ) : OneSidedMixPiece G lo hi S p q E' A Ah L g κc' κ' Y Yh F R R' :=
  have w : ∀ {Z : (Sym2 V → ℝ) → ℝ}, ClosedPart G lo hi S p q Z (fun w => Z w + κc) (fun w => Z w + κ) → ClosedPart G lo hi S p q Z (fun w => Z w + κc') (fun w => Z w + κ') := fun P =>
    ⟨P.memp, P.memq, P.walk, fun w hw μ U e J => (add_le_add_right h2 _).trans (P.round w hw μ U e J), fun w hw μ U e => (add_le_add_right h3 _).trans (P.split w hw μ U e)⟩
  ⟨P.run, w P.off, P.two, w P.low, P.posAh, P.cap, P.gap, P.one, P.thru, P.back, P.walk, fun w hw μ U e => (P.split w hw μ U e).trans (add_le_add_right h1 _), P.loop, P.pool, P.lr, P.pr⟩

omit [DecidableEq V] in
/-- The numbers in the sense of `EstimatesFullCuts`. -/
theorem OneSidedMixPiece.full (P : OneSidedMixPiece G lo hi S p q E A Ah L g (max 0 κ) κ Y Yh F R R') (h0 : 0 ≤ H) (h1 : -H ≤ κ) : FullCutsPart G lo hi S p q A L g κ H Y := ⟨P.run, P.off, h0, h1, P.two⟩

omit [DecidableEq V] in
/-- So are the numbers of the second offline bound. -/
theorem OneSidedMixPiece.fullh (P : OneSidedMixPiece G lo hi S p q E A Ah L g (max 0 κ) κ Y Yh F R R') (h0 : 0 ≤ H) (h1 : -H ≤ κ) : FullCutsPart G lo hi S p q Ah L g κ H Yh := by
  refine ⟨fun B hB => ?_, P.low, h0, h1, P.cap⟩
  have r := P.run B hB
  have ok : ∀ {w}, GrowthOk G B lo hi w → 2 * Y w - A / 5000 ≤ 2 * Yh w - Ah / 5000 := fun {w} hw => P.gap w fun a b h => hw a b ⟨h.1, hB h.2.1, hB h.2.2⟩
  exact ⟨r.memp, r.memq, P.posAh, r.posW, r.posL, r.thru.mono (fun _ h => h) subset_rfl fun w hw => by rw [threeRow_thru, threeRow_thru]; linarith [ok hw],
    r.back.mono (fun _ h => h) subset_rfl fun w hw => by rw [threeRow_thru, threeRow_thru]; linarith [ok hw], r.loop.mono (fun _ h => h) subset_rfl fun w hw => by linarith [ok hw],
    r.pool.mono (fun _ h => h) subset_rfl fun w hw => by linarith [ok hw]⟩

omit [DecidableEq V] in
theorem OneSidedMixBlock.mem (P : OneSidedMixBlock G lo hi o S p q r) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, P⟩ := P
  exact ⟨P.off.memp, P.off.memq⟩

omit [DecidableEq V] in
theorem OneSidedMixGood.mem (P : OneSidedMixGood G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, P⟩ := P
  exact ⟨P.off.memp, P.off.memq⟩

omit [DecidableEq V] in
theorem OneSidedMixBlock.mono (P : OneSidedMixBlock G lo hi o S p q r) (h : r' ≤ r) : OneSidedMixBlock G lo hi o S p q r' := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4⟩, P⟩ := P
  exact ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, a2, by linarith, a4⟩, P⟩

omit [DecidableEq V] in
/-- A part is a block of a row whose cuts weigh at least as much as it asks for. -/
theorem OneSidedMixGood.block (P : OneSidedMixGood G lo hi S p q H) (h : H ≤ o) (h0 : 0 ≤ H) : OneSidedMixBlock G lo hi o S p q 0 := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4⟩, P⟩ := P
  have m1 := le_max_left 0 κ
  have m2 := le_max_right 0 κ
  exact ⟨A, Ah, L, g, max 0 κ, κ, Y, Yh, F, R, R', ⟨a1, a2, by linarith, m1, m2, by rcases max_choice 0 κ with e | e <;> rw [e] <;> linarith, by linarith⟩, P.weaken (by linarith) le_rfl le_rfl⟩

omit [DecidableEq V] in
/-- **A chain of blocks with a small reserve is a part** for the next level. -/
theorem OneSidedMixBlock.good (P : OneSidedMixBlock G lo hi o S p q (6 / 100000 * o)) (h : 9 / 5 * o ≤ H') : OneSidedMixGood G lo hi S p q H' := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4, a5, a6, a7⟩, P⟩ := P
  exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', ⟨a1, a2, by linarith, by linarith⟩, P.weaken (by linarith) (max_le a4 a5) le_rfl⟩

/-- The piece read from the other end. -/
theorem OneSidedMixPiece.flip (P : OneSidedMixPiece G lo hi S p q E A Ah L g κc κ Y Yh F R R') : OneSidedMixPiece G lo hi S q p E A Ah L g κc κ Y Yh F R' R := by
  have m1 := P.off.memp
  have m2 := P.off.memq
  have ev : ∀ {μ}, ClosedUse G S q p μ → (Even (closedDeg S μ p) ↔ Even (closedDeg S μ q)) := fun U => oneSidedNest_ports (oneSidedNest_use_swap U) m1 m2
  have od : ∀ {μ}, ClosedUse G S q p μ → Odd (closedDeg S μ q) → Odd (closedDeg S μ p) := fun U h => by
    rw [← Nat.not_even_iff_odd] at h ⊢
    exact fun e => h ((ev U).1 e)
  have w : ∀ {X C D : (Sym2 V → ℝ) → ℝ}, ClosedPart G lo hi S p q X C D → ClosedPart G lo hi S q p X C D := fun P =>
    ⟨m2, m1, fun w hw μ U h => P.walk w hw μ (oneSidedNest_use_swap U) (od U h), fun w hw μ U h J => P.round w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J m2),
      fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 h)⟩
  exact ⟨fun B hB => by have := P.run B hB; exact ⟨m2, m1, this.posA, this.posW, this.posL, this.back, this.thru, this.pool, this.loop⟩, w P.off, P.two, w P.low, P.posAh, P.cap, P.gap, P.one, P.back, P.thru, P.walk,
    fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 h), P.pool, P.loop, fun w hw μ U h J => P.pr w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J m2),
    fun w hw μ U h J => P.lr w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J m2)⟩

theorem OneSidedMixBlock.flip (P : OneSidedMixBlock G lo hi o S p q r) : OneSidedMixBlock G lo hi o S q p r := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', n, P⟩ := P
  exact ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R', R, n, P.flip⟩

theorem OneSidedMixGood.flip (P : OneSidedMixGood G lo hi S p q H) : OneSidedMixGood G lo hi S q p H := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', n, P⟩ := P
  exact ⟨A, Ah, L, g, κ, Y, Yh, F, R', R, n, P.flip⟩

/-! ### Two pieces with one common node -/

/-- **What a tour of two pieces with the common node `h` leaves in each of them.** -/
theorem oneSidedMix_halves (hS : a ∈ S ∧ h ∈ S) (hT : h ∈ T ∧ b ∈ T) (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) (U : ClosedUse G (S ∪ T) a b μ) :
    (∀ w, closedCost (S ∪ T) μ w = closedCost S μ w + closedCost T μ w) ∧
      (ClosedUse G S a h μ ∧ (ClosedJoin (S ∪ T) a b μ → ClosedJoin S a h μ) ∧ (Even (closedDeg (S ∪ T) μ a) → Even (closedDeg S μ a))) ∧
      (ClosedUse G T h b μ ∧ (ClosedJoin (S ∪ T) a b μ → ClosedJoin T h b μ) ∧ (Even (closedDeg (S ∪ T) μ a) → Even (closedDeg T μ h))) ∧ (ClosedJoin S a h μ ∨ ClosedJoin T h b μ) := by
  have s1 : S ⊆ S ∪ T := Finset.subset_union_left
  have s2 : T ⊆ S ∪ T := Finset.subset_union_right
  have i2 : ∀ v ∈ T, v ∈ S → v = h := fun v h1 h2 => hi' v h2 h1
  have hO : ∀ x ∈ S, ∀ y ∈ T, x ≠ h → y ≠ h → μ s(x, y) = 0 := fun x hx y hy h1 h2 => by_contra fun c => (ho x hx y hy (U.link x (s1 hx) y (s2 hy) c)).elim h1 h2
  have hO' : ∀ x ∈ T, ∀ y ∈ S, x ≠ h → y ≠ h → μ s(x, y) = 0 := fun x hx y hy h1 h2 => by rw [Sym2.eq_swap]; exact hO y hy x hx h2 h1
  have A := oneSidedNest_half hS.2 hS.1 hT.2 hi' hO U
  have U' := oneSidedNest_use_swap U
  have pt := oneSidedNest_ports U (s1 hS.1) (s2 hT.2)
  have jo := fun J : ClosedJoin (S ∪ T) a b μ => oneSidedNest_join_swap J (s1 hS.1)
  have e : S ∪ T = T ∪ S := Finset.union_comm _ _
  rw [e] at U' pt jo
  have B := oneSidedNest_half hT.1 hT.2 hS.1 i2 hO' U'
  have UT := oneSidedNest_use_swap B.1
  refine ⟨fun w => oneSidedNest_cost_union hS.2 hT.1 hi' (oneSidedNest_loop U (s1 hS.2)) hO, A,
    ⟨UT, fun J => oneSidedNest_join_swap (B.2.1 (jo (e ▸ J))) hT.2, fun E => (oneSidedNest_ports UT hT.1 hT.2).2 (B.2.2 (pt.1 (e ▸ E)))⟩, ?_⟩
  by_contra hn
  rw [not_or] at hn
  have n2 : ¬ ClosedJoin T b h μ := fun J => hn.2 (oneSidedNest_join_swap J hT.2)
  have n1 := hn.1
  unfold ClosedJoin at n1 n2
  push Not at n1 n2
  obtain ⟨W, w1, w2, w3, w4⟩ := n1
  obtain ⟨X, x1, x2, x3, x4⟩ := n2
  have l1 := oneSidedNest_lift hO hS.2 w1 w2 w4
  have l2 := oneSidedNest_lift hO' hT.1 x1 x2 x4
  rw [← e] at l2
  have := U.cov ((S ∪ T) \ W ∩ ((S ∪ T) \ X)) (Finset.inter_subset_left.trans Finset.sdiff_subset) ⟨h, by simp [w4, x4, hS.2]⟩ (l1.compl.inter l2.compl)
  simp only [Finset.mem_inter, Finset.mem_sdiff] at this
  tauto

/-- The offline bounds of two pieces add up. -/
theorem oneSidedMix_off (P : ClosedPart G lo hi S a h Y₁ (fun w => Y₁ w + κc₁) (fun w => Y₁ w + κ₁)) (Q : ClosedPart G lo hi T h b Y₂ (fun w => Y₂ w + κc₂) (fun w => Y₂ w + κ₂)) (h1 : 0 ≤ κc₁) (h2 : 0 ≤ κc₂)
    (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) :
    ClosedPart G lo hi (S ∪ T) a b (fun w => Y₁ w + Y₂ w) (fun w => Y₁ w + Y₂ w + (κc₁ + κc₂)) (fun w => Y₁ w + Y₂ w + min (κc₁ + κ₂) (κ₁ + κc₂)) := by
  have low : ∀ {S p q Y κc κ w μ}, ClosedPart G lo hi S p q Y (fun w => Y w + κc) (fun w => Y w + κ) → 0 ≤ κc → GrowthOk G S lo hi w → ClosedUse G S p q μ → ClosedJoin S p q μ → Y w ≤ closedCost S μ w := fun {S p q Y κc κ w μ} P h0 hw U J => by
    rcases Nat.even_or_odd (closedDeg S μ p) with E | O
    · linarith [P.round w hw μ U E J]
    · exact P.walk w hw μ U O
  have s1 : S ⊆ S ∪ T := Finset.subset_union_left
  have s2 : T ⊆ S ∪ T := Finset.subset_union_right
  refine ⟨s1 P.memp, s2 Q.memq, fun w hw μ U O => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩ <;>
    obtain ⟨e, ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, J'⟩ := oneSidedMix_halves ⟨P.memp, P.memq⟩ ⟨Q.memp, Q.memq⟩ hi' ho U <;> rw [e] <;>
    have w1 := oneSidedNest_ok s1 hw <;> have w2 := oneSidedNest_ok s2 hw
  · have J := U.join_of_odd O
    exact add_le_add (low P h1 w1 U1 (J1 J)) (low Q h2 w2 U2 (J2 J))
  · linarith [P.round w w1 μ U1 (E1 E) (J1 J), Q.round w w2 μ U2 (E2 E) (J2 J)]
  · rcases J' with J | J
    · linarith [P.round w w1 μ U1 (E1 E) J, Q.split w w2 μ U2 (E2 E), min_le_left (κc₁ + κ₂) (κ₁ + κc₂)]
    · linarith [P.split w w1 μ U1 (E1 E), Q.round w w2 μ U2 (E2 E) J, min_le_right (κc₁ + κ₂) (κ₁ + κc₂)]

/-- **Two pieces one after the other**: all costs and all numbers add up, and the loss `E` does not grow. -/
theorem OneSidedMixPiece.series (P : OneSidedMixPiece G lo hi S a h E A₁ Ah₁ L₁ g₁ κc₁ κ₁ Y₁ Yh₁ F₁ R₁ R₁') (Q : OneSidedMixPiece G lo hi T h b E A₂ Ah₂ L₂ g₂ κc₂ κ₂ Y₂ Yh₂ F₂ R₂ R₂') (h1 : 0 ≤ κc₁) (h2 : 0 ≤ κc₂)
    (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) :
    OneSidedMixPiece G lo hi (S ∪ T) a b E (A₁ + A₂) (Ah₁ + Ah₂) (L₁ + L₂) (g₁ + g₂) (κc₁ + κc₂) (min (κc₁ + κ₂) (κ₁ + κc₂)) (fun w => Y₁ w + Y₂ w) (fun w => Yh₁ w + Yh₂ w) (fun w => F₁ w + F₂ w) (fun w => R₁ w + R₂ w)
      fun w => R₂' w + R₁' w := by
  have s1 : S ⊆ S ∪ T := Finset.subset_union_left
  have s2 : T ⊆ S ∪ T := Finset.subset_union_right
  have cov : ∀ v ∈ S ∪ T, v ∈ S ∨ v ∈ T := fun v => Finset.mem_union.1
  have cov' : ∀ v ∈ S ∪ T, v ∈ T ∨ v ∈ S := fun v hv => (cov v hv).symm
  have ok1 : ∀ {w}, GrowthOk G (S ∪ T) lo hi w → GrowthOk G S lo hi w := fun hw => oneSidedNest_ok s1 hw
  have ok2 : ∀ {w}, GrowthOk G (S ∪ T) lo hi w → GrowthOk G T lo hi w := fun hw => oneSidedNest_ok s2 hw
  have β0 : 0 ≤ oneSidedMixRatio := by linarith [oneSidedMix_ratio.1]
  have halves := fun {μ} (U : ClosedUse G (S ∪ T) a b μ) => oneSidedMix_halves (G := G) ⟨P.off.memp, P.off.memq⟩ ⟨Q.off.memp, Q.off.memq⟩ hi' ho U
  refine ⟨fun B hB => ?_, oneSidedMix_off P.off Q.off h1 h2 hi' ho, fun w hw => by linarith [P.two w (ok1 hw), Q.two w (ok2 hw)], oneSidedMix_off P.low Q.low h1 h2 hi' ho,
    add_nonneg P.posAh Q.posAh, fun w hw => by linarith [P.cap w (ok1 hw), Q.cap w (ok2 hw)], fun w hw => by linarith [P.gap w (ok1 hw), Q.gap w (ok2 hw)], fun w hw => by linarith [P.one w (ok1 hw), Q.one w (ok2 hw)],
    fun B hB => oneSidedNest_then (P.thru B (s1.trans hB)) (Q.thru B (s2.trans hB)) cov fun w _ => le_rfl, fun B hB => oneSidedNest_then (Q.back B (s2.trans hB)) (P.back B (s1.trans hB)) cov' fun w _ => by linarith,
    fun w hw => by linarith [P.walk w (ok1 hw), Q.walk w (ok2 hw)], fun w hw μ U e => ?_,
    fun B hB => oneSidedNest_insert (P.loop B (s1.trans hB)) (Q.loop B (s2.trans hB)) P.off.memq cov fun w _ => le_rfl,
    fun B hB => oneSidedNest_insert (Q.pool B (s2.trans hB)) (P.pool B (s1.trans hB)) Q.off.memp cov' fun w _ => le_rfl, fun w hw μ U e J => ?_, fun w hw μ U e J => ?_⟩
  · have p1 := P.run B (s1.trans hB)
    have q1 := Q.run B (s2.trans hB)
    have pw := p1.posW
    have qw := q1.posW
    refine ⟨s1 P.off.memp, s2 Q.off.memq, add_nonneg p1.posA q1.posA, by unfold threeW at *; linarith, add_nonneg p1.posL q1.posL, oneSidedNest_then p1.thru q1.thru cov fun w _ => ?_,
      oneSidedNest_then q1.back p1.back cov' fun w _ => ?_, oneSidedNest_insert p1.loop q1.loop P.off.memq cov fun w _ => ?_, oneSidedNest_insert q1.pool p1.pool Q.off.memp cov' fun w _ => ?_⟩
    · simp only [threeRow_thru]; linarith
    · simp only [threeRow_thru]; linarith
    · linarith
    · linarith
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, J⟩ := halves U
    have w1 := ok1 hw
    have w2 := ok2 hw
    rw [e']
    rcases J with J | J
    · have x1 := mul_le_mul_of_nonneg_left (P.low.round w w1 μ U1 (E1 e) J) β0
      have x2 := mul_nonneg β0 h1
      linarith [P.walk w w1, Q.split w w2 μ U2 (E2 e)]
    · have x1 := mul_le_mul_of_nonneg_left (Q.low.round w w2 μ U2 (E2 e) J) β0
      have x2 := mul_nonneg β0 h2
      linarith [Q.walk w w2, P.split w w1 μ U1 (E1 e)]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.lr w (ok1 hw) μ U1 (E1 e) (J1 J), Q.lr w (ok2 hw) μ U2 (E2 e) (J2 J)]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.pr w (ok1 hw) μ U1 (E1 e) (J1 J), Q.pr w (ok2 hw) μ U2 (E2 e) (J2 J)]

theorem OneSidedMixBlock.series (P : OneSidedMixBlock G lo hi o S a h r₁) (Q : OneSidedMixBlock G lo hi o T h b r₂) (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) :
    OneSidedMixBlock G lo hi o (S ∪ T) a b (r₁ + r₂) := by
  obtain ⟨A₁, Ah₁, L₁, g₁, κc₁, κ₁, Y₁, Yh₁, F₁, R₁, R₁', ⟨a1, a2, a3, a4, a5, a6, a7⟩, P⟩ := P
  obtain ⟨A₂, Ah₂, L₂, g₂, κc₂, κ₂, Y₂, Yh₂, F₂, R₂, R₂', ⟨b1, b2, b3, b4, b5, b6, b7⟩, Q⟩ := Q
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨by linarith, by linarith, by linarith, by linarith, (min_le_left _ _).trans (by linarith), le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩, P.series Q a4 b4 hi' ho⟩

/-! ### A piece that hangs at one port -/

/-- Every announced interval is `[ℓ, u]` with `0 < ℓ ≤ u ≤ 201/100 ℓ`. -/
def OneSidedMixSpan (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Prop := ∀ a b, G.Adj a b → 0 < lo s(a, b) ∧ lo s(a, b) ≤ hi s(a, b) ∧ hi s(a, b) ≤ 201 / 100 * lo s(a, b)

/-- The offline optimum for closed tours from `p`. -/
noncomputable def oneSidedMixTour (G : SimpleGraph V) (S : Finset V) (p : V) (w : Sym2 V → ℝ) : ℝ := sInf {x | ∃ μ, ClosedUse G S p p μ ∧ x = closedCost S μ w}

omit [DecidableEq V] in
theorem oneSidedMix_cost_mono {w w' : Sym2 V → ℝ} {m : ℝ} (hμ : ∀ x ∈ S, ∀ y ∈ S, μ s(x, y) ≠ 0 → G.Adj x y) (h : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → w s(x, y) ≤ m * w' s(x, y)) : closedCost S μ w ≤ m * closedCost S μ w' := by
  unfold closedCost
  rw [mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases c : μ s(x, y) = 0
  · simp [c]
  · have := mul_le_mul_of_nonneg_left (h x hx y hy (hμ x hx y hy c)) (Nat.cast_nonneg (α := ℝ) (μ s(x, y)))
    linarith

/-- **A block that hangs at one port**: the robot enters and leaves at `p`, and this has the ratio `oneSidedMixRatio`. -/
theorem OneSidedMixBlock.close (hs : OneSidedMixSpan G lo hi) (o0 : 0 < o) (P : OneSidedMixBlock G lo hi o S p q r) : OneSidedMixBlock G lo hi o S p p 0 := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', -, P⟩ := P
  have mp := P.off.memp
  have mq := P.off.memq
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have okl : GrowthOk G S lo hi lo := fun a b h => ⟨le_rfl, (hs a b h.1).2.1⟩
  -- closed tours from `p` are closed tours of the piece
  have use : ∀ {μ}, ClosedUse G S p p μ → ∀ w, GrowthOk G S lo hi w → R w ≤ oneSidedMixRatio * closedCost S μ w := fun {μ} U w hw =>
    P.lr w hw μ ⟨U.link, fun v hv h1 _ => U.even v hv h1 h1, fun W hW hne hO => Or.inl ((U.cov W hW hne hO).elim id id)⟩ (U.port mp) fun W hW hO hp => by
      by_contra hn
      exact (Finset.mem_sdiff.1 ((U.cov _ Finset.sdiff_subset ⟨q, Finset.mem_sdiff.2 ⟨mq, hn⟩⟩ hO.compl).elim id id)).2 hp
  have cost0 : ∀ {μ w}, ClosedUse G S p p μ → GrowthOk G S lo hi w → 0 ≤ closedCost S μ w := fun {μ w} U hw => by
    have := oneSidedMix_cost_mono (S := S) (μ := μ) (w := fun _ => 0) (w' := w) (m := 1) U.link fun x hx y hy hxy => by
      rw [one_mul]; exact (hs x y hxy).1.le.trans (hw x y ⟨hxy, hx, hy⟩).1
    have z : closedCost S μ (fun _ => 0) = 0 := by simp [closedCost]
    linarith
  obtain ⟨μ₀, U₀⟩ : ∃ μ, ClosedUse G S p p μ := by
    obtain ⟨W, -, hW⟩ := P.loop S subset_rfl
    exact ⟨_, (closed_tour (w := lo) ((hW lo).1.tour (hW lo).2.1)).1⟩
  have ne : ∀ w, {x | ∃ μ, ClosedUse G S p p μ ∧ x = closedCost S μ w}.Nonempty := fun w => ⟨_, μ₀, U₀, rfl⟩
  have bd : ∀ w, GrowthOk G S lo hi w → BddBelow {x | ∃ μ, ClosedUse G S p p μ ∧ x = closedCost S μ w} := fun w hw => ⟨0, fun x ⟨μ, U, e⟩ => e ▸ cost0 U hw⟩
  set C : (Sym2 V → ℝ) → ℝ := oneSidedMixTour G S p with hC
  have low : ∀ {μ w}, GrowthOk G S lo hi w → ClosedUse G S p p μ → C w ≤ closedCost S μ w := fun {μ w} hw U => csInf_le (bd w hw) ⟨μ, U, rfl⟩
  have C0 : ∀ w, GrowthOk G S lo hi w → 0 ≤ C w := fun w hw => le_csInf (ne w) fun x ⟨μ, U, e⟩ => e ▸ cost0 U hw
  have hR : ∀ w, GrowthOk G S lo hi w → R w ≤ oneSidedMixRatio * C w := fun w hw => by
    rw [← div_le_iff₀' (by linarith)]
    refine le_csInf (ne w) fun x ⟨μ, U, e⟩ => ?_
    rw [e, div_le_iff₀' (by linarith)]; exact use U w hw
  -- all weights in the intervals give nearly the same optimum
  have up : ∀ w, GrowthOk G S lo hi w → C w ≤ 201 / 100 * C lo ∧ C lo ≤ C w := fun w hw => by
    constructor
    · rw [← div_le_iff₀' (by norm_num)]
      refine le_csInf (ne lo) fun x ⟨μ, U, e⟩ => ?_
      rw [e, div_le_iff₀' (by norm_num)]
      exact (low hw U).trans (oneSidedMix_cost_mono U.link fun x hx y hy hxy => (hw x y ⟨hxy, hx, hy⟩).2.trans (hs x y hxy).2.2)
    · refine le_csInf (ne w) fun x ⟨μ, U, e⟩ => ?_
      rw [e]
      refine (low okl U).trans ((oneSidedMix_cost_mono (m := 1) U.link fun x hx y hy hxy => ?_).trans (one_mul _).le)
      rw [one_mul]; exact (hw x y ⟨hxy, hx, hy⟩).1
  have K0 := C0 lo okl
  have part : ∀ {Z : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G S lo hi w → Z w ≤ C w) → ClosedPart G lo hi S p p Z (fun w => Z w + 0) (fun w => Z w + 0) := fun hZ =>
    ⟨mp, mp, fun w hw μ U _ => (hZ w hw).trans (low hw U), fun w hw μ U _ _ => by linarith [hZ w hw, low hw U], fun w hw μ U _ => by linarith [hZ w hw, low hw U]⟩
  have ok : ∀ {B w}, S ⊆ B → GrowthOk G B lo hi w → GrowthOk G S lo hi w := fun hB hw => oneSidedNest_ok hB hw
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have go : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S fun w => 2 * ((oneSidedMixRatio * C w + 1 / 20000000000 * C lo) / 2) - 5000 * (1 / 20000000000 * C lo) / 5000 := fun B hB =>
    (P.loop B hB).mono (fun _ h => h) subset_rfl fun w hw => by linarith [hR w (ok hB hw)]
  refine ⟨5000 * (1 / 20000000000 * C lo), 5000 * (1 / 20000000000 * C lo), 0, 0, 0, 0, fun w => (oneSidedMixRatio * C w + 1 / 20000000000 * C lo) / 2, C, R, R, R, ⟨le_rfl, by norm_num, by norm_num, le_rfl, le_rfl, by linarith, by linarith⟩, ?_⟩
  refine ⟨fun B hB => ⟨mp, mp, by linarith, by unfold threeW; norm_num, le_rfl, ?_, ?_, ?_, ?_⟩, part fun w hw => ?_, fun w hw => ?_, part fun _ _ => le_rfl, by linarith, fun w hw => by linarith [up w hw], fun w hw => ?_, fun w hw => by linarith, P.loop, P.loop, hR,
    fun w hw μ U _ => ?_, P.loop, P.loop, fun w hw μ U _ _ => use U w hw, fun w hw μ U _ _ => use U w hw⟩
  · exact (go B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]; linarith
  · exact (go B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]; linarith
  · exact (go B hB).mono (fun _ h => h) subset_rfl fun w _ => by linarith
  · exact (go B hB).mono (fun _ h => h) subset_rfl fun w _ => by linarith
  · have := (up w hw).2; rw [eβ]; linarith
  · have := up w hw; rw [eβ]; linarith
  · have := (up w hw).2; rw [eβ]; linarith
  · linarith [use U w hw]

omit [DecidableEq V] in
/-- A single node: all numbers are `0`. -/
theorem oneSidedMix_point (v : V) (h0 : 0 ≤ H) : OneSidedMixPiece G lo hi {v} v v (9 / 8 * H) 0 0 0 0 (max 0 0) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) fun _ => 0 := by
  have z : (fun w : Sym2 V → ℝ => (fun _ => (0 : ℝ)) w + 0) = fun _ => 0 := by simp
  have C : ClosedPart G lo hi {v} v v (fun _ => 0) (fun w => (fun _ => (0 : ℝ)) w + max 0 0) (fun w => (fun _ => (0 : ℝ)) w + 0) := by simpa using closed_node (G := G) (lo := lo) (hi := hi) v
  have st : ∀ B, {v} ⊆ B → ∀ {c : ℝ}, 0 ≤ c → GrowthPlan G B (GrowthOk G B lo hi) v v {v} fun _ => c := fun B hB {c} hc => growth_stay (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => hc
  have c0 : ∀ {w μ}, GrowthOk G {v} lo hi w → ClosedUse G {v} v v μ → 0 ≤ closedCost {v} μ w := fun {w μ} hw U => by
    simp [closedCost, oneSidedNest_loop U (Finset.mem_singleton_self v)]
  have β0 : 0 ≤ oneSidedMixRatio := by linarith [oneSidedMix_ratio.1]
  refine ⟨fun B hB => ⟨by simp, by simp, le_rfl, by unfold threeW; norm_num, le_rfl, ?_, ?_, ?_, ?_⟩, C,
    fun _ _ => by norm_num, C, le_rfl, fun _ _ => by norm_num, fun _ _ => le_rfl, fun _ _ => by norm_num, fun B hB => st B hB le_rfl, fun B hB => st B hB le_rfl, fun _ _ => by simp, fun w hw μ U _ => ?_, fun B hB => st B hB le_rfl, fun B hB => st B hB le_rfl,
    fun w hw μ U _ _ => mul_nonneg β0 (c0 hw U), fun w hw μ U _ _ => mul_nonneg β0 (c0 hw U)⟩
  · exact (st B hB le_rfl).mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]; norm_num
  · exact (st B hB le_rfl).mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]; norm_num
  · simpa using st B hB le_rfl
  · simpa using st B hB le_rfl
  · have := mul_nonneg β0 (c0 hw U); linarith

omit [DecidableEq V] in
/-- A single node, beside any cuts. -/
theorem oneSidedMix_node (v : V) (h0 : 0 ≤ H) : OneSidedMixGood G lo hi {v} v v H := ⟨_, _, _, _, _, _, _, _, _, _, ⟨le_rfl, by norm_num, by norm_num, by linarith⟩, oneSidedMix_point v h0⟩

omit [DecidableEq V] in
theorem OneSidedMixGood.mono (P : OneSidedMixGood G lo hi S p q H) (h : H ≤ H') : OneSidedMixGood G lo hi S p q H' := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4⟩, P⟩ := P
  exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, by linarith⟩, P.weaken (by linarith) le_rfl le_rfl⟩

end Parts

/-! ### A node with two links to a part, and a single link -/

section Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S T : Finset V} {p q b c h : V} {H o κ r : ℝ} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ} {Z : (Sym2 V → ℝ) → ℝ}

/-- What a closed tour does at a node `c` with links to both ports of a part (compare the proof of `OneSidedNestGood.fan`): `m` and `n` passages over the two links. -/
theorem oneSidedMix_fan_use (hp : p ∈ S) (hq : q ∈ S) (hc : c ∉ S) (hne : p ≠ q) (ho : ∀ y ∈ S, G.Adj c y → y = p ∨ y = q) (U : ClosedUse G (insert c S) c p μ) :
    ∃ m n i j : ℕ, closedDeg (insert c S) μ c = m + n ∧ Even (closedDeg S μ p + m) = Even (closedDeg (insert c S) μ p) ∧ Even (j + n) ∧ closedDeg S μ p = i ∧ (Even i ↔ Even j) ∧
      (∀ w, closedCost (insert c S) μ w = closedCost S μ w + (m * w s(c, p) + n * w s(c, q))) ∧ ClosedUse G S p q μ ∧ (n = 0 → ClosedJoin S p q μ) ∧
        (ClosedJoin (insert c S) c p μ → m + n ≠ 0 ∧ (m = 0 → ClosedJoin S p q μ)) := by
  have sS : S ⊆ insert c S := Finset.subset_insert c S
  have mc : c ∈ insert c S := Finset.mem_insert_self c S
  have l0 : μ s(c, c) = 0 := oneSidedNest_loop U mc
  have z : ∀ y ∈ S, y ≠ p → y ≠ q → μ s(c, y) = 0 := fun y hy h1 h2 => by_contra fun k => (ho y hy (U.link c mc y (sS hy) k)).elim h1 h2
  have out : ∀ {y}, y ∈ insert c S → y ∉ S → y = c := fun hy hn => (Finset.mem_insert.1 hy).resolve_right hn
  have US : ClosedUse G S p q μ := oneSidedNest_use U sS (fun x hx h1 h2 y hy hn => by rw [out hy hn, Sym2.eq_swap]; exact z x hx h1 h2) (fun h => absurd h hc) fun _ => Or.inl rfl
  have dg : ∀ v, closedDeg (insert c S) μ v = μ s(c, v) + closedDeg S μ v := fun v => by unfold closedDeg; rw [Finset.sum_insert hc, Sym2.eq_swap]
  refine ⟨μ s(c, p), μ s(c, q), _, closedDeg S μ q, ?_, by rw [dg, add_comm], ?_, rfl, oneSidedNest_ports US hp hq, ?_, US, fun hn => ?_, fun J => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · rw [dg, l0, zero_add]
    exact oneSidedNest_sum_ports hp hq hne z
  · have := U.even q (sS hq) (fun e => hc (e ▸ hq)) hne.symm
    rwa [dg, add_comm] at this
  · intro w
    rw [oneSidedNest_cost_insert hc l0, oneSidedNest_sum_ports hp hq hne fun y hy h1 h2 => by rw [z y hy h1 h2]; simp]
  · exact oneSidedNest_free U sS hq (fun h => absurd h hc) (fun _ => rfl) fun x hx h1 y hy hyn => by
      rw [out hy hyn, Sym2.eq_swap]
      by_cases h2 : x = q
      · rw [h2]; exact hn
      · exact z x hx h1 h2
  · have := J {c} (by simp) (fun x hx y hy hn => by
      rw [Finset.mem_singleton] at hx hn
      subst hx
      have hy := (Finset.mem_insert.1 hy).resolve_left hn
      by_cases h1 : y = p
      · rw [h1]; omega
      by_cases h2 : y = q
      · rw [h2]; omega
      exact z y hy h1 h2) (Finset.mem_singleton_self c)
    exact hc ((Finset.mem_singleton.1 this) ▸ hp)
  · -- only `q` is linked to `c`
    intro W hW hO hpW
    by_contra hn
    have := oneSidedNest_join_swap J mc W (hW.trans sS) (fun x hx y hy hyn => by
      by_cases hyS : y ∈ S
      · exact hO x hx y hyS hyn
      · rw [out hy hyS, Sym2.eq_swap]
        by_cases h1 : x = p
        · rw [h1]; exact h0
        · exact z x (hW hx) h1 fun h2 => hn (h2 ▸ hx)) hpW
    exact hc (hW this)

/-- The weights of the two links: between `o` and a little more than `2 o`. -/
def OneSidedMixLinks (o x y : ℝ) : Prop := (o ≤ x ∧ x ≤ 2 * fullCutsBand * o) ∧ (o ≤ y ∧ y ≤ 2 * fullCutsBand * o)

/-- What the node adds to the offline bound. -/
noncomputable def oneSidedMixAdd (o κ : ℝ) (p q c : V) (w : Sym2 V → ℝ) : ℝ := min (min (w s(c, p) + max 0 κ) (w s(c, q))) (9 / 5 * o)

omit [DecidableEq V] in
theorem oneSidedMix_add (h : OneSidedMixLinks o (w s(c, p)) (w s(c, q))) (o0 : 0 < o) :
    o ≤ oneSidedMixAdd o κ p q c w ∧ oneSidedMixAdd o κ p q c w ≤ w s(c, p) + max 0 κ ∧ oneSidedMixAdd o κ p q c w ≤ w s(c, q) ∧ oneSidedMixAdd o κ p q c w ≤ 9 / 5 * o ∧
      (oneSidedMixAdd o κ p q c w = w s(c, p) + max 0 κ ∨ oneSidedMixAdd o κ p q c w = w s(c, q) ∨ oneSidedMixAdd o κ p q c w = 9 / 5 * o) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h
  have := le_max_left 0 κ
  unfold oneSidedMixAdd
  refine ⟨le_min (le_min (by linarith) a3) (by linarith), (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, ?_⟩
  rcases min_choice (min (w s(c, p) + max 0 κ) (w s(c, q))) (9 / 5 * o) with e | e
  · rw [e]; rcases min_choice (w s(c, p) + max 0 κ) (w s(c, q)) with e | e <;> rw [e] <;> simp
  · rw [e]; simp

/-- The offline bounds of the part with its node. -/
theorem oneSidedMix_fan_off (P : ClosedPart G lo hi S p q Z (fun w => Z w + max 0 κ) (fun w => Z w + κ)) (hκ : -o ≤ κ) (hc : c ∉ S) (hne : p ≠ q) (ho : ∀ y ∈ S, G.Adj c y → y = p ∨ y = q) (o0 : 0 < o)
    (bd : ∀ w, GrowthOk G (insert c S) lo hi w → OneSidedMixLinks o (w s(c, p)) (w s(c, q))) :
    ClosedPart G lo hi (insert c S) c p (fun w => Z w + oneSidedMixAdd o κ p q c w) (fun w => Z w + oneSidedMixAdd o κ p q c w + o) (fun w => Z w + oneSidedMixAdd o κ p q c w + -(9 / 5 * o)) := by
  have sS : S ⊆ insert c S := Finset.subset_insert c S
  have m0 := le_max_left 0 κ
  refine ⟨Finset.mem_insert_self c S, sS P.memp, fun w hw μ U E => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩ <;>
    obtain ⟨m, n, i, j, d1, -, d3, d4, d5, d6, US, d7, d8⟩ := oneSidedMix_fan_use P.memp P.memq hc hne ho U <;>
    obtain ⟨b1, b2, b3, b4, -⟩ := oneSidedMix_add (κ := κ) (bd w hw) o0 <;> obtain ⟨⟨a1, a2⟩, a3, a4⟩ := bd w hw <;> have ok := oneSidedNest_ok sS hw <;>
    have L1 := P.walk w ok μ US <;> have L2 := P.round w ok μ US <;> have L3 := P.split w ok μ US <;> rw [d4] at L1 L2 L3 <;> rw [d1] at E <;> rw [d6] <;>
    have x0 : 0 ≤ (m : ℝ) * w s(c, p) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · rw [← Nat.not_even_iff_odd] at E L1
    by_cases hn : n = 0
    · subst hn
      have hm : 1 ≤ m := by rw [Nat.even_iff] at E; omega
      have := oneSidedNest_pass hm (by linarith : 0 ≤ w s(c, p))
      have := L2 (by simp only [Nat.even_iff] at *; omega) (d7 rfl)
      push_cast at *; linarith
    · by_cases hi : Even i
      · have h1 : 1 ≤ m := by simp only [Nat.even_iff] at *; omega
        have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        have := L3 hi
        push_cast at *; linarith
      · have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
        have := L1 hi
        push_cast at *; linarith
  · obtain ⟨d8, d9⟩ := d8 J
    rw [← Nat.not_even_iff_odd] at L1
    by_cases hn : n = 0
    · subst hn
      have hm : 2 ≤ m := by rw [Nat.even_iff] at E; omega
      have := oneSidedNest_pass hm (by linarith : 0 ≤ w s(c, p))
      have := L2 (by simp only [Nat.even_iff] at *; omega) (d7 rfl)
      push_cast at *; linarith
    · by_cases hi : Even i
      · have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        by_cases hm : m = 0
        · have := L2 hi (d9 hm)
          push_cast at *; linarith
        · have h1 : 2 ≤ m := by simp only [Nat.even_iff] at *; omega
          have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
          have := L3 hi
          push_cast at *; linarith
      · have h1 : 1 ≤ m := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
        have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
        have := L1 hi
        push_cast at *; linarith
  · rw [← Nat.not_even_iff_odd] at L1
    by_cases hn : n = 0
    · subst hn
      have := L2 (by simp only [Nat.even_iff] at *; omega) (d7 rfl)
      push_cast at *; linarith
    · by_cases hi : Even i
      · have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        have := L3 hi
        push_cast at *; linarith
      · have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
        have := L1 hi
        push_cast at *; linarith

theorem oneSidedMix_band {o t : ℝ} (h : t ≤ 2 * fullCutsBand * o) : t ≤ 2 * o + 2 / 10000000000 * o := by unfold fullCutsBand at h; linarith

/-- **A node `c` with links to both ports of a part that is left at the port `p`.**  The robot looks at the link `x` to `p`.  If `x` and the extra cost `L` of a round trip are together less than about `2 o`, it uses this link and makes a round trip
through the part; otherwise it uses the other link and walks. -/
theorem OneSidedMixGood.fan (P : OneSidedMixGood G lo hi S p q H) (hH : H ≤ o) (hc : c ∉ S) (hne : p ≠ q) (hcp : G.Adj c p) (hcq : G.Adj c q) (ho : ∀ y ∈ S, G.Adj c y → y = p ∨ y = q) (o0 : 0 < o)
    (lim : ∀ y, y = p ∨ y = q → o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) : OneSidedMixBlock G lo hi o (insert c S) c p 0 := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', ⟨n1, n2, n3, n4⟩, P⟩ := P
  have hp := P.off.memp
  have hq := P.off.memq
  have sS : S ⊆ insert c S := Finset.subset_insert c S
  have mc : c ∈ insert c S := Finset.mem_insert_self c S
  have m0 := le_max_left 0 κ
  have m1 := le_max_right 0 κ
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have bd : ∀ {B}, insert c S ⊆ B → ∀ {w}, GrowthOk G B lo hi w → OneSidedMixLinks o (w s(c, p)) (w s(c, q)) := fun hB w hw => by
    have h1 := hw c p ⟨hcp, hB mc, hB (sS hp)⟩
    have h2 := hw c q ⟨hcq, hB mc, hB (sS hq)⟩
    have l1 := lim p (Or.inl rfl)
    have l2 := lim q (Or.inr rfl)
    exact ⟨⟨l1.1.trans h1.1, h1.2.trans l1.2⟩, l2.1.trans h2.1, h2.2.trans l2.2⟩
  have okS : ∀ {B}, insert c S ⊆ B → ∀ {w}, GrowthOk G B lo hi w → GrowthOk G S lo hi w := fun hB w hw => oneSidedNest_ok (sS.trans hB) hw
  have go : ∀ {B Kn y}, insert c S ⊆ B → (y = p ∨ y = q) → GrowthPlan G B Kn c y {c, y} fun w => w s(c, y) := fun {B Kn y} hB hy => by
    rcases hy with rfl | rfl
    exacts [oneSidedNest_cross ⟨hcp, hB mc, hB (sS hp)⟩, oneSidedNest_cross ⟨hcq, hB mc, hB (sS hq)⟩]
  have hom : ∀ {B Kn y}, insert c S ⊆ B → (y = p ∨ y = q) → GrowthPlan G B Kn y c {c, y} fun w => w s(c, y) := fun {B Kn y} hB hy => by
    have : BranchLink G B y c := by
      rcases hy with rfl | rfl
      exacts [⟨hcp.symm, hB (sS hp), hB mc⟩, ⟨hcq.symm, hB (sS hq), hB mc⟩]
    have := oneSidedNest_cross (Kn := Kn) this
    rwa [Finset.pair_comm, Sym2.eq_swap] at this
  have cv : ∀ {y v}, v ∈ insert c S → v ∈ ({c, y} : Finset V) ∨ v ∈ S := fun hv => (Finset.mem_insert.1 hv).imp (fun h => by simp [h]) id
  -- the numbers
  let Y' : (Sym2 V → ℝ) → ℝ := fun w => Y w + oneSidedMixAdd o κ p q c w
  let F' : (Sym2 V → ℝ) → ℝ := fun w => min (2 * Y' w - (A + o / 100) / 5000 - 21 / 1000000 * o) (2 * Y w - A / 5000 + 2 * fullCutsBand * o)
  have near : ∀ {w}, OneSidedMixLinks o (w s(c, p)) (w s(c, q)) → w s(c, p) + L ≤ 2 * o - 23 / 1000000 * o → w s(c, p) + (2 * Y w - A / 5000 + L) ≤ F' w := fun {w} hw hx => by
    obtain ⟨b1, b2, b3, b4, -⟩ := oneSidedMix_add (κ := κ) hw o0
    refine le_min ?_ ?_
    · simp only [Y']; linarith
    · unfold fullCutsBand; linarith
  have far : ∀ {w}, OneSidedMixLinks o (w s(c, p)) (w s(c, q)) → 2 * o - 23 / 1000000 * o < w s(c, p) + L → w s(c, q) + (2 * Y w - A / 5000 - g) ≤ F' w := fun {w} hw hx => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := oneSidedMix_add (κ := κ) hw o0
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    refine le_min ?_ (by linarith)
    have a2 := oneSidedMix_band a2
    have a4 := oneSidedMix_band a4
    simp only [Y']
    rcases b5 with e | e | e <;> rw [e]
    · by_cases big : 12 / 1000000 * o ≤ w s(c, p) - o + max 0 κ
      · linarith
      · have : 3 / 100000 * (L - max 0 κ / 2) ≤ g := by linarith
        linarith
    · linarith
    · linarith
  have trip : ∀ {w}, OneSidedMixLinks o (w s(c, p)) (w s(c, q)) → w s(c, p) + w s(c, q) + (2 * Y w - A / 5000 - g) ≤ 2 * Y' w - (A + o / 100) / 5000 + 100001 / 100000 * o := fun {w} hw => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := oneSidedMix_add (κ := κ) hw o0
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    have a2 := oneSidedMix_band a2
    have a4 := oneSidedMix_band a4
    simp only [Y']
    rcases b5 with e | e | e <;> rw [e] <;> linarith
  -- the walks
  have walk1 : ∀ B, insert c S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) c p (insert c S) F' := fun B hB => by
    have PB := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.run B (sS.trans hB)).loop.mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    have PW := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.run B (sS.trans hB)).back.mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    refine growth_look (hB mc) fun ν => ?_
    by_cases hx : ν s(c, p) + L ≤ 2 * o - 23 / 1000000 * o
    · refine oneSidedNest_then (go hB (Or.inl rfl)) (PB _ fun _ h => h.1) (fun v => cv) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_left c p)] at hx
      exact near (bd hB hw.1) hx
    · refine oneSidedNest_then (go hB (Or.inr rfl)) (PW _ fun _ h => h.1) (fun v => cv) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_left c p)] at hx
      rw [threeRow_thru]
      exact far (bd hB hw.1) (not_le.1 hx)
  have walk2 : ∀ B, insert c S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p c (insert c S) F' := fun B hB => by
    have PB := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.run B (sS.trans hB)).loop.mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    have PW := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.run B (sS.trans hB)).thru.mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    refine growth_look (hB (sS hp)) fun ν => ?_
    by_cases hx : ν s(c, p) + L ≤ 2 * o - 23 / 1000000 * o
    · refine oneSidedNest_then (PB _ fun _ h => h.1) (hom hB (Or.inl rfl)) (fun v hv => (cv hv).symm) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_right c p)] at hx
      linarith [near (bd hB hw.1) hx]
    · refine oneSidedNest_then (PW _ fun _ h => h.1) (hom hB (Or.inr rfl)) (fun v hv => (cv hv).symm) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_right c p)] at hx
      rw [threeRow_thru]
      linarith [far (bd hB hw.1) (not_le.1 hx)]
  -- the round trips, for any plans of the part
  have loop1 : ∀ {B} {F₀ : (Sym2 V → ℝ) → ℝ}, insert c S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S F₀ → GrowthPlan G B (GrowthOk G B lo hi) c c (insert c S) fun w => w s(c, p) + w s(c, q) + F₀ w := fun {B F₀} hB Q => by
    have r1 := oneSidedNest_then (U := insert c S) Q (hom hB (Or.inl rfl)) (fun v hv => (cv hv).symm) fun w _ => le_rfl
    exact oneSidedNest_then (go hB (Or.inr rfl)) r1 (fun v hv => Or.inr hv) fun w hw => by linarith
  have loop2 : ∀ {B} {F₀ : (Sym2 V → ℝ) → ℝ}, insert c S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S F₀ → GrowthPlan G B (GrowthOk G B lo hi) p p (insert c S) fun w => w s(c, p) + w s(c, q) + F₀ w := fun {B F₀} hB Q => by
    have r1 := oneSidedNest_then (U := insert c S) Q (hom hB (Or.inr rfl)) (fun v hv => (cv hv).symm) fun w _ => le_rfl
    exact oneSidedNest_then r1 (go hB (Or.inl rfl)) (fun v hv => Or.inl hv) fun w hw => by linarith
  have round : ∀ w, GrowthOk G (insert c S) lo hi w → ∀ μ, ClosedUse G (insert c S) c p μ → Even (closedDeg (insert c S) μ c) → ClosedJoin (insert c S) c p μ →
      w s(c, p) + w s(c, q) + F w ≤ oneSidedMixRatio * closedCost (insert c S) μ w := fun w hw μ U E J => by
    obtain ⟨m, n, i, j, d1, -, d3, d4, d5, d6, US, d7, d8⟩ := oneSidedMix_fan_use hp hq hc hne ho U
    obtain ⟨d8, d9⟩ := d8 J
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := bd subset_rfl hw
    have a2 := oneSidedMix_band a2
    have a4 := oneSidedMix_band a4
    have ok := okS subset_rfl hw
    have L1 := P.low.walk w ok μ US
    have L2 := P.low.round w ok μ US
    have L3 := P.split w ok μ US
    have L4 := P.walk w ok
    rw [d4] at L1 L2 L3
    rw [d1] at E
    rw [d6]
    rw [← Nat.not_even_iff_odd] at L1
    rw [eβ] at *
    by_cases hn : n = 0
    · subst hn
      have hm : 2 ≤ m := by rw [Nat.even_iff] at E; omega
      have := oneSidedNest_pass hm (by linarith : 0 ≤ w s(c, p))
      have := L2 (by simp only [Nat.even_iff] at *; omega) (d7 rfl)
      push_cast at *; linarith
    · by_cases hi : Even i
      · have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        by_cases hm : m = 0
        · have := L2 hi (d9 hm)
          subst hm
          push_cast at *; linarith
        · have h1 : 2 ≤ m := by simp only [Nat.even_iff] at *; omega
          have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
          have := L3 hi
          push_cast at *; linarith
      · have h1 : 1 ≤ m := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
        have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
        have := L1 hi
        push_cast at *; linarith
  have hκ : -o ≤ κ := by linarith
  have low := oneSidedMix_fan_off P.low hκ hc hne ho o0 fun w hw => bd subset_rfl hw
  refine ⟨A + o / 100, Ah + o / 100, 100001 / 100000 * o, 21 / 1000000 * o, o, -(9 / 5 * o), Y', fun w => Yh w + oneSidedMixAdd o κ p q c w, F', fun w => w s(c, p) + w s(c, q) + F w, fun w => w s(c, p) + w s(c, q) + F w,
    ⟨by linarith, by linarith, by linarith, o0.le, by linarith, by linarith, le_rfl⟩, fun B hB => ?_, oneSidedMix_fan_off P.off hκ hc hne ho o0 fun w hw => bd subset_rfl hw, fun w hw => ?_, low, by linarith [P.posAh], fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
    walk1, walk2, fun w hw => ?_, fun w hw μ U E => ?_, fun B hB => loop1 hB (P.back B (sS.trans hB)), fun B hB => loop2 hB (P.thru B (sS.trans hB)), round, round⟩
  · have r := P.run B (sS.trans hB)
    have a0 := r.posA
    refine ⟨mc, sS hp, by linarith, by unfold threeW; linarith, by linarith, (walk1 B hB).mono (fun _ h => h) subset_rfl fun w _ => ?_, (walk2 B hB).mono (fun _ h => h) subset_rfl fun w _ => ?_,
      (loop1 hB r.back).mono (fun _ h => h) subset_rfl fun w hw => ?_, (loop2 hB r.thru).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
    · rw [threeRow_thru]; exact min_le_left _ _
    · rw [threeRow_thru]; exact min_le_left _ _
    · rw [threeRow_thru]; exact trip (bd hB hw)
    · rw [threeRow_thru]; exact trip (bd hB hw)
  · have := (oneSidedMix_add (κ := κ) (bd subset_rfl hw) o0).2.2.2.1
    have := P.two w (okS subset_rfl hw)
    simp only [Y']; linarith
  · have := (oneSidedMix_add (κ := κ) (bd subset_rfl hw) o0).2.2.2.1
    have := P.cap w (okS subset_rfl hw)
    linarith
  · have := P.gap w (okS subset_rfl hw)
    simp only [Y']; linarith
  · have := (oneSidedMix_add (κ := κ) (bd subset_rfl hw) o0).2.2.2.1
    have := P.one w (okS subset_rfl hw)
    rw [eβ] at *
    simp only [Y']; linarith
  · have := (oneSidedMix_add (κ := κ) (bd subset_rfl hw) o0).2.2.2.1
    have := P.one w (okS subset_rfl hw)
    refine (min_le_left _ _).trans ?_
    rw [eβ] at *
    simp only [Y']; linarith
  · -- two closed tours: at least the bound of the part alone
    obtain ⟨m, n, i, j, d1, -, d3, d4, d5, d6, US, d7, -⟩ := oneSidedMix_fan_use hp hq hc hne ho U
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := bd subset_rfl hw
    have ok := okS subset_rfl hw
    have L1 := P.low.walk w ok μ US
    have L2 := P.low.round w ok μ US
    have L3 := P.low.split w ok μ US
    have L4 := P.one w ok
    rw [d4] at L1 L2 L3
    rw [d1] at E
    rw [d6]
    rw [← Nat.not_even_iff_odd] at L1
    have x0 : 0 ≤ (m : ℝ) * w s(c, p) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have key : Yh w ≤ closedCost S μ w + (m * w s(c, p) + n * w s(c, q)) := by
      by_cases hn : n = 0
      · subst hn
        have := L2 (by simp only [Nat.even_iff] at *; omega) (d7 rfl)
        push_cast at *; linarith
      · by_cases hi : Even i
        · have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
          have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
          have := L3 hi
          push_cast at *; linarith
        · have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
          have := L1 hi
          push_cast at *; linarith
    have := mul_le_mul_of_nonneg_left key (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    have b : 2 * fullCutsBand * o ≤ 2 * o + 2 / 10000000000 * o := oneSidedMix_band le_rfl
    exact (min_le_right _ _).trans (by linarith)

/-- **A single link.** -/
theorem oneSidedMix_link (hab : G.Adj c h) (o0 : 0 < o) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 2 * fullCutsBand * o) : OneSidedMixBlock G lo hi o {c, h} c h (6 / 100000 * o) := by
  have ne := hab.ne
  have mc : c ∈ ({c, h} : Finset V) := by simp
  have mh : h ∈ ({c, h} : Finset V) := by simp
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have bd : ∀ {B}, {c, h} ⊆ B → ∀ {w}, GrowthOk G B lo hi w → o ≤ w s(c, h) ∧ w s(c, h) ≤ 2 * o + 2 / 10000000000 * o := fun hB w hw => by
    have := hw c h ⟨hab, hB mc, hB mh⟩
    exact ⟨h1.trans this.1, oneSidedMix_band (this.2.trans h2)⟩
  have num : ∀ {w : Sym2 V → ℝ}, o ≤ w s(c, h) → o ≤ min (w s(c, h)) (9 / 5 * o) ∧ min (w s(c, h)) (9 / 5 * o) ≤ w s(c, h) ∧ min (w s(c, h)) (9 / 5 * o) ≤ 9 / 5 * o ∧ (min (w s(c, h)) (9 / 5 * o) = w s(c, h) ∨ min (w s(c, h)) (9 / 5 * o) = 9 / 5 * o) := fun hw =>
    ⟨le_min hw (by linarith), min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have go : ∀ {B Kn}, {c, h} ⊆ B → GrowthPlan G B Kn c h {c, h} fun w => w s(c, h) := fun hB => oneSidedNest_cross ⟨hab, hB mc, hB mh⟩
  have hom : ∀ {B Kn}, {c, h} ⊆ B → GrowthPlan G B Kn h c {c, h} fun w => w s(c, h) := fun {B Kn} hB => by
    have := oneSidedNest_cross (Kn := Kn) (⟨hab.symm, hB mh, hB mc⟩ : BranchLink G B h c)
    rwa [Finset.pair_comm, Sym2.eq_swap] at this
  have cost : ∀ {w μ}, GrowthOk G {c, h} lo hi w → ClosedUse G {c, h} c h μ → closedCost {c, h} μ w = closedDeg {c, h} μ c * w s(c, h) := fun {w μ} hw U => by
    have z1 := oneSidedNest_loop U mc
    have z2 := oneSidedNest_loop U mh
    unfold closedCost closedDeg
    rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z1, z2, Sym2.eq_swap (a := h) (b := c)]
    push_cast; ring
  have joined : ∀ {μ}, ClosedUse G {c, h} c h μ → ClosedJoin {c, h} c h μ → closedDeg {c, h} μ c ≠ 0 := fun {μ} U J h0 => by
    have := J {c} (by simp) (fun x hx y hy _ => by
      rw [Finset.mem_singleton] at hx; subst hx
      exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (f := fun y => μ s(x, y)) (fun _ _ => Nat.zero_le _) hy)) (Finset.mem_singleton_self c)
    exact ne (Finset.mem_singleton.1 this).symm
  have off : ClosedPart G lo hi {c, h} c h (fun w => min (w s(c, h)) (9 / 5 * o)) (fun w => min (w s(c, h)) (9 / 5 * o) + o) fun w => min (w s(c, h)) (9 / 5 * o) + -(9 / 5 * o) := by
    refine ⟨mc, mh, fun w hw μ U O => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩ <;> obtain ⟨a1, a2⟩ := bd subset_rfl hw <;> obtain ⟨b1, b2, b3, -⟩ := num a1 <;> rw [cost hw U]
    · have := oneSidedNest_pass O.pos (by linarith : 0 ≤ w s(c, h))
      push_cast at *; linarith
    · have := joined U J
      have := oneSidedNest_pass (by rw [Nat.even_iff] at E; omega : 2 ≤ closedDeg {c, h} μ c) (by linarith : 0 ≤ w s(c, h))
      push_cast at *; linarith
    · have : 0 ≤ (closedDeg {c, h} μ c : ℝ) * w s(c, h) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
  have trip : ∀ w, GrowthOk G {c, h} lo hi w → ∀ μ, ClosedUse G {c, h} c h μ → Even (closedDeg {c, h} μ c) → ClosedJoin {c, h} c h μ → 2 * w s(c, h) ≤ oneSidedMixRatio * closedCost {c, h} μ w := fun w hw μ U E J => by
    obtain ⟨a1, a2⟩ := bd subset_rfl hw
    have := joined U J
    have := oneSidedNest_pass (by rw [Nat.even_iff] at E; omega : 2 ≤ closedDeg {c, h} μ c) (by linarith : 0 ≤ w s(c, h))
    rw [cost hw U, eβ]
    push_cast at *; linarith
  have loop1 : ∀ B, {c, h} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) c c {c, h} fun w => 2 * w s(c, h) := fun B hB => oneSidedNest_then (go hB) (hom hB) (fun v hv => Or.inl hv) fun w _ => by linarith
  have loop2 : ∀ B, {c, h} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) h h {c, h} fun w => 2 * w s(c, h) := fun B hB => oneSidedNest_then (hom hB) (go hB) (fun v hv => Or.inl hv) fun w _ => by linarith
  refine ⟨o / 100, o / 100, 1 / 2 * o, 1 / 2 * o, o, -(9 / 5 * o), fun w => min (w s(c, h)) (9 / 5 * o), fun w => min (w s(c, h)) (9 / 5 * o), fun w => w s(c, h), fun w => 2 * w s(c, h), fun w => 2 * w s(c, h),
    ⟨by linarith, by linarith, by linarith, o0.le, by linarith, by linarith, le_rfl⟩, fun B hB => ⟨mc, mh, by linarith, by unfold threeW; linarith, by linarith, (go hB).mono (fun _ h => h) subset_rfl fun w hw => ?_,
      (hom hB).mono (fun _ h => h) subset_rfl fun w hw => ?_, (loop1 B hB).mono (fun _ h => h) subset_rfl fun w hw => ?_, (loop2 B hB).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩, off, fun w hw => ?_, off, by linarith, fun w hw => ?_, fun w _ => le_rfl, fun w hw => ?_,
    fun B hB => go hB, fun B hB => hom hB, fun w hw => ?_, fun w hw μ U E => ?_, loop1, loop2, trip, trip⟩
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [threeRow_thru]; rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [threeRow_thru]; rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [eβ]; linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [eβ]; rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    have : 0 ≤ (closedDeg {c, h} μ c : ℝ) * w s(c, h) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [cost hw U, eβ]; linarith

/-- **One more link in front of a chain of blocks.** -/
theorem OneSidedMixBlock.hang (P : OneSidedMixBlock G lo hi o T h b r) (hc : c ∉ T) (hch : G.Adj c h) (ho : ∀ y ∈ T, G.Adj c y → y = h) (o0 : 0 < o) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 2 * fullCutsBand * o) :
    OneSidedMixBlock G lo hi o (insert c T) c b (6 / 100000 * o + r) := by
  have := (oneSidedMix_link hch o0 h1 h2).series P (fun v hv hvT => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    exacts [absurd hvT hc, Finset.mem_singleton.1 hv]) fun x hx y hy hxy => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [Or.inr (ho y hy hxy), Or.inl (Finset.mem_singleton.1 hx)]
  rwa [show ({c, h} : Finset V) ∪ T = insert c T by
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hv => hv.elim (fun hv => hv.imp id fun e : v = h => e ▸ P.mem.1) Or.inr, fun hv => hv.imp Or.inl id⟩] at this

end Fan

/-! ## Runs of open cuts -/

section Gain

variable {o L g κ : ℝ}

/-- **Every part gains nearly its share** `2/10^5 o` (compare `RowLengthsInv.gain`). -/
theorem OneSidedMixInv.gain (h0 : 0 < o) (h : OneSidedMixInv o L g κ) : (2 / 100000 - 63 / 100000000000) * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, -, -⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  by_cases c : L ≤ (1 - 2 / 100000) * o <;> linarith

/-- **A part that does not fit gains more** (compare `RowLengthsInv.gain_odd`). -/
theorem OneSidedMixInv.gain_odd (h0 : 0 < o) (h : OneSidedMixInv o L g κ) (hn : ¬ (L + g ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ)) :
    (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * (L / 2 + 13 / 10 * o) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, c, -⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  by_cases hk : 3 / 10 * o ≤ κ
  · have hL : 23 / 20 * o < L + g := by by_contra u; exact hn ⟨not_lt.1 u, hk⟩
    by_cases d : L ≤ 113 / 100 * o <;> linarith
  · have hk := not_le.1 hk
    by_cases d : L ≤ 9 / 10 * o <;> linarith

/-- **A part without a gap for closed tours gains in proportion to what is missing.** -/
theorem OneSidedMixInv.gain_gap (h0 : 0 < o) (h : OneSidedMixInv o L g κ) : 17 / 1000000 * o + 15 / 1000000 * max 0 (-κ) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  have r := h.gain h0
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  rcases max_choice 0 (-κ) with e | e <;> rw [e]
  · linarith
  · by_cases u : L ≤ 3 / 5 * o <;> linarith

end Gain

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} {o t H' : ℝ} {k : ℕ → MissKind}

/-- **The numbers of a run of open cuts, for any number of parts.**  As `rowLengths_box`, but the parts have the weaker numbers `OneSidedMixInv`, there are two offline bounds, and something of every gain, `N o / (9 · 10^8)`, is left over. -/
theorem oneSidedMix_numbers (K : ThreeLayout G lo hi (M + 1) S p q (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o))
    (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) (Q : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (Ah i) (L i) (g i) (κ i) o (Yh i))
    (mid : ∀ j < M, OneSidedMixInv o (L (j + 1)) (g (j + 1)) (κ (j + 1))) (ends : ∀ i, (i = 0 ∨ i = M + 1) → L i = 0 ∧ g i = 0 ∧ κ i = 0) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    ∃ L' g' κ' Y' Yh', FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) A o) L' g' κ' (9 / 5 * o) Y' ∧
      FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) Ah o) L' g' κ' (9 / 5 * o) Yh' ∧
      (0 ≤ L' ∧ 2 / 100000 * L' + (M * o + o) / 900000000 ≤ g' ∧ 3 / 100000 * (L' - max 0 κ' / 2) + 6 / 100000 * o + (M * o + o) / 900000000 ≤ g') ∧
      (∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Y' w ≤ Yh' w + ∑ i ∈ Finset.range (M + 1 + 1), (Y i w - Yh i w) ∧ Yh' w ≤ ∑ i ∈ Finset.range (M + 1 + 1), Yh i w + 26 / 10 * (M * o + o)) ∧
      (0 ≤ κ' ∨ Yh' = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Yh) := by
  have h0 : 0 < o := K.frame.pos 0 K.frame.some
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have Mo : 0 ≤ M * o := by positivity
  have up : 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; linarith
  have eN : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o + o) := by unfold fullCutsBand; push_cast; ring
  have eN' : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
  obtain ⟨z1, z2, z3⟩ := ends 0 (Or.inl rfl)
  obtain ⟨z4, z5, z6⟩ := ends (M + 1) (Or.inr rfl)
  have e0 := rowLengths_gain_zero h0
  set Γ : ℝ := ∑ j ∈ Finset.range M, rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range M, max 0 (-κ (j + 1)) with hD
  set E : ℝ := ∑ j ∈ Finset.range M, rowLengthsLoss (M + 1) o L g κ (j + 1) with hE
  have s1 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) := by
    rw [Finset.sum_range_succ', z1, z2]; linarith
  have s2 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) := by
    rw [Finset.sum_range_succ, z4, z5]; linarith
  have s3 : ∑ j ∈ Finset.range (M + 1 + 1), max 0 (-κ j) = D := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', z3, z6]; simp [hD]
  have s4 : ∑ j ∈ Finset.range (M + 1 + 1), rowLengthsLoss (M + 1) o L g κ j = E := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [hE, rowLengthsLoss, RowLengthsOdd]
  -- what the parts between the ends gain together
  have f1 : (2 / 100000 - 63 / 100000000000) * (M * o) + 1 / 1000000 * E ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * rowLengthsLoss (M + 1) o L g κ (j + 1)) fun j hj => by
      have J := mid j (Finset.mem_range.1 hj)
      show _ ≤ rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1))
      unfold rowLengthsLoss
      split_ifs with u
      · exact J.gain_odd h0 u.2
      · rw [mul_zero, add_zero]; exact J.gain h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have f2 : 17 / 1000000 * (M * o) + 15 / 1000000 * D ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => 17 / 1000000 * o + 15 / 1000000 * max 0 (-κ (j + 1))) fun j hj => (mid j (Finset.mem_range.1 hj)).gain_gap h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have E0 : 0 ≤ E := Finset.sum_nonneg fun j hj => by
    have := (mid j (Finset.mem_range.1 hj)).1
    unfold rowLengthsLoss; split_ifs <;> linarith
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have cuts : ∀ w, ∑ j ∈ Finset.range (M + 1), missCut G p q (9 / 5 * o) (fun _ => o) j w ≤ 2 * (M * o + o) := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ (2 * o) fun j _ => (min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hn
  -- the least-link bound; `b o` is what the full cuts save on a round trip
  have light : ∀ b : ℝ, 0 ≤ b → b ≤ ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) → 0 ≤ (1 + 1 / 4000000000) * (M * o + o) - b * o →
      2 / 100000 * ((1 + 1 / 4000000000) * (M * o + o) - b * o) + (M * o + o) / 900000000 ≤ 1 / 2 * o + Γ → False := fun b b0 hb l0 key => by
    have hb' := mul_le_mul_of_nonneg_right hb h0.le
    have b1 := mul_nonneg b0 h0.le
    have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
      rowLengths_light (g' := 1 / 2 * o + Γ) (κ' := max (-(9 / 5 * o)) (M * o + o - D - 4 * o)) (L' := (1 + 1 / 4000000000) * (M * o + o) - b * o) K P up (by linarith) s1 s2 l0
        (by rw [eN, eN']; linarith) (le_max_left _ _) ((max_choice _ _).imp id fun e => by rw [e, s3, eN'])
    refine hn ⟨_, _, _, _, _, N P, N Q, ⟨l0, key, ?_⟩, fun w _ => ⟨?_, ?_⟩, Or.inr rfl⟩
    · linarith [le_max_right (-(9 / 5 * o)) (M * o + o - D - 4 * o), le_max_right 0 (max (-(9 / 5 * o)) (M * o + o - D - 4 * o))]
    · unfold missLow; rw [Finset.sum_sub_distrib]; linarith
    · unfold missLow; linarith [cuts w]
  by_cases hM : M < 1000
  · have : (M : ℝ) * o ≤ 1000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hM.le) h0.le
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  have big : 1000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hM) h0.le
  by_cases hs : ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) ≤ ((M + 1 : ℕ) : ℝ) / 8000
  swap
  · have e : ((M + 1 : ℕ) : ℝ) / 8000 * o = (M * o + o) / 8000 := by rw [← eN']; ring
    exact light _ (by positivity) (not_le.1 hs).le (by rw [e]; linarith) (by rw [e]; linarith)
  by_cases hl : E ≤ (M * o + o) / 400
  swap
  · have hl := not_le.1 hl
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  -- a long run with few full cuts, in which few parts do not fit
  have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
    rowLengths_long (g' := 149 / 10000 * (M * o + o) - 6 / 25 * o) (κ' := 4875 / 10000 * (M * o + o) - 4 * o) (L' := (1 + 1 / 4000000000) * (M * o + o) + (M * o + o) / 200)
      K P up ne hs (by rw [s4, eN']; exact hl) z3.ge z6.ge (by linarith) (le_of_eq (by rw [← eN']; ring)) (by linarith) (by rw [eN, eN']; linarith) (by linarith) (le_of_eq (by rw [← eN']; ring))
  have κ0 : 0 ≤ 4875 / 10000 * (M * o + o) - 4 * o := by linarith
  refine hn ⟨_, _, _, _, _, N P, N Q, ⟨by linarith, by linarith, by rw [max_eq_right κ0]; linarith⟩, fun w hw => ⟨?_, ?_⟩, Or.inl κ0⟩
  · refine rowLengths_shift (a := fun i => Y i w - Yh i w) fun i _ => ?_
    simp only [rowLengthsLow]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have u0 : ∀ i, 0 ≤ portKap (M + 1) o i ∧ portKap (M + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
    have a := rowLengths_shift (G := G) (p := p) (q := q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := w) (X := rowLengthsLow (M + 1) o L g κ Yh) (C := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i)
      (D := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i) (X' := Yh) (C' := fun i w => Yh i w + portKap (M + 1) o i) (D' := fun i w => Yh i w + portKap (M + 1) o i) (a := fun _ => 0) (N := M + 1) fun i _ => by
        classical
        have : (0 : ℝ) ≤ if RowLengthsOdd (M + 1) o L g κ i then 13 / 10 * o else 0 := by split_ifs <;> linarith
        simp only [rowLengthsLow]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have b := fullCuts_walk_le (κ := portKap (M + 1) o) (fullCuts_row_run K Q subset_rfl) up (fun i _ => (u0 i).1) hw
    have sumκ : ∑ i ∈ Finset.range (M + 1 + 1), portKap (M + 1) o i ≤ 3 / 10 * (M * o + o) := by
      rw [Finset.sum_range_succ', show portKap (M + 1) o 0 = 0 by simp [portKap], add_zero]
      have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun i => portKap (M + 1) o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
      rw [Finset.card_range, nsmul_eq_mul] at this
      push_cast at this; linarith
    have c := cuts w
    rw [Finset.sum_const_zero, add_zero] at a
    rw [eN'] at b
    unfold portTour missLow at *
    linarith

omit [DecidableEq V] in
/-- The layout read from the other end. -/
theorem oneSidedMix_rev (X : ThreeLayout G lo hi N S p q (fun _ => o) (fun _ => o) (fun _ => t) k H') :
    ThreeLayout G lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j)) (fun _ => o) (fun _ => o) (fun _ => t) (fun j => (k (N - 1 - j)).rev) H' := by
  have F := X.frame
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨⟨F.some, by simpa using F.last.symm, by simpa using F.first.symm, fun i hi => F.pos _ (e hi).2.2, fun i hi => miss_cut_rev hi (F.cut _ (e hi).2.2), fun i hi x y hx hy hxy => ?_, fun i hi j hj hij => F.apart _ (by omega) _ (by omega) (by omega),
    fun i j hij hj x hx y hy hxy => ?_, fun _ _ => ⟨le_rfl, le_rfl⟩, fun i hi => F.cap _ (e hi).2.2⟩, fun i hi => X.up _ (e hi).2.2, fun i hi => threeOpen_rev (X.kind _ (e hi).2.2), fun i hi x y hx hy hxy => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := e hi
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]
    exact F.low _ e3 y x hy.symm hx.symm hxy.symm
  · obtain ⟨h1, h2, h3⟩ := F.only (N - j) (N - i) (by omega) (by omega) y hy x hx hxy.symm
    exact ⟨by omega, h3.symm, h2.symm⟩
  · obtain ⟨e1, e2, e3⟩ := e hi
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]
    exact X.high _ e3 y x hy.symm hx.symm hxy.symm

/-- **The round trip through a run**, against all closed offline tours. -/
theorem oneSidedMix_run_loop (K : ThreeLayout G lo hi N S p q (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k H') (hκ : ∀ i ≤ N, -o ≤ κ i)
    (P : ∀ i ≤ N, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    ∃ T : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) T) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ → T w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have F' := K.frame
  have o0 : 0 < o := F'.pos 0 F'.some
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have up : 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; linarith
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).off.memp, (P i hi).off.memq⟩
  refine ⟨fun w => ∑ j ∈ Finset.range (N + 1), F j w + ∑ j ∈ Finset.range N, oneSidedMixCut G p q H' o j w, fun B hB => ?_, fun w hw μ U E J => ?_⟩
  · refine oneSidedMix_circle (fullCuts_row_run K (fun i hi => (P i hi).full o0.le (hκ i hi)) hB) (fun i hi {a a'} h => ?_) up
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(P i hi).thru B ((growth_sub hi S).trans hB), (P i hi).back B ((growth_sub hi S).trans hB)]
  · have C := closed_row F' (X := Yh) (C := fun i w => Yh i w + max 0 (κ i)) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) fun i hi =>
      ⟨(P i hi).low.memp, (P i hi).low.memq, (P i hi).low.walk, (P i hi).low.round, fun w hw μ U E => by
        rw [div_le_iff₀' (by linarith)]
        linarith [(P i hi).split w hw μ U E]⟩
    refine (oneSidedMix_against (X := Yh) (C := fun i w => Yh i w + max 0 (κ i)) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (W := fun i => F i w) F' hm hw (fun i hi x y hx hy hxy => ?_) β1 β2 fun i hi => ?_).trans
      (mul_le_mul_of_nonneg_left (C.round w hw μ U E J) (by linarith))
    · have := (hw x y ⟨hxy, growth_sub hi.le S (by rcases hx with rfl | rfl; exacts [(hm i hi.le).1, (hm i hi.le).2]), growth_sub hi S (by rcases hy with rfl | rfl; exacts [(hm _ hi).1, (hm _ hi).2])⟩).2
      have := K.high i hi x y hx hy hxy
      beta_reduce at this; linarith
    · have a := (P i hi).walk w (port_row_sub hi hw)
      have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ i))
      refine ⟨a, by rw [mul_add]; linarith, ?_⟩
      rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith

/-- **A run of open cuts between two nodes is a block**, for any number of parts between them, each of any depth. -/
theorem oneSidedMix_run (K : ThreeLayout G lo hi (M + 1) S p q (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o)) (M1 : 1 ≤ M)
    (P : ∀ i, 0 < i → i < M + 1 → OneSidedMixGood G lo hi (S i) (p i) (q i) o) (e0 : S 0 = {p 0}) (eN : S (M + 1) = {p (M + 1)}) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have X := K.frame
  have o0 : 0 < o := X.pos 0 X.some
  have Mo : 0 ≤ M * o := by positivity
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ M + 1 → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R' ∧ ((i = 0 ∨ i = M + 1) → L = 0 ∧ g = 0 ∧ κ = 0) := fun i => by
    have z : OneSidedMixInv o 0 0 0 := ⟨le_rfl, by norm_num, by norm_num, by linarith⟩
    by_cases h1 : i = 0
    · subst h1
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.first, e0]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h2 : i = M + 1
    · subst h2
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h3 : i ≤ M + 1
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i (by omega) (by omega)
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q, fun h => by omega⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h => absurd h h3⟩
  choose A Ah L g κ Y Yh F R R' W using all
  have PY := fun i (hi : i ≤ M + 1) => (W i hi).2.1.full o0.le (W i hi).1.2.2.2
  have PH := fun i (hi : i ≤ M + 1) => (W i hi).2.1.fullh o0.le (W i hi).1.2.2.2
  obtain ⟨L', g', κ', Y', Yh', FY, FH, ⟨n1, n2, n3⟩, cmp, alt⟩ := oneSidedMix_numbers K PY PH (fun j hj => (W (j + 1) (by omega)).1) (fun i hi => (W i (by omega)).2.2 hi) ne
  have k1 := FY.gap
  have m0 := le_max_left 0 κ'
  have m1 := le_max_right 0 κ'
  have hsum : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * Y' w - fullCutsAll (M + 1) A o / 5000 ≤ 2 * Yh' w - fullCutsAll (M + 1) Ah o / 5000 ∧
      2 * Y' w - (fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000)) / 5000 ≤ oneSidedMixRatio * Yh' w := fun w hw => by
    obtain ⟨c1, c2⟩ := cmp w hw
    have ok : ∀ i ∈ Finset.range (M + 1 + 1), GrowthOk G (S i) lo hi w := fun i hi => port_row_sub (by have := Finset.mem_range.1 hi; omega) hw
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.gap w (ok i hi)
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.one w (ok i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at s1 s2 c1
    have e : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
    unfold fullCutsAll
    rw [eβ, e] at *
    constructor <;> linarith
  obtain ⟨T, t1, t2⟩ := oneSidedMix_run_loop K (fun i hi => (W i hi).1.2.2.2) fun i hi => (W i hi).2.1
  obtain ⟨T', t3, t4⟩ := oneSidedMix_run_loop (oneSidedMix_rev K) (κ := fun i => κ (M + 1 - i)) (fun i _ => (W (M + 1 - i) (Nat.sub_le _ _)).1.2.2.2) fun i _ => (W (M + 1 - i) (Nat.sub_le _ _)).2.1.flip
  simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← X.first, ← X.last] at t3 t4
  refine ⟨fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000), fullCutsAll (M + 1) Ah o + 5000 * ((M * o + o) / 1000000000), L' + (M * o + o) / 1000000000, g' - (M * o + o) / 1000000000, max 0 κ', κ', Y', Yh',
    fun w => 2 * Y' w - fullCutsAll (M + 1) A o / 5000 - g', T, T', ⟨by linarith, by linarith, by linarith, m0, m1, ?_, k1⟩, fun B hB => ?_, FY.off, fun w hw => ?_, FH.off, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => (hsum w hw).2,
    fun B hB => ?_, fun B hB => ?_, fun w hw => ?_, fun w hw μ U E => ?_, t1, t3, t2, fun w hw μ U E J => t4 w hw μ (oneSidedNest_use_swap U) ((oneSidedNest_ports U FY.off.memp FY.off.memq).1 E) (oneSidedNest_join_swap J FY.off.memp)⟩
  · rcases max_choice 0 κ' with e | e <;> rw [e] <;> linarith
  · have r := FY.run B hB
    have := r.posA
    refine ⟨r.memp, r.memq, by linarith, by unfold threeW; linarith, by linarith, r.thru.mono (fun _ h => h) subset_rfl fun w _ => ?_, r.back.mono (fun _ h => h) subset_rfl fun w _ => ?_, r.loop.mono (fun _ h => h) subset_rfl fun w _ => ?_,
      r.pool.mono (fun _ h => h) subset_rfl fun w _ => ?_⟩
    · rw [threeRow_thru, threeRow_thru]; linarith
    · rw [threeRow_thru, threeRow_thru]; linarith
    · linarith
    · linarith
  · linarith [FY.two w hw]
  · linarith [(FH.run _ subset_rfl).posA]
  · linarith [FH.two w hw]
  · linarith [(hsum w hw).1]
  · exact (FY.run B hB).thru.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]
  · exact (FY.run B hB).back.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]
  · linarith [(hsum w hw).2]
  · -- two closed tours, one from each end
    have key : Yh' w - o ≤ closedCost (growthNodes (M + 1) S) μ w := by
      rcases alt with a | a
      · linarith [FH.off.split w hw μ U E]
      · refine le_trans ?_ ((closed_row X fun i hi => (PH i hi).off).split w hw μ U E)
        rw [a]
        refine oneSidedMix_split_ge X (fun i hi => ⟨(PH i hi).off.memp, (PH i hi).off.memq⟩) hw (by omega) fun i hi => ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(PH i hi).gap]⟩
    have := mul_le_mul_of_nonneg_left key (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    have := (hsum w hw).2
    rw [eβ] at *
    linarith

end Run

/-! ## Rows with inner cuts of all six kinds -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N i : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {κ : MissKind}

/-- **The layout of a row with inner cuts of all six kinds.**  `MissFrame` with one lower end `o` for all cuts, upper ends up to `2 (1 + 10^-10) o`, and two ports at every inner part.  The first and the last cut have a single port on one side.
`MissFrame` asks that the numbers `H i` of the parts are at most `o` and that `9/5 o ≤ H'`: this is the growth.
Several open cuts (full, three links, pair) may stand side by side, in runs of any length.  A run begins after a node with links to both ports of the next part, that is, after an `out` cut or at the first end of the row (`before`), and it ends before such
a node, that is, before an `into` cut or at the last end (`after`). -/
structure OneSidedMixLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q H (fun _ => o) k H'
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  before : ∀ i, i + 2 < N → ThreeOpen (k (i + 1)) → ThreeOpen (k i) ∨ k i = .out
  after : ∀ i, 0 < i → i + 1 < N → ThreeOpen (k i) → ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into

/-- All links of the cut `j` lead to the node `h` of the next part, and both ports of part `j` are linked to it. -/
def OneSidedMixHub (G : SimpleGraph V) (p q : ℕ → V) (j : ℕ) (h : V) : Prop :=
  (h = p (j + 1) ∨ h = q (j + 1)) ∧ (∀ x, (x = p j ∨ x = q j) → G.Adj x h) ∧ ∀ x y, (x = p j ∨ x = q j) → (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj x y → y = h

omit [DecidableEq V] in
theorem oneSidedMix_hub (hc : MissCut G p q i κ) (h : κ = .into ∨ ThreeOpen κ ∧ p (i + 1) = q (i + 1)) : ∃ h, OneSidedMixHub G p q i h := by
  have same : p (i + 1) = q (i + 1) → ∀ {b b'}, GrowthPair p q (i + 1) b b' → b = b' := fun e {b b'} h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e, e.symm]
  rcases h with rfl | ⟨rfl | rfl | rfl, e⟩
  · obtain ⟨b, b', h1, h2⟩ := hc
    exact ⟨b, h1.left, fun x hx => (h2 x hx).1, fun x y hx hy hxy => (miss_port h1 hy).resolve_right fun e => (h2 x hx).2 (e ▸ hxy)⟩
  · exact ⟨_, Or.inl rfl, fun x hx => hc x _ hx (Or.inl rfl), fun x y _ hy _ => hy.elim id fun h => h.trans e.symm⟩
  · obtain ⟨a, a', b, b', -, h2, h3, -, h5, -⟩ := hc
    exact absurd (same e h2 ▸ h3) h5
  · obtain ⟨a, a', b, b', -, h2, -, -, h5, h6⟩ := hc
    exact absurd (same e h2 ▸ h5) h6

omit [DecidableEq V] in
/-- An `out` cut and a single link start at a door `c`. -/
theorem oneSidedMix_door (hc : MissCut G p q i κ) (h : κ = .out ∨ κ = .one) :
    ∃ c c', GrowthPair p q i c c' ∧ (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) ∧ (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) ∧ (κ = .out → ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) := by
  rcases h with rfl | rfl
  · obtain ⟨c, c', h1, h2⟩ := hc
    exact ⟨c, c', h1, ⟨_, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩, fun y hy => (h2 y hy).2, fun _ y hy => (h2 y hy).1⟩
  · obtain ⟨c, c', b, b', h1, h2, h3, -, h5, h6⟩ := hc
    exact ⟨c, c', h1, ⟨b, h2.left, h3⟩, fun y hy => by rcases miss_port h2 hy with rfl | rfl <;> assumption, fun h => by cases h⟩

omit [DecidableEq V] in
/-- An open or `out` cut after a part with one port leads to both ports. -/
theorem oneSidedMix_first (hc : MissCut G p q i κ) (e : p i = q i) (h : ThreeOpen κ ∨ κ = .out) : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj (p i) y := by
  have same : ∀ {b b'}, GrowthPair p q i b b' → b = p i ∧ b' = p i := fun {b b'} h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨rfl, e.symm⟩, ⟨e.symm, rfl⟩]
  rcases h with (rfl | rfl | rfl) | rfl
  · exact fun y hy => hc _ y (Or.inl rfl) hy
  · obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := hc
    obtain ⟨rfl, rfl⟩ := same h1
    exact fun y hy => by rcases miss_port h2 hy with rfl | rfl <;> assumption
  · obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := hc
    obtain ⟨rfl, rfl⟩ := same h1
    exact fun y hy => by rcases miss_port h2 hy with rfl | rfl <;> assumption
  · obtain ⟨c, c', h1, h2⟩ := hc
    obtain ⟨rfl, rfl⟩ := same h1
    exact fun y hy => (h2 y hy).1

omit [DecidableEq V] in
theorem oneSidedMix_cut_congr {p' q' : ℕ → V} {m : ℕ} (h : MissCut G p q i κ) (e1 : p' m = p i) (e2 : q' m = q i) (e3 : p' (m + 1) = p (i + 1)) (e4 : q' (m + 1) = q (i + 1)) : MissCut G p' q' m κ := by
  cases κ <;> simp only [MissCut, GrowthPair, e1, e2, e3, e4] at h ⊢ <;> exact h

/-- `a`, then `f i, …, f (i + D)`, then `b`. -/
def oneSidedMixIns {α : Type} (a b : α) (D i : ℕ) (f : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => if n ≤ D then f (i + n) else b

theorem oneSidedMix_ins_mid {α : Type} {a b : α} {D i n : ℕ} {f : ℕ → α} (h : n ≤ D) : oneSidedMixIns a b D i f (n + 1) = f (i + n) := ite_eq_left h

theorem oneSidedMix_ins_last {α : Type} {a b : α} {D i : ℕ} {f : ℕ → α} : oneSidedMixIns a b D i f (D + 1 + 1) = b := ite_eq_right (by omega)

/-- The kinds of the cuts of a run: full at both ends. -/
def oneSidedMixKinds (D i : ℕ) (k : ℕ → MissKind) : ℕ → MissKind
  | 0 => .full
  | n + 1 => if n < D then k (i + n) else .full

/-- **A run of open cuts inside a row, from a node `c` before it to the node `h` after it.** -/
theorem OneSidedMixLayout.run (X : OneSidedMixLayout G lo hi N S p q H o k H') (P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) {D : ℕ} {c h : V} (i0 : 0 < i) (hj : i + D < N) (op : ∀ n < D, ThreeOpen (k (i + n))) (hub : OneSidedMixHub G p q (i + D) h)
    (hc : ∀ l, i ≤ l → l ≤ N → c ∉ S l) (h1 : ∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) (h2 : ∀ l, i ≤ l → l ≤ N → ∀ y ∈ S l, G.Adj c y → y = p i ∨ y = q i) :
    OneSidedMixBlock G lo hi o (growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D i S)) c h (6 / 100000 * o) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have port : ∀ {l x}, l ≤ N → (x = p l ∨ x = q l) → x ∈ S l := fun hl hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hl).mem.1, (P _ hl).mem.2]
  have hS : h ∈ S (i + D + 1) := port hj hub.1
  have one : ∀ {x a b : V}, (x = a ∨ x = a) → x = a := fun h => h.elim id id
  have apart : ∀ {l m v}, l ≤ N → m ≤ N → v ∈ S l → v ∈ S m → l = m := fun hl hm h1 h2 => by
    by_contra hne
    exact Finset.disjoint_left.1 (F.apart _ hl _ hm hne) h1 h2
  -- the three sorts of indices
  have idx : ∀ m, m ≤ D + 1 + 1 → m = 0 ∨ (∃ n, n ≤ D ∧ m = n + 1) ∨ m = D + 1 + 1 := fun m hm => by
    rcases m with _ | n
    · exact Or.inl rfl
    · by_cases hn : n ≤ D
      · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have cut : ∀ m, m < D + 1 + 1 → m = 0 ∨ (∃ n, n < D ∧ m = n + 1) ∨ m = D + 1 := fun m hm => by
    rcases m with _ | n
    · exact Or.inl rfl
    · by_cases hn : n < D
      · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have m0 : ∀ {α : Type} {a b : α} {f : ℕ → α}, oneSidedMixIns a b D i f (0 + 1) = f i := fun {α a b f} => oneSidedMix_ins_mid (Nat.zero_le D)
  have z0 : ∀ {α : Type} {a b : α} {f : ℕ → α}, oneSidedMixIns a b D i f 0 = a := rfl
  have mm : ∀ {α : Type} {a b : α} {f : ℕ → α} {n : ℕ}, n < D → oneSidedMixIns a b D i f (n + 1 + 1) = f (i + n + 1) := fun hn => oneSidedMix_ins_mid (by omega)
  -- what holds for the links of every cut
  have links : ∀ m < D + 1 + 1, ∀ x y, (x = oneSidedMixIns c h D i p m ∨ x = oneSidedMixIns c h D i q m) → (y = oneSidedMixIns c h D i p (m + 1) ∨ y = oneSidedMixIns c h D i q (m + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := by
    intro m hm x y hx hy hxy
    rcases cut m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · rw [m0, m0] at hy
      obtain rfl : x = c := hx.elim id id
      exact (h1 y hy).2
    · rw [oneSidedMix_ins_mid hn.le, oneSidedMix_ins_mid hn.le] at hx
      rw [mm hn, mm hn] at hy
      exact ⟨F.low _ (by omega) x y hx hy hxy, X.high _ (by omega) x y hx hy hxy⟩
    · rw [oneSidedMix_ins_mid le_rfl, oneSidedMix_ins_mid le_rfl] at hx
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
      obtain rfl : y = h := hy.elim id id
      exact ⟨F.low _ hj x y hx hub.1 hxy, X.high _ hj x y hx hub.1 hxy⟩
  have dis : ∀ a b, a < b → b ≤ D + 1 + 1 → Disjoint (oneSidedMixIns {c} {h} D i S a) (oneSidedMixIns {c} {h} D i S b) := fun a b hab hb => by
    rcases idx b hb with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [oneSidedMix_ins_mid hn]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · exact Finset.disjoint_singleton_left.2 (hc _ (by omega) (by omega))
      · rw [oneSidedMix_ins_mid hn']; exact F.apart _ (by omega) _ (by omega) (by omega)
      · omega
    · rw [oneSidedMix_ins_last]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · exact Finset.disjoint_singleton.2 fun e => hc _ (by omega) hj (e ▸ hS)
      · rw [oneSidedMix_ins_mid hn']
        exact Finset.disjoint_singleton_right.2 fun hh => by have := apart (by omega) (by omega) hh hS; omega
      · omega
  have K : ThreeLayout G lo hi (D + 1 + 1) (oneSidedMixIns {c} {h} D i S) (oneSidedMixIns c h D i p) (oneSidedMixIns c h D i q) (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) (oneSidedMixKinds D i k) (9 / 5 * o) := by
    refine ⟨⟨Nat.succ_pos _, rfl, by rw [oneSidedMix_ins_last, oneSidedMix_ins_last], fun _ _ => o0, fun m hm => ?_, fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).1, fun a ha b hb hab => ?_, fun a b hab hb x hx y hy hxy => ?_, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩,
      fun _ _ => by unfold fullCutsBand; constructor <;> linarith, fun m hm => ?_, fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).2⟩
    · rcases cut m hm with rfl | ⟨n, hn, rfl⟩ | rfl
      · intro x y hx hy
        rw [m0, m0] at hy
        obtain rfl : x = c := hx.elim id id
        exact (h1 y hy).1
      · rw [show oneSidedMixKinds D i k (n + 1) = k (i + n) from ite_eq_left hn]
        exact oneSidedMix_cut_congr (F.cut (i + n) (by omega)) (oneSidedMix_ins_mid hn.le) (oneSidedMix_ins_mid hn.le) (mm hn) (mm hn)
      · rw [show oneSidedMixKinds D i k (D + 1) = .full from ite_eq_right (lt_irrefl D)]
        intro x y hx hy
        rw [oneSidedMix_ins_mid le_rfl, oneSidedMix_ins_mid le_rfl] at hx
        rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
        obtain rfl : y = h := hy.elim id id
        exact hub.2.1 x hx
    · rcases Nat.lt_or_gt_of_ne hab with u | u
      exacts [dis a b u hb, (dis b a u ha).symm]
    · rcases idx b hb with rfl | ⟨n, hn, rfl⟩ | rfl
      · omega
      · rw [oneSidedMix_ins_mid hn] at hy
        rw [oneSidedMix_ins_mid hn, oneSidedMix_ins_mid hn]
        rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
        · obtain rfl : x = c := Finset.mem_singleton.1 hx
          have hy' := h2 _ (by omega) (by omega) y hy hxy
          have := apart (by omega) (by omega) hy (port (by omega : i ≤ N) hy')
          obtain rfl : n = 0 := by omega
          exact ⟨rfl, Or.inl rfl, hy'⟩
        · rw [oneSidedMix_ins_mid hn'] at hx
          rw [oneSidedMix_ins_mid hn', oneSidedMix_ins_mid hn']
          obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
          exact ⟨by omega, e1, e2⟩
        · omega
      · rw [oneSidedMix_ins_last] at hy
        rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
        obtain rfl : y = h := Finset.mem_singleton.1 hy
        rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
        · obtain rfl : x = c := Finset.mem_singleton.1 hx
          have hy' := h2 _ (by omega) hj y hS hxy
          have := apart (by omega) (by omega) hS (port (by omega : i ≤ N) hy')
          omega
        · rw [oneSidedMix_ins_mid hn'] at hx
          rw [oneSidedMix_ins_mid hn', oneSidedMix_ins_mid hn']
          obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) hj x hx y hS hxy
          exact ⟨by omega, e1, Or.inl rfl⟩
        · omega
    · rcases cut m hm with rfl | ⟨n, hn, rfl⟩ | rfl
      · exact Or.inl rfl
      · rw [show oneSidedMixKinds D i k (n + 1) = k (i + n) from ite_eq_left hn]; exact op n hn
      · rw [show oneSidedMixKinds D i k (D + 1) = .full from ite_eq_right (lt_irrefl D)]; exact Or.inl rfl
  have inner : ∀ m, 0 < m → m < D + 1 + 1 → ∃ n, n ≤ D ∧ m = n + 1 := fun m a b => ⟨m - 1, by omega, by omega⟩
  have := oneSidedMix_run K (Nat.succ_pos D) (fun m a b => by
    obtain ⟨n, hn, rfl⟩ := inner m a b
    rw [oneSidedMix_ins_mid hn, oneSidedMix_ins_mid hn, oneSidedMix_ins_mid hn]; exact P _ (by omega)) rfl (by rw [oneSidedMix_ins_last, oneSidedMix_ins_last]) fun m a b => by
    obtain ⟨n, hn, rfl⟩ := inner m a b
    rw [oneSidedMix_ins_mid hn, oneSidedMix_ins_mid hn]; exact X.two _ (by omega) (by omega)
  rwa [oneSidedMix_ins_last] at this

/-- **A row with inner cuts of all six kinds is a part**, for any number of parts.  The numbers of the new part satisfy the same `OneSidedMixInv`, whatever the length is. -/
theorem OneSidedMixLayout.good (X : OneSidedMixLayout G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have cap : 9 / 5 * o ≤ H' := F.cap 0 F.some
  have hH : ∀ i ≤ N, H i ≤ o := fun i hi => by
    rcases Nat.lt_or_ge i N with h | h
    · exact (F.heavy i h).1
    · have := F.some
      have := (F.heavy (N - 1) (by omega)).2
      rwa [show N - 1 + 1 = i by omega] at this
  have P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o := fun i hi => (P₀ i hi).mono (hH i hi)
  have P' : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → OneSidedMixGood G lo hi (S i) a a' o := fun i hi a a' h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P i hi, (P i hi).flip]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset V, ∀ i v, v ∈ T i ↔ ∃ j, i ≤ j ∧ j ≤ N ∧ v ∈ S j := ⟨fun i => (Finset.Icc i N).biUnion S, fun i v => by simp [and_assoc]⟩
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hi).mem.1, (P _ hi).mem.2]
  have split : ∀ i < N, T i = S i ∪ T (i + 1) := fun i hi => by
    ext v
    rw [Finset.mem_union, hT, hT]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h
      exacts [Or.inl h3, Or.inr ⟨j, h, h2, h3⟩]
    · rintro (h | ⟨j, h1, h2, h3⟩)
      exacts [⟨i, le_rfl, hi.le, h⟩, ⟨j, by omega, h2, h3⟩]
  have last : T N = S N := by
    ext v; rw [hT]
    exact ⟨fun ⟨j, h1, h2, h3⟩ => by obtain rfl : j = N := by omega
                                     exact h3, fun h => ⟨N, le_rfl, le_rfl, h⟩⟩
  have disj : ∀ {i v}, i < N → v ∈ S i → v ∉ T (i + 1) := fun {i v} hi hv hn => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hn
    exact Finset.disjoint_left.1 (F.apart i hi.le j h2 (by omega)) hv h3
  have edge : ∀ {i x y}, x ∈ S i → y ∈ T (i + 1) → G.Adj x y → (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) := fun {i x y} hx hy hxy => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hy
    obtain ⟨rfl, h4, h5⟩ := F.only i j (by omega) h2 x hx y h3 hxy
    exact ⟨h4, h5⟩
  have bnd : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := fun hi hx hy h => ⟨F.low _ hi _ _ hx hy h, X.high _ hi _ _ hx hy h⟩
  -- from a port of part `i` to the end, if part `i` is not the beginning of open cuts
  let A : ℕ → Prop := fun i => (i + 1 < N → ¬ ThreeOpen (k i)) → ∀ b, (b = p i ∨ b = q i) → OneSidedMixBlock G lo hi o (T i) b (p N) 0
  -- from a node before part `i` to the end
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o)
  -- from a node with links to the next part to the end
  have cont : ∀ i < N, A (i + 1) → B (i + 1) → ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → (i + 2 < N → ThreeOpen (k (i + 1)) → ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) →
      OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) := by
    intro i hi hA hB c hc ⟨h, hh, hch⟩ nx
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    · refine ((hA (fun u v => all (nx (by omega) v)) h hh).hang cT hch (fun y hy hcy => ?_) o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2).mono (by linarith)
      by_contra hne
      refine all fun z hz => ?_
      have hy' := (edge cS hy hcy).2
      have : z = y ∨ z = h := by rcases hz with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hh with rfl | rfl <;> simp_all
      rcases this with rfl | rfl <;> assumption
  -- a piece in front of a door
  have door : ∀ i < N, ∀ {R : Finset V} {a c c'}, OneSidedMixBlock G lo hi o R a c 0 → S i ⊆ R → (∀ v ∈ R, v ∉ S i → v ∉ T i ∧ ∀ y ∈ T i, G.Adj v y → y = p i ∨ y = q i) → GrowthPair p q i c c' →
      (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) → OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) → OneSidedMixBlock G lo hi o (R ∪ T i) a (p N) (6 / 100000 * o) := by
    intro i hi R a c c' hR hs hout hcc no hc
    have cS := port hi.le hcc.left
    have sub : ∀ {y}, y ∈ T (i + 1) → y ∈ T i := fun hy => by rw [split i hi]; exact Finset.mem_union_right _ hy
    have := hR.series hc (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rw [zero_add] at this
      rwa [show R ∪ insert c (T (i + 1)) = R ∪ T i by
        ext v; rw [split i hi]; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          exacts [Or.inl h, Or.inl (hs cS), Or.inr (Or.inr h)]
        · rintro (h | h | h)
          exacts [Or.inl h, Or.inl (hs h), Or.inr (Or.inr h)]] at this
    · rcases Finset.mem_insert.1 hvT with h | h
      · exact h
      · by_cases hvS : v ∈ S i
        · exact absurd h (disj hi hvS)
        · exact absurd (sub h) (hout v hv hvS).1
    · rcases Finset.mem_insert.1 hy with h | h
      · exact Or.inr h
      · by_cases hxS : x ∈ S i
        · obtain ⟨e1, e2⟩ := edge hxS h hxy
          exact Or.inl ((miss_port hcc e1).resolve_right fun e => no y e2 (e ▸ hxy))
        · exact absurd h (disj hi (port hi.le ((hout x hx hxS).2 y (sub h) hxy)))
  -- where a run of open cuts ends
  have stop : ∀ d i, i + 1 + d = N → 0 < i → (ThreeOpen (k i) ∨ k i = .into) → ∃ D h, i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ OneSidedMixHub G p q (i + D) h ∧ (i + D + 1 < N → k (i + D) = .into) := by
    intro d
    induction d with
    | zero =>
      intro i hd _ hk
      have e : p (i + 1) = q (i + 1) := by rw [show i + 1 = N by omega]; exact F.last
      obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (hk.symm.imp id fun h => ⟨h, e⟩)
      exact ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun u => by omega⟩
    | succ d ih =>
      intro i hd i0 hk
      rcases hk with hk | hk
      · obtain ⟨D, h, a1, a2, a3, a4⟩ := ih (i + 1) (by omega) (by omega) (X.after i i0 (by omega) hk)
        have e : i + 1 + D = i + (D + 1) := by omega
        rw [e] at a1 a3 a4
        refine ⟨D + 1, h, a1, fun n hn => ?_, a3, a4⟩
        rcases n with _ | n
        · exact hk
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact a2 n (by omega)
      · obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (Or.inl hk)
        exact ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun _ => hk⟩
  -- after an `into` cut there is no run
  have next : ∀ i, i < N → (i + 1 < N → k i = .into) → i + 1 + 1 < N → ¬ ThreeOpen (k (i + 1)) := fun i hi hk u v => by
    have a := hk (by omega)
    rcases X.before i (by omega) v with (h | h | h) | h <;> rw [a] at h <;> cases h
  have main : ∀ d i, N ≤ i + d → i ≤ N → 0 < i → A i ∧ B i := by
    intro d
    induction d with
    | zero =>
      intro i hd hle _
      obtain rfl : i = N := by omega
      have e := F.last
      have one : ∀ {b}, (b = p i ∨ b = q i) → b = p i := fun h => h.elim id fun h => h.trans e.symm
      have PN : OneSidedMixBlock G lo hi o (T i) (p i) (p i) 0 := by
        have := (P i le_rfl).block le_rfl o0.le
        rw [← e] at this
        rwa [last]
      exact ⟨fun _ b hb => one hb ▸ PN, fun c hc h1 h2 => (PN.hang hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2).mono (by linarith)⟩
    | succ d ih =>
      intro i hd hle i0
      rcases Nat.lt_or_ge i N with hiN | hiN
      swap
      · exact ih i (by omega) hle i0
      obtain ⟨hA, hB⟩ := ih (i + 1) (by omega) (by omega) (by omega)
      have ne : ∀ {a a'}, GrowthPair p q i a a' → a ≠ a' := fun h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [X.two i i0 hiN, (X.two i i0 hiN).symm]
      have hsub : S i ⊆ T i := by rw [split i hiN]; exact Finset.subset_union_left
      have uni : ∀ {c}, insert c (S i) ∪ T i = insert c (T i) := fun {c} => by rw [Finset.insert_union, Finset.union_eq_right.2 hsub]
      have kinds : (k i = .out ∨ k i = .one) ∨ (ThreeOpen (k i) ∨ k i = .into) := by
        unfold ThreeOpen; cases k i <;> simp
      rcases kinds with hk | hk
      · -- the part has a door
        obtain ⟨c, c', hcc, hy, no, out⟩ := oneSidedMix_door (F.cut i hiN) hk
        have K := cont i hiN hA hB c hcc.left hy fun u v => out (by
          rcases X.before i u v with (h | h | h) | h
          · rw [h] at hk; simp at hk
          · rw [h] at hk; simp at hk
          · rw [h] at hk; simp at hk
          · exact h)
        refine ⟨fun _ b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedMixBlock G lo hi o (S i) b c 0 := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [((P' i hiN.le hcc).block le_rfl o0.le).close hspan o0, (P' i hiN.le (miss_swap hcc)).block le_rfl o0.le]
          have := door i hiN R subset_rfl (fun v h1 h2 => absurd h1 h2) hcc no K
          rw [Finset.union_eq_right.2 hsub] at this
          exact this.mono (by linarith)
        · have R := (P' i hiN.le hcc).fan (c := c₀) le_rfl (fun h => h0 (hsub h)) (ne hcc) (h1 _ hcc.left).1 (h1 _ hcc.right).1 (fun y hy h => miss_port hcc (h2 y (hsub hy) h)) o0 fun y hy => (h1 y (by
            rcases hy with rfl | rfl
            exacts [hcc.left, hcc.right])).2
          have := door i hiN R (Finset.subset_insert _ _) (fun v hv hn => by
            obtain rfl := (Finset.mem_insert.1 hv).resolve_right hn
            exact ⟨h0, h2⟩) hcc no K
          rwa [uni] at this
      · refine ⟨fun hn b hb => ?_, fun c h0 h1 h2 => ?_⟩
        · -- all links lead to one node of the next part
          obtain ⟨h, hh, all, onl⟩ : ∃ h, OneSidedMixHub G p q i h := by
            refine oneSidedMix_hub (F.cut i hiN) (hk.symm.imp id fun u => ⟨u, ?_⟩)
            have : i + 1 = N := by by_contra v; exact hn (by omega) u
            rw [this]; exact F.last
          have hhT : h ∈ T (i + 1) := (hT _ _).2 ⟨i + 1, le_rfl, hiN, port hiN hh⟩
          have hhS : h ∉ S i := fun h => disj hiN h hhT
          obtain ⟨b', hbb⟩ := oneSided_other hb
          have R := (P' i hiN.le hbb).fan (c := h) le_rfl hhS (ne hbb) (all _ hbb.left).symm (all _ hbb.right).symm (fun y hy hyh => miss_port hbb (edge hy hhT hyh.symm).1) o0 fun y hy => by
            have hy' : y = p i ∨ y = q i := by
              rcases hy with rfl | rfl
              exacts [hbb.left, hbb.right]
            rw [Sym2.eq_swap]; exact bnd hiN hy' hh (all y hy')
          have := R.flip.series (hA (next i hiN fun u => hk.resolve_left (hn u)) h hh) (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
          · rw [zero_add] at this
            rwa [show insert h (S i) ∪ T (i + 1) = T i by rw [split i hiN, Finset.insert_union, Finset.insert_eq_self.2 (Finset.mem_union_right _ hhT)]] at this
          · exact (Finset.mem_insert.1 hv).resolve_right fun u => disj hiN u hvT
          · rcases Finset.mem_insert.1 hx with u | u
            · exact Or.inl u
            · obtain ⟨e1, e2⟩ := edge u hy hxy
              exact Or.inr (onl x y e1 e2 hxy)
        · -- a run of open cuts, or a single part between two nodes
          obtain ⟨D, h, a1, a2, a3, a4⟩ := stop (N - (i + 1)) i (by omega) i0 hk
          have R := X.run P i0 a1 a2 a3 (fun l b1 b2 hl => h0 ((hT _ _).2 ⟨l, b1, b2, hl⟩)) h1 fun l b1 b2 y hy => h2 y ((hT _ _).2 ⟨l, b1, b2, hy⟩)
          have hhS : h ∈ S (i + D + 1) := port a1 a3.1
          have mem : ∀ v, v ∈ growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D i S) ↔ v = c ∨ (∃ n, n ≤ D ∧ v ∈ S (i + n)) ∨ v = h := fun v => by
            simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range]
            constructor
            · rintro ⟨m, hm, hv⟩
              rcases m with _ | n
              · exact Or.inl (Finset.mem_singleton.1 hv)
              · by_cases hn : n ≤ D
                · rw [oneSidedMix_ins_mid hn] at hv; exact Or.inr (Or.inl ⟨n, hn, hv⟩)
                · obtain rfl : n = D + 1 := by omega
                  rw [oneSidedMix_ins_last] at hv; exact Or.inr (Or.inr (Finset.mem_singleton.1 hv))
            · rintro (rfl | ⟨n, hn, hv⟩ | rfl)
              · exact ⟨0, by omega, Finset.mem_singleton_self v⟩
              · exact ⟨n + 1, by omega, by rwa [oneSidedMix_ins_mid hn]⟩
              · exact ⟨D + 1 + 1, by omega, by rw [oneSidedMix_ins_last]; exact Finset.mem_singleton_self v⟩
          have up : ∀ {v}, v ∈ T (i + D + 1) → v ∈ T i := fun hv => by
            obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv
            exact (hT _ _).2 ⟨l, by omega, b2, b3⟩
          have away : ∀ {n v}, n ≤ D → v ∈ S (i + n) → v ∉ T (i + D + 1) := fun {n v} hn hv hv' => by
            obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv'
            exact Finset.disjoint_left.1 (F.apart _ (by omega) l b2 (by omega)) hv b3
          have := R.series ((ih (i + D + 1) (by omega) a1 (by omega)).1 (next (i + D) a1 a4) h a3.1) (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
          · rw [add_zero] at this
            rwa [show growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D i S) ∪ T (i + D + 1) = insert c (T i) by
              ext v
              rw [Finset.mem_union, mem, Finset.mem_insert]
              constructor
              · rintro ((u | ⟨n, hn, u⟩ | rfl) | u)
                exacts [Or.inl u, Or.inr ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩), Or.inr ((hT _ _).2 ⟨_, by omega, a1, hhS⟩), Or.inr (up u)]
              · rintro (u | u)
                · exact Or.inl (Or.inl u)
                · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 u
                  by_cases hl : l ≤ i + D
                  · exact Or.inl (Or.inr (Or.inl ⟨l - i, by omega, by rwa [show i + (l - i) = l by omega]⟩))
                  · exact Or.inr ((hT _ _).2 ⟨l, by omega, b2, b3⟩)] at this
          · rcases (mem v).1 hv with rfl | ⟨n, hn, u⟩ | u
            exacts [absurd (up hvT) h0, absurd hvT (away hn u), u]
          · rcases (mem x).1 hx with rfl | ⟨n, hn, u⟩ | u
            · exact absurd hy (away (n := 0) (Nat.zero_le _) (port hle (h2 y (up hy) hxy)))
            · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hy
              obtain ⟨e, e1, e2⟩ := F.only (i + n) l (by omega) b2 x u y b3 hxy
              obtain rfl : n = D := by omega
              obtain rfl : l = i + n + 1 := by omega
              exact Or.inr (a3.2.2 x y e1 e2 hxy)
            · exact Or.inl u
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨hA, hB⟩ := main N 1 (by omega) (by omega) one_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have K := cont 0 N0 hA hB (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩ fun u v => oneSidedMix_first (F.cut 0 N0) e0 (X.before 0 u v)
  have P0 := (P 0 N0.le).block le_rfl o0.le
  rw [← e0] at P0
  have R := P0.series K (fun v hv hvT => (Finset.mem_insert.1 hvT).resolve_right (disj N0 hv)) fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hy with h | h
    exacts [Or.inr h, Or.inl (one (edge hx h hxy).1)]
  rw [show S 0 ∪ insert (p 0) (T (0 + 1)) = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, hT, growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (h | rfl | ⟨j, -, h2, h3⟩)
      exacts [⟨0, by omega, h⟩, ⟨0, by omega, P0.mem.1⟩, ⟨j, by omega, h3⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      exacts [Or.inl h2, Or.inr (Or.inr ⟨j, by omega, by omega, h2⟩)]] at R
  exact (R.mono (by linarith)).good cap

end Row

/-! ## Nested rows, and the strategy -/

section Nest

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {H : ℝ} {S : Finset V} {p q : V}

/-- **Rows with inner cuts of all six kinds, nested to any depth.**  A part is a single node, or a row (`OneSidedMixLayout`) of any number of parts; it may be read from its other end.  A single link is a row with one cut.  `H` is what a cut beside the part weighs
at least. -/
inductive OneSidedMixNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : OneSidedMixNest G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : OneSidedMixNest G lo hi S p q H) : OneSidedMixNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedMixLayout G lo hi N S p q H o k H') (h : ∀ i, i ≤ N → OneSidedMixNest G lo hi (S i) (p i) (q i) (H i)) :
      OneSidedMixNest G lo hi (growthNodes N S) (p 0) (p N) H'

/-- **Nested rows are parts, with one invariant** (`OneSidedMixInv`), whatever the kinds, the lengths and the depth are. -/
theorem OneSidedMixNest.good (hs : OneSidedMixSpan G lo hi) (h : OneSidedMixNest G lo hi S p q H) : OneSidedMixGood G lo hi S p q H := by
  induction h with
  | node v hH => exact oneSidedMix_node v hH
  | flip _ ih => exact ih.flip
  | row X _ ih => exact X.good hs ih

/-- **A plan for a part**, from one end to the other, with the ratio `oneSidedMixRatio`. -/
theorem OneSidedMixGood.plan (h : OneSidedMixGood G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q oneSidedMixRatio T := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', -, P⟩ := h
  obtain ⟨T, t1, t2⟩ := P.thru S subset_rfl
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw Q hQ => ((t2 w).2.2 hw).trans ((P.walk w hw).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [oneSidedMix_ratio.1])))⟩
  by_cases hpq : p = q
  · subst hpq
    exact (le_add_of_nonneg_right (le_max_left 0 κ)).trans (closed_round_le P.low hw hQ)
  · exact closed_walk_le P.low hpq hw hQ

theorem OneSidedMixNest.mem (h : OneSidedMixNest G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  induction h with
  | node v => simp
  | flip _ ih => exact ih.symm
  | @row N S p q H o k H' X h ih => exact ⟨growth_sub (Nat.zero_le N) S (ih 0 (Nat.zero_le N)).1, growth_sub le_rfl S (ih N le_rfl).1⟩

omit [DecidableEq V] in
/-- The layout as one of `EstimatesOneSided`, with parts that cost nothing. -/
theorem OneSidedMixLayout.old {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedMixLayout G lo hi N S p q H o k H') :
    OneSidedLayout G lo hi N S p q (fun _ => 0) (fun _ => 0) H (fun _ => o) (fun _ => 2 * fullCutsBand * o) k H' := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  have b : 2 * o ≤ 2 * fullCutsBand * o ∧ 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; constructor <;> linarith
  exact ⟨X.frame, fun _ _ => ⟨by linarith, by linarith⟩, X.high, fun _ _ => Or.inl (by linarith), fun _ _ => Or.inl (by linarith)⟩

/-- A copy of nested rows inside another graph. -/
theorem OneSidedMixNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : OneSidedMixNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → OneSidedMixNest G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact OneSidedMixNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.before, X.after⟩
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

section Rule

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`, and every interval is `[ℓ, u]` with `u ≤ 201/100 ℓ`. -/
def OneSidedMixNested (K : Known) : Prop := OneSidedMixSpan K.G K.lo K.hi ∧ ∃ H, OneSidedMixNest K.G K.lo K.hi Finset.univ K.s K.t H

theorem oneSidedMix_global {K : Known} (h : OneSidedMixNested K) : ∃ T, ModesGlobal K oneSidedMixRatio T := by
  obtain ⟨hs, H, h⟩ := h
  obtain ⟨T, hT⟩ := (h.good hs).plan
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Rows with inner cuts of all six kinds, nested to any depth**: `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights, all lengths and all depths. -/
theorem oneSidedMix_nested (h : OneSidedMixNested I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (fullCuts_global_mono oneSidedMix_ratio.2.2 (oneSidedMix_global h))).trans (min_le_right _ _)

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/(1.5 · 10^11)`. -/
theorem oneSidedMix_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (OneSidedMixNested I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, h1, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h2.trans (h1.elim oneSidedMix_nested oneSidedNest_all)

end Rule

/-! ## The instances exist -/

/-- **A good box** beside cuts of weight `o`: nested rows of this file, all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`, and two ports. -/
def OneSidedMixBox (X : GrowthBox) (o : ℝ) : Prop :=
  @OneSidedMixNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **The kinds of the cuts** `0, …, M` in a row of `M` boxes.  Each inner cut may have any of the six kinds; the first and the last cut may be full, the first also `into`, the last also `out`.  An open inner cut stands after an open or an `out` cut
(`before`), and before an open or an `into` cut (`after`). -/
structure OneSidedMixPattern (M : ℕ) (κ : ℕ → MissKind) : Prop where
  kind : ∀ i ≤ M, κ i = .full ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (1 ≤ i ∧ i < M)
  before : ∀ i, i + 1 < M → ThreeOpen (κ (i + 1)) → ThreeOpen (κ i) ∨ κ i = .out
  after : ∀ i, 0 < i → i < M → ThreeOpen (κ i) → ThreeOpen (κ (i + 1)) ∨ κ (i + 1) = .into

/-- Every pattern of `EstimatesRowLengths` (all cuts open) is allowed. -/
theorem oneSidedMix_pattern_open {M : ℕ} {κ : ℕ → MissKind} (h : ThreePattern M κ) : OneSidedMixPattern M κ :=
  have o : ∀ i ≤ M, ThreeOpen (κ i) := fun i hi => (h i hi).elim Or.inl And.left
  ⟨fun i hi => (h i hi).imp id fun h => Or.inr (Or.inr h.2), fun i hi _ => Or.inl (o i (by omega)), fun i _ hi _ => Or.inl (o _ hi)⟩

/-- Every pattern of `EstimatesOneSidedNest` (all inner cuts one-sided) is allowed. -/
theorem oneSidedMix_pattern_sided {M : ℕ} {κ : ℕ → MissKind} (h : OneSidedNestPattern M κ) : OneSidedMixPattern M κ :=
  have o : ∀ i, 0 < i → i < M → ¬ ThreeOpen (κ i) := fun i i0 i1 hk => by
    rcases h i i1.le with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    all_goals rw [h] at hk; rcases hk with hk | hk | hk <;> cases hk
  ⟨h.old, fun i hi hk => absurd hk (o _ (Nat.succ_pos i) hi), fun i i0 i1 hk => absurd hk (o i i0 i1)⟩

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of good boxes is good**, for every pattern and every length, if the next cuts weigh at least `9/5` as much. -/
theorem oneSidedMix_box {o o' : ℝ} (h : ∀ j, OneSidedMixBox (X j) o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : OneSidedMixPattern M κ)
    (ho : 9 / 5 * o ≤ o') : OneSidedMixBox (missBox X o c κ) o' := by
  have co : ∀ e, o ≤ c e * o ∧ c e * o ≤ fullCutsBand * o := fun e => ⟨le_mul_of_one_le_left h0.le (hc e).1, mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨?_, fun u v huv => ?_, fun h => by cases h⟩
  swap
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v)
    rcases miss_adj_sub (show missAdj X κ u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (co s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X o c κ).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * o
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * o)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have parts : ∀ i ≤ M + 1, OneSidedMixNest G l u' (S i) (firstDoor X false i) (firstDoor X true i) o := fun i hi => by
    rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
    · have e : S 0 = {Sum.inl false} := by
        ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
      rw [e]; exact .node _ h0.le
    · have e : S (M + 1) = {Sum.inl true} := by
        ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
      rw [e, firstLinks_door_last, firstLinks_door_last]; exact .node _ h0.le
    · let fj := (X j).fin
      let dj := (X j).dec
      let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
      have hz := (h j).1.copy f (G' := G) (lo' := l) (hi' := u') fun x _ y _ => by
        refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
        rcases miss_adj_sub (show missAdj X κ _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
        · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
          have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
          cases e1; cases e2; exact e3
        · have : growthPos (f x) = growthPos (f y) := rfl
          omega
      have e : S (j + 1) = Finset.univ.map f := by
        ext u
        simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
          · exact absurd hu (by simp [growthPos])
          · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
          · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
            exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; rfl
      rw [e, firstLinks_door_box, firstLinks_door_box]; exact hz
  have base := (firstLinks_box_layout h0 (H := fun _ => o) (fun _ _ => le_rfl) (fun i _ => hS i) (g := (growthRow X o).G) (l := (growthRow X o).lo) (u' := (growthRow X o).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  have K : OneSidedMixLayout G l u' (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ o' := by
    refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of hκ.kind (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
      fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => ho⟩,
      fun i hi x y hx hy _ => ?_, fun i i0 i1 e => ?_, fun i hi => hκ.before i (by omega), fun i i0 hi => hκ.after i i0 (by omega)⟩
    · rw [show l s(x, y) = c s(x, y) * o from mixedGlue_out _ _ (pos hi hx hy)]
      exact (co _).1
    · rw [show u' s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out _ _ (pos hi hx hy)]
      linarith [(co s(x, y)).2]
    · exact absurd (miss_door_inj (fun j => (h j).2.2) i0 (by omega) e) (by simp)
  have := OneSidedMixNest.row K parts
  rwa [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this

end Boxes

theorem OneSidedMixBox.flip {X : GrowthBox} {o : ℝ} (h : OneSidedMixBox X o) : OneSidedMixBox (oneSidedFlip X) o := by
  let _ : DecidableEq (oneSidedFlip X).V := X.dec
  let _ : Fintype (oneSidedFlip X).V := X.fin
  exact ⟨OneSidedMixNest.flip h.1, h.2.1, h.2.2.symm⟩

/-- A copy of a good box consists of nested rows. -/
theorem OneSidedMixBox.chain {X : GrowthBox} {o : ℝ} (h : OneSidedMixBox X o) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    OneSidedMixSpan G lo hi ∧ OneSidedMixNest G lo hi Finset.univ (e (X.port false)) (e (X.port true)) o := by
  let fX := X.fin
  let dX := X.dec
  refine ⟨fun a b hab => ?_, by simpa using h.1.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨a1, a2, a3⟩ := h.2.1 a b ((h1 a b).1 hab)
  rw [(h2 a b).1, (h2 a b).2]
  exact ⟨a1, a2, by linarith⟩

/-- A copy of a good box is an instance of this file. -/
theorem OneSidedMixBox.nested {X : GrowthBox} {o : ℝ} (h : OneSidedMixBox X o) {K : Known} (hK : FirstCopy X K) : OneSidedMixNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold OneSidedMixNested
  rw [h3, h4]
  obtain ⟨a, b⟩ := h.chain e h1 h2
  exact ⟨a, o, b⟩

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]` (compare `RowLengthsGood.known`). -/
theorem OneSidedMixBox.known {X : GrowthBox} {o : ℝ} (h : OneSidedMixBox X o) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) : ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact h.2.1 (e.symm a) (e.symm b) hE
  obtain ⟨hs, hN⟩ := h.chain e hG hl
  obtain ⟨T, hT⟩ := (hN.good hs).plan
  have hT := hT.tour fun _ => 0
  have hconn : G'.Connected := by
    have hr : ∀ v, G'.Reachable (e (X.port false)) v := fun v => by
      match hl' : T fun _ => 0, hT with
      | [], hT => simpa using hT.head
      | x :: l, hT =>
        obtain rfl : x = e (X.port false) := by simpa using hT.head
        exact EstimatesLower.reachable_of_chain l _ (hT.chain.imp fun _ _ h => h.1) v ((hT.mem v).2 (Finset.mem_univ v))
    have : Nonempty (Fin (Fintype.card X.V)) := ⟨e (X.port false)⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let K : Known :=
    { n := Fintype.card X.V
      G := G'
      connected := hconn
      lo := lo'
      hi := hi'
      lo_pos := fun E h => (hE E h).1
      lo_le_hi := fun E h => (hE E h).2.1
      s := e (X.port false)
      t := e (X.port true)
      s_ne_t := fun a => h.2.2 (e.injective a) }
  obtain ⟨a, b, h1, h2⟩ := h2
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty K.G.edgeSet := ⟨⟨_, h3⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  · have h4 := hi_le_vartheta_mul K h3
    rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
    exact le_of_mul_le_mul_right h4 (hE _ h3).1

/-! ### Trees of rows, and levels -/

/-- **Trees of rows with cuts of all six kinds.**  `OneSidedMixTree o' X`: the box `X` may stand beside cuts of weight `o'`.  A box is a row of any number `M` of boxes (`M = 0`: a single link), which may have different lengths, depths and weights; its cuts
have the weight `o` with `9/5 o ≤ o'`, and any `OneSidedMixPattern`.  Every link has a lower end of its own in `[o, (1 + 10^-10) o]`, and twice that as upper end.  A box may be read from its other end. -/
inductive OneSidedMixTree : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : OneSidedMixTree o X) : OneSidedMixTree o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, OneSidedMixTree o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : OneSidedMixPattern M κ)
      (ho : 9 / 5 * o ≤ o') : OneSidedMixTree o' (missBox X o c κ)

theorem OneSidedMixTree.good {o : ℝ} {X : GrowthBox} (h : OneSidedMixTree o X) : OneSidedMixBox X o := by
  induction h with
  | flip _ ih => exact ih.flip
  | row h0 _ hc hκ ho ih => exact oneSidedMix_box ih h0 hc hκ ho

/-- **Rows with inner cuts of all six kinds, nested to any depth, of any lengths, with growth at least `9/5`.**  The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem oneSidedMix_tree {o : ℝ} {X : GrowthBox} (h : OneSidedMixTree o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  exact ⟨h.good.known link, fun I hI => oneSidedMix_nested (h.good.nested hI)⟩

/-- **Every tree of `EstimatesRowLengths` is a tree of this file.** -/
theorem oneSidedMix_tree_open {o : ℝ} {X : GrowthBox} (h : RowLengthsTree o X) : OneSidedMixTree o X := by
  induction h with
  | row h0 _ hc hk ho ih => exact .row h0 ih hc (oneSidedMix_pattern_open hk) ho

/-- **The trees of `EstimatesOneSidedNest` with links in the narrow band**: `OneSidedNestTree` with `(1 + 10^-10) o` instead of `1001/1000 o`. -/
inductive OneSidedMixSided : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : OneSidedMixSided o X) : OneSidedMixSided o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, OneSidedMixSided o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : OneSidedNestPattern M κ)
      (ho : 9 / 5 * o ≤ o') : OneSidedMixSided o' (missBox X o c κ)

/-- They are trees of `EstimatesOneSidedNest` and trees of this file. -/
theorem oneSidedMix_tree_sided {o : ℝ} {X : GrowthBox} (h : OneSidedMixSided o X) : OneSidedNestTree o X ∧ OneSidedMixTree o X := by
  have b : fullCutsBand ≤ 1001 / 1000 := by unfold fullCutsBand; norm_num
  induction h with
  | flip _ ih => exact ⟨.flip ih.1, .flip ih.2⟩
  | row h0 _ hc hκ ho ih => exact ⟨.row h0 (fun j => (ih j).1) (fun e => ⟨(hc e).1, (hc e).2.trans b⟩) hκ ho, .row h0 (fun j => (ih j).2) hc (oneSidedMix_pattern_sided hκ) ho⟩

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of any number `M ≥ 1` of boxes of level `n`, which may differ, with cuts of weight `o n`; each row has its own length and its own pattern. -/
inductive OneSidedMixLevels (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : OneSidedMixLevels o 0 oneSidedBase
  | flip {n : ℕ} {X : GrowthBox} (h : OneSidedMixLevels o n X) : OneSidedMixLevels o n (oneSidedFlip X)
  | succ {n M : ℕ} (hM : 1 ≤ M) {X : Fin M → GrowthBox} (h : ∀ j, OneSidedMixLevels o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : OneSidedMixPattern M κ) :
      OneSidedMixLevels o (n + 1) (missBox X (o n) c κ)

section Levels

variable {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox}

theorem OneSidedMixLevels.tree (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : OneSidedMixLevels o n X) : OneSidedMixTree (o n) X := by
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) (oneSidedMix_pattern_open fun _ _ => Or.inl rfl) (by linarith)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (rowLengths_pos h0 h1 n) ih hc hκ (h1 n)

theorem oneSidedMix_card (h : OneSidedMixLevels o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  have h2 : Nat.card Bool = 2 := by simp
  induction h with
  | zero =>
    have := fin oneSidedBase
    have h := Nat.card_le_card_of_injective (β := oneSidedBase.V) (Sum.inl : Bool → GrowthSum _) Sum.inl_injective
    omega
  | flip _ ih => exact ih
  | @succ n M hM X h c hc k hk ih =>
    have := fin (missBox X (o n) c k)
    have := fin (X ⟨0, hM⟩)
    let f : Bool ⊕ (X ⟨0, hM⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hM⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c k).V) f hf
    rw [Nat.card_sum] at h
    have := ih ⟨0, hM⟩
    omega

/-- **Levels**: any depth, rows of any lengths, any growth `≥ 9/5`.  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` for all true weights. -/
theorem oneSidedMix_levels (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : OneSidedMixLevels o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := oneSidedMix_tree (h.tree h0 h1)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := oneSidedMix_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **All lengths and all patterns occur side by side, at every depth**: for any lengths `ℓ 0, …, ℓ (M - 1) ≥ 1`, any pattern `r j` in row `j` and any pattern `κ` of the cuts between the rows, there is a box of level `n + 2` with these rows as its boxes.  It is
solved, and its cuts have the kinds `κ`. -/
theorem oneSidedMix_exists (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (ℓ : Fin M → ℕ) (hℓ : ∀ j, 1 ≤ ℓ j) (r : Fin M → ℕ → MissKind) (hr : ∀ j, OneSidedMixPattern (ℓ j) (r j))
    {κ : ℕ → MissKind} (hκ : OneSidedMixPattern M κ) :
    ∃ Y : ∀ j, Fin (ℓ j) → GrowthBox, (∀ j i, OneSidedMixLevels o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) := by
  have ex : ∀ n, ∃ X, OneSidedMixLevels o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ le_rfl (X := fun _ : Fin 1 => X) (fun _ => hX) (c := fun _ => 1) (fun _ => rowLengths_one) (oneSidedMix_pattern_open (κ := fun _ => .full) fun _ _ => Or.inl rfl)⟩
  obtain ⟨X, hX⟩ := ex n
  have low : ∀ j, OneSidedMixLevels o (n + 1) (missBox (fun _ : Fin (ℓ j) => X) (o n) (fun _ => 1) (r j)) := fun j => .succ (hℓ j) (fun _ => hX) (fun _ => rowLengths_one) (hr j)
  exact ⟨fun _ _ => X, fun _ _ => hX, oneSidedMix_levels h0 h1 (.succ hM low (fun _ => rowLengths_one) hκ), fun i hi => miss_box_cut_of hκ.kind (fun j => ((low j).tree h0 h1).good.2.2) (fun _ _ => Iff.rfl) hi⟩

/-- Eight cuts, among them inner cuts of all six kinds: full, one, out, full, pair, three, into, full. -/
def oneSidedMixSix : ℕ → MissKind
  | 1 => .one
  | 2 => .out
  | 4 => .pair
  | 5 => .three
  | 6 => .into
  | _ => .full

theorem oneSidedMix_six_pattern : OneSidedMixPattern 7 oneSidedMixSix := by
  refine ⟨fun i hi => ?_, fun i hi hk => ?_, fun i i0 hi hk => ?_⟩
  · interval_cases i <;> simp [oneSidedMixSix]
  · unfold ThreeOpen at *
    have : i ≤ 5 := by omega
    interval_cases i <;> simp_all [oneSidedMixSix]
  · unfold ThreeOpen at *
    interval_cases i <;> simp_all [oneSidedMixSix]

/-- **Both sorts of cuts in one row, at every depth, in every row**: for every `n` there is a box of level `n + 2` with seven rows of seven boxes of level `n` in it; in each of these rows, and between them, the inner cuts are, in this order, a single link, `out`, full, a pair,
three links and `into`.  It is an instance with `ϑ = 2`, and it is solved. -/
theorem oneSidedMix_six (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) :
    ∃ Y : Fin 7 → Fin 7 → GrowthBox, (∀ j i, OneSidedMixLevels o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) oneSidedMixSix) (o (n + 1)) (fun _ => 1) oneSidedMixSix) ∧
      ∀ i ≤ 7, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) oneSidedMixSix) (o (n + 1)) (fun _ => 1) oneSidedMixSix).G (firstDoor _ false) (firstDoor _ true) i (oneSidedMixSix i) :=
  oneSidedMix_exists h0 h1 n (by norm_num) (fun _ => 7) (fun _ => by norm_num) (fun _ => oneSidedMixSix) (fun _ => oneSidedMix_six_pattern) oneSidedMix_six_pattern

end Levels

end MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedMix
