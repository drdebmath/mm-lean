module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAnyBlocks
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with ties at the last node before a heavy gap, a gain by one look

Hub task #7660 (continues `EstimatesFanAnyBlocks`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **items (1) and (2) are proved** for heavy gaps that are at most `C` times the rungs and long links next to them, with a constant that depends on `C` only, for `s` and `t` on the short side.
**Item (3)** (a long link that is short against the rung) **is open**; no family that forces `min(ϑ, 2)` was found.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `n` lies between the columns `n` and `n + 1` and has two side links, on the sides `false` (short) and `true` (long).

1. **The gain at any set of gaps** (`fanTies_gain`).  `s` lies to the left of `t`, on either side of the ladder, and `S` is any set of gaps between them.  Let `κ n` be at most the rung `n`, the long link `n - 1` (if there is one) and both side links of gap `n`.  One plan gains `(∑ κ) / 50` over `S`.  Nothing else is asked of
   the ladder: no light way, no light short side, nothing on the other rungs and links.  `fanTies_gain_back` is the same from right to left, with the rung `n + 1` and the long link `n + 1`.
2. **The class** `FanTies D` holds the ladders in which these gaps, and the gaps with light ways of `EstimatesFanAnyBlocks`, give at least `1/D` of the short side.  Ratio at most `min(ϑ, 2) - η` for `5/3 ≤ ϑ ≤ 2` and `η · 3 · 10³⁵ D² ≤ 1` (`fanTies_ratio`).
3. **Items (1) and (2)** (`fanTies_ratio_blocks`): `N + 1` blocks of any lengths with any rungs and long links inside, and `N ≥ 1` heavy gaps between them, each at most `C` times the rungs and long links next to it: ratio at most `min(ϑ, 2) - 1 / (2 · 10³⁶ C²)`, whatever `N`, the lengths, the rungs and the long links are.
4. **The instances of the brief** (`fanTies_example`): every long link in a block is the sum of the two rungs at its ends; then only the rungs next to the heavy gaps have to be compared with them.  One block and one heavy gap is `N = 1`.

For one gap and a light short side, parts of this were known (`fanThroughGates_dominant`, `fanTwoGates_gain`).

## Proof

Let `v` be the last long-side node before the gap, `r` its rung, `u` the other end of `r`, `l` its long link to the left neighbour `b`; let `g`, `g'` be the long and the short link of the gap.

*Which tours share nothing* (`fanTies_types`).  Two tours that share none of `r`, `l`, `g`, `g'` are of the types `A = (r, g)` and `B = (l twice, g')`, or `C = (l, g)` and `D = (r twice, g')`.

*The swap* (`fanTies_swap`, `fanTies_both`).  Cut both tours at `v` and swap the ends.  The sum of the two lower weights does not grow.  From `C` and `D` one gets a tour with `r`, `l`, `g'`, which shares a link with every tour, and one of type `A`: no look is needed.  From `A` and `B` one gets the same types again: this is
the tie, and there a look is needed.

*The look costs nothing* (`fanTies_first`).  At `b` the robot sees `l`, at `u` it sees `r`.  Its first visit of `b` or `u` comes before `v` and before the gap, and from there it can still follow every tour that keeps the part walked.  If `r` is cheap or `l` dear it prefers `A`, otherwise `B`.

*One gap* (`fanTies_state`, `fanTies_stage`).  Among the tours that go on from the part walked and keep all uses further left, the robot takes one of almost least lower weight plus a small price for the wrong type.  Against an offline tour `Z`, either a link at the gap pays, or the swap changes `Z` into a shorter `Z'`.

*Many gaps* (`FanTiesStep`, `fanTies_walk`, `fanTies_total`).  The robot makes its steps from left to right; for the account `Z` is changed from right to left, and each change keeps the uses further left.  So the gains add up over gaps that are two columns apart.  Any set of gaps is split by parity.

## Computation (evidence only, 14 CPU-seconds, not part of any proof)

One block of 1, 2 or 3 columns with `s` in it, short side contracted to one point, one heavy gap, `t` behind it; 7 patterns of rungs, 3 lengths of the gap.  The program computes, in floating point, the largest ratio of the best rule "one look at `r`, then a fixed walk" over all offline tours and all true weights in `[1, θ]` times the
lower ends.  This is an **upper bound** on the value of the game, not the value.  The largest numbers over all patterns: `1.293` for `θ = 5/3` and `1.452` for `θ = 2`; for the best fixed walk without a look `1.364` and `1.500`.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0`.  "At the gap" means: `n < K`, `s` in the columns up to `n` and not `v`, `t` behind the gap.

| source | Lean | status |
|---|---|---|
| (none) lists: a step before a walk, two walks joined, a node cut out or put in | `fanTies_cons`, `fanTies_append`, `fanTies_erase`, `fanTies_insert` | PROVED (hypotheses: the walks and the links used; for `fanTies_erase` the start is not `v` and `v` is joined to `y` only) |
| (none) cut and join at a gap | `fanTies_cross`, `fanTies_cut`, `fanTies_join` | PROVED (hypotheses: `RungsLadder`, `n < K`, one side link of the gap unused; ends on both sides of the gap) |
| (none) the types of tours; the swaps | `fanTies_types`, `fanTies_swap`, `fanTies_both` | PROVED (hypotheses: ladder data, at the gap, `n ≥ 1`; for the swaps the uses named in the statement) |
| (none) the look | `fanTies_first` | PROVED (hypotheses: `RungsLadder`, `n ≥ 1`, `n < K`, the walk starts left of the gap, not in `v`, and visits `b`) |
| (none) one gap | `fanTies_state`, `fanTies_stage`, `fanTies_step_node` | PROVED (hypotheses: ladder data, `θ ≥ 5/3`, at the gap, `0 < κ ≤` the lower ends of the links of `fanTiesLinks n`; for the first `n ≥ 1`) |
| (none) many steps | `fanTies_walk`, `fanTies_total` | PROVED (hypotheses: `FanTiesStep` at each gap of `S`, the columns of the steps apart; for the second ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, gains `≥ 0`, `q n ≤ n + 1` and each link of `F n` in `oppositeLinks K` with `x.2 ≤ n` and `q n ≤ x.2 + 1`) |
| (none) the gain, both directions | `fanTies_gain`, `fanTies_gain_back` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, the gaps of `S` lie between the ends and not next to a start on the long side, `FanTiesAt` or `FanTiesBack` at each of them) |
| (none) ratio for the class | `FanTies.plan`, `fanTies_ratio` | PROVED (hypotheses: `FanTies D`, `D ≥ 1`, `5/3 ≤ ϑ ≤ 2`, `η · 3 · 10³⁵ D² ≤ 1`; for the plan lower ends `> 0`) |
| (none) items (1), (2): blocks are in the class | `fanTies_blocks` | PROVED (hypotheses: ladder data, `FanTiesBlocks` with `N ≥ 1`, `C ≥ 1`, ends on the side `false`) |
| (none) items (1), (2): the ratio | `fanTies_ratio_blocks` | PROVED (hypotheses: `RungsLadder` on all nodes, `FanTiesBlocks` with `N ≥ 1`, `C ≥ 1`, `s` and `t` on the side `false`, `5/3 ≤ ϑ ≤ 2`) |
| (none) items (1), (2): the instances | `fanTies_example` | PROVED (hypotheses: at least two columns in each block, rungs, `μ`, `ε` `> 0`, `ε ≤ r j + r (j + 1)`, short links of a block together at most `1/400` of each heavy gap next to it, `μ b ≤ C` times the two rungs next to it, `C ≥ 1`, `5/3 ≤ θ ≤ 2`, `s ≠ t` on the short side) |
| (none) item (3): `l` short against `r`; or a family that forces `min(ϑ, 2)` | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Item (3)**: a long link `l` that is short against `r`.  Then `κ ≤ l` is small and the gain with it.  Several long-side nodes form one group with several parallel rungs; a tour of type `A` over one of them and a tour of type `D` over another share nothing, so one look at one rung is not enough.
* **Heavy gaps much longer than the rung or the long link next to them** (`C` large), unless the ways are light on both sides (`fanAnyBlocks_light`): the constant falls like `1 / C²`.  In particular gaps where one side is light and the other is neither light nor comparable.  For a block of one column the long link next to its
  rung is that of the next heavy gap, so heavy gaps on both sides of such a block have to be comparable too.
* **Conditions that depend on the direction**: `FanTiesAt` looks at the column before the gap, `FanTiesBack` at the column behind it, in the direction of the walk from `s` to `t`.  A gap that has only the condition of the other direction is not covered.  Gaps that do not lie between `s` and `t` give nothing here, except with light ways.
* **Blocks that are not light**: in `FanTiesBlocks` the short links of a block are together at most `1/400` of each heavy gap next to it.  In `FanTies D` the short side is at most `D` times the shorter side links, and between the ends it is light or at most `D` times what the gaps give; a larger short side is not covered.
* **Heavy gaps whose long link is shorter than the short one** in `FanTiesBlocks` (`fanTies_gain` allows them), and ladders whose short side changes.
* **Ends on the long side** in the class and in the results on the ratio; `fanTies_gain` allows them.
* `ϑ > 2` and `ϑ < 5/3`.  Randomised algorithms.  The constants are not optimised.
-/


namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTies
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesUnevenSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanThroughGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks

/-! ## Walks: put together, a node cut out, a node put in -/

section Lists

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {p q x y v b : V}

/-- One step before a walk. -/
theorem fanTies_cons {l : List V} (hxy : BranchLink G B x y) (h : LooksWay G B y q l) : LooksWay G B x q (x :: l) ∧ ∀ w : Sym2 V → ℝ, walkWeight w (x :: l) = w s(x, y) + walkWeight w l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases l with
  | nil => simp at h1
  | cons z t =>
    obtain rfl : z = y := by simpa using h1
    refine ⟨⟨rfl, by simpa using h2, List.isChain_cons_cons.2 ⟨hxy, h3⟩, fun u hu => ?_⟩, fun w => rfl⟩
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hxy.2.1, h4 u hu]

/-- Two walks with a link between them. -/
theorem fanTies_append (hxy : BranchLink G B x y) {M : List V} (hM : LooksWay G B y q M) : ∀ (L : List V) (p : V), LooksWay G B p x L →
    LooksWay G B p q (L ++ M) ∧ ∀ w : Sym2 V → ℝ, walkWeight w (L ++ M) = walkWeight w L + w s(x, y) + walkWeight w M
  | [], _, h => absurd h.head (by simp)
  | [z], p, h => by
    obtain rfl : z = p := by simpa using h.head
    obtain rfl : z = x := by simpa using h.last
    obtain ⟨h1, h2⟩ := fanTies_cons hxy hM
    exact ⟨h1, fun w => by rw [List.singleton_append, h2]; simp [walkWeight]⟩
  | z :: z' :: L, p, h => by
    obtain rfl : z = p := by simpa using h.head
    obtain ⟨-, h2⟩ := fanGate_cut (A := [z]) (x := z') (R := L) h
    obtain ⟨i1, i2⟩ := fanTies_append hxy hM (z' :: L) z' h2
    obtain ⟨j1, j2⟩ := fanTies_cons (List.isChain_cons_cons.1 h.chain).1 i1
    exact ⟨j1, fun w => by
      have e1 := j2 w
      have e2 : walkWeight w (z :: z' :: L) = w s(z, z') + walkWeight w (z' :: L) := rfl
      rw [e2]; rw [i2] at e1; exact e1.trans (by ring)⟩

variable [DecidableEq V]

/-- The uses of a link are read off an identity between weights. -/
theorem fanTies_use (E : Sym2 V) (l : List V) : (modesUse E l : ℝ) = walkWeight (fanTwoGatesMark E) l := (fanTwoGates_use E l).symm

/-- **A node is cut out of a walk**: `v` is joined to `y` only.  If the walk ends in `v`, the new one ends in `y`.  What was walked before `v` stays. -/
theorem fanTies_erase {q' : V} (hq : q = v ∧ q' = y ∨ q ≠ v ∧ q' = q) : ∀ (Q : List V) (p : V), LooksWay G B p q Q → p ≠ v → (∀ z, modesUse s(z, v) Q ≠ 0 → z = y) →
    ∃ Q₀, LooksWay G B p q' Q₀ ∧ (∀ x, x ∈ Q₀ ↔ x ∈ Q ∧ x ≠ v) ∧ (∃ k : ℕ, (∀ w : Sym2 V → ℝ, walkWeight w Q = walkWeight w Q₀ + k * w s(y, v)) ∧ (q = v → 1 ≤ k) ∧ (q ≠ v → v ∈ Q → 2 ≤ k)) ∧
      ∀ π, π <+: Q → v ∉ π → π <+: Q₀
  | [], _, h, _, _ => absurd h.head (by simp)
  | [z], p, h, hp, _ => by
    obtain rfl : z = p := by simpa using h.head
    obtain rfl : z = q := by simpa using h.last
    rcases hq with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd h1 hp
    · refine ⟨[_], h, fun x => ⟨fun hx => ⟨hx, fun h' => hp ((List.mem_singleton.1 hx).symm.trans h')⟩, fun hx => hx.1⟩, ⟨0, fun w => by simp, fun h => absurd h hp, fun _ h => absurd (List.mem_singleton.1 h).symm hp⟩, fun π h _ => h⟩
  | z :: z' :: t, p, h, hp, hu => by
    obtain rfl : z = p := by simpa using h.head
    have hl := (List.isChain_cons_cons.1 h.chain).1
    obtain ⟨-, h2⟩ := fanGate_cut (A := [z]) (x := z') (R := t) h
    have e0 : ∀ w : Sym2 V → ℝ, walkWeight w (z :: z' :: t) = w s(z, z') + walkWeight w (z' :: t) := fun _ => rfl
    have u0 : ∀ E, modesUse E (z :: z' :: t) = (if s(z, z') = E then 1 else 0) + modesUse E (z' :: t) := fun _ => rfl
    by_cases hz : z' = v
    · have hy : z = y := hu z (by rw [u0, hz, ite_eq_left rfl]; omega)
      cases t with
      | nil =>
        subst hz hy
        obtain rfl : z' = q := by simpa using h2.last
        obtain ⟨-, rfl⟩ : z' = z' ∧ q' = z := by rcases hq with h | h; exacts [h, absurd rfl h.1]
        refine ⟨[q'], ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact hl.2.1⟩, fun x => ?_, ⟨1, fun w => by simp [walkWeight], fun _ => le_rfl, fun h => absurd rfl h⟩, fun π h1 h3 => ?_⟩
        · constructor
          · intro hx; rw [List.mem_singleton.1 hx]; exact ⟨List.mem_cons_self, hp⟩
          · rintro ⟨hx, hx'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            tauto
        · match π, h1, h3 with
          | [], _, _ => exact List.nil_prefix
          | [s], h1, _ => rw [(List.cons_prefix_cons.1 h1).1]
          | s :: s' :: π', h1, h3 =>
            have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h1).2).1
            exact absurd (by simp [this]) h3
      | cons z'' t' =>
        have hl2 := (List.isChain_cons_cons.1 h2.chain).1
        have u1 : ∀ E, modesUse E (z' :: z'' :: t') = (if s(z', z'') = E then 1 else 0) + modesUse E (z'' :: t') := fun _ => rfl
        have hy' : z'' = y := hu z'' (by rw [u0, u1, hz, ite_eq_left (Sym2.eq_swap : s(v, z'') = s(z'', v))]; omega)
        obtain ⟨-, h4⟩ := fanGate_cut (A := [z']) (x := z'') (R := t') h2
        obtain ⟨Q₀, a1, a2, ⟨k, a3, a4, a5⟩, a6⟩ := fanTies_erase hq (z'' :: t') z'' h4 (by rw [hy', ← hy]; exact hp) fun s hs => hu s (by rw [u0, u1]; omega)
        subst hz
        obtain rfl : z'' = z := hy'.trans hy.symm
        subst hy
        refine ⟨Q₀, a1, fun x => ?_, ⟨k + 2, fun w => ?_, fun _ => by omega, fun _ _ => by omega⟩, fun π h1 h3 => ?_⟩
        · rw [a2]; simp only [List.mem_cons]; tauto
        · have e1 : walkWeight w (z' :: z'' :: t') = w s(z', z'') + walkWeight w (z'' :: t') := rfl
          rw [e0, e1, a3, show s(z', z'') = s(z'', z') from Sym2.eq_swap]; push_cast; ring
        · match π, h1, h3 with
          | [], _, _ => exact List.nil_prefix
          | [s], h1, _ =>
            refine a6 _ ?_ (by rw [(List.cons_prefix_cons.1 h1).1]; simpa using hp.symm)
            rw [(List.cons_prefix_cons.1 h1).1]; exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
          | s :: s' :: π', h1, h3 =>
            have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h1).2).1
            exact absurd (by simp [this]) h3
    · obtain ⟨Q₀, a1, a2, ⟨k, a3, a4, a5⟩, a6⟩ := fanTies_erase hq (z' :: t) z' h2 hz fun s hs => hu s (by rw [u0]; omega)
      obtain ⟨b1, b2⟩ := fanTies_cons hl a1
      refine ⟨z :: Q₀, b1, fun x => ?_, ⟨k, fun w => by rw [e0, a3, b2]; ring, a4, fun h h' => a5 h ?_⟩, fun π h1 h3 => ?_⟩
      · rw [List.mem_cons, a2, List.mem_cons (a := x) (b := z)]
        constructor
        · rintro (rfl | h)
          exacts [⟨Or.inl rfl, hp⟩, ⟨Or.inr h.1, h.2⟩]
        · rintro ⟨h | h, h'⟩
          exacts [Or.inl h, Or.inr ⟨h, h'⟩]
      · rcases List.mem_cons.1 h' with h' | h'
        exacts [absurd h'.symm hp, h']
      · cases π with
        | nil => exact List.nil_prefix
        | cons s π' =>
          obtain ⟨rfl, h4⟩ := List.cons_prefix_cons.1 h1
          exact List.cons_prefix_cons.2 ⟨rfl, a6 _ h4 fun h => h3 (List.mem_cons_of_mem _ h)⟩

omit [DecidableEq V] in
/-- **A node is put into a walk** by a way there and back from `b`, at the first visit of `b`. -/
theorem fanTies_insert {Q : List V} (hbv : BranchLink G B b v) (h : LooksWay G B p q Q) (hb : b ∈ Q) :
    ∃ Q', LooksWay G B p q Q' ∧ (∀ x, x ∈ Q' ↔ x ∈ Q ∨ x = v) ∧ (∀ w : Sym2 V → ℝ, walkWeight w Q' = walkWeight w Q + 2 * w s(b, v)) ∧ ∀ ρ z, (ρ ++ [z]) <+: Q → b ∉ ρ → (ρ ++ [z]) <+: Q' := by
  obtain ⟨A, R, rfl, hA⟩ := List.eq_append_cons_of_mem hb
  obtain ⟨h1, h2⟩ := fanGate_cut h
  obtain ⟨i1, i2⟩ := fanTies_cons hbv.symm h2
  obtain ⟨j1, j2⟩ := fanTies_append hbv i1 _ _ h1
  obtain ⟨g1, g2, g3⟩ := longRungs_glue h1 h2
  refine ⟨_, j1, fun x => by simp; tauto, fun w => ?_, fun ρ z h3 h4 => ?_⟩
  · rw [j2, i2, show s(v, b) = s(b, v) from Sym2.eq_swap, modes_append_weight w A R b]
    ring
  · have h5 : (A ++ [b]) <+: A ++ b :: R := ⟨R, by simp⟩
    rcases List.prefix_or_prefix_of_prefix h3 h5 with h6 | h6
    · exact h6.trans (List.prefix_append _ _)
    · obtain ⟨S, hS⟩ := h6
      rcases List.eq_nil_or_concat S with rfl | ⟨S', s, rfl⟩
      · rw [List.append_nil] at hS
        rw [← hS]; exact List.prefix_append _ _
      · rw [List.concat_eq_append, ← List.append_assoc] at hS
        have := (List.append_inj' hS rfl).1
        exact absurd (by rw [← this]; simp) h4

omit [DecidableEq V] in
/-- A walk with almost the least value. -/
theorem fanTies_near {P : List V → Prop} {f : List V → ℝ} (h0 : ∀ Q, P Q → 0 ≤ f Q) {Y : List V} (hY : P Y) {δ : ℝ} (hδ : 0 < δ) : ∃ X, P X ∧ ∀ T, P T → f X ≤ f T + δ := by
  obtain ⟨_, ⟨X, hX, rfl⟩, h⟩ := Real.lt_sInf_add_pos (s := f '' {Q | P Q}) ⟨_, Y, hY, rfl⟩ hδ
  refine ⟨X, hX, fun T hT => ?_⟩
  have := csInf_le (s := f '' {Q | P Q}) ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact h0 Q hQ⟩ ⟨T, hT, rfl⟩
  linarith

omit [DecidableEq V] in
/-- **Plans with a common beginning**: the choice `J` between them may depend on what is seen on the common beginning `ρ`. -/
theorem fanTies_online {ι : Type*} (J : (Sym2 V → ℝ) → ι) {W : ι → (Sym2 V → ℝ) → List V} {ρ : List V} (hW : ∀ j, ModesOnline (W j)) (h : ∀ j w, ρ <+: W j w)
    (hJ : ∀ w w', (∀ E, (∃ x ∈ ρ, x ∈ E) → w E = w' E) → J w = J w') : ModesOnline fun w => W (J w) w := by
  intro w w'
  by_cases hall : ∀ E, (∃ x ∈ ρ, x ∈ E) → w E = w' E
  · dsimp only; rw [hJ w w' hall]; exact hW _ w w'
  · push Not at hall
    obtain ⟨E, h1, h2⟩ := hall
    exact Or.inr ⟨ρ, E, h _ w, h _ w', h1, h2⟩

end Lists

/-! ## A tour is cut at a gap of which it uses one side -/

section Cut

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {n : ℕ} {p e x y : V}

/-- The node lies in the columns `0, …, n`. -/
def fanTiesLeft (c : Bool → ℕ → V) (n : ℕ) (x : V) : Prop := ∃ f, ∃ i ≤ n, x = c f i

/-- Membership. -/
theorem fanTies_left (H : RungsLadder G B K c) (hn : n ≤ K) {f : Bool} {i : ℕ} (hi : i ≤ K) : fanTiesLeft c n (c f i) ↔ i ≤ n :=
  ⟨fun ⟨_, i', h1, h2⟩ => by obtain ⟨-, rfl⟩ := H.inj _ _ _ _ hi (h1.trans hn) h2; exact h1, fun h => ⟨f, i, h, rfl⟩⟩

/-- A step over the gap goes along one of its side links. -/
theorem fanTies_step (H : RungsLadder G B K c) (hn : n < K) (h : BranchLink G B x y) (hx : fanTiesLeft c n x) (hy : ¬ fanTiesLeft c n y) : ∃ f, x = c f n ∧ y = c f (n + 1) := by
  obtain ⟨f, i, hi, rfl⟩ := hx
  obtain ⟨f', j, hj, rfl⟩ := (H.mem y).1 h.2.2
  rw [fanTies_left H hn.le hj] at hy
  rcases H.link_cases (hi.trans hn.le) hj h with ⟨-, h2⟩ | ⟨rfl, h2⟩
  · omega
  · obtain rfl : i = n := by omega
    obtain rfl : j = i + 1 := by omega
    exact ⟨f, rfl, rfl⟩

variable [DecidableEq V]

/-- **The cut.**  A walk to the right of gap `n` that uses only the link on the side `a` there: its pieces on the left are one walk to `c a n`, its pieces on the right one walk from `c a (n + 1)`.  What was walked before the gap stays. -/
theorem fanTies_cross (H : RungsLadder G B K c) (hn : n < K) (a : Bool) (he : ¬ fanTiesLeft c n e) : ∀ (Q : List V) (p : V), LooksWay G B p e Q → modesUse s(c (!a) n, c (!a) (n + 1)) Q = 0 →
    (fanTiesLeft c n p → ∃ Q₁ Q₂, ∃ k : ℕ, LooksWay G B p (c a n) Q₁ ∧ LooksWay G B (c a (n + 1)) e Q₂ ∧ (∀ x ∈ Q₁, fanTiesLeft c n x) ∧ (∀ x ∈ Q₂, ¬ fanTiesLeft c n x) ∧ (∀ x ∈ Q, x ∈ Q₁ ∨ x ∈ Q₂) ∧
      (∀ w : Sym2 V → ℝ, walkWeight w Q = walkWeight w Q₁ + walkWeight w Q₂ + (k + 1) * w s(c a n, c a (n + 1))) ∧ ∀ π, π <+: Q → (∀ x ∈ π, fanTiesLeft c n x) → π <+: Q₁) ∧
    (¬ fanTiesLeft c n p → ∃ L Q₂, ∃ k : ℕ, LooksWay G B (c a n) (c a n) L ∧ LooksWay G B p e Q₂ ∧ (∀ x ∈ L, fanTiesLeft c n x) ∧ (∀ x ∈ Q₂, ¬ fanTiesLeft c n x) ∧ (∀ x ∈ Q, x ∈ L ∨ x ∈ Q₂) ∧
      ∀ w : Sym2 V → ℝ, walkWeight w Q = walkWeight w L + walkWeight w Q₂ + k * w s(c a n, c a (n + 1)))
  | [], _, h, _ => absurd h.head (by simp)
  | [z], p, h, _ => by
    obtain rfl : z = p := by simpa using h.head
    obtain rfl : z = e := by simpa using h.last
    refine ⟨fun h' => absurd h' he, fun _ => ⟨[c a n], [z], 0, ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact H.node a hn.le⟩, h, fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨a, n, le_rfl, rfl⟩,
      fun x hx => by rw [List.mem_singleton.1 hx]; exact he, fun x hx => Or.inr hx, fun w => by simp [walkWeight]⟩⟩
  | z :: z' :: t, p, h, h0 => by
    obtain rfl : z = p := by simpa using h.head
    have hl := (List.isChain_cons_cons.1 h.chain).1
    obtain ⟨-, h2⟩ := fanGate_cut (A := [z]) (x := z') (R := t) h
    have e0 : ∀ w : Sym2 V → ℝ, walkWeight w (z :: z' :: t) = w s(z, z') + walkWeight w (z' :: t) := fun _ => rfl
    have u0 : modesUse s(c (!a) n, c (!a) (n + 1)) (z :: z' :: t) = (if s(z, z') = s(c (!a) n, c (!a) (n + 1)) then 1 else 0) + modesUse s(c (!a) n, c (!a) (n + 1)) (z' :: t) := rfl
    rw [u0] at h0
    have h1 : s(z, z') ≠ s(c (!a) n, c (!a) (n + 1)) := fun h => by rw [ite_eq_left h] at h0; omega
    obtain ⟨i1, i2⟩ := fanTies_cross H hn a he (z' :: t) z' h2 (by omega)
    have fa : ∀ f, f ≠ !a → f = a := fun f h => by cases f <;> cases a <;> simp_all
    constructor
    · intro hp
      by_cases hz : fanTiesLeft c n z'
      · obtain ⟨Q₁, Q₂, k, a1, a2, a3, a4, a5, a6, a7⟩ := i1 hz
        obtain ⟨b1, b2⟩ := fanTies_cons hl a1
        refine ⟨z :: Q₁, Q₂, k, b1, a2, fun x hx => ?_, a4, fun x hx => ?_, fun w => by rw [e0, a6, b2]; ring, fun π h3 h4 => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [hp, a3 x hx]
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inl List.mem_cons_self
          · exact (a5 x hx).imp_left (List.mem_cons_of_mem _)
        · cases π with
          | nil => exact List.nil_prefix
          | cons s π' =>
            obtain ⟨rfl, h5⟩ := List.cons_prefix_cons.1 h3
            exact List.cons_prefix_cons.2 ⟨rfl, a7 _ h5 fun x hx => h4 x (List.mem_cons_of_mem _ hx)⟩
      · obtain ⟨f, rfl, rfl⟩ := fanTies_step H hn hl hp hz
        obtain rfl := fa f fun h => h1 (by rw [h])
        obtain ⟨L, Q₂, k, a1, a2, a3, a4, a5, a6⟩ := i2 hz
        have hL : c f n ∈ L := List.mem_of_mem_head? a1.head
        refine ⟨L, Q₂, k, a1, a2, a3, a4, fun x hx => ?_, fun w => by rw [e0, a6]; ring, fun π h3 h4 => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [Or.inl hL, a5 x hx]
        · match π, h3, h4 with
          | [], _, _ => exact List.nil_prefix
          | [s], h3, _ =>
            rw [(List.cons_prefix_cons.1 h3).1]
            obtain ⟨T, hT⟩ : ∃ T, L = c f n :: T := by
              have := a1.head
              cases L with
              | nil => simp at this
              | cons s T => exact ⟨T, by rw [show s = c f n by simpa using this]⟩
            rw [hT]; exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
          | s :: s' :: π', h3, h4 =>
            have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h3).2).1
            exact absurd (h4 s' (by simp)) (by rw [this]; exact hz)
    · intro hp
      by_cases hz : fanTiesLeft c n z'
      · obtain ⟨f, rfl, rfl⟩ := fanTies_step H hn hl.symm hz hp
        obtain rfl := fa f fun h => h1 (by rw [h]; exact Sym2.eq_swap)
        obtain ⟨Q₁, Q₂, k, a1, a2, a3, a4, a5, a6, -⟩ := i1 hz
        refine ⟨Q₁, Q₂, k + 2, a1, a2, a3, a4, fun x hx => ?_, fun w => by rw [e0, a6, show s(c f (n + 1), c f n) = s(c f n, c f (n + 1)) from Sym2.eq_swap]; push_cast; ring⟩
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [Or.inr (List.mem_of_mem_head? a2.head), a5 x hx]
      · obtain ⟨L, Q₂, k, a1, a2, a3, a4, a5, a6⟩ := i2 hz
        obtain ⟨b1, b2⟩ := fanTies_cons hl a2
        refine ⟨L, z :: Q₂, k, a1, b1, a3, fun x hx => ?_, fun x hx => ?_, fun w => by rw [e0, a6, b2]; ring⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [hp, a4 x hx]
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inr List.mem_cons_self
          · exact (a5 x hx).imp_right (List.mem_cons_of_mem _)

/-- The cut of a tour, with the weights and the uses. -/
theorem fanTies_cut (H : RungsLadder G B K c) (hn : n < K) (a : Bool) (hp : fanTiesLeft c n p) (he : ¬ fanTiesLeft c n e) {Q : List V} (hQ : ModesTour G B p e Q) (h0 : longRungsUse c Q (some (!a), n) = 0) :
    ∃ Q₁ Q₂, LooksWay G B p (c a n) Q₁ ∧ LooksWay G B (c a (n + 1)) e Q₂ ∧ (∀ x, x ∈ Q₁ ↔ fanTiesLeft c n x ∧ x ∈ B) ∧ (∀ x, x ∈ Q₂ ↔ ¬ fanTiesLeft c n x ∧ x ∈ B) ∧
      (∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w Q₁ + rungsSide c w a n + walkWeight w Q₂ ≤ walkWeight w Q) ∧
      (∀ x y, fanTiesLeft c n x → fanTiesLeft c n y → modesUse s(x, y) Q₁ = modesUse s(x, y) Q) ∧ ∀ π, π <+: Q → (∀ x ∈ π, fanTiesLeft c n x) → π <+: Q₁ := by
  obtain ⟨Q₁, Q₂, k, a1, a2, a3, a4, a5, a6, a7⟩ := (fanTies_cross H hn a he Q p (looks_way hQ) h0).1 hp
  refine ⟨Q₁, Q₂, a1, a2, fun x => ⟨fun h => ⟨a3 x h, a1.sub x h⟩, fun h => (a5 x ((hQ.mem x).2 h.2)).resolve_right fun h' => a4 x h' h.1⟩, fun x => ⟨fun h => ⟨a4 x h, a2.sub x h⟩, fun h => (a5 x ((hQ.mem x).2 h.2)).resolve_left fun h' => h.1 (a3 x h')⟩,
    fun w hw => ?_, fun x y hx hy => ?_, a7⟩
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hw _ _ (H.side a hn))
    rw [a6]; unfold rungsSide; linarith
  · have h1 := a6 (fanTwoGatesMark s(x, y))
    rw [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use, fanTwoGates_absent Q₂ fun h => a4 x h hx] at h1
    have h2 : fanTwoGatesMark s(x, y) s(c a n, c a (n + 1)) = 0 := ite_eq_right fun h => by
      have : c a (n + 1) ∈ s(x, y) := by rw [← h]; exact Sym2.mem_mk_right _ _
      have hr : ¬ fanTiesLeft c n (c a (n + 1)) := by rw [fanTies_left H hn.le hn]; omega
      rcases Sym2.mem_iff.1 this with h | h <;> rw [h] at hr <;> exact hr (by assumption)
    rw [h2, mul_zero, add_zero, Nat.cast_zero, add_zero] at h1
    exact_mod_cast h1.symm

/-- **Two halves are put together** at the gap. -/
theorem fanTies_join (H : RungsLadder G B K c) (hn : n < K) (a : Bool) {F R : List V} (hF : LooksWay G B p (c a n) F) (hR : LooksWay G B (c a (n + 1)) e R) (f1 : ∀ x, x ∈ F ↔ fanTiesLeft c n x ∧ x ∈ B)
    (r1 : ∀ x, x ∈ R ↔ ¬ fanTiesLeft c n x ∧ x ∈ B) : ModesTour G B p e (F ++ R) ∧ (∀ w : Sym2 V → ℝ, walkWeight w (F ++ R) = walkWeight w F + rungsSide c w a n + walkWeight w R) ∧
      (∀ x y, fanTiesLeft c n x → fanTiesLeft c n y → modesUse s(x, y) (F ++ R) = modesUse s(x, y) F) ∧ longRungsUse c (F ++ R) (some a, n) ≠ 0 ∧ longRungsUse c (F ++ R) (some (!a), n) = 0 := by
  obtain ⟨h1, h2⟩ := fanTies_append (H.side a hn) hR F p hF
  have hr : ∀ f, ¬ fanTiesLeft c n (c f (n + 1)) := fun f => by rw [fanTies_left H hn.le hn]; omega
  have hl : ∀ f, fanTiesLeft c n (c f n) := fun f => ⟨f, n, le_rfl, rfl⟩
  have u : ∀ E, (modesUse E (F ++ R) : ℝ) = modesUse E F + fanTwoGatesMark E s(c a n, c a (n + 1)) + modesUse E R := fun E => by rw [fanTies_use, fanTies_use, fanTies_use, h2]
  refine ⟨h1.tour fun x hx => ?_, h2, fun x y hx hy => ?_, fun h => ?_, ?_⟩
  · rw [List.mem_append, f1, r1]; tauto
  · have h3 := u s(x, y)
    rw [fanTwoGates_absent R fun h => ((r1 x).1 h).1 hx] at h3
    have h4 : fanTwoGatesMark s(x, y) s(c a n, c a (n + 1)) = 0 := ite_eq_right fun h => by
      have : c a (n + 1) ∈ s(x, y) := by rw [← h]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.1 this with h | h
      exacts [hr a (h ▸ hx), hr a (h ▸ hy)]
    rw [h4, Nat.cast_zero, add_zero, add_zero] at h3
    exact_mod_cast h3
  · have h3 := u s(c a n, c a (n + 1))
    rw [show modesUse s(c a n, c a (n + 1)) (F ++ R) = 0 from h, show fanTwoGatesMark s(c a n, c a (n + 1)) s(c a n, c a (n + 1)) = 1 from ite_eq_left rfl, Nat.cast_zero] at h3
    have := Nat.cast_nonneg (α := ℝ) (modesUse s(c a n, c a (n + 1)) F)
    have := Nat.cast_nonneg (α := ℝ) (modesUse s(c a n, c a (n + 1)) R)
    linarith
  · have h3 := u s(c (!a) n, c (!a) (n + 1))
    have h5 : modesUse s(c (!a) n, c (!a) (n + 1)) F = 0 := by
      rw [show s(c (!a) n, c (!a) (n + 1)) = s(c (!a) (n + 1), c (!a) n) from Sym2.eq_swap]
      exact fanTwoGates_absent F fun h => hr _ ((f1 _).1 h).1
    have h4 : fanTwoGatesMark s(c (!a) n, c (!a) (n + 1)) s(c a n, c a (n + 1)) = 0 := ite_eq_right fun h => by
      have := ((fanTwoGates_side_eq H hn hn).1 h).1
      cases a <;> simp at this
    rw [fanTwoGates_absent R fun h => ((r1 _).1 h).1 (hl _), h5, h4, Nat.cast_zero, add_zero, add_zero] at h3
    exact_mod_cast h3

end Cut

/-! ## Two tours change their ends at the last node before a gap -/

section Exchange

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {m : ℕ} {p e : V}

omit [DecidableEq V] in
/-- The nodes of a link before column `m`. -/
theorem fanTies_low (H : RungsLadder G B K c) (hm : m + 1 < K) {x : Option Bool × ℕ} (hx : x.2 < m) : ∃ y z, oppositeEdge c x = s(y, z) ∧ fanTiesLeft c (m + 1) y ∧ fanTiesLeft c (m + 1) z ∧ y ≠ c true (m + 1) ∧ z ≠ c true (m + 1) := by
  obtain ⟨x, i⟩ := x
  have hx' : i < m := hx
  have key : ∀ f j, j ≤ m → fanTiesLeft c (m + 1) (c f j) ∧ c f j ≠ c true (m + 1) := fun f j hj => ⟨⟨f, j, by omega, rfl⟩, fun h => by have := (H.inj _ _ _ _ (by omega) (by omega) h).2; omega⟩
  cases x with
  | none => exact ⟨c false i, c true i, rfl, (key _ _ hx'.le).1, (key _ _ hx'.le).1, (key _ _ hx'.le).2, (key _ _ hx'.le).2⟩
  | some f => exact ⟨c f i, c f (i + 1), rfl, (key _ _ hx'.le).1, (key _ _ hx').1, (key _ _ hx'.le).2, (key _ _ hx').2⟩

/-- A link that does not end in `v`. -/
theorem fanTies_mark {y z t v : V} (hy : y ≠ v) (hz : z ≠ v) : fanTwoGatesMark s(y, z) s(t, v) = 0 := ite_eq_right fun h => by
  have : v ∈ s(y, z) := by rw [← h]; exact Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.1 this with h | h
  exacts [hy h.symm, hz h.symm]

/-- In the columns `0, …, m + 1` the node `c true (m + 1)` has two neighbours. -/
theorem fanTies_nbr (H : RungsLadder G B K c) (hm : m + 1 < K) {Q : List V} (hQ : Q.IsChain (BranchLink G B)) (hl : ∀ x ∈ Q, fanTiesLeft c (m + 1) x) {z : V} (hz : modesUse s(z, c true (m + 1)) Q ≠ 0) :
    (z = c false (m + 1) ∧ longRungsUse c Q (none, m + 1) ≠ 0) ∨ (z = c true m ∧ longRungsUse c Q (some true, m) ≠ 0) := by
  have h1 := fanTwoGates_link Q hQ hz
  have h2 : z ∈ Q := by by_contra h; exact hz (fanTwoGates_absent Q h)
  obtain ⟨f, i, hi, rfl⟩ := hl z h2
  rcases H.link_cases (by omega) hm.le h1 with ⟨h3, rfl⟩ | ⟨rfl, h3⟩
  · obtain rfl : f = false := by cases f <;> simp_all
    exact Or.inl ⟨rfl, hz⟩
  · obtain rfl : i = m := by omega
    exact Or.inr ⟨rfl, hz⟩

/-- What a tour uses at the last node before the gap. -/
theorem fanTies_types (H : RungsLadder G B K c) (hm : m + 1 < K) (hp : fanTiesLeft c (m + 1) p) (hpv : p ≠ c true (m + 1)) {T : List V} (hT : ModesTour G B p e T) :
    (longRungsUse c T (some true, m + 1) ≠ 0 ∨ longRungsUse c T (some false, m + 1) ≠ 0) ∧ (longRungsUse c T (some true, m + 1) = 0 → longRungsUse c T (none, m + 1) ≠ 0 ∨ longRungsUse c T (some true, m) ≠ 0) ∧
      (longRungsUse c T (some false, m + 1) = 0 → longRungsUse c T (none, m + 1) ≠ 0 ∨ longRungsUse c T (some true, m) ≠ 0) := by
  obtain ⟨f, i, hi, rfl⟩ := hp
  have hfi : ¬ (f = true ∧ i = m + 1) := fun h => hpv (by rw [h.1, h.2])
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := longRungs_gap H hT hm
    cases a
    exacts [Or.inr ha, Or.inl ha]
  · by_contra h'
    push Not at h'
    have := longRungs_cut H (fun f' i' => f' = true ∧ i' = m + 1) hT (fun x hx => ?_) (a := true) (b := f) hm.le (hi.trans hm.le)
    · exact hfi (this.1 ⟨rfl, rfl⟩)
    · obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
      obtain ⟨x, j⟩ := x
      cases x with
      | none =>
        simp only [oppositeTail, oppositeHead] at h2
        obtain rfl : j = m + 1 := by by_contra h3; simp [h3] at h2
        exact h'.1
      | some a =>
        simp only [oppositeTail, oppositeHead] at h2
        obtain rfl : a = true := by by_contra h3; simp [h3] at h2
        obtain rfl | rfl : j = m + 1 ∨ j = m := by by_contra h3; push Not at h3; simp [h3.1, h3.2] at h2
        exacts [h, h'.2]
  · by_contra h'
    push Not at h'
    have := longRungs_cut H (fun f' i' => i' ≤ m + 1 ∧ ¬ (f' = true ∧ i' = m + 1)) hT (fun x hx => ?_) (a := false) (b := false) (i := m + 1) (k := m + 2) hm.le hm
    · have := (this.1 ⟨le_rfl, by simp⟩).1; omega
    · obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
      obtain ⟨x, j⟩ := x
      cases x with
      | none =>
        simp only [oppositeTail, oppositeHead] at h2
        obtain rfl : j = m + 1 := by by_contra h3; simp [h3] at h2
        exact h'.1
      | some a =>
        simp only [oppositeTail, oppositeHead] at h2
        cases a
        · obtain rfl : j = m + 1 := by
            by_contra h3; apply h2; simp; omega
          exact h
        · obtain rfl : j = m := by
            by_contra h3; apply h2; simp; omega
          exact h'.2

/-- What the new tours keep: the uses of the links before column `m`, and what was walked before `c true (m + 1)` and before a second visit of `c true m`. -/
def FanTiesKeeps (c : Bool → ℕ → V) (m : ℕ) (T T' : List V) : Prop :=
  (∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c T' x = longRungsUse c T x) ∧ ∀ ρ z, (ρ ++ [z]) <+: T → (∀ x ∈ ρ ++ [z], fanTiesLeft c (m + 1) x ∧ x ≠ c true (m + 1)) → c true m ∉ ρ → (ρ ++ [z]) <+: T'

/-- A front that ends in `c false (m + 1)` and leaves out `c true (m + 1)` goes on over the rung. -/
theorem fanTies_over (H : RungsLadder G B K c) (hm : m + 1 < K) {F : List V} (hF : LooksWay G B p (c false (m + 1)) F) (f1 : ∀ x, x ∈ F ↔ (fanTiesLeft c (m + 1) x ∧ x ∈ B) ∧ x ≠ c true (m + 1)) :
    LooksWay G B p (c true (m + 1)) (F ++ [c true (m + 1)]) ∧ (∀ x, x ∈ F ++ [c true (m + 1)] ↔ fanTiesLeft c (m + 1) x ∧ x ∈ B) ∧
      (∀ w : Sym2 V → ℝ, walkWeight w (F ++ [c true (m + 1)]) = walkWeight w F + rungsRung c w (m + 1)) ∧ longRungsUse c (F ++ [c true (m + 1)]) (none, m + 1) ≠ 0 := by
  have hv : c true (m + 1) ∈ B := H.node true hm.le
  obtain ⟨h1, h2⟩ := fanTies_append (H.rung false hm.le) (⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact hv⟩ : LooksWay G B (c true (m + 1)) (c true (m + 1)) [c true (m + 1)]) F p hF
  have h3 : ∀ w : Sym2 V → ℝ, walkWeight w (F ++ [c true (m + 1)]) = walkWeight w F + rungsRung c w (m + 1) := fun w => by rw [h2]; simp [walkWeight, rungsRung]
  refine ⟨h1, fun x => ?_, h3, fun h => ?_⟩
  · rw [List.mem_append, List.mem_singleton, f1]
    constructor
    · rintro (h | rfl)
      exacts [h.1, ⟨⟨true, m + 1, le_rfl, rfl⟩, hv⟩]
    · intro h
      by_cases h' : x = c true (m + 1)
      exacts [Or.inr h', Or.inl ⟨h, h'⟩]
  · have h4 := h3 (fanTwoGatesMark s(c false (m + 1), c true (m + 1)))
    rw [fanTwoGates_use, fanTwoGates_use, show modesUse s(c false (m + 1), c true (m + 1)) (F ++ [c true (m + 1)]) = 0 from h, show rungsRung c (fanTwoGatesMark s(c false (m + 1), c true (m + 1))) (m + 1) = 1 from ite_eq_left rfl, Nat.cast_zero] at h4
    have := Nat.cast_nonneg (α := ℝ) (modesUse s(c false (m + 1), c true (m + 1)) F)
    linarith

/-- The uses before column `m` along a chain of identities between weights. -/
theorem fanTies_uses {y z : V} {F Q : List V} {q r : ℝ} {E E' : Sym2 V} (h1 : ∀ w : Sym2 V → ℝ, walkWeight w Q = walkWeight w F + q * w E) (h2 : fanTwoGatesMark s(y, z) E = 0) {F' : List V} (h3 : ∀ w : Sym2 V → ℝ, walkWeight w F' = walkWeight w F + r * w E')
    (h4 : fanTwoGatesMark s(y, z) E' = 0) : modesUse s(y, z) F' = modesUse s(y, z) Q := by
  have a1 := h1 (fanTwoGatesMark s(y, z))
  have a2 := h3 (fanTwoGatesMark s(y, z))
  rw [fanTwoGates_use, fanTwoGates_use, h2, mul_zero, add_zero] at a1
  rw [fanTwoGates_use, fanTwoGates_use, h4, mul_zero, add_zero] at a2
  exact_mod_cast a2.trans a1.symm

/-- **The tie.**  `M` reaches `v = c true (m + 1)` over the long link only and goes over the short side of the gap; `N` reaches `v` over the rung only and goes over the long side.  Then there are a tour `A` with the beginning of `M` and the kind of `N`, and a tour `D` with the beginning
of `N` and the kind of `M`; together they are not longer. -/
theorem fanTies_swap (H : RungsLadder G B K c) (hm : m + 1 < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : fanTiesLeft c (m + 1) p) (hpv : p ≠ c true (m + 1)) (he : ¬ fanTiesLeft c (m + 1) e) {M N : List V} (hM : ModesTour G B p e M) (hN : ModesTour G B p e N)
    (m1 : longRungsUse c M (none, m + 1) = 0) (m2 : longRungsUse c M (some true, m + 1) = 0) (n1 : longRungsUse c N (some true, m) = 0) (n2 : longRungsUse c N (some false, m + 1) = 0) :
    ∃ A D, ModesTour G B p e A ∧ ModesTour G B p e D ∧ walkWeight lo A + walkWeight lo D ≤ walkWeight lo M + walkWeight lo N ∧
      (longRungsUse c A (none, m + 1) ≠ 0 ∧ longRungsUse c A (some true, m + 1) ≠ 0 ∧ FanTiesKeeps c m M A) ∧ longRungsUse c D (some true, m) ≠ 0 ∧ longRungsUse c D (some true, m + 1) = 0 ∧ FanTiesKeeps c m N D := by
  have hlo' : ∀ a b, BranchLink G B a b → 0 ≤ lo s(a, b) := fun a b h => (hlo a b h).le
  have lv : fanTiesLeft c (m + 1) (c true (m + 1)) := ⟨_, _, le_rfl, rfl⟩
  have lu : fanTiesLeft c (m + 1) (c false (m + 1)) := ⟨_, _, le_rfl, rfl⟩
  have lb : fanTiesLeft c (m + 1) (c true m) := ⟨_, m, by omega, rfl⟩
  have hv := H.node true hm.le
  have huv : c false (m + 1) ≠ c true (m + 1) := fun h => absurd (H.inj _ _ _ _ hm.le hm.le h).1 (by simp)
  have hbv : c true m ≠ c true (m + 1) := fun h => by have := (H.inj _ _ _ _ (by omega) hm.le h).2; omega
  obtain ⟨M₁, M₂, a1, a2, a3, a4, a5, a6, a7⟩ := fanTies_cut H hm false hp he hM m2
  obtain ⟨N₁, N₂, b1, b2, b3, b4, b5, b6, b7⟩ := fanTies_cut H hm true hp he hN n2
  obtain ⟨M₀, c1, c2, ⟨k, c3, -, c4⟩, c5⟩ := fanTies_erase (y := c true m) (Or.inr ⟨huv, rfl⟩) M₁ p a1 hpv fun z hz => by
    rcases fanTies_nbr H hm a1.chain (fun x hx => ((a3 x).1 hx).1) hz with ⟨-, h⟩ | ⟨h, -⟩
    exacts [absurd ((a6 _ _ lu lv).trans m1) h, h]
  obtain ⟨N₀, d1, d2, ⟨k', d3, d4, -⟩, d5⟩ := fanTies_erase (y := c false (m + 1)) (Or.inl ⟨rfl, rfl⟩) N₁ p b1 hpv fun z hz => by
    rcases fanTies_nbr H hm b1.chain (fun x hx => ((b3 x).1 hx).1) hz with ⟨h, -⟩ | ⟨-, h⟩
    exacts [h, absurd ((b6 _ _ lb lv).trans n1) h]
  have c4 := c4 huv ((a3 _).2 ⟨lv, hv⟩)
  have d4 := d4 rfl
  obtain ⟨f1, f2, f3, f4⟩ := fanTies_over H hm c1 fun x => by rw [c2, a3]
  obtain ⟨g1, g2, g3, g4, -⟩ := fanTies_join H hm true f1 b2 f2 b4
  have hb0 : c true m ∈ N₀ := (d2 _).2 ⟨(b3 _).2 ⟨lb, H.node true (by omega)⟩, hbv⟩
  obtain ⟨N', i1, i2, i3, i4⟩ := fanTies_insert (H.side true (by omega : m < K)) d1 hb0
  obtain ⟨j1, j2, j3, -, j4⟩ := fanTies_join H hm false i1 a2 (fun x => by
    rw [i2, d2, b3]
    constructor
    · rintro (h | rfl)
      exacts [h.1, ⟨lv, hv⟩]
    · intro h
      by_cases h' : x = c true (m + 1)
      exacts [Or.inr h', Or.inl ⟨h, h'⟩]) a4
  refine ⟨_, _, g1, j1, ?_, ⟨?_, g4, ?_, ?_⟩, ?_, j4, ?_, ?_⟩
  · rw [g2, j2, f3, i3]
    have q1 := a5 lo hlo'
    have q2 := b5 lo hlo'
    rw [c3] at q1
    rw [d3] at q2
    have q3 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ k by exact_mod_cast c4) (hlo _ _ (H.side true (by omega : m < K))).le
    have q4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k' by exact_mod_cast d4) (hlo _ _ (H.rung false hm.le)).le
    simp only [Bool.not_false] at q4
    unfold rungsRung
    linarith
  · exact fun h => f4 ((g3 _ _ lu lv).symm.trans h)
  · intro x hx
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := fanTies_low H hm hx
    unfold longRungsUse
    rw [h1, g3 _ _ h2 h3, ← a6 _ _ h2 h3]
    exact fanTies_uses (r := 1) (E' := s(c false (m + 1), c true (m + 1))) c3 (fanTies_mark h4 h5) (fun w => by rw [f3, one_mul]; rfl) (fanTies_mark h4 h5)
  · intro ρ z h1 h2 _
    exact ((c5 _ (a7 _ h1 fun x hx => (h2 x hx).1) fun h => (h2 _ h).2 rfl).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  · intro h
    have h1 := i3 (fanTwoGatesMark s(c true m, c true (m + 1)))
    rw [fanTwoGates_use, fanTwoGates_use, ← j3 _ _ lb lv, show modesUse s(c true m, c true (m + 1)) (N' ++ M₂) = 0 from h, show fanTwoGatesMark s(c true m, c true (m + 1)) s(c true m, c true (m + 1)) = 1 from ite_eq_left rfl, Nat.cast_zero] at h1
    have := Nat.cast_nonneg (α := ℝ) (modesUse s(c true m, c true (m + 1)) N₀)
    linarith
  · intro x hx
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := fanTies_low H hm hx
    unfold longRungsUse
    rw [h1, j3 _ _ h2 h3, ← b6 _ _ h2 h3]
    exact fanTies_uses (r := 2) (E' := s(c true m, c true (m + 1))) d3 (fanTies_mark h4 h5) i3 (fanTies_mark h4 h5)
  · intro ρ z h1 h2 h3
    exact (i4 _ _ (d5 _ (b7 _ h1 fun x hx => (h2 x hx).1) fun h => (h2 _ h).2 rfl) h3).trans (List.prefix_append _ _)

/-- **No tie.**  `C` reaches `v = c true (m + 1)` over the long link only and goes on over the long side of the gap; `N` reaches `v` over the rung only and goes over the short side.  Then there are a tour `E` with the beginning of `C` that uses both, and a tour `A` with the beginning of `N`
that goes over the rung and the long side; together they are not longer. -/
theorem fanTies_both (H : RungsLadder G B K c) (hm : m + 1 < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : fanTiesLeft c (m + 1) p) (hpv : p ≠ c true (m + 1)) (he : ¬ fanTiesLeft c (m + 1) e) {C N : List V} (hC : ModesTour G B p e C) (hN : ModesTour G B p e N)
    (m1 : longRungsUse c C (some true, m) ≠ 0) (m2 : longRungsUse c C (some false, m + 1) = 0) (n1 : longRungsUse c N (some true, m) = 0) (n2 : longRungsUse c N (some true, m + 1) = 0) :
    ∃ E A, ModesTour G B p e E ∧ ModesTour G B p e A ∧ walkWeight lo E + walkWeight lo A ≤ walkWeight lo C + walkWeight lo N ∧
      (longRungsUse c E (none, m + 1) ≠ 0 ∧ longRungsUse c E (some true, m) ≠ 0 ∧ FanTiesKeeps c m C E) ∧ longRungsUse c A (none, m + 1) ≠ 0 ∧ longRungsUse c A (some true, m + 1) ≠ 0 ∧ FanTiesKeeps c m N A := by
  have hlo' : ∀ a b, BranchLink G B a b → 0 ≤ lo s(a, b) := fun a b h => (hlo a b h).le
  have lv : fanTiesLeft c (m + 1) (c true (m + 1)) := ⟨_, _, le_rfl, rfl⟩
  have lu : fanTiesLeft c (m + 1) (c false (m + 1)) := ⟨_, _, le_rfl, rfl⟩
  have lb : fanTiesLeft c (m + 1) (c true m) := ⟨_, m, by omega, rfl⟩
  have hv := H.node true hm.le
  have hu := H.node false hm.le
  have huv : c false (m + 1) ≠ c true (m + 1) := fun h => absurd (H.inj _ _ _ _ hm.le hm.le h).1 (by simp)
  obtain ⟨C₁, C₂, a1, a2, a3, a4, a5, a6, a7⟩ := fanTies_cut H hm true hp he hC m2
  obtain ⟨N₁, N₂, b1, b2, b3, b4, b5, b6, b7⟩ := fanTies_cut H hm false hp he hN n2
  obtain ⟨N₀, d1, d2, ⟨k, d3, -, d4⟩, d5⟩ := fanTies_erase (y := c false (m + 1)) (Or.inr ⟨huv, rfl⟩) N₁ p b1 hpv fun z hz => by
    rcases fanTies_nbr H hm b1.chain (fun x hx => ((b3 x).1 hx).1) hz with ⟨h, -⟩ | ⟨-, h⟩
    exacts [h, absurd ((b6 _ _ lb lv).trans n1) h]
  have d4 := d4 huv ((b3 _).2 ⟨lv, hv⟩)
  obtain ⟨f1, f2, f3, f4⟩ := fanTies_over H hm d1 fun x => by rw [d2, b3]
  obtain ⟨g1, g2, g3, g4, -⟩ := fanTies_join H hm true f1 a2 f2 a4
  obtain ⟨i1, i2⟩ := fanTies_append (H.rung true hm.le) (⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact hu⟩ : LooksWay G B (c false (m + 1)) (c false (m + 1)) [c false (m + 1)]) C₁ p a1
  have i3 : ∀ w : Sym2 V → ℝ, walkWeight w (C₁ ++ [c false (m + 1)]) = walkWeight w C₁ + 1 * w s(c false (m + 1), c true (m + 1)) := fun w => by
    rw [i2, show s(c true (m + 1), c (!true) (m + 1)) = s(c false (m + 1), c true (m + 1)) from Sym2.eq_swap]; simp [walkWeight]
  obtain ⟨j1, j2, j3, -, -⟩ := fanTies_join H hm false i1 b2 (fun x => by
    rw [List.mem_append, List.mem_singleton, a3]
    constructor
    · rintro (h | rfl)
      exacts [h, ⟨lu, hu⟩]
    · exact Or.inl) b4
  have key : ∀ y z, modesUse s(y, z) C₁ ≤ modesUse s(y, z) (C₁ ++ [c false (m + 1)]) := fun y z => by
    have h1 := i3 (fanTwoGatesMark s(y, z))
    rw [fanTwoGates_use, fanTwoGates_use] at h1
    have := fanTwoGates_mark s(y, z) s(c false (m + 1), c true (m + 1))
    have h2 : (modesUse s(y, z) C₁ : ℝ) ≤ modesUse s(y, z) (C₁ ++ [c false (m + 1)]) := by linarith
    exact_mod_cast h2
  refine ⟨_, _, j1, g1, ?_, ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩, ?_, g4, ?_, ?_⟩
  · rw [g2, j2, f3, i3]
    have q1 := a5 lo hlo'
    have q2 := b5 lo hlo'
    rw [d3] at q2
    have q4 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ k by exact_mod_cast d4) (hlo _ _ (H.rung false hm.le)).le
    simp only [Bool.not_false] at q4
    unfold rungsRung
    linarith
  · have h1 := i3 (fanTwoGatesMark s(c false (m + 1), c true (m + 1)))
    rw [fanTwoGates_use, fanTwoGates_use, ← j3 _ _ lu lv, show modesUse s(c false (m + 1), c true (m + 1)) (C₁ ++ [c false (m + 1)] ++ N₂) = 0 from h, show fanTwoGatesMark s(c false (m + 1), c true (m + 1)) s(c false (m + 1), c true (m + 1)) = 1 from ite_eq_left rfl, Nat.cast_zero] at h1
    have := Nat.cast_nonneg (α := ℝ) (modesUse s(c false (m + 1), c true (m + 1)) C₁)
    linarith
  · have h1 := key (c true m) (c true (m + 1))
    rw [← j3 _ _ lb lv, show modesUse s(c true m, c true (m + 1)) (C₁ ++ [c false (m + 1)] ++ N₂) = 0 from h, a6 _ _ lb lv] at h1
    exact m1 (Nat.le_zero.1 h1)
  · intro x hx
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := fanTies_low H hm hx
    unfold longRungsUse
    rw [h1, j3 _ _ h2 h3, ← a6 _ _ h2 h3]
    exact fanTies_uses (q := 0) (r := 1) (E := s(c false (m + 1), c true (m + 1))) (fun w => by ring) (fanTies_mark h4 h5) i3 (fanTies_mark h4 h5)
  · intro ρ z h1 h2 _
    exact ((a7 _ h1 fun x hx => (h2 x hx).1).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  · exact fun h => f4 ((g3 _ _ lu lv).symm.trans h)
  · intro x hx
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := fanTies_low H hm hx
    unfold longRungsUse
    rw [h1, g3 _ _ h2 h3, ← b6 _ _ h2 h3]
    exact fanTies_uses (r := 1) (E' := s(c false (m + 1), c true (m + 1))) d3 (fanTies_mark h4 h5) (fun w => by rw [f3, one_mul]; rfl) (fanTies_mark h4 h5)
  · intro ρ z h1 h2 _
    exact ((d5 _ (b7 _ h1 fun x hx => (h2 x hx).1) fun h => (h2 _ h).2 rfl).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

end Exchange

/-! ## One gap: the look and the two plans -/

section Stage

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ κ : ℝ} {m n : ℕ} {p e : V}

/-- What the link `x` pays: the offline walk `Z` pays more than the lower end, the walk `W` less than `θ` times the lower end. -/
def fanTiesTerm (c : Bool → ℕ → V) (lo w : Sym2 V → ℝ) (θ : ℝ) (W Z : List V) (x : Option Bool × ℕ) : ℝ :=
  θ * ((longRungsUse c Z x : ℝ) * (w (oppositeEdge c x) - lo (oppositeEdge c x))) + (longRungsUse c W x : ℝ) * (θ * lo (oppositeEdge c x) - w (oppositeEdge c x))

/-- The four links that count at gap `n`: the rung before it, the long link to the left of this rung, and the two side links of the gap. -/
def fanTiesLinks (n : ℕ) : Finset (Option Bool × ℕ) := {(none, n), (some true, n - 1), (some false, n), (some true, n)}

/-- They are links of the ladder. -/
theorem fanTies_links (hn : n < K) {x : Option Bool × ℕ} (hx : x ∈ fanTiesLinks n) : x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ n ≤ x.2 + 1 := by
  simp only [fanTiesLinks, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨opposite_links.2 ⟨by omega, ?_⟩, ?_, ?_⟩ <;> first | exact Or.inl rfl | exact Or.inr (by omega) | (dsimp only; omega)

/-- No link pays less than nothing. -/
theorem fanTies_term (H : RungsLadder G B K c) (hθ : 0 ≤ θ) (hw : ChordsOk G B lo θ w) (W Z : List V) {x : Option Bool × ℕ} (hx : x ∈ oppositeLinks K) : 0 ≤ fanTiesTerm c lo w θ W Z x := by
  obtain ⟨h1, h2⟩ := hw _ _ (fanLightBlocks_link H hx)
  exact add_nonneg (mul_nonneg hθ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h1))) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h2))

/-- **When a link pays**: both walks use it, or the robot uses it and it is cheap, or the offline walk uses it and it is dear. -/
theorem fanTies_pay (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) {F : Finset (Option Bool × ℕ)} (hF : ∀ x ∈ F, x ∈ oppositeLinks K) {W Z : List V} {x : Option Bool × ℕ} (hx : x ∈ F) (hκ : κ ≤ lo (oppositeEdge c x))
    (h : (longRungsUse c W x ≠ 0 ∧ longRungsUse c Z x ≠ 0) ∨ (longRungsUse c W x ≠ 0 ∧ w (oppositeEdge c x) ≤ 5 / 4 * lo (oppositeEdge c x)) ∨ (longRungsUse c Z x ≠ 0 ∧ 5 / 4 * lo (oppositeEdge c x) ≤ w (oppositeEdge c x))) :
    2 / 5 * κ ≤ ∑ x ∈ F, fanTiesTerm c lo w θ W Z x := by
  refine le_trans ?_ (Finset.single_le_sum (fun y hy => fanTies_term H (by linarith) hw W Z (hF y hy)) hx)
  have hl := fanLightBlocks_link H (hF x hx)
  have h0 : 0 < lo (oppositeEdge c x) := hlo _ _ hl
  obtain ⟨h2, h3⟩ : lo (oppositeEdge c x) ≤ w (oppositeEdge c x) ∧ w (oppositeEdge c x) ≤ θ * lo (oppositeEdge c x) := hw _ _ hl
  unfold fanTiesTerm
  generalize lo (oppositeEdge c x) = a at *
  generalize w (oppositeEdge c x) = b at *
  have one : ∀ k : ℕ, k ≠ 0 → (1 : ℝ) ≤ k := fun k hk => by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have zW : ∀ k : ℕ, 0 ≤ (k : ℝ) * (θ * a - b) := fun k => mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have zZ : ∀ k : ℕ, 0 ≤ θ * ((k : ℝ) * (b - a)) := fun k => mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have uW : ∀ k : ℕ, k ≠ 0 → θ * a - b ≤ k * (θ * a - b) := fun k hk => le_mul_of_one_le_left (by linarith) (one k hk)
  have uZ : ∀ k : ℕ, k ≠ 0 → θ * (b - a) ≤ θ * (k * (b - a)) := fun k hk => mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) (one k hk)) (by linarith)
  have t1 := mul_le_mul_of_nonneg_right h1 h0.le
  have t2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h2)
  rcases h with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
  · linarith [uW _ p1, uZ _ p2]
  · linarith [uW _ p1, zZ (longRungsUse c Z x)]
  · linarith [uZ _ p1, zW (longRungsUse c W x)]

/-- **The price of the wrong kind of tour.**  `r`, `l`, `g` are the uses of the rung, of the long link before it and of the long link of the gap.  In the state `true` the rung is cheap or the long link dear, and the rung is wanted; in the state `false` it is the other way round. -/
noncomputable def fanTiesPrice (A : Bool) (r l g : ℕ) : ℝ := if A then (if r ≠ 0 ∧ (l ≠ 0 ∨ g ≠ 0) then 0 else 1) else (if l ≠ 0 ∧ (r ≠ 0 ∨ g = 0) then 0 else if g ≠ 0 then 2 else 3)

/-- Its bounds. -/
theorem fanTies_price (A : Bool) (r l g : ℕ) : 0 ≤ fanTiesPrice A r l g ∧ fanTiesPrice A r l g ≤ if A then 1 else 3 := by
  cases A <;> simp only [fanTiesPrice, Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> norm_num

/-- **One gap, one state.**  Among the tours that go on from the walk `ρ, z` and keep the uses before column `m` take one of almost least lower weight plus price.  Against every offline walk `Z` it gains `κ / 25` in the account: either a link at the gap pays, or `Z` can be changed at the gap
into a tour `Z'` that is shorter by more than the robot gave up. -/
theorem fanTies_state (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hm : m + 1 < K) (hp : fanTiesLeft c (m + 1) p) (hpv : p ≠ c true (m + 1)) (he : ¬ fanTiesLeft c (m + 1) e) (hκ : 0 < κ)
    (k1 : ∀ x ∈ fanTiesLinks (m + 1), κ ≤ lo (oppositeEdge c x)) (A : Bool) {Y : List V} (hY : ModesTour G B p e Y) {ρ : List V} {z : V} (r1 : (ρ ++ [z]) <+: Y) (r2 : ∀ x ∈ ρ ++ [z], fanTiesLeft c (m + 1) x ∧ x ≠ c true (m + 1)) (r3 : c true m ∉ ρ) :
    ∃ X, ModesTour G B p e X ∧ (ρ ++ [z]) <+: X ∧ (∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c X x = longRungsUse c Y x) ∧ ∀ w, ChordsOk G B lo θ w →
      (if A then rungsRung c w (m + 1) ≤ 5 / 4 * rungsRung c lo (m + 1) ∨ 5 / 4 * rungsSide c lo true m ≤ rungsSide c w true m else 5 / 4 * rungsRung c lo (m + 1) ≤ rungsRung c w (m + 1) ∨ rungsSide c w true m ≤ 5 / 4 * rungsSide c lo true m) →
      ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ (∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c Z' x = longRungsUse c Z x) ∧
        walkWeight lo X + walkWeight lo Z' + κ / 25 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanTiesLinks (m + 1), fanTiesTerm c lo w θ X Z x) / 2 := by
  set φ : List V → ℝ := fun T => fanTiesPrice A (longRungsUse c T (none, m + 1)) (longRungsUse c T (some true, m)) (longRungsUse c T (some true, m + 1)) with hφ
  have φ0 : ∀ T, 0 ≤ φ T := fun T => (fanTies_price A _ _ _).1
  have φ1 : ∀ T, φ T ≤ if A then 1 else 3 := fun T => (fanTies_price A _ _ _).2
  have φ3 : ∀ T, φ T ≤ 3 := fun T => (φ1 T).trans (by split_ifs <;> norm_num)
  obtain ⟨X, ⟨x1, x2, x3⟩, x4⟩ := fanTies_near (P := fun T => ModesTour G B p e T ∧ (ρ ++ [z]) <+: T ∧ ∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c T x = longRungsUse c Y x) (f := fun T => walkWeight lo T + κ / 20 * φ T)
    (fun T hT => add_nonneg (fanTwoGates_nonneg (fun a b h => (hlo a b h).le) T hT.1.chain) (mul_nonneg (by linarith) (φ0 T))) ⟨hY, r1, fun _ _ => rfl⟩ (show 0 < κ / 200 by linarith)
  refine ⟨X, x1, x2, x3, fun w hw hA Z hZ => ?_⟩
  have xY := x4 Y ⟨hY, r1, fun _ _ => rfl⟩
  have mr : (none, m + 1) ∈ fanTiesLinks (m + 1) := by simp [fanTiesLinks]
  have ml : (some true, m) ∈ fanTiesLinks (m + 1) := by simp [fanTiesLinks]
  have mg : (some true, m + 1) ∈ fanTiesLinks (m + 1) := by simp [fanTiesLinks]
  have ms : (some false, m + 1) ∈ fanTiesLinks (m + 1) := by simp [fanTiesLinks]
  -- a link pays
  have pay : ∀ x ∈ fanTiesLinks (m + 1), ((longRungsUse c X x ≠ 0 ∧ longRungsUse c Z x ≠ 0) ∨ (longRungsUse c X x ≠ 0 ∧ w (oppositeEdge c x) ≤ 5 / 4 * lo (oppositeEdge c x)) ∨ (longRungsUse c Z x ≠ 0 ∧ 5 / 4 * lo (oppositeEdge c x) ≤ w (oppositeEdge c x))) →
      ∃ Z', ModesTour G B p e Z' ∧ (∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c Z' x = longRungsUse c Z x) ∧
        walkWeight lo X + walkWeight lo Z' + κ / 25 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanTiesLinks (m + 1), fanTiesTerm c lo w θ X Z x) / 2 := fun x hx h => by
    have := fanTies_pay H h1 hlo hw (fun y hy => (fanTies_links hm hy).1) hx (k1 x hx) h
    have a1 := mul_le_mul_of_nonneg_left (φ3 Y) (show 0 ≤ κ / 20 by linarith)
    have a2 := mul_nonneg (show 0 ≤ κ / 20 by linarith) (φ0 X)
    exact ⟨Z, hZ, fun _ _ => rfl, by linarith⟩
  -- the offline walk is changed
  have trade : ∀ H₁ H₂, ModesTour G B p e H₁ → ModesTour G B p e H₂ → walkWeight lo H₁ + walkWeight lo H₂ ≤ walkWeight lo X + walkWeight lo Z → FanTiesKeeps c m X H₁ → FanTiesKeeps c m Z H₂ → φ Y + φ H₁ + 1 ≤ 2 * φ X →
      ∃ Z', ModesTour G B p e Z' ∧ (∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c Z' x = longRungsUse c Z x) ∧
        walkWeight lo X + walkWeight lo Z' + κ / 25 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanTiesLinks (m + 1), fanTiesTerm c lo w θ X Z x) / 2 := fun H₁ H₂ y1 y2 y3 y4 y5 y6 => by
    have a1 := x4 H₁ ⟨y1, y4.2 ρ z x2 r2 r3, fun x hx => (y4.1 x hx).trans (x3 x hx)⟩
    have a2 := mul_le_mul_of_nonneg_left y6 (show 0 ≤ κ / 20 by linarith)
    have a3 := Finset.sum_nonneg fun x hx => fanTies_term H (by linarith : 0 ≤ θ) hw X Z (fanTies_links hm (n := m + 1) hx).1
    exact ⟨H₂, y2, y5.1, by linarith⟩
  by_cases sh : ∃ x ∈ fanTiesLinks (m + 1), longRungsUse c X x ≠ 0 ∧ longRungsUse c Z x ≠ 0
  · obtain ⟨x, hx, h⟩ := sh
    exact pay x hx (Or.inl h)
  have sh' : ∀ x ∈ fanTiesLinks (m + 1), longRungsUse c X x ≠ 0 → longRungsUse c Z x = 0 := fun x hx h => by_contra fun h' => sh ⟨x, hx, h, h'⟩
  have sh'' : ∀ x ∈ fanTiesLinks (m + 1), longRungsUse c Z x ≠ 0 → longRungsUse c X x = 0 := fun x hx h => by_contra fun h' => sh ⟨x, hx, h', h⟩
  obtain ⟨tX, tX1, tX2⟩ := fanTies_types H hm hp hpv x1
  obtain ⟨tZ, tZ1, tZ2⟩ := fanTies_types H hm hp hpv hZ
  rcases tX with gX | sX
  · have gZ := sh' _ mg gX
    have sZ := tZ.resolve_left fun h => h gZ
    have sX := sh'' _ ms sZ
    rcases tX2 sX with rX | lX
    · have rZ := sh' _ mr rX
      have lZ := (tZ1 gZ).resolve_left fun h => h rZ
      have lX := sh'' _ ml lZ
      cases A with
      | true =>
        rcases hA with hA | hA
        exacts [pay _ mr (Or.inr (Or.inl ⟨rX, hA⟩)), pay _ ml (Or.inr (Or.inr ⟨lZ, hA⟩))]
      | false =>
        obtain ⟨T, D, y1, y2, y3, ⟨-, -, y4⟩, y5, y6, y7⟩ := fanTies_swap H hm hlo hp hpv he hZ x1 rZ gZ lX sX
        refine trade D T y2 y1 (by linarith) y7 y4 ?_
        have a1 : φ D = 0 := by simp [hφ, fanTiesPrice, y5, y6]
        have a2 : φ X = 2 := by simp [hφ, fanTiesPrice, lX, gX]
        rw [a1, a2]; linarith [φ3 Y]
    · have lZ := sh' _ ml lX
      have rZ := (tZ1 gZ).resolve_right fun h => h lZ
      have rX := sh'' _ mr rZ
      obtain ⟨E, T, y1, y2, y3, ⟨y4, y5, y6⟩, -, -, y7⟩ := fanTies_both H hm hlo hp hpv he x1 hZ lX sX lZ gZ
      refine trade E T y1 y2 y3 y6 y7 ?_
      have a1 : φ E = 0 := by cases A <;> simp [hφ, fanTiesPrice, y4, y5]
      have a2 : φ X = if A then 1 else 2 := by cases A <;> simp [hφ, fanTiesPrice, rX, lX, gX]
      have := φ1 Y
      rw [a1, a2]; cases A <;> simp at this ⊢ <;> linarith
  · have sZ := sh' _ ms sX
    have gZ := tZ.resolve_right fun h => h sZ
    have gX := sh'' _ mg gZ
    rcases tX1 gX with rX | lX
    · have rZ := sh' _ mr rX
      have lZ := (tZ2 sZ).resolve_left fun h => h rZ
      have lX := sh'' _ ml lZ
      obtain ⟨E, T, y1, y2, y3, ⟨-, -, y4⟩, y5, y6, y7⟩ := fanTies_both H hm hlo hp hpv he hZ x1 lZ sZ lX gX
      refine trade T E y2 y1 (by linarith) y7 y4 ?_
      have a1 : φ T ≤ if A then 0 else 2 := by
        cases A
        · simp only [hφ, fanTiesPrice, Bool.false_eq_true, ite_false]; split_ifs <;> norm_num
        · simp [hφ, fanTiesPrice, y5, y6]
      have a2 : φ X = if A then 1 else 3 := by cases A <;> simp [hφ, fanTiesPrice, rX, lX, gX]
      have := φ1 Y
      rw [a2]; cases A <;> simp at this a1 ⊢ <;> linarith
    · have lZ := sh' _ ml lX
      have rZ := (tZ2 sZ).resolve_right fun h => h lZ
      have rX := sh'' _ mr rZ
      cases A with
      | true =>
        obtain ⟨T, D, y1, y2, y3, ⟨y4, y5, y6⟩, -, -, y7⟩ := fanTies_swap H hm hlo hp hpv he x1 hZ rX gX lZ sZ
        refine trade T D y1 y2 y3 y6 y7 ?_
        have a1 : φ T = 0 := by simp [hφ, fanTiesPrice, y4, y5]
        have a2 : φ X = 1 := by simp [hφ, fanTiesPrice, rX]
        have := φ1 Y
        rw [a1, a2]; simp at this; linarith
      | false =>
        rcases hA with hA | hA
        exacts [pay _ mr (Or.inr (Or.inr ⟨rZ, hA⟩)), pay _ ml (Or.inr (Or.inl ⟨lX, hA⟩))]

omit [DecidableEq V] in
/-- **Where the robot looks**: the first visit of `c true m` or `c false (m + 1)`.  It comes before `c true (m + 1)` and before the gap. -/
theorem fanTies_first (H : RungsLadder G B K c) (hm : m + 1 < K) : ∀ (Y : List V) (p : V), Y.head? = some p → Y.IsChain (BranchLink G B) → fanTiesLeft c (m + 1) p → p ≠ c true (m + 1) → c true m ∈ Y →
    ∃ ρ z, (ρ ++ [z]) <+: Y ∧ (z = c true m ∨ z = c false (m + 1)) ∧ (∀ x ∈ ρ, x ≠ c true m ∧ x ≠ c false (m + 1)) ∧ ∀ x ∈ ρ ++ [z], fanTiesLeft c (m + 1) x ∧ x ≠ c true (m + 1)
  | [], _, h, _, _, _, _ => by simp at h
  | x :: t, p, h, hc, hp, hpv, hb => by
    obtain rfl : x = p := by simpa using h
    by_cases hx : x = c true m ∨ x = c false (m + 1)
    · exact ⟨[], x, ⟨t, rfl⟩, hx, by simp, fun y hy => by simp at hy; rw [hy]; exact ⟨hp, hpv⟩⟩
    · push Not at hx
      cases t with
      | nil => exact absurd (List.mem_singleton.1 hb).symm hx.1
      | cons y t' =>
        obtain ⟨hl, hc'⟩ := List.isChain_cons_cons.1 hc
        have hb' : c true m ∈ y :: t' := (List.mem_cons.1 hb).resolve_left fun h => hx.1 h.symm
        obtain ⟨f, i, hi, rfl⟩ := hp
        obtain ⟨f', j, hj, rfl⟩ := (H.mem y).1 hl.2.2
        have hi1 : i ≤ m := by
          by_contra h'
          obtain rfl : i = m + 1 := by omega
          cases f
          exacts [hx.2 rfl, hpv rfl]
        have hi2 : i = m → f = false := fun h' => by
          cases f
          · rfl
          · exact absurd (by rw [h']) hx.1
        have hy : fanTiesLeft c (m + 1) (c f' j) ∧ c f' j ≠ c true (m + 1) := by
          rcases H.link_cases (by omega) hj hl with ⟨-, rfl⟩ | ⟨rfl, h3⟩
          · exact ⟨⟨_, _, hi, rfl⟩, fun h' => by have := (H.inj _ _ _ _ hj hm.le h').2; omega⟩
          · refine ⟨⟨_, j, by omega, rfl⟩, fun h' => ?_⟩
            obtain ⟨h4, h5⟩ := H.inj _ _ _ _ hj hm.le h'
            have := hi2 (by omega)
            rw [h4] at this; exact absurd this (by simp)
        obtain ⟨ρ, z, a1, a2, a3, a4⟩ := fanTies_first H hm (c f' j :: t') _ rfl hc' hy.1 hy.2 hb'
        refine ⟨c f i :: ρ, z, List.cons_prefix_cons.2 ⟨rfl, a1⟩, a2, fun v hv => ?_, fun v hv => ?_⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [hx, a3 v hv]
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [⟨⟨f, i, hi, rfl⟩, hpv⟩, a4 v hv]

/-- **One gap.**  The robot follows `Y` up to a node `z` where it sees the rung before the gap or the long link before this rung, and then one of two tours.  Nothing is asked of the ladder except the lower ends of the four links at the gap. -/
theorem fanTies_stage (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : p ≠ c true n) (he : ¬ fanTiesLeft c n e) (hκ : 0 < κ)
    (k1 : ∀ x ∈ fanTiesLinks n, κ ≤ lo (oppositeEdge c x)) {Y : List V} (hY : ModesTour G B p e Y) {π : List V} (p1 : π <+: Y) (p2 : ∀ x ∈ π, fanTiesLeft c n x ∧ x ≠ c false n ∧ (1 ≤ n → x ≠ c true (n - 1))) :
    ∃ (D : (Sym2 V → ℝ) → Prop) (ρ X X' : List V), π <+: ρ ∧ (∀ x ∈ ρ, fanTiesLeft c n x) ∧ (∀ w w' : Sym2 V → ℝ, (∀ E, (∃ x ∈ ρ, x ∈ E) → w E = w' E) → D w → D w') ∧
      (∀ T, T = X ∨ T = X' → ModesTour G B p e T ∧ ρ <+: T ∧ ∀ x : Option Bool × ℕ, x.2 + 1 < n → longRungsUse c T x = longRungsUse c Y x) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ T, (D w ∧ T = X ∨ ¬ D w ∧ T = X') → ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ (∀ x : Option Bool × ℕ, x.2 + 1 < n → longRungsUse c Z' x = longRungsUse c Z x) ∧
        walkWeight lo T + walkWeight lo Z' + κ / 25 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanTiesLinks n, fanTiesTerm c lo w θ T Z x) / 2 := by
  cases n with
  | zero =>
    refine ⟨fun _ => True, π, Y, Y, List.prefix_refl _, fun x hx => (p2 x hx).1, fun _ _ _ h => h, fun T hT => ?_, fun w hw T hT Z hZ => ?_⟩
    · obtain rfl : T = Y := by rcases hT with h | h <;> exact h
      exact ⟨hY, p1, fun _ _ => rfl⟩
    · obtain rfl : T = Y := by rcases hT with h | h <;> exact h.2
      refine ⟨Z, hZ, fun _ _ => rfl, ?_⟩
      have : ∃ x ∈ fanTiesLinks 0, longRungsUse c T x ≠ 0 ∧ longRungsUse c Z x ≠ 0 := by
        by_contra h
        have h' : ∀ x ∈ fanTiesLinks 0, longRungsUse c T x = 0 ∨ longRungsUse c Z x = 0 := fun x hx => by by_contra h2; push Not at h2; exact h ⟨x, hx, h2⟩
        have hs : ∀ a, (some a, 0) ∈ fanTiesLinks 0 := fun a => by cases a <;> simp [fanTiesLinks]
        obtain ⟨a, ha⟩ := longRungs_gap H hY hn
        obtain ⟨b, hb⟩ := longRungs_gap H hZ hn
        have a1 := longRungs_rung H hY (Nat.zero_le K) (fun i hi => by omega) fun _ => ⟨b, (h' _ (hs b)).resolve_right hb⟩
        have a2 := longRungs_rung H hZ (Nat.zero_le K) (fun i hi => by omega) fun _ => ⟨a, (h' _ (hs a)).resolve_left ha⟩
        exact (h' (none, 0) (by simp [fanTiesLinks])).elim a1 a2
      obtain ⟨x, hx, h⟩ := this
      have := fanTies_pay H h1 hlo hw (fun y hy => (fanTies_links hn hy).1) hx (k1 x hx) (Or.inl h)
      linarith
  | succ m =>
    obtain ⟨ρ, z, a1, a2, a3, a4⟩ := fanTies_first H hn Y p hY.head hY.chain hp hpv ((hY.mem _).2 (H.node true (by omega)))
    have r3 : c true m ∉ ρ := fun h => (a3 _ h).1 rfl
    obtain ⟨X, x1, x2, x3, x4⟩ := fanTies_state H h1 hlo hn hp hpv he hκ k1 true hY a1 a4 r3
    obtain ⟨X', y1, y2, y3, y4⟩ := fanTies_state H h1 hlo hn hp hpv he hκ k1 false hY a1 a4 r3
    have low : ∀ {T T' : List V}, (∀ x : Option Bool × ℕ, x.2 < m → longRungsUse c T x = longRungsUse c T' x) → ∀ x : Option Bool × ℕ, x.2 + 1 < m + 1 → longRungsUse c T x = longRungsUse c T' x := fun h x hx => h x (by omega)
    refine ⟨fun w => if z = c true m then 5 / 4 * rungsSide c lo true m ≤ rungsSide c w true m else rungsRung c w (m + 1) ≤ 5 / 4 * rungsRung c lo (m + 1), ρ ++ [z], X, X', ?_, fun x hx => (a4 x hx).1, fun w w' h => ?_, fun T hT => ?_, fun w hw T hT Z hZ => ?_⟩
    · rcases List.prefix_or_prefix_of_prefix p1 a1 with h | h
      · exact h
      · obtain ⟨-, h2, h3⟩ := p2 z (h.subset (by simp))
        rcases a2 with h4 | h4
        exacts [absurd h4 (h3 (by omega)), absurd h4 h2]
    · by_cases hz : z = c true m
      · have : rungsSide c w true m = rungsSide c w' true m := h _ ⟨z, by simp, by rw [hz]; exact Sym2.mem_mk_left _ _⟩
        simp only [ite_eq_left hz, this]; exact id
      · have : rungsRung c w (m + 1) = rungsRung c w' (m + 1) := h _ ⟨z, by simp, by rw [a2.resolve_left hz]; exact Sym2.mem_mk_left _ _⟩
        simp only [ite_eq_right hz, this]; exact id
    · rcases hT with rfl | rfl
      exacts [⟨x1, x2, low x3⟩, ⟨y1, y2, low y3⟩]
    · rcases hT with ⟨hD, rfl⟩ | ⟨hD, rfl⟩
      · obtain ⟨Z', z1, z2, z3⟩ := x4 w hw (by
          split_ifs at hD
          exacts [Or.inr hD, Or.inl hD]) Z hZ
        exact ⟨Z', z1, low z2, z3⟩
      · obtain ⟨Z', z1, z2, z3⟩ := y4 w hw (by
          split_ifs at hD
          exacts [Or.inr (not_le.1 hD).le, Or.inl (not_le.1 hD).le]) Z hZ
        exact ⟨Z', z1, low z2, z3⟩

/-- The uses of all links before column `q - 1` are the same. -/
def FanTiesSame (c : Bool → ℕ → V) (q : ℕ) (T T' : List V) : Prop := ∀ x : Option Bool × ℕ, x.2 + 1 < q → longRungsUse c T x = longRungsUse c T' x

/-- **A step of the plan** at the gap `n`, with changes in the columns from `q` on.  The robot has a tour `Y` and has walked `π`, which lies before column `q - 1`.  The step gives it, after some looks, a tour `X` that goes on from a longer way `ρ`, still before the gap, and that agrees with `Y` before column `q - 1`.
In the account `X` gains `γ` against every offline walk `Z`: links of `F` pay, or `Z` is changed into `Z'`, again only behind column `q - 1`.  To state this without a list of the cases that the looks can give, `Good` is any property of plans that holds for every such `X`. -/
def FanTiesStep (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (p e : V) (q n : ℕ) (F : Finset (Option Bool × ℕ)) (γ : ℝ) : Prop :=
  ∀ Y π, ModesTour G B p e Y → π <+: Y → (∀ x ∈ π, ∃ f i, i + 2 ≤ q ∧ x = c f i) → ∀ Good : (Sym2 V → ℝ) → List V → Prop,
    (∀ X ρ, ∀ I : (Sym2 V → ℝ) → Prop, ModesTour G B p e X → ρ <+: X → (∀ x ∈ ρ, fanTiesLeft c n x) → FanTiesSame c q X Y →
      (∀ w, ChordsOk G B lo θ w → I w → ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧
        walkWeight lo X + walkWeight lo Z' + γ ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ F, fanTiesTerm c lo w θ X Z x) / 2) →
      ∃ W, ModesOnline W ∧ (∀ w, ρ <+: W w) ∧ ∀ w, I w → Good w (W w)) →
    ∃ W, ModesOnline W ∧ (∀ w, π <+: W w) ∧ ∀ w, Good w (W w)

omit [DecidableEq V] in
/-- **A look**: the robot goes on to `ρ` and then chooses by what it has seen. -/
theorem fanTies_look {ι : Type*} (J : (Sym2 V → ℝ) → ι) {π ρ : List V} (h : π <+: ρ) (hJ : ∀ w w', (∀ E, (∃ x ∈ ρ, x ∈ E) → w E = w' E) → J w = J w') {Good : (Sym2 V → ℝ) → List V → Prop} {I : (Sym2 V → ℝ) → Prop}
    (hW : ∀ j, ∃ W, ModesOnline W ∧ (∀ w, ρ <+: W w) ∧ ∀ w, (I w ∧ J w = j) → Good w (W w)) : ∃ W, ModesOnline W ∧ (∀ w, π <+: W w) ∧ ∀ w, I w → Good w (W w) := by
  choose W w1 w2 w3 using hW
  exact ⟨fun w => W (J w) w, fanTies_online J w1 w2 hJ, fun w => h.trans (w2 _ w), fun w hI => w3 _ w ⟨hI, rfl⟩⟩

/-- **The step at one node.** -/
theorem fanTies_step_node (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : p ≠ c true n) (he : ¬ fanTiesLeft c n e) (hκ : 0 < κ)
    (k1 : ∀ x ∈ fanTiesLinks n, κ ≤ lo (oppositeEdge c x)) : FanTiesStep G B c lo θ p e n n (fanTiesLinks n) (κ / 25) := by
  classical
  intro Y π hY p1 p2 Good hG
  obtain ⟨D, ρ, X, X', b1, b2, b3, b4, b5⟩ := fanTies_stage H h1 hlo hn hp hpv he hκ k1 hY p1 fun x hx => by
    obtain ⟨f, i, hi, rfl⟩ := p2 x hx
    refine ⟨⟨f, i, by omega, rfl⟩, fun h => ?_, fun _ h => ?_⟩
    · have := (H.inj _ _ _ _ (by omega) hn.le h).2; omega
    · have := (H.inj _ _ _ _ (by omega) (by omega) h).2; omega
  obtain ⟨W, w1, w2, w3⟩ := fanTies_look (I := fun _ => True) D b1 (fun w w' h => propext ⟨b3 w w' h, b3 w' w fun E hE => (h E hE).symm⟩) (Good := Good) fun j => by
    by_cases hj : j
    · obtain ⟨W, w1, w2, w3⟩ := hG X ρ D (b4 X (Or.inl rfl)).1 (b4 X (Or.inl rfl)).2.1 b2 (b4 X (Or.inl rfl)).2.2 fun w hw hD Z hZ => b5 w hw X (Or.inl ⟨hD, rfl⟩) Z hZ
      exact ⟨W, w1, w2, fun w h => w3 w (by rw [h.2]; exact hj)⟩
    · obtain ⟨W, w1, w2, w3⟩ := hG X' ρ (fun w => ¬ D w) (b4 X' (Or.inr rfl)).1 (b4 X' (Or.inr rfl)).2.1 b2 (b4 X' (Or.inr rfl)).2.2 fun w hw hD Z hZ => b5 w hw X' (Or.inr ⟨hD, rfl⟩) Z hZ
      exact ⟨W, w1, w2, fun w h => w3 w (by rw [h.2]; exact hj)⟩
  exact ⟨W, w1, w2, fun w => w3 w trivial⟩

end Stage

/-! ## All gaps together -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {κ : ℕ → ℝ} {p e : V}

/-- **The plan for many gaps.**  The steps are made from left to right.  Against an offline walk `Z` its changes are made from right to left; each keeps all links further to the left. -/
theorem fanTies_walk {q : ℕ → ℕ} {F : ℕ → Finset (Option Bool × ℕ)} {γ : ℕ → ℝ} (S : Finset ℕ) : (∀ n ∈ S, FanTiesStep G B c lo θ p e (q n) n (F n) (γ n) ∧ q n ≤ n + 1 ∧ ∀ x ∈ F n, x.2 ≤ n) → (∀ n ∈ S, ∀ n' ∈ S, n < n' → n + 2 ≤ q n') →
    ∀ Y π, ModesTour G B p e Y → π <+: Y → (∀ n ∈ S, ∀ x ∈ π, ∃ f i, i + 2 ≤ q n ∧ x = c f i) →
    ∃ W, ModesOnline W ∧ (∀ w, π <+: W w) ∧ ∀ w, ModesTour G B p e (W w) ∧ (∀ m, (∀ n ∈ S, m ≤ q n) → FanTiesSame c m (W w) Y) ∧
      (ChordsOk G B lo θ w → ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ (∀ m, (∀ n ∈ S, m ≤ q n) → FanTiesSame c m Z' Z) ∧
        walkWeight lo (W w) + walkWeight lo Z' + ∑ n ∈ S, γ n ≤ walkWeight lo Y + walkWeight lo Z + (∑ n ∈ S, ∑ x ∈ F n, fanTiesTerm c lo w θ (W w) Z x) / 2) := by
  classical
  induction S using Finset.induction_on_min with
  | empty =>
    intro _ _ Y π hY hπ _
    exact ⟨fun _ => Y, modes_online_const Y, fun _ => hπ, fun w => ⟨hY, fun _ _ _ _ => rfl, fun _ Z hZ => ⟨Z, hZ, fun _ _ _ _ => rfl, by simp⟩⟩⟩
  | insert a s hmin ih =>
    intro hS hsep Y π hY hπ hπ'
    have ha := Finset.mem_insert_self a s
    have has : a ∉ s := fun h => lt_irrefl _ (hmin a h)
    have hsep' : ∀ n ∈ s, a + 2 ≤ q n := fun n hn => hsep a ha n (Finset.mem_insert_of_mem hn) (hmin n hn)
    obtain ⟨a1, a2, a3⟩ := hS a ha
    refine a1 Y π hY hπ (hπ' a ha) (fun w T => ModesTour G B p e T ∧ (∀ m, (∀ n ∈ insert a s, m ≤ q n) → FanTiesSame c m T Y) ∧
      (ChordsOk G B lo θ w → ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ (∀ m, (∀ n ∈ insert a s, m ≤ q n) → FanTiesSame c m Z' Z) ∧
        walkWeight lo T + walkWeight lo Z' + ∑ n ∈ insert a s, γ n ≤ walkWeight lo Y + walkWeight lo Z + (∑ n ∈ insert a s, ∑ x ∈ F n, fanTiesTerm c lo w θ T Z x) / 2)) fun X ρ I b1 b2 b3 b4 b5 => ?_
    obtain ⟨W, w1, w2, w3⟩ := ih (fun n hn => hS n (Finset.mem_insert_of_mem hn)) (fun n hn n' hn' => hsep n (Finset.mem_insert_of_mem hn) n' (Finset.mem_insert_of_mem hn')) X ρ b1 b2 fun n hn x hx => by
      obtain ⟨f, i, hi, rfl⟩ := b3 x hx
      have := hsep' n hn
      exact ⟨f, i, by omega, rfl⟩
    refine ⟨W, w1, w2, fun w hI => ?_⟩
    obtain ⟨t1, t2, t3⟩ := w3 w
    refine ⟨t1, fun m hm x hx => (t2 m (fun n hn => hm n (Finset.mem_insert_of_mem hn)) x hx).trans (b4 x (hx.trans_le (hm a ha))), fun hw Z hZ => ?_⟩
    obtain ⟨Z₂, z1, z2, z3⟩ := t3 hw Z hZ
    obtain ⟨Z', y1, y2, y3⟩ := b5 w hw hI Z₂ z1
    refine ⟨Z', y1, fun m hm x hx => (y2 x (hx.trans_le (hm a ha))).trans (z2 m (fun n hn => hm n (Finset.mem_insert_of_mem hn)) x hx), ?_⟩
    have hsum : ∑ x ∈ F a, fanTiesTerm c lo w θ X Z₂ x = ∑ x ∈ F a, fanTiesTerm c lo w θ (W w) Z x := Finset.sum_congr rfl fun x hx => by
      have := a3 x hx
      unfold fanTiesTerm
      rw [t2 (a + 2) hsep' x (by omega), z2 (a + 2) hsep' x (by omega)]
    rw [hsum] at y3
    rw [Finset.sum_insert has, Finset.sum_insert has]
    linarith

/-- **The gain of many steps.** -/
theorem fanTies_total [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : p ∈ B) (he : e ∈ B) {q : ℕ → ℕ} {F : ℕ → Finset (Option Bool × ℕ)} {γ : ℕ → ℝ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, FanTiesStep G B c lo θ p e (q n) n (F n) (γ n) ∧ q n ≤ n + 1 ∧ (∀ x ∈ F n, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ q n ≤ x.2 + 1) ∧ 0 ≤ γ n) (hsep : ∀ n ∈ S, ∀ n' ∈ S, n < n' → n + 2 ≤ q n') :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B p e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B p e Z → walkWeight w (W w) + ∑ n ∈ S, γ n ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨a, i, hi, rfl⟩ := (H.mem p).1 hp
  obtain ⟨b, k, hk, rfl⟩ := (H.mem e).1 he
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H a b hi hk) hlo
  obtain ⟨W, w1, -, w3⟩ := fanTies_walk S (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1, fun x hx => ((hS n hn).2.2.1 x hx).2.1⟩) hsep P [] hP List.nil_prefix fun _ _ x hx => absurd hx (by simp)
  refine ⟨W, w1, fun w => (w3 w).1, fun w hw Z hZ => ?_⟩
  obtain ⟨w2, -, w4⟩ := w3 w
  obtain ⟨Z', z1, -, z2⟩ := w4 hw Z hZ
  have a1 := hmin Z' z1
  have θ0 : 0 ≤ θ := by linarith
  have dis : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → Disjoint (F n) (F n') := fun n hn n' hn' hne => Finset.disjoint_left.2 fun x hx hx' => by
    have u1 := (hS n hn).2.2.1 x hx
    have u2 := (hS n' hn').2.2.1 x hx'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hsep n hn n' hn' h; omega
    · have := hsep n' hn' n hn h; omega
  have a2 : ∑ n ∈ S, ∑ x ∈ F n, fanTiesTerm c lo w θ (W w) Z x ≤ ∑ x ∈ oppositeLinks K, fanTiesTerm c lo w θ (W w) Z x := by
    rw [← Finset.sum_biUnion dis]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => fanTies_term H θ0 hw _ _ hx
    obtain ⟨n, hn, hx⟩ := Finset.mem_biUnion.1 hx
    exact ((hS n hn).2.2.1 x hx).1
  have a3 : ∑ x ∈ oppositeLinks K, fanTiesTerm c lo w θ (W w) Z x = θ * (walkWeight w Z - walkWeight lo Z) + (θ * walkWeight lo (W w) - walkWeight w (W w)) := by
    rw [fanUnevenGates_weight H w hZ, fanUnevenGates_weight H lo hZ, fanUnevenGates_weight H lo w2, fanUnevenGates_weight H w w2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold fanTiesTerm; ring
  have a4 : 0 ≤ ∑ n ∈ S, ∑ x ∈ F n, fanTiesTerm c lo w θ (W w) Z x := Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun x hx => fanTies_term H θ0 hw _ _ ((hS n hn).2.2.1 x hx).1
  have a5 : 0 ≤ ∑ n ∈ S, γ n := Finset.sum_nonneg fun n hn => (hS n hn).2.2.2
  have a6 := mul_le_mul_of_nonneg_left (show walkWeight lo (W w) + ∑ n ∈ S, γ n ≤ walkWeight lo Z + (∑ n ∈ S, ∑ x ∈ F n, fanTiesTerm c lo w θ (W w) Z x) / 2 by linarith) θ0
  have a7 := mul_le_mul_of_nonneg_right h2 a4
  have a8 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ θ by linarith) a5
  linarith

/-- **The numbers `κ n`** at a gap that the robot crosses from left to right: at most the rung before the gap, both side links of the gap, and the long link before this rung (if there is one). -/
structure FanTiesAt (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (n : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  rung : x ≤ rungsRung c lo n
  side : ∀ a, x ≤ rungsSide c lo a n
  long : 1 ≤ n → x ≤ rungsSide c lo true (n - 1)

/-- The same for a gap that the robot crosses from right to left. -/
structure FanTiesBack (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (n : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  rung : x ≤ rungsRung c lo (n + 1)
  side : ∀ a, x ≤ rungsSide c lo a n
  long : n + 1 < K → x ≤ rungsSide c lo true (n + 1)

/-- **The gain, from left to right**, for any ladder and any set of gaps between the two ends. -/
theorem fanTies_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, i ≤ n ∧ n < k ∧ (a = true → i < n) ∧ FanTiesAt K c lo n (κ n)) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ S, κ n) / 50 ≤ θ * walkWeight w Z := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | -
  · obtain ⟨W, w1, w2, w3⟩ := fanTies_total H h1 h2 hlo (H.node a hi) (H.node b hk) (q := id) (F := fanTiesLinks) (γ := fun _ => 0) ∅ (by simp) (by simp)
    exact ⟨W, w1, w2, fun w hw Z hZ => by simpa using w3 w hw Z hZ⟩
  · have at' : ∀ n ∈ S, n < K ∧ fanTiesLeft c n (c a i) ∧ c a i ≠ c true n ∧ ¬ fanTiesLeft c n (c b k) ∧ 0 < κ n ∧ ∀ x ∈ fanTiesLinks n, κ n ≤ lo (oppositeEdge c x) := fun n hn => by
      obtain ⟨a1, a2, a3, a4⟩ := hS n hn
      refine ⟨by omega, ⟨a, i, a1, rfl⟩, fun h => ?_, by rw [fanTies_left H (by omega) hk]; omega, a4.pos, fun x hx => ?_⟩
      · obtain ⟨h3, h4⟩ := H.inj _ _ _ _ hi (by omega) h
        have := a3 h3; omega
      · simp only [fanTiesLinks, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact a4.rung
        · rcases Nat.eq_zero_or_pos n with rfl | h
          exacts [a4.side true, a4.long h]
        · exact a4.side false
        · exact a4.side true
    have half : ∀ r, ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ S.filter fun n => n % 2 = r, κ n) / 25 ≤ θ * walkWeight w Z := fun r =>
      by
      obtain ⟨W, w1, w2, w3⟩ := fanTies_total H h1 h2 hlo (H.node a hi) (H.node b hk) (q := id) (F := fanTiesLinks) (γ := fun n => κ n / 25) (S.filter fun n => n % 2 = r) (fun n hn => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := at' n (Finset.mem_filter.1 hn).1
        exact ⟨fanTies_step_node H h1 hlo a1 a2 a3 a4 a5 a6, Nat.le_succ n, fun x hx => fanTies_links a1 hx, by positivity⟩) fun n hn n' hn' h => by
        have := (Finset.mem_filter.1 hn).2; have := (Finset.mem_filter.1 hn').2; dsimp only [id]; omega
      exact ⟨W, w1, w2, fun w hw Z hZ => by have := w3 w hw Z hZ; rwa [← Finset.sum_div] at this⟩
    have hsum : ∑ n ∈ S.filter (fun n => n % 2 = 0), κ n + ∑ n ∈ S.filter (fun n => n % 2 = 1), κ n = ∑ n ∈ S, κ n := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n % 2 = 0) κ]
      congr 2; ext n; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨h3, by omega⟩
    rcases le_total (∑ n ∈ S.filter (fun n => n % 2 = 0), κ n) (∑ n ∈ S.filter (fun n => n % 2 = 1), κ n) with h | h
    · obtain ⟨W, w1, w2, w3⟩ := half 1
      exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩
    · obtain ⟨W, w1, w2, w3⟩ := half 0
      exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩

end Gain

/-! ## From right to left; the class and its ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {κ : ℕ → ℝ} {g e : V}

/-- **The gain, from right to left**: the ladder is read from its other end. -/
theorem fanTies_gain_back [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, i ≤ n ∧ n < k ∧ (a = true → n + 1 < k) ∧ FanTiesBack K c lo n (κ n)) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a k) (c b i) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a k) (c b i) Z → walkWeight w (W w) + (∑ n ∈ S, κ n) / 50 ≤ θ * walkWeight w Z := by
  have h := fanTies_gain (κ := fun j => κ (K - 1 - j)) H.turn h1 h2 hlo (a := a) (b := b) (Nat.sub_le K k) (Nat.sub_le K i) (S.image fun n => K - 1 - n) fun j hj => by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨a1, a2, a3, a4⟩ := hS n hn
    have e : K - 1 - (K - 1 - n) = n := by omega
    refine ⟨by omega, by omega, fun h => by have := a3 h; omega, ?_⟩
    rw [e]
    refine ⟨a4.pos, ?_, fun f => ?_, fun h => ?_⟩
    · have := a4.rung
      simp only [rungsRung] at this ⊢
      rwa [show K - (K - 1 - n) = n + 1 by omega]
    · rw [(fanTwoGates_turned c lo f (by omega : n < K)).1]; exact a4.side f
    · rw [show K - 1 - n - 1 = K - 1 - (n + 1) by omega, (fanTwoGates_turned c lo true (by omega : n + 1 < K)).1]; exact a4.long (by omega)
  have hsum : ∑ j ∈ S.image (fun n => K - 1 - n), κ (K - 1 - j) = ∑ n ∈ S, κ n := by
    rw [Finset.sum_image fun x hx y hy hxy => by have := hS x hx; have := hS y hy; omega]
    exact Finset.sum_congr rfl fun n hn => by have := hS n hn; rw [show K - 1 - (K - 1 - n) = n by omega]
  rwa [hsum, Nat.sub_sub_self hk, Nat.sub_sub_self hi] at h

/-- **The class.**  `s` and `t` lie on the side `false`, in the columns `i ≤ k` or the other way round.  `A` holds gaps with light ways on both sides (as in `FanAnyBlocks`), `Ψ` gaps between the ends with the numbers `κ` of `FanTiesAt` or `FanTiesBack`, whichever fits the direction.  The side
`false` is at most `D` times the shorter side links; its part between the ends is light, or at most `D` times what `A` and `Ψ` give. -/
def FanTies (D : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (i k : ℕ) (A Ψ : Finset ℕ) (κ : ℕ → ℝ), RungsLadder G B K c ∧ i ≤ k ∧ k ≤ K ∧ A ⊆ Finset.range K ∧
    (∀ j ∈ A, ∀ i, i = j ∨ i = j + 1 → ∃ T, LooksWay G B (c false i) (c true i) T ∧ 500 * walkWeight lo T ≤ fanTwoGatesMin c lo j) ∧
    ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ D * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∧
    (200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∨ ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ D * (∑ j ∈ A, fanTwoGatesMin c lo j + ∑ n ∈ Ψ, κ n)) ∧
    ((g = c false i ∧ e = c false k ∧ ∀ n ∈ Ψ, i ≤ n ∧ n < k ∧ FanTiesAt K c lo n (κ n)) ∨ (g = c false k ∧ e = c false i ∧ ∀ n ∈ Ψ, i ≤ n ∧ n < k ∧ FanTiesBack K c lo n (κ n)))

/-- **A plan for the class**, with one absolute constant. -/
theorem FanTies.plan [Fintype V] [DecidableEq V] {D : ℝ} (hD : 1 ≤ D) (h : FanTies D G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ} (hη : η * (3 * 10 ^ 35 * D ^ 2) ≤ 1) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨K, c, i, k, A, Ψ, κ, H, hik, hkK, hA, hl, hs, hT, hge⟩ := h
  have hiK := hik.trans hkK
  have hg : g ∈ B := by rcases hge with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩; exacts [H.node false hiK, H.node false hkK]
  have he : e ∈ B := by rcases hge with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩; exacts [H.node false hkK, H.node false hiK]
  have D2 : D ≤ D ^ 2 := by nlinarith
  have coef : ∀ x, 0 ≤ x → x ≤ 3 * 10 ^ 35 * D ^ 2 → η * x ≤ 1 := fun x x0 x1 => by
    rcases le_total η 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h x0).trans zero_le_one
    · exact (mul_le_mul_of_nonneg_left x1 h).trans hη
  by_cases hM : 200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j
  · obtain ⟨l, l1, l2, l3, -⟩ := fanLadders_leg H false hik hkK
    obtain ⟨L, hL, hL'⟩ : ∃ L, LooksWay G B g e L ∧ walkWeight lo L = ∑ m ∈ Finset.Ico i k, rungsSide c lo false m := by
      rcases hge with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      exacts [⟨l, l1, l3 lo⟩, ⟨_, l2, by rw [looks_reverse, l3]⟩]
    obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo hL (by rw [hL']; exact hM)
    exact fanThroughGates_finish H h1 h2 hlo hg he (D := 24 * D) (by linarith) (by linarith) (modes_online_const Q) (fun _ => q1) q2 (coef _ (by positivity) (by nlinarith))
  · have hT := hT.resolve_left hM
    push Not at hM
    have sΨ : 0 ≤ ∑ n ∈ Ψ, κ n := Finset.sum_nonneg fun n hn => by rcases hge with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact (h n hn).2.2.pos.le
    have sA : 0 ≤ ∑ j ∈ A, fanTwoGatesMin c lo j := Finset.sum_nonneg fun j hj => le_min (hlo _ _ (H.side false (Finset.mem_range.1 (hA hj)))).le (hlo _ _ (H.side true (Finset.mem_range.1 (hA hj)))).le
    have key : ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + (∑ j ∈ A, fanTwoGatesMin c lo j + ∑ n ∈ Ψ, κ n) / 100 ≤ θ * walkWeight w Z := by
      rcases le_total (∑ n ∈ Ψ, κ n) (∑ j ∈ A, fanTwoGatesMin c lo j) with h | h
      · obtain ⟨W, w1, w2, w3⟩ := fanAnyBlocks_light H h1 h2 hlo hg he A hA hl
        exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩
      · rcases hge with ⟨rfl, rfl, hΨ⟩ | ⟨rfl, rfl, hΨ⟩
        · obtain ⟨W, w1, w2, w3⟩ := fanTies_gain H h1 h2 hlo (a := false) (b := false) hiK hkK Ψ fun n hn => ⟨(hΨ n hn).1, (hΨ n hn).2.1, fun h => absurd h (by simp), (hΨ n hn).2.2⟩
          exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩
        · obtain ⟨W, w1, w2, w3⟩ := fanTies_gain_back H h1 h2 hlo (a := false) (b := false) hiK hkK Ψ fun n hn => ⟨(hΨ n hn).1, (hΨ n hn).2.1, fun h => absurd h (by simp), (hΨ n hn).2.2⟩
          exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩
    obtain ⟨W, w1, w2, w3⟩ := key
    refine fanThroughGates_finish H h1 h2 hlo hg he (D := 20000 * D ^ 2) (by nlinarith) ?_ w1 w2 w3 (coef _ (by positivity) (by nlinarith))
    have a1 := mul_le_mul_of_nonneg_left hM.le (show 0 ≤ D by linarith)
    have a2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 200 * D by linarith)
    linarith

/-- **The ratio on the class**: at most `min(ϑ, 2) - η` for `5/3 ≤ ϑ ≤ 2` and `η ≤ 1 / (3 · 10³⁵ D²)`. -/
theorem fanTies_ratio {D : ℝ} (hD : 1 ≤ D) {I : Instance} (h : FanTies D I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) {η : ℝ} (hη : η * (3 * 10 ^ 35 * D ^ 2) ≤ 1) :
    ratio (fanLaddersRule η) I ≤ min I.known.vartheta 2 - η :=
  fanManyGates_rule h2 (by nlinarith [show 1 ≤ D ^ 2 from one_le_pow₀ hD]) (h.plan hD h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hη)

end Ratio

/-! ## Light blocks and heavy gaps in a row -/

section Blocks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ}

/-- **`N + 1` blocks with `N` heavy gaps between them.**  Block `b` has the columns `p b, …, q b`, any number of them, and any rungs and long links inside.  Its short links are together at most `1/400` of each heavy gap next to it.  Heavy gap `b` has the short link `μ b` and a long link that is not shorter;
`μ b` is at most `C` times the last rung before and the first rung behind the gap, and at most `C` times the long links next to these rungs. -/
structure FanTiesBlocks (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → ℕ) (μ : ℕ → ℝ) (C : ℝ) : Prop where
  first : p 0 = 0
  le : ∀ b ≤ N, p b ≤ q b
  step : ∀ b < N, p (b + 1) = q b + 1
  last : q N = K
  gap : ∀ b < N, rungsSide c lo false (q b) = μ b
  gap_long : ∀ b < N, μ b ≤ rungsSide c lo true (q b)
  light : ∀ b < N, 400 * ∑ j ∈ Finset.Ico (p b) (q b), rungsSide c lo false j ≤ μ b ∧ 400 * ∑ j ∈ Finset.Ico (p (b + 1)) (q (b + 1)), rungsSide c lo false j ≤ μ b
  rung : ∀ b < N, μ b ≤ C * rungsRung c lo (q b) ∧ μ b ≤ C * rungsRung c lo (q b + 1)
  long : ∀ b < N, (1 ≤ q b → μ b ≤ C * rungsSide c lo true (q b - 1)) ∧ (q b + 1 < K → μ b ≤ C * rungsSide c lo true (q b + 1))

/-- The blocks come one after the other. -/
theorem fanTies_order {N : ℕ} {p q : ℕ → ℕ} (h1 : ∀ b ≤ N, p b ≤ q b) (h2 : ∀ b < N, p (b + 1) = q b + 1) {b : ℕ} : ∀ b' ≤ N, b < b' → q b < p b'
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | b' + 1, h, h' => by
    have := h2 b' (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h3 | rfl
    · have := fanTies_order h1 h2 b' (by omega) h3
      have := h1 b' (by omega)
      omega
    · omega

/-- Every column lies in a block. -/
theorem fanTies_block {N : ℕ} {p q : ℕ → ℕ} (h0 : p 0 = 0) (h2 : ∀ b < N, p (b + 1) = q b + 1) {i : ℕ} : ∀ b ≤ N, i ≤ q b → ∃ β ≤ b, p β ≤ i ∧ i ≤ q β
  | 0, _, h => ⟨0, le_rfl, by omega, h⟩
  | b + 1, hb, h => by
    by_cases h3 : i ≤ q b
    · obtain ⟨β, a1, a2⟩ := fanTies_block h0 h2 b (by omega) h3
      exact ⟨β, by omega, a2⟩
    · exact ⟨b + 1, le_rfl, by rw [h2 b (by omega)]; omega, h⟩

/-- **Such ladders are in the class**, for any two ends on the side `false`, with `D = 2 C`. -/
theorem fanTies_blocks {N : ℕ} {p q : ℕ → ℕ} {μ : ℕ → ℝ} {C : ℝ} (H : RungsLadder G B K c) (F : FanTiesBlocks K c lo N p q μ C) (hN : 0 < N) (hC : 1 ≤ C) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) :
    FanTies (2 * C) G B lo (c false i) (c false k) := by
  classical
  have C0 : 0 < C := by linarith
  have pos : ∀ a j, j < K → 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have ord : ∀ {b b'}, b' ≤ N → b < b' → q b < p b' := fun h h' => fanTies_order F.le F.step _ h h'
  have qK : ∀ b < N, q b < K := fun b hb => (ord le_rfl hb).trans_le ((F.le N le_rfl).trans F.last.le)
  have qinj : ∀ b < N, ∀ b' < N, q b = q b' → b = b' := fun b hb b' hb' h => by
    rcases Nat.lt_trichotomy b b' with h' | h' | h'
    · have := ord hb'.le h'; have := F.le b' hb'.le; omega
    · exact h'
    · have := ord hb.le h'; have := F.le b hb.le; omega
  have μ0 : ∀ b < N, 0 < μ b := fun b hb => by rw [← F.gap b hb]; exact pos _ _ (qK b hb)
  have hmin : ∀ b < N, fanTwoGatesMin c lo (q b) = μ b := fun b hb => by unfold fanTwoGatesMin; rw [F.gap b hb]; exact min_eq_left (F.gap_long b hb)
  set S : ℕ → ℝ := fun x => ∑ j ∈ Finset.range x, rungsSide c lo false j with hS
  set L : ℕ → ℝ := fun b => ∑ j ∈ Finset.Ico (p b) (q b), rungsSide c lo false j with hL
  have diff : ∀ {x y}, x ≤ y → S y - S x = ∑ j ∈ Finset.Ico x y, rungsSide c lo false j := fun h => (Finset.sum_Ico_eq_sub _ h).symm
  have mono : ∀ {x y}, x ≤ y → y ≤ K → S x ≤ S y := fun h hy => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j hj _ => (pos _ _ ((Finset.mem_range.1 hj).trans_le hy)).le
  have qb : ∀ b ≤ N, q b ≤ K := fun b hb => by
    rcases hb.lt_or_eq with h | rfl
    exacts [(qK b h).le, F.last.le]
  have Sq : ∀ b ≤ N, S (q b) = S (p b) + L b := fun b hb => by have := diff (F.le b hb); linarith
  have Sp : ∀ b < N, S (p (b + 1)) = S (p b) + L b + μ b := fun b hb => by
    rw [F.step b hb, ← F.gap b hb, ← Sq b hb.le]; exact Finset.sum_range_succ _ _
  have many : ∀ β γ, β ≤ γ → γ ≤ N → S (p γ) - S (p β) ≤ 401 / 400 * ∑ b ∈ Finset.Ico β γ, μ b := fun β γ h => by
    induction γ, h using Nat.le_induction with
    | base => intro _; simp
    | succ γ h ih =>
      intro hγ
      have a1 := ih (by omega)
      have a2 := Sp γ hγ
      have a3 := (F.light γ hγ).1
      rw [Finset.sum_Ico_succ_top h]
      linarith
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have hMμ : ∑ b ∈ Finset.range N, μ b ≤ M := by
    rw [← Finset.sum_congr rfl fun b hb => hmin b (Finset.mem_range.1 hb), ← Finset.sum_image (f := fanTwoGatesMin c lo) (g := q) fun b hb b' hb' h => qinj b (Finset.mem_range.1 hb) b' (Finset.mem_range.1 hb') h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => le_min (pos _ _ (Finset.mem_range.1 hj)).le (pos _ _ (Finset.mem_range.1 hj)).le
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (qK b (Finset.mem_range.1 hb))
  have oneμ : ∀ b < N, μ b ≤ M := fun b hb => (Finset.single_le_sum (f := μ) (fun b' hb' => (μ0 b' (Finset.mem_range.1 hb')).le) (Finset.mem_range.2 hb)).trans hMμ
  have M0 : 0 ≤ M := (μ0 0 hN).le.trans (oneμ 0 hN)
  -- a block is light against a heavy gap next to it
  have light : ∀ b ≤ N, ∃ b' < N, 400 * L b ≤ μ b' := fun b hb => by
    rcases hb.lt_or_eq with h | rfl
    · exact ⟨b, h, (F.light b h).1⟩
    · obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
      exact ⟨n, by omega, (F.light n (by omega)).2⟩
  have total : S K ≤ 2 * C * M := by
    obtain ⟨b', h1, h2⟩ := light N le_rfl
    have a1 := many 0 N (Nat.zero_le _) le_rfl
    have a2 := Sq N le_rfl
    rw [F.last] at a2
    rw [F.first, show S 0 = 0 from Finset.sum_range_zero _, ← Finset.range_eq_Ico] at a1
    have a3 := oneμ b' h1
    have a4 := mul_le_mul_of_nonneg_right hC M0
    linarith
  -- the part between the ends
  have key : ∀ i k, i ≤ k → k ≤ K → ∃ Ψ : Finset ℕ, (200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ M ∨ ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ 2 * C * (∑ j ∈ (∅ : Finset ℕ), fanTwoGatesMin c lo j + ∑ n ∈ Ψ, rungsSide c lo false n / C)) ∧
      ∀ n ∈ Ψ, i ≤ n ∧ n < k ∧ FanTiesAt K c lo n (rungsSide c lo false n / C) ∧ FanTiesBack K c lo n (rungsSide c lo false n / C) := fun i k hik hk => by
    obtain ⟨β, b1, b2, b3⟩ := fanTies_block (i := i) F.first F.step N le_rfl (by rw [F.last]; omega)
    obtain ⟨γ, c1, c2, c3⟩ := fanTies_block (i := k) F.first F.step N le_rfl (by rw [F.last]; omega)
    rw [← diff hik]
    have a1 := mono b2 (hik.trans hk)
    have a2 := mono c3 (qb γ c1)
    rw [Sq γ c1] at a2
    rcases Nat.lt_trichotomy β γ with h | rfl | h
    · refine ⟨(Finset.Ico β γ).image q, Or.inr ?_, fun n hn => ?_⟩
      · have hin : ∀ b ∈ Finset.Ico β γ, b < N := fun b hb => (Finset.mem_Ico.1 hb).2.trans_le c1
        rw [Finset.sum_empty, zero_add, Finset.sum_image fun b hb b' hb' h => qinj b (hin b hb) b' (hin b' hb') h, Finset.sum_congr rfl fun b hb => by rw [F.gap b (hin b hb)], ← Finset.sum_div,
          show 2 * C * ((∑ b ∈ Finset.Ico β γ, μ b) / C) = 2 * ∑ b ∈ Finset.Ico β γ, μ b by field_simp]
        have a3 := many β γ h.le c1
        obtain ⟨n, rfl⟩ : ∃ n, γ = n + 1 := ⟨γ - 1, by omega⟩
        have a4 := (F.light n (by omega)).2
        have a5 := Finset.single_le_sum (f := μ) (fun b' hb' => (μ0 b' (hin b' hb')).le) (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : n ∈ Finset.Ico β (n + 1))
        have a6 := μ0 n (by omega)
        have a7 : 400 * L (n + 1) ≤ μ n := a4
        linarith
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hn
        obtain ⟨d1, d2⟩ := Finset.mem_Ico.1 hb
        have hbN : b < N := d2.trans_le c1
        have d3 : i ≤ q b := by
          rcases d1.lt_or_eq with h | rfl
          · have := ord hbN.le h; have := F.le b hbN.le; omega
          · exact b3
        have d4 := ord c1 d2
        have e1 : 0 < μ b / C := div_pos (μ0 b hbN) C0
        have e2 : ∀ {x}, μ b ≤ C * x → μ b / C ≤ x := fun h => (div_le_iff₀' C0).2 h
        have e3 : ∀ a, μ b / C ≤ rungsSide c lo a (q b) := fun a => (div_le_self (μ0 b hbN).le hC).trans (by cases a; exacts [(F.gap b hbN).ge, F.gap_long b hbN])
        rw [F.gap b hbN]
        exact ⟨d3, by omega, ⟨e1, e2 (F.rung b hbN).1, e3, fun h => e2 ((F.long b hbN).1 h)⟩, ⟨e1, e2 (F.rung b hbN).2, e3, fun h => e2 ((F.long b hbN).2 h)⟩⟩
    · refine ⟨∅, Or.inl ?_, by simp⟩
      obtain ⟨b', h1, h2⟩ := light β b1
      have a3 := oneμ b' h1
      have a4 := μ0 b' h1
      linarith
    · have := ord b1 h; omega
  rcases le_total i k with hik | hik
  · obtain ⟨Ψ, k1, k2⟩ := key i k hik hk
    exact ⟨K, c, i, k, ∅, Ψ, _, H, hik, hk, by simp, by simp, total, k1, Or.inl ⟨rfl, rfl, fun n hn => ⟨(k2 n hn).1, (k2 n hn).2.1, (k2 n hn).2.2.1⟩⟩⟩
  · obtain ⟨Ψ, k1, k2⟩ := key k i hik hi
    exact ⟨K, c, k, i, ∅, Ψ, _, H, hik, hi, by simp, by simp, total, k1, Or.inr ⟨rfl, rfl, fun n hn => ⟨(k2 n hn).1, (k2 n hn).2.1, (k2 n hn).2.2.2⟩⟩⟩

/-- **The ratio for blocks and heavy gaps in a row**: at most `min(ϑ, 2) - 1 / (2 · 10³⁶ C²)`, whatever the number of the blocks, their lengths, their rungs and their long links are. -/
theorem fanTies_ratio_blocks {I : Instance} {K N : ℕ} {c : Bool → ℕ → Fin I.known.n} {p q : ℕ → ℕ} {μ : ℕ → ℝ} {C : ℝ} (H : RungsLadder I.known.G Finset.univ K c) (F : FanTiesBlocks K c I.known.lo N p q μ C) (hN : 0 < N) (hC : 1 ≤ C) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (hs : I.known.s = c false i) (ht : I.known.t = c false k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (2 * 10 ^ 36 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (2 * 10 ^ 36 * C ^ 2) := by
  have h := fanTies_blocks H F hN hC (fun a b hab => I.known.lo_pos _ hab.1) hi hk
  rw [← hs, ← ht] at h
  refine fanTies_ratio (by linarith) h h1 h2 ?_
  have : 0 < C ^ 2 := by positivity
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- **The instances of the brief**: `N + 1` blocks of any lengths (at least two columns), any rungs `r`, every long link in a block equal to the sum of the two rungs at its ends, short links `ε`, and `N ≥ 1` heavy gaps `μ b`, each at most `C` times the two rungs next to it.  One block and one heavy gap is
`N = 1`; the block behind the gap may be of any length too.  Any two different nodes `s` and `t` on the short side. -/
theorem fanTies_example {N K : ℕ} (hN : 0 < N) {p q : ℕ → ℕ} (a1 : p 0 = 0) (a2 : ∀ b ≤ N, p b < q b) (a3 : ∀ b < N, p (b + 1) = q b + 1) (a4 : q N = K) {r μ : ℕ → ℝ} {ε C : ℝ} (hr : ∀ i, 0 < r i) (hμ : ∀ b, 0 < μ b) (hε : 0 < ε) (hC : 1 ≤ C)
    (b1 : ∀ j, ε ≤ r j + r (j + 1)) (b2 : ∀ b < N, 400 * (((q b - p b : ℕ) : ℝ) * ε) ≤ μ b ∧ 400 * (((q (b + 1) - p (b + 1) : ℕ) : ℝ) * ε) ≤ μ b) (b3 : ∀ b < N, μ b ≤ C * r (q b) ∧ μ b ≤ C * r (q b + 1))
    {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (hne : i ≠ k) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ K c ∧ I.vartheta = θ ∧ (∀ j ≤ K, rungsRung c I.lo j = r j) ∧ (∀ b ≤ N, ∀ j, p b ≤ j → j < q b → rungsSide c I.lo true j = r j + r (j + 1) ∧ rungsSide c I.lo false j = ε) ∧
      (∀ b < N, rungsSide c I.lo true (q b) = μ b ∧ rungsSide c I.lo false (q b) = μ b) ∧ I.s = c false i ∧ I.t = c false k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (2 * 10 ^ 36 * C ^ 2))) J ≤ min θ 2 - 1 / (2 * 10 ^ 36 * C ^ 2) := by
  classical
  have ord : ∀ {b b'}, b' ≤ N → b < b' → q b < p b' := fun h h' => fanTies_order (fun b hb => (a2 b hb).le) a3 _ h h'
  have qinj : ∀ b < N, ∀ b' < N, q b = q b' → b = b' := fun b hb b' hb' h => by
    rcases Nat.lt_trichotomy b b' with h' | h' | h'
    · have := ord hb'.le h'; have := a2 b' hb'.le; omega
    · exact h'
    · have := ord hb.le h'; have := a2 b hb.le; omega
  -- the side links as functions of the gap
  obtain ⟨f, f1, f2⟩ : ∃ f : (ℕ → ℝ) → ℕ → ℝ, (∀ d, ∀ b < N, f d (q b) = μ b) ∧ ∀ d j, (∀ b < N, j ≠ q b) → f d j = d j :=
    ⟨fun d j => if h : ∃ b < N, j = q b then μ h.choose else d j, fun d b hb => by
      have h : ∃ b' < N, q b = q b' := ⟨b, hb, rfl⟩
      exact (dite_eq_left h).trans (congrArg μ (qinj b hb _ h.choose_spec.1 h.choose_spec.2).symm), fun d j h => dite_eq_right fun ⟨b, hb, h'⟩ => h b hb h'⟩
  have f3 : ∀ d, (∀ j, 0 < d j) → ∀ j, 0 < f d j := fun d hd j => by
    by_cases h : ∃ b < N, j = q b
    · obtain ⟨b, hb, rfl⟩ := h; rw [f1 d b hb]; exact hμ b
    · rw [f2 d j fun b hb h' => h ⟨b, hb, h'⟩]; exact hd j
  have inside : ∀ b ≤ N, ∀ j, p b ≤ j → j < q b → ∀ b' < N, j ≠ q b' := fun b hb j j1 j2 b' hb' h => by
    rcases Nat.lt_trichotomy b b' with h' | h' | h'
    · have := ord hb'.le h'; have := a2 b' hb'.le; omega
    · subst h'; omega
    · have := ord hb h'; omega
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := K) (r := r) (α := f fun _ => ε) (β := f fun j => r j + r (j + 1)) hr (f3 _ fun _ => hε) (fun j => by
    by_cases h : ∃ b < N, j = q b
    · obtain ⟨b, hb, rfl⟩ := h; rw [f1 _ b hb, f1 _ b hb]
    · rw [f2 _ j fun b hb h' => h ⟨b, hb, h'⟩, f2 _ j fun b hb h' => h ⟨b, hb, h'⟩]; exact b1 j) (by linarith : 1 ≤ θ) (a := false) (b := false) hi hk fun h => hne (Prod.ext_iff.1 h).2
  have qK : ∀ b ≤ N, q b ≤ K := fun b hb => by
    rcases hb.lt_or_eq with h | rfl
    · have := ord le_rfl h; have := a2 N le_rfl; omega
    · exact a4.le
  have qK' : ∀ b < N, q b + 2 ≤ K := fun b hb => by
    have := ord le_rfl hb; have := a2 N le_rfl; omega
  have c1 : ∀ b ≤ N, ∀ j, p b ≤ j → j < q b → rungsSide c I.lo true j = r j + r (j + 1) ∧ rungsSide c I.lo false j = ε := fun b hb j j1 j2 => by
    have := qK b hb
    rw [e2 j (by omega), e3 j (by omega), f2 _ j (inside b hb j j1 j2), f2 _ j (inside b hb j j1 j2)]; exact ⟨rfl, rfl⟩
  have c2 : ∀ b < N, rungsSide c I.lo true (q b) = μ b ∧ rungsSide c I.lo false (q b) = μ b := fun b hb => by
    have := qK' b hb
    rw [e2 _ (by omega), e3 _ (by omega), f1 _ b hb, f1 _ b hb]; exact ⟨rfl, rfl⟩
  have sum : ∀ b ≤ N, ∑ j ∈ Finset.Ico (p b) (q b), rungsSide c I.lo false j = ((q b - p b : ℕ) : ℝ) * ε := fun b hb => by
    rw [Finset.sum_congr rfl fun j hj => (c1 b hb j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2).2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have F : FanTiesBlocks K c I.lo N p q μ C :=
    { first := a1
      le := fun b hb => (a2 b hb).le
      step := a3
      last := a4
      gap := fun b hb => (c2 b hb).2
      gap_long := fun b hb => (c2 b hb).1.ge
      light := fun b hb => by rw [sum b hb.le, sum (b + 1) hb]; exact b2 b hb
      rung := fun b hb => by have := qK' b hb; rw [e1 _ (by omega), e1 _ (by omega)]; exact b3 b hb
      long := fun b hb => by
        have h3 := a2 b hb.le
        have h4 := a3 b hb
        have h5 := a2 (b + 1) hb
        constructor
        · intro _
          rw [(c1 b hb.le (q b - 1) (by omega) (by omega)).1, show q b - 1 + 1 = q b by omega]
          nlinarith [(b3 b hb).1, hr (q b - 1)]
        · intro _
          rw [(c1 (b + 1) hb (q b + 1) (by omega) (by omega)).1]
          nlinarith [(b3 b hb).2, hr (q b + 1 + 1)] }
  refine ⟨I, c, H, hv, e1, c1, c2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanTies_ratio_blocks (I := ⟨_, w, h'⟩) H F hN hC hi hk g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Blocks

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTies
