module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanUnevenGates
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with several much lighter gaps next to each other, a gain that does not fall with the quotients

Hub task #7656 (continues `EstimatesFanUnevenGates`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **items (1) and (2) are proved in full**: blocks of at most `k` columns joined by light gaps, for every `k`, with a gain that depends on `k` only.  Of **item (3)** only this is proved: any quotients for ladders
with at most `k` gaps, with a gain that depends on `k`.  Blocks of any length with one absolute constant are open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `m j` is the lower weight of the shorter one (`fanTwoGatesMin`).  `Ξ` is a set of gaps that matter; the columns between two of them that follow each other are a *block*.

1. **The gain** (`fanLightBlocks_gain`): if among any `k` gaps in a row one is in `Ξ` (so a block has at most `k` columns), and `m` differs at most by the factor `C` between two gaps of `Ξ` that follow each other, one online plan gains `(∑ m j over Ξ) / (2 C (10⁴ k³) ^ (3 k + 1))` against every offline walk.  **Nothing** is asked
   of the side links in the other gaps, of the rungs, of the number of gaps, or of the two ends.
2. **The class** `FanLightBlocks k C`: in addition the side `false` is together at most `C` times the `m j` of `Ξ`.  The ratio is at most `min(ϑ, 2) - 1 / (2 · 10³¹ C² (10⁴ k³) ^ (3 k + 1))` for `5/3 ≤ ϑ ≤ 2` (`fanLightBlocks_ratio`).
3. **Item (2)** (`fanLightBlocks_pattern`, `fanLightBlocks_example`): short links of length at most `v`, among any `k` in a row one of length `v`, the others of any lengths: in the class with `C = 2 k`.
4. **Item (1)** (`fanLightBlocks_example_three`): short links `1, ε, ε, 1, ε, ε, …`, beginning anywhere, any number of gaps, any `ε` in `(0, 1]`, any rungs, any long links, any two ends: ratio at most `min(θ, 2) - 10⁻⁸⁸`.
5. **A part of item (3)** (`fanLightBlocks_few`, `fanLightBlocks_example_few`): at most `k` gaps, short links of any lengths.

## Proof

*One threshold for each block.*  A block has at most `3 k` links.  So there is a number `s`, chosen from the lower weights alone, such that no link of the block has a lower weight in `(s, M s]`, `M = 10⁴ k³` (`fanLightBlocks_scale`, pigeonhole), and `s` is at least a fixed part of the gaps next to the block.  Contract the links up to `s`.
Two nodes of a group have a way of at most `2 k s` (`fanLightBlocks_way`).

*Classes.*  Two links between the same two groups are of one class; they can take each other's place by ways of at most `2 k s` (`fanLightBlocks_swap`).  A class may have more than two links.  At each link of its walk `P` between two groups the robot looks at **all** links of the class and takes the cheapest.  This answers point (i) of the
note of #7648 (the robot does not know the offline walk `Z`): all looks in the block together cost a small part of **one** link longer than `M s`.  It also answers point (ii): `fanLightBlocks_ledger` is the account for classes of any size (`fanUnevenGates_ledger` allows one partner).

*A common class* (`fanLightBlocks_common`).  If `P` and `Z` each leave out a side link in the gaps next to the block, each has a link in every cut of the block (`fanLightBlocks_span`).  Colour the classes with two colours, "touched by `P`" or not.  If there are at least two groups, some cut has links of one colour only
(`fanLightBlocks_cut`, by induction on the columns).  As `P` crosses it, its colour is "touched by `P`"; as `Z` crosses it, `P` and `Z` touch a common class.  This is the count "two disjoint spanning trees need `2 m + 2` links, the block has at most `2 m + 1` classes" of the note of #7648, for any number of columns.  So the block gains.

*A gap that matters.*  If the two nodes on each side of it are in one group of their block, its two side links are a pair with light ways, and every walk uses one of them.  If not, one of the two blocks next to it has two groups and gains, or one of the gaps next to that block has a side link that both walks use and pays (`fanLightBlocks_charge`).

## Search (evidence only, about 9 CPU-minutes, not part of any proof)

Short links `1, ε, ε` and `1, ε, ε, 1`, `s` and `t` the short ends of the first and the last column, rungs and long links over four orders of magnitude, random and then hill climbing.  The program computes, in floating point, the exact value of a **finite** game, in which the adversary picks each true weight from `{1, θ}` times the lower end
when the robot first sees it.  For the real game this is only a bound: from below for the ratio of the instance, from above for its gain.  Largest ratio found, for `ε = 1/10`, `1/100`, `0`:

| short links | instances per entry | `θ = 5/3` | `θ = 9/5` | `θ = 2` |
|---|---|---|---|---|
| `1, ε, ε` | about 1000 | `1.120`, `1.118`, `1.113` | `1.125`, `1.139`, `1.125` | `1.183`, `1.151`, `1.142` |
| `1, ε, ε, 1` | 150 to 230 | `1.272`, `1.230`, `1.220` | `1.295`, `1.222`, `1.192` | `1.313`, `1.280`, `1.293` |

## Status

"Ladder data" means: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, both ends in the ladder.

| source | Lean | status |
|---|---|---|
| (none) look at all links of a class, then take the cheapest | `fanLightBlocks_round`, `fanLightBlocks_look` | PROVED (hypotheses: the ways exist and cost at most `d`; the link itself is in the list) |
| (none) the account for classes of any size | `fanLightBlocks_ledger` | PROVED (hypotheses: `RungsLadder`, `θ ≥ 1`, lower ends `> 0`, `P` a walk of least lower weight, `0 ≤ d x` for each link `x` of the ladder, ways of at most `d x` between `x` and the links of its class, `2 (n + 2) d x ≤ ℓ x` for a class of `n` links) |
| (none) charging blocks and gaps | `fanLightBlocks_charge` | PROVED (hypotheses: each block `S b` for `b ≤ n` is at least minus a quarter of the gaps next to it; each `w b` for `b < n` is at most `T b` plus the neighbouring blocks and gaps, with the same quarter) |
| (none) instances with given rungs, short links and long links | `fanLightBlocks_instance` | PROVED (hypotheses: `r`, `α`, `β` `> 0`, `α j ≤ β j`, `1 ≤ θ`, `i, k ≤ n`, `(a, i) ≠ (b, k)`) |
| (none) a cut of one colour; a common class | `fanLightBlocks_cut`, `fanLightBlocks_common` | PROVED (hypotheses: a group leaves out no column between two of its nodes, there are two groups; for the second both sets of links meet every cut) |
| (none) groups, ways, classes, thresholds of a block | `fanLightBlocks_separate`, `fanLightBlocks_way`, `fanLightBlocks_swap`, `fanLightBlocks_scale` | PROVED (hypotheses: `RungsLadder` and a block of at most `k` columns for the second and third; positive numbers for the fourth) |
| (none) a walk connects a block | `fanLightBlocks_span` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes, an unused side link in each gap next to the block) |
| (none) the gain from the data | `fanLightBlocks_core` | PROVED (hypotheses: `FanLightBlocksData`, `1 ≤ C`, both ends in the ladder) |
| (none) the gain, any two ends | `fanLightBlocks_gain` | PROVED (hypotheses: ladder data, `1 ≤ C`, `Ξ` not empty and as in result 1) |
| (none) ratio for the class | `FanLightBlocks.plan`, `fanLightBlocks_ratio` | PROVED (hypotheses: `FanLightBlocks k C`, `1 ≤ C`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0` and `η` at most the gain) |
| (none) item (2): the ladders are in the class | `fanLightBlocks_pattern` | PROVED (hypotheses: `RungsLadder`, `0 < K`, `1 ≤ k`, lower ends `> 0`, short links at most `v` and one of any `k` in a row equal to `v`, long links at least as long as the short ones, both ends in the ladder) |
| (none) item (2): the instances | `fanLightBlocks_example` | PROVED (hypotheses: `n ≥ 1`, `m ≥ 1`, `0 < α j ≤ 1`, one of any `m` in a row equal to `1`, `r > 0`, `β j ≥ α j`, `5/3 ≤ θ ≤ 2`, `s ≠ t`) |
| (none) item (1): ratio `min(ϑ, 2) - 10⁻⁸⁸` | `fanLightBlocks_ratio_three` | PROVED (hypotheses: `FanLightBlocks 3 6`, `5/3 ≤ ϑ ≤ 2`) |
| (none) item (1): the instances | `fanLightBlocks_example_three` | PROVED (hypotheses: `n ≥ 1`, `0 < ε ≤ 1`, `r > 0`, long links at least as long as the short ones, `5/3 ≤ θ ≤ 2`, `s ≠ t`) |
| (none) part of item (3): at most `k` gaps, any quotients | `fanLightBlocks_few`, `fanLightBlocks_example_few` | PROVED (hypotheses: `RungsLadder`, `0 < K ≤ k ≤ C`, lower ends `> 0`, long links at least as long as the short ones, both ends in the ladder; for the instances `r > 0`, `5/3 ≤ θ ≤ 2`, `s ≠ t`) |
| (none) item (3): blocks of any length, one absolute constant | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Blocks of unbounded length** with a gain that does not fall with the length: here the gain falls like `(10⁴ k³) ^ (-(3 k + 1))`.  The threshold costs a factor `M` for each link of the block.
* **Gaps of `Ξ` that follow each other and differ by a large factor**, if the number of gaps is not bounded, for example `1, ε, ε², …`: the gain falls with `C`, or, with only the long ones in `Ξ`, with the length of the blocks.
* **A side `false` of more than `C` times the shorter side links in `Ξ`**: in particular ladders whose short side changes by large factors, and other gaps that are much longer than those of `Ξ` on both sides.
* `ϑ > 2` and `ϑ < 5/3`.  Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks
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

/-! ## A class of links that can take each other's place -/

section Look

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ}

omit [DecidableEq V] in
/-- The two ways of a pair, with the ends of the first link in a given order. -/
theorem fanLightBlocks_orient {E F : Sym2 V} {d : ℝ} (h : FanUnevenGatesSwap G B lo θ E F d) {p q : V} (hpq : s(p, q) = E) :
    ∃ u v A A', F = s(u, v) ∧ BranchLink G B u v ∧ LooksWay G B p u A ∧ LooksWay G B q v A' ∧ θ * walkWeight lo A ≤ d ∧ θ * walkWeight lo A' ≤ d := by
  obtain ⟨u, v, u', v', A, A', rfl, rfl, -, h4, h5, h6, h7, h8⟩ := h
  rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨u', v', A, A', rfl, h4, h5, h6, h7, h8⟩
  · exact ⟨v', u', A', A, Sym2.eq_swap, looks_symm h4, h6, h5, h8, h7⟩

omit [DecidableEq V] in
/-- A link is its own partner. -/
theorem fanLightBlocks_refl {p q : V} (h : BranchLink G B p q) {d : ℝ} (hd : 0 ≤ d) : FanUnevenGatesSwap G B lo θ s(p, q) s(p, q) d :=
  ⟨p, q, p, q, [p], [q], rfl, rfl, h, h, ⟨rfl, rfl, List.isChain_singleton _, by simpa using h.2.1⟩, ⟨rfl, rfl, List.isChain_singleton _, by simpa using h.2.2⟩, by simpa [walkWeight] using hd, by simpa [walkWeight] using hd⟩

omit [DecidableEq V] in
/-- **A round trip that sees a link of each partner**, at the price of all ways, there and back. -/
theorem fanLightBlocks_round {p q : V} (hp : p ∈ B) {d : ℝ} : ∀ L : List (Sym2 V), (∀ F ∈ L, FanUnevenGatesSwap G B lo θ s(p, q) F d) →
    ∃ T, LooksWay G B p p T ∧ (∀ F ∈ L, ∃ x ∈ T, x ∈ F) ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w T ≤ 2 * L.length * d
  | [], _ => ⟨[p], ⟨rfl, rfl, List.isChain_singleton _, by simpa using hp⟩, by simp, fun w _ => by simp [walkWeight]⟩
  | F :: L, h => by
    obtain ⟨T, t1, t2, t3⟩ := fanLightBlocks_round hp L fun E hE => h E (List.mem_cons_of_mem _ hE)
    obtain ⟨u, v, A, -, rfl, -, a1, -, a2, -⟩ := fanLightBlocks_orient (h F List.mem_cons_self) rfl
    have r := a1.glue (ladders_reverse a1)
    refine ⟨_, r.glue t1, fun E hE => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.1 hE with rfl | hE
      · exact ⟨u, (looks_glue_mem r.last t1.head u).2 (Or.inl ((looks_glue_mem a1.last (ladders_reverse a1).head u).2 (Or.inl (List.mem_of_mem_getLast? a1.last)))), by simp⟩
      · obtain ⟨x, hx, hxE⟩ := t2 E hE
        exact ⟨x, (looks_glue_mem r.last t1.head x).2 (Or.inr hx), hxE⟩
    · have := (walkWeight_le_mul (fun a b h => (hw a b h).2) A a1.chain).trans a2
      rw [looks_glue_weight w r.last t1.head, looks_glue_weight w a1.last (ladders_reverse a1).head, looks_reverse, List.length_cons]
      push_cast
      linarith [t3 w hw]

/-- **Look at all links of a class, then take the cheapest.**  `L` holds the link `pq` itself and its partners; all ways cost at most `d`. -/
theorem fanLightBlocks_look {p q : V} (hpq : BranchLink G B p q) {d : ℝ} (L : List (Sym2 V)) (h0 : s(p, q) ∈ L) (h : ∀ F ∈ L, FanUnevenGatesSwap G B lo θ s(p, q) F d) :
    ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B p q (S w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ F ∈ L, walkWeight w (S w) ≤ w F + 2 * (L.length + 1) * d := by
  obtain ⟨T, t1, t2, t3⟩ := fanLightBlocks_round (q := q) hpq.2.1 L h
  refine looks_step t1 (fun _ => 0) (Good := fun w l => ChordsOk G B lo θ w → ∀ F ∈ L, walkWeight w l ≤ w F + 2 * (L.length + 1) * d) fun ν => ?_
  obtain ⟨E, hE, hmin⟩ := L.toFinset.exists_min_image ν ⟨_, List.mem_toFinset.2 h0⟩
  have hE := List.mem_toFinset.1 hE
  obtain ⟨u, v, A, A', rfl, b1, a1, a2, a3, a4⟩ := fanLightBlocks_orient (h E hE) rfl
  have g1 := (rungs_pair b1).glue (ladders_reverse a2)
  refine ⟨fun _ => _, modes_online_const _, fun _ => a1.glue g1, fun w hs hw F hF => ?_⟩
  have e : ∀ F ∈ L, ν F = w F := fun F hF => by
    obtain ⟨x, hx, hxF⟩ := t2 F hF
    rw [← hs]; exact looks_seen hx hxF
  have m := hmin F (List.mem_toFinset.2 hF)
  rw [e _ hE, e _ hF] at m
  have c1 := (walkWeight_le_mul (fun a b h => (hw a b h).2) A a1.chain).trans a3
  have c2 := (walkWeight_le_mul (fun a b h => (hw a b h).2) A' a2.chain).trans a4
  rw [looks_glue_weight w t1.last (a1.glue g1).head, looks_glue_weight w a1.last g1.head, looks_glue_weight w (rungs_pair b1).last (ladders_reverse a2).head, rungs_pair_weight, looks_reverse]
  linarith [t3 w hw]

end Look

/-! ## The account of all links, for classes of any size -/

section Ledger

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {P : List V}

omit [DecidableEq V] in
/-- The two ends of a link are neighbours. -/
theorem fanLightBlocks_link (H : RungsLadder G B K c) {x : Option Bool × ℕ} (hx : x ∈ oppositeLinks K) : BranchLink G B (c (oppositeTail x).1 (oppositeTail x).2) (c (oppositeHead x).1 (oppositeHead x).2) := by
  obtain ⟨x, j⟩ := x
  obtain ⟨h1, h2⟩ := opposite_links.1 hx
  rcases x with _ | a
  · exact H.rung false h1
  · exact H.side a (show j < K by simpa using h2)

/-- A walk of least weight uses every link at most twice. -/
theorem fanLightBlocks_twice (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q)
    {x : Option Bool × ℕ} (hx : x ∈ oppositeLinks K) : longRungsUse c P x ≤ 2 := by
  have one : ∀ p q, p ≠ q → looksDir p q P ≤ 1 := fun p q hpq => by
    by_contra hc
    obtain ⟨h1, l', h2, h3⟩ := looks_save hP hpq (by omega)
    linarith [hmin l' h2, h3 lo, hlo p q h1]
  have hne := (fanLightBlocks_link H hx).1.ne
  have := one _ _ hne
  have := one _ _ hne.symm
  unfold longRungsUse oppositeEdge
  rw [looksDir_use hne]
  omega

omit [DecidableEq V] in
/-- The least weight of a link `x` and of the links `Cl x`. -/
noncomputable def fanLightBlocksLeast (c : Bool → ℕ → V) (Cl : Option Bool × ℕ → Finset (Option Bool × ℕ)) (w : Sym2 V → ℝ) (x : Option Bool × ℕ) : ℝ :=
  (insert x (Cl x)).inf' (Finset.insert_nonempty _ _) fun y => w (oppositeEdge c y)

/-- **The account for classes of any size.**  `Cl x` holds links that can take the place of `x`, by ways of at most `d x`; `ℓ x` is the price of looking at all of them.  The robot follows a walk `P` of least lower weight; at each link it looks at the links `Cl x` and takes the cheapest.  Every link has an
account `X`, together at most the gain: it loses at most `2 ℓ x`; and if `P` uses `x` and the offline walk uses `y`, which is `x` or can take its place, both accounts together gain `(θ - 1) lo x` minus the looks. -/
theorem fanLightBlocks_ledger (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (Cl : Option Bool × ℕ → Finset (Option Bool × ℕ)) (d ℓ : Option Bool × ℕ → ℝ)
    (h0 : ∀ x ∈ oppositeLinks K, 0 ≤ d x) (h1 : ∀ x ∈ oppositeLinks K, ∀ y ∈ Cl x, FanUnevenGatesSwap G B lo θ (oppositeEdge c x) (oppositeEdge c y) (d x)) (h2 : ∀ x ∈ oppositeLinks K, 2 * ((Cl x).card + 2) * d x ≤ ℓ x)
    (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → ∃ X : Option Bool × ℕ → ℝ,
      walkWeight w (W w) + ∑ x ∈ oppositeLinks K, X x ≤ θ * walkWeight w Z ∧ (∀ x ∈ oppositeLinks K, -(2 * ℓ x) ≤ X x) ∧
      (∀ x ∈ oppositeLinks K, longRungsUse c P x ≠ 0 → longRungsUse c Z x ≠ 0 → (θ - 1) * lo (oppositeEdge c x) - 3 * ℓ x ≤ X x) ∧
      ∀ x ∈ oppositeLinks K, ∀ y ∈ oppositeLinks K, y ∈ Cl x → x ∈ Cl y → longRungsUse c P x ≠ 0 → longRungsUse c Z y ≠ 0 → (θ - 1) * lo (oppositeEdge c x) - 3 * ℓ x - 3 * ℓ y ≤ X x + X y := by
  classical
  have hθ0 : 0 < θ := by linarith
  have oklo : ChordsOk G B lo θ lo := fun a b h => ⟨le_rfl, le_mul_of_one_le_left (hlo a b h).le hθ⟩
  set m : (Sym2 V → ℝ) → Option Bool × ℕ → ℝ := fanLightBlocksLeast c Cl with hm
  have m1 : ∀ w x, m w x ≤ w (oppositeEdge c x) := fun w x => Finset.inf'_le (fun y => w (oppositeEdge c y)) (Finset.mem_insert_self _ _)
  have m2 : ∀ w x y, y ∈ Cl x → m w x ≤ w (oppositeEdge c y) := fun w x y h => Finset.inf'_le (fun y => w (oppositeEdge c y)) (Finset.mem_insert_of_mem h)
  have l0 : ∀ x ∈ oppositeLinks K, 0 ≤ ℓ x := fun x hx => le_trans (mul_nonneg (by positivity) (h0 x hx)) (h2 x hx)
  have hplan : ∀ x ∈ oppositeLinks K, ∀ u v, BranchLink G B u v → s(u, v) = oppositeEdge c x → ∃ T, ModesOnline T ∧ (∀ w, LooksWay G B u v (T w)) ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w (T w) ≤ m w x + ℓ x := fun x hx u v huv hE => by
    obtain ⟨T, t1, t2, t3⟩ := fanLightBlocks_look (lo := lo) (θ := θ) (d := d x) huv ((insert x (Cl x)).toList.map (oppositeEdge c)) (List.mem_map.2 ⟨x, by simp, hE.symm⟩) fun F hF => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hF
      rcases Finset.mem_insert.1 (Finset.mem_toList.1 hy) with rfl | hy
      · rw [← hE]; exact fanLightBlocks_refl huv (h0 _ hx)
      · rw [hE]; exact h1 x hx y hy
    refine ⟨T, t1, t2, fun w hw => ?_⟩
    obtain ⟨y, hy, e⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty x (Cl x)) fun y => w (oppositeEdge c y)
    have t := t3 w hw _ (List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩)
    rw [List.length_map, Finset.length_toList] at t
    have e' : m w x = w (oppositeEdge c y) := e
    rw [e']
    refine t.trans (by
      have c1 : ((insert x (Cl x)).card : ℝ) ≤ (Cl x).card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      have := mul_le_mul_of_nonneg_right c1 (h0 x hx)
      linarith [h2 x hx])
  obtain ⟨W, w1, w2, w3⟩ := fanUnevenGates_replace H (fun w x => m w x + ℓ x) hplan hP
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨W', -, v2, v3⟩ := fanUnevenGates_replace H (Ok := ChordsOk G B lo θ) (fun w x => if m lo x + ℓ x ≤ lo (oppositeEdge c x) then m w x + ℓ x else w (oppositeEdge c x)) (fun x hx u v huv hE => by
    by_cases h : m lo x + ℓ x ≤ lo (oppositeEdge c x)
    · simpa only [ite_eq_left h] using hplan x hx u v huv hE
    · exact ⟨fun _ => [u, v], modes_online_const _, fun _ => rungs_pair huv, fun w _ => by rw [ite_eq_right h, rungs_pair_weight, hE]⟩) hZ
  have hcmp := (hmin _ (v2 lo)).trans (v3 lo oklo)
  rw [fanUnevenGates_weight H lo hP] at hcmp
  have hon := w3 w hw
  rw [fanUnevenGates_weight H w hZ]
  set h : Option Bool × ℕ → ℝ := fun x => if m lo x + ℓ x ≤ lo (oppositeEdge c x) then m lo x + ℓ x else lo (oppositeEdge c x) with hh
  have k1 : ∀ x, h x ≤ lo (oppositeEdge c x) := fun x => by
    simp only [hh]; split_ifs with h
    exacts [h, le_rfl]
  have k2 : ∀ x, h x ≤ m lo x + ℓ x := fun x => by
    simp only [hh]; split_ifs with h
    exacts [le_rfl, (not_le.1 h).le]
  have ok : ∀ x ∈ oppositeLinks K, lo (oppositeEdge c x) ≤ w (oppositeEdge c x) ∧ w (oppositeEdge c x) ≤ θ * lo (oppositeEdge c x) := fun x hx => hw _ _ (fanLightBlocks_link H hx)
  have cast1 : ∀ {n : ℕ}, n ≠ 0 → (1 : ℝ) ≤ n := fun h => by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  -- the part of the offline walk, and the part of the robot
  set z : Option Bool × ℕ → ℝ := fun x => θ * ((longRungsUse c Z x : ℝ) * (w (oppositeEdge c x) - h x)) with hz
  set r : Option Bool × ℕ → ℝ := fun x => (longRungsUse c P x : ℝ) * (θ * lo (oppositeEdge c x) - (m w x + ℓ x)) with hr
  have z0 : ∀ x ∈ oppositeLinks K, 0 ≤ z x ∧ (longRungsUse c Z x ≠ 0 → w (oppositeEdge c x) - h x ≤ z x) := fun x hx => by
    have a : 0 ≤ w (oppositeEdge c x) - h x := by linarith [k1 x, (ok x hx).1]
    refine ⟨mul_nonneg hθ0.le (mul_nonneg (Nat.cast_nonneg _) a), fun h' => ?_⟩
    have b := mul_le_mul_of_nonneg_right (cast1 h') a
    have := mul_le_mul_of_nonneg_right hθ (mul_nonneg (Nat.cast_nonneg (longRungsUse c Z x)) a)
    simp only [hz]; linarith
  have r0 : ∀ x ∈ oppositeLinks K, -(2 * ℓ x) ≤ r x ∧ (longRungsUse c P x ≠ 0 → θ * lo (oppositeEdge c x) - m w x - 2 * ℓ x ≤ r x) := fun x hx => by
    have a : 0 ≤ θ * lo (oppositeEdge c x) - m w x := by linarith [m1 w x, (ok x hx).2]
    have n2 : (longRungsUse c P x : ℝ) ≤ 2 := by exact_mod_cast fanLightBlocks_twice H hlo hP hmin hx
    have b := mul_le_mul_of_nonneg_right n2 (l0 x hx)
    have e : r x = (longRungsUse c P x : ℝ) * (θ * lo (oppositeEdge c x) - m w x) - (longRungsUse c P x : ℝ) * ℓ x := by simp only [hr]; ring
    refine ⟨?_, fun h' => ?_⟩
    · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c P x)) a
      linarith
    · have := mul_le_mul_of_nonneg_right (cast1 h') a
      linarith
  refine ⟨fun x => z x + r x, ?_, fun x hx => by linarith [(z0 x hx).1, (r0 x hx).1], fun x hx p1 p2 => ?_, fun x hx y hy c1 c2 p1 p2 => ?_⟩
  · have hsum : ∑ x ∈ oppositeLinks K, (z x + r x) = θ * ∑ x ∈ oppositeLinks K, (longRungsUse c Z x : ℝ) * w (oppositeEdge c x) - θ * ∑ x ∈ oppositeLinks K, (longRungsUse c Z x : ℝ) * h x +
        θ * ∑ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) * lo (oppositeEdge c x) - ∑ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) * (m w x + ℓ x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hz, hr]
      ring
    have := mul_le_mul_of_nonneg_left hcmp hθ0.le
    rw [hsum]
    linarith
  · have := (z0 x hx).2 p2
    have := (r0 x hx).2 p1
    show _ ≤ z x + r x
    linarith [k1 x, m1 w x, l0 x hx]
  · have a1 := (z0 y hy).2 p2
    have a2 := (r0 x hx).2 p1
    show _ ≤ z x + r x + (z y + r y)
    linarith [k2 y, m2 lo y x c2, m2 w x y c1, (z0 x hx).1, (r0 y hy).1, l0 x hx]

end Ledger

/-! ## A cut with links of one colour, and a common class -/

section Cut

variable {ι : Type}

/-- A side for one node with two links of different colours, such that only links of the colour `q` cross. -/
theorem fanLightBlocks_pick : ∀ a b u v q : Bool, u ≠ v → ∃ t, (a ≠ t → u = q) ∧ (b ≠ t → v = q) := by decide

/-- Of three colours two are equal. -/
theorem fanLightBlocks_colours : ∀ u v w : Bool, u ≠ w → v ≠ w → u = v := by decide

/-- One more column.  `O` holds the nodes so far, `E` the links so far; `p` is the last column, `p'` the next. -/
theorem fanLightBlocks_step (χ : Sym2 ι → Bool) (O : ι → Prop) (E : ι → ι → Prop) (hE : ∀ x y, E x y → O x ∧ O y) (p p' : Bool → ι) (hp : ∀ a, O (p a)) (hr : E (p false) (p true))
    (hsep : ∀ a, O (p' a) → ∃ b, p' a = p b) (ih : (∃ x y, O x ∧ O y ∧ x ≠ y) → ∃ (s : ι → Bool) (q : Bool), (∃ x y, O x ∧ O y ∧ s x ≠ s y) ∧ ∀ x y, E x y → s x ≠ s y → χ s(x, y) = q)
    (hne : ∃ x y, (O x ∨ ∃ a, x = p' a) ∧ (O y ∨ ∃ a, y = p' a) ∧ x ≠ y) :
    ∃ (s : ι → Bool) (q : Bool), (∃ x y, (O x ∨ ∃ a, x = p' a) ∧ (O y ∨ ∃ a, y = p' a) ∧ s x ≠ s y) ∧ (∀ x y, E x y → s x ≠ s y → χ s(x, y) = q) ∧
      (∀ a, s (p a) ≠ s (p' a) → χ s(p a, p' a) = q) ∧ (s (p' false) ≠ s (p' true) → χ s(p' false, p' true) = q) := by
  classical
  have swap : ∀ a, χ s(p' a, p' (!a)) = χ s(p' false, p' true) := fun a => by cases a <;> simp [Sym2.eq_swap]
  -- the cut around one new node
  by_cases c1 : ∃ a, ¬ O (p' a) ∧ p' a ≠ p' (!a) ∧ χ s(p a, p' a) = χ s(p' a, p' (!a))
  · obtain ⟨a, h1, h2, h3⟩ := c1
    have o : ∀ x, O x → x ≠ p' a := fun x hx h => h1 (h ▸ hx)
    refine ⟨fun x => decide (x = p' a), χ s(p a, p' a), ⟨p a, p' a, Or.inl (hp a), Or.inr ⟨a, rfl⟩, by simp [o _ (hp a)]⟩, fun x y h h' => absurd (by simp [o _ (hE x y h).1, o _ (hE x y h).2]) h', fun b hb => ?_, fun _ => by rw [h3, swap]⟩
    by_cases hab : b = a
    · rw [hab]
    · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      exact absurd (by simp [o _ (hp _), h2.symm]) hb
  push Not at c1
  -- the cut around both new nodes
  by_cases c2 : ¬ O (p' false) ∧ ¬ O (p' true) ∧ χ s(p false, p' false) = χ s(p true, p' true)
  · obtain ⟨h1, h2, h3⟩ := c2
    have o : ∀ x, O x → x ≠ p' false ∧ x ≠ p' true := fun x hx => ⟨fun h => h1 (h ▸ hx), fun h => h2 (h ▸ hx)⟩
    refine ⟨fun x => decide (x = p' false ∨ x = p' true), χ s(p false, p' false), ⟨p false, p' false, Or.inl (hp _), Or.inr ⟨_, rfl⟩, by simp [o _ (hp false)]⟩, fun x y h h' => absurd (by simp [o _ (hE x y h).1, o _ (hE x y h).2]) h', fun b _ => ?_, fun h => absurd (by simp) h⟩
    cases b
    exacts [rfl, h3.symm]
  -- otherwise the last column has two nodes, unless nothing is new
  have par : p false = p true → ∀ a b, p a = p b := fun h a b => by cases a <;> cases b <;> simp [h]
  have old : ∀ (s : ι → Bool) (q : Bool), (∀ x y, E x y → s x ≠ s y → χ s(x, y) = q) → ∀ a b, s (p a) ≠ s (p b) → χ s(p a, p b) = q := fun s q h a b hab => by
    cases a <;> cases b
    · exact absurd rfl hab
    · exact h _ _ hr hab
    · rw [Sym2.eq_swap]; exact h _ _ hr hab.symm
    · exact absurd rfl hab
  by_cases n1 : O (p' false) ∧ O (p' true)
  · have all : ∀ a, O (p' a) := fun a => by cases a; exacts [n1.1, n1.2]
    have mem : ∀ x, (O x ∨ ∃ a, x = p' a) → O x := fun x h => h.elim id fun ⟨a, h⟩ => by rw [h]; exact all a
    obtain ⟨x, y, hx, hy, hxy⟩ := hne
    obtain ⟨s, q, ⟨u, v, hu, hv, huv⟩, h⟩ := ih ⟨x, y, mem x hx, mem y hy, hxy⟩
    refine ⟨s, q, ⟨u, v, Or.inl hu, Or.inl hv, huv⟩, h, fun a ha => ?_, fun hh => ?_⟩
    · obtain ⟨b, hb⟩ := hsep a (all a)
      rw [hb] at ha ⊢; exact old s q h a b ha
    · obtain ⟨b, hb⟩ := hsep _ (all false)
      obtain ⟨b', hb'⟩ := hsep _ (all true)
      rw [hb, hb'] at hh ⊢; exact old s q h b b' hh
  have hpp : p false ≠ p true := fun h => by
    by_cases n2 : O (p' false) ∨ O (p' true)
    · obtain ⟨a, a1, a2⟩ : ∃ a, ¬ O (p' a) ∧ O (p' (!a)) := by
        rcases n2 with n | n
        · exact ⟨true, fun h => n1 ⟨n, h⟩, n⟩
        · exact ⟨false, fun h => n1 ⟨h, n⟩, n⟩
      obtain ⟨b, hb⟩ := hsep _ a2
      refine c1 a a1 (fun h' => a1 (by rw [h']; exact a2)) ?_
      rw [hb, par h b a]
      exact congrArg χ Sym2.eq_swap
    · push Not at n2
      by_cases e : p' false = p' true
      · exact c2 ⟨n2.1, n2.2, by rw [e, h]⟩
      · exact c2 ⟨n2.1, n2.2, fanLightBlocks_colours _ _ _ (c1 false n2.1 e) (by have := c1 true n2.2 (Ne.symm e); rwa [swap true] at this)⟩
  obtain ⟨s, q, ⟨u, v, hu, hv, huv⟩, h⟩ := ih ⟨_, _, hp false, hp true, hpp⟩
  have upd : ∀ x y t, ¬ O y → O x → Function.update s y t x = s x := fun x y t hy hx => Function.update_of_ne (fun h => hy (by rw [← h]; exact hx)) _ _
  by_cases n2 : O (p' false) ∨ O (p' true)
  · obtain ⟨a, a1, a2⟩ : ∃ a, ¬ O (p' a) ∧ O (p' (!a)) := by
      rcases n2 with n | n
      · exact ⟨true, fun h => n1 ⟨n, h⟩, n⟩
      · exact ⟨false, fun h => n1 ⟨h, n⟩, n⟩
    obtain ⟨b, hb⟩ := hsep _ a2
    obtain ⟨t, t1, t2⟩ := fanLightBlocks_pick (s (p a)) (s (p b)) _ _ q (c1 a a1 fun h' => a1 (by rw [h']; exact a2))
    refine ⟨Function.update s (p' a) t, q, ⟨u, v, Or.inl hu, Or.inl hv, by rwa [upd _ _ _ a1 hu, upd _ _ _ a1 hv]⟩, fun x y hxy => ?_, fun f hf => ?_, fun hh => ?_⟩
    · rw [upd _ _ _ a1 (hE x y hxy).1, upd _ _ _ a1 (hE x y hxy).2]; exact h x y hxy
    · by_cases hfa : f = a
      · subst hfa
        rw [upd _ _ _ a1 (hp _), Function.update_self] at hf
        exact t1 hf
      · obtain rfl : f = !a := by cases a <;> cases f <;> simp_all
        rw [upd _ _ _ a1 (hp _), upd _ _ _ a1 a2, hb] at hf
        rw [hb]; exact old s q h _ _ hf
    · rw [← swap a]
      refine t2 fun h' => hh ?_
      have : Function.update s (p' a) t (p' a) = Function.update s (p' a) t (p' (!a)) := by rw [Function.update_self, upd _ _ _ a1 a2, hb, h']
      cases a
      exacts [this, this.symm]
  · push Not at n2
    have e : p' false = p' true := by
      by_contra e
      exact c2 ⟨n2.1, n2.2, fanLightBlocks_colours _ _ _ (c1 false n2.1 e) (by have := c1 true n2.2 (Ne.symm e); rwa [swap true] at this)⟩
    obtain ⟨t, t1, t2⟩ := fanLightBlocks_pick (s (p false)) (s (p true)) _ _ q fun h => c2 ⟨n2.1, n2.2, h⟩
    refine ⟨Function.update s (p' false) t, q, ⟨u, v, Or.inl hu, Or.inl hv, by rwa [upd _ _ _ n2.1 hu, upd _ _ _ n2.1 hv]⟩, fun x y hxy => ?_, fun f hf => ?_, fun hh => absurd (by rw [e]) hh⟩
    · rw [upd _ _ _ n2.1 (hE x y hxy).1, upd _ _ _ n2.1 (hE x y hxy).2]; exact h x y hxy
    · cases f
      · rw [upd _ _ _ n2.1 (hp _), Function.update_self] at hf
        exact t1 hf
      · rw [← e, upd _ _ _ n2.1 (hp _), Function.update_self] at hf
        exact t2 hf

/-- The links of the columns `l, …, r` of a ladder. -/
def fanLightBlocksLinks (l r : ℕ) : Finset (Option Bool × ℕ) := (Finset.univ ×ˢ Finset.Icc l r).filter fun x => x.1 = none ∨ x.2 < r

/-- Membership. -/
theorem fanLightBlocks_links {l r : ℕ} {x : Option Bool} {j : ℕ} : (x, j) ∈ fanLightBlocksLinks l r ↔ (l ≤ j ∧ j ≤ r) ∧ (x = none ∨ j < r) := by
  simp [fanLightBlocksLinks]

/-- The class of a link, if the nodes are grouped by `ν`: the groups of its two ends. -/
def fanLightBlocksClass (ν : Bool × ℕ → ι) (x : Option Bool × ℕ) : Sym2 ι := s(ν (oppositeTail x), ν (oppositeHead x))

/-- **A cut of one colour.**  The nodes of the columns `l, …, l + n` are grouped by `ν`, such that a group never leaves out a column between two of its nodes; there are at least two groups; and the classes of links have two colours.  Then some cut that respects the groups has links of one colour only. -/
theorem fanLightBlocks_cut (ν : Bool × ℕ → ι) (χ : Sym2 ι → Bool) (l : ℕ) : ∀ n, (∀ a i b j, l ≤ j → j ≤ i → i < l + n → ν (a, i + 1) = ν (b, j) → ∃ e, ν (a, i + 1) = ν (e, i)) →
    (∃ a i b j, l ≤ i ∧ i ≤ l + n ∧ l ≤ j ∧ j ≤ l + n ∧ ν (a, i) ≠ ν (b, j)) →
    ∃ (s : ι → Bool) (q : Bool), (∃ a i b j, l ≤ i ∧ i ≤ l + n ∧ l ≤ j ∧ j ≤ l + n ∧ s (ν (a, i)) ≠ s (ν (b, j))) ∧
      ∀ x ∈ fanLightBlocksLinks l (l + n), s (ν (oppositeTail x)) ≠ s (ν (oppositeHead x)) → χ (fanLightBlocksClass ν x) = q
  | 0, _, h => by
    classical
    obtain ⟨a, i, b, j, h1, h2, h3, h4, h⟩ := h
    obtain rfl : i = l := by omega
    obtain rfl : j = i := by omega
    have hab : b = !a := by
      have : a ≠ b := fun h' => h (by rw [h'])
      revert this; cases a <;> cases b <;> simp
    subst hab
    refine ⟨fun y => decide (y = ν (a, j)), χ s(ν (false, j), ν (true, j)), ⟨a, j, !a, j, h1, h2, h3, h4, by simp [h.symm]⟩, fun x hx _ => ?_⟩
    obtain ⟨x, k⟩ := x
    obtain ⟨u1, u2⟩ := fanLightBlocks_links.1 hx
    obtain rfl : k = j := by omega
    obtain rfl : x = none := u2.resolve_right (by omega)
    rfl
  | n + 1, hs, h => by
    obtain ⟨s, q, h1, h2, h3, h4⟩ := fanLightBlocks_step χ (fun y => ∃ a i, l ≤ i ∧ i ≤ l + n ∧ y = ν (a, i)) (fun y y' => ∃ x ∈ fanLightBlocksLinks l (l + n), y = ν (oppositeTail x) ∧ y' = ν (oppositeHead x))
      (fun y y' h => by
        obtain ⟨⟨x, j⟩, hx, rfl, rfl⟩ := h
        obtain ⟨u1, u2⟩ := fanLightBlocks_links.1 hx
        rcases x with _ | a
        · exact ⟨⟨_, _, u1.1, u1.2, rfl⟩, ⟨_, _, u1.1, u1.2, rfl⟩⟩
        · have : j < l + n := by simpa using u2
          exact ⟨⟨_, _, u1.1, u1.2, rfl⟩, ⟨_, _, by show l ≤ j + 1; omega, by show j + 1 ≤ l + n; omega, rfl⟩⟩)
      (fun a => ν (a, l + n)) (fun a => ν (a, l + n + 1)) (fun a => ⟨a, _, by omega, le_rfl, rfl⟩) ⟨(none, l + n), fanLightBlocks_links.2 ⟨by omega, Or.inl rfl⟩, rfl, rfl⟩
      (fun a ⟨b, j, j1, j2, hb⟩ => hs a (l + n) b j j1 j2 (by omega) hb)
      (fun ⟨x, y, ⟨a, i, i1, i2, hx⟩, ⟨b, j, j1, j2, hy⟩, hxy⟩ => by
        obtain ⟨s, q, ⟨a', i', b', j', e1, e2, e3, e4, e5⟩, k2⟩ := fanLightBlocks_cut ν χ l n (fun a i b j h1 h2 h3 h4 => hs a i b j h1 h2 (by omega) h4) ⟨a, i, b, j, i1, i2, j1, j2, by rw [← hx, ← hy]; exact hxy⟩
        refine ⟨s, q, ⟨_, _, ⟨a', i', e1, e2, rfl⟩, ⟨b', j', e3, e4, rfl⟩, e5⟩, fun x y ⟨z, hz, h1, h2⟩ hh => ?_⟩
        subst h1 h2
        exact k2 z hz hh)
      (by
        obtain ⟨a, i, b, j, h1, h2, h3, h4, h⟩ := h
        have mem : ∀ a i, l ≤ i → i ≤ l + (n + 1) → (∃ a' i', l ≤ i' ∧ i' ≤ l + n ∧ ν (a, i) = ν (a', i')) ∨ ∃ a', ν (a, i) = ν (a', l + n + 1) := fun a i h1 h2 => by
          by_cases h : i ≤ l + n
          · exact Or.inl ⟨a, i, h1, h, rfl⟩
          · obtain rfl : i = l + n + 1 := by omega
            exact Or.inr ⟨a, rfl⟩
        exact ⟨_, _, mem a i h1 h2, mem b j h3 h4, h⟩)
    have back : ∀ y, ((∃ a i, l ≤ i ∧ i ≤ l + n ∧ y = ν (a, i)) ∨ ∃ a, y = ν (a, l + n + 1)) → ∃ a i, l ≤ i ∧ i ≤ l + (n + 1) ∧ y = ν (a, i) := fun y h => by
      rcases h with ⟨a, i, i1, i2, h⟩ | ⟨a, h⟩
      · exact ⟨a, i, i1, by omega, h⟩
      · exact ⟨a, _, by omega, by omega, h⟩
    refine ⟨s, q, ?_, fun x hx hh => ?_⟩
    · obtain ⟨y, y', hy, hy', hne⟩ := h1
      obtain ⟨a, i, i1, i2, rfl⟩ := back y hy
      obtain ⟨b, j, j1, j2, rfl⟩ := back y' hy'
      exact ⟨a, i, b, j, i1, i2, j1, j2, hne⟩
    · obtain ⟨x, j⟩ := x
      obtain ⟨u1, u2⟩ := fanLightBlocks_links.1 hx
      rcases x with _ | a
      · by_cases hj : j ≤ l + n
        · exact h2 _ _ ⟨(none, j), fanLightBlocks_links.2 ⟨⟨u1.1, hj⟩, Or.inl rfl⟩, rfl, rfl⟩ hh
        · obtain rfl : j = l + n + 1 := by omega
          exact h4 hh
      · have hj : j < l + (n + 1) := by simpa using u2
        by_cases hj' : j < l + n
        · exact h2 _ _ ⟨(some a, j), fanLightBlocks_links.2 ⟨⟨u1.1, hj'.le⟩, Or.inr hj'⟩, rfl, rfl⟩ hh
        · obtain rfl : j = l + n := by omega
          exact h3 a hh

/-- **Two connected sets of links touch a common class.**  `p` and `z` are sets of links of the columns `l, …, r`, and each has a link in every cut that respects the groups.  If there are at least two groups, a link of `p` and a link of `z` have the same class, between two different groups. -/
theorem fanLightBlocks_common (ν : Bool × ℕ → ι) {l r : ℕ} (hlr : l ≤ r) (hs : ∀ a i b j, l ≤ j → j ≤ i → i < r → ν (a, i + 1) = ν (b, j) → ∃ e, ν (a, i + 1) = ν (e, i)) (p z : Option Bool × ℕ → Prop)
    (hp : ∀ s : ι → Bool, (∃ a i b j, l ≤ i ∧ i ≤ r ∧ l ≤ j ∧ j ≤ r ∧ s (ν (a, i)) ≠ s (ν (b, j))) → ∃ x ∈ fanLightBlocksLinks l r, s (ν (oppositeTail x)) ≠ s (ν (oppositeHead x)) ∧ p x)
    (hz : ∀ s : ι → Bool, (∃ a i b j, l ≤ i ∧ i ≤ r ∧ l ≤ j ∧ j ≤ r ∧ s (ν (a, i)) ≠ s (ν (b, j))) → ∃ x ∈ fanLightBlocksLinks l r, s (ν (oppositeTail x)) ≠ s (ν (oppositeHead x)) ∧ z x)
    (hne : ∃ a i b j, l ≤ i ∧ i ≤ r ∧ l ≤ j ∧ j ≤ r ∧ ν (a, i) ≠ ν (b, j)) :
    ∃ x ∈ fanLightBlocksLinks l r, ∃ y ∈ fanLightBlocksLinks l r, p x ∧ z y ∧ fanLightBlocksClass ν x = fanLightBlocksClass ν y ∧ ν (oppositeTail x) ≠ ν (oppositeHead x) ∧ ν (oppositeTail y) ≠ ν (oppositeHead y) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hlr
  obtain ⟨s, q, h1, h2⟩ := fanLightBlocks_cut ν (fun C => decide (∃ x ∈ fanLightBlocksLinks l (l + n), p x ∧ fanLightBlocksClass ν x = C)) l n hs hne
  obtain ⟨x, x1, x2, x3⟩ := hp s h1
  obtain ⟨y, y1, y2, y3⟩ := hz s h1
  have hx := h2 x x1 x2
  have hy := h2 y y1 y2
  have t : decide (∃ x' ∈ fanLightBlocksLinks l (l + n), p x' ∧ fanLightBlocksClass ν x' = fanLightBlocksClass ν x) = true := decide_eq_true ⟨x, x1, x3, rfl⟩
  rw [← hx, t] at hy
  obtain ⟨x', a1, a2, a3⟩ := of_decide_eq_true hy
  refine ⟨x', a1, y, y1, a2, y3, a3, fun h => ?_, fun h => y2 (by rw [h])⟩
  have : (fanLightBlocksClass ν y).IsDiag := by rw [← a3]; exact Sym2.mk_isDiag_iff.2 h
  exact y2 (by rw [Sym2.mk_isDiag_iff.1 this])

end Cut

/-! ## The light links of a block, contracted -/

section Blob

/-- The nodes of the ladder, joined by the links `L`. -/
def fanLightBlocksGraph (L : Option Bool × ℕ → Prop) : SimpleGraph (Bool × ℕ) where
  Adj u v := u ≠ v ∧ ∃ x, L x ∧ ((u = oppositeTail x ∧ v = oppositeHead x) ∨ (v = oppositeTail x ∧ u = oppositeHead x))
  symm := ⟨fun _ _ ⟨h, x, h1, h2⟩ => ⟨h.symm, x, h1, h2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The nodes that are joined to `u` by links of `L`. -/
def fanLightBlocksGroup (L : Option Bool × ℕ → Prop) (u : Bool × ℕ) : Set (Bool × ℕ) := {v | (fanLightBlocksGraph L).Reachable u v}

/-- Two nodes are in the same group if links of `L` join them. -/
theorem fanLightBlocks_group {L : Option Bool × ℕ → Prop} {u v : Bool × ℕ} : fanLightBlocksGroup L u = fanLightBlocksGroup L v ↔ (fanLightBlocksGraph L).Reachable u v := by
  constructor
  · intro h
    have : v ∈ fanLightBlocksGroup L v := SimpleGraph.Reachable.refl v
    rw [← h] at this
    exact this
  · intro h
    ext z
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- A way over links of `L` leaves out no column. -/
theorem fanLightBlocks_column {L : Option Bool × ℕ → Prop} {i : ℕ} : ∀ {v u : Bool × ℕ} (_ : (fanLightBlocksGraph L).Walk v u), v.2 ≤ i → i < u.2 → ∃ e, (fanLightBlocksGraph L).Reachable v (e, i)
  | _, _, .nil, h1, h2 => absurd h1 (by omega)
  | v, _, .cons (v := v') h p, h1, h2 => by
    by_cases hv : v.2 = i
    · exact ⟨v.1, by rw [← hv]⟩
    · have : v'.2 ≤ i := by
        obtain ⟨-, ⟨x, j⟩, -, h⟩ := h
        rcases x with _ | a <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> have e1 := congrArg Prod.snd h <;> have e2 := congrArg Prod.snd h' <;> simp only [oppositeTail, oppositeHead] at e1 e2 <;> omega
      obtain ⟨e, he⟩ := fanLightBlocks_column p this h2
      exact ⟨e, h.reachable.trans he⟩

/-- A group with nodes on both sides of a column has a node in it. -/
theorem fanLightBlocks_separate {L : Option Bool × ℕ → Prop} {a b : Bool} {i j : ℕ} (hj : j ≤ i) (h : fanLightBlocksGroup L (a, i + 1) = fanLightBlocksGroup L (b, j)) : ∃ e, fanLightBlocksGroup L (a, i + 1) = fanLightBlocksGroup L (e, i) := by
  obtain ⟨p⟩ := (fanLightBlocks_group.1 h).symm
  obtain ⟨e, he⟩ := fanLightBlocks_column p hj (Nat.lt_succ_self i)
  exact ⟨e, h.trans (fanLightBlocks_group.2 he)⟩

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {l r k : ℕ} {s : ℝ}

/-- The links of the columns `l, …, r` of lower weight at most `s`. -/
def fanLightBlocksLight (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (l r : ℕ) (s : ℝ) (x : Option Bool × ℕ) : Prop := x ∈ fanLightBlocksLinks l r ∧ lo (oppositeEdge c x) ≤ s

/-- The links of a block are links of the ladder. -/
theorem fanLightBlocks_sub (hr : r ≤ K) {x : Option Bool × ℕ} (hx : x ∈ fanLightBlocksLinks l r) : x ∈ oppositeLinks K := by
  obtain ⟨x, j⟩ := x
  obtain ⟨h1, h2⟩ := fanLightBlocks_links.1 hx
  exact opposite_links.2 ⟨by omega, h2.imp_right fun h => by omega⟩

/-- The ends of the links of a block. -/
theorem fanLightBlocks_ends {x : Option Bool × ℕ} (hx : x ∈ fanLightBlocksLinks l r) : (l ≤ (oppositeTail x).2 ∧ (oppositeTail x).2 ≤ r) ∧ l ≤ (oppositeHead x).2 ∧ (oppositeHead x).2 ≤ r := by
  obtain ⟨x, j⟩ := x
  obtain ⟨h1, h2⟩ := fanLightBlocks_links.1 hx
  rcases x with _ | a
  · exact ⟨h1, h1⟩
  · have h2 : j < r := by simpa using h2
    exact ⟨h1, show l ≤ j + 1 by omega, h2⟩

/-- A block of `k` columns has at most `3 k` links. -/
theorem fanLightBlocks_card (hk : r + 1 ≤ l + k) : (fanLightBlocksLinks l r).card ≤ 3 * k := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Nat.card_Icc]
  have : (Finset.univ : Finset (Option Bool)).card = 3 := by decide
  rw [this]
  omega

/-- A walk over light links of the block is a way in the ladder, and each step costs at most `s`. -/
theorem fanLightBlocks_walk (H : RungsLadder G B K c) (hr : r ≤ K) : ∀ {u v : Bool × ℕ} (p : (fanLightBlocksGraph (fanLightBlocksLight c lo l r s)).Walk u v), l ≤ u.2 → u.2 ≤ r →
    LooksWay G B (c u.1 u.2) (c v.1 v.2) (p.support.map fun u => c u.1 u.2) ∧ walkWeight lo (p.support.map fun u => c u.1 u.2) ≤ p.length * s ∧ ∀ z ∈ p.support, l ≤ z.2 ∧ z.2 ≤ r
  | u, _, .nil, h1, h2 => by
    refine ⟨⟨rfl, rfl, List.isChain_singleton _, fun x hx => ?_⟩, by simp [walkWeight], fun z hz => ?_⟩
    · obtain rfl : x = c u.1 u.2 := by simpa using hx
      exact H.node _ (h2.trans hr)
    · obtain rfl : z = u := by simpa using hz
      exact ⟨h1, h2⟩
  | u, v, .cons (v := u') h p, h1, h2 => by
    obtain ⟨-, x, hL, hu⟩ := id h
    have hx := hL.1
    have hs := hL.2
    have b := fanLightBlocks_link H (fanLightBlocks_sub hr hx)
    have e := fanLightBlocks_ends hx
    obtain ⟨b1, b2, b3⟩ : BranchLink G B (c u.1 u.2) (c u'.1 u'.2) ∧ lo s(c u.1 u.2, c u'.1 u'.2) ≤ s ∧ l ≤ u'.2 ∧ u'.2 ≤ r := by
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨b, hs, e.2⟩
      · exact ⟨looks_symm b, by rw [Sym2.eq_swap]; exact hs, e.1⟩
    obtain ⟨w1, w2, w3⟩ := fanLightBlocks_walk H hr p b3.1 b3.2
    rw [SimpleGraph.Walk.support_cons, List.map_cons, SimpleGraph.Walk.length_cons]
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 w1.head
    refine ⟨⟨rfl, ?_, ?_, fun y hy => ?_⟩, ?_, fun z hz => ?_⟩
    · have := w1.last
      rw [ht] at this ⊢
      rw [List.getLast?_cons_cons]; exact this
    · have := w1.chain
      rw [ht] at this ⊢
      exact List.isChain_cons_cons.2 ⟨b1, this⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [b1.2.1, w1.sub y hy]
    · have e : walkWeight lo (c u.1 u.2 :: p.support.map fun u => c u.1 u.2) = lo s(c u.1 u.2, c u'.1 u'.2) + walkWeight lo (p.support.map fun u => c u.1 u.2) := by
        rw [ht]; simp only [walkWeight]
      rw [e]
      push_cast
      linarith
    · rcases List.mem_cons.1 hz with rfl | hz
      exacts [⟨h1, h2⟩, w3 z hz]

/-- **Two nodes of a group have a way of at most `2 k s`** between them. -/
theorem fanLightBlocks_way (H : RungsLadder G B K c) (hr : r ≤ K) (hk : r + 1 ≤ l + k) (hs : 0 ≤ s) {u v : Bool × ℕ} (h1 : l ≤ u.2) (h2 : u.2 ≤ r)
    (h : fanLightBlocksGroup (fanLightBlocksLight c lo l r s) u = fanLightBlocksGroup (fanLightBlocksLight c lo l r s) v) : ∃ A, LooksWay G B (c u.1 u.2) (c v.1 v.2) A ∧ walkWeight lo A ≤ 2 * k * s := by
  classical
  obtain ⟨p, hp⟩ := (fanLightBlocks_group.1 h).exists_isPath
  obtain ⟨w1, w2, w3⟩ := fanLightBlocks_walk H hr p h1 h2
  refine ⟨_, w1, w2.trans (mul_le_mul_of_nonneg_right ?_ hs)⟩
  have c1 : p.support.toFinset ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.Icc l r := fun z hz => by
    have := w3 z (List.mem_toFinset.1 hz)
    simp [this.1, this.2]
  have c2 := Finset.card_le_card c1
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support, Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_bool] at c2
  exact_mod_cast (by omega : p.length ≤ 2 * k)

/-- **Links of one class are a pair**, by ways over light links. -/
theorem fanLightBlocks_swap (H : RungsLadder G B K c) (hr : r ≤ K) (hk : r + 1 ≤ l + k) (hs : 0 ≤ s) (hθ : 0 ≤ θ) {x y : Option Bool × ℕ} (hx : x ∈ fanLightBlocksLinks l r) (hy : y ∈ fanLightBlocksLinks l r)
    (h : fanLightBlocksClass (fanLightBlocksGroup (fanLightBlocksLight c lo l r s)) x = fanLightBlocksClass (fanLightBlocksGroup (fanLightBlocksLight c lo l r s)) y) {d : ℝ} (hd : θ * (2 * k * s) ≤ d) :
    FanUnevenGatesSwap G B lo θ (oppositeEdge c x) (oppositeEdge c y) d := by
  have ex := fanLightBlocks_ends hx
  have bx := fanLightBlocks_link H (fanLightBlocks_sub hr hx)
  have by' := fanLightBlocks_link H (fanLightBlocks_sub hr hy)
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨A, a1, a2⟩ := fanLightBlocks_way H hr hk hs ex.1.1 ex.1.2 h1
    obtain ⟨A', a3, a4⟩ := fanLightBlocks_way H hr hk hs ex.2.1 ex.2.2 h2
    exact ⟨_, _, _, _, A, A', rfl, rfl, bx, by', a1, a3, (mul_le_mul_of_nonneg_left a2 hθ).trans hd, (mul_le_mul_of_nonneg_left a4 hθ).trans hd⟩
  · obtain ⟨A, a1, a2⟩ := fanLightBlocks_way H hr hk hs ex.1.1 ex.1.2 h1
    obtain ⟨A', a3, a4⟩ := fanLightBlocks_way H hr hk hs ex.2.1 ex.2.2 h2
    exact ⟨_, _, _, _, A, A', rfl, Sym2.eq_swap, bx, looks_symm by', a1, a3, (mul_le_mul_of_nonneg_left a2 hθ).trans hd, (mul_le_mul_of_nonneg_left a4 hθ).trans hd⟩

/-- **A threshold between the weights.**  Among `N` numbers there is a gap: a number `s` between `t / M ^ (N + 1)` and `t / M` such that none of them lies in `(s, M s]`. -/
theorem fanLightBlocks_scale {ι : Type} (T : Finset ι) (f : ι → ℝ) {t M : ℝ} (ht : 0 < t) (hM : 1 ≤ M) {N : ℕ} (hN : T.card ≤ N) :
    ∃ s, 0 < s ∧ t / M ^ (N + 1) ≤ s ∧ s ≤ t / M ∧ ∀ x ∈ T, f x ≤ s ∨ M * s < f x := by
  classical
  have hM0 : 0 < M := by linarith
  by_contra hc
  have h : ∀ m ∈ Finset.range (N + 1), ∃ x ∈ T, t / M ^ (m + 1) < f x ∧ f x ≤ t / M ^ m := fun m hm => by
    by_contra h'
    push Not at h'
    refine hc ⟨t / M ^ (m + 1), by positivity, ?_, ?_, fun x hx => ?_⟩
    · exact div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ hM (by have := Finset.mem_range.1 hm; omega))
    · exact div_le_div_of_nonneg_left ht.le hM0 (by simpa using pow_le_pow_right₀ hM (show 1 ≤ m + 1 by omega))
    · by_cases a : f x ≤ t / M ^ (m + 1)
      · exact Or.inl a
      · refine Or.inr (lt_of_eq_of_lt ?_ (h' x hx (not_le.1 a)))
        rw [pow_succ]; field_simp
  obtain ⟨x₀, -⟩ := h 0 (by simp)
  have : Nonempty ι := ⟨x₀⟩
  choose! x hx h1 h2 using h
  obtain ⟨m, hm, m', hm', hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (N + 1)) (t := T) (by rw [Finset.card_range]; omega) (f := x) hx
  have key : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (N + 1), x a = x b → ¬ a < b := fun a ha b hb e hab => by
    have := div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ hM (show a + 1 ≤ b from hab))
    have h3 := h1 a ha
    rw [e] at h3
    linarith [h2 b hb]
  exact (Nat.lt_or_gt_of_ne hne).elim (key m hm m' hm' e) (key m' hm' m hm e.symm)

variable [DecidableEq V] {g e : V} {P : List V}

/-- **A walk through all nodes connects a block**, if it leaves out a side link in the gap before and in the gap after it: it uses a link of the block in every cut of the block. -/
theorem fanLightBlocks_span (H : RungsLadder G B K c) (hP : ModesTour G B g e P) (hlr : l ≤ r) (hr : r ≤ K) (h1 : ∀ i, i + 1 = l → ∃ q, longRungsUse c P (some q, i) = 0) (h2 : r < K → ∃ q, longRungsUse c P (some q, r) = 0)
    (Q : Bool × ℕ → Bool) (h : ∃ a i b j, l ≤ i ∧ i ≤ r ∧ l ≤ j ∧ j ≤ r ∧ Q (a, i) ≠ Q (b, j)) : ∃ x ∈ fanLightBlocksLinks l r, Q (oppositeTail x) ≠ Q (oppositeHead x) ∧ longRungsUse c P x ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ : ∃ q, ∀ i, i + 1 = l → longRungsUse c P (some q, i) = 0 := by
    cases l with
    | zero => exact ⟨false, fun i hi => by omega⟩
    | succ j => obtain ⟨q, hq⟩ := h1 j rfl; exact ⟨q, fun i hi => by rw [show i = j by omega]; exact hq⟩
  obtain ⟨q', hq'⟩ : ∃ q, r < K → longRungsUse c P (some q, r) = 0 := by
    by_cases h : r < K
    · obtain ⟨q, hq⟩ := h2 h; exact ⟨q, fun _ => hq⟩
    · exact ⟨false, fun h' => absurd h' h⟩
  obtain ⟨F, hF⟩ : ∃ F : Bool → ℕ → Bool, ∀ a k, F a k = if k < l then Q (!q, l) else if r < k then Q (!q', r) else Q (a, k) := ⟨_, fun _ _ => rfl⟩
  have f1 : ∀ a k, k < l → F a k = Q (!q, l) := fun a k h => by rw [hF, ite_eq_left h]
  have f2 : ∀ a k, r < k → F a k = Q (!q', r) := fun a k h => by rw [hF, ite_eq_right (by omega), ite_eq_left h]
  have f3 : ∀ a k, l ≤ k → k ≤ r → F a k = Q (a, k) := fun a k h h' => by rw [hF, ite_eq_right (by omega), ite_eq_right (by omega)]
  have other : ∀ a b : Bool, a ≠ b → a = !b := by decide
  obtain ⟨a, i, b, j, i1, i2, j1, j2, hne⟩ := h
  have := longRungs_cut H (fun a k => F a k = true) hP (fun x hx => by
    obtain ⟨x, m⟩ := x
    obtain ⟨u1, u2⟩ := opposite_mem_cut.1 hx
    have u2 : F (oppositeTail (x, m)).1 (oppositeTail (x, m)).2 ≠ F (oppositeHead (x, m)).1 (oppositeHead (x, m)).2 := fun h => u2 (by rw [h])
    rw [opposite_links] at u1
    by_cases hin : (x, m) ∈ fanLightBlocksLinks l r
    · have := fanLightBlocks_ends hin
      rw [f3 _ _ this.1.1 this.1.2, f3 _ _ this.2.1 this.2.2] at u2
      exact hc _ hin u2
    rw [fanLightBlocks_links] at hin
    rcases x with _ | f
    · simp only [oppositeTail, oppositeHead] at u2
      by_cases m1 : m < l
      · exact absurd (by rw [f1 _ _ m1, f1 _ _ m1]) u2
      · have m2 : r < m := by
          by_contra h'
          exact hin ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
        exact absurd (by rw [f2 _ _ m2, f2 _ _ m2]) u2
    · have hm : m < K := by simpa using u1.2
      simp only [oppositeTail, oppositeHead] at u2
      by_cases m1 : m + 1 < l
      · exact absurd (by rw [f1 _ _ m1, f1 _ _ (by omega)]) u2
      by_cases m2 : m + 1 = l
      · have : f = q := by
          by_contra h'
          refine u2 ?_
          rw [f1 _ _ (by omega), f3 _ _ (by omega) (by omega), m2, other _ _ h']
        rw [this]; exact hq m m2
      by_cases m3 : r < m
      · exact absurd (by rw [f2 _ _ m3, f2 _ _ (by omega)]) u2
      have m4 : m = r := by
        by_contra h'
        exact hin ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩
      subst m4
      have : f = q' := by
        by_contra h'
        refine u2 ?_
        rw [f3 _ _ (by omega) le_rfl, f2 _ _ (by omega), other _ _ h']
      rw [this]; exact hq' hm) (a := a) (b := b) (i := i) (k := j) (by omega) (by omega)
  simp only [f3 a i i1 i2, f3 b j j1 j2] at this
  exact hne (Bool.eq_iff_iff.2 this)

end Blob

/-! ## The data: blocks of columns between gaps that matter -/

section Data

/-- **A ladder cut into blocks.**  The block `b ≤ n` has the columns `l b, …, r b`, at most `k` of them; the gap `b < n`, between the blocks `b` and `b + 1`, lies after the column `r b`.  `τ b` is at most both side links of this gap; `σ b` is at most the `τ` of the gaps before and after the block `b`, and at least
`1 / C` of them.  Nothing is asked of the links inside the blocks. -/
structure FanLightBlocksData {V : Type} (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (k : ℕ) (C : ℝ) (n : ℕ) (l r : ℕ → ℕ) (τ σ : ℕ → ℝ) : Prop where
  ladder : RungsLadder G B K c
  one : 5 / 3 ≤ θ
  two : θ ≤ 2
  pos : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)
  first : l 0 = 0
  next : ∀ b < n, l (b + 1) = r b + 1
  le : ∀ b ≤ n, l b ≤ r b
  last : r n = K
  size : ∀ b ≤ n, r b + 1 ≤ l b + k
  tpos : ∀ b < n, 0 < τ b
  side : ∀ b < n, ∀ a, τ b ≤ rungsSide c lo a (r b)
  spos : ∀ b ≤ n, 0 < σ b
  below : ∀ b < n, σ b ≤ τ b ∧ σ (b + 1) ≤ τ b
  above : ∀ b < n, τ b ≤ C * σ b ∧ τ b ≤ C * σ (b + 1)

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {k : ℕ} {C : ℝ} {n : ℕ} {l r : ℕ → ℕ} {τ σ : ℕ → ℝ} (D : FanLightBlocksData G B K c lo θ k C n l r τ σ)
include D

/-- Later blocks lie behind earlier ones. -/
theorem fanLightBlocks_order {b : ℕ} : ∀ b', b < b' → b' ≤ n → r b < l b'
  | 0, h, _ => by omega
  | b' + 1, h, hn => by
    have h1 := D.next b' (by omega)
    by_cases e : b = b'
    · subst e; omega
    · have := fanLightBlocks_order (b := b) b' (by omega) (by omega)
      have := D.le b' (by omega)
      omega

/-- The blocks lie in the ladder. -/
theorem fanLightBlocks_inside {b : ℕ} (hb : b ≤ n) : r b ≤ K := by
  rcases Nat.lt_or_ge b n with h | h
  · have := fanLightBlocks_order D n h le_rfl
    have := D.le n le_rfl
    have := D.last
    omega
  · obtain rfl : b = n := by omega
    exact D.last.le

/-- A gap between two blocks is a gap of the ladder. -/
theorem fanLightBlocks_between {b : ℕ} (hb : b < n) : r b < K := by
  have := D.next b hb
  have := D.le (b + 1) hb
  have := fanLightBlocks_inside D (b := b + 1) hb
  omega

/-- The number of the block of a column. -/
theorem fanLightBlocks_index : ∃ β : ℕ → ℕ, ∀ b ≤ n, ∀ i, l b ≤ i → i ≤ r b → β i = b := by
  classical
  refine ⟨fun i => if h : ∃ b ≤ n, l b ≤ i ∧ i ≤ r b then h.choose else 0, fun b hb i h1 h2 => ?_⟩
  have h : ∃ b ≤ n, l b ≤ i ∧ i ≤ r b := ⟨b, hb, h1, h2⟩
  simp only [dite_eq_left h]
  obtain ⟨e1, e2, e3⟩ := h.choose_spec
  rcases Nat.lt_trichotomy h.choose b with h' | h' | h'
  · have := fanLightBlocks_order D b h' hb; omega
  · exact h'
  · have := fanLightBlocks_order D _ h' e1; omega

omit D in
/-- The sum over the links of a block. -/
theorem fanLightBlocks_sum (X : Option Bool × ℕ → ℝ) {l r : ℕ} : ∑ x ∈ fanLightBlocksLinks l r, X x = ∑ i ∈ Finset.Ico l (r + 1), X (none, i) + ∑ i ∈ Finset.Ico l r, (X (some false, i) + X (some true, i)) := by
  have one : ∀ a : Bool, ∑ i ∈ Finset.Icc l r, (if i < r then X (some a, i) else 0) = ∑ i ∈ Finset.Ico l r, X (some a, i) := fun a => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  have e : Finset.Ico l (r + 1) = Finset.Icc l r := by ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [fanLightBlocksLinks, Finset.sum_filter, Finset.sum_product, Fintype.sum_option, Fintype.sum_bool, Finset.sum_add_distrib, ← one false, ← one true, e]
  simp [add_comm]

/-- **All links, sorted**: the links of the blocks, and the side links between them. -/
theorem fanLightBlocks_total (X : Option Bool × ℕ → ℝ) : ∑ x ∈ oppositeLinks K, X x = ∑ b ∈ Finset.range (n + 1), ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x + ∑ b ∈ Finset.range n, (X (some false, r b) + X (some true, r b)) := by
  have key : ∀ m ≤ n, ∑ x ∈ oppositeLinks (r m), X x = ∑ b ∈ Finset.range (m + 1), ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x + ∑ b ∈ Finset.range m, (X (some false, r b) + X (some true, r b)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.sum_range_one, Finset.sum_range_zero, add_zero, fanLightBlocks_sum X, fanUnevenGates_sum, D.first, Finset.range_eq_Ico, Finset.range_eq_Ico]
    | succ m ih =>
      intro hm
      have h1 := D.next m hm
      have h2 := D.le (m + 1) hm
      rw [Finset.sum_range_succ _ (m + 1), fanLightBlocks_sum X (l := l (m + 1)) (r := r (m + 1))]
      have ih := ih (by omega)
      rw [fanUnevenGates_sum] at ih ⊢
      rw [← Finset.sum_range_add_sum_Ico (fun i => X (none, i)) (show r m + 1 ≤ r (m + 1) + 1 by omega), ← Finset.sum_range_add_sum_Ico (fun i => X (some false, i) + X (some true, i)) (show r m + 1 ≤ r (m + 1) by omega),
        Finset.sum_range_succ (fun i => X (some false, i) + X (some true, i)) (r m), h1, Finset.sum_range_succ (fun b => X (some false, r b) + X (some true, r b)) m]
      linarith
  rw [← key n le_rfl, D.last]

end Data

/-! ## The gain -/

section Gain

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {k : ℕ} {C : ℝ} {n : ℕ} {l r : ℕ → ℕ} {τ σ : ℕ → ℝ} {g e : V}

/-- The factor between two thresholds: `10⁴ k³`. -/
noncomputable def fanLightBlocksStep (k : ℕ) : ℝ := 10 ^ 4 * (k : ℝ) ^ 3

/-- **Charging.**  Blocks `S b`, `b ≤ n`, and gaps `T b`, `b < n`.  Each block may lose a little, but not more than an eighth of a gap that pays; and each gap pays itself, or one of the two blocks next to it pays or lies next to a gap that pays. -/
theorem fanLightBlocks_charge (n : ℕ) (S T w : ℕ → ℝ) (hS : ∀ b ≤ n, 0 ≤ S b + ((if b < n then T b else 0) + if 0 < b then T (b - 1) else 0) / 4)
    (h : ∀ b < n, w b ≤ T b + (S b + ((if b < n then T b else 0) + if 0 < b then T (b - 1) else 0) / 4) + (S (b + 1) + ((if b + 1 < n then T (b + 1) else 0) + if 0 < b + 1 then T (b + 1 - 1) else 0) / 4)) :
    (∑ b ∈ Finset.range n, w b) / 2 ≤ ∑ b ∈ Finset.range (n + 1), S b + ∑ b ∈ Finset.range n, T b := by
  set A : ℕ → ℝ := fun b => S b + ((if b < n then T b else 0) + if 0 < b then T (b - 1) else 0) / 4 with hA
  have e1 : ∑ b ∈ Finset.range (n + 1), A b = ∑ b ∈ Finset.range (n + 1), S b + (∑ b ∈ Finset.range n, T b) / 2 := by
    have a1 : ∑ b ∈ Finset.range (n + 1), (if b < n then T b else 0) = ∑ b ∈ Finset.range n, T b := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), add_zero]
      exact Finset.sum_congr rfl fun b hb => ite_eq_left (Finset.mem_range.1 hb)
    have a2 : ∑ b ∈ Finset.range (n + 1), (if 0 < b then T (b - 1) else 0) = ∑ b ∈ Finset.range n, T b := by
      rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
      exact Finset.sum_congr rfl fun b _ => by simp
    simp only [hA]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, a1, a2]
    ring
  have h1 : ∑ b ∈ Finset.range n, w b ≤ ∑ b ∈ Finset.range n, (T b + A b + A (b + 1)) := Finset.sum_le_sum fun b hb => h b (Finset.mem_range.1 hb)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have a0 : 0 ≤ A 0 := hS 0 (Nat.zero_le n)
  have an : 0 ≤ A n := hS n le_rfl
  have h2 : ∑ b ∈ Finset.range n, A b ≤ ∑ b ∈ Finset.range (n + 1), A b := by rw [Finset.sum_range_succ]; linarith
  have h3 : ∑ b ∈ Finset.range n, A (b + 1) ≤ ∑ b ∈ Finset.range (n + 1), A b := by rw [Finset.sum_range_succ' _ n]; linarith
  linarith

variable [DecidableEq V]

/-- **The gain, from the data.**  One online plan gains `1 / (2 C (10⁴ k³) ^ (3 k + 1))` of the sum of `τ` over the gaps between the blocks, against every offline walk; `g` and `e` are any two nodes. -/
theorem fanLightBlocks_core [Fintype V] (D : FanLightBlocksData G B K c lo θ k C n l r τ σ) (hC : 1 ≤ C) (hg : g ∈ B) (he : e ∈ B) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + (∑ b ∈ Finset.range n, τ b) / (2 * C * fanLightBlocksStep k ^ (3 * k + 1)) ≤ θ * walkWeight w Z := by
  classical
  have H := D.ladder
  have hθ := D.one
  have hθ2 := D.two
  have hC0 : 0 < C := by linarith
  have hk : 1 ≤ k := by have := D.size 0 (Nat.zero_le _); have := D.le 0 (Nat.zero_le _); omega
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have k3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
  set M : ℝ := fanLightBlocksStep k with hM
  have M1 : 10 ^ 4 ≤ M := by rw [hM, fanLightBlocksStep]; linarith
  have M0 : 0 < M := by linarith
  -- one threshold for each block
  choose! s s0 s1 s2 s3 using fun (b : ℕ) (hb : b ≤ n) => fanLightBlocks_scale (fanLightBlocksLinks (l b) (r b)) (fun x => lo (oppositeEdge c x)) (D.spos b hb) (by linarith : 1 ≤ M) (fanLightBlocks_card (D.size b hb))
  have s4 : ∀ b ≤ n, 10 ^ 4 * ((k : ℝ) ^ 3 * s b) ≤ σ b := fun b hb => by
    have := (le_div_iff₀ M0).1 (s2 b hb)
    rw [hM, fanLightBlocksStep] at this
    linarith
  have q1 : ∀ b ≤ n, s b ≤ k * s b := fun b hb => le_mul_of_one_le_left (s0 b hb).le k1
  have q2 : ∀ b ≤ n, (k : ℝ) * s b ≤ (k : ℝ) ^ 2 * s b := fun b hb => mul_le_mul_of_nonneg_right k2 (s0 b hb).le
  have q3 : ∀ b ≤ n, (k : ℝ) ^ 2 * s b ≤ (k : ℝ) ^ 3 * s b := fun b hb => mul_le_mul_of_nonneg_right k3 (s0 b hb).le
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Bool × ℕ → Set (Bool × ℕ), ∀ b, u b = fanLightBlocksGroup (fanLightBlocksLight c lo (l b) (r b) (s b)) := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := fanLightBlocks_index D
  -- links between two groups of a block, and gaps whose two side links are a pair
  obtain ⟨hv, hhv⟩ : ∃ hv : ℕ → Option Bool × ℕ → Prop, ∀ b x, hv b x ↔ b ≤ n ∧ x ∈ fanLightBlocksLinks (l b) (r b) ∧ u b (oppositeTail x) ≠ u b (oppositeHead x) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨gp, hgp⟩ : ∃ gp : ℕ → Option Bool × ℕ → Prop, ∀ b x, gp b x ↔ (b < n ∧ u b (false, r b) = u b (true, r b) ∧ u (b + 1) (false, r b + 1) = u (b + 1) (true, r b + 1)) ∧ ∃ a, x = (some a, r b) := ⟨_, fun _ _ => Iff.rfl⟩
  have βhv : ∀ b x, hv b x → β x.2 = b := fun b x h => by
    obtain ⟨h1, h2, -⟩ := (hhv b x).1 h
    obtain ⟨x, j⟩ := x
    have := (fanLightBlocks_links.1 h2).1
    exact hβ b h1 j this.1 this.2
  have βgap : ∀ b < n, β (r b) = b := fun b hb => hβ b hb.le _ (D.le b hb.le) le_rfl
  have βgp : ∀ b x, gp b x → β x.2 = b := fun b x h => by
    obtain ⟨h1, a, rfl⟩ := (hgp b x).1 h
    exact βgap b h1.1
  have ngp : ∀ b x, hv b x → ¬ gp b x := fun b x h h' => by
    obtain ⟨-, a, rfl⟩ := (hgp b x).1 h'
    have := (fanLightBlocks_links.1 ((hhv b _).1 h).2.1).2
    simp at this
  set Cl : Option Bool × ℕ → Finset (Option Bool × ℕ) := fun x => (oppositeLinks K).filter fun y =>
    (hv (β x.2) x ∧ hv (β x.2) y ∧ fanLightBlocksClass (u (β x.2)) x = fanLightBlocksClass (u (β x.2)) y) ∨ (gp (β x.2) x ∧ gp (β x.2) y) with hCl
  set d : Option Bool × ℕ → ℝ := fun x => if hv (β x.2) x then 4 * (k * s (β x.2)) else if gp (β x.2) x then τ (β x.2) / 200 else 0 with hd
  set ℓ : Option Bool × ℕ → ℝ := fun x => if hv (β x.2) x then 40 * ((k : ℝ) ^ 2 * s (β x.2)) else if gp (β x.2) x then τ (β x.2) / 25 else 0 with hℓ
  have pθ : ∀ b ≤ n, θ * (2 * k * s b) ≤ 4 * (k * s b) := fun b hb => by
    have := mul_le_mul_of_nonneg_right hθ2 (mul_nonneg (by linarith) (s0 b hb).le : 0 ≤ (k : ℝ) * s b)
    linarith
  have small : ∀ b ≤ n, 4 * (k * s b) ≤ σ b / 200 := fun b hb => by linarith [s4 b hb, q2 b hb, q3 b hb, D.spos b hb]
  obtain ⟨P, hP, hmin⟩ : ∃ P, ModesTour G B g e P ∧ ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q := by
    obtain ⟨a, i, hi, rfl⟩ := (H.mem g).1 hg
    obtain ⟨b, j, hj, rfl⟩ := (H.mem e).1 he
    exact chords_shortest (fanGate_tour H a b hi hj) D.pos
  obtain ⟨W, w1, w2, w3⟩ := fanLightBlocks_ledger (θ := θ) H (by linarith) D.pos Cl d ℓ (fun x _ => by
      simp only [hd]
      split_ifs with h h
      · have := (s0 _ ((hhv _ _).1 h).1).le; positivity
      · have := (D.tpos _ ((hgp _ _).1 h).1.1).le; positivity
      · exact le_rfl)
    (fun x _ y hy => by
      obtain ⟨-, h⟩ := Finset.mem_filter.1 hy
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · obtain ⟨hb, x1, -⟩ := (hhv _ _).1 h1
        obtain ⟨-, y1, -⟩ := (hhv _ _).1 h2
        have e : d x = 4 * (k * s (β x.2)) := ite_eq_left h1
        rw [e]
        rw [hu] at h3
        exact fanLightBlocks_swap (θ := θ) H (fanLightBlocks_inside D hb) (D.size _ hb) (s0 _ hb).le (by linarith) x1 y1 h3 (pθ _ hb)
      · have e : d x = τ (β x.2) / 200 := by simp only [hd]; rw [ite_eq_right fun h => ngp _ _ h h1, ite_eq_left h1]
        rw [e]
        obtain ⟨b, hb⟩ : ∃ b, b = β x.2 := ⟨_, rfl⟩
        rw [← hb] at h1 h2 ⊢
        obtain ⟨⟨b1, b2, b3⟩, a, rfl⟩ := (hgp _ _).1 h1
        obtain ⟨-, a', rfl⟩ := (hgp _ _).1 h2
        have hK := fanLightBlocks_between D b1
        by_cases haa : a' = a
        · rw [haa]
          exact fanLightBlocks_refl (H.side a hK) (by have := D.tpos b b1; positivity)
        have : a' = !a := by revert haa; cases a <;> cases a' <;> simp
        subst this
        have f1 : u b (a, r b) = u b (!a, r b) := by cases a; exacts [b2, b2.symm]
        have f2 : u (b + 1) (a, r b + 1) = u (b + 1) (!a, r b + 1) := by cases a; exacts [b3, b3.symm]
        rw [hu] at f1 f2
        have n1 := D.next b b1
        have n2 := D.le (b + 1) b1
        obtain ⟨A, a1, a2⟩ := fanLightBlocks_way H (fanLightBlocks_inside D b1.le) (D.size _ b1.le) (s0 _ b1.le).le (D.le b b1.le) le_rfl f1
        obtain ⟨A', a3, a4⟩ := fanLightBlocks_way H (fanLightBlocks_inside D b1) (D.size _ b1) (s0 _ b1).le n1.le (show r b + 1 ≤ r (b + 1) by omega) f2
        have t1 := (mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ θ)).trans (pθ b b1.le)
        have t2 := (mul_le_mul_of_nonneg_left a4 (by linarith : 0 ≤ θ)).trans (pθ (b + 1) b1)
        have t3 : θ * walkWeight lo A ≤ τ b / 200 := by linarith [small b b1.le, (D.below b b1).1]
        have t4 : θ * walkWeight lo A' ≤ τ b / 200 := by linarith [small (b + 1) b1, (D.below b b1).2]
        exact ⟨_, _, _, _, A, A', rfl, rfl, H.side a hK, H.side (!a) hK, a1, a3, t3, t4⟩)
    (fun x _ => by
      by_cases h1 : hv (β x.2) x
      · have hb := ((hhv _ _).1 h1).1
        have c1 : (Cl x).card ≤ 3 * k := (Finset.card_le_card fun y hy => by
          rcases (Finset.mem_filter.1 hy).2 with h | h
          · exact ((hhv _ _).1 h.2.1).2.1
          · exact absurd h.1 (ngp _ _ h1)).trans (fanLightBlocks_card (D.size _ hb))
        have c2 : ((Cl x).card : ℝ) ≤ 3 * k := by exact_mod_cast c1
        have e1 : d x = 4 * (k * s (β x.2)) := ite_eq_left h1
        have e2 : ℓ x = 40 * ((k : ℝ) ^ 2 * s (β x.2)) := ite_eq_left h1
        rw [e1, e2]
        have p := mul_nonneg (by linarith : (0 : ℝ) ≤ k) (s0 _ hb).le
        have := mul_le_mul_of_nonneg_right (by linarith : 2 * (((Cl x).card : ℝ) + 2) ≤ 10 * k) (by linarith : 0 ≤ 4 * (k * s (β x.2)))
        refine this.trans (le_of_eq ?_)
        ring
      by_cases h2 : gp (β x.2) x
      · have hb := ((hgp _ _).1 h2).1.1
        have c1 : (Cl x).card ≤ 2 := (Finset.card_le_card (t := {(some false, r (β x.2)), (some true, r (β x.2))}) fun y hy => by
          rcases (Finset.mem_filter.1 hy).2 with h | h
          · exact absurd h.1 h1
          · obtain ⟨-, a, rfl⟩ := (hgp _ _).1 h.2
            cases a <;> simp).trans Finset.card_le_two
        have c2 : ((Cl x).card : ℝ) ≤ 2 := by exact_mod_cast c1
        have e1 : d x = τ (β x.2) / 200 := by simp only [hd]; rw [ite_eq_right h1, ite_eq_left h2]
        have e2 : ℓ x = τ (β x.2) / 25 := by simp only [hℓ]; rw [ite_eq_right h1, ite_eq_left h2]
        rw [e1, e2]
        have p := (D.tpos _ hb).le
        have := mul_le_mul_of_nonneg_right (by linarith : 2 * (((Cl x).card : ℝ) + 2) ≤ 8) (by linarith : 0 ≤ τ (β x.2) / 200)
        linarith
      · have e1 : d x = 0 := by simp only [hd]; rw [ite_eq_right h1, ite_eq_right h2]
        have e2 : ℓ x = 0 := by simp only [hℓ]; rw [ite_eq_right h1, ite_eq_right h2]
        rw [e1, e2, mul_zero]) hP hmin
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨X, x1, x2, x3, x4⟩ := w3 w hw Z hZ
  -- the gaps that both walks cross on the same side
  obtain ⟨sh, hsh⟩ : ∃ sh : ℕ → Prop, ∀ b, sh b ↔ ∃ a, longRungsUse c P (some a, r b) ≠ 0 ∧ longRungsUse c Z (some a, r b) ≠ 0 := ⟨_, fun _ => Iff.rfl⟩
  have nsh : ∀ b < n, ¬ sh b → (∃ q, longRungsUse c P (some q, r b) = 0) ∧ ∃ q, longRungsUse c Z (some q, r b) = 0 := fun b hb h =>
    fanUnevenGates_apart H hP hZ (fanLightBlocks_between D hb) fun h' => h ((hsh b).2 h')
  -- the account of a gap between two blocks
  have gm : ∀ b < n, ∀ a, (some a, r b) ∈ oppositeLinks K := fun b hb a => opposite_links.2 ⟨(fanLightBlocks_between D hb).le, Or.inr (fanLightBlocks_between D hb)⟩
  have gnv : ∀ b < n, ∀ a, ¬ hv b (some a, r b) := fun b hb a h => by
    have := (fanLightBlocks_links.1 ((hhv b _).1 h).2.1).2
    simp at this
  have gℓ : ∀ b < n, ∀ a, (gp b (some a, r b) → ℓ (some a, r b) = τ b / 25) ∧ (¬ gp b (some a, r b) → ℓ (some a, r b) = 0) := fun b hb a => by
    simp only [hℓ, βgap b hb]
    exact ⟨fun h => by rw [ite_eq_right (gnv b hb a), ite_eq_left h], fun h => by rw [ite_eq_right (gnv b hb a), ite_eq_right h]⟩
  have both : ∀ (Y : Bool → ℝ) (a : Bool), Y false + Y true = Y a + Y (!a) := fun Y a => by cases a <;> simp [add_comm]
  have G1 : ∀ b < n, 0 ≤ X (some false, r b) + X (some true, r b) ∧ ((sh b ∨ gp b (some false, r b)) → τ b / 4 ≤ X (some false, r b) + X (some true, r b)) := fun b hb => by
    have t0 := D.tpos b hb
    have lo1 : ∀ a, 2 / 3 * τ b ≤ (θ - 1) * lo (oppositeEdge c (some a, r b)) := fun a => mul_le_mul (by linarith) (D.side b hb a) t0.le (by linarith)
    by_cases hG : gp b (some false, r b)
    · have hGa : ∀ a, gp b (some a, r b) := fun a => (hgp _ _).2 ⟨((hgp _ _).1 hG).1, a, rfl⟩
      have : τ b / 4 ≤ X (some false, r b) + X (some true, r b) := by
        obtain ⟨a, ha⟩ := longRungs_gap H hP (fanLightBlocks_between D hb)
        obtain ⟨a', ha'⟩ := longRungs_gap H hZ (fanLightBlocks_between D hb)
        rw [both (fun a => X (some a, r b)) a]
        have l1 := (gℓ b hb a).1 (hGa a)
        have l2 := (gℓ b hb (!a)).1 (hGa (!a))
        by_cases haa : a' = a
        · subst haa
          have := x3 _ (gm b hb a') ha ha'
          have := x2 _ (gm b hb (!a'))
          rw [l2] at this
          linarith [lo1 a']
        · have : a' = !a := by revert haa; cases a <;> cases a' <;> simp
          subst this
          have mem : ∀ a a', (some a', r b) ∈ Cl (some a, r b) := fun a a' => Finset.mem_filter.2 ⟨gm b hb a', Or.inr (by rw [show β (some a, r b).2 = b from βgap b hb]; exact ⟨hGa a, hGa a'⟩)⟩
          have := x4 _ (gm b hb a) _ (gm b hb (!a)) (mem _ _) (mem _ _) ha ha'
          linarith [lo1 a]
      exact ⟨by linarith, fun _ => this⟩
    · have hGa : ∀ a, ¬ gp b (some a, r b) := fun a h => hG ((hgp _ _).2 ⟨((hgp _ _).1 h).1, false, rfl⟩)
      have n0 : ∀ a, 0 ≤ X (some a, r b) := fun a => by have := x2 _ (gm b hb a); rw [(gℓ b hb a).2 (hGa a)] at this; linarith
      refine ⟨add_nonneg (n0 _) (n0 _), fun h => ?_⟩
      obtain ⟨a, h1, h2⟩ := (hsh b).1 (h.resolve_right hG)
      have := x3 _ (gm b hb a) h1 h2
      rw [(gℓ b hb a).2 (hGa a)] at this
      rw [both (fun a => X (some a, r b)) a]
      linarith [lo1 a, n0 (!a)]
  -- the account of a block
  have bℓ : ∀ b ≤ n, ∀ x ∈ fanLightBlocksLinks (l b) (r b), (hv b x → ℓ x = 40 * ((k : ℝ) ^ 2 * s b)) ∧ (¬ hv b x → ℓ x = 0) := fun b hb x hx => by
    have e : β x.2 = b := by
      obtain ⟨x, j⟩ := x
      have := (fanLightBlocks_links.1 hx).1
      exact hβ b hb j this.1 this.2
    have ng : ¬ gp b x := fun h => by
      obtain ⟨-, a, rfl⟩ := (hgp b x).1 h
      have := (fanLightBlocks_links.1 hx).2
      simp at this
    simp only [hℓ, e]
    exact ⟨fun h => ite_eq_left h, fun h => by rw [ite_eq_right h, ite_eq_right ng]⟩
  have b0 : ∀ b ≤ n, 0 ≤ (k : ℝ) ^ 2 * s b := fun b hb => mul_nonneg (by positivity) (s0 b hb).le
  have bX : ∀ b ≤ n, ∀ x ∈ fanLightBlocksLinks (l b) (r b), 0 ≤ X x + 80 * ((k : ℝ) ^ 2 * s b) := fun b hb x hx => by
    have := x2 x (fanLightBlocks_sub (fanLightBlocks_inside D hb) hx)
    by_cases h : hv b x
    · rw [(bℓ b hb x hx).1 h] at this; linarith
    · rw [(bℓ b hb x hx).2 h] at this; linarith [b0 b hb]
  have bS : ∀ b ≤ n, ∀ T ⊆ fanLightBlocksLinks (l b) (r b), ∑ x ∈ T, (X x + 80 * ((k : ℝ) ^ 2 * s b)) - 240 * ((k : ℝ) ^ 3 * s b) ≤ ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x := fun b hb T hT => by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hT fun x hx _ => bX b hb x hx
    have h2 : ∑ x ∈ fanLightBlocksLinks (l b) (r b), (X x + 80 * ((k : ℝ) ^ 2 * s b)) = ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x + (fanLightBlocksLinks (l b) (r b)).card * (80 * ((k : ℝ) ^ 2 * s b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h3 : ((fanLightBlocksLinks (l b) (r b)).card : ℝ) ≤ 3 * k := by exact_mod_cast fanLightBlocks_card (D.size b hb)
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith [b0 b hb] : 0 ≤ 80 * ((k : ℝ) ^ 2 * s b))
    have h5 : 3 * (k : ℝ) * (80 * ((k : ℝ) ^ 2 * s b)) = 240 * ((k : ℝ) ^ 3 * s b) := by ring
    linarith
  have B1 : ∀ b ≤ n, -(σ b / 40) ≤ ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x := fun b hb => by
    have := bS b hb ∅ (Finset.empty_subset _)
    rw [Finset.sum_empty] at this
    linarith [s4 b hb, D.spos b hb]
  -- a block with one group does not lose
  have B2 : ∀ b ≤ n, (¬ ∃ a i a' j, l b ≤ i ∧ i ≤ r b ∧ l b ≤ j ∧ j ≤ r b ∧ u b (a, i) ≠ u b (a', j)) → 0 ≤ ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x := fun b hb h => Finset.sum_nonneg fun x hx => by
    have := x2 x (fanLightBlocks_sub (fanLightBlocks_inside D hb) hx)
    rw [(bℓ b hb x hx).2 fun h' => ?_] at this
    · linarith
    · have e := fanLightBlocks_ends hx
      exact h ⟨_, _, _, _, e.1.1, e.1.2, e.2.1, e.2.2, ((hhv b x).1 h').2.2⟩
  -- a block with two groups gains, if the walks differ in the gaps next to it
  have B3 : ∀ b ≤ n, (∃ a i a' j, l b ≤ i ∧ i ≤ r b ∧ l b ≤ j ∧ j ≤ r b ∧ u b (a, i) ≠ u b (a', j)) → (b < n → ¬ sh b) → (∀ b', b' + 1 = b → ¬ sh b') → s b ≤ ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x := fun b hb hne h1 h2 => by
    have hr := fanLightBlocks_inside D hb
    have left : ∀ i, i + 1 = l b → ∃ b', b' < n ∧ b' + 1 = b ∧ r b' = i := fun i hi => by
      cases b with
      | zero => have := D.first; omega
      | succ b' => exact ⟨b', hb, rfl, by have := D.next b' hb; omega⟩
    have right : r b < K → b < n := fun h => by
      by_contra h'
      obtain rfl : b = n := by omega
      have := D.last; omega
    have span : ∀ Q, ModesTour G B g e Q → (∀ b' < n, ¬ sh b' → ∃ q, longRungsUse c Q (some q, r b') = 0) → ∀ f : Set (Bool × ℕ) → Bool, (∃ a i a' j, l b ≤ i ∧ i ≤ r b ∧ l b ≤ j ∧ j ≤ r b ∧ f (u b (a, i)) ≠ f (u b (a', j))) →
        ∃ x ∈ fanLightBlocksLinks (l b) (r b), f (u b (oppositeTail x)) ≠ f (u b (oppositeHead x)) ∧ longRungsUse c Q x ≠ 0 := fun Q hQ hq f hf =>
      fanLightBlocks_span H hQ (D.le b hb) hr (fun i hi => by obtain ⟨b', b1, b2, rfl⟩ := left i hi; exact hq b' b1 (h2 b' b2)) (fun h => hq b (right h) (h1 (right h))) (fun z => f (u b z)) hf
    obtain ⟨x, hx, y, hy, p1, p2, p3, p4, p5⟩ := fanLightBlocks_common (u b) (D.le b hb) (fun a i a' j _ j2 _ h => by rw [hu] at h ⊢; exact fanLightBlocks_separate j2 h) (fun x => longRungsUse c P x ≠ 0) (fun x => longRungsUse c Z x ≠ 0)
      (span P hP fun b' hb' h => (nsh b' hb' h).1) (span Z hZ fun b' hb' h => (nsh b' hb' h).2) hne
    have vx : hv b x := (hhv b x).2 ⟨hb, hx, p4⟩
    have vy : hv b y := (hhv b y).2 ⟨hb, hy, p5⟩
    have ox := fanLightBlocks_sub hr hx
    have oy := fanLightBlocks_sub hr hy
    have lx := (bℓ b hb x hx).1 vx
    have ly := (bℓ b hb y hy).1 vy
    -- the link is long
    have big : M * s b < lo (oppositeEdge c x) := (s3 b hb x hx).resolve_left fun h => p4 (by
      rw [hu]
      refine fanLightBlocks_group.2 (SimpleGraph.Adj.reachable ⟨fun h' => p4 (by rw [h']), x, ⟨hx, h⟩, Or.inl ⟨rfl, rfl⟩⟩))
    have big' : 6000 * ((k : ℝ) ^ 3 * s b) ≤ (θ - 1) * lo (oppositeEdge c x) := by
      have e1 : M * s b = 10 ^ 4 * ((k : ℝ) ^ 3 * s b) := by rw [hM, fanLightBlocksStep]; ring
      rw [e1] at big
      have p := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3) (s0 b hb).le
      have := mul_le_mul (by linarith : (2 : ℝ) / 3 ≤ θ - 1) big.le (by linarith) (by linarith)
      linarith
    have a1 := q1 b hb
    have a2 := q2 b hb
    have a3 := q3 b hb
    have a4 := (s0 b hb).le
    by_cases hxy : x = y
    · subst hxy
      have t := x3 x ox p1 p2
      have := bS b hb {x} (Finset.singleton_subset_iff.2 hx)
      rw [Finset.sum_singleton] at this
      rw [lx] at t
      linarith
    · have t := x4 x ox y oy (Finset.mem_filter.2 ⟨oy, Or.inl (by rw [βhv b x vx]; exact ⟨vx, vy, p3⟩)⟩) (Finset.mem_filter.2 ⟨ox, Or.inl (by rw [βhv b y vy]; exact ⟨vy, vx, p3.symm⟩)⟩) p1 p2
      have := bS b hb {x, y} (by intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz; exacts [hx, Finset.mem_singleton.1 hz ▸ hy])
      rw [Finset.sum_pair hxy] at this
      rw [lx, ly] at t
      linarith
  -- all accounts
  set N : ℝ := M ^ (3 * k + 1) with hN
  have N1 : 10 ^ 4 ≤ N := M1.trans (by rw [hN]; exact le_self_pow₀ (by linarith) (by omega))
  have N0 : 0 < N := by linarith
  set S : ℕ → ℝ := fun b => ∑ x ∈ fanLightBlocksLinks (l b) (r b), X x with hS
  set T : ℕ → ℝ := fun b => X (some false, r b) + X (some true, r b) with hT
  set A : ℕ → ℝ := fun b => S b + ((if b < n then T b else 0) + if 0 < b then T (b - 1) else 0) / 4 with hA
  have T0 : ∀ b, 0 ≤ (if b < n then T b else 0) := fun b => by split_ifs with h; exacts [(G1 b h).1, le_rfl]
  have T1 : ∀ b ≤ n, 0 ≤ (if 0 < b then T (b - 1) else 0) := fun b hb => by split_ifs with h; exacts [(G1 (b - 1) (by omega)).1, le_rfl]
  have A1 : ∀ b ≤ n, ((b < n ∧ sh b) ∨ ∃ b', b' + 1 = b ∧ sh b') → σ b / 30 ≤ A b := fun b hb h => by
    have h0 := B1 b hb
    have hσ := D.spos b hb
    have h1 := T0 b
    have h2 := T1 b hb
    show σ b / 30 ≤ S b + _
    rcases h with ⟨h, h'⟩ | ⟨b', rfl, h'⟩
    · have := (G1 b h).2 (Or.inl h')
      have := (D.below b h).1
      rw [ite_eq_left h] at h1 ⊢
      linarith
    · have := (G1 b' hb).2 (Or.inl h')
      have := (D.below b' hb).2
      rw [ite_eq_left (Nat.succ_pos b'), Nat.add_sub_cancel] at h2 ⊢
      linarith
  have A2 : ∀ b ≤ n, 0 ≤ A b ∧ ((∃ a i a' j, l b ≤ i ∧ i ≤ r b ∧ l b ≤ j ∧ j ≤ r b ∧ u b (a, i) ≠ u b (a', j)) → σ b / N ≤ A b) := fun b hb => by
    have hσ := D.spos b hb
    have p : 0 < σ b / N := div_pos hσ N0
    by_cases h : (b < n ∧ sh b) ∨ ∃ b', b' + 1 = b ∧ sh b'
    · have h1 := A1 b hb h
      have h2 : σ b / N ≤ σ b / 30 := div_le_div_of_nonneg_left hσ.le (by norm_num) (by linarith)
      exact ⟨by linarith, fun _ => by linarith⟩
    · push Not at h
      have h1 := T0 b
      have h2 := T1 b hb
      have e : S b ≤ A b := by show S b ≤ S b + _; linarith
      by_cases hne : ∃ a i a' j, l b ≤ i ∧ i ≤ r b ∧ l b ≤ j ∧ j ≤ r b ∧ u b (a, i) ≠ u b (a', j)
      · have := B3 b hb hne h.1 h.2
        have h3 := s1 b hb
        have : σ b / N ≤ A b := (h3.trans this).trans e
        exact ⟨by linarith, fun _ => this⟩
      · exact ⟨(B2 b hb hne).trans e, fun h => absurd h hne⟩
  have main := fanLightBlocks_charge n S T (fun b => τ b / (C * N)) (fun b hb => (A2 b hb).1) fun b hb => by
    show τ b / (C * N) ≤ T b + A b + A (b + 1)
    have t0 := D.tpos b hb
    have g0 : 0 ≤ T b := (G1 b hb).1
    have a0 := (A2 b hb.le).1
    have a1 := (A2 (b + 1) hb).1
    have cn : ∀ z, τ b ≤ C * z → τ b / (C * N) ≤ z / N := fun z hz => by
      rw [div_le_div_iff₀ (by positivity) N0]
      have := mul_le_mul_of_nonneg_right hz N0.le
      linarith
    by_cases hG : gp b (some false, r b)
    · have h1 : τ b / 4 ≤ T b := (G1 b hb).2 (Or.inr hG)
      have h2 : τ b / (C * N) ≤ τ b / 4 := div_le_div_of_nonneg_left t0.le (by norm_num) (by nlinarith)
      linarith
    · have : ¬ (u b (false, r b) = u b (true, r b) ∧ u (b + 1) (false, r b + 1) = u (b + 1) (true, r b + 1)) := fun h => hG ((hgp _ _).2 ⟨⟨hb, h⟩, false, rfl⟩)
      by_cases h1 : u b (false, r b) = u b (true, r b)
      · have h2 : u (b + 1) (false, r b + 1) ≠ u (b + 1) (true, r b + 1) := fun h => this ⟨h1, h⟩
        have n1 := D.next b hb
        have n2 := D.le (b + 1) hb
        have := (A2 (b + 1) hb).2 ⟨_, _, _, _, n1.le, by omega, n1.le, by omega, h2⟩
        linarith [cn _ (D.above b hb).2]
      · have n2 := D.le b hb.le
        have := (A2 b hb.le).2 ⟨_, _, _, _, n2, le_rfl, n2, le_rfl, h1⟩
        linarith [cn _ (D.above b hb).1]
  rw [fanLightBlocks_total D X] at x1
  have e1 : (∑ b ∈ Finset.range n, τ b) / (2 * C * N) = (∑ b ∈ Finset.range n, τ b / (C * N)) / 2 := by
    rw [← Finset.sum_div, div_div]; congr 1; ring
  rw [e1]
  linarith

end Gain

/-! ## The gain and the ratio, for ladders with blocks of at most `k` columns -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **Cutting `0, …, K` behind the numbers with the property `p`.**  The parts are `l b, …, r b` for `b ≤ n`; each `r b` with `b < n` has the property, and no other number below `K` has it. -/
theorem fanLightBlocks_split (p : ℕ → Prop) [DecidablePred p] : ∀ K, ∃ (n : ℕ) (l r : ℕ → ℕ), l 0 = 0 ∧ (∀ b < n, l (b + 1) = r b + 1) ∧ (∀ b ≤ n, l b ≤ r b) ∧ r n = K ∧ (∀ b < n, p (r b)) ∧
    (∀ b ≤ n, ∀ j, l b ≤ j → j < r b → ¬ p j) ∧ ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range K, (if p j then f j else 0) = ∑ b ∈ Finset.range n, f (r b)
  | 0 => ⟨0, fun _ => 0, fun _ => 0, rfl, fun b h => by omega, fun _ _ => le_rfl, rfl, fun b h => by omega, fun b _ j h1 h2 => by omega, fun f => by simp⟩
  | K + 1 => by
    obtain ⟨n, l, r, h1, h2, h3, h4, h5, h6, h7⟩ := fanLightBlocks_split p K
    by_cases hp : p K
    · have a1 : ∀ b ≤ n, Function.update l (n + 1) (K + 1) b = l b := fun b hb => Function.update_of_ne (by omega) _ _
      have a2 : ∀ b ≤ n, Function.update r (n + 1) (K + 1) b = r b := fun b hb => Function.update_of_ne (by omega) _ _
      refine ⟨n + 1, Function.update l (n + 1) (K + 1), Function.update r (n + 1) (K + 1), by rw [a1 0 (by omega), h1], fun b hb => ?_, fun b hb => ?_, Function.update_self _ _ _, fun b hb => ?_, fun b hb j => ?_, fun f => ?_⟩
      · by_cases e : b = n
        · rw [e, Function.update_self, a2 n le_rfl, h4]
        · rw [a1 _ (by omega), a2 _ (by omega)]; exact h2 b (by omega)
      · by_cases e : b = n + 1
        · rw [e, Function.update_self, Function.update_self]
        · rw [a1 _ (by omega), a2 _ (by omega)]; exact h3 b (by omega)
      · rw [a2 b (by omega)]
        by_cases e : b = n
        · rw [e, h4]; exact hp
        · exact h5 b (by omega)
      · by_cases e : b = n + 1
        · rw [e, Function.update_self, Function.update_self]; intro h h'; omega
        · rw [a1 _ (by omega), a2 _ (by omega)]; exact h6 b (by omega) j
      · rw [Finset.sum_range_succ, h7, ite_eq_left hp, Finset.sum_range_succ _ n, a2 n le_rfl, h4]
        congr 1
        exact Finset.sum_congr rfl fun b hb => by rw [a2 b (Finset.mem_range.1 hb).le]
    · have a2 : ∀ b < n, Function.update r n (K + 1) b = r b := fun b hb => Function.update_of_ne (by omega) _ _
      refine ⟨n, l, Function.update r n (K + 1), h1, fun b hb => by rw [a2 b hb]; exact h2 b hb, fun b hb => ?_, Function.update_self _ _ _, fun b hb => by rw [a2 b hb]; exact h5 b hb, fun b hb j j1 j2 => ?_, fun f => ?_⟩
      · by_cases e : b = n
        · have := h3 n le_rfl
          rw [e, Function.update_self]; omega
        · rw [a2 b (by omega)]; exact h3 b hb
      · by_cases e : b = n
        · subst e
          rw [Function.update_self] at j2
          by_cases e : j = K
          · rw [e]; exact hp
          · exact h6 b le_rfl j j1 (by omega)
        · rw [a2 b (by omega)] at j2; exact h6 b hb j j1 j2
      · rw [Finset.sum_range_succ, h7, ite_eq_right hp, add_zero]
        exact Finset.sum_congr rfl fun b hb => by rw [a2 b (Finset.mem_range.1 hb)]

/-- **The gain when much lighter gaps lie next to each other.**  `Ξ` holds gaps that matter: among any `k` gaps in a row there is one, and the shorter side links of two that follow each other differ at most by the factor `C`.  **Nothing** is asked of the side links in the other gaps, of the rungs, of the number of gaps, or of
the ends `g` and `e`.  One online plan gains `1 / (2 C (10⁴ k³) ^ (3 k + 1))` of the shorter side links in the gaps of `Ξ` against every offline walk. -/
theorem fanLightBlocks_gain [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {k : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (Ξ : Finset ℕ) (m1 : Ξ ⊆ Finset.range K) (m0 : Ξ.Nonempty) (m2 : ∀ i, i + k ≤ K → ∃ j ∈ Ξ, i ≤ j ∧ j < i + k)
    (m3 : ∀ i ∈ Ξ, ∀ j ∈ Ξ, i < j → (∀ m, i < m → m < j → m ∉ Ξ) → fanTwoGatesMin c lo i ≤ C * fanTwoGatesMin c lo j ∧ fanTwoGatesMin c lo j ≤ C * fanTwoGatesMin c lo i) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + (∑ j ∈ Ξ, fanTwoGatesMin c lo j) / (2 * C * fanLightBlocksStep k ^ (3 * k + 1)) ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨n, l, r, a1, a2, a3, a4, a5, a6, a7⟩ := fanLightBlocks_split (fun j => j ∈ Ξ) K
  have sum : ∀ f : ℕ → ℝ, ∑ j ∈ Ξ, f j = ∑ b ∈ Finset.range n, f (r b) := fun f => by
    rw [← a7 f, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨m1 h, h⟩, fun h => h.2⟩) fun _ _ => rfl
  have hn : 0 < n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    have := sum fun _ => 1
    rw [Finset.range_zero, Finset.sum_empty, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact m0.ne_empty (Finset.card_eq_zero.1 (by exact_mod_cast this))
  have rK : ∀ b < n, r b < K := fun b hb => Finset.mem_range.1 (m1 (a5 b hb))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ b, τ b = fanTwoGatesMin c lo (r b) := ⟨_, fun _ => rfl⟩
  have t0 : ∀ b < n, 0 < τ b := fun b hb => by rw [hτ]; exact lt_min (hlo _ _ (H.side false (rK b hb))) (hlo _ _ (H.side true (rK b hb)))
  have tC : ∀ b < n, τ b ≤ C * τ b := fun b hb => le_mul_of_one_le_left (t0 b hb).le hC
  have near : ∀ b, b + 1 < n → τ b ≤ C * τ (b + 1) ∧ τ (b + 1) ≤ C * τ b := fun b hb => by
    have b1 := a2 b (by omega)
    have b2 := a3 (b + 1) hb.le
    rw [hτ, hτ]
    exact m3 _ (a5 b (by omega)) _ (a5 (b + 1) hb) (by omega) fun m h1 h2 => a6 (b + 1) hb.le m (by omega) h2
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, ∀ b, σ b = if b = 0 then τ 0 else if b < n then min (τ (b - 1)) (τ b) else τ (b - 1) := ⟨_, fun _ => rfl⟩
  have σ0 : σ 0 = τ 0 := by rw [hσ, ite_eq_left rfl]
  have σ1 : ∀ b, b + 1 < n → σ (b + 1) = min (τ b) (τ (b + 1)) := fun b hb => by rw [hσ, ite_eq_right (Nat.succ_ne_zero b), ite_eq_left hb, Nat.add_sub_cancel]
  have σ2 : ∀ b, b + 1 = n → σ (b + 1) = τ b := fun b hb => by rw [hσ, ite_eq_right (Nat.succ_ne_zero b), ite_eq_right (by omega), Nat.add_sub_cancel]
  have hC0 : 0 ≤ C := by linarith
  have cmin : ∀ x y z, x ≤ C * y → x ≤ C * z → x ≤ C * min y z := fun x y z hy hz => by
    rcases min_choice y z with h | h <;> rw [h] <;> assumption
  have D : FanLightBlocksData G B K c lo θ k C n l r τ σ :=
    { ladder := H
      one := h1
      two := h2
      pos := hlo
      first := a1
      next := a2
      le := a3
      last := a4
      size := fun b hb => by
        by_contra h
        have hr : r b ≤ K := by
          rcases Nat.lt_or_ge b n with h' | h'
          · exact (rK b h').le
          · obtain rfl : b = n := by omega
            exact a4.le
        obtain ⟨j, j1, j2, j3⟩ := m2 (l b) (by omega)
        exact a6 b hb j j2 (by omega) j1
      tpos := t0
      side := fun b _ a => by rw [hτ]; exact fanTwoGates_min_le c lo a _
      spos := fun b hb => by
        cases b with
        | zero => rw [σ0]; exact t0 0 hn
        | succ b =>
          by_cases h : b + 1 < n
          · rw [σ1 b h]; exact lt_min (t0 b (by omega)) (t0 _ h)
          · rw [σ2 b (by omega)]; exact t0 b (by omega)
      below := fun b hb => by
        constructor
        · cases b with
          | zero => exact σ0.le
          | succ b => rw [σ1 b hb]; exact min_le_right _ _
        · by_cases h : b + 1 < n
          · rw [σ1 b h]; exact min_le_left _ _
          · rw [σ2 b (by omega)]
      above := fun b hb => by
        constructor
        · cases b with
          | zero => rw [σ0]; exact tC 0 hb
          | succ b => rw [σ1 b hb]; exact cmin _ _ _ (near b hb).2 (tC _ hb)
        · by_cases h : b + 1 < n
          · rw [σ1 b h]; exact cmin _ _ _ (tC b hb) (near b h).1
          · rw [σ2 b (by omega)]; exact tC b hb }
  obtain ⟨W, w1, w2, w3⟩ := fanLightBlocks_core D hC hg he
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  rw [sum, ← Finset.sum_congr rfl fun b _ => hτ b]
  exact w3 w hw Z hZ

/-- **Ladders with blocks of at most `k` columns between the gaps that matter.**  `Ξ` holds gaps that matter: among any `k` gaps in a row there is one; the shorter side links of two that follow each other differ at most by the factor `C`; and the side `false` is together at most `C` times the shorter side links in the
gaps of `Ξ`.  Nothing else is asked of the other gaps, however light they are and however many (fewer than `k`) lie next to each other, and nothing of the rungs, the long links and the number of gaps.  `g` and `e` are any two nodes. -/
def FanLightBlocks (k : ℕ) (C : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (Ξ : Finset ℕ), RungsLadder G B K c ∧ Ξ ⊆ Finset.range K ∧ Ξ.Nonempty ∧ (∀ i, i + k ≤ K → ∃ j ∈ Ξ, i ≤ j ∧ j < i + k) ∧
    (∀ i ∈ Ξ, ∀ j ∈ Ξ, i < j → (∀ m, i < m → m < j → m ∉ Ξ) → fanTwoGatesMin c lo i ≤ C * fanTwoGatesMin c lo j ∧ fanTwoGatesMin c lo j ≤ C * fanTwoGatesMin c lo i) ∧
    ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ C * ∑ j ∈ Ξ, fanTwoGatesMin c lo j ∧ g ∈ B ∧ e ∈ B

/-- The gain in the ratio: `1 / (2 · 10³¹ C² (10⁴ k³) ^ (3 k + 1))`. -/
noncomputable def fanLightBlocksRate (k : ℕ) (C : ℝ) : ℝ := 1 / (2 * 10 ^ 31 * C ^ 2 * fanLightBlocksStep k ^ (3 * k + 1))

/-- A class with `k` columns has `k ≥ 1`. -/
theorem FanLightBlocks.one_le {k : ℕ} {C : ℝ} (h : FanLightBlocks k C G B lo g e) : 1 ≤ k := by
  obtain ⟨K, c, Ξ, -, -, -, m2, -⟩ := h
  by_contra hk
  obtain ⟨j, -, j1, j2⟩ := m2 0 (by omega)
  omega

/-- The factor between two thresholds is large. -/
theorem fanLightBlocks_large {k : ℕ} (hk : 1 ≤ k) : 1 ≤ fanLightBlocksStep k ^ (3 * k + 1) := by
  have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  exact one_le_pow₀ (by rw [fanLightBlocksStep]; linarith)

/-- **A plan with ratio `θ - η`** for every `η ≤ 1 / (2 · 10³¹ C² (10⁴ k³) ^ (3 k + 1))`. -/
theorem FanLightBlocks.plan [Fintype V] [DecidableEq V] {k : ℕ} {C : ℝ} (hC : 1 ≤ C) (h : FanLightBlocks k C G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ}
    (hη : η * (2 * 10 ^ 31 * C ^ 2 * fanLightBlocksStep k ^ (3 * k + 1)) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  have hN := fanLightBlocks_large h.one_le
  obtain ⟨K, c, Ξ, H, m1, m0, m2, m3, hA, hg, he⟩ := h
  obtain ⟨W, w1, w2, w3⟩ := fanLightBlocks_gain H h1 h2 hlo hg he hC Ξ m1 m0 m2 m3
  set N : ℝ := fanLightBlocksStep k ^ (3 * k + 1) with hNd
  have hC0 : 0 < C := by linarith
  have hN0 : 0 < N := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  refine fanThroughGates_finish H h1 h2 hlo hg he (D := 2 * C ^ 2 * N) (by nlinarith) (hA.trans (le_of_eq ?_)) w1 w2 w3 (le_trans (le_of_eq ?_) hη)
  · field_simp
  · ring

/-- **The ratio on the class**: at most `min(ϑ, 2) - 1 / (2 · 10³¹ C² (10⁴ k³) ^ (3 k + 1))` for `5/3 ≤ ϑ ≤ 2`. -/
theorem fanLightBlocks_ratio {k : ℕ} {C : ℝ} (hC : 1 ≤ C) {I : Instance} (h : FanLightBlocks k C I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (fanLightBlocksRate k C)) I ≤ min I.known.vartheta 2 - fanLightBlocksRate k C := by
  have hN := fanLightBlocks_large h.one_le
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hp : 1 < 2 * 10 ^ 31 * C ^ 2 * fanLightBlocksStep k ^ (3 * k + 1) := by
    have := one_le_mul_of_one_le_of_one_le hC2 hN
    nlinarith
  refine fanManyGates_rule h2 ((div_lt_one (by linarith)).2 hp) (h.plan hC h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (le_of_eq ?_))
  exact one_div_mul_cancel (by linarith)

/-! ## Few gaps, any quotients; and light gaps between equal ones -/

/-- **At most `k` gaps, any quotients.**  The side `false` is the shorter one in each gap; nothing else is asked.  The gap that matters is one with the longest short link. -/
theorem fanLightBlocks_few (H : RungsLadder G B K c) (hK : 0 < K) {k : ℕ} (hk : K ≤ k) {C : ℝ} (hC : (k : ℝ) ≤ C) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hl : ∀ j < K, rungsSide c lo false j ≤ rungsSide c lo true j)
    (hg : g ∈ B) (he : e ∈ B) : FanLightBlocks k C G B lo g e := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range K) (rungsSide c lo false) ⟨0, Finset.mem_range.2 hK⟩
  have hj' := Finset.mem_range.1 hj
  refine ⟨K, c, {j}, H, Finset.singleton_subset_iff.2 hj, Finset.singleton_nonempty _, fun i hi => ⟨j, Finset.mem_singleton_self _, by omega, by omega⟩, fun i hi i' hi' h => ?_, ?_, hg, he⟩
  · rw [Finset.mem_singleton] at hi hi'; omega
  · rw [Finset.sum_singleton, fanTwoGatesMin, min_eq_left (hl j hj')]
    have p : 0 ≤ rungsSide c lo false j := (hlo _ _ (H.side false hj')).le
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hk).trans hC) p

/-- If among any `k` numbers in a row there is one with the property `p`, then `K ≤ k (m + 1)`, where `m` of the numbers below `K` have it. -/
theorem fanLightBlocks_dense (p : ℕ → Prop) [DecidablePred p] {k : ℕ} (hk : 1 ≤ k) (K : ℕ) (h : ∀ i, i + k ≤ K → ∃ j, i ≤ j ∧ j < i + k ∧ p j) : K ≤ k * (((Finset.range K).filter p).card + 1) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    by_cases hK : K < k
    · exact hK.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + k := ⟨K - k, by omega⟩
      have h1 := ih K' (by omega) fun i hi => h i (by omega)
      obtain ⟨j, j1, j2, j3⟩ := h K' le_rfl
      have h2 : insert j ((Finset.range K').filter p) ⊆ (Finset.range (K' + k)).filter p := fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 j2, j3⟩
        · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 x1; omega), x2⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_insert_of_notMem (by simp; omega)] at h3
      calc K' + k ≤ k * (((Finset.range K').filter p).card + 1) + k := by omega
        _ = k * (((Finset.range K').filter p).card + 1 + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Items (1) and (2)**: the short links are at most `v`, and among any `k` in a row one has the length `v`.  The others have any lengths; any number of gaps, any rungs, any long links, any two ends.  All these ladders are in the class with `C = 2 k`. -/
theorem fanLightBlocks_pattern (H : RungsLadder G B K c) (hK : 0 < K) {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ j < K, rungsSide c lo false j ≤ v)
    (hv : ∀ i, i + k ≤ K → ∃ j, i ≤ j ∧ j < i + k ∧ rungsSide c lo false j = v) (hl : ∀ j < K, rungsSide c lo false j ≤ rungsSide c lo true j) (hg : g ∈ B) (he : e ∈ B) : FanLightBlocks k (2 * k) G B lo g e := by
  classical
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Ξ : Finset ℕ := (Finset.range K).filter fun j => rungsSide c lo false j = v with hΞ
  by_cases h0 : Ξ.Nonempty
  swap
  · refine fanLightBlocks_few H hK (k := k) ?_ (by linarith) hlo hl hg he
    by_contra h
    obtain ⟨j, -, j2, j3⟩ := hv 0 (by omega)
    exact h0 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), j3⟩⟩
  have hm : ∀ j ∈ Ξ, fanTwoGatesMin c lo j = v := fun j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    rw [fanTwoGatesMin, min_eq_left (hl j (Finset.mem_range.1 j1)), j2]
  have v0 : 0 < v := by
    obtain ⟨j, hj⟩ := h0
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    rw [← j2]; exact hlo _ _ (H.side false (Finset.mem_range.1 j1))
  refine ⟨K, c, Ξ, H, Finset.filter_subset _ _, h0, fun i hi => ?_, fun i hi j hj _ _ => ?_, ?_, hg, he⟩
  · obtain ⟨j, j1, j2, j3⟩ := hv i hi
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), j3⟩, j1, j2⟩
  · rw [hm i hi, hm j hj]
    have : v ≤ 2 * k * v := le_mul_of_one_le_left v0.le (by linarith)
    exact ⟨this, this⟩
  · rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj => hs j (Finset.mem_range.1 hj)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ v0.le
    have d : K ≤ k * (Ξ.card + 1) := fanLightBlocks_dense (fun j => rungsSide c lo false j = v) hk K hv
    have c1 : 1 ≤ Ξ.card := Finset.card_pos.2 h0
    have d' : K ≤ 2 * k * Ξ.card := d.trans (by
      rw [mul_comm 2 k, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast d'

/-- **Blocks of three columns, one algorithm, one constant**: the ratio is at most `min(ϑ, 2) - 10⁻⁸⁸`. -/
theorem fanLightBlocks_ratio_three {I : Instance} (h : FanLightBlocks 3 6 I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 88)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 88 :=
  fanManyGates_rule h2 (by norm_num) (h.plan (by norm_num) h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (by norm_num [fanLightBlocksStep]))

end Ratio

/-! ## Examples: any rungs, any long links, any two ends -/

section Example

/-- **Ladders with given short links `α`, long links `β` and rungs `r`, as instances**, with all intervals of the factor `θ`. -/
theorem fanLightBlocks_instance {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, α j ≤ β j) {θ : ℝ} (h1 : 1 ≤ θ) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c a i ∧ I.t = c b k := by
  have H := rungsGraph_ladder n
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H r α β
  have pos : ∀ a b, BranchLink (rungsGraph n) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact hr i) fun a i hi => by
    cases a
    · rw [f2 i hi]; exact hα i
    · rw [f3 i hi]; exact (hα i).trans_le (hβ i)
  have pos' : ∀ E ∈ (rungsGraph n).edgeSet, 0 < φ E := fun E hE => by
    induction E with
    | _ a b => exact pos a b ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩
  obtain ⟨I, hI⟩ : ∃ I : Known, I = { n := 2 * (n + 1)
                                      G := rungsGraph n
                                      connected := rungsGraph_connected n
                                      lo := φ
                                      hi := fun E => θ * φ E
                                      lo_pos := pos'
                                      lo_le_hi := fun E hE => le_mul_of_one_le_left (pos' E hE).le h1
                                      s := rungsNode n a i
                                      t := rungsNode n b k
                                      s_ne_t := fun h => hne (by obtain ⟨h1, h2⟩ := rungsNode_inj hi hk h; rw [h1, h2]) } := ⟨_, rfl⟩
  have hv : I.vartheta = θ := by
    subst hI
    have : Nonempty (rungsGraph n).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph n).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  subst hI
  exact ⟨_, rungsNode n, H, hv, f1, f3, f2, rfl, rfl⟩

/-- **Item (2), blocks of at most `m` columns, for every `m`.**  `n ≥ 1` gaps; the short links `α j` are positive and at most `1`, and among any `m` in a row one is `1`; the others have **any** lengths.  Any rungs `r > 0`, any long links `β j ≥ α j`, and `s`, `t` are any two different nodes.  For every choice of true
weights the ratio of one algorithm, which depends on `m` only, is at most `min(θ, 2)` minus a positive number that depends on `m` only. -/
theorem fanLightBlocks_example {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hα1 : ∀ j, α j ≤ 1) (h : ∀ i, i + m ≤ n → ∃ j, i ≤ j ∧ j < i + m ∧ α j = 1) (hβ : ∀ j, α j ≤ β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ)
    (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    0 < fanLightBlocksRate m (2 * m) ∧ ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c a i ∧ I.t = c b k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (fanLightBlocksRate m (2 * m))) J ≤ min θ 2 - fanLightBlocksRate m (2 * m) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨div_pos one_pos (by have := fanLightBlocks_large hm; positivity), ?_⟩
  obtain ⟨I, c, H, hv, f1, f3, f2, e1, e2⟩ := fanLightBlocks_instance (r := r) (α := α) (β := β) hr hα hβ (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, f1, f3, f2, e1, e2, fun J hJ => ?_⟩
  obtain ⟨K, w, h'⟩ := J
  subst hJ
  have q := fanLightBlocks_ratio (C := 2 * m) (by linarith) (I := ⟨_, w, h'⟩) (fanLightBlocks_pattern H hn hm (v := 1) (fun a b hab => K.lo_pos _ hab.1) (fun j hj => by rw [f2 j hj]; exact hα1 j)
    (fun i hi => by obtain ⟨j, j1, j2, j3⟩ := h i hi; exact ⟨j, j1, j2, by rw [f2 j (by omega), j3]⟩) (fun j hj => by rw [f2 j hj, f3 j hj]; exact hβ j) (Finset.mem_univ _) (Finset.mem_univ _)) (h1.trans hv.ge) (hv.le.trans h2)
  rw [hv] at q
  exact q

/-- **Item (1) in full: the pattern `1, ε, ε, 1, ε, ε, …`.**  `n ≥ 1` gaps; the short links are `1` in every third gap, beginning anywhere (`p`), and `ε` in the others, for any `0 < ε ≤ 1`; any rungs `r > 0`; any long links `β j` at least as long as the short ones; `s` and `t` are any two different nodes.  All
intervals have the factor `θ`, `5/3 ≤ θ ≤ 2`.  For every choice of true weights the ratio of one algorithm is at most `min(θ, 2) - 10⁻⁸⁸`, whatever `n`, `p`, `ε`, `r`, `β`, `s` and `t` are. -/
theorem fanLightBlocks_example_three {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 1) {r β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hβ : ∀ j, (if (j + p) % 3 = 0 then 1 else ε) ≤ β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2)
    {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = if (j + p) % 3 = 0 then 1 else ε) ∧
      I.s = c a i ∧ I.t = c b k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 88)) J ≤ min θ 2 - 1 / 10 ^ 88 := by
  have α0 : ∀ j, (0 : ℝ) < if (j + p) % 3 = 0 then 1 else ε := fun j => by split_ifs; exacts [one_pos, h0]
  have α1 : ∀ j, (if (j + p) % 3 = 0 then 1 else ε) ≤ (1 : ℝ) := fun j => by split_ifs; exacts [le_rfl, hε]
  obtain ⟨I, c, H, hv, f1, f3, f2, e1, e2⟩ := fanLightBlocks_instance (r := r) (α := fun j => if (j + p) % 3 = 0 then 1 else ε) (β := β) hr α0 hβ (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, f1, f3, f2, e1, e2, fun J hJ => ?_⟩
  obtain ⟨K, w, h'⟩ := J
  subst hJ
  have cl := fanLightBlocks_pattern (g := K.s) (e := K.t) H hn (k := 3) (by norm_num) (v := 1) (fun a b hab => K.lo_pos _ hab.1) (fun j hj => by rw [f2 j hj]; exact α1 j) (fun i hi => by
    obtain ⟨j, j1, j2, j3⟩ : ∃ j, i ≤ j ∧ j < i + 3 ∧ (j + p) % 3 = 0 := ⟨i + (3 - (i + p) % 3) % 3, by omega, by omega, by omega⟩
    exact ⟨j, j1, j2, by rw [f2 j (by omega)]; exact ite_eq_left j3⟩) (fun j hj => by rw [f2 j hj, f3 j hj]; exact hβ j) (Finset.mem_univ _) (Finset.mem_univ _)
  rw [show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num] at cl
  have q := fanLightBlocks_ratio_three (I := ⟨_, w, h'⟩) cl (h1.trans hv.ge) (hv.le.trans h2)
  rw [hv] at q
  exact q

/-- **At most `m` gaps with short links of any lengths** `α j > 0`; any rungs, any long links `β j ≥ α j`, any two ends.  The ratio of one algorithm, which depends on `m` only, is at most `min(θ, 2)` minus a positive number that depends on `m` only. -/
theorem fanLightBlocks_example_few {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : n ≤ m) {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, α j ≤ β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n)
    (hne : (a, i) ≠ (b, k)) :
    0 < fanLightBlocksRate m m ∧ ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c a i ∧ I.t = c b k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (fanLightBlocksRate m m)) J ≤ min θ 2 - fanLightBlocksRate m m := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hn.trans hm
  refine ⟨div_pos one_pos (by have := fanLightBlocks_large (hn.trans hm); positivity), ?_⟩
  obtain ⟨I, c, H, hv, f1, f3, f2, e1, e2⟩ := fanLightBlocks_instance (r := r) (α := α) (β := β) hr hα hβ (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, f1, f3, f2, e1, e2, fun J hJ => ?_⟩
  obtain ⟨K, w, h'⟩ := J
  subst hJ
  have q := fanLightBlocks_ratio (C := m) m1 (I := ⟨_, w, h'⟩) (fanLightBlocks_few H hn hm le_rfl (fun a b hab => K.lo_pos _ hab.1) (fun j hj => by rw [f2 j hj, f3 j hj]; exact hβ j) (Finset.mem_univ _) (Finset.mem_univ _)) (h1.trans hv.ge) (hv.le.trans h2)
  rw [hv] at q
  exact q

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks
