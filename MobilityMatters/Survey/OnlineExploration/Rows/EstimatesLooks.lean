module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesChords

@[expose] public section

/-!
# Online exploration, variant `estimates`: several looks, a gain of useful size on theta graphs, and `K_{2,m}` for every `m`

Hub task #7524, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives robot strategies on
two classes of graphs, not on all instances.

## Results

1. **All theta graphs** (`looksRule_theta`): three paths of any lengths, any `s` and `t`, all announced intervals.  The ratio is at most
   `min(ϑ, 2) - 1/100` for `5/3 ≤ ϑ ≤ 201/100`.  More exactly it is at most `ϑ - looksGain ϑ` with `looksGain ϑ = (ϑ - 1)³ / ((ϑ + 1) (7 ϑ - 3))`
   for every `ϑ > 1`: the gain is `1/33` at `ϑ = 2` and `1/78` at `ϑ = 5/3`.  `EstimatesChords` had about `10⁻⁹`.
   The same holds for **all graphs whose 2-connected parts `B` have at most `|B| + 1` links** (`looksRule_few`), with any number of nodes and blocks.
   The plan for one part (`looks_plan`) covers equal entry and exit.
2. **A class with an unbounded number of chords** (`looksRule_hubs`): `K_{2,m}` for every `m`, `s` and `t` the two hubs, all intervals.  The ratio is at most
   `looksRatio ϑ = (3 ϑ - 1)/(ϑ + 1)`, for `1 < ϑ < 3`.  This is below `min(ϑ, 2)` by an amount that depends on `ϑ` only: `5/3` at `ϑ = 2`, `3/2` at `ϑ = 5/3`.
   These graphs are 2-connected (`looksGraph_two`) and have `m - 1` links more than a spanning tree (`looksGraph_unbounded`).
3. **Trees of such blocks** (`looksRule_tree`, `looksRule_mixed`): every `K_{2,m}` block is entered at a hub and left at a hub, at the same one or the other.

One algorithm, `looksRule`, does all this; on every instance it has ratio at most `ϑ` (`looksRule_solves`).

## The rule for a block with few links (`looks_plan`)

Let `P` be a shortest walk for the lower ends, `L` its lower weight, `ε` the gain.

* If following `P` always has ratio at most `ϑ - ε`, do that.  Otherwise some walk `Q` beats it for some weights, and the links `D` used by both `P` and `Q` have together
  a lower weight below `ε L/(ϑ - 1)` (`chords_shared`).
* *First look*: a round trip through everything that `D` connects to the entry.  Let `U` be the least weight of a walk for the revealed weights and the upper ends
  of the others, and `c` the cheapest link out of this part; `c` is revealed.
* If `(3 ϑ - 1) c ≥ (ϑ - 1) U`, follow the walk with weight `U`.  Every offline walk uses a link out of the part, and on this link nothing is lost
  (`chords_cut`).
* Otherwise *look again*, now over `c` as well, and follow the best walk for what is known then.  This costs `2 c` more, and `c` is small.

**After two looks every hidden link is in `D`** (`looks_hidden`).  Without `D`, both `P` and `Q` still need two links each that touch the part looked at, and these four
links are different.  A further link outside `D` would make more than `|B| + 1`.  A shortest walk uses each link at most twice (`looks_twice`),
so the hidden links cost at most `2 (ϑ - 1)` times the lower weight of `D`.  No scales are needed; this is why the gain is not tiny.

## The rule for two hubs (`looks_hubs_open`, `looks_hubs_closed`)

At the hub `u` all links `a x` of `u` are revealed; `b x` is the link from `x` to the other hub `v`.
Call `x` *light* if `a x ≤ (ϑ - 1)/2 · lo (b x)`.

* Visit all light nodes from `u` and return.  This is the best way to serve them, and it reveals their `b x`.
* Choose the node for the crossing: the light ones with the true price, the others with the worst price.
* From hub to hub: serve the nodes with `a x ≤ (ϑ + 1)/2 · lo (b x)` from `u`, cross, and serve the rest from `v`.
* Back to `u`: cross first.  At `v` everything is revealed; choose the best way back and serve every other node on its cheaper side.

Offline, every node costs its cheaper round trip, except one node that is crossed (`LooksHubs.cross`) or two crossings (`LooksHubs.cross_back`).

## Numerical search (before the proofs, not used in them; 7.5 CPU-minutes)

The largest ratios found by local search over the lower ends.  Theta graphs with 4 to 6 nodes (up to 64 weight functions with values `lo`, `ϑ lo` each), all `s` and `t`;
`K_{2,m}` with `m = 2, 3, 4`.  These are not upper limits; the proofs are.

| strategy | `ϑ = 2` | proved | `ϑ = 5/3` | proved |
|---|---|---|---|---|
| rule for few links, on theta graphs | 1.9697 | 1.9697 | 1.6538 | 1.6538 |
| the same, only when it looks | 1.708 | | 1.502 | |
| rule for two hubs, from hub to hub | 1.649 | 1.6667 | 1.481 | 1.5 |
| rule for two hubs, round trip | 1.460 | 1.6667 | 1.244 | 1.5 |

The worst cases of the first rule are those where it follows `P`, up to the threshold at which it starts to look.

## Status

| source | Lean | status |
|---|---|---|
| (none) one more look keeps a plan online | `looks_online`, `looks_step` | PROVED (hypothesis: a good continuation for every outcome of the look) |
| (none) a shortest walk uses every link at most twice | `looks_save`, `looks_twice` | PROVED (hypotheses: weights `> 0`, the walk is shortest) |
| (none) what is hidden after two looks | `looks_hidden` | PROVED (hypotheses: at most `|B| + 1` links, both parts closed under the shared links) |
| (none) a plan for a block with few links | `looks_plan` | PROVED (hypotheses: `1 < θ`, at most `|B| + 1` links, a walk through all nodes exists, lower ends `> 0`) |
| (none) ratio at most `ϑ - looksGain ϑ` | `looksRule_few` | PROVED (hypotheses: `ChordsBounded 2`, `1 < ϑ`) |
| (none) ratio at most `min(ϑ, 2) - 1/100` | `looksRule_few_min` | PROVED (hypotheses: `ChordsBounded 2`, `5/3 ≤ ϑ ≤ 201/100`) |
| (none) the same on all theta graphs; `65/33` at `ϑ = 2` | `looksRule_theta`, `looksRule_theta_two` | PROVED (hypotheses: `ChordsTheta 3`, `5/3 ≤ ϑ ≤ 201/100`; `ϑ = 2`) |
| (none) offline walks between and around two hubs | `LooksHubs.serve`, `LooksHubs.cross`, `LooksHubs.cross_back` | PROVED (hypotheses: `LooksHubs`, weights `≥ 0`) |
| (none) plans for two hubs | `looks_hubs_open`, `looks_hubs_closed` | PROVED (hypotheses: `LooksHubs`, a third node, `1 < θ ≤ 3`, lower ends `> 0`) |
| (none) ratio at most `(3 ϑ - 1)/(ϑ + 1) < min(ϑ, 2)` on `K_{2,m}` | `looksRule_hubs` | PROVED (hypotheses: `LooksHubs` with hubs `s` and `t`, `1 < ϑ < 3`) |
| (none) trees of blocks | `looks_layout`, `looksRule_tree`, `looksRule_mixed` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `LooksBlock`, `1 < ϑ ≤ 3`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `looksRule` | `looksRule_solves` | PROVED (no hypothesis: every instance) |
| (none) the instances on `K_{2,m+2}` exist for every `m` and `ϑ ≥ 1`, are 2-connected, with unbounded excess of links | `looksKnown`, `looksKnown_vartheta`, `looksGraph_two`, `looksGraph_unbounded` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* `K_{2,m}` with `s` or `t` at a node that is not a hub, for `m ≥ 4`.
* Outerplanar graphs, ladders, and graphs of `r` long paths between two nodes with a gain that does not depend on `r`.  `K_{2,m}` is easier than these, because all links are
  revealed once both hubs were visited.
* Blocks with `|B| + 2` links or more in general: there more than two looks can be needed, and only `chordsRule` applies, with its tiny gain.
* The best ratio on theta graphs.  The search of `EstimatesChords` found nothing above `1.5` for the best strategy at `ϑ = 2`.
* A lower bound (item (3) of the brief): no class that forces `min(ϑ, 2)` was found.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords

/-! ## Several looks: walks that are continued after new weights are revealed -/

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {g e p q r : V}

/-- A link of a block, read backwards. -/
theorem looks_symm {a b : V} (h : BranchLink G B a b) : BranchLink G B b a := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- **A way in the block** from `p` to `q`; it need not visit all nodes. -/
structure LooksWay (G : SimpleGraph V) (B : Finset V) (p q : V) (l : List V) : Prop where
  head : l.head? = some p
  last : l.getLast? = some q
  chain : l.IsChain (BranchLink G B)
  sub : ∀ v ∈ l, v ∈ B

/-- Two walks that meet in `p`. -/
theorem looks_glue {l T : List V} (hl : l.getLast? = some p) (hT : T.head? = some p) :
    ∃ A T', l = A ++ [p] ∧ T = p :: T' ∧ l.dropLast ++ T = A ++ p :: T' := by
  obtain ⟨A, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  cases T with
  | nil => simp at hT
  | cons a T' =>
    obtain rfl : a = p := by simpa using hT
    exact ⟨A, T', rfl, rfl, by simp⟩

/-- The prices of two walks one after the other add up. -/
theorem looks_glue_weight (w : Sym2 V → ℝ) {l T : List V} (hl : l.getLast? = some p) (hT : T.head? = some p) :
    walkWeight w (l.dropLast ++ T) = walkWeight w l + walkWeight w T := by
  obtain ⟨A, T', h1, h2, h3⟩ := looks_glue hl hT
  rw [h3, h1, h2, modes_append_weight]

/-- The nodes of two walks one after the other. -/
theorem looks_glue_mem {l T : List V} (hl : l.getLast? = some p) (hT : T.head? = some p) (v : V) :
    v ∈ l.dropLast ++ T ↔ v ∈ l ∨ v ∈ T := by
  obtain ⟨A, T', h1, h2, h3⟩ := looks_glue hl hT
  rw [h3, h1, h2]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- Two ways one after the other. -/
theorem LooksWay.glue {l T : List V} (hl : LooksWay G B p q l) (hT : LooksWay G B q r T) : LooksWay G B p r (l.dropLast ++ T) := by
  refine ⟨?_, ?_, ?_, fun v hv => ((looks_glue_mem hl.last hT.head v).1 hv).elim (hl.sub v) (hT.sub v)⟩
  all_goals obtain ⟨A, T', h1, h2, h3⟩ := looks_glue hl.last hT.head
  · rw [h3, modes_head_mid A _ [] q, ← h1]; exact hl.head
  · rw [h3, modes_last_mid, ← h2]; exact hT.last
  · rw [h3, modes_chain_mid, ← h1, ← h2]; exact ⟨hl.chain, hT.chain⟩

/-- A way through all nodes. -/
theorem LooksWay.tour {l : List V} (hl : LooksWay G B p q l) (h : ∀ v ∈ B, v ∈ l) : ModesTour G B p q l :=
  ⟨hl.head, hl.last, hl.chain, fun v => ⟨hl.sub v, h v⟩⟩

/-- A walk through all nodes is a way. -/
theorem looks_way {l : List V} (h : ModesTour G B p q l) : LooksWay G B p q l := ⟨h.head, h.last, h.chain, fun v => (h.mem v).1⟩

/-- **One more look keeps the plan online**: walk along `l`, then follow a plan that may depend on all weights revealed on `l`. -/
theorem looks_online [DecidableEq V] {l : List V} (hl : l.getLast? = some p) (hi : Sym2 V → ℝ) {W : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V}
    (hon : ∀ ν, ModesOnline (W ν)) (hh : ∀ ν w, (W ν w).head? = some p) : ModesOnline fun w => l.dropLast ++ W (chordsSeen l hi w) w := by
  classical
  intro w w'
  have pre : ∀ ν w, l <+: l.dropLast ++ W ν w := fun ν w => by
    obtain ⟨A, T', h1, -, h3⟩ := looks_glue hl (hh ν w)
    rw [h3, h1]; exact ⟨T', by simp⟩
  by_cases hall : ∀ E, (∃ x ∈ l, x ∈ E) → w E = w' E
  · have hs : chordsSeen l hi w = chordsSeen l hi w' := by
      funext E
      unfold chordsSeen
      split_ifs with h
      · exact hall E h
      · rfl
    rcases hon (chordsSeen l hi w) w w' with h | ⟨q, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
    · left; simp only [← hs, h]
    · right
      refine ⟨l.dropLast ++ q, E, (List.prefix_append_right_inj _).2 h1, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, h4⟩
      show _ <+: l.dropLast ++ W (chordsSeen l hi w') w'
      rw [← hs]; exact (List.prefix_append_right_inj _).2 h2
  · push Not at hall
    obtain ⟨E, h1, h2⟩ := hall
    exact Or.inr ⟨l, E, pre _ _, pre _ _, h1, h2⟩

/-- **One more look**, as a step in the construction of a plan: it is enough to have a good continuation for every possible outcome `ν`. -/
theorem looks_step [DecidableEq V] {l : List V} (hl : LooksWay G B g p l) (hi : Sym2 V → ℝ) {Good : (Sym2 V → ℝ) → List V → Prop}
    (h : ∀ ν, ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B p e (W w)) ∧ ∀ w, chordsSeen l hi w = ν → Good w (l.dropLast ++ W w)) :
    ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B g e (W w)) ∧ ∀ w, Good w (W w) := by
  choose W h1 h2 h3 using h
  exact ⟨_, looks_online hl.last hi h1 fun ν w => (h2 ν w).head, fun w => hl.glue (h2 _ w), fun w => h3 _ w rfl⟩

/-- What is known after a look: revealed weights are exact, the others are replaced by `hi`. -/
theorem looks_seen [DecidableEq V] {l : List V} {hi w : Sym2 V → ℝ} {E : Sym2 V} {x : V} (hx : x ∈ l) (hE : x ∈ E) : chordsSeen l hi w E = w E :=
  ite_eq_left ⟨x, hx, hE⟩

/-- The two cases of `chordsSeen`. -/
theorem looks_seen_cases [DecidableEq V] (l : List V) (hi w : Sym2 V → ℝ) (E : Sym2 V) :
    chordsSeen l hi w E = w E ∨ ((∀ x ∈ l, x ∉ E) ∧ chordsSeen l hi w E = hi E) := by
  by_cases h : ∃ x ∈ l, x ∈ E
  · exact Or.inl (ite_eq_left h)
  · refine Or.inr ⟨fun x hx hE => h ⟨x, hx, hE⟩, ite_eq_right h⟩

/-- A walk that starts in a closed set stays in it. -/
theorem looks_stay {R : V → V → Prop} {S : V → Prop} (h : ∀ a b, R a b → S a → S b) : ∀ (l : List V) (x : V), (x :: l).IsChain R → S x → ∀ v ∈ x :: l, S v
  | [], x, _, hx, v, hv => by rw [List.mem_singleton.1 hv]; exact hx
  | y :: l, x, hc, hx, v, hv => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hx
    · exact looks_stay h l y hc.2 (h x y hc.1 hx) v hv

/-- Reversing a walk does not change its weight. -/
theorem looks_reverse (w : Sym2 V → ℝ) : ∀ l : List V, walkWeight w l.reverse = walkWeight w l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := looks_reverse w (b :: l)
    rw [List.reverse_cons] at ih
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append, modes_append_weight, ih]
    simp only [walkWeight]
    rw [Sym2.eq_swap (a := b)]; ring

/-- Walk weights are additive in the link weights. -/
theorem looks_weight_add (f h : Sym2 V → ℝ) : ∀ l : List V, walkWeight (fun E => f E + h E) l = walkWeight f l + walkWeight h l
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | a :: b :: l => by
    have := looks_weight_add f h (b :: l)
    simp only [walkWeight] at this ⊢
    rw [this]; ring

end Walks

/-! ## A shortest walk uses every link at most twice -/

section Twice

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {g e p q : V}

/-- How often a walk goes from `p` to `q` in one step. -/
def looksDir (p q : V) : List V → ℕ
  | a :: b :: l => (if a = p ∧ b = q then 1 else 0) + looksDir p q (b :: l)
  | _ => 0

/-- The first step from `p` to `q`. -/
theorem looksDir_split : ∀ l : List V, 0 < looksDir p q l → ∃ A M, l = A ++ p :: q :: M ∧ looksDir p q l = looksDir p q (q :: M) + 1
  | [], h => by simp [looksDir] at h
  | [_], h => by simp [looksDir] at h
  | a :: b :: l, h => by
    by_cases hab : a = p ∧ b = q
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨[], l, rfl, by simp [looksDir, Nat.add_comm]⟩
    · have h0 : looksDir p q (a :: b :: l) = looksDir p q (b :: l) := by simp [looksDir, hab]
      rw [h0] at h ⊢
      obtain ⟨A, M, h1, h2⟩ := looksDir_split (b :: l) h
      exact ⟨a :: A, M, by rw [h1]; rfl, h2⟩

/-- The uses of a link are the steps in both directions. -/
theorem looksDir_use (hpq : p ≠ q) : ∀ l : List V, modesUse s(p, q) l = looksDir p q l + looksDir q p l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := looksDir_use hpq (b :: l)
    simp only [modesUse, looksDir, ih]
    have : (if s(a, b) = s(p, q) then 1 else 0) = (if a = p ∧ b = q then 1 else 0) + if a = q ∧ b = p then 1 else 0 := by
      by_cases h1 : a = p ∧ b = q
      · obtain ⟨rfl, rfl⟩ := h1
        have : ¬ (a = b ∧ b = a) := fun h => hpq h.1
        simp [this]
      · by_cases h2 : a = q ∧ b = p
        · obtain ⟨rfl, rfl⟩ := h2
          simp [h1, Sym2.eq_swap]
        · have : s(a, b) ≠ s(p, q) := fun h => (Sym2.eq_iff.1 h).elim h1 h2
          simp [h1, h2, this]
    rw [this]; ring

/-- **Two steps in the same direction can be saved**: walk the part between them backwards. -/
theorem looks_save {l : List V} (hl : ModesTour G B g e l) (hpq : p ≠ q) (h : 2 ≤ looksDir p q l) :
    BranchLink G B p q ∧ ∃ l', ModesTour G B g e l' ∧ ∀ w : Sym2 V → ℝ, walkWeight w l = walkWeight w l' + 2 * w s(p, q) := by
  obtain ⟨A, M, h1, h2⟩ := looksDir_split (p := p) (q := q) l (by omega)
  obtain ⟨N, C, h3, -⟩ := looksDir_split (p := p) (q := q) (q :: M) (by omega)
  cases N with
  | nil => exact absurd (List.cons.inj h3).1.symm hpq
  | cons a N =>
    obtain ⟨rfl, rfl⟩ : q = a ∧ M = N ++ p :: q :: C := List.cons.inj h3
    subst h1
    obtain ⟨k1, k2, k3, k4⟩ := hl
    have c1 := (modes_chain_mid _ _ _).1 k3
    have c2 := List.isChain_cons_cons.1 c1.2
    have c3 := (modes_chain_mid (q :: N) (q :: C) p).1 c2.2
    have c4 := List.isChain_cons_cons.1 c3.2
    have hrev : (p :: (N.reverse ++ [q])) = (q :: N ++ [p]).reverse := by simp
    refine ⟨c2.1, A ++ p :: (N.reverse ++ q :: C), ⟨?_, ?_, ?_, fun v => ?_⟩, fun w => ?_⟩
    · rw [modes_head_mid A _ (q :: (N ++ p :: q :: C)) p]; exact k1
    · rw [modes_last_mid] at k2 ⊢
      rw [show p :: (N.reverse ++ q :: C) = (p :: N.reverse) ++ q :: C by simp, modes_last_mid]
      rwa [show p :: q :: (N ++ p :: q :: C) = (p :: q :: N ++ [p]) ++ q :: C by simp, modes_last_mid] at k2
    · refine (modes_chain_mid _ _ _).2 ⟨c1.1, ?_⟩
      rw [show p :: (N.reverse ++ q :: C) = (p :: N.reverse) ++ q :: C by simp, modes_chain_mid]
      refine ⟨?_, c4.2⟩
      rw [show p :: N.reverse ++ [q] = (q :: N ++ [p]).reverse by simp, List.isChain_reverse]
      exact c3.1.imp fun _ _ => looks_symm
    · rw [← k4 v]
      simp only [List.mem_append, List.mem_cons, List.mem_reverse]
      tauto
    · have e1 : walkWeight w (p :: (N.reverse ++ q :: C)) = walkWeight w (q :: N ++ [p]) + walkWeight w (q :: C) := by
        rw [show p :: (N.reverse ++ q :: C) = (p :: N.reverse) ++ q :: C by simp, modes_append_weight,
          show p :: N.reverse ++ [q] = (q :: N ++ [p]).reverse by simp, looks_reverse]
      have e2 : walkWeight w (p :: q :: (N ++ p :: q :: C)) = w s(p, q) + (walkWeight w (q :: N ++ [p]) + (w s(p, q) + walkWeight w (q :: C))) := by
        have := modes_append_weight w (q :: N) (q :: C) p
        simp only [List.cons_append, walkWeight] at this ⊢
        rw [this]
      rw [modes_append_weight, modes_append_weight w A (N.reverse ++ q :: C), e1, e2]; ring

/-- The weight of a walk on a set of links, by the number of uses. -/
theorem looks_use_weight (D : Finset (Sym2 V)) (h : Sym2 V → ℝ) : ∀ l : List V,
    walkWeight (fun E => if E ∈ D then h E else 0) l = ∑ E ∈ D, (modesUse E l : ℝ) * h E
  | [] => by simp [walkWeight, modesUse]
  | [_] => by simp [walkWeight, modesUse]
  | a :: b :: l => by
    have ih := looks_use_weight D h (b :: l)
    simp only [walkWeight, modesUse] at ih ⊢
    rw [ih]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]

/-- **A shortest walk uses every link at most twice**, so on the links `D` it pays at most twice their weight. -/
theorem looks_twice {w : Sym2 V → ℝ} (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) {R : List V} (hR : ModesTour G B g e R)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight w R ≤ walkWeight w Q) {D : Finset (Sym2 V)} (hD : D ⊆ chordsLinks G B) {h : Sym2 V → ℝ}
    (hh : ∀ E ∈ D, 0 ≤ h E) : walkWeight (fun E => if E ∈ D then h E else 0) R ≤ 2 * ∑ E ∈ D, h E := by
  have one : ∀ p q, p ≠ q → looksDir p q R ≤ 1 := fun p q hpq => by
    by_contra hc
    obtain ⟨h1, l', h2, h3⟩ := looks_save hR hpq (by omega)
    linarith [hmin l' h2, h3 w, hw p q h1]
  rw [looks_use_weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_right ?_ (hh E hE)
  induction E using Sym2.ind with
  | _ a b =>
    have hab := (chordsLinks_mk.1 (hD hE)).1.ne
    rw [looksDir_use hab]
    have h1 := one a b hab
    have h2 := one b a hab.symm
    exact_mod_cast (by omega : looksDir a b R + looksDir b a R ≤ 2)

end Twice

/-! ## After two looks only short links are hidden -/

section Hidden

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {g e : V}

/-- Without a used link out of `S` a walk stays on its side. -/
theorem looks_side {S : V → Prop} : ∀ (l : List V) (x : V), (¬ ∃ c d, S c ∧ ¬ S d ∧ s(c, d) ∈ chordsUsed (x :: l)) → ∀ v ∈ x :: l, (S v ↔ S x)
  | [], x, _, v, hv => by rw [List.mem_singleton.1 hv]
  | y :: l, x, h, v, hv => by
    have hxy : S y ↔ S x := by
      by_contra hc
      by_cases hx : S x
      · exact h ⟨x, y, hx, fun hy => hc ⟨fun _ => hx, fun _ => hy⟩, Finset.mem_insert_self _ _⟩
      · have hy : S y := by by_contra hy; exact hc ⟨fun h => absurd h hy, fun h => absurd h hx⟩
        exact h ⟨y, x, hy, hx, by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Iff.rfl
    · exact (looks_side l y (fun ⟨c, d, h1, h2, h3⟩ => h ⟨c, d, h1, h2, Finset.mem_insert_of_mem h3⟩) v hv).trans hxy

/-- **A walk with nodes on both sides uses a link between the sides.** -/
theorem looks_exit {S : V → Prop} {l : List V} {a b : V} (ha : a ∈ l) (hb : b ∈ l) (h1 : S a) (h2 : ¬ S b) :
    ∃ c d, S c ∧ ¬ S d ∧ s(c, d) ∈ chordsUsed l := by
  by_contra h
  cases l with
  | nil => simp at ha
  | cons x l => exact h2 ((looks_side l x h b hb).2 ((looks_side l x h a ha).1 h1))

open Classical in
/-- A walk from `S₁` over `S₂` to the rest uses two links outside `D` with an end in `S₂`, if both sets are closed under `D`. -/
theorem looks_two {D : Finset (Sym2 V)} {S₁ S₂ : V → Prop} (h12 : ∀ v, S₁ v → S₂ v) (c1 : ∀ a b, s(a, b) ∈ D → S₁ a → S₁ b)
    (c2 : ∀ a b, s(a, b) ∈ D → S₂ a → S₂ b) {F : List V} {b x : V} (hg : g ∈ F) (hb : b ∈ F) (hx : x ∈ F) (g1 : S₁ g) (b1 : ¬ S₁ b) (b2 : S₂ b)
    (x2 : ¬ S₂ x) : 2 ≤ ((chordsUsed F \ D).filter fun E => ∃ z ∈ E, S₂ z).card := by
  obtain ⟨c, d, h1, h2, h3⟩ := looks_exit hg hb g1 b1
  obtain ⟨c', d', h1', h2', h3'⟩ := looks_exit hb hx b2 x2
  have f1 : s(c, d) ∈ (chordsUsed F \ D).filter fun E => ∃ z ∈ E, S₂ z :=
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h3, fun h => h2 (c1 c d h h1)⟩, c, by simp, h12 c h1⟩
  have f2 : s(c', d') ∈ (chordsUsed F \ D).filter fun E => ∃ z ∈ E, S₂ z :=
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h3', fun h => h2' (c2 c' d' h h1')⟩, c', by simp, h1'⟩
  by_cases heq : s(c, d) = s(c', d')
  · obtain ⟨m, m', k1, k2, k3⟩ := looks_exit (S := fun v => S₂ v ∧ ¬ S₁ v) hb hg ⟨b2, b1⟩ fun h => h.2 g1
    have hcd : ¬ S₂ d := by
      rcases Sym2.eq_iff.1 heq with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact h2'
      · exact absurd (h12 _ h1) h2'
    refine Finset.one_lt_card.2 ⟨_, f1, s(m, m'), Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨k3, fun h => ?_⟩, m, by simp, k1.1⟩, fun h => ?_⟩
    · have k4 := c2 m m' h k1.1
      have k5 : S₁ m' := by by_contra k; exact k2 ⟨k4, k⟩
      exact k1.2 (c1 m' m (Sym2.eq_swap ▸ h) k5)
    · have : m ∈ s(c, d) := h ▸ Sym2.mem_mk_left m m'
      rcases Sym2.mem_iff.1 this with rfl | rfl
      · exact k1.2 h1
      · exact hcd k1.1
  · exact Finset.one_lt_card.2 ⟨_, f1, _, f2, heq⟩

/-- **After two looks only shared links are hidden.**  `P` and `Q` are walks through a block with at most `|B| + 1` links, `D` are the links used by both,
and `S₁ ⊂ S₂` are closed under `D`.  Then every link with both ends outside `S₂` is in `D`. -/
theorem looks_hidden {P Q : List V} (hP : ModesTour G B g e P) (hQ : ModesTour G B g e Q) (hk : (chordsLinks G B).card ≤ B.card + 1)
    {S₁ S₂ : V → Prop} (h12 : ∀ v, S₁ v → S₂ v) (c1 : ∀ a b, s(a, b) ∈ chordsUsed P ∩ chordsUsed Q → S₁ a → S₁ b)
    (c2 : ∀ a b, s(a, b) ∈ chordsUsed P ∩ chordsUsed Q → S₂ a → S₂ b) (hg : g ∈ B) (g1 : S₁ g) {b : V} (hb : b ∈ B) (b1 : ¬ S₁ b) (b2 : S₂ b)
    {x y : V} (hxy : BranchLink G B x y) (hx : ¬ S₂ x) (hy : ¬ S₂ y) : s(x, y) ∈ chordsUsed P ∩ chordsUsed Q := by
  classical
  by_contra hD
  have key : ∀ {P Q : List V}, ModesTour G B g e P → ModesTour G B g e Q → (∀ a b, s(a, b) ∈ chordsUsed P ∩ chordsUsed Q → S₁ a → S₁ b) →
      (∀ a b, s(a, b) ∈ chordsUsed P ∩ chordsUsed Q → S₂ a → S₂ b) → s(x, y) ∉ chordsUsed P → False := by
    intro P Q hP hQ c1 c2 hn
    have h2 := looks_two h12 c1 c2 ((hQ.mem g).2 hg) ((hQ.mem b).2 hb) ((hQ.mem x).2 hxy.2.1) g1 b1 b2 hx
    set N := (chordsUsed Q \ (chordsUsed P ∩ chordsUsed Q)).filter fun E => ∃ z ∈ E, S₂ z with hN
    have hPB : P.toFinset = B := by ext v; rw [List.mem_toFinset]; exact hP.mem v
    have h3 := chordsUsed_card P
    rw [hPB] at h3
    have h4 : Disjoint (chordsUsed P) N := Finset.disjoint_left.2 fun E h1 h2 => by
      have := Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1
      exact this.2 (Finset.mem_inter.2 ⟨h1, this.1⟩)
    have h5 : s(x, y) ∉ chordsUsed P ∪ N := fun h => (Finset.mem_union.1 h).elim hn fun h => by
      obtain ⟨z, hz, hz2⟩ := (Finset.mem_filter.1 h).2
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx hz2
      · exact hy hz2
    have h6 : insert s(x, y) (chordsUsed P ∪ N) ⊆ chordsLinks G B := Finset.insert_subset (chordsLinks_mk.2 hxy)
      (Finset.union_subset (chordsUsed_sub P hP.chain) fun E hE => chordsUsed_sub Q hQ.chain (Finset.mem_sdiff.1 (Finset.mem_filter.1 hE).1).1)
    have h7 := Finset.card_le_card h6
    rw [Finset.card_insert_of_notMem h5, Finset.card_union_of_disjoint h4] at h7
    omega
  by_cases h : s(x, y) ∈ chordsUsed P
  · have h' : s(x, y) ∉ chordsUsed Q := fun h' => hD (Finset.mem_inter.2 ⟨h, h'⟩)
    exact key hQ hP (fun a b hab => c1 a b (Finset.inter_comm (chordsUsed P) _ ▸ hab)) (fun a b hab => c2 a b (Finset.inter_comm (chordsUsed P) _ ▸ hab)) h'
  · exact key hP hQ c1 c2 h

end Hidden

/-! ## The gain on blocks with few links -/

section Gain

/-- **The gain** `(ϑ - 1)³ / ((ϑ + 1) (7 ϑ - 3))`: `1/33` at `ϑ = 2` and `1/78` at `ϑ = 5/3`. -/
noncomputable def looksGain (θ : ℝ) : ℝ := (θ - 1) ^ 3 / ((θ + 1) * (7 * θ - 3))

/-- **The ratio** `(3 ϑ - 1)/(ϑ + 1)` of the choice between a known dear link and an unknown one: `5/3` at `ϑ = 2`, `3/2` at `ϑ = 5/3`. -/
noncomputable def looksRatio (θ : ℝ) : ℝ := (3 * θ - 1) / (θ + 1)

variable {θ : ℝ}

/-- The defining equation of the gain. -/
theorem looksGain_eq (hθ : 1 < θ) : looksGain θ * ((θ + 1) * (7 * θ - 3)) = (θ - 1) ^ 3 :=
  div_mul_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne'

/-- The gain is positive. -/
theorem looksGain_pos (hθ : 1 < θ) : 0 < looksGain θ := div_pos (pow_pos (by linarith) 3) (mul_pos (by linarith) (by linarith))

/-- The defining equation of the ratio. -/
theorem looksRatio_eq (hθ : 1 ≤ θ) : (θ + 1) * looksRatio θ = 3 * θ - 1 := mul_div_cancel₀ _ (by linarith)

/-- A bound by `looksRatio`, without fractions. -/
theorem looksRatio_of {X O : ℝ} (hθ : 1 ≤ θ) (h : (θ + 1) * X ≤ (3 * θ - 1) * O) : X ≤ looksRatio θ * O := by
  rw [← looksRatio_eq hθ, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by linarith)

/-- The ratio is at least `1`. -/
theorem looksRatio_ge (hθ : 1 ≤ θ) : 1 ≤ looksRatio θ := by
  have := looksRatio_of (X := 1) (O := 1) hθ (by linarith)
  linarith

/-- The ratio plus the gain is at most `ϑ`. -/
theorem looksRatio_le (hθ : 1 < θ) : looksRatio θ ≤ θ - looksGain θ := by
  have h1 := looksGain_eq hθ
  have h2 := looksRatio_eq hθ.le
  have h3 := looksGain_pos hθ
  have h4 : (θ + 1) * (4 * looksGain θ) ≤ (θ + 1) * (7 * θ - 3) * looksGain θ := by nlinarith [mul_pos (by linarith : 0 < θ + 1) h3]
  have h5 : (θ + 1) * (looksGain θ * (θ - 1)) ≤ (θ - 1) * (θ - 1) ^ 2 := by
    have : 0 ≤ (θ + 1) * looksGain θ * (6 * θ - 2) := mul_nonneg (mul_nonneg (by linarith) h3.le) (by linarith)
    nlinarith
  have h6 : (θ + 1) * looksGain θ ≤ (θ - 1) ^ 2 := le_of_mul_le_mul_left (by linarith) (by linarith : 0 < θ - 1)
  nlinarith

/-- **The balance**: short links of weight `σ` cost at most `6 ϑ - 2` times their weight, and the gain pays for them. -/
theorem looks_balance (hθ : 1 < θ) {X O σ : ℝ} (hσ : (θ - 1) * σ ≤ looksGain θ * O) (hX : (θ + 1) * X ≤ (3 * θ - 1) * O) :
    X + (6 * θ - 2) * σ ≤ (θ - looksGain θ) * O := by
  have h1 := looksGain_eq hθ
  have h2 : (θ - 1) * (θ + 1) * (X + (6 * θ - 2) * σ) ≤ (θ - 1) * (θ + 1) * ((θ - looksGain θ) * O) := by
    have e1 := mul_le_mul_of_nonneg_left hσ (mul_nonneg (by linarith : 0 ≤ θ + 1) (by linarith : 0 ≤ 6 * θ - 2))
    have e2 := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ θ - 1)
    have e3 : looksGain θ * ((θ + 1) * (7 * θ - 3)) * O = (θ - 1) ^ 3 * O := by rw [h1]
    nlinarith
  exact le_of_mul_le_mul_left h2 (mul_pos (by linarith) (by linarith))

/-- The gain is at least `1/100` for `5/3 ≤ ϑ`. -/
theorem looksGain_ge (hθ : 5 / 3 ≤ θ) : 1 / 100 ≤ looksGain θ := by
  unfold looksGain
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (by linarith) (by linarith))]
  obtain ⟨t, rfl⟩ : ∃ t, θ = 5 / 3 + t := ⟨θ - 5 / 3, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3]

end Gain

/-! ## The rule for one block with at most `|B| + 1` links -/

section Few

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {g e : V}

/-- **The plan for a block with few links.**  A block with at most two links more than a spanning tree has an online plan with ratio
`ϑ - looksGain ϑ`, between any two nodes. -/
theorem looks_plan [Fintype V] {θ : ℝ} (hθ : 1 < θ) (hk : (chordsLinks G B).card ≤ B.card + 1) (hg : g ∈ B) (hT : ∃ l, ModesTour G B g e l)
    {lo : Sym2 V → ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - looksGain θ) W := by
  classical
  have hε := looksGain_pos hθ
  have hβ : 1 ≤ θ - looksGain θ := (looksRatio_ge hθ.le).trans (looksRatio_le hθ)
  obtain ⟨P, hP, hPmin⟩ := chords_shortest hT hlo
  by_cases hgood : ∀ w, ChordsOk G B lo θ w → ∀ Q, ModesTour G B g e Q → walkWeight w P ≤ (θ - looksGain θ) * walkWeight w Q
  · exact ⟨fun _ => P, modes_online_const P, fun _ => hP, hgood⟩
  push Not at hgood
  obtain ⟨w₀, hw₀, Q, hQ, hbad⟩ := hgood
  have hshare := chords_shared hβ hw₀ hP hQ (hPmin Q hQ) hbad
  have hDsub : chordsUsed P ∩ chordsUsed Q ⊆ chordsLinks G B := Finset.inter_subset_left.trans (chordsUsed_sub P hP.chain)
  have hidden := fun {S₁ S₂ : V → Prop} (h : ∀ v, S₁ v → S₂ v) a b => looks_hidden (S₁ := S₁) (S₂ := S₂) hP hQ hk h a b hg
  generalize chordsUsed P ∩ chordsUsed Q = D at hshare hDsub hidden
  rw [show θ - (θ - looksGain θ) = looksGain θ by ring] at hshare
  have hDlo : ∀ E ∈ D, 0 < lo E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact hlo a b (chordsLinks_mk.1 (hDsub hE))
  have hσ0 : 0 ≤ ∑ E ∈ D, lo E := Finset.sum_nonneg fun E hE => (hDlo E hE).le
  -- the first look
  obtain ⟨l₁, D₁, a1, a2, a3, a4, a5, a6⟩ := chords_look D g _ [g] ∅ le_rfl (Finset.empty_subset _) rfl rfl (List.isChain_singleton _) (by simp)
    (by simp [walkWeight])
  have way : ∀ {D' : Finset (Sym2 V)} {l : List V}, D' ⊆ chordsLinks G B → l.head? = some g → l.getLast? = some g →
      l.IsChain (fun a b => s(a, b) ∈ D') → LooksWay G B g g l := by
    intro D' l h1 h2 h3 h4
    refine ⟨h2, h3, h4.imp fun a b h => chordsLinks_mk.1 (h1 h), ?_⟩
    cases l with
    | nil => simp at h2
    | cons x l =>
      obtain rfl : x = g := by simpa using h2
      exact looks_stay (S := (· ∈ B)) (fun a b h _ => (chordsLinks_mk.1 (h1 h)).2.2) l x h4 hg
  have way1 := way hDsub a2 a3 a4
  have g1 : g ∈ l₁ := List.mem_of_getLast? a3
  let hi : Sym2 V → ℝ := fun E => θ * lo E
  -- facts for admitted weights
  have wD : ∀ w, ChordsOk G B lo θ w → ∀ D' ⊆ D, ∑ E ∈ D', w E ≤ θ * ∑ E ∈ D, lo E := fun w hw D' hD' => by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun E hE => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hD' fun E hE _ => mul_nonneg (by linarith) (hDlo E hE).le)
    induction E using Sym2.ind with
    | _ a b => exact (hw a b (chordsLinks_mk.1 (hDsub (hD' hE)))).2
  have small : ∀ w, ChordsOk G B lo θ w → ∀ R, ModesTour G B g e R → (θ - 1) * ∑ E ∈ D, lo E ≤ looksGain θ * walkWeight w R := fun w hw R hR => by
    have h1 := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b hab => by linarith [(hw a b hab).1]) R hR.chain
    have h2 := mul_le_mul_of_nonneg_left ((hPmin R hR).trans h1) hε.le
    linarith
  have seen : ∀ w, ChordsOk G B lo θ w → ∀ l a b, BranchLink G B a b → w s(a, b) ≤ chordsSeen l hi w s(a, b) ∧ chordsSeen l hi w s(a, b) ≤ θ * w s(a, b) := by
    intro w hw l a b hab
    have h1 := hw a b hab
    have h2 := hlo a b hab
    rcases looks_seen_cases l hi w s(a, b) with h | ⟨-, h⟩ <;> rw [h]
    · exact ⟨le_rfl, by nlinarith⟩
    · exact ⟨h1.2, mul_le_mul_of_nonneg_left h1.1 (by linarith)⟩
  -- the plan after the first look
  have main : ∀ ν : Sym2 V → ℝ, ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B g e (W w)) ∧ ∀ w, chordsSeen l₁ hi w = ν →
      ((∀ v ∈ B, v ∈ l₁.dropLast ++ W w) ∧ (ChordsOk G B lo θ w → ∀ R, ModesTour G B g e R →
        walkWeight w (l₁.dropLast ++ W w) ≤ (θ - looksGain θ) * walkWeight w R)) := by
    intro ν
    by_cases hν : ∀ a b, BranchLink G B a b → 0 < ν s(a, b)
    swap
    · refine ⟨fun _ => P, modes_online_const P, fun _ => looks_way hP, fun w hw => ⟨fun v hv => (looks_glue_mem a3 hP.head v).2 (Or.inr ((hP.mem v).2 hv)), fun hok => ?_⟩⟩
      refine absurd (fun a b hab => ?_) hν
      rw [← hw]; exact ((hlo a b hab).trans_le (hok a b hab).1).trans_le (seen w hok l₁ a b hab).1
    obtain ⟨T, hT1, hT2⟩ := chords_shortest hT hν
    -- replacing `R` by the walk on `ν`, if some link out of the first part has weight at least `c`
    have cut : ∀ w, chordsSeen l₁ hi w = ν → ChordsOk G B lo θ w → ∀ R, ModesTour G B g e R → ∀ c : ℝ,
        (∀ a b, BranchLink G B a b → a ∈ l₁ → b ∉ l₁ → c ≤ ν s(a, b)) → (∃ b ∈ B, b ∉ l₁) → walkWeight ν T + (θ - 1) * c ≤ θ * walkWeight w R := by
      intro w hw hok R hR c hc hb
      refine (add_le_add_left (hT2 R hR) _).trans ?_
      obtain ⟨b, hb, hb'⟩ := hb
      cases R with
      | nil => have := hR.head; simp at this
      | cons x R =>
        obtain rfl : x = g := by simpa using hR.head
        refine chords_cut (S := l₁) (fun a b hab => ?_) (fun a b hab ha hb => ?_) R x hR.chain g1 ⟨b, (hR.mem b).2 hb, hb'⟩
        · rw [← hw]; exact (seen w hok l₁ a b hab).2
        · have h1 := hc a b hab ha hb
          rw [← hw, looks_seen ha (Sym2.mem_mk_left a b)] at h1 ⊢
          nlinarith
    let Z := (chordsLinks G B).filter fun E => ∃ a ∈ l₁, ∃ b, b ∉ l₁ ∧ E = s(a, b)
    have hZ : ∀ a b, BranchLink G B a b → a ∈ l₁ → b ∉ l₁ → s(a, b) ∈ Z := fun a b hab ha hb =>
      Finset.mem_filter.2 ⟨chordsLinks_mk.2 hab, a, ha, b, hb, rfl⟩
    have costW : ∀ w, ChordsOk G B lo θ w → walkWeight w l₁ ≤ 2 * (θ * ∑ E ∈ D, lo E) := fun w hok => by
      rw [a5]; linarith [wD w hok D₁ a1]
    by_cases hcross : ∃ c ∈ Z, (∀ c' ∈ Z, ν c ≤ ν c') ∧ (3 * θ - 1) * ν c < (θ - 1) * walkWeight ν T
    · -- cross the cheapest link and look again
      obtain ⟨c, hcZ, hcmin, hc⟩ := hcross
      obtain ⟨hcl, a, ha, b, hb, rfl⟩ := Finset.mem_filter.1 hcZ
      have hab := chordsLinks_mk.1 hcl
      have hD' : insert s(a, b) D ⊆ chordsLinks G B := Finset.insert_subset hcl hDsub
      obtain ⟨l₂, D₂, b1, b2, b3, b4, b5, b6⟩ := chords_look (insert s(a, b) D) g _ [g] ∅ le_rfl (Finset.empty_subset _) rfl rfl
        (List.isChain_singleton _) (by simp) (by simp [walkWeight])
      have way2 := way hD' b2 b3 b4
      have g2 : g ∈ l₂ := List.mem_of_getLast? b3
      have h12 : ∀ v, v ∈ l₁ → v ∈ l₂ := by
        cases l₁ with
        | nil => simp at a2
        | cons x l₁ =>
          obtain rfl : x = g := by simpa using a2
          exact looks_stay (S := (· ∈ l₂)) (fun a b h => b6 a b (Finset.mem_insert_of_mem h)) l₁ x a4 g2
      have hb2 : b ∈ l₂ := b6 a b (Finset.mem_insert_self _ _) (h12 a ha)
      have hid := fun {x y : V} => hidden (S₁ := (· ∈ l₁)) (S₂ := (· ∈ l₂)) h12 a6 (fun a b h => b6 a b (Finset.mem_insert_of_mem h)) g1 hab.2.2 hb hb2
        (x := x) (y := y)
      obtain ⟨W, hW1, hW2, hW3⟩ := chords_replan hT b2 b3 way2.chain way2.sub hi
      refine ⟨W, hW1, fun w => looks_way (hW2 w), fun w hw => ⟨fun v hv => (looks_glue_mem a3 (hW2 w).head v).2 (Or.inr (((hW2 w).mem v).2 hv)), fun hok R hR => ?_⟩⟩
      have wpos : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b hab => (hlo a b hab).trans_le (hok a b hab).1
      obtain ⟨T₂, t1, t2, t3⟩ := hW3 w fun a b hab => (wpos a b hab).trans_le (seen w hok l₂ a b hab).1
      obtain ⟨R', r1, r2⟩ := chords_shortest hT wpos
      have s1 := small w hok R hR
      have s2 := cut w hw hok R hR (ν s(a, b)) (fun a' b' h1 h2 h3 => hcmin _ (hZ a' b' h1 h2 h3)) ⟨b, hab.2.2, hb⟩
      have hνc : ν s(a, b) = w s(a, b) := by rw [← hw]; exact looks_seen ha (Sym2.mem_mk_left a b)
      rw [hνc] at hc s2
      have s3 : walkWeight w T₂ ≤ walkWeight w R + 2 * ((θ - 1) * ∑ E ∈ D, lo E) := by
        have e1 := walkWeight_le_mul (f := w) (g := chordsSeen l₂ hi w) (c := 1) (fun a b hab => by linarith [(seen w hok l₂ a b hab).1]) T₂ t1.chain
        have e2 := walkWeight_le_mul (f := chordsSeen l₂ hi w) (g := fun E => w E + if E ∈ D then (θ - 1) * lo E else 0) (c := 1) (fun x y hxy => by
          have k1 := hok x y hxy
          rcases looks_seen_cases l₂ hi w s(x, y) with h | ⟨h', h⟩ <;> rw [h]
          · have : 0 ≤ if s(x, y) ∈ D then (θ - 1) * lo s(x, y) else 0 := by
              split_ifs
              · exact mul_nonneg (by linarith) (hlo x y hxy).le
              · exact le_rfl
            linarith
          · rw [ite_eq_left (hid hxy (fun h => h' x h (Sym2.mem_mk_left x y)) fun h => h' y h (Sym2.mem_mk_right x y))]
            show θ * lo s(x, y) ≤ _
            linarith) R' r1.chain
        rw [looks_weight_add] at e2
        have e3 := looks_twice wpos r1 r2 hDsub (h := fun E => (θ - 1) * lo E) fun E hE => mul_nonneg (by linarith) (hDlo E hE).le
        rw [← Finset.mul_sum] at e3
        linarith [t3 R' r1, r2 R hR]
      have s4 : walkWeight w l₂ ≤ 2 * (θ * ∑ E ∈ D, lo E + w s(a, b)) := by
        rw [b5]
        have e1 : ∑ E ∈ D₂, w E ≤ ∑ E ∈ D₂.erase s(a, b), w E + w s(a, b) := by
          by_cases h : s(a, b) ∈ D₂
          · rw [Finset.sum_erase_add _ _ h]
          · rw [Finset.erase_eq_of_notMem h]; linarith [wpos a b hab]
        have e2 := wD w hok (D₂.erase s(a, b)) fun E hE => by
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hE
          exact (Finset.mem_insert.1 (b1 h2)).resolve_left h1
        linarith
      rw [looks_glue_weight w a3 (hW2 w).head, t2]
      have s5 := costW w hok
      have s6 : (θ + 1) * (walkWeight w R + 2 * w s(a, b)) ≤ (3 * θ - 1) * walkWeight w R := by
        have : θ * ((θ + 1) * w s(a, b)) ≤ θ * ((θ - 1) * walkWeight w R) := by
          have := mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ θ - 1)
          nlinarith
        have := le_of_mul_le_mul_left this (by linarith)
        linarith
      have := looks_balance hθ s1 s6
      nlinarith
    · -- follow the walk that is best for the revealed weights
      refine ⟨fun _ => T, modes_online_const T, fun _ => looks_way hT1, fun w hw => ⟨fun v hv => (looks_glue_mem a3 hT1.head v).2 (Or.inr ((hT1.mem v).2 hv)), fun hok R hR => ?_⟩⟩
      have wpos : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b hab => (hlo a b hab).trans_le (hok a b hab).1
      have s0 := walkWeight_nonneg (fun a b hab => (wpos a b hab).le) R hR.chain
      have s1 := small w hok R hR
      have s2 : walkWeight w T ≤ walkWeight ν T := by
        have := walkWeight_le_mul (f := w) (g := ν) (c := 1) (fun a b hab => by rw [← hw]; linarith [(seen w hok l₁ a b hab).1]) T hT1.chain
        linarith
      have s3 : (θ + 1) * walkWeight ν T ≤ (3 * θ - 1) * walkWeight w R := by
        by_cases hall : ∃ b ∈ B, b ∉ l₁
        · have hne : Z.Nonempty := by
            obtain ⟨b, hb, hb'⟩ := hall
            obtain ⟨c, d, h1, h2, h3⟩ := looks_exit (S := (· ∈ l₁)) ((hP.mem g).2 hg) ((hP.mem b).2 hb) g1 hb'
            exact ⟨_, hZ c d (chordsLinks_mk.1 (chordsUsed_sub P hP.chain h3)) h1 h2⟩
          obtain ⟨c, hc1, hc2⟩ := Finset.exists_min_image Z ν hne
          have h1 : (θ - 1) * walkWeight ν T ≤ (3 * θ - 1) * ν c := by
            by_contra h; exact hcross ⟨c, hc1, hc2, not_le.1 h⟩
          have h2 := cut w hw hok R hR (ν c) (fun a' b' h1 h2 h3 => hc2 _ (hZ a' b' h1 h2 h3)) hall
          have h3 : θ * ((θ + 1) * walkWeight ν T) ≤ θ * ((3 * θ - 1) * walkWeight w R) := by
            have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 3 * θ - 1)
            have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ θ - 1)
            nlinarith
          exact le_of_mul_le_mul_left h3 (by linarith)
        · push Not at hall
          have h1 : walkWeight ν R = walkWeight w R := walkWeight_congr (fun a b hab => by
            rw [← hw]; exact looks_seen (hall a hab.2.1) (Sym2.mem_mk_left a b)) R hR.chain
          have h2 := hT2 R hR
          rw [h1] at h2
          nlinarith
      rw [looks_glue_weight w a3 hT1.head]
      have s5 := costW w hok
      have := looks_balance hθ s1 s3
      nlinarith
  obtain ⟨W, hW1, hW2, hW3⟩ := looks_step way1 hi (Good := fun w l => (∀ v ∈ B, v ∈ l) ∧ (ChordsOk G B lo θ w → ∀ R, ModesTour G B g e R →
    walkWeight w l ≤ (θ - looksGain θ) * walkWeight w R)) main
  exact ⟨W, hW1, fun w => (hW2 w).tour (hW3 w).1, fun w hok => (hW3 w).2 hok⟩

end Few

/-! ## Two hubs: walks and offline bounds -/

section Star

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {p q y : V}

/-- Round trips from `p` to the nodes of a list, one after the other. -/
def looksStar (p : V) : List V → List V
  | [] => [p]
  | x :: C => p :: x :: looksStar p C

omit [DecidableEq V] in
/-- The walk starts in `p`. -/
theorem looksStar_head (p : V) : ∀ C : List V, ∃ t, looksStar p C = p :: t
  | [] => ⟨[], rfl⟩
  | _ :: _ => ⟨_, rfl⟩

omit [DecidableEq V] in
/-- The round trips are a way from `p` to `p`. -/
theorem looksStar_way (hp : p ∈ B) : ∀ C : List V, (∀ x ∈ C, BranchLink G B p x) → LooksWay G B p p (looksStar p C)
  | [], _ => ⟨rfl, rfl, List.isChain_singleton _, by simpa [looksStar] using hp⟩
  | x :: C, h => by
    have ih := looksStar_way hp C fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    obtain ⟨t, ht⟩ := looksStar_head p C
    rw [looksStar]
    rw [ht] at ih ⊢
    refine ⟨rfl, ?_, List.isChain_cons_cons.2 ⟨hx, List.isChain_cons_cons.2 ⟨looks_symm hx, ih.chain⟩⟩, fun v hv => ?_⟩
    · rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact ih.last
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hp
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hx.2.2
        · exact ih.sub v hv

omit [DecidableEq V] in
/-- The round trips cost each link twice. -/
theorem looksStar_weight (w : Sym2 V → ℝ) : ∀ C : List V, walkWeight w (looksStar p C) = 2 * (C.map fun x => w s(p, x)).sum
  | [] => by simp [looksStar, walkWeight]
  | x :: C => by
    have ih := looksStar_weight w C
    obtain ⟨t, ht⟩ := looksStar_head p C
    rw [looksStar]
    rw [ht] at ih ⊢
    simp only [walkWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Sym2.eq_swap (a := x)]; ring

omit [DecidableEq V] in
/-- The nodes of the round trips. -/
theorem looksStar_mem (v : V) : ∀ C : List V, v ∈ looksStar p C ↔ v = p ∨ v ∈ C
  | [] => by simp [looksStar]
  | x :: C => by
    rw [looksStar, List.mem_cons, List.mem_cons, looksStar_mem v C, List.mem_cons]; tauto

/-- **One crossing**: round trips from `p` to the nodes `A`, then over `y` to `q`, then round trips from `q` to the nodes `A'`. -/
noncomputable def looksCross (p q y : V) (A A' : Finset V) : List V :=
  (looksStar p A.toList).dropLast ++ ([p, y, q].dropLast ++ looksStar q A'.toList)

omit [DecidableEq V] in
/-- The walk with one crossing: ends, price and nodes. -/
theorem looksCross_way {A A' : Finset V} (hA : ∀ x ∈ A, BranchLink G B p x) (hy : BranchLink G B p y) (hy' : BranchLink G B q y)
    (hA' : ∀ x ∈ A', BranchLink G B q x) : LooksWay G B p q (looksCross p q y A A') ∧
      (∀ w : Sym2 V → ℝ, walkWeight w (looksCross p q y A A') = 2 * ∑ x ∈ A, w s(p, x) + (w s(p, y) + w s(q, y)) + 2 * ∑ x ∈ A', w s(q, x)) ∧
      ∀ v, v = p ∨ v = q ∨ v = y ∨ v ∈ A ∨ v ∈ A' → v ∈ looksCross p q y A A' := by
  have w1 := looksStar_way (G := G) hy.2.1 A.toList fun x hx => hA x (Finset.mem_toList.1 hx)
  have w3 := looksStar_way (G := G) hy'.2.1 A'.toList fun x hx => hA' x (Finset.mem_toList.1 hx)
  have w2 : LooksWay G B p q [p, y, q] := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hy, List.isChain_cons_cons.2 ⟨looks_symm hy', List.isChain_singleton _⟩⟩, by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl)
    exacts [hy.2.1, hy.2.2, hy'.2.1]⟩
  refine ⟨w1.glue (w2.glue w3), fun w => ?_, fun v hv => ?_⟩
  · unfold looksCross
    rw [looks_glue_weight w w1.last (w2.glue w3).head, looks_glue_weight w w2.last w3.head, looksStar_weight, looksStar_weight,
      Finset.sum_map_toList, Finset.sum_map_toList]
    simp only [walkWeight]
    rw [Sym2.eq_swap (a := y)]; ring
  · unfold looksCross
    rw [looks_glue_mem w1.last (w2.glue w3).head, looks_glue_mem w2.last w3.head, looksStar_mem, looksStar_mem, Finset.mem_toList, Finset.mem_toList]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- **Two hubs**: in the block `B` the links are exactly those between one of the nodes `u`, `v` and one of the others. -/
structure LooksHubs (G : SimpleGraph V) (B : Finset V) (u v : V) : Prop where
  left : u ∈ B
  right : v ∈ B
  ne : u ≠ v
  adj : ∀ a ∈ B, ∀ b ∈ B, (G.Adj a b ↔ ((a = u ∨ a = v) ↔ ¬ (b = u ∨ b = v)))

variable {u v : V}

omit [DecidableEq V] in
/-- The two hubs can be exchanged. -/
theorem LooksHubs.symm (H : LooksHubs G B u v) : LooksHubs G B v u :=
  ⟨H.right, H.left, H.ne.symm, fun a ha b hb => by rw [H.adj a ha b hb, or_comm (a := a = u), or_comm (a := b = u)]⟩

omit [DecidableEq V] in
/-- Every hub is linked to every other node. -/
theorem LooksHubs.link (H : LooksHubs G B u v) {x : V} (hx : x ∈ B) (h : x ≠ u ∧ x ≠ v) : BranchLink G B u x ∧ BranchLink G B v x :=
  ⟨⟨(H.adj u H.left x hx).2 (by simp [h.1, h.2]), H.left, hx⟩, ⟨(H.adj v H.right x hx).2 (by simp [h.1, h.2]), H.right, hx⟩⟩

omit [DecidableEq V] in
/-- Two steps from a hub lead over another node to a hub. -/
theorem LooksHubs.hop (H : LooksHubs G B u v) {p x p' : V} (hp : p = u ∨ p = v) (h1 : BranchLink G B p x) (h2 : BranchLink G B x p') :
    (x ≠ u ∧ x ≠ v) ∧ (p' = u ∨ p' = v) := by
  have k1 := (H.adj p h1.2.1 x h1.2.2).1 h1.1
  have k2 := (H.adj x h2.2.1 p' h2.2.2).1 h2.1
  tauto

omit [DecidableEq V] in
/-- A walk between hubs has no single step at the end. -/
theorem LooksHubs.no_step (H : LooksHubs G B u v) {p q : V} (hp : p = u ∨ p = v) (hq : q = u ∨ q = v) (h : BranchLink G B p q) : False := by
  have := (H.adj p h.2.1 q h.2.2).1 h.1
  tauto

/-- The sum without one term. -/
theorem looks_erase (Z : Finset V) (x : V) (f : V → ℝ) {c : ℝ} (h : f x ≤ c) (h0 : 0 ≤ c) : ∑ z ∈ Z, f z ≤ c + ∑ z ∈ Z.erase x, f z := by
  by_cases hx : x ∈ Z
  · rw [← Finset.add_sum_erase Z f hx]; linarith
  · rw [Finset.erase_eq_of_notMem hx]; linarith

/-- The cheaper round trip to `x`. -/
noncomputable def looksMin (w : Sym2 V → ℝ) (u v x : V) : ℝ := 2 * min (w s(u, x)) (w s(v, x))

omit [DecidableEq V] in
/-- The cheaper round trip is at most any round trip. -/
theorem looksMin_le (w : Sym2 V → ℝ) {u v p x : V} (hp : p = u ∨ p = v) : looksMin w u v x ≤ 2 * w s(p, x) := by
  unfold looksMin
  rcases hp with rfl | rfl
  · linarith [min_le_left (w s(p, x)) (w s(v, x))]
  · linarith [min_le_right (w s(u, x)) (w s(p, x))]

/-- **Offline, every visited node costs a round trip.** -/
theorem LooksHubs.serve (H : LooksHubs G B u v) {w : Sym2 V → ℝ} (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) : ∀ (l : List V) (p q : V),
    (p = u ∨ p = v) → (q = u ∨ q = v) → (p :: l).IsChain (BranchLink G B) → (p :: l).getLast? = some q → ∀ Z : Finset V,
      (∀ z ∈ Z, z ∈ p :: l ∧ z ≠ u ∧ z ≠ v) → ∑ z ∈ Z, looksMin w u v z ≤ walkWeight w (p :: l)
  | [], p, q, hp, _, _, _, Z, hZ => by
    have : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hZ z hz
      rw [List.mem_singleton.1 h1] at h2 h3
      exact hp.elim h2 h3
    rw [this]; simp [walkWeight]
  | [x], p, q, hp, hq, hc, hl, _, _ => by
    obtain rfl : x = q := by simpa using hl
    exact (H.no_step hp hq (List.isChain_cons_cons.1 hc).1).elim
  | x :: p' :: l, p, q, hp, hq, hc, hl, Z, hZ => by
    have c1 := List.isChain_cons_cons.1 hc
    have c2 := List.isChain_cons_cons.1 c1.2
    obtain ⟨hx, hp'⟩ := H.hop hp c1.1 c2.1
    have ih := H.serve hw l p' q hp' hq c2.2 (by rwa [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl) (Z.erase x) fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hz
      obtain ⟨h3, h4⟩ := hZ z h2
      refine ⟨?_, h4⟩
      rcases List.mem_cons.1 h3 with rfl | h3
      · tauto
      · exact (List.mem_cons.1 h3).resolve_left h1
    have k1 := looksMin_le w (x := x) hp
    have k2 := looksMin_le w (x := x) hp'
    have k3 := hw _ _ c1.1
    have k4 := hw _ _ c2.1
    have k5 := looks_erase Z x (looksMin w u v) (c := w s(p, x) + w s(x, p')) (by rw [Sym2.eq_swap (a := x)]; linarith) (by linarith)
    simp only [walkWeight] at ih ⊢
    linarith

/-- **Offline, from one hub to the other**: some node is crossed, every other node costs a round trip. -/
theorem LooksHubs.cross (H : LooksHubs G B u v) {w : Sym2 V → ℝ} (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) : ∀ (l : List V) (p q : V),
    (p = u ∨ p = v) → (q = u ∨ q = v) → p ≠ q → (p :: l).IsChain (BranchLink G B) → (p :: l).getLast? = some q →
      ∃ y ∈ B, (y ≠ u ∧ y ≠ v) ∧ ∀ Z : Finset V, (∀ z ∈ Z, z ∈ p :: l ∧ z ≠ u ∧ z ≠ v) →
        w s(u, y) + w s(v, y) + ∑ z ∈ Z.erase y, looksMin w u v z ≤ walkWeight w (p :: l)
  | [], p, q, _, _, hpq, _, hl => absurd (by simpa using hl) hpq
  | [x], p, q, hp, hq, _, hc, hl => by
    obtain rfl : x = q := by simpa using hl
    exact (H.no_step hp hq (List.isChain_cons_cons.1 hc).1).elim
  | x :: p' :: l, p, q, hp, hq, hpq, hc, hl => by
    have c1 := List.isChain_cons_cons.1 hc
    have c2 := List.isChain_cons_cons.1 c1.2
    obtain ⟨hx, hp'⟩ := H.hop hp c1.1 c2.1
    have hl' : (p' :: l).getLast? = some q := by rwa [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl
    have k1 := looksMin_le w (x := x) hp
    have k3 := hw _ _ c1.1
    have k4 := hw _ _ c2.1
    have rest : ∀ Z : Finset V, (∀ z ∈ Z, z ∈ p :: x :: p' :: l ∧ z ≠ u ∧ z ≠ v) → ∀ z ∈ Z.erase x, z ∈ p' :: l ∧ z ≠ u ∧ z ≠ v := by
      intro Z hZ z hz
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hz
      obtain ⟨h3, h4⟩ := hZ z h2
      refine ⟨?_, h4⟩
      rcases List.mem_cons.1 h3 with rfl | h3
      · tauto
      · exact (List.mem_cons.1 h3).resolve_left h1
    by_cases hpp : p' = p
    · subst hpp
      obtain ⟨y, hy, hy', ih⟩ := H.cross hw l p' q hp' hq hpq c2.2 hl'
      refine ⟨y, hy, hy', fun Z hZ => ?_⟩
      have h1 := ih (Z.erase x) (rest Z hZ)
      have h2 := looks_erase (Z.erase y) x (looksMin w u v) (c := w s(p', x) + w s(x, p')) (by rw [Sym2.eq_swap (a := x)]; linarith) (by linarith)
      rw [Finset.erase_right_comm] at h2
      simp only [walkWeight] at h1 ⊢
      linarith
    · refine ⟨x, c1.1.2.2, hx, fun Z hZ => ?_⟩
      have h1 := H.serve hw l p' q hp' hq c2.2 hl' (Z.erase x) (rest Z hZ)
      have h2 : w s(p, x) + w s(x, p') = w s(u, x) + w s(v, x) := by
        rw [Sym2.eq_swap (a := x)]
        rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
        · exact absurd rfl hpp
        · rfl
        · exact add_comm _ _
        · exact absurd rfl hpp
      simp only [walkWeight] at h1 ⊢
      linarith

/-- **Offline, a round trip over the other hub**: two crossings (perhaps over the same node), every other node costs a round trip. -/
theorem LooksHubs.cross_back (H : LooksHubs G B u v) {w : Sym2 V → ℝ} (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) : ∀ (l : List V) (p q : V),
    (p = u ∨ p = v) → (q = u ∨ q = v) → q ≠ p → q ∈ l → (p :: l).IsChain (BranchLink G B) → (p :: l).getLast? = some p →
      ∃ y ∈ B, (y ≠ u ∧ y ≠ v) ∧ ∃ y' ∈ B, (y' ≠ u ∧ y' ≠ v) ∧ ∀ Z : Finset V, (∀ z ∈ Z, z ∈ p :: l ∧ z ≠ u ∧ z ≠ v) →
        w s(u, y) + w s(v, y) + (w s(u, y') + w s(v, y')) + ∑ z ∈ (Z.erase y).erase y', looksMin w u v z ≤ walkWeight w (p :: l)
  | [], p, q, _, _, _, hql, _, _ => by simp at hql
  | [x], p, q, hp, hq, _, _, hc, hl => by
    obtain rfl : x = p := by simpa using hl
    exact (H.no_step hp hp (List.isChain_cons_cons.1 hc).1).elim
  | x :: p' :: l, p, q, hp, hq, hpq, hql, hc, hl => by
    have c1 := List.isChain_cons_cons.1 hc
    have c2 := List.isChain_cons_cons.1 c1.2
    obtain ⟨hx, hp'⟩ := H.hop hp c1.1 c2.1
    have hl' : (p' :: l).getLast? = some p := by rwa [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl
    have k1 := looksMin_le w (x := x) hp
    have k3 := hw _ _ c1.1
    have k4 := hw _ _ c2.1
    have rest : ∀ Z : Finset V, (∀ z ∈ Z, z ∈ p :: x :: p' :: l ∧ z ≠ u ∧ z ≠ v) → ∀ z ∈ Z.erase x, z ∈ p' :: l ∧ z ≠ u ∧ z ≠ v := by
      intro Z hZ z hz
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hz
      obtain ⟨h3, h4⟩ := hZ z h2
      refine ⟨?_, h4⟩
      rcases List.mem_cons.1 h3 with rfl | h3
      · tauto
      · exact (List.mem_cons.1 h3).resolve_left h1
    by_cases hpp : p' = p
    · subst hpp
      have hql' : q ∈ l := by
        rcases List.mem_cons.1 hql with rfl | h
        · tauto
        · exact (List.mem_cons.1 h).resolve_left hpq
      obtain ⟨y, hy, hy', z, hz, hz', ih⟩ := H.cross_back hw l p' q hp' hq hpq hql' c2.2 hl'
      refine ⟨y, hy, hy', z, hz, hz', fun Z hZ => ?_⟩
      have h1 := ih (Z.erase x) (rest Z hZ)
      have h2 := looks_erase ((Z.erase y).erase z) x (looksMin w u v) (c := w s(p', x) + w s(x, p')) (by rw [Sym2.eq_swap (a := x)]; linarith)
        (by linarith)
      rw [Finset.erase_right_comm (a := z) (b := x), Finset.erase_right_comm (a := y) (b := x)] at h2
      simp only [walkWeight] at h1 ⊢
      linarith
    · obtain ⟨y, hy, hy', ih⟩ := H.cross hw l p' p hp' hp hpp c2.2 hl'
      refine ⟨x, c1.1.2.2, hx, y, hy, hy', fun Z hZ => ?_⟩
      have h1 := ih (Z.erase x) (rest Z hZ)
      have h2 : w s(p, x) + w s(x, p') = w s(u, x) + w s(v, x) := by
        rw [Sym2.eq_swap (a := x)]
        rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
        · exact absurd rfl hpp
        · rfl
        · exact add_comm _ _
        · exact absurd rfl hpp
      simp only [walkWeight] at h1 ⊢
      linarith

end Star

/-! ## Prices of one node -/

section Prices

variable {θ a b l : ℝ}

/-- A light node: the look and a crossing afterwards are paid by the crossing. -/
theorem looks_light (hθ : 1 < θ) (hb : l ≤ b) (h : a ≤ (θ - 1) / 2 * l) : 2 * a + (a + b) ≤ looksRatio θ * (a + b) :=
  looksRatio_of hθ.le (by nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ θ - 1)])

/-- A node that is not light: crossing it without knowing `b`. -/
theorem looks_up (hθ : 1 < θ) (hb : l ≤ b) (h : (θ - 1) / 2 * l ≤ a) : a + θ * l ≤ looksRatio θ * (a + b) :=
  looksRatio_of hθ.le (by nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 3 * θ - 1), mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ θ - 1)])

/-- Serving a node from the second hub instead of crossing it. -/
theorem looks_down (hθ : 1 < θ) (h3 : θ ≤ 3) (hl : 0 ≤ l) (hb : b ≤ θ * l) (ha : 0 ≤ a) : 2 * b + (a - l) ≤ looksRatio θ * (a + b) :=
  looksRatio_of hθ.le (by
    nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 3 - θ), mul_nonneg (sq_nonneg (θ - 1)) hl, mul_nonneg (by linarith : 0 ≤ θ - 1) ha])

/-- Serving from the first hub. -/
theorem looks_first (hθ : 1 < θ) (h3 : θ ≤ 3) (hb : l ≤ b) (h : a ≤ (θ + 1) / 2 * l) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    2 * a ≤ looksRatio θ * (2 * min a b) := by
  have h1 : a ≤ looksRatio θ * b := looksRatio_of hθ.le (by
    nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 3 * θ - 1), mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ θ + 1),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : 0 ≤ 3 - θ)) hl])
  have h2 := le_mul_of_one_le_left ha (looksRatio_ge hθ.le)
  rcases min_choice a b with h | h <;> rw [h] <;> linarith

/-- Serving from the second hub. -/
theorem looks_second (hθ : 1 < θ) (hb : b ≤ θ * l) (h : (θ + 1) / 2 * l ≤ a) (hb0 : 0 ≤ b) (ha : 0 ≤ a) :
    2 * b ≤ looksRatio θ * (2 * min a b) := by
  have h1 : b ≤ looksRatio θ * a := looksRatio_of hθ.le (by
    nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ θ + 1), mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * θ),
      mul_nonneg (by linarith : 0 ≤ θ - 1) ha])
  have h2 := le_mul_of_one_le_left hb0 (looksRatio_ge hθ.le)
  rcases min_choice a b with h | h <;> rw [h] <;> linarith

end Prices

/-! ## The rule for two hubs -/

section Hubs

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {u v : V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- What a plan has to achieve on the weights `w`. -/
def LooksGood (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (θ : ℝ) (g e : V) (w : Sym2 V → ℝ) (l : List V) : Prop :=
  (∀ z ∈ B, z ∈ l) ∧ (ChordsOk G B lo θ w → ∀ R, ModesTour G B g e R → walkWeight w l ≤ looksRatio θ * walkWeight w R)

/-- The first look of both rules: all links of the first hub, then the round trips to the light nodes. -/
theorem looks_start {e : V} (H : LooksHubs G B u v) (hi : Sym2 V → ℝ) (La : (Sym2 V → ℝ) → Finset V) (hLa : ∀ ν, ∀ x ∈ La ν, x ∈ B ∧ x ≠ u ∧ x ≠ v)
    (h : ∀ ν ν' : Sym2 V → ℝ, ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B u e (W w)) ∧ ∀ w, (∀ x, ν s(u, x) = w s(u, x)) → (∀ x ∈ La ν, ν' s(v, x) = w s(v, x)) →
      LooksGood G B lo θ u e w ((looksStar u (La ν).toList).dropLast ++ W w)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B u e (looksRatio θ) W := by
  have h0 : LooksWay G B u u [u] := ⟨rfl, rfl, List.isChain_singleton _, by simpa using H.left⟩
  obtain ⟨W, h1, h2, h3⟩ := looks_step h0 hi (Good := LooksGood G B lo θ u e) fun ν => by
    have w1 := looksStar_way (G := G) H.left (La ν).toList fun x hx => by
      obtain ⟨k1, k2⟩ := hLa ν x (Finset.mem_toList.1 hx)
      exact (H.link k1 k2).1
    obtain ⟨W, h1, h2, h3⟩ := looks_step w1 hi (e := e) (Good := fun w l => chordsSeen [u] hi w = ν → LooksGood G B lo θ u e w l) fun ν' => by
      obtain ⟨W, h1, h2, h3⟩ := h ν ν'
      refine ⟨W, h1, h2, fun w hw' hw => h3 w (fun x => ?_) fun x hx => ?_⟩
      · rw [← hw]; exact looks_seen (List.mem_singleton_self u) (Sym2.mem_mk_left u x)
      · rw [← hw']; exact looks_seen ((looksStar_mem x _).2 (Or.inr (Finset.mem_toList.2 hx))) (Sym2.mem_mk_right v x)
    exact ⟨W, h1, h2, fun w hw => h3 w hw⟩
  exact ⟨W, h1, fun w => (h2 w).tour (h3 w).1, fun w => (h3 w).2⟩

/-- **The rule from one hub to the other**, ratio `(3 ϑ - 1)/(ϑ + 1)`.  Serve the light nodes from `u`; choose the cheapest crossing, with the upper
ends of the links that are not revealed; serve the nodes with a moderate link from `u`, cross, and serve the others from `v`. -/
theorem looks_hubs_open (H : LooksHubs G B u v) (hX : ∃ x ∈ B, x ≠ u ∧ x ≠ v) (hθ : 1 < θ) (h3 : θ ≤ 3)
    (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B u v (looksRatio θ) W := by
  classical
  obtain ⟨X, memX⟩ : ∃ X : Finset V, ∀ {x}, x ∈ X ↔ x ∈ B ∧ x ≠ u ∧ x ≠ v := ⟨B.filter fun x => x ≠ u ∧ x ≠ v, Finset.mem_filter⟩
  refine looks_start H (fun E => θ * lo E) (fun ν => X.filter fun x => ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x))
    (fun ν x hx => memX.1 (Finset.mem_filter.1 hx).1) fun ν ν' => ?_
  let L : V → Prop := fun x => ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x)
  let M : V → Prop := fun x => ν s(u, x) ≤ (θ + 1) / 2 * lo s(v, x)
  let ex : V → ℝ := fun x => if L x then ν s(u, x) + ν' s(v, x) else if M x then θ * lo s(v, x) - ν s(u, x) else ν s(u, x) - lo s(v, x)
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image X ex (by obtain ⟨x, h1, h2⟩ := hX; exact ⟨x, memX.2 ⟨h1, h2⟩⟩)
  let A := X.filter fun x => ¬ L x ∧ M x
  let C := X.filter fun x => ¬ L x ∧ ¬ M x
  have lk : ∀ {x}, x ∈ X → BranchLink G B u x ∧ BranchLink G B v x := fun hx => H.link (memX.1 hx).1 (memX.1 hx).2
  obtain ⟨c1, c2, c3⟩ := looksCross_way (A := A.erase x₀) (A' := C.erase x₀)
    (fun x hx => (lk (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1).1) (lk hx₀).1 (lk hx₀).2
    (fun x hx => (lk (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1).2)
  have w1 := looksStar_way (G := G) H.left (X.filter L).toList fun x hx => (lk (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).1).1
  refine ⟨fun _ => looksCross u v x₀ (A.erase x₀) (C.erase x₀), modes_online_const _, fun _ => c1, fun w hν hν' => ⟨fun z hz => ?_, fun hok R hR => ?_⟩⟩
  · rw [looks_glue_mem w1.last c1.head, looksStar_mem, Finset.mem_toList]
    by_cases h1 : z = u
    · exact Or.inl (Or.inl h1)
    by_cases h2 : z = v
    · exact Or.inr (c3 z (Or.inr (Or.inl h2)))
    by_cases h3 : z = x₀
    · exact Or.inr (c3 z (Or.inr (Or.inr (Or.inl h3))))
    have hzX : z ∈ X := memX.2 ⟨hz, h1, h2⟩
    by_cases h4 : L z
    · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hzX, h4⟩))
    refine Or.inr (c3 z (Or.inr (Or.inr (Or.inr ?_))))
    by_cases h5 : M z
    · exact Or.inl (Finset.mem_erase.2 ⟨h3, Finset.mem_filter.2 ⟨hzX, h4, h5⟩⟩)
    · exact Or.inr (Finset.mem_erase.2 ⟨h3, Finset.mem_filter.2 ⟨hzX, h4, h5⟩⟩)
  · -- prices
    have fa : ∀ x ∈ X, 0 < lo s(v, x) ∧ 0 < w s(u, x) ∧ lo s(v, x) ≤ w s(v, x) ∧ w s(v, x) ≤ θ * lo s(v, x) := fun x hx =>
      ⟨hlo _ _ (lk hx).2, (hlo _ _ (lk hx).1).trans_le (hok _ _ (lk hx).1).1, hok _ _ (lk hx).2⟩
    let sv : V → ℝ := fun x => if L x then 2 * w s(u, x) else if M x then 2 * w s(u, x) else 2 * w s(v, x)
    have hsum : ∑ x ∈ X, sv x = 2 * ∑ x ∈ X.filter L, w s(u, x) + 2 * ∑ x ∈ A, w s(u, x) + 2 * ∑ x ∈ C, w s(v, x) := by
      simp only [A, C]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      show (if L x then _ else if M x then _ else _) = (if L x then _ else 0) + (if ¬ L x ∧ M x then _ else 0) + if ¬ L x ∧ ¬ M x then _ else 0
      by_cases h1 : L x <;> by_cases h2 : M x <;> simp [h1, h2]
    have hexL : ∀ x ∈ X, L x → ex x = w s(u, x) + w s(v, x) := fun x hx h => by
      simp only [ex, ite_eq_left h, hν x, hν' x (Finset.mem_filter.2 ⟨hx, h⟩)]
    have htotal : walkWeight w ((looksStar u (X.filter L).toList).dropLast ++ looksCross u v x₀ (A.erase x₀) (C.erase x₀)) ≤ ∑ x ∈ X, sv x + ex x₀ := by
      rw [looks_glue_weight w w1.last c1.head, looksStar_weight, Finset.sum_map_toList, c2, hsum]
      obtain ⟨f1, f2, f3, f4⟩ := fa x₀ hx₀
      by_cases h1 : L x₀
      · rw [hexL x₀ hx₀ h1, Finset.erase_eq_of_notMem fun h => (Finset.mem_filter.1 h).2.1 h1,
          Finset.erase_eq_of_notMem fun h => (Finset.mem_filter.1 h).2.1 h1]
        linarith
      by_cases h2 : M x₀
      · have e1 := Finset.add_sum_erase A (fun x => w s(u, x)) (Finset.mem_filter.2 ⟨hx₀, h1, h2⟩)
        have e2 : ex x₀ = θ * lo s(v, x₀) - w s(u, x₀) := by simp only [ex, ite_eq_right h1, ite_eq_left h2, hν]
        rw [e2, Finset.erase_eq_of_notMem (s := C) fun h => (Finset.mem_filter.1 h).2.2 h2]
        linarith
      · have e1 := Finset.add_sum_erase C (fun x => w s(v, x)) (Finset.mem_filter.2 ⟨hx₀, h1, h2⟩)
        have e2 : ex x₀ = w s(u, x₀) - lo s(v, x₀) := by simp only [ex, ite_eq_right h1, ite_eq_right h2, hν]
        rw [e2, Finset.erase_eq_of_notMem (s := A) fun h => h2 (Finset.mem_filter.1 h).2.2]
        linarith
    -- the offline walk
    have hpos : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b) := fun a b hab => ((hlo a b hab).trans_le (hok a b hab).1).le
    obtain ⟨y, hy, hy', hoff⟩ : ∃ y ∈ B, (y ≠ u ∧ y ≠ v) ∧ w s(u, y) + w s(v, y) + ∑ z ∈ X.erase y, looksMin w u v z ≤ walkWeight w R := by
      cases R with
      | nil => have := hR.head; simp at this
      | cons x R =>
        obtain rfl : x = u := by simpa using hR.head
        obtain ⟨y, h1, h2, h⟩ := H.cross hpos R x v (Or.inl rfl) (Or.inr rfl) H.ne hR.chain hR.last
        exact ⟨y, h1, h2, h X fun z hz => ⟨(hR.mem z).2 (memX.1 hz).1, (memX.1 hz).2⟩⟩
    have hyX : y ∈ X := memX.2 ⟨hy, hy'⟩
    have k1 : ∑ x ∈ X.erase y, sv x ≤ looksRatio θ * ∑ x ∈ X.erase y, looksMin w u v x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨f1, f2, f3, f4⟩ := fa x (Finset.mem_of_mem_erase hx)
      have first : M x → 2 * w s(u, x) ≤ looksRatio θ * looksMin w u v x := fun h =>
        looks_first hθ h3 f3 (by have h : ν s(u, x) ≤ (θ + 1) / 2 * lo s(v, x) := h; rwa [hν] at h) f1.le f2.le
      by_cases h1 : L x
      · simp only [sv, ite_eq_left h1]
        refine first ?_
        have h1 : ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x) := h1
        show ν s(u, x) ≤ (θ + 1) / 2 * lo s(v, x)
        linarith
      by_cases h2 : M x
      · simp only [sv, ite_eq_right h1, ite_eq_left h2]; exact first h2
      · simp only [sv, ite_eq_right h1, ite_eq_right h2]
        have h2 : ¬ ν s(u, x) ≤ (θ + 1) / 2 * lo s(v, x) := h2
        rw [hν] at h2
        exact looks_second hθ f4 (not_le.1 h2).le (f1.le.trans f3) f2.le
    have k2 : sv y + ex y ≤ looksRatio θ * (w s(u, y) + w s(v, y)) := by
      obtain ⟨f1, f2, f3, f4⟩ := fa y hyX
      by_cases h1 : L y
      · rw [hexL y hyX h1]
        simp only [sv, ite_eq_left h1]
        have h1 : ν s(u, y) ≤ (θ - 1) / 2 * lo s(v, y) := h1
        rw [hν] at h1
        exact looks_light hθ f3 h1
      by_cases h2 : M y
      · simp only [sv, ex, ite_eq_right h1, ite_eq_left h2, hν]
        have h1 : ¬ ν s(u, y) ≤ (θ - 1) / 2 * lo s(v, y) := h1
        rw [hν] at h1
        linarith [looks_up hθ f3 (not_le.1 h1).le]
      · simp only [sv, ex, ite_eq_right h1, ite_eq_right h2, hν]
        exact looks_down hθ h3 f1.le f4 f2.le
    have k3 := Finset.add_sum_erase X sv hyX
    have k4 := hmin y hyX
    have k5 := mul_le_mul_of_nonneg_left hoff (zero_le_one.trans (looksRatio_ge hθ.le))
    linarith

/-- **The rule for a round trip from a hub**, with the same ratio.  Serve the light nodes from `u`, choose the cheapest crossing in the same way, and at `v`,
where everything is revealed, choose the best way back. -/
theorem looks_hubs_closed (H : LooksHubs G B u v) (hX : ∃ x ∈ B, x ≠ u ∧ x ≠ v) (hθ : 1 < θ) (h3 : θ ≤ 3)
    (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B u u (looksRatio θ) W := by
  classical
  obtain ⟨X, memX⟩ : ∃ X : Finset V, ∀ {x}, x ∈ X ↔ x ∈ B ∧ x ≠ u ∧ x ≠ v := ⟨B.filter fun x => x ≠ u ∧ x ≠ v, Finset.mem_filter⟩
  have hXn : X.Nonempty := by obtain ⟨x, h1, h2⟩ := hX; exact ⟨x, memX.2 ⟨h1, h2⟩⟩
  refine looks_start H (fun E => θ * lo E) (fun ν => X.filter fun x => ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x))
    (fun ν x hx => memX.1 (Finset.mem_filter.1 hx).1) fun ν ν' => ?_
  let L : V → Prop := fun x => ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x)
  let ex : V → ℝ := fun x => if L x then ν s(u, x) + ν' s(v, x) else max (θ * lo s(v, x) - ν s(u, x)) (ν s(u, x) - lo s(v, x))
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image X ex hXn
  let Y := (X.filter fun x => ¬ L x).erase x₀
  have lk : ∀ {x}, x ∈ X → BranchLink G B u x ∧ BranchLink G B v x := fun hx => H.link (memX.1 hx).1 (memX.1 hx).2
  have hYX : ∀ {x}, x ∈ Y → x ∈ X := fun hx => (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1
  have w1 := looksStar_way (G := G) H.left (X.filter L).toList fun x hx => (lk (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).1).1
  have w2 : LooksWay G B u v [u, x₀, v] := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨(lk hx₀).1, List.isChain_cons_cons.2 ⟨looks_symm (lk hx₀).2, List.isChain_singleton _⟩⟩, by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl)
    exacts [H.left, (memX.1 hx₀).1, H.right]⟩
  refine looks_step w2 (fun E => θ * lo E) (Good := fun w l => (∀ x, ν s(u, x) = w s(u, x)) → (∀ x ∈ X.filter L, ν' s(v, x) = w s(v, x)) →
    LooksGood G B lo θ u u w ((looksStar u (X.filter L).toList).dropLast ++ l)) fun μ => ?_
  let re : V → ℝ := fun x => if x ∈ Y then μ s(u, x) + μ s(v, x) - looksMin μ u v x else μ s(u, x) + μ s(v, x)
  obtain ⟨x₁, hx₁, hmin₁⟩ := Finset.exists_min_image X re hXn
  let Z := Y.erase x₁
  have hZX : ∀ {x}, x ∈ Z → x ∈ X := fun hx => hYX (Finset.mem_of_mem_erase hx)
  obtain ⟨c1, c2, c3⟩ := looksCross_way (A := Z.filter fun x => μ s(v, x) ≤ μ s(u, x)) (A' := Z.filter fun x => ¬ μ s(v, x) ≤ μ s(u, x))
    (fun x hx => (lk (hZX (Finset.mem_filter.1 hx).1)).2) (lk hx₁).2 (lk hx₁).1 (fun x hx => (lk (hZX (Finset.mem_filter.1 hx).1)).1)
  refine ⟨fun _ => _, modes_online_const _, fun _ => c1, fun w hμ hν hν' => ⟨fun z hz => ?_, fun hok R hR => ?_⟩⟩
  · rw [looks_glue_mem w1.last (w2.glue c1).head, looksStar_mem, Finset.mem_toList, looks_glue_mem w2.last c1.head]
    by_cases h1 : z = u
    · exact Or.inl (Or.inl h1)
    by_cases h2 : z = v
    · exact Or.inr (Or.inl (by simp [h2]))
    by_cases h3 : z = x₀
    · exact Or.inr (Or.inl (by simp [h3]))
    by_cases h4 : z = x₁
    · exact Or.inr (Or.inr (c3 z (Or.inr (Or.inr (Or.inl h4)))))
    have hzX : z ∈ X := memX.2 ⟨hz, h1, h2⟩
    by_cases h5 : L z
    · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hzX, h5⟩))
    have hzZ : z ∈ Z := Finset.mem_erase.2 ⟨h4, Finset.mem_erase.2 ⟨h3, Finset.mem_filter.2 ⟨hzX, h5⟩⟩⟩
    refine Or.inr (Or.inr (c3 z (Or.inr (Or.inr (Or.inr ?_)))))
    by_cases h6 : μ s(v, z) ≤ μ s(u, z)
    · exact Or.inl (Finset.mem_filter.2 ⟨hzZ, h6⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hzZ, h6⟩)
  · have fa : ∀ x ∈ X, 0 < lo s(v, x) ∧ 0 < w s(u, x) ∧ lo s(v, x) ≤ w s(v, x) ∧ w s(v, x) ≤ θ * lo s(v, x) := fun x hx =>
      ⟨hlo _ _ (lk hx).2, (hlo _ _ (lk hx).1).trans_le (hok _ _ (lk hx).1).1, hok _ _ (lk hx).2⟩
    have hμu : ∀ x, μ s(u, x) = w s(u, x) := fun x => by rw [← hμ]; exact looks_seen (by simp) (Sym2.mem_mk_left u x)
    have hμv : ∀ x, μ s(v, x) = w s(v, x) := fun x => by rw [← hμ]; exact looks_seen (by simp) (Sym2.mem_mk_left v x)
    have hμm : ∀ x, looksMin μ u v x = looksMin w u v x := fun x => by unfold looksMin; rw [hμu, hμv]
    let sv : V → ℝ := fun x => if L x then 2 * w s(u, x) else looksMin w u v x
    have hmn : ∀ x ∈ X, 0 ≤ looksMin w u v x := fun x hx => by
      obtain ⟨f1, f2, f3, f4⟩ := fa x hx
      exact mul_nonneg (by norm_num) (le_min f2.le (f1.le.trans f3))
    have hsum : ∑ x ∈ X, sv x = 2 * ∑ x ∈ X.filter L, w s(u, x) + ∑ x ∈ X.filter (fun x => ¬ L x), looksMin w u v x := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      show (if L x then _ else _) = (if L x then _ else 0) + if ¬ L x then _ else 0
      by_cases h1 : L x <;> simp [h1]
    have hexL : ∀ x ∈ X, L x → ex x = w s(u, x) + w s(v, x) := fun x hx h => by
      simp only [ex, ite_eq_left h, hν x, hν' x (Finset.mem_filter.2 ⟨hx, h⟩)]
    have hexH : ∀ x, ¬ L x → ex x = max (θ * lo s(v, x) - w s(u, x)) (w s(u, x) - lo s(v, x)) := fun x h => by
      simp only [ex, ite_eq_right h, hν x]
    have hdiff : ∀ x ∈ X, ¬ L x → w s(u, x) + w s(v, x) - looksMin w u v x ≤ ex x := fun x hx h => by
      obtain ⟨f1, f2, f3, f4⟩ := fa x hx
      rw [hexH x h]
      unfold looksMin
      have m1 := le_max_left (θ * lo s(v, x) - w s(u, x)) (w s(u, x) - lo s(v, x))
      have m2 := le_max_right (θ * lo s(v, x) - w s(u, x)) (w s(u, x) - lo s(v, x))
      rcases min_choice (w s(u, x)) (w s(v, x)) with h | h <;> rw [h] <;> linarith
    have hserve : 2 * ∑ x ∈ Z.filter (fun x => μ s(v, x) ≤ μ s(u, x)), w s(v, x) + 2 * ∑ x ∈ Z.filter (fun x => ¬ μ s(v, x) ≤ μ s(u, x)), w s(u, x) =
        ∑ x ∈ Z, looksMin w u v x := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold looksMin
      by_cases h : μ s(v, x) ≤ μ s(u, x)
      · have h' := h
        rw [hμu, hμv] at h'
        simp [h, min_eq_right h']
      · have h' := h
        rw [hμu, hμv] at h'
        simp [h, min_eq_left (not_le.1 h').le]
    have hback : ∑ x ∈ Z, looksMin w u v x + (w s(u, x₁) + w s(v, x₁)) = ∑ x ∈ Y, looksMin w u v x + re x₁ := by
      by_cases h : x₁ ∈ Y
      · have e1 := Finset.add_sum_erase Y (looksMin w u v) h
        simp only [re, ite_eq_left h, hμu, hμv, hμm]
        linarith
      · simp only [re, ite_eq_right h, hμu, hμv, Z, Finset.erase_eq_of_notMem h]
    have hgo : ∑ x ∈ Y, looksMin w u v x + (w s(u, x₀) + w s(v, x₀)) ≤ ∑ x ∈ X.filter (fun x => ¬ L x), looksMin w u v x + ex x₀ := by
      by_cases h : L x₀
      · rw [hexL x₀ hx₀ h]
        have hn : x₀ ∉ X.filter fun x => ¬ L x := fun h' => (Finset.mem_filter.1 h').2 h
        simp only [Y]
        rw [Finset.erase_eq_of_notMem hn]
      · have e1 := Finset.add_sum_erase (X.filter fun x => ¬ L x) (looksMin w u v) (Finset.mem_filter.2 ⟨hx₀, h⟩)
        linarith [hdiff x₀ hx₀ h]
    have htotal : walkWeight w ((looksStar u (X.filter L).toList).dropLast ++ ([u, x₀, v].dropLast ++
        looksCross v u x₁ (Z.filter fun x => μ s(v, x) ≤ μ s(u, x)) (Z.filter fun x => ¬ μ s(v, x) ≤ μ s(u, x)))) ≤ ∑ x ∈ X, sv x + ex x₀ + re x₁ := by
      rw [looks_glue_weight w w1.last (w2.glue c1).head, looks_glue_weight w w2.last c1.head, looksStar_weight, Finset.sum_map_toList, c2, hsum]
      simp only [walkWeight]
      rw [Sym2.eq_swap (a := x₀)]
      linarith
    -- the offline walk
    have hpos : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b) := fun a b hab => ((hlo a b hab).trans_le (hok a b hab).1).le
    obtain ⟨y, hy, hy', z, hz, hz', hoff⟩ : ∃ y ∈ B, (y ≠ u ∧ y ≠ v) ∧ ∃ z ∈ B, (z ≠ u ∧ z ≠ v) ∧
        w s(u, y) + w s(v, y) + (w s(u, z) + w s(v, z)) + ∑ x ∈ (X.erase y).erase z, looksMin w u v x ≤ walkWeight w R := by
      cases R with
      | nil => have := hR.head; simp at this
      | cons x R =>
        obtain rfl : x = u := by simpa using hR.head
        obtain ⟨y, h1, h2, z, h4, h5, h⟩ := H.cross_back hpos R x v (Or.inl rfl) (Or.inr rfl) H.ne.symm
          ((List.mem_cons.1 ((hR.mem v).2 H.right)).resolve_left H.ne.symm) hR.chain hR.last
        exact ⟨y, h1, h2, z, h4, h5, h X fun x hx => ⟨(hR.mem x).2 (memX.1 hx).1, (memX.1 hx).2⟩⟩
    have hyX : y ∈ X := memX.2 ⟨hy, hy'⟩
    have hzX : z ∈ X := memX.2 ⟨hz, hz'⟩
    have hρ := looksRatio_ge hθ.le
    -- every node costs at most `ρ` round trips, a crossing pays for itself
    have k1 : ∀ x ∈ X, sv x ≤ looksRatio θ * looksMin w u v x := fun x hx => by
      obtain ⟨f1, f2, f3, f4⟩ := fa x hx
      by_cases h1 : L x
      · simp only [sv, ite_eq_left h1]
        have h1 : ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x) := h1
        rw [hν] at h1
        exact looks_first hθ h3 f3 (by linarith) f1.le f2.le
      · simp only [sv, ite_eq_right h1]
        exact le_mul_of_one_le_left (hmn x hx) hρ
    have k2 : ∀ x ∈ X, sv x + ex x ≤ looksRatio θ * (w s(u, x) + w s(v, x)) := fun x hx => by
      obtain ⟨f1, f2, f3, f4⟩ := fa x hx
      by_cases h1 : L x
      · rw [hexL x hx h1]
        simp only [sv, ite_eq_left h1]
        have h1 : ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x) := h1
        rw [hν] at h1
        exact looks_light hθ f3 h1
      · rw [hexH x h1]
        simp only [sv, ite_eq_right h1]
        have h1 : ¬ ν s(u, x) ≤ (θ - 1) / 2 * lo s(v, x) := h1
        rw [hν] at h1
        have e1 := looks_up hθ f3 (not_le.1 h1).le
        have e2 := looks_down hθ h3 f1.le f4 f2.le
        have e3 := looksMin_le w (x := x) (Or.inl rfl : u = u ∨ u = v)
        have e4 := looksMin_le w (x := x) (Or.inr rfl : v = u ∨ v = v)
        rcases max_choice (θ * lo s(v, x) - w s(u, x)) (w s(u, x) - lo s(v, x)) with h | h <;> rw [h] <;> linarith
    have k3 : ∀ x ∈ X, re x ≤ w s(u, x) + w s(v, x) := fun x hx => by
      simp only [re, hμu, hμv, hμm]
      split_ifs
      · linarith [hmn x hx]
      · exact le_rfl
    have k4 : ∀ x ∈ X, x ≠ x₀ ∨ L x → sv x + re x ≤ looksRatio θ * (w s(u, x) + w s(v, x)) := fun x hx h => by
      obtain ⟨f1, f2, f3, f4⟩ := fa x hx
      by_cases h1 : L x
      · have := k2 x hx
        rw [hexL x hx h1] at this
        linarith [k3 x hx]
      · have hxY : x ∈ Y := Finset.mem_erase.2 ⟨h.resolve_right h1, Finset.mem_filter.2 ⟨hx, h1⟩⟩
        simp only [sv, re, ite_eq_right h1, ite_eq_left hxY, hμu, hμv, hμm]
        have := le_mul_of_one_le_left (by linarith : 0 ≤ w s(u, x) + w s(v, x)) hρ
        linarith
    have k5 := mul_le_mul_of_nonneg_left hoff (zero_le_one.trans hρ)
    have sumle : ∀ S ⊆ X, ∑ x ∈ S, sv x ≤ looksRatio θ * ∑ x ∈ S, looksMin w u v x := fun S hS => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x hx => k1 x (hS hx)
    by_cases hyz : y = z
    · subst hyz
      rw [Finset.erase_idem] at k5
      have e1 := sumle _ (Finset.erase_subset y X)
      have e2 := Finset.add_sum_erase X sv hyX
      have e3 := k2 y hyX
      have e4 := hmin y hyX
      have e5 := hmin₁ y hyX
      have e6 := k3 y hyX
      obtain ⟨f1, f2, f3, f4⟩ := fa y hyX
      have e7 := le_mul_of_one_le_left (by linarith : 0 ≤ w s(u, y) + w s(v, y)) hρ
      linarith
    · have two : ∀ y ∈ X, ∀ z ∈ X, y ≠ z → (z ≠ x₀ ∨ L z) → ∑ x ∈ X, sv x + ex x₀ + re x₁ ≤
          looksRatio θ * (w s(u, y) + w s(v, y) + (w s(u, z) + w s(v, z)) + ∑ x ∈ (X.erase y).erase z, looksMin w u v x) := by
        intro y hy z hz hyz h
        have e1 := sumle _ ((Finset.erase_subset z (X.erase y)).trans (Finset.erase_subset y X))
        have e2 := Finset.add_sum_erase X sv hy
        have e3 := Finset.add_sum_erase (X.erase y) sv (Finset.mem_erase.2 ⟨Ne.symm hyz, hz⟩)
        have e4 := k2 y hy
        have e5 := k4 z hz h
        have e6 := hmin y hy
        have e7 := hmin₁ z hz
        linarith
      by_cases h : z ≠ x₀ ∨ L z
      · exact (htotal.trans (two y hyX z hzX hyz h)).trans k5
      · push Not at h
        have := two z hzX y hyX (Ne.symm hyz) (Or.inl fun h' => hyz (h'.trans h.1.symm))
        rw [Finset.erase_right_comm] at this
        linarith

end Hubs

/-! ## From blocks to instances -/

section Compose

variable {K : Known}

/-- **A good block**: few links, or two hubs with the entry and the exit at hubs. -/
def LooksBlock (G : SimpleGraph (Fin K.n)) (B : Finset (Fin K.n)) (g e : Fin K.n) (few : Prop) : Prop :=
  ((∃ a b, G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) ∨ (few ∧ ChordsTwo G B ∧ (chordsLinks G B).card ≤ B.card + 1) ∨
    ∃ v, LooksHubs G B g v ∧ (∃ x ∈ B, x ≠ g ∧ x ≠ v) ∧ (e = v ∨ e = g)

/-- A plan with a smaller ratio is a plan with a larger ratio. -/
theorem looks_mono {V : Type} {G : SimpleGraph V} {B : Finset V} {g e : V} {lo : Sym2 V → ℝ} {θ β β' : ℝ} {W : (Sym2 V → ℝ) → List V}
    (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h : β ≤ β') (hW : ModesPlan G (ChordsOk G B lo θ) B g e β W) :
    ModesPlan G (ChordsOk G B lo θ) B g e β' W :=
  ⟨hW.online, hW.tour, fun w hw P hP => (hW.cost w hw P hP).trans (mul_le_mul_of_nonneg_right h
    (walkWeight_nonneg (fun a b hab => ((hlo a b hab).trans_le (hw a b hab).1).le) P hP.chain))⟩

/-- **Trees of good blocks.**  With blocks with few links the ratio is `ϑ - looksGain ϑ`; without them (`few` false) every `β ≥ looksRatio ϑ` will do. -/
theorem looks_layout {C : BranchLayout K.n} (hC : BranchTree K C) (hθ : 1 < K.vartheta) (h3 : K.vartheta ≤ 3) {few : Prop} {β : ℝ}
    (h1 : looksRatio K.vartheta ≤ β) (h2 : few → K.vartheta - looksGain K.vartheta ≤ β)
    (h : ∀ j, LooksBlock (K := K) K.G (C.block j) (C.gate j) (C.exit K.s K.t j) few) : ∃ W, ModesGlobal K β W := by
  have hβ : 1 ≤ β := (looksRatio_ge hθ.le).trans h1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  have hlo : ∀ a b, BranchLink K.G (C.block j) a b → 0 < K.lo s(a, b) := fun a b hab => K.lo_pos _ hab.1
  have big : (∃ W, ModesPlan K.G (ChordsOk K.G (C.block j) K.lo K.vartheta) (C.block j) (C.gate j) (C.exit K.s K.t j) β W) →
      ∃ W, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) (C.block j) (C.gate j) (C.exit K.s K.t j) β W :=
    fun ⟨W, hW⟩ => ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩⟩
  rcases h j with hs | ⟨hf, hB, hk⟩ | ⟨v, H, hX, hv⟩
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · obtain ⟨W, hW⟩ := looks_plan hθ hk hg (chords_tour hB.2.1 hg he) hlo
    exact big ⟨W, looks_mono hlo (h2 hf) hW⟩
  · refine big ?_
    rcases hv with hv | hv <;> rw [hv]
    · obtain ⟨W, hW⟩ := looks_hubs_open H hX hθ h3 hlo
      exact ⟨W, looks_mono hlo h1 hW⟩
    · obtain ⟨W, hW⟩ := looks_hubs_closed H hX hθ h3 hlo
      exact ⟨W, looks_mono hlo h1 hW⟩

/-- **A plan for every graph whose 2-connected parts `B` have at most `|B| + 1` links.** -/
theorem looks_global (hG : ChordsBounded 2 K.G) (hθ : 1 < K.vartheta) : ∃ W, ModesGlobal K (K.vartheta - looksGain K.vartheta) W :=
  chords_compose ((looksRatio_ge hθ.le).trans (looksRatio_le hθ)) fun B hB _ hg _ he =>
    looks_plan hθ (by have := hG B hB; have := hB.1; omega) hg (chords_tour hB.2.1 hg he) fun _ _ hab => K.lo_pos _ hab.1

/-- **A plan for `K_{2,m}`** from one hub to the other, for every `m`. -/
theorem looks_global_hubs (H : LooksHubs K.G Finset.univ K.s K.t) (hθ : 1 < K.vartheta) (h3 : K.vartheta ≤ 3) :
    ∃ W, ModesGlobal K (looksRatio K.vartheta) W := by
  have hX : ∃ x ∈ (Finset.univ : Finset (Fin K.n)), x ≠ K.s ∧ x ≠ K.t := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    obtain ⟨x, hx⟩ := K.connected.preconnected.exists_adj_of_nontrivial K.s
    have := (H.adj _ H.left x (Finset.mem_univ x)).1 hx
    exact ⟨x, Finset.mem_univ x, by tauto⟩
  obtain ⟨W, hW⟩ := looks_hubs_open (lo := K.lo) H hX hθ h3 fun a b hab => K.lo_pos _ hab.1
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  refine ⟨W, hW.online, fun w => ?_, fun w hw P hP => hW.cost w (fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩) P
    ⟨hP.1, hP.2.1, by rw [hR]; exact hP.2.2.1, fun v => by simp [hP.2.2.2 v]⟩⟩
  have := hW.tour w
  exact ⟨this.head, this.last, hR ▸ this.chain, fun v => (this.mem v).2 (Finset.mem_univ v)⟩

end Compose

/-! ## One rule for all instances -/

section Rule

open Classical in
/-- **The rule**: follow a plan with ratio `looksRatio ϑ` if there is one, otherwise one with ratio `ϑ - looksGain ϑ`, otherwise `chordsRule`. -/
noncomputable def looksRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (looksRatio K.vartheta) W then modesFollow K (Classical.choose h) v
    else if h : ∃ W, ModesGlobal K (K.vartheta - looksGain K.vartheta) W then modesFollow K (Classical.choose h) v
    else chordsRule.next K v

variable {I : Instance}

/-- With a plan of the first kind the rule has its ratio. -/
theorem looksRule_first (h : ∃ W, ModesGlobal I.known (looksRatio I.known.vartheta) W) :
    Solves looksRule I ∧ ratio looksRule I ≤ looksRatio I.known.vartheta := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := looksRule) hW.online (hW.tour I.w) fun v => by
    simp only [looksRule]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours (zero_lt_one.trans_le (looksRatio_ge (chords_one_le I.known))) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- With a plan of the second kind the rule has at most its ratio. -/
theorem looksRule_second (hθ : 1 < I.known.vartheta) (h : ∃ W, ModesGlobal I.known (I.known.vartheta - looksGain I.known.vartheta) W) :
    Solves looksRule I ∧ ratio looksRule I ≤ I.known.vartheta - looksGain I.known.vartheta := by
  by_cases h0 : ∃ W, ModesGlobal I.known (looksRatio I.known.vartheta) W
  · exact ⟨(looksRule_first h0).1, (looksRule_first h0).2.trans (looksRatio_le hθ)⟩
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := looksRule) hW.online (hW.tour I.w) fun v => by
    simp only [looksRule]; rw [dite_eq_right h0]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours (by linarith [looksRatio_le hθ, looksRatio_ge hθ.le]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **The rule explores every instance, with ratio at most `ϑ`.** -/
theorem looksRule_solves (I : Instance) : Solves looksRule I ∧ ratio looksRule I ≤ I.known.vartheta := by
  have hθ := chords_one_le I.known
  by_cases h0 : ∃ W, ModesGlobal I.known (looksRatio I.known.vartheta) W
  · refine ⟨(looksRule_first h0).1, (looksRule_first h0).2.trans ?_⟩
    have := looksRatio_eq hθ
    nlinarith [sq_nonneg (I.known.vartheta - 1)]
  by_cases h1 : ∃ W, ModesGlobal I.known (I.known.vartheta - looksGain I.known.vartheta) W
  · rcases hθ.eq_or_lt with h | h
    · have e : I.known.vartheta - looksGain I.known.vartheta = looksRatio I.known.vartheta := by rw [← h]; norm_num [looksGain, looksRatio]
      exact absurd (e ▸ h1) h0
    · exact ⟨(looksRule_second h h1).1, (looksRule_second h h1).2.trans (by linarith [looksGain_pos h])⟩
  · have hr : run looksRule I = run chordsRule I := lowTheta_run_eq fun v => by
      simp only [looksRule]; rw [dite_eq_right h0]; exact dite_eq_right h1
    exact ⟨(lowTheta_same hr).1.2 (chordsRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (chordsRule_solves I).2⟩

/-- **Few links**: if every 2-connected part `B` has at most `|B| + 1` links, the ratio is at most `ϑ - looksGain ϑ`, for all `ϑ > 1`. -/
theorem looksRule_few (hG : ChordsBounded 2 I.known.G) (h1 : 1 < I.known.vartheta) :
    ratio looksRule I ≤ I.known.vartheta - looksGain I.known.vartheta := (looksRule_second h1 (looks_global hG h1)).2

/-- The same against `min(ϑ, 2)`: at least `1/100` below it for `5/3 ≤ ϑ ≤ 201/100`. -/
theorem looksRule_few_min (hG : ChordsBounded 2 I.known.G) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 201 / 100) :
    ratio looksRule I ≤ min I.known.vartheta 2 - 1 / 100 := by
  have h := looksRule_few hG (by linarith)
  have hg := looksGain_ge h1
  rcases le_total I.known.vartheta 2 with h3 | h3
  · rw [min_eq_left h3]; linarith
  · rw [min_eq_right h3]
    have h4 := looksGain_eq (θ := I.known.vartheta) (by linarith)
    have h5 : 3 / 100 ≤ looksGain I.known.vartheta := by
      by_contra hc
      have h6 : looksGain I.known.vartheta * ((I.known.vartheta + 1) * (7 * I.known.vartheta - 3)) ≤ 3 / 100 * (301 / 100 * (1107 / 100)) :=
        mul_le_mul (not_le.1 hc).le (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
          (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      have h7 : 1 ≤ (I.known.vartheta - 1) ^ 3 := one_le_pow₀ (by linarith)
      rw [h4] at h6
      norm_num at h6
      linarith
    linarith

/-- **All theta graphs**: three paths of any lengths between two nodes, any `s` and `t`, all intervals.  The ratio is at least `1/100` below `min(ϑ, 2)`
for `5/3 ≤ ϑ ≤ 201/100`. -/
theorem looksRule_theta (hG : ChordsTheta 3 I.known.G) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 201 / 100) :
    ratio looksRule I ≤ min I.known.vartheta 2 - 1 / 100 := looksRule_few_min (chordsBounded_theta I.known.connected hG) h1 h2

/-- At `ϑ = 2` the ratio on theta graphs is at most `65/33`, that is `2 - 1/33`. -/
theorem looksRule_theta_two (hG : ChordsTheta 3 I.known.G) (h : I.known.vartheta = 2) : ratio looksRule I ≤ 65 / 33 := by
  have := looksRule_few (chordsBounded_theta I.known.connected hG) (by rw [h]; norm_num)
  rw [h] at this
  norm_num [looksGain] at this
  exact this

/-- **Two hubs, any number of links more than a spanning tree**: on `K_{2,m}`, from one hub to the other, the ratio is at most `(3 ϑ - 1)/(ϑ + 1)`.
This is below `min(ϑ, 2)` for all `1 < ϑ < 3`, by an amount that does not depend on `m`. -/
theorem looksRule_hubs (H : LooksHubs I.known.G Finset.univ I.known.s I.known.t) (h1 : 1 < I.known.vartheta) (h3 : I.known.vartheta < 3) :
    ratio looksRule I ≤ looksRatio I.known.vartheta ∧ looksRatio I.known.vartheta < min I.known.vartheta 2 := by
  refine ⟨(looksRule_first (looks_global_hubs H h1 h3.le)).2, ?_⟩
  have := looksRatio_eq h1.le
  exact lt_min (by nlinarith [pow_pos (sub_pos.2 h1) 2]) (by nlinarith)

/-- **Trees of blocks with two hubs and single links**, every block entered and left at a hub: the same ratio. -/
theorem looksRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h1 : 1 < I.known.vartheta) (h3 : I.known.vartheta ≤ 3)
    (h : ∀ j, LooksBlock (K := I.known) I.known.G (C.block j) (C.gate j) (C.exit I.known.s I.known.t j) False) :
    ratio looksRule I ≤ looksRatio I.known.vartheta := (looksRule_first (looks_layout hC h1 h3 le_rfl False.elim h)).2

/-- **Trees that mix both kinds of blocks**: ratio at most `ϑ - looksGain ϑ`. -/
theorem looksRule_mixed {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h1 : 1 < I.known.vartheta) (h3 : I.known.vartheta ≤ 3)
    (h : ∀ j, LooksBlock (K := I.known) I.known.G (C.block j) (C.gate j) (C.exit I.known.s I.known.t j) True) :
    ratio looksRule I ≤ I.known.vartheta - looksGain I.known.vartheta :=
  (looksRule_second h1 (looks_layout hC h1 h3 (looksRatio_le h1) (fun _ => le_rfl) h)).2

end Rule

/-! ## The instances with two hubs exist, and their number of chords is not bounded -/

section Book

variable (m : ℕ)

/-- `K_{2,m+2}`: the hubs are `0` and `1`. -/
def looksGraph : SimpleGraph (Fin (m + 4)) where
  Adj a b := (a = 0 ∨ a = 1) ↔ ¬ (b = 0 ∨ b = 1)
  symm := ⟨fun a b h => by tauto⟩
  loopless := ⟨fun a h => by tauto⟩

/-- The hubs of `looksGraph`. -/
theorem looksGraph_hubs : LooksHubs (looksGraph m) Finset.univ 0 1 :=
  ⟨Finset.mem_univ _, Finset.mem_univ _, by simp, fun _ _ _ _ => Iff.rfl⟩

/-- Without any one node (or without none) the graph is connected. -/
theorem looksGraph_connected (S : Set (Fin (m + 4))) (c : Fin (m + 4)) (hS : ∀ x, x ≠ c → x ∈ S) : ((looksGraph m).induce S).Connected := by
  have h01 : (0 : Fin (m + 4)) ≠ 1 := by simp
  -- a hub `p` in `S` that reaches the other hub, if that one is in `S`
  obtain ⟨p, q, hp, hpq, hq⟩ : ∃ p q : Fin (m + 4), p ∈ S ∧ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) ∧ (q ∈ S → ∃ x ∈ S, x ≠ 0 ∧ x ≠ 1) := by
    have h2 : (⟨2, by omega⟩ : Fin (m + 4)) ≠ 0 ∧ (⟨2, by omega⟩ : Fin (m + 4)) ≠ 1 := by constructor <;> simp [Fin.ext_iff]
    have h3 : (⟨3, by omega⟩ : Fin (m + 4)) ≠ 0 ∧ (⟨3, by omega⟩ : Fin (m + 4)) ≠ 1 := by constructor <;> simp [Fin.ext_iff]
    have h23 : (⟨2, by omega⟩ : Fin (m + 4)) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have hx : ∃ x ∈ S, x ≠ 0 ∧ x ≠ 1 := by
      by_cases h : (⟨2, by omega⟩ : Fin (m + 4)) = c
      · exact ⟨_, hS ⟨3, by omega⟩ (fun h' => h23 (h.trans h'.symm)), h3⟩
      · exact ⟨_, hS _ h, h2⟩
    by_cases h : (0 : Fin (m + 4)) = c
    · exact ⟨1, 0, hS 1 fun h' => h01 (h.trans h'.symm), Or.inr ⟨rfl, rfl⟩, fun _ => hx⟩
    · exact ⟨0, 1, hS 0 h, Or.inl ⟨rfl, rfl⟩, fun _ => hx⟩
  have step : ∀ (a b : Fin (m + 4)) (ha : a ∈ S) (hb : b ∈ S), (looksGraph m).Adj a b → ((looksGraph m).induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun a b ha hb hab => SimpleGraph.Adj.reachable (G := (looksGraph m).induce S) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
  have hub : ∀ p x : Fin (m + 4), (p = 0 ∨ p = 1) → x ≠ 0 ∧ x ≠ 1 → (looksGraph m).Adj p x := fun p x hp hx => by
    show (p = 0 ∨ p = 1) ↔ ¬ (x = 0 ∨ x = 1)
    tauto
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨p, hp⟩, fun ⟨x, hx⟩ => ?_⟩
  by_cases h1 : x = p
  · subst h1; exact SimpleGraph.Reachable.refl _
  by_cases h2 : x = q
  · subst h2
    obtain ⟨y, hy, hy'⟩ := hq hx
    exact (step p y hp hy (hub p y (by tauto) hy')).trans (step x y hx hy (hub x y (by tauto) hy')).symm
  · exact step p x hp hx (hub p x (by tauto) (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto))

/-- **The graphs are 2-connected.** -/
theorem looksGraph_two : ChordsTwo (looksGraph m) Finset.univ :=
  ⟨by rw [Finset.card_univ, Fintype.card_fin]; omega, looksGraph_connected m _ 0 fun x _ => Finset.mem_univ x,
    fun c _ => looksGraph_connected m _ c fun x hx => ⟨Finset.mem_univ x, hx⟩⟩

/-- **The number of links more than a spanning tree is not bounded**: `K_{2,m+2}` has more than `m` of them. -/
theorem looksGraph_unbounded : ¬ ChordsBounded m (looksGraph m) := fun h => by
  have h1 := h _ (looksGraph_two m)
  let f : Fin 2 × Fin (m + 2) → Sym2 (Fin (m + 4)) := fun x => s(⟨x.1.1, by omega⟩, ⟨x.2.1 + 2, by omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    rcases Sym2.eq_iff.1 hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [Fin.mk.injEq] at e1 e2
    · exact Prod.ext (Fin.ext e1) (Fin.ext (by show b.1 = b'.1; omega))
    · omega
  have h2 : Finset.univ.image f ⊆ chordsLinks (looksGraph m) Finset.univ := fun E hE => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hE
    refine chordsLinks_mk.2 ⟨?_, Finset.mem_univ _, Finset.mem_univ _⟩
    show (_ ∨ _) ↔ ¬ (_ ∨ _)
    have := x.1.2
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h3
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- `K_{2,m+2}` from hub to hub, with the interval `[1, θ]` on every link. -/
noncomputable def looksKnown (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := m + 4
  G := looksGraph m
  connected := by
    have h := looksGraph_connected m Set.univ 0 fun _ _ => trivial
    exact (SimpleGraph.induceUnivIso (looksGraph m)).connected_iff.1 h
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := 0
  t := 1
  s_ne_t := by simp

/-- **Non-vacuity**: for every `m` and every `θ ≥ 1` there is such an instance with `ϑ = θ`, from hub to hub. -/
theorem looksKnown_vartheta (θ : ℝ) (hθ : 1 ≤ θ) : (looksKnown m θ hθ).vartheta = θ ∧
    LooksHubs (looksKnown m θ hθ).G Finset.univ (looksKnown m θ hθ).s (looksKnown m θ hθ).t := by
  refine ⟨?_, looksGraph_hubs m⟩
  have : Nonempty (looksKnown m θ hθ).G.edgeSet := by
    have : Nontrivial (Fin (looksKnown m θ hθ).n) := ⟨⟨_, _, (looksKnown m θ hθ).s_ne_t⟩⟩
    obtain ⟨b, hb⟩ := (looksKnown m θ hθ).connected.preconnected.exists_adj_of_nontrivial (looksKnown m θ hθ).s
    exact ⟨⟨s(_, b), hb⟩⟩
  have h1 : ∀ e : (looksKnown m θ hθ).G.edgeSet, (looksKnown m θ hθ).hi e / (looksKnown m θ hθ).lo e = θ := fun _ => div_one θ
  simp only [Known.vartheta, h1, ciSup_const]

end Book

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
