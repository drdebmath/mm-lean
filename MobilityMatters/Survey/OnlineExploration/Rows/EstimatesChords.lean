module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesModes
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Finset.Sym

@[expose] public section

/-!
# Online exploration, variant `estimates`: the layout by blocks for every graph, and a ratio below `min(ϑ, 2)` on graphs with few chords

Hub task #7518, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The gain below is positive for every
fixed number of chords, but it tends to `0` when this number grows; a refutation needs one ratio below `min(ϑ, 2)` for all graphs.

## Results

1. **The layout** (`chords_layout`).  From every start node every connected graph is a tree of blocks (`BranchTree`) that are single links or
   2-connected.  With `modes_compose` this gives the **reduction** (`chords_reduction`, `chords_reduction_algorithm`): for any `β ≥ 1`, if every
   2-connected graph has online plans with ratio `β` between any two nodes, equal ones included, then one algorithm has ratio at most `β` on all instances.
2. **All theta graphs** (`chordsRule_theta`): three paths of any lengths, any `s` and `t` with `s ≠ t` (a `Known` has `s_ne_t`), all intervals, `1 < ϑ ≤ 2`.  Closed tours `s = t` are covered only by `chords_plan`, not by `chordsRule_theta`.
3. **A larger class** (`chordsRule_lt`): all graphs in which every 2-connected part `B` has at most `|B| - 1 + k` links (`ChordsBounded k`), for any fixed `k`.
   The number of nodes and of blocks is not bounded.  Cycles with `c` chords are the case `k = c + 1` (`chordsRule_cycle`), `r` paths between two nodes
   the case `k = r - 1`.

One rule, `chordsRule`, does all this without knowing `k`.  Its ratio is at most `ϑ - chordsGain ϑ k` for `1 < ϑ ≤ 4` (`chordsRule_bounded`).  This is below
`min(ϑ, 2)` for `1 < ϑ ≤ 2`, and also for `ϑ < 2 + chordsGain ϑ k`.  **The gain is very small** and was not optimised: for theta graphs (`k = 2`) it is
about `3 · 10⁻¹⁰` at `ϑ = 5/3` and `10⁻⁹` at `ϑ = 2`.  The search below suggests that much more is possible on small theta graphs.

## The argument for one block (`chords_plan`)

Let `P` be a shortest walk for the lower ends, with lower weight `L`, and `ε` the gain.

* *If following `P` is always good*, do that.  Otherwise some walk `Q` beats it by more than `ϑ - ε` for some weights.  Then the links that both `P` and `Q`
  use have together a lower weight below `ε L/(ϑ - 1)` (`chords_shared`).  Every walk through the block leaves out at most `k` links, so all but `2 k` links are
  this short.
* *A free scale* (`chords_scale`).  Among `2 k + 1` neighbouring scales one contains none of these `2 k` links.  So there is a `τ` such that every link is
  either at most `τ` or longer than `N τ`, for a large factor `N`, and the links up to `τ` have together at most `(2 k + 1) τ`.
* *Look* (`chords_look`): a round trip through everything that is reachable by links up to `τ`.  It costs at most `2 ϑ (2 k + 1) τ`.
* *Plan again* (`chords_replan`): follow a walk that is shortest for the revealed weights and the upper ends of the others.  An offline walk `R` must
  leave the part that was looked at, by a link longer than `N τ` whose weight is revealed.  On this link nothing is lost, so the second walk costs at most
  `ϑ w(R) - (ϑ - 1) N τ` (`chords_cut`), and this pays for the look.  If `w(R) ≥ 2 L`, then `P` itself is good enough.

`chords_blocks` finds the blocks without cut nodes one by one: among all families of parts that contain all links and satisfy `∑ (|B| - 1) ≤ n - 1`, one with the
least `∑ (|B| - 1)²` has no part that can be cut at a node.

## Numerical search (before the proofs, not used in them; about 16 CPU-minutes)

Theta graphs with 4, 5, 6 nodes, all `s` and `t` (equal ones included), two weights `lo` and `ϑ lo` per link, local search over `lo`.  The values are
the worst instances found, so they are not upper limits.

| strategy | `ϑ = 2` | `ϑ = 5/3` |
|---|---|---|
| best online strategy | 1.400, 1.492, 1.455 | 1.332, 1.375, 1.355 |
| a fixed shortest walk for the lower ends (it leaves out dear links) | 2.000, 2.000, 2.000 | 1.667, 1.667, 1.667 |
| look at the best part first, then plan again | 1.911, 1.919, 1.908 | 1.620, 1.630, 1.635 |

No small theta graph with a ratio near `min(ϑ, 2)` for every strategy was found; by `chordsRule_theta` there is none that forces it, for `1 < ϑ ≤ 2`.

## Status

| source | Lean | status |
|---|---|---|
| (none) a family of blocks for every connected graph | `chords_blocks` | PROVED (hypothesis: the graph is connected) |
| (none) the layout by blocks from every `s` | `chords_layout_of`, `chords_layout` | PROVED (`chords_layout_of`: every link lies in some part of `F`, and `∑ B ∈ F, (B.card - 1) + 1 ≤ K.n`; `chords_layout`: no hypothesis, the graph of a `Known` is connected) |
| (none) reduction to 2-connected graphs | `chords_reduction`, `chords_reduction_algorithm` | PROVED (hypotheses: `β ≥ 1`, plans with ratio `β` for all 2-connected graphs with intervals `[lo, θ lo]`; `ϑ ≤ θ`) |
| (none) a plan for one block | `chords_plan` | PROVED (hypotheses: `1 < θ ≤ 4`, at most `|B| - 1 + k` links, the block has a walk through all nodes, lower ends `> 0`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `chordsRule` | `chordsRule_solves` | PROVED (no hypothesis: every instance) |
| (none) ratio at most `ϑ - chordsGain ϑ k` | `chordsRule_bounded` | PROVED (hypotheses: `ChordsBounded k`, `1 < ϑ ≤ 4`) |
| (none) ratio below `min(ϑ, 2)` on the class | `chordsRule_lt` | PROVED (hypotheses: `ChordsBounded k`, `1 < ϑ ≤ 2`) |
| (none) the same on theta graphs, `r` paths | `chordsRule_theta` | PROVED (hypotheses: `ChordsTheta r`, `1 < ϑ ≤ 2`) |
| (none) the same on cycles with chords | `chordsRule_cycle` | PROVED (hypotheses: the graph is a copy of a cycle with the chords `C`, `1 < ϑ ≤ 2`) |
| (none) ratio below `ϑ` on every single instance | `chordsRule_strict` | PROVED (hypothesis: `1 < ϑ ≤ 4`; the gain depends on the graph) |
| (none) cycles with chords and every `ϑ ≥ 1` exist | `chordsKnown`, `chordsKnown_vartheta` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* A ratio below `min(ϑ, 2)` with a gain that does not depend on `k`, so outerplanar graphs with any number of chords are not covered.
* `ϑ ≥ 2 + chordsGain ϑ k`: there the bound `ϑ - chordsGain ϑ k` is not below `2`.  For cactus graphs `modesRule` covers `ϑ < 9/4`.
* A gain of useful size, and the best ratio on theta graphs.
* On cactus graphs with `5/3 ≤ ϑ < 9/4` the bound `(1 + 4 ϑ)/5` of `modesRule` is much better; `chordsRule` is not proved to reach it.
* Lower bounds: none here.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes

/-! ## Links of a block and links of a walk -/

section Links

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {g e : V}

open Classical in
/-- **The links of the block `B`**: the links of `G` with both ends in `B`. -/
noncomputable def chordsLinks (G : SimpleGraph V) (B : Finset V) : Finset (Sym2 V) := B.sym2.filter (· ∈ G.edgeSet)

omit [DecidableEq V] in
/-- Membership in the links of a block. -/
theorem chordsLinks_mk {a b : V} : s(a, b) ∈ chordsLinks G B ↔ BranchLink G B a b := by
  classical
  unfold chordsLinks BranchLink
  rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
  tauto

/-- The links that a walk uses. -/
def chordsUsed : List V → Finset (Sym2 V)
  | a :: b :: l => insert s(a, b) (chordsUsed (b :: l))
  | _ => ∅

/-- Both ends of a used link are visited. -/
theorem chordsUsed_mem {x : V} {E : Sym2 V} (hx : x ∈ E) : ∀ l : List V, E ∈ chordsUsed l → x ∈ l
  | [], h => by simp [chordsUsed] at h
  | [_], h => by simp [chordsUsed] at h
  | a :: b :: l, h => by
    rcases Finset.mem_insert.1 h with rfl | h
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (chordsUsed_mem hx (b :: l) h)

/-- A walk of the block uses links of the block only. -/
theorem chordsUsed_sub : ∀ l : List V, l.IsChain (BranchLink G B) → chordsUsed l ⊆ chordsLinks G B
  | [], _ => Finset.empty_subset _
  | [_], _ => Finset.empty_subset _
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    exact Finset.insert_subset (chordsLinks_mk.2 h.1) (chordsUsed_sub (b :: l) h.2)

/-- A walk uses at least as many links as it visits nodes, minus one. -/
theorem chordsUsed_card : ∀ l : List V, l.toFinset.card ≤ (chordsUsed l).card + 1
  | [] => by simp
  | [_] => by simp
  | a :: b :: l => by
    have ih := chordsUsed_card (b :: l)
    rw [List.toFinset_cons]
    by_cases ha : a ∈ b :: l
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
      exact ih.trans (Nat.succ_le_succ (Finset.card_le_card (Finset.subset_insert _ _)))
    · have h1 : s(a, b) ∉ chordsUsed (b :: l) := fun h => ha (chordsUsed_mem (Sym2.mem_mk_left a b) _ h)
      have h2 : (chordsUsed (a :: b :: l)).card = (chordsUsed (b :: l)).card + 1 := Finset.card_insert_of_notMem h1
      have h3 := Finset.card_insert_le a (b :: l).toFinset
      omega

/-- A walk pays for every link that it uses. -/
theorem chordsUsed_sum {f : Sym2 V → ℝ} (hf : ∀ a b, BranchLink G B a b → 0 ≤ f s(a, b)) : ∀ l : List V, l.IsChain (BranchLink G B) →
    ∑ E ∈ chordsUsed l, f E ≤ walkWeight f l
  | [], _ => by simp [chordsUsed, walkWeight]
  | [_], _ => by simp [chordsUsed, walkWeight]
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := chordsUsed_sum hf (b :: l) h.2
    have h0 := hf a b h.1
    simp only [chordsUsed, walkWeight]
    by_cases hm : s(a, b) ∈ chordsUsed (b :: l)
    · rw [Finset.insert_eq_of_mem hm]; linarith
    · rw [Finset.sum_insert hm]; linarith

omit [DecidableEq V] in
/-- The weight of a walk is linear in the link weights. -/
theorem chords_weight_lin (c : ℝ) (f h : Sym2 V → ℝ) : ∀ l : List V,
    walkWeight (fun E => c * f E - h E) l = c * walkWeight f l - walkWeight h l
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | a :: b :: l => by
    have := chords_weight_lin c f h (b :: l)
    simp only [walkWeight] at this ⊢
    rw [this]; ring

/-- A walk that leaves the set `S` pays for a link out of `S`; `q` is what is saved on such a link. -/
theorem chords_cut {u w : Sym2 V → ℝ} {θ q : ℝ} {S : List V} (h1 : ∀ a b, BranchLink G B a b → u s(a, b) ≤ θ * w s(a, b))
    (h2 : ∀ a b, BranchLink G B a b → a ∈ S → b ∉ S → u s(a, b) + q ≤ θ * w s(a, b)) :
    ∀ (l : List V) (x : V), (x :: l).IsChain (BranchLink G B) → x ∈ S → (∃ v ∈ x :: l, v ∉ S) →
      walkWeight u (x :: l) + q ≤ θ * walkWeight w (x :: l)
  | [], x, _, hx, ⟨v, hv, hv'⟩ => absurd (by rw [List.mem_singleton.1 hv]; exact hx) hv'
  | y :: l, x, hc, hx, ⟨v, hv, hv'⟩ => by
    rw [List.isChain_cons_cons] at hc
    simp only [walkWeight]
    by_cases hy : y ∈ S
    · have hv2 : v ∈ y :: l := (List.mem_cons.1 hv).resolve_left fun h => hv' (h ▸ hx)
      have := chords_cut h1 h2 l y hc.2 hy ⟨v, hv2, hv'⟩
      have := h1 x y hc.1
      linarith
    · have := walkWeight_le_mul h1 (y :: l) hc.2
      have := h2 x y hc.1 hx hy
      linarith

omit [DecidableEq V] in
/-- **A shortest walk of the block exists** for positive weights. -/
theorem chords_shortest [Fintype V] (hT : ∃ l, ModesTour G B g e l) {u : Sym2 V → ℝ} (hu : ∀ a b, BranchLink G B a b → 0 < u s(a, b)) :
    ∃ P, ModesTour G B g e P ∧ ∀ Q, ModesTour G B g e Q → walkWeight u P ≤ walkWeight u Q := by
  obtain ⟨l₀, h₀⟩ := hT
  obtain ⟨m, hm, hlo⟩ : ∃ m : ℝ, 0 < m ∧ ∀ a b, BranchLink G B a b → m ≤ u s(a, b) := by
    rcases (chordsLinks G B).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun a b hab => absurd (chordsLinks_mk.2 hab) (h ▸ Finset.notMem_empty _)⟩
    · obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image _ u h
      refine ⟨u E, ?_, fun a b hab => hmin _ (chordsLinks_mk.2 hab)⟩
      induction E using Sym2.ind with
      | _ a b => exact hu a b (chordsLinks_mk.1 hE)
  have hfin : {P | ModesTour G B g e P ∧ walkWeight u P ≤ walkWeight u l₀}.Finite := by
    refine (List.finite_length_le V ⌈(walkWeight u l₀ + m) / m⌉₊).subset ?_
    rintro P ⟨hP, hle⟩
    have h1 := length_mul_le hm.le hlo P hP.chain
    have h2 : (P.length : ℝ) ≤ (walkWeight u l₀ + m) / m := by
      rw [le_div_iff₀ hm]; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  obtain ⟨P, hP, hmin⟩ := Set.exists_min_image _ (walkWeight u) hfin ⟨l₀, h₀, le_rfl⟩
  refine ⟨P, hP.1, fun Q hQ => ?_⟩
  rcases le_total (walkWeight u Q) (walkWeight u l₀) with h | h
  · exact hmin Q ⟨hQ, h⟩
  · exact hP.2.trans h

/-- **The look**: a round trip from `g` through everything that is reachable by the links `D`.  It uses the links `D'` twice each and no other. -/
theorem chords_look (D : Finset (Sym2 V)) (g : V) : ∀ (r : ℕ) (l : List V) (D' : Finset (Sym2 V)), (D \ D').card ≤ r → D' ⊆ D →
    l.head? = some g → l.getLast? = some g → l.IsChain (fun a b => s(a, b) ∈ D) → (∀ E ∈ D', ∀ x ∈ E, x ∈ l) →
    (∀ w : Sym2 V → ℝ, walkWeight w l = 2 * ∑ E ∈ D', w E) →
    ∃ (l : List V) (D' : Finset (Sym2 V)), D' ⊆ D ∧ l.head? = some g ∧ l.getLast? = some g ∧ l.IsChain (fun a b => s(a, b) ∈ D) ∧
      (∀ w : Sym2 V → ℝ, walkWeight w l = 2 * ∑ E ∈ D', w E) ∧ ∀ a b, s(a, b) ∈ D → a ∈ l → b ∈ l := by
  intro r
  induction r with
  | zero =>
    intro l D' hr hD h1 h2 h3 h4 h5
    refine ⟨l, D', hD, h1, h2, h3, h5, fun a b hab _ => ?_⟩
    have : D \ D' = ∅ := Finset.card_eq_zero.1 (by omega)
    exact h4 _ (Finset.sdiff_eq_empty_iff_subset.1 this hab) b (Sym2.mem_mk_right a b)
  | succ r ih =>
    intro l D' hr hD h1 h2 h3 h4 h5
    by_cases hcl : ∀ a b, s(a, b) ∈ D → a ∈ l → b ∈ l
    · exact ⟨l, D', hD, h1, h2, h3, h5, hcl⟩
    push Not at hcl
    obtain ⟨a, b, hab, ha, hb⟩ := hcl
    have hn : s(a, b) ∉ D' := fun h => hb (h4 _ h b (Sym2.mem_mk_right a b))
    obtain ⟨A, X, rfl⟩ := List.append_of_mem ha
    refine ih (A ++ a :: ([b, a] ++ X)) (insert s(a, b) D') ?_ (Finset.insert_subset hab hD) ?_ ?_ ?_ ?_ ?_
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hab, hn⟩)]; omega
    · rw [modes_head_mid A _ X a]; exact h1
    · rw [modes_last_mid] at h2 ⊢
      simpa using h2
    · rw [modes_chain_mid] at h3 ⊢
      refine ⟨h3.1, ?_⟩
      have hba : s(b, a) ∈ D := Sym2.eq_swap ▸ hab
      exact List.isChain_cons_cons.2 ⟨hab, List.isChain_cons_cons.2 ⟨hba, h3.2⟩⟩
    · intro E hE x hx
      have key : x ∈ A ++ a :: X → x ∈ A ++ a :: ([b, a] ++ X) := by
        simp only [List.mem_append, List.mem_cons]; tauto
      rcases Finset.mem_insert.1 hE with rfl | hE
      · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
      · exact key (h4 E hE x hx)
    · intro w
      rw [modes_splice_weight w A X [b, a] a (by simp), h5 w, Finset.sum_insert hn]
      simp only [walkWeight]
      rw [Sym2.eq_swap (a := b)]; ring

end Links

/-! ## Look, then plan again -/

section Replan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {g e : V}

open Classical in
/-- The weights that count after the walk `l`: the true ones where they are revealed, `hi` elsewhere. -/
noncomputable def chordsSeen (l : List V) (hi w : Sym2 V → ℝ) (E : Sym2 V) : ℝ := if ∃ x ∈ l, x ∈ E then w E else hi E

/-- **Look, then plan again**: make the round trip `l`, then follow a walk that is shortest for the revealed weights and the upper ends. -/
theorem chords_replan [Fintype V] (hT : ∃ l, ModesTour G B g e l) {l : List V} (h1 : l.head? = some g) (h2 : l.getLast? = some g)
    (h3 : l.IsChain (BranchLink G B)) (h4 : ∀ x ∈ l, x ∈ B) (hi : Sym2 V → ℝ) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, (∀ a b, BranchLink G B a b → 0 < chordsSeen l hi w s(a, b)) →
      ∃ T, ModesTour G B g e T ∧ walkWeight w (W w) = walkWeight w l + walkWeight w T ∧
        ∀ Q, ModesTour G B g e Q → walkWeight (chordsSeen l hi w) T ≤ walkWeight (chordsSeen l hi w) Q := by
  classical
  have hbest : ∀ u : Sym2 V → ℝ, ∃ T, ModesTour G B g e T ∧ ((∀ a b, BranchLink G B a b → 0 < u s(a, b)) →
      ∀ Q, ModesTour G B g e Q → walkWeight u T ≤ walkWeight u Q) := fun u => by
    by_cases hu : ∀ a b, BranchLink G B a b → 0 < u s(a, b)
    · obtain ⟨P, hP, hP'⟩ := chords_shortest hT hu
      exact ⟨P, hP, fun _ => hP'⟩
    · obtain ⟨P, hP⟩ := hT
      exact ⟨P, hP, fun h => absurd h hu⟩
  choose T hT1 hT2 using hbest
  have hcons : ∀ u, T u = g :: (T u).tail := fun u => by
    have := (hT1 u).head
    cases h : T u with
    | nil => rw [h] at this; simp at this
    | cons a t => rw [h] at this; simp at this; simp [this]
  obtain ⟨A, hA⟩ : ∃ A, l = A ++ [g] := by
    obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 h2
    exact ⟨A, hA⟩
  subst hA
  refine ⟨fun w => A ++ g :: (T (chordsSeen (A ++ [g]) hi w)).tail, fun w w' => ?_, fun w => ?_, fun w hw => ?_⟩
  · by_cases hall : ∀ E, (∃ x ∈ A ++ [g], x ∈ E) → w E = w' E
    · left
      have : chordsSeen (A ++ [g]) hi w = chordsSeen (A ++ [g]) hi w' := by
        funext E
        unfold chordsSeen
        split_ifs with h
        · exact hall E h
        · rfl
      simp only [this]
    · push Not at hall
      obtain ⟨E, hE1, hE2⟩ := hall
      exact Or.inr ⟨A ++ [g], E, ⟨(T (chordsSeen (A ++ [g]) hi w)).tail, by simp⟩, ⟨(T (chordsSeen (A ++ [g]) hi w')).tail, by simp⟩, hE1, hE2⟩
  · have ht := hT1 (chordsSeen (A ++ [g]) hi w)
    have hc := hcons (chordsSeen (A ++ [g]) hi w)
    dsimp only
    generalize T (chordsSeen (A ++ [g]) hi w) = P at ht hc ⊢
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rw [modes_head_mid A _ [] g]; exact h1
    · rw [modes_last_mid, ← hc]; exact ht.last
    · rw [modes_chain_mid, ← hc]; exact ⟨h3, ht.chain⟩
    · rw [List.mem_append, ← hc, ht.mem]
      exact ⟨fun h => h.elim (fun h => h4 v (List.mem_append_left _ h)) id, Or.inr⟩
  · refine ⟨_, hT1 (chordsSeen (A ++ [g]) hi w), ?_, hT2 _ hw⟩
    rw [modes_append_weight, ← hcons]

/-- **A block with at most two nodes**: everything is revealed at the start, and the best walk is followed. -/
theorem chords_small [Fintype V] (hT : ∃ l, ModesTour G B g e l) (hg : g ∈ B) (hB : B.card ≤ 2) {β : ℝ} (hβ : 1 ≤ β) {Ok : (Sym2 V → ℝ) → Prop}
    (hOk : ∀ w, Ok w → ∀ a b, BranchLink G B a b → 0 < w s(a, b)) : ∃ W, ModesPlan G Ok B g e β W := by
  have hsee : ∀ w a b, BranchLink G B a b → chordsSeen [g] 0 w s(a, b) = w s(a, b) := fun w a b hab => by
    refine ite_eq_left ⟨g, by simp, ?_⟩
    by_contra h
    rw [Sym2.mem_iff] at h
    push Not at h
    have h3 : ({g, a, b} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨g, a, b, h.1, h.2, hab.1.ne, rfl⟩
    have h4 : ({g, a, b} : Finset V) ⊆ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [hg, hab.2.1, hab.2.2]
    have := Finset.card_le_card h4
    omega
  obtain ⟨W, hW1, hW2, hW3⟩ := chords_replan hT (l := [g]) rfl rfl (List.isChain_singleton _) (by simpa using hg) 0
  refine ⟨W, hW1, hW2, fun w hw P hP => ?_⟩
  obtain ⟨T, hT, h1, h2⟩ := hW3 w fun a b hab => by rw [hsee w a b hab]; exact hOk w hw a b hab
  have h3 := h2 P hP
  rw [walkWeight_congr (hsee w) T hT.chain, walkWeight_congr (hsee w) P hP.chain] at h3
  have h4 := walkWeight_nonneg (fun a b hab => (hOk w hw a b hab).le) P hP.chain
  rw [h1]
  simp only [walkWeight]
  nlinarith

end Replan

/-! ## The gain -/

section Gain

/-- What the look costs, in units of the scale: `2 ϑ (2 k + 1)`. -/
noncomputable def chordsCost (θ : ℝ) (k : ℕ) : ℝ := 2 * θ * (2 * k + 1)

/-- The step from one scale to the next. -/
noncomputable def chordsStep (θ : ℝ) (k : ℕ) : ℝ := 4 * chordsCost θ k / (θ - 1)

/-- **The gain**: the ratio is `ϑ - chordsGain ϑ k` on blocks with at most `k` links more than a spanning tree. -/
noncomputable def chordsGain (θ : ℝ) (k : ℕ) : ℝ := (θ - 1) ^ 2 / ((θ - 1) + chordsCost θ k * chordsStep θ k ^ (2 * k))

variable {θ : ℝ} {k : ℕ}

/-- The look costs at least `2 ϑ` units. -/
theorem chordsCost_ge (hθ : 1 < θ) : 2 * θ ≤ chordsCost θ k := by
  unfold chordsCost
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- The scales do not decrease. -/
theorem chordsStep_ge (hθ : 1 < θ) : 1 ≤ chordsStep θ k := by
  unfold chordsStep
  rw [le_div_iff₀ (by linarith)]
  linarith [chordsCost_ge (k := k) hθ]

/-- The equation that fixes the step. -/
theorem chordsStep_mul (hθ : 1 < θ) : (θ - 1) * chordsStep θ k = 4 * chordsCost θ k := by
  unfold chordsStep
  exact mul_div_cancel₀ _ (by linarith)

/-- **The gain is positive** for `ϑ > 1`. -/
theorem chordsGain_pos (hθ : 1 < θ) : 0 < chordsGain θ k := by
  have h1 := chordsCost_ge (k := k) hθ
  have h2 : 0 < chordsStep θ k ^ (2 * k) := pow_pos (by linarith [chordsStep_ge (k := k) hθ]) _
  unfold chordsGain
  have : 0 < chordsCost θ k * chordsStep θ k ^ (2 * k) := mul_pos (by linarith) h2
  exact div_pos (pow_pos (by linarith) 2) (by linarith)

/-- Without a spread of the intervals there is no gain. -/
theorem chordsGain_one (hθ : θ = 1) : chordsGain θ k = 0 := by
  rw [hθ]; simp [chordsGain]

/-- The equation that fixes the gain. -/
theorem chordsGain_eq (hθ : 1 < θ) :
    chordsCost θ k * (chordsGain θ k / (θ - 1) * chordsStep θ k ^ (2 * k)) + chordsGain θ k = θ - 1 := by
  have h1 := chordsCost_ge (k := k) hθ
  have h2 : 0 < chordsStep θ k ^ (2 * k) := pow_pos (by linarith [chordsStep_ge (k := k) hθ]) _
  have h3 : 0 < chordsCost θ k * chordsStep θ k ^ (2 * k) := mul_pos (by linarith) h2
  unfold chordsGain
  generalize chordsStep θ k ^ (2 * k) = N at *
  generalize chordsCost θ k = a at *
  have h4 : θ - 1 ≠ 0 := by linarith
  have h5 : θ - 1 + a * N ≠ 0 := by linarith
  field_simp
  ring

/-- The gain is at most `ϑ - 1`. -/
theorem chordsGain_le (hθ : 1 < θ) : chordsGain θ k ≤ θ - 1 := by
  have h1 := chordsGain_eq (k := k) hθ
  have h2 := chordsGain_pos (k := k) hθ
  have h3 := chordsCost_ge (k := k) hθ
  have h4 : 0 < chordsStep θ k ^ (2 * k) := pow_pos (by linarith [chordsStep_ge (k := k) hθ]) _
  have : 0 ≤ chordsCost θ k * (chordsGain θ k / (θ - 1) * chordsStep θ k ^ (2 * k)) :=
    mul_nonneg (by linarith) (mul_nonneg (div_nonneg h2.le (by linarith)) h4.le)
  linarith

/-- The gain is at most `1` for `ϑ ≤ 4`. -/
theorem chordsGain_le_one (hθ : 1 < θ) (h4 : θ ≤ 4) : chordsGain θ k ≤ 1 := by
  have h1 := chordsCost_ge (k := k) hθ
  have h2 : 1 ≤ chordsStep θ k ^ (2 * k) := one_le_pow₀ (chordsStep_ge hθ)
  unfold chordsGain
  have h3 : 2 * θ ≤ chordsCost θ k * chordsStep θ k ^ (2 * k) := by nlinarith
  rw [div_le_one (by linarith)]
  nlinarith

/-- More links, less gain. -/
theorem chordsGain_anti (hθ : 1 < θ) {k' : ℕ} (h : k ≤ k') : chordsGain θ k' ≤ chordsGain θ k := by
  have h0 := chordsCost_ge (k := k) hθ
  have h1 : chordsCost θ k ≤ chordsCost θ k' := by
    unfold chordsCost
    have : (k : ℝ) ≤ k' := Nat.cast_le.2 h
    nlinarith
  have h2 : chordsStep θ k ≤ chordsStep θ k' := by
    unfold chordsStep
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h3 := chordsStep_ge (k := k) hθ
  have h4 : chordsStep θ k ^ (2 * k) ≤ chordsStep θ k' ^ (2 * k') :=
    (pow_le_pow_left₀ (by linarith) h2 _).trans (pow_le_pow_right₀ (h3.trans h2) (by omega))
  have h5 : 0 < chordsStep θ k ^ (2 * k) := pow_pos (by linarith) _
  unfold chordsGain
  refine div_le_div_of_nonneg_left (by positivity) (by nlinarith) ?_
  have := mul_le_mul h1 h4 h5.le (by linarith)
  linarith

end Gain

/-! ## The plan for one block -/

section Block

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {g e : V}

/-- **A free scale**: if at most `m` numbers are given, one of `m + 1` neighbouring intervals contains none of them. -/
theorem chords_scale {ι : Type} (Z : Finset ι) (f : ι → ℝ) {m : ℕ} (hZ : Z.card ≤ m) {c N : ℝ} (hc : 0 ≤ c) (hN : 1 ≤ N) :
    ∃ i ≤ m, ∀ z ∈ Z, c * N ^ i < f z → N * (c * N ^ i) < f z := by
  by_contra h
  push Not at h
  have h' : ∀ i : ℕ, ∃ z, i ≤ m → z ∈ Z ∧ c * N ^ i < f z ∧ f z ≤ N * (c * N ^ i) := fun i => by
    by_cases hi : i ≤ m
    · obtain ⟨z, h1, h2, h3⟩ := h i hi
      exact ⟨z, fun _ => ⟨h1, h2, h3⟩⟩
    · obtain ⟨z, -⟩ := h 0 (Nat.zero_le _)
      exact ⟨z, fun h => absurd h hi⟩
  choose z hz using h'
  have key : ∀ i j, i < j → j ≤ m → z i ≠ z j := fun i j hij hj he => by
    obtain ⟨-, -, h1⟩ := hz i (by omega)
    obtain ⟨-, h2, -⟩ := hz j hj
    have h3 : c * N ^ (i + 1) ≤ c * N ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hij) hc
    rw [he] at h1
    rw [pow_succ] at h3
    linarith
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (m + 1)) (t := Z) (f := z)
    (by rw [Finset.card_range]; omega) (fun i hi => (hz i (by have := Finset.mem_range.1 hi; omega)).1)
  have hi := Finset.mem_range.1 hi
  have hj := Finset.mem_range.1 hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) he
  · exact key j i h (by omega) he.symm

/-- **If a fixed shortest walk is bad, it shares little with another walk**: the links that both use are short together. -/
theorem chords_shared {lo w : Sym2 V → ℝ} {θ β : ℝ} (hβ : 1 ≤ β) (hw : ∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ θ * lo s(a, b))
    {P Q : List V} (hP : ModesTour G B g e P) (hQ : ModesTour G B g e Q) (hPQ : walkWeight lo P ≤ walkWeight lo Q)
    (hbad : β * walkWeight w Q < walkWeight w P) :
    (θ - 1) * ∑ E ∈ chordsUsed P ∩ chordsUsed Q, lo E < (θ - β) * walkWeight lo P := by
  have h1 := chordsUsed_sum (f := fun E => θ * lo E - w E) (fun a b hab => by linarith [(hw a b hab).2]) P hP.chain
  have h2 := chordsUsed_sum (f := fun E => 1 * w E - lo E) (fun a b hab => by linarith [(hw a b hab).1]) Q hQ.chain
  rw [chords_weight_lin] at h1 h2
  have link : ∀ E ∈ chordsLinks G B, 0 ≤ θ * lo E - w E ∧ 0 ≤ 1 * w E - lo E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b =>
      have := hw a b (chordsLinks_mk.1 hE)
      constructor <;> linarith
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left (s₁ := chordsUsed P) (s₂ := chordsUsed Q))
    fun E hE _ => (link E (chordsUsed_sub P hP.chain hE)).1
  have h4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := chordsUsed P) (s₂ := chordsUsed Q))
    fun E hE _ => (link E (chordsUsed_sub Q hQ.chain hE)).2
  have h5 : (θ - 1) * ∑ E ∈ chordsUsed P ∩ chordsUsed Q, lo E = ∑ E ∈ chordsUsed P ∩ chordsUsed Q, (θ * lo E - w E) +
      ∑ E ∈ chordsUsed P ∩ chordsUsed Q, (1 * w E - lo E) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by ring
  have h6 := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b hab => by linarith [(hw a b hab).1]) Q hQ.chain
  have h7 : (β - 1) * walkWeight lo P ≤ (β - 1) * walkWeight w Q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [h5]
  linarith

/-- **The plan for one block.**  Every block with at most `k` links more than a spanning tree has an online plan with ratio
`ϑ - chordsGain ϑ k`, from every entry to every exit. -/
theorem chords_plan [Fintype V] {θ : ℝ} (hθ : 1 < θ) (h4 : θ ≤ 4) {k : ℕ} (hk : (chordsLinks G B).card ≤ B.card - 1 + k)
    (hT : ∃ l, ModesTour G B g e l) {lo : Sym2 V → ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (fun w => ∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ θ * lo s(a, b)) B g e (θ - chordsGain θ k) W := by
  classical
  have hε := chordsGain_pos (k := k) hθ
  have hε1 := chordsGain_le (k := k) hθ
  have hε2 := chordsGain_le_one (k := k) hθ h4
  have heq := chordsGain_eq (k := k) hθ
  have hN := chordsStep_ge (k := k) hθ
  have hNa := chordsStep_mul (k := k) hθ
  have ha := chordsCost_ge (k := k) hθ
  have hadef : chordsCost θ k = 2 * θ * (2 * k + 1) := rfl
  have hδ0 : 0 < chordsGain θ k / (θ - 1) := div_pos hε (by linarith)
  have hδ : (θ - 1) * (chordsGain θ k / (θ - 1)) = chordsGain θ k := mul_div_cancel₀ _ (by linarith)
  generalize chordsGain θ k = ε at *
  generalize chordsStep θ k = N at *
  generalize chordsCost θ k = a at *
  generalize ε / (θ - 1) = δ at *
  obtain ⟨P, hP, hPmin⟩ := chords_shortest hT hlo
  by_cases hgood : ∀ w, (∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ θ * lo s(a, b)) → ∀ Q, ModesTour G B g e Q →
      walkWeight w P ≤ (θ - ε) * walkWeight w Q
  · exact ⟨fun _ => P, modes_online_const P, fun _ => hP, hgood⟩
  push Not at hgood
  obtain ⟨w₀, hw₀, Q, hQ, hbad⟩ := hgood
  have hsh := chords_shared (by linarith) hw₀ hP hQ (hPmin Q hQ) hbad
  set L := walkWeight lo P with hL
  set M := chordsUsed P ∩ chordsUsed Q with hM
  set E₀ := chordsLinks G B with hE₀
  have hpos : ∀ E ∈ E₀, 0 < lo E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact hlo a b (chordsLinks_mk.1 hE)
  have hPE := chordsUsed_sub P hP.chain
  have hQE := chordsUsed_sub Q hQ.chain
  have hM0 : ∀ E ∈ M, 0 < lo E := fun E hE => hpos E (hPE (Finset.mem_inter.1 hE).1)
  have hMs : ∑ E ∈ M, lo E < δ * L := by
    have : (θ - 1) * ∑ E ∈ M, lo E < (θ - 1) * (δ * L) := by
      rw [← mul_assoc, hδ]; linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have hL0 : 0 < L := by
    have := Finset.sum_nonneg fun E hE => (hM0 E hE).le
    exact (mul_pos_iff_of_pos_left hδ0).1 (this.trans_lt hMs)
  -- few links are not shared
  have hcard : ∀ R, ModesTour G B g e R → (E₀ \ chordsUsed R).card ≤ k := fun R hR => by
    have h1 := chordsUsed_card R
    have h2 : R.toFinset = B := Finset.ext fun v => by rw [List.mem_toFinset, hR.mem]
    rw [h2] at h1
    have h3 := Finset.card_sdiff_add_card_eq_card (chordsUsed_sub R hR.chain)
    rw [← hE₀] at h3
    omega
  have hZ : (E₀ \ M).card ≤ 2 * k := by
    have h1 : E₀ \ M = (E₀ \ chordsUsed P) ∪ (E₀ \ chordsUsed Q) := by
      ext E; simp only [hM, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    rw [h1]
    have := Finset.card_union_le (E₀ \ chordsUsed P) (E₀ \ chordsUsed Q)
    have := hcard P hP
    have := hcard Q hQ
    omega
  obtain ⟨i, hi, hgap⟩ := chords_scale (E₀ \ M) lo hZ (c := δ * L) (by positivity) hN
  have ht1 : δ * L ≤ δ * L * N ^ i := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN)
  have ht2 : a * (δ * L * N ^ i) ≤ (θ - 1 - ε) * L := by
    have h1 : N ^ i ≤ N ^ (2 * k) := pow_le_pow_right₀ hN hi
    have h2 : a * (δ * L * N ^ i) ≤ a * (δ * L * N ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
    have h3 : a * (δ * L * N ^ (2 * k)) = (a * (δ * N ^ (2 * k))) * L := by ring
    have h5 : a * (δ * N ^ (2 * k)) = θ - 1 - ε := by linarith
    rw [h3, h5] at h2
    exact h2
  generalize δ * L * N ^ i = τ at *
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) ht1
  -- the look
  set D := E₀.filter fun E => lo E ≤ τ with hD
  obtain ⟨l, D', hD', l1, l2, l3, l4, l5⟩ := chords_look D g (D \ ∅).card [g] ∅ le_rfl (Finset.empty_subset _) rfl rfl
    (List.isChain_singleton _) (by simp) (by simp [walkWeight])
  have hDE : ∀ a b, s(a, b) ∈ D → BranchLink G B a b := fun a b h => chordsLinks_mk.1 (Finset.mem_filter.1 h).1
  have l3' : l.IsChain (BranchLink G B) := l3.imp fun {a b} h => hDE a b h
  have hgB : g ∈ B := (hP.mem g).1 (List.mem_of_mem_head? hP.head)
  have l6 : ∀ x ∈ l, x ∈ B := by
    have key : ∀ (l : List V), l.IsChain (BranchLink G B) → l.head? = some g → ∀ x ∈ l, x ∈ B := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton A y ih =>
        intro hh x hx
        rcases List.mem_append.1 hx with hx | hx
        · cases A with
          | nil => simp at hx
          | cons c A => exact ih (hl.left_of_append) (by simpa using hh) x hx
        · rw [List.mem_singleton.1 hx]
          rcases A.eq_nil_or_concat with rfl | ⟨A', c, rfl⟩
          · have : y = g := by simpa using hh
            exact this ▸ hgB
          · rw [List.concat_eq_append, List.append_assoc] at hl
            have := (List.isChain_append.1 hl).2.1
            exact (List.isChain_cons_cons.1 this).1.2.2
    exact key l l3' l1
  have hDs : ∑ E ∈ D, lo E ≤ (2 * k + 1) * τ := by
    have h1 : D ⊆ M ∪ (E₀ \ M).filter fun E => lo E ≤ τ := fun E hE => by
      obtain ⟨e1, e2⟩ := Finset.mem_filter.1 hE
      by_cases hEM : E ∈ M
      · exact Finset.mem_union_left _ hEM
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨e1, hEM⟩, e2⟩)
    have hsub : ∀ E ∈ M ∪ (E₀ \ M).filter (fun E => lo E ≤ τ), 0 ≤ lo E := fun E hE => by
      rcases Finset.mem_union.1 hE with h | h
      · exact (hM0 E h).le
      · exact (hpos E (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1).le
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun E hE _ => hsub E hE
    have h3 : Disjoint M ((E₀ \ M).filter fun E => lo E ≤ τ) :=
      Finset.disjoint_left.2 fun E e1 e2 => (Finset.mem_sdiff.1 (Finset.mem_filter.1 e2).1).2 e1
    rw [Finset.sum_union h3] at h2
    have h5 := Finset.sum_le_card_nsmul ((E₀ \ M).filter fun E => lo E ≤ τ) lo τ fun E hE => (Finset.mem_filter.1 hE).2
    have h6 : (((E₀ \ M).filter fun E => lo E ≤ τ).card : ℝ) ≤ 2 * k := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hZ
    rw [nsmul_eq_mul] at h5
    have h7 := mul_le_mul_of_nonneg_right h6 hτ.le
    linarith
  obtain ⟨W, hW1, hW2, hW3⟩ := chords_replan hT l1 l2 l3' l6 fun E => θ * lo E
  refine ⟨W, hW1, hW2, fun w hw R hR => ?_⟩
  have hw0 : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b hab => (hlo a b hab).trans_le (hw a b hab).1
  set u := chordsSeen l (fun E => θ * lo E) w with hu
  have hu1 : ∀ a b, BranchLink G B a b → w s(a, b) ≤ 1 * u s(a, b) := fun a b hab => by
    rw [hu, chordsSeen, one_mul]
    split_ifs
    · exact le_rfl
    · exact (hw a b hab).2
  have hu2 : ∀ a b, BranchLink G B a b → u s(a, b) ≤ θ * w s(a, b) := fun a b hab => by
    rw [hu, chordsSeen]
    split_ifs
    · nlinarith [hw0 a b hab]
    · exact mul_le_mul_of_nonneg_left (hw a b hab).1 (by linarith)
  have hu3 : ∀ a b, BranchLink G B a b → u s(a, b) ≤ θ * lo s(a, b) := fun a b hab => by
    rw [hu, chordsSeen]
    split_ifs
    · exact (hw a b hab).2
    · exact le_rfl
  have hu4 : ∀ a b, a ∈ l → u s(a, b) = w s(a, b) := fun a b hal => by
    rw [hu, chordsSeen]
    exact ite_eq_left ⟨a, hal, Sym2.mem_mk_left a b⟩
  obtain ⟨T, hTT, hc, hbest⟩ := hW3 w fun a b hab => by
    have := hu1 a b hab
    have := hw0 a b hab
    linarith
  have hlook : walkWeight w l ≤ a * τ := by
    rw [l4 w]
    have h1 : ∑ E ∈ D', w E ≤ ∑ E ∈ D', θ * lo E := Finset.sum_le_sum fun E hE => by
      have hE' := (Finset.mem_filter.1 (hD' hE)).1
      induction E using Sym2.ind with
      | _ a b => exact (hw a b (chordsLinks_mk.1 hE')).2
    have h2 : ∑ E ∈ D', θ * lo E ≤ ∑ E ∈ D, θ * lo E := Finset.sum_le_sum_of_subset_of_nonneg hD' fun E hE _ =>
      mul_nonneg (by linarith) (hpos E (Finset.mem_filter.1 hE).1).le
    rw [← Finset.mul_sum (s := D)] at h2
    have h3 := mul_le_mul_of_nonneg_left hDs (by linarith : 0 ≤ θ)
    rw [hadef]
    linarith
  have hTu := walkWeight_le_mul hu1 T hTT.chain
  have hTR := hbest R hR
  have hTP := hbest P hP
  have hPu := walkWeight_le_mul hu3 P hP.chain
  have hRL : L ≤ walkWeight w R := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b hab => by linarith [(hw a b hab).1]) R hR.chain
    linarith [hPmin R hR]
  rw [hc]
  by_cases hall : ∀ v ∈ B, v ∈ l
  · -- everything is revealed
    have h1 := walkWeight_congr (w := u) (d := w) (fun a b hab => hu4 a b (hall a hab.2.1)) R hR.chain
    have h2 := mul_le_mul_of_nonneg_left hRL (by linarith : 0 ≤ θ - 1 - ε)
    linarith
  push Not at hall
  obtain ⟨v, hvB, hvl⟩ := hall
  rcases le_total (walkWeight w R) (2 * L) with hR2 | hR2
  · -- the best walk pays for a long link that is revealed
    have hcut : ∀ x y, BranchLink G B x y → x ∈ l → y ∉ l → u s(x, y) + 4 * a * τ ≤ θ * w s(x, y) := fun x y hxy hx hy => by
      have hE : s(x, y) ∈ E₀ := chordsLinks_mk.2 hxy
      have h1 : τ < lo s(x, y) := by
        by_contra h
        exact hy (l5 x y (Finset.mem_filter.2 ⟨hE, not_lt.1 h⟩) hx)
      have h2 : s(x, y) ∉ M := fun h => by
        have := Finset.single_le_sum (f := lo) (fun E hE => (hM0 E hE).le) h
        linarith
      have h3 := hgap _ (Finset.mem_sdiff.2 ⟨hE, h2⟩) h1
      have h5 : (θ - 1) * (N * τ) ≤ (θ - 1) * w s(x, y) := mul_le_mul_of_nonneg_left (h3.le.trans (hw x y hxy).1) (by linarith)
      rw [← mul_assoc, hNa] at h5
      rw [hu4 x y hx]
      linarith
    have hRc : R = g :: R.tail := by
      have := hR.head
      cases h : R with
      | nil => rw [h] at this; simp at this
      | cons a t => rw [h] at this; simp at this; simp [this]
    have hgl : g ∈ l := List.mem_of_mem_head? l1
    have h1 := chords_cut hu2 hcut R.tail g (hRc ▸ hR.chain) hgl ⟨v, hRc ▸ (hR.mem v).2 hvB, hvl⟩
    rw [← hRc] at h1
    have h2 : (θ - 1) * (δ * L) ≤ a * τ :=
      (mul_le_mul_of_nonneg_left ht1 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le)
    rw [← mul_assoc, hδ] at h2
    have h3 := mul_le_mul_of_nonneg_left hR2 hε.le
    have h5 : 0 < a * τ := mul_pos (by linarith) hτ
    linarith
  · have h1 : (2 * θ - 1 - ε) * L ≤ (2 * θ - 1 - ε) * (walkWeight w R / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - ε) * walkWeight w R := mul_nonneg (by linarith) (by linarith)
    linarith

end Block

/-! ## Blocks of a connected graph -/

section Blocks

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- **A 2-connected part of the graph**: at least three nodes, connected, and connected without any one of its nodes. -/
def ChordsTwo (G : SimpleGraph V) (B : Finset V) : Prop :=
  3 ≤ B.card ∧ (G.induce {v | v ∈ B}).Connected ∧ ∀ c ∈ B, (G.induce {v | v ∈ B ∧ v ≠ c}).Connected

/-- A block: a single link or a 2-connected part. -/
def ChordsBlock (G : SimpleGraph V) (B : Finset V) : Prop := (∃ a b, G.Adj a b ∧ B = {a, b}) ∨ ChordsTwo G B

/-- A part that is not connected falls into two parts without a link between them. -/
theorem chords_part {A : Finset V} {p : V → Prop} (hA : ∀ v, v ∈ A ↔ p v) (hne : A.Nonempty) (h : ¬ (G.induce {v | p v}).Connected) :
    ∃ A₁ A₂ : Finset V, A₁.Nonempty ∧ A₂.Nonempty ∧ A₁ ∪ A₂ = A ∧ Disjoint A₁ A₂ ∧ ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ G.Adj a b := by
  classical
  have h' : ∃ x y, ¬ (G.induce {v | p v}).Reachable x y := by
    by_contra hc
    push Not at hc
    obtain ⟨a, ha⟩ := hne
    exact h ((SimpleGraph.connected_iff _).2 ⟨hc, ⟨⟨a, (hA a).1 ha⟩⟩⟩)
  obtain ⟨x, y, hxy⟩ := h'
  let q : V → Prop := fun v => ∃ hv : p v, (G.induce {v | p v}).Reachable x ⟨v, hv⟩
  refine ⟨A.filter q, A.filter fun v => ¬ q v, ⟨x, Finset.mem_filter.2 ⟨(hA _).2 x.2, x.2, SimpleGraph.Reachable.refl _⟩⟩,
    ⟨y, Finset.mem_filter.2 ⟨(hA _).2 y.2, fun ⟨_, h⟩ => hxy h⟩⟩, Finset.filter_union_filter_not_eq _ _, Finset.disjoint_filter_filter_not _ _ _, ?_⟩
  intro a ha b hb hab
  obtain ⟨-, ha', hr⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
  refine hb2 ⟨(hA b).1 hb1, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
  exact hab

/-- A sum over a set with one more element. -/
theorem chords_insert_sum {ι : Type} [DecidableEq ι] (f : ι → ℕ) (a : ι) (s : Finset ι) : ∑ i ∈ insert a s, f i ≤ f a + ∑ i ∈ s, f i := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]

/-- **Every connected graph has a family of blocks**: single links and 2-connected parts that contain every link and form a tree (the count).
Among all families with the count, one with the least sum of squares has no part that can be cut at a node. -/
theorem chords_blocks {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) : ∃ F : Finset (Finset (Fin n)),
    (∀ B ∈ F, ChordsBlock G B) ∧ (∀ a b, G.Adj a b → ∃ B ∈ F, a ∈ B ∧ b ∈ B) ∧ ∑ B ∈ F, (B.card - 1) + 1 ≤ n := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨a⟩ := hG.nonempty
    have := a.2
    omega
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter fun F =>
      (∀ a b, G.Adj a b → ∃ B ∈ F, a ∈ B ∧ b ∈ B) ∧ ∑ B ∈ F, (B.card - 1) + 1 ≤ n) (fun F => ∑ B ∈ F, (B.card - 1) ^ 2)
    ⟨{Finset.univ}, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a b _ => ⟨Finset.univ, by simp⟩, by simp; omega⟩⟩
  obtain ⟨-, hF1, hF2⟩ := Finset.mem_filter.1 hF
  have split : ∀ B ∈ F, ∀ B₁ B₂ : Finset (Fin n), (∀ a b, G.Adj a b → a ∈ B → b ∈ B → (a ∈ B₁ ∧ b ∈ B₁) ∨ (a ∈ B₂ ∧ b ∈ B₂)) →
      (B₁.card - 1) + (B₂.card - 1) ≤ B.card - 1 → B₁.card - 1 < B.card - 1 → B₂.card - 1 < B.card - 1 → False := by
    intro B hB B₁ B₂ h1 h2 h3 h4
    have s1 : ∀ f : Finset (Fin n) → ℕ, ∑ C ∈ insert B₁ (insert B₂ (F.erase B)), f C ≤ f B₁ + (f B₂ + ∑ C ∈ F.erase B, f C) := fun f =>
      (chords_insert_sum f _ _).trans (Nat.add_le_add_left (chords_insert_sum f _ _) _)
    have s2 := fun f : Finset (Fin n) → ℕ => Finset.add_sum_erase F f hB
    have hgood := hmin (insert B₁ (insert B₂ (F.erase B))) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a b hab => ?_, ?_⟩)
    · have a1 := s1 fun C => (C.card - 1) ^ 2
      have a2 := s2 fun C => (C.card - 1) ^ 2
      have a3 : (B₁.card - 1) ^ 2 + (B₂.card - 1) ^ 2 < (B.card - 1) ^ 2 := by
        generalize B₁.card - 1 = x at *
        generalize B₂.card - 1 = y at *
        obtain ⟨z, hz⟩ : ∃ z, B.card - 1 = z + 1 := ⟨B.card - 1 - 1, by omega⟩
        rw [hz] at h2 h3 h4 ⊢
        have hx : x ≤ z := by omega
        have hy : y ≤ z := by omega
        nlinarith [Nat.mul_le_mul_left x hx, Nat.mul_le_mul_left y hy, Nat.mul_le_mul_right z h2]
      omega
    · obtain ⟨C, hC, c1, c2⟩ := hF1 a b hab
      by_cases hCB : C = B
      · rcases h1 a b hab (hCB ▸ c1) (hCB ▸ c2) with h | h
        · exact ⟨B₁, by simp, h⟩
        · exact ⟨B₂, by simp, h⟩
      · exact ⟨C, by simp [hC, hCB], c1, c2⟩
    · have a1 := s1 fun C => C.card - 1
      have a2 := s2 fun C => C.card - 1
      omega
  refine ⟨F.filter fun B => 2 ≤ B.card, fun B hB => ?_, fun a b hab => ?_, ?_⟩
  · obtain ⟨hB, h2⟩ := Finset.mem_filter.1 hB
    have hconn : (G.induce {v | v ∈ B}).Connected := by
      by_contra hc
      obtain ⟨A₁, A₂, n1, n2, hu, hd, hno⟩ := chords_part (A := B) (p := fun v => v ∈ B) (fun _ => Iff.rfl) (Finset.card_pos.1 (by omega)) hc
      have hcard := Finset.card_union_of_disjoint hd
      rw [hu] at hcard
      have := Finset.card_pos.2 n1
      have := Finset.card_pos.2 n2
      refine split B hB A₁ A₂ (fun a b hab ha hb => ?_) (by omega) (by omega) (by omega)
      rw [← hu, Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl ⟨ha, hb⟩
      · exact absurd hab (hno a ha b hb)
      · exact absurd hab.symm (hno b hb a ha)
      · exact Or.inr ⟨ha, hb⟩
    rcases Nat.lt_or_ge 2 B.card with h3 | h3
    · refine Or.inr ⟨h3, hconn, fun c hc => ?_⟩
      by_contra hcn
      have hce := Finset.card_erase_of_mem hc
      obtain ⟨A₁, A₂, n1, n2, hu, hd, hno⟩ := chords_part (A := B.erase c) (p := fun v => v ∈ B ∧ v ≠ c)
        (fun v => by rw [Finset.mem_erase, and_comm]) (Finset.card_pos.1 (by omega)) hcn
      have hcard := Finset.card_union_of_disjoint hd
      rw [hu] at hcard
      have := Finset.card_pos.2 n1
      have := Finset.card_pos.2 n2
      have := Finset.card_insert_le c A₁
      have := Finset.card_insert_le c A₂
      have hin : ∀ v ∈ B, v = c ∨ v ∈ A₁ ∨ v ∈ A₂ := fun v hv => by
        by_cases hvc : v = c
        · exact Or.inl hvc
        · rw [← Finset.mem_union, hu]; exact Or.inr (Finset.mem_erase.2 ⟨hvc, hv⟩)
      refine split B hB (insert c A₁) (insert c A₂) (fun a b hab ha hb => ?_) (by omega) (by omega) (by omega)
      simp only [Finset.mem_insert]
      rcases hin a ha with ha | ha | ha <;> rcases hin b hb with hb | hb | hb
      · exact Or.inl ⟨Or.inl ha, Or.inl hb⟩
      · exact Or.inl ⟨Or.inl ha, Or.inr hb⟩
      · exact Or.inr ⟨Or.inl ha, Or.inr hb⟩
      · exact Or.inl ⟨Or.inr ha, Or.inl hb⟩
      · exact Or.inl ⟨Or.inr ha, Or.inr hb⟩
      · exact absurd hab (hno a ha b hb)
      · exact Or.inr ⟨Or.inr ha, Or.inl hb⟩
      · exact absurd hab.symm (hno b hb a ha)
      · exact Or.inr ⟨Or.inr ha, Or.inr hb⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (show B.card = 2 by omega)
      refine Or.inl ⟨a, b, ?_, rfl⟩
      by_contra hn
      refine split _ hB {a} {b} (fun x y hxy hx hy => ?_) (by simp) (by simp; omega) (by simp; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.ne
      · exact absurd hxy hn
      · exact absurd hxy.symm hn
      · exact absurd rfl hxy.ne
  · obtain ⟨B, hB, h1, h2⟩ := hF1 a b hab
    refine ⟨B, Finset.mem_filter.2 ⟨hB, ?_⟩, h1, h2⟩
    rw [← Finset.card_pair hab.ne]
    exact Finset.card_le_card (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
  · exact (Nat.succ_le_succ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans hF2

/-- **A family of blocks with the count gives a layout from the start node**, for any kind of blocks; `modes_layout` is the case of cycles and
links.  The numbers that are not used stand for the single node `s`. -/
theorem chords_layout_of {K : Known} {F : Finset (Finset (Fin K.n))} (hF2 : ∀ a b, K.G.Adj a b → ∃ B ∈ F, a ∈ B ∧ b ∈ B)
    (hF3 : ∑ B ∈ F, (B.card - 1) + 1 ≤ K.n) : ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, C.block j ∈ F ∨ (C.block j).card ≤ 1 := by
  obtain ⟨k, S, p, g, hS, H⟩ := modes_grow K.connected hF2 hF3 K.s _ 0 {K.s} ∅ (fun _ => 0) (fun _ => K.s) rfl (Finset.empty_subset _)
    ⟨by simp, by simp, by simp, fun i i1 i2 => by omega, by simp, by simp, by simp⟩
  have hkn := H.steps
  rw [Finset.card_univ, Fintype.card_fin] at hkn
  have hle : ∀ v, p v ≤ k := fun v => H.num v (Finset.mem_univ v)
  have hp0 : ∀ v, p v = 0 ↔ v = K.s := fun v => H.root v (Finset.mem_univ v)
  let num : Fin K.n → Fin K.n := fun v => ⟨p v, by have := hle v; omega⟩
  let C : BranchLayout K.n := ⟨num, fun j => if 1 ≤ j.val ∧ j.val ≤ k then g j.val else K.s, num⟩
  have hin : ∀ j : Fin K.n, 1 ≤ j.val ∧ j.val ≤ k → ∀ v, v ∈ C.block j ↔ (v ∈ Finset.univ ∧ p v = j.val ∨ v = g j.val) := fun j hj v => by
    rw [C.mem_block]
    show (num v = j ∨ v = if 1 ≤ j.val ∧ j.val ≤ k then g j.val else K.s) ↔ _
    rw [ite_eq_left hj, Fin.ext_iff]
    simp [num]
  refine ⟨C, ⟨fun v hv => (hp0 v).1 ((congrArg Fin.val hv).trans ((hp0 K.s).2 rfl)), ?_, fun v hv => ?_, fun a b hab => ?_⟩, fun j => ?_⟩
  · have h1 : p K.s = 0 := (hp0 K.s).2 rfl
    exact ite_eq_right (fun h : 1 ≤ p K.s ∧ p K.s ≤ k => by omega)
  · have h1 : p v ≠ 0 := fun h => hv ((hp0 v).1 h)
    have h2 := hle v
    have h3 : C.gate (C.par v) = g (p v) := ite_eq_left (show 1 ≤ p v ∧ p v ≤ k by omega)
    rw [h3]
    exact Fin.lt_def.2 (H.gate (p v) (by omega) h2).2.1
  · obtain ⟨B, hB, h1, h2⟩ := hF2 a b hab
    have hsize := H.size
    rw [Finset.card_univ, Fintype.card_fin] at hsize
    have hBS : B ∈ S := by
      by_contra hn
      have h4 := Finset.sum_sdiff (f := fun B : Finset (Fin K.n) => B.card - 1) hS
      have h5 := Finset.single_le_sum (f := fun B : Finset (Fin K.n) => B.card - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨hB, hn⟩)
      have h6 := Finset.one_lt_card.2 ⟨a, h1, b, h2, hab.ne⟩
      omega
    obtain ⟨i, i1, i2, h⟩ := H.used B hBS
    exact ⟨⟨i, by omega⟩, (hin _ ⟨i1, i2⟩ a).2 ((h a).2 h1), (hin _ ⟨i1, i2⟩ b).2 ((h b).2 h2)⟩
  · by_cases hj : 1 ≤ j.val ∧ j.val ≤ k
    · obtain ⟨-, -, B, hB, h⟩ := H.gate j.val hj.1 hj.2
      have : C.block j = B := Finset.ext fun v => (hin j hj v).trans (h v)
      exact Or.inl (this ▸ hS hB)
    · have hout : ∀ v ∈ C.block j, v = K.s := fun v hv => by
        rcases C.mem_block.1 hv with h | h
        · have h1 : p v = j.val := congrArg Fin.val h
          have := hle v
          exact (hp0 v).1 (by omega)
        · exact h.trans (ite_eq_right hj)
      exact Or.inr (Finset.card_le_one.2 fun a ha b hb => (hout a ha).trans (hout b hb).symm)

/-- **The layout by blocks for every graph**: from every start node, every connected graph is a tree of blocks that are single links or 2-connected
(or the single node `s`, for the numbers that are not used). -/
theorem chords_layout (K : Known) : ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, ChordsBlock K.G (C.block j) ∨ (C.block j).card ≤ 1 := by
  obtain ⟨F, h1, h2, h3⟩ := chords_blocks K.connected
  obtain ⟨C, hC, h⟩ := chords_layout_of h2 h3
  exact ⟨C, hC, fun j => (h j).imp_left (h1 _)⟩

omit [DecidableEq V] in
/-- A connected part has a walk through all its nodes. -/
theorem chords_tour [Fintype V] {B : Finset V} (h : (G.induce {v | v ∈ B}).Connected) {g e : V} (hg : g ∈ B) (he : e ∈ B) :
    ∃ l, ModesTour G B g e l := by
  obtain ⟨p, hp⟩ := exists_covering_walk h ⟨g, hg⟩ ⟨e, he⟩
  refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, fun v => ⟨fun hv => ?_, fun hv => List.mem_map.2 ⟨⟨v, hv⟩, hp _, rfl⟩⟩⟩
  · rw [List.head?_map, ← p.cons_tail_support]; rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]; rfl
  · rw [List.isChain_map]
    exact p.isChain_adj_support.imp fun {a b} hab => ⟨hab, a.2, b.2⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact x.2

/-- A single link, or a single node, has a walk through all its nodes. -/
theorem chords_tour_small {B : Finset V} (h : (∃ a b, G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) {g e : V} (hg : g ∈ B) (he : e ∈ B) :
    ∃ l, ModesTour G B g e l := by
  rcases h with ⟨a, b, hab, rfl⟩ | h
  · have key : ∀ x y, G.Adj x y → ({x, y} : Finset V) = {a, b} → ∀ z, z = x ∨ z = y → ∃ l, ModesTour G {a, b} x z l := by
      intro x y hxy hB z hz
      have hx : x ∈ ({a, b} : Finset V) := hB ▸ by simp
      have hy : y ∈ ({a, b} : Finset V) := hB ▸ by simp
      rcases hz with rfl | rfl
      · exact ⟨[z, y, z], rfl, rfl, by simp [BranchLink, hxy, hxy.symm, hx, hy, -Finset.mem_insert], fun v => by rw [← hB]; simp; tauto⟩
      · exact ⟨[x, z], rfl, rfl, by simp [BranchLink, hxy, hx, hy, -Finset.mem_insert], fun v => by rw [← hB]; simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg he
    rcases hg with rfl | rfl
    · exact key _ b hab rfl e he
    · exact key _ a hab.symm (Finset.pair_comm _ _) e he.symm
  · obtain rfl := Finset.card_le_one.1 h g hg e he
    exact ⟨[g], rfl, rfl, List.isChain_singleton _, fun v => ⟨fun hv => by rw [List.mem_singleton.1 hv]; exact hg,
      fun hv => List.mem_singleton.2 (Finset.card_le_one.1 h v hv g hg)⟩⟩

end Blocks

/-! ## The reduction to 2-connected graphs -/

section Reduction

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V}

/-- The weights that the intervals `[lo, θ lo]` allow on the links of a block. -/
def ChordsOk (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (θ : ℝ) (w : Sym2 V → ℝ) : Prop :=
  ∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ θ * lo s(a, b)

omit [DecidableEq V] in
/-- The weight of a relabelled walk. -/
theorem chords_map_weight {V' : Type} (φ : V' → V) (w : Sym2 V → ℝ) : ∀ l : List V', walkWeight w (l.map φ) = walkWeight (fun E => w (E.map φ)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := chords_map_weight φ w (b :: l)
    simp only [List.map_cons, walkWeight] at this ⊢
    rw [this]; rfl

omit [DecidableEq V] in
/-- **A plan for a block may be made in the block alone**: a plan for the graph with node set `Fin m` that is a copy of the block gives one for the block. -/
theorem chords_relabel {m : ℕ} (φ : Fin m → V) (hφ : Function.Injective φ) (hB : ∀ v, v ∈ B ↔ ∃ x, φ x = v) {lo : Sym2 V → ℝ} {θ β : ℝ} {g e : Fin m}
    (h : ∃ W, ModesPlan (G.comap φ) (ChordsOk (G.comap φ) Finset.univ (fun E => lo (E.map φ)) θ) Finset.univ g e β W) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (φ g) (φ e) β W := by
  obtain ⟨W, hW⟩ := h
  refine ⟨fun w => (W fun E => w (E.map φ)).map φ, fun w w' => ?_, fun w => ?_, fun w hw P hP => ?_⟩
  · rcases hW.online (fun E => w (E.map φ)) (fun E => w' (E.map φ)) with h | ⟨p, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
    · left; simp only [h]
    · exact Or.inr ⟨p.map φ, E.map φ, h1.map φ, h2.map φ, ⟨φ x, List.mem_map_of_mem hx, Sym2.mem_map.2 ⟨x, hxE, rfl⟩⟩, h4⟩
  · have ht := hW.tour fun E => w (E.map φ)
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rw [List.head?_map, ht.head]; rfl
    · rw [List.getLast?_map, ht.last]; rfl
    · rw [List.isChain_map]
      exact ht.chain.imp fun {a b} hab => ⟨hab.1, (hB _).2 ⟨a, rfl⟩, (hB _).2 ⟨b, rfl⟩⟩
    · rw [List.mem_map, hB]
      exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, (ht.mem x).2 (Finset.mem_univ x), hx⟩⟩
  · obtain ⟨P', rfl⟩ : ∃ P' : List (Fin m), P = P'.map φ := by
      have : ∀ l : List V, (∀ v ∈ l, v ∈ B) → ∃ l' : List (Fin m), l = l'.map φ := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨[], rfl⟩
        | cons a l ih =>
          intro hl
          obtain ⟨l', rfl⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
          obtain ⟨x, rfl⟩ := (hB a).1 (hl a (List.mem_cons_self))
          exact ⟨x :: l', rfl⟩
      exact this P fun v hv => (hP.mem v).1 hv
    rw [chords_map_weight, chords_map_weight]
    refine hW.cost _ (fun a b hab => hw (φ a) (φ b) ⟨hab.1, (hB _).2 ⟨a, rfl⟩, (hB _).2 ⟨b, rfl⟩⟩) P' ⟨?_, ?_, ?_, fun v => ⟨fun _ => Finset.mem_univ v, fun _ => ?_⟩⟩
    · have := hP.head
      rw [List.head?_map] at this
      obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.1 this
      rw [h1, hφ h2]
    · have := hP.last
      rw [List.getLast?_map] at this
      obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.1 this
      rw [h1, hφ h2]
    · have := hP.chain
      rw [List.isChain_map] at this
      exact this.imp fun {a b} hab => ⟨hab.1, Finset.mem_univ a, Finset.mem_univ b⟩
    · obtain ⟨x, hx, h2⟩ := List.mem_map.1 ((hP.mem (φ v)).2 ((hB _).2 ⟨v, rfl⟩))
      exact hφ h2 ▸ hx

/-- The copy of a 2-connected part is 2-connected. -/
theorem chords_two_copy {m : ℕ} (φ : Fin m → V) (hφ : Function.Injective φ) (hB : ∀ v, v ∈ B ↔ ∃ x, φ x = v) (h : ChordsTwo G B) :
    ChordsTwo (G.comap φ) Finset.univ := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ (p : V → Prop) (q : Fin m → Prop), (∀ x, q x ↔ p (φ x)) → (∀ v, p v → ∃ x, φ x = v) → (G.induce {v | p v}).Connected →
      ((G.comap φ).induce {x | q x}).Connected := by
    intro p q hpq hp hc
    choose ψ hψ using fun v : {v | p v} => hp v.1 v.2
    let f : G.induce {v | p v} →g (G.comap φ).induce {x | q x} :=
      ⟨fun v => ⟨ψ v, (hpq _).2 (by rw [hψ]; exact v.2)⟩, fun {a b} hab => by
        show G.Adj (φ (ψ a)) (φ (ψ b))
        rw [hψ, hψ]; exact hab⟩
    refine hc.map f fun x => ⟨⟨φ x.1, (hpq _).1 x.2⟩, Subtype.ext (hφ (hψ _))⟩
  refine ⟨?_, ?_, fun c _ => ?_⟩
  · have : B = Finset.univ.image φ := Finset.ext fun v => by rw [hB]; simp
    rw [this, Finset.card_image_of_injective _ hφ] at h1
    exact h1
  · exact key (fun v => v ∈ B) (fun x => x ∈ Finset.univ) (fun x => ⟨fun _ => (hB _).2 ⟨x, rfl⟩, fun _ => Finset.mem_univ x⟩) (fun v hv => (hB v).1 hv) h2
  · exact key (fun v => v ∈ B ∧ v ≠ φ c) (fun x => x ∈ Finset.univ ∧ x ≠ c)
      (fun x => ⟨fun h => ⟨(hB _).2 ⟨x, rfl⟩, hφ.ne h.2⟩, fun h => ⟨Finset.mem_univ x, fun he => h.2 (he ▸ rfl)⟩⟩)
      (fun v hv => (hB v).1 hv.1) (h3 _ ((hB _).2 ⟨c, rfl⟩))

/-- Plans for the 2-connected blocks of an instance give a plan for the instance. -/
theorem chords_compose {K : Known} {β : ℝ} (hβ : 1 ≤ β)
    (h : ∀ B, ChordsTwo K.G B → ∀ g ∈ B, ∀ e ∈ B, ∃ W, ModesPlan K.G (ChordsOk K.G B K.lo K.vartheta) B g e β W) : ∃ W, ModesGlobal K β W := by
  obtain ⟨C, hC, hk⟩ := chords_layout K
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  have small : ((∃ a b, K.G.Adj a b ∧ C.block j = {a, b}) ∨ (C.block j).card ≤ 1) → _ := fun hs =>
    chords_small (Ok := fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  rcases hk j with (hs | hs) | hs
  · exact small (Or.inl hs)
  · obtain ⟨W, hW⟩ := h _ hs _ hg _ he
    exact ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩⟩
  · exact small (Or.inr hs)

/-- **2-connected graphs decide**, for any ratio `β ≥ 1` and any `θ`: if every 2-connected graph, with all intervals `[lo, θ lo]`, has an online plan
with ratio `β` between any two nodes (equal ones included), then every instance with `ϑ ≤ θ` has one. -/
theorem chords_reduction {θ β : ℝ} (hβ : 1 ≤ β)
    (h : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (lo : Sym2 (Fin m) → ℝ), ChordsTwo H Finset.univ → (∀ a b, H.Adj a b → 0 < lo s(a, b)) →
      ∀ g e, ∃ W, ModesPlan H (ChordsOk H Finset.univ lo θ) Finset.univ g e β W) {K : Known} (hK : K.vartheta ≤ θ) : ∃ W, ModesGlobal K β W := by
  refine chords_compose hβ fun B hB g hg e he => ?_
  let f := B.equivFin.symm
  let φ : Fin B.card → Fin K.n := fun x => (f x).1
  have hφ : Function.Injective φ := Subtype.val_injective.comp f.injective
  have hBφ : ∀ v, v ∈ B ↔ ∃ x, φ x = v := fun v =>
    ⟨fun hv => ⟨f.symm ⟨v, hv⟩, by simp [φ]⟩, fun ⟨x, hx⟩ => hx ▸ (f x).2⟩
  obtain ⟨g, rfl⟩ := (hBφ g).1 hg
  obtain ⟨e, rfl⟩ := (hBφ e).1 he
  obtain ⟨W, hW⟩ := chords_relabel φ hφ hBφ (h _ _ (fun E => K.lo (E.map φ)) (chords_two_copy φ hφ hBφ hB) (fun a b hab => K.lo_pos _ hab) g e)
  refine ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => ⟨(hw a b hab).1, (hw a b hab).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right hK (K.lo_pos _ hab.1).le

open Classical in
/-- Follow an online plan with ratio `β` if there is one. -/
noncomputable def chordsFollow (β : ℝ) : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K β W then modesFollow K (Classical.choose h) v else K.t

/-- Following a plan with ratio `β` explores with ratio at most `β`. -/
theorem chordsFollow_ratio {β : ℝ} (hβ : 0 < β) {I : Instance} (h : ∃ W, ModesGlobal I.known β W) :
    Solves (chordsFollow β) I ∧ ratio (chordsFollow β) I ≤ β := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := chordsFollow β) hW.online (hW.tour I.w) fun v => by
    simp only [chordsFollow]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours hβ fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **The reduction for algorithms**: plans for all 2-connected graphs give one algorithm for all instances. -/
theorem chords_reduction_algorithm {θ β : ℝ} (hβ : 1 ≤ β)
    (h : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (lo : Sym2 (Fin m) → ℝ), ChordsTwo H Finset.univ → (∀ a b, H.Adj a b → 0 < lo s(a, b)) →
      ∀ g e, ∃ W, ModesPlan H (ChordsOk H Finset.univ lo θ) Finset.univ g e β W) :
    ∃ A : Algorithm, ∀ I : Instance, I.known.vartheta ≤ θ → Solves A I ∧ ratio A I ≤ β :=
  ⟨chordsFollow β, fun _ hI => chordsFollow_ratio (by linarith) (chords_reduction hβ h hI)⟩

end Reduction

/-! ## Graphs whose blocks have few links more than a spanning tree -/

section Bounded

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- **Every 2-connected part has at most `k` links more than a spanning tree.**  The number of blocks is not bounded. -/
def ChordsBounded (k : ℕ) (G : SimpleGraph (Fin n)) : Prop := ∀ B, ChordsTwo G B → (chordsLinks G B).card ≤ B.card - 1 + k

/-- Every node outside a part brings a link. -/
theorem chords_excess (hG : G.Connected) : ∀ (r : ℕ) (B : Finset (Fin n)), B.Nonempty → B.card + r = n →
    (chordsLinks G B).card + r ≤ (chordsLinks G Finset.univ).card := by
  intro r
  induction r with
  | zero =>
    intro B _ hr
    have : B = Finset.univ := Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; omega)
    rw [this, Nat.add_zero]
  | succ r ih =>
    intro B hB hr
    obtain ⟨a, ha, b, hb, hab⟩ := modes_exit hG hB (fun h => by rw [h, Finset.card_univ, Fintype.card_fin] at hr; omega)
    have h1 := ih (insert b B) (Finset.insert_nonempty _ _) (by rw [Finset.card_insert_of_notMem hb]; omega)
    have h2 : insert s(a, b) (chordsLinks G B) ⊆ chordsLinks G (insert b B) := by
      intro E hE
      rcases Finset.mem_insert.1 hE with rfl | hE
      · exact chordsLinks_mk.2 ⟨hab, by simp [ha], by simp⟩
      · induction E using Sym2.ind with
        | _ x y =>
          obtain ⟨e1, e2, e3⟩ := chordsLinks_mk.1 hE
          exact chordsLinks_mk.2 ⟨e1, by simp [e2], by simp [e3]⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_insert_of_notMem fun h => hb (chordsLinks_mk.1 h).2.2] at h3
    omega

/-- A connected graph with at most `k` links more than a spanning tree is in the class. -/
theorem chordsBounded_of_links (hG : G.Connected) {k : ℕ} (h : (chordsLinks G Finset.univ).card ≤ n - 1 + k) : ChordsBounded k G := fun B hB => by
  have hc : 0 < B.card := by have := hB.1; omega
  have hle : B.card ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
  have := chords_excess hG (n - B.card) B (Finset.card_pos.1 hc) (by omega)
  omega

/-- Every graph is in the class for some `k`. -/
theorem chordsBounded_exists (G : SimpleGraph (Fin n)) : ∃ k, ChordsBounded k G :=
  ⟨(chordsLinks G Finset.univ).card, fun B _ => (Finset.card_le_card fun E hE => by
    induction E using Sym2.ind with
    | _ x y => exact chordsLinks_mk.2 ⟨(chordsLinks_mk.1 hE).1, Finset.mem_univ _, Finset.mem_univ _⟩).trans (Nat.le_add_left _ _)⟩

/-- **A plan for every graph of the class.** -/
theorem chords_global {K : Known} {k : ℕ} (hG : ChordsBounded k K.G) (h1 : 1 < K.vartheta) (h4 : K.vartheta ≤ 4) :
    ∃ W, ModesGlobal K (K.vartheta - chordsGain K.vartheta k) W :=
  chords_compose (by linarith [chordsGain_le (k := k) h1]) fun B hB _ hg _ he =>
    chords_plan h1 h4 (hG B hB) (chords_tour hB.2.1 hg he) fun _ _ hab => K.lo_pos _ hab.1

/-- **A theta graph with `r` paths**: two nodes `u ≠ v` are joined by `r` paths that share only `u` and `v` and contain every link.  A theta graph
has `r = 3`, a cycle `r = 2`; any lengths are allowed. -/
def ChordsTheta (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, u ≠ v ∧ ∃ p : Fin r → G.Walk u v, (∀ i, (p i).IsPath) ∧ (∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = u ∨ x = v) ∧
    ∀ E ∈ G.edgeSet, ∃ i, E ∈ (p i).edges

/-- **Theta graphs are in the class**: `r` paths give `r - 1` links more than a spanning tree. -/
theorem chordsBounded_theta (hG : G.Connected) {r : ℕ} (h : ChordsTheta r G) : ChordsBounded (r - 1) G := by
  classical
  obtain ⟨u, v, huv, p, h1, h2, h3⟩ := h
  refine chordsBounded_of_links hG ?_
  let N : Fin r → Finset (Fin n) := fun i => (p i).support.toFinset \ {u, v}
  have hN : ∀ i, (N i).card + 1 = (p i).length := fun i => by
    have e1 : ({u, v} : Finset (Fin n)) ⊆ (p i).support.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have e2 := Finset.card_sdiff_add_card_eq_card e1
    rw [Finset.card_pair huv, List.toFinset_card_of_nodup (h1 i).support_nodup, SimpleGraph.Walk.length_support] at e2
    show ((p i).support.toFinset \ {u, v}).card + 1 = _
    omega
  have hd : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint N := fun i _ j _ hij => Finset.disjoint_left.2 fun x hx hx' => by
    simp only [N, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    exact hx.2 (h2 i j hij x hx.1 hx'.1)
  have c1 : 2 + ∑ i, (N i).card ≤ n := by
    rw [← Finset.card_biUnion hd, ← Finset.card_pair huv, ← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    · refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx'
      exact (Finset.mem_sdiff.1 hi).2 hx
  have c2 : (chordsLinks G Finset.univ).card ≤ ∑ i, (p i).length := by
    have : chordsLinks G Finset.univ ⊆ Finset.univ.biUnion fun i => (p i).edges.toFinset := fun E hE => by
      obtain ⟨i, hi⟩ := h3 E (by
        induction E using Sym2.ind with
        | _ x y => exact (chordsLinks_mk.1 hE).1)
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, List.mem_toFinset.2 hi⟩
    refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_))
    exact (List.toFinset_card_le _).trans_eq (SimpleGraph.Walk.length_edges _)
  have c3 : ∑ i, (p i).length = ∑ i, (N i).card + r := by
    rw [← Finset.sum_congr rfl fun i _ => hN i, Finset.sum_add_distrib]
    simp
  omega

/-- **A cycle with chords**: a copy of the cycle with `m + 3` nodes and the links `C`. -/
theorem chordsBounded_cycle (hG : G.Connected) {m : ℕ} {C : Finset (Sym2 (Fin (m + 3)))}
    (f : (SimpleGraph.cycleGraph (m + 3) ⊔ SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin (m + 3))))) ≃g G) : ChordsBounded (C.card + 1) G := by
  classical
  refine chordsBounded_of_links hG ?_
  have hn : m + 3 = n := by simpa using Fintype.card_congr f.toEquiv
  have h1 : chordsLinks G Finset.univ ⊆ (Finset.univ.image fun i : Fin (m + 3) => s(f i, f (i + 1))) ∪ C.image (Sym2.map f) := fun E hE => by
    induction E using Sym2.ind with
    | _ x y =>
      obtain ⟨x, rfl⟩ := f.surjective x
      obtain ⟨y, rfl⟩ := f.surjective y
      have h := f.map_adj_iff.1 (chordsLinks_mk.1 hE).1
      rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.cycleGraph_adj] at h
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases h with (h | h) | h
      · refine Or.inl ⟨y, Finset.mem_univ _, ?_⟩
        rw [show y + 1 = x by rw [← h]; abel, Sym2.eq_swap]
      · refine Or.inl ⟨x, Finset.mem_univ _, ?_⟩
        rw [show x + 1 = y by rw [← h]; abel]
      · exact Or.inr ⟨s(x, y), h.1, rfl⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin (m + 3)))) (f := fun i => s(f i, f (i + 1))))
  have h4 := (Finset.card_image_le (s := C) (f := Sym2.map f))
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

end Bounded

/-! ## The rule -/

section Rule

open Classical in
/-- **The rule**: follow a plan with ratio `ϑ - chordsGain ϑ k` for the least `k` for which there is one; otherwise `modesRule`. -/
noncomputable def chordsRule : Algorithm where
  next K v := if h : ∃ k, ∃ W, ModesGlobal K (K.vartheta - chordsGain K.vartheta k) W then modesFollow K (Classical.choose (Nat.find_spec h)) v
    else modesRule.next K v

variable {I : Instance}

/-- `ϑ` is at least `1`. -/
theorem chords_one_le (K : Known) : 1 ≤ K.vartheta := by
  obtain ⟨b, hb⟩ : ∃ b, K.G.Adj K.s b := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    exact K.connected.preconnected.exists_adj_of_nontrivial K.s
  have hb : s(K.s, b) ∈ K.G.edgeSet := hb
  have h1 := K.lo_pos _ hb
  have h2 := (K.lo_le_hi _ hb).trans (hi_le_vartheta_mul K hb)
  by_contra h
  nlinarith

/-- With a plan for `k`, the rule explores and has the ratio of the plan. -/
theorem chordsRule_of_plan {k : ℕ} (h : ∃ W, ModesGlobal I.known (I.known.vartheta - chordsGain I.known.vartheta k) W) :
    Solves chordsRule I ∧ ratio chordsRule I ≤ I.known.vartheta - chordsGain I.known.vartheta k := by
  classical
  have h' : ∃ k, ∃ W, ModesGlobal I.known (I.known.vartheta - chordsGain I.known.vartheta k) W := ⟨k, h⟩
  have hW := Classical.choose_spec (Nat.find_spec h')
  obtain ⟨h1, h2⟩ := modes_follow (A := chordsRule) hW.online (hW.tour I.w) fun v => by
    simp only [chordsRule]; exact dite_eq_left h'
  have hθ := chords_one_le I.known
  have key : 0 < I.known.vartheta - chordsGain I.known.vartheta (Nat.find h') ∧
      chordsGain I.known.vartheta k ≤ chordsGain I.known.vartheta (Nat.find h') := by
    rcases hθ.eq_or_lt with h0 | h0
    · rw [chordsGain_one h0.symm, chordsGain_one h0.symm]; exact ⟨by linarith, le_rfl⟩
    · exact ⟨by linarith [chordsGain_le (k := Nat.find h') h0], chordsGain_anti h0 (Nat.find_min' h' h)⟩
  have := lowTheta_ratio_of_tours key.1 fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)
  exact ⟨h1, by linarith [key.2]⟩

/-- **The rule explores every instance, with ratio at most `ϑ`.** -/
theorem chordsRule_solves (I : Instance) : Solves chordsRule I ∧ ratio chordsRule I ≤ I.known.vartheta := by
  by_cases h : ∃ k, ∃ W, ModesGlobal I.known (I.known.vartheta - chordsGain I.known.vartheta k) W
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h1, h2⟩ := chordsRule_of_plan hk
    refine ⟨h1, h2.trans ?_⟩
    rcases (chords_one_le I.known).eq_or_lt with h0 | h0
    · rw [chordsGain_one h0.symm]; linarith
    · linarith [chordsGain_pos (k := k) h0]
  · have hr : run chordsRule I = run modesRule I := lowTheta_run_eq fun v => by simp only [chordsRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (modesRule_solves I), by rw [(lowTheta_same hr).2]; exact modesRule_ratio_le_vartheta I⟩

/-- **The ratio on graphs whose 2-connected parts have at most `k` links more than a spanning tree.** -/
theorem chordsRule_bounded {k : ℕ} (hG : ChordsBounded k I.known.G) (h1 : 1 < I.known.vartheta) (h4 : I.known.vartheta ≤ 4) :
    ratio chordsRule I ≤ I.known.vartheta - chordsGain I.known.vartheta k :=
  (chordsRule_of_plan (chords_global hG h1 h4)).2

/-- **Below `min(ϑ, 2)` on this class**, for every `1 < ϑ ≤ 2`, by the fixed amount `chordsGain ϑ k`. -/
theorem chordsRule_lt {k : ℕ} (hG : ChordsBounded k I.known.G) (h1 : 1 < I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio chordsRule I ≤ min I.known.vartheta 2 - chordsGain I.known.vartheta k ∧ ratio chordsRule I < min I.known.vartheta 2 := by
  have h := chordsRule_bounded hG h1 (by linarith)
  rw [min_eq_left h2]
  exact ⟨h, by linarith [chordsGain_pos (k := k) h1]⟩

/-- **Below `ϑ` on every instance** with `1 < ϑ ≤ 4`; here the gain depends on the graph. -/
theorem chordsRule_strict (I : Instance) (h1 : 1 < I.known.vartheta) (h4 : I.known.vartheta ≤ 4) : ratio chordsRule I < I.known.vartheta := by
  obtain ⟨k, hk⟩ := chordsBounded_exists I.known.G
  linarith [chordsRule_bounded hk h1 h4, chordsGain_pos (k := k) h1]

/-- **All theta graphs** (`r = 3`), and all graphs of `r` paths between two nodes: any lengths, any `s` and `t` with `s ≠ t` (a `Known` has `s_ne_t`), all intervals. -/
theorem chordsRule_theta {r : ℕ} (hG : ChordsTheta r I.known.G) (h1 : 1 < I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio chordsRule I ≤ min I.known.vartheta 2 - chordsGain I.known.vartheta (r - 1) ∧ ratio chordsRule I < min I.known.vartheta 2 :=
  chordsRule_lt (chordsBounded_theta I.known.connected hG) h1 h2

/-- **All cycles with chords**: the gain depends only on `ϑ` and on the number of chords. -/
theorem chordsRule_cycle {m : ℕ} {C : Finset (Sym2 (Fin (m + 3)))}
    (hG : Nonempty ((SimpleGraph.cycleGraph (m + 3) ⊔ SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin (m + 3))))) ≃g I.known.G))
    (h1 : 1 < I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio chordsRule I ≤ min I.known.vartheta 2 - chordsGain I.known.vartheta (C.card + 1) ∧ ratio chordsRule I < min I.known.vartheta 2 := by
  obtain ⟨f⟩ := hG
  exact chordsRule_lt (chordsBounded_cycle I.known.connected f) h1 h2

/-- A cycle with chords in which every link is announced with the interval `[1, θ]`. -/
noncomputable def chordsKnown (m : ℕ) (C : Finset (Sym2 (Fin (m + 3)))) (θ : ℝ) (hθ : 1 ≤ θ) (s t : Fin (m + 3)) (h : s ≠ t) : Known where
  n := m + 3
  G := SimpleGraph.cycleGraph (m + 3) ⊔ SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin (m + 3))))
  connected := (modesCycle m θ hθ s t h).connected.mono le_sup_left
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := s
  t := t
  s_ne_t := h

/-- Such instances exist for every `θ ≥ 1`, every set of chords and all `s ≠ t`. -/
theorem chordsKnown_vartheta (m : ℕ) (C : Finset (Sym2 (Fin (m + 3)))) (θ : ℝ) (hθ : 1 ≤ θ) (s t : Fin (m + 3)) (h : s ≠ t) :
    (chordsKnown m C θ hθ s t h).vartheta = θ := by
  have : Nonempty (chordsKnown m C θ hθ s t h).G.edgeSet := by
    have : Nontrivial (Fin (chordsKnown m C θ hθ s t h).n) := ⟨⟨s, t, h⟩⟩
    obtain ⟨b, hb⟩ := (chordsKnown m C θ hθ s t h).connected.preconnected.exists_adj_of_nontrivial s
    exact ⟨⟨s(s, b), hb⟩⟩
  have h1 : ∀ e : (chordsKnown m C θ hθ s t h).G.edgeSet, (chordsKnown m C θ hθ s t h).hi e / (chordsKnown m C θ hθ s t h).lo e = θ := fun _ => div_one θ
  simp only [Known.vartheta, h1, ciSup_const]

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
