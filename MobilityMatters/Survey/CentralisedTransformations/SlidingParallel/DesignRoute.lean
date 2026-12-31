module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: a route is a walk of legal moves

Hub task #7009: obligation O4 (`RouteLegal`) of the design for `compact_skyline` (CompactDesign.lean,
hub task #7004). **This is a statement about our own schedule, not the printed one.** The source
statement behind it is [Michail2019Transformation] Lemma 11 (p. 28: a node on the cell-perimeter of a
connected shape walks the whole cell-perimeter by rotations and slidings) and Lemma 13 (p. 29: a
removable node walks the cell-perimeter of the remaining shape).

| Source | Lean name | Status |
|---|---|---|
| O4 of hub task #7004 (own; cf. [Michail2019Transformation] Lemmas 11, 13 p. 28-29) | `routeLegal` : `RouteLegal` | PROVED (no hypothesis beyond those inside `RouteLegal`: a run `IsRun`, the invariant `Inv`, a movable module, a route) |
| one contour step that changes the cell is a rotation or a sliding (own; cf. Lemma 11 p. 28) | `legalMv_fwd` | PROVED (hypothesis: `OnContour`, an empty cell beside a module) |
| the contour steps keep the state on the contour (own) | `OnContour.fwd`, `OnContour.bwd` | PROVED |
| a route is a legal walk, for any configuration (own) | `isWalk_of_route` | PROVED (hypotheses: the goal cell is empty, the last cell of the line is occupied and is the only occupied neighbour of the goal cell) |
| Lemmas 11 to 13 themselves | none | NOT STATED here |

**Where the invariant is used.** Only its fields `line` and `side`, and only for the three facts about the
goal cell in `isWalk_of_route`:

* at the start, the scan begins in the goal cell with the end of the line as support, so this state is on
  the contour only if the goal cell is empty and the end of the line is occupied;
* at the end, `Route` lets a walk pass the goal cell and go on (`e j = M` with `j < len`). Such a step is
  legal too: the goal cell has one occupied neighbour, so the contour leaves it at once and does not
  turn inside it. If the contour turned inside the goal cell, `Route` would allow a "step" from the goal
  cell to itself, which is not a move.

That the module is movable and that the configuration comes from a run is not used.

Proof: all states of the scan are on the contour of `S`; when the support is no longer the leaving
module `x`, the state is on the contour of `S \ {x}`, and stays so along the contour. Step `j` of the
route is the contour step after the last visit `e j` to its cell, a step of the walk before loop erasure.
It changes the cell: if `e j < M` because `e j` is the last visit, if `e j = M` by the remark above.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-- The state `s` (cell, direction of the support) is on the contour of `S`: the cell is empty and the
neighbour in the direction of the support is a module. -/
def OnContour (S : Set Cell) (s : Cell × Cell) : Prop :=
  s.1 ∉ S ∧ s.2 ∈ unit4 ∧ s.1 + s.2 ∈ S

/-- A clockwise step stays on the contour. -/
theorem OnContour.fwd {S : Set Cell} {s : Cell × Cell} (h : OnContour S s) :
    OnContour S (fwd S s) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold CompactDesign.fwd
  split_ifs with ha hb
  · exact ⟨h1, rv_rot90_unit4 h2, ha⟩
  · exact ⟨ha, h2, hb⟩
  · refine ⟨hb, neg_unit4 (rv_rot90_unit4 h2), ?_⟩
    have e : s.1 + rot90 s.2 + s.2 + -rot90 s.2 = s.1 + s.2 := by abel
    show s.1 + rot90 s.2 + s.2 + -rot90 s.2 ∈ S
    rw [e]; exact h3

/-- A counterclockwise step stays on the contour. -/
theorem OnContour.bwd {S : Set Cell} {s : Cell × Cell} (h : OnContour S s) :
    OnContour S (bwd S s) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold CompactDesign.bwd
  split_ifs with ha hb
  · refine ⟨h1, neg_unit4 (rv_rot90_unit4 h2), ?_⟩
    show s.1 + -rot90 s.2 ∈ S
    rw [← sub_eq_add_neg]; exact ha
  · exact ⟨ha, h2, hb⟩
  · refine ⟨hb, rv_rot90_unit4 h2, ?_⟩
    have e : s.1 - rot90 s.2 + s.2 + rot90 s.2 = s.1 + s.2 := by abel
    show s.1 - rot90 s.2 + s.2 + rot90 s.2 ∈ S
    rw [e]; exact h3

/-- Iterates of a step that stays on the contour stay on the contour. -/
theorem OnContour.iterate {S : Set Cell} {f : Cell × Cell → Cell × Cell}
    (hf : ∀ s, OnContour S s → OnContour S (f s)) {s : Cell × Cell} (h : OnContour S s) :
    ∀ n, OnContour S (f^[n] s)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hf _ (OnContour.iterate hf h n)

/-- **One contour step is a legal move**: a clockwise step along the contour of `R` that changes the cell
is a sliding or a rotation whose support lies in `R` and whose swept cells are empty. -/
theorem legalMv_fwd {R : Set Cell} {s : Cell × Cell} (h : OnContour R s)
    (hne : (fwd R s).1 ≠ s.1) : LegalMv R s.1 (fwd R s).1 s.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hw : rot90 s.2 ∈ ({rot90 s.2, -rot90 s.2} : Set Cell) := Set.mem_insert _ _
  revert hne
  unfold CompactDesign.fwd
  split_ifs with ha hb
  · exact fun hne => absurd rfl hne
  · intro _
    have hadj : grid.Adj s.1 (s.1 + rot90 s.2) := ⟨_, rv_rot90_unit4 h2, rfl⟩
    refine ⟨h2, ⟨_, hw, Or.inl rfl⟩, ?_, Set.disjoint_left.2 ?_⟩
    · rintro c (rfl | ⟨-, rfl⟩)
      · exact h3
      · exact hb
    · rintro c (rfl | rfl | ⟨hn, -⟩)
      · exact h1
      · exact ha
      · exact absurd hadj hn
  · intro _
    have hnadj : ¬ grid.Adj s.1 (s.1 + rot90 s.2 + s.2) := by
      intro hadj
      have c1 := rv_adj_cases hadj
      have c2 := rv_unit_cases h2
      simp only [rot90, Prod.fst_add, Prod.snd_add] at c1
      omega
    refine ⟨h2, ⟨_, hw, Or.inr (add_right_comm _ _ _)⟩, ?_, Set.disjoint_left.2 ?_⟩
    · rintro c (rfl | ⟨hadj, -⟩)
      · exact h3
      · exact absurd hadj hnadj
    · rintro c (rfl | rfl | ⟨-, rfl⟩)
      · exact h1
      · exact hb
      · show s.1 + rot90 s.2 + s.2 - s.2 ∉ R
        rw [add_sub_cancel_right]; exact ha

/-- **A route is a walk of legal moves**, in every configuration whose goal cell is empty and has the
last cell of the line as its only occupied neighbour. -/
theorem isWalk_of_route {r : Cell} {X : Cfg} (hg : goalCell r X.L ∉ X.S)
    (ht : goalCell r X.L + (-1, 0) ∈ X.S)
    (hn : ∀ u ∈ unit4, goalCell r X.L + u ∈ X.S → u = (-1, 0))
    {k len : ℕ} {x : Cell} {c d : ℕ → Cell} (hr : Route r X (up r X k) x len c d) :
    IsWalk (X.S \ {c 0}) len c d := by
  obtain ⟨b, u, M, σ, e, -, hb, -, hσ0, -, hσ, hM, -, hc0, -, he, hstep⟩ := hr
  rw [hc0]
  -- the scan is on the contour of `S`
  have h0 : OnContour X.S (goalCell r X.L, ((-1, 0) : Cell)) := ⟨hg, by simp [unit4], ht⟩
  have h1 : OnContour X.S (up r X k) := OnContour.iterate (fun _ => OnContour.bwd) h0 k
  have h2 : OnContour X.S ((fwd X.S)^[b] (up r X k)) :=
    OnContour.iterate (fun _ => OnContour.fwd) h1 b
  -- the walk before loop erasure is on the contour of the other modules
  have h3 : OnContour (X.S \ {x}) ((fwd X.S)^[b] (up r X k)) :=
    ⟨fun h => h2.1 h.1, h2.2.1, h2.2.2, hb⟩
  have hall : ∀ i, OnContour (X.S \ {x}) (σ i) := by
    intro i
    induction i with
    | zero => rw [hσ0]; exact OnContour.iterate (fun _ => OnContour.bwd) h3 u
    | succ i ih => rw [hσ]; exact ih.fwd
  intro j hj
  obtain ⟨heM, hec, hlast⟩ := he j hj.le
  obtain ⟨hc1, hd⟩ := hstep j hj
  rw [hc1, hd, ← hec, hσ]
  refine legalMv_fwd (hall _) ?_
  rcases Nat.lt_or_ge (e j) M with hlt | hge
  · -- after the last visit the cell changes
    rw [← hσ, hec]
    exact hlast _ (Nat.lt_succ_self _) hlt
  · -- in the goal cell the contour does not turn
    have hjM : e j = M := le_antisymm heM hge
    rw [hjM]
    obtain ⟨-, hu, hs⟩ := hall M
    have hs2 : (σ M).2 = (-1, 0) := hn _ hu (by rw [← hM]; exact hs.1)
    have hturn : (σ M).1 + rot90 (σ M).2 ∉ X.S \ {x} := by
      intro h
      have h' := hn _ (rv_rot90_unit4 hu) (by rw [← hM]; exact h.1)
      rw [hs2] at h'
      exact absurd h' (by decide)
    have g := gs_ne (a := (σ M).1) hu (Set.mem_insert (rot90 (σ M).2) {-rot90 (σ M).2})
    unfold CompactDesign.fwd
    split_ifs
    · exact g.2.2.1
    · show (σ M).1 + rot90 (σ M).2 + (σ M).2 ≠ (σ M).1
      rw [add_right_comm]; exact g.1

/-- Under the invariant the goal cell is empty, and its only occupied neighbour is the last cell of the
line. -/
theorem Inv.goal_facts {n : ℕ} {r : Cell} {X : Cfg} (h : Inv n r X) :
    goalCell r X.L ∉ X.S ∧ goalCell r X.L + (-1, 0) ∈ X.S ∧
      ∀ u ∈ unit4, goalCell r X.L + u ∈ X.S → u = (-1, 0) := by
  -- a module right of the anchor column is in the line
  have key : ∀ p ∈ X.S, r.1 < p.1 → p.2 = r.2 ∧ p.1 ≤ r.1 + X.L := by
    intro p hp hlt
    by_cases hl : p ∈ lineC r X.L
    · exact ⟨hl.1, hl.2.2⟩
    · rcases h.side p ⟨hp, hl⟩ with h' | h' <;> omega
  refine ⟨fun hp => ?_, h.line ?_, fun u hu hp => ?_⟩
  · have := (key _ hp (by simp only [goalCell]; omega)).2
    simp only [goalCell] at this
    omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [goalCell, Prod.fst_add, Prod.snd_add] <;> omega
  · have hc := rv_unit_cases hu
    by_contra hne
    have hne' : ¬ (u.1 = -1 ∧ u.2 = 0) := fun h' => hne (Prod.ext h'.1 h'.2)
    have hk := key _ hp (by simp only [goalCell, Prod.fst_add]; omega)
    simp only [goalCell, Prod.fst_add, Prod.snd_add] at hk
    omega

/-- **O4 of hub task #7004**: a route is a walk of legal moves over the other modules. -/
theorem routeLegal : RouteLegal := by
  intro F r N X a _ hinv k len c d _ hr
  obtain ⟨hg, ht, hn⟩ := hinv.goal_facts
  exact isWalk_of_route hg ht hn hr

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign
