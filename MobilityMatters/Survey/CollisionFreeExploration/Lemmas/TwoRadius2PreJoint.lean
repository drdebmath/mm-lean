module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Handshake

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: no collision before the synchronised phase (hub task 536)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 536, the no-collision lemma of hub task 495). Up to the first round in which both agents
start the synchronised phase (`TwoRadius2Run.JointStart`), the run of `TwoRadius2Algo.r2Algo`
never puts the two agents on one node: exploration and wait (modes 0, 1), the handshake
(observe, signal, settle: modes 2, 3, 4), with adversarial wake-up.

The run is cut at the first round `T` at which some agent is in a mode of the handshake or later
(2-5). Before it (`explore_distinct`), an agent that sees the other stays, and agents farther than
2 apart cannot meet in one round. At `T` (`first_approach`) one agent has just started the
observation and the other has too, or is asleep on its start node, or has stopped; from `T` on
the handshake lemma `TwoRadius2Handshake.r2_handshake_safe` (hub task 553, with the toolkit of hub
task 552) applies.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] §4 phases 1-2 and the handshake of `TwoRadius2Algo` (safe ports, Def. 4.1) | `r2_noCollision_preJoint` | PROVED (with subtasks 552, 553 of hub task 542, all sorry-free) |
| exploration and wait: an agent that sees the other stays | `tr_low`, `stays`, `explore_distinct` | PROVED |
| the configuration at the first approach | `first_approach` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- Agent `i` is in exploration, wait or done at round `t` (no mode of the handshake or the
synchronised phase). -/
def Low (w : CFInstance) (t : ℕ) (i : Fin w.k) : Prop :=
  (memAt w t i).mode < 2 ∨ 6 ≤ (memAt w t i).mode

/-- The bookkeeping update `upd m v` does not change the mode: `(upd m v).mode` is `m.mode`, for every memory `m` and view `v`. It only refreshes the route entry port `re` and clears the `moved` flag when `m.moved` holds. -/
theorem upd_mode (m : Mem) (v : View) : (upd m v).mode = m.mode := by
  unfold upd; split <;> rfl

/-- The bookkeeping update `upd m v` does not change the excursion node: `(upd m v).ox` is `m.ox`, for every memory `m` and view `v`. It only refreshes the route entry port `re` and clears the `moved` flag when `m.moved` holds. -/
theorem upd_ox (m : Mem) (v : View) : (upd m v).ox = m.ox := by
  unfold upd; split <;> rfl

/-- The bookkeeping update `upd m v` does not change the signal kind: `(upd m v).kind` is `m.kind`, for every memory `m` and view `v`. It only refreshes the route entry port `re` and clears the `moved` flag when `m.moved` holds. -/
theorem upd_kind (m : Mem) (v : View) : (upd m v).kind = m.kind := by
  unfold upd; split <;> rfl

/-- If `routeStep N m d` succeeds with port `p` and memory `m'`, then `m'` keeps `m`'s mode, excursion node `ox` and signal kind. Only the route position fields and the `moved` flag may change; if `routeStep N m d` is `none`, the hypothesis `h` cannot hold. -/
theorem routeStep_fields (N : ℕ) (m : Mem) (d : ℕ) (p : ℕ) (m' : Mem)
    (h : routeStep N m d = some (p, m')) :
    m'.mode = m.mode ∧ m'.ox = m.ox ∧ m'.kind = m.kind := by
  unfold routeStep at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- One transition from exploration, wait or done. -/
theorem tr_low (N : ℕ) (m0 : Mem) (v : View) (h : m0.mode < 2 ∨ 6 ≤ m0.mode) :
    ((tr N m0 v).1.ox = m0.ox ∧ (tr N m0 v).1.kind = m0.kind) ∧
    ((otherAt v).isSome = true → m0.mode < 2 → tr N m0 v = startObs (upd m0 v) v) ∧
    ((otherAt v).isSome = true → (tr N m0 v).2 = .stay ∨ (tr N m0 v).2 = .stop) ∧
    (6 ≤ m0.mode → (tr N m0 v).2 = .stop) ∧
    ((tr N m0 v).1.mode < 2 ∨ 6 ≤ (tr N m0 v).1.mode ∨
      ((otherAt v).isSome = true ∧ m0.mode < 2 ∧ tr N m0 v = startObs (upd m0 v) v)) := by
  have hm := upd_mode m0 v
  have hox := upd_ox m0 v
  have hki := upd_kind m0 v
  unfold tr
  generalize upd m0 v = m at hm hox hki ⊢
  try dsimp only
  split
  case h_1 =>
    by_cases ho : (otherAt v).isSome = true
    · rw [ite_eq_left ho]
      exact ⟨⟨hox, hki⟩, fun _ _ => rfl, fun _ => Or.inl rfl, fun h6 => by omega,
        Or.inr (Or.inr ⟨ho, by omega, rfl⟩)⟩
    · rw [ite_eq_right ho]
      split
      · rename_i p m' hr
        obtain ⟨h1, h2, h3⟩ := routeStep_fields N m v.deg p m' hr
        exact ⟨⟨h2.trans hox, h3.trans hki⟩, fun h => absurd h ho, fun h => absurd h ho,
          fun h6 => by omega, Or.inl (by show m'.mode < 2; omega)⟩
      · exact ⟨⟨hox, hki⟩, fun h => absurd h ho, fun h => absurd h ho,
          fun h6 => by omega, Or.inl (by show 1 < 2; omega)⟩
  case h_2 =>
    by_cases ho : (otherAt v).isSome = true
    · rw [ite_eq_left ho]
      exact ⟨⟨hox, hki⟩, fun _ _ => rfl, fun _ => Or.inl rfl, fun h6 => by omega,
        Or.inr (Or.inr ⟨ho, by omega, rfl⟩)⟩
    · rw [ite_eq_right ho]
      split
      · exact ⟨⟨hox, hki⟩, fun h => absurd h ho, fun h => absurd h ho,
          fun h6 => by omega, Or.inr (Or.inl (by show 6 ≤ 6; omega))⟩
      · exact ⟨⟨hox, hki⟩, fun h => absurd h ho, fun h => absurd h ho,
          fun h6 => by omega, Or.inl (by show m.mode < 2; omega)⟩
  case h_3 => exfalso; omega
  case h_4 => exfalso; omega
  case h_5 => exfalso; omega
  case h_6 => exfalso; omega
  case h_7 x h0 h1 _ _ _ _ =>
    have h6 : 6 ≤ m.mode := by
      rcases h with h | h
      · exfalso
        rcases (show m.mode = 0 ∨ m.mode = 1 by omega) with e | e
        · exact h0 e
        · exact h1 e
      · omega
    exact ⟨⟨hox, hki⟩, fun _ h' => by omega, fun _ => Or.inr rfl, fun _ => rfl,
      Or.inr (Or.inl h6)⟩

/-- At round `0`, agent `i` has the initial memory `Mem.init` in instance `w`: no view has been processed yet, so its mode is `0`, its excursion node is `none` and its kind is `.none`. -/
theorem memAt_zero (w : CFInstance) (i : Fin w.k) : memAt w 0 i = Mem.init :=
  memAt_of_le_wake w i 0 (Nat.zero_le _)

/-- At round `0`, agent `i` in instance `w` is `Low`: its memory is `Mem.init`, whose mode `0` satisfies the left disjunct `mode < 2` of `Low`. This needs no hypothesis on `w` or `i` beyond their types. -/
theorem low_zero (w : CFInstance) (i : Fin w.k) : Low w 0 i := by
  left; rw [memAt_zero]; decide

/-- An agent in exploration, wait or done that sees the other agent does not move. -/
theorem stays (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t : ℕ) (i j : Fin w.k)
    (hij : j ≠ i) (hl : Low w t i) (hn : Near w.g (st w t i).pos (st w t j).pos) :
    (st w (t + 1) i).pos = (st w t i).pos ∧ (st w (t + 1) i).entry = (st w t i).entry := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  by_cases ha : Active w t i
  · have ho := (otherAt_viewOf_isSome_iff w t i j hk hij).2 hn
    rw [st_succ_active w t i ha]
    rcases (tr_low w.bound (memAt w t i) (viewOf w t i) hl).2.2.1 ho with h | h <;>
      rw [h] <;> exact ⟨rfl, rfl⟩
  · rw [st_succ_idle w t i ha]; exact ⟨rfl, rfl⟩

/-- **The exploration era**: while both agents are in exploration, wait or done, they are on
distinct nodes. -/
theorem explore_distinct (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    ∀ t, (∀ t' < t, ∀ i, Low w t' i) → ∀ i j : Fin w.k, i ≠ j → (st w t i).pos ≠ (st w t j).pos
  | 0, _, i, j, hij => by
    rw [st_zero, st_zero]; exact fun h => hij (hw.2.2.1 h)
  | t + 1, hlow, i, j, hij => by
    have hp : w.g.PortsOk := hw.1
    have ih := explore_distinct w hw t (fun t' ht' => hlow t' (by omega)) i j hij
    by_cases hn : Near w.g (st w t i).pos (st w t j).pos
    · rw [(stays w hw t i j (Ne.symm hij) (hlow t (by omega) i) hn).1,
        (stays w hw t j i hij (hlow t (by omega) j) (near_symm w.g hp hn)).1]
      exact ih
    · exact ne_of_not_near w.g hp hn (pos_succ w t i) (pos_succ w t j)

/-- Exploration and wait never set the excursion node or the signal kind. -/
theorem ox_kind_low (w : CFInstance) :
    ∀ t, (∀ t' < t, ∀ i, Low w t' i) → ∀ i, (memAt w t i).ox = none ∧ (memAt w t i).kind = .none
  | 0, _, i => by rw [memAt_zero]; exact ⟨rfl, rfl⟩
  | t + 1, hlow, i => by
    have ih := ox_kind_low w t (fun t' ht' => hlow t' (by omega)) i
    by_cases ha : Active w t i
    · rw [memAt_succ_active w t i ha]
      obtain ⟨h1, h2⟩ := (tr_low w.bound (memAt w t i) (viewOf w t i) (hlow t (by omega) i)).1
      exact ⟨h1.trans ih.1, h2.trans ih.2⟩
    · rw [memAt_succ_idle w t i ha]; exact ih

/-- The view `viewOf w t' i` depends only on the positions of all agents and on the entry port of agent `i`. Hence, if `(st w t' j).pos = (st w t j).pos` for every agent `j`, and `(st w t' i).entry = (st w t i).entry`, then `viewOf w t' i = viewOf w t i`. -/
theorem viewOf_congr (w : CFInstance) (t t' : ℕ) (i : Fin w.k)
    (hpos : ∀ j, (st w t' j).pos = (st w t j).pos) (he : (st w t' i).entry = (st w t i).entry) :
    viewOf w t' i = viewOf w t i := by
  unfold viewOf
  have : (fun j => (st w t' j).pos) = fun j => (st w t j).pos := funext hpos
  rw [this, he]

open TwoRadius2Handshake in
/-- **The first approach**: at the first round `T0 + 1` with an agent in a mode of the handshake
or later, that agent has just started the observation, and the other has too, or is asleep, or
has stopped; the two nodes are distinct and within distance 2. -/
theorem first_approach (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T0 : ℕ)
    (hlow : ∀ t' < T0 + 1, ∀ i, Low w t' i) (A B : Fin w.k) (hAB : A ≠ B)
    (hA : ¬ Low w (T0 + 1) A) :
    (st w (T0 + 1) A).pos ≠ (st w (T0 + 1) B).pos ∧
      Near w.g (st w (T0 + 1) A).pos (st w (T0 + 1) B).pos ∧ ObsStart w (T0 + 1) A ∧
      (ObsStart w (T0 + 1) B ∨ (T0 + 1 ≤ w.wake B ∧ memAt w (T0 + 1) B = Mem.init) ∨
        (st w (T0 + 1) B).stopped = true) := by
  have hp : w.g.PortsOk := hw.1
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hBA : B ≠ A := Ne.symm hAB
  have hlA := hlow T0 (by omega) A
  have hlB := hlow T0 (by omega) B
  have hokA := ox_kind_low w T0 (fun t' ht' => hlow t' (by omega)) A
  have hokB := ox_kind_low w T0 (fun t' ht' => hlow t' (by omega)) B
  -- A acted in round `T0` and saw `B`
  have haA : Active w T0 A := by
    by_contra ha; apply hA; unfold Low; rw [memAt_succ_idle w T0 A ha]; exact hlA
  have htrA := tr_low w.bound (memAt w T0 A) (viewOf w T0 A) hlA
  obtain ⟨hoA, -, hsA⟩ : (otherAt (viewOf w T0 A)).isSome = true ∧ (memAt w T0 A).mode < 2 ∧
      tr w.bound (memAt w T0 A) (viewOf w T0 A) =
        startObs (upd (memAt w T0 A) (viewOf w T0 A)) (viewOf w T0 A) := by
    rcases htrA.2.2.2.2 with h | h | h
    · exact absurd (by unfold Low; rw [memAt_succ_active w T0 A haA]; exact Or.inl h) hA
    · exact absurd (by unfold Low; rw [memAt_succ_active w T0 A haA]; exact Or.inr h) hA
    · exact h
  have hn : Near w.g (st w T0 A).pos (st w T0 B).pos :=
    (otherAt_viewOf_isSome_iff w T0 A B hk hBA).1 hoA
  have hsyA := stays w hw T0 A B hBA hlA hn
  have hsyB := stays w hw T0 B A hAB hlB (near_symm w.g hp hn)
  have hpos : ∀ j, (st w (T0 + 1) j).pos = (st w T0 j).pos := by
    intro j
    by_cases hj : j = A
    · subst hj; exact hsyA.1
    · rw [other_eq w hk hBA hj]; exact hsyB.1
  have hobs : ∀ i, Active w T0 i → (memAt w T0 i).mode < 2 →
      (st w (T0 + 1) i).entry = (st w T0 i).entry → (memAt w T0 i).ox = none →
      (memAt w T0 i).kind = .none →
      tr w.bound (memAt w T0 i) (viewOf w T0 i) =
        startObs (upd (memAt w T0 i) (viewOf w T0 i)) (viewOf w T0 i) → ObsStart w (T0 + 1) i := by
    intro i ha _ he hox hki hs
    have hv := viewOf_congr w T0 (T0 + 1) i hpos he
    unfold ObsStart
    rw [hv, memAt_succ_active w T0 i ha, hs]
    exact ⟨rfl, rfl, rfl, rfl, rfl, (upd_ox _ _).trans hox, (upd_kind _ _).trans hki⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact explore_distinct w hw (T0 + 1) hlow A B hAB
  · rw [hpos A, hpos B]; exact hn
  · rcases hlA with hl | hl
    · exact hobs A haA hl hsyA.2 hokA.1 hokA.2 hsA
    · rcases htrA.2.2.2.2 with h | h | h
      · exact absurd (by unfold Low; rw [memAt_succ_active w T0 A haA]; exact Or.inl h) hA
      · exact absurd (by unfold Low; rw [memAt_succ_active w T0 A haA]; exact Or.inr h) hA
      · omega
  · by_cases haB : Active w T0 B
    · have htrB := tr_low w.bound (memAt w T0 B) (viewOf w T0 B) hlB
      have hoB : (otherAt (viewOf w T0 B)).isSome = true :=
        (otherAt_viewOf_isSome_iff w T0 B A hk hAB).2 (near_symm w.g hp hn)
      rcases hlB with hl | hl
      · exact Or.inl (hobs B haB hl hsyB.2 hokB.1 hokB.2 (htrB.2.1 hoB hl))
      · right; right
        rw [st_succ_active w T0 B haB, htrB.2.2.2.1 hl]; rfl
    · unfold Active at haB
      by_cases hwk : w.wake B ≤ T0
      · right; right
        have hs : (st w T0 B).stopped = true := by simpa [hwk] using haB
        rw [st_succ_idle w T0 B (fun h => by unfold Active at h; simp [hs] at h)]; exact hs
      · right; left
        exact ⟨by omega, memAt_of_le_wake w B (T0 + 1) (by omega)⟩

/-- **No collision before the synchronised phase**: at the start of a round `t` such that no
earlier round is a `JointStart`, the two agents are on distinct nodes. -/
theorem r2_noCollision_preJoint (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t : ℕ)
    (ht : ∀ t' < t, ¬ JointStart w t') :
    ∀ i j : Fin w.k, i ≠ j → (st w t i).pos ≠ (st w t j).pos := by
  classical
  have hk : w.k = 2 := hw.2.2.2.1.1
  by_cases hall : ∀ t' < t, ∀ i, Low w t' i
  · exact explore_distinct w hw t hall
  · push Not at hall
    obtain ⟨s, hst, i0, hi0⟩ := hall
    have hE : ∃ s, ∃ i, ¬ Low w s i := ⟨s, i0, hi0⟩
    have key : ∀ T, (∃ i, ¬ Low w T i) → (∀ t' < T, ∀ i, Low w t' i) → T ≤ t →
        ∀ i j : Fin w.k, i ≠ j → (st w t i).pos ≠ (st w t j).pos := by
      intro T hT hmin hTt
      obtain ⟨A, hA⟩ := hT
      obtain ⟨T0, rfl⟩ : ∃ T0, T = T0 + 1 := by
        rcases T with _ | T0
        · exact absurd (low_zero w A) hA
        · exact ⟨T0, rfl⟩
      have hA2 : A.val < 2 := hk ▸ A.2
      obtain ⟨B, hAB⟩ : ∃ B : Fin w.k, A ≠ B :=
        ⟨⟨1 - A.val, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      obtain ⟨h1, h2, h3, h4⟩ := first_approach w hw T0 hmin A B hAB hA
      exact TwoRadius2Handshake.r2_handshake_safe w hw (T0 + 1) A B hAB h1 h2 h3 h4 t hTt ht
    refine key (Nat.find hE) (Nat.find_spec hE) (fun t' ht' i => ?_) ?_
    · have h := Nat.find_min hE ht'
      push Not at h
      exact h i
    · have := Nat.find_min' hE ⟨i0, hi0⟩
      omega

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint
