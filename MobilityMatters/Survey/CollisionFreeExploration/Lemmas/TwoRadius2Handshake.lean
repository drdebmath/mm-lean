module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2SafeSet
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Frozen
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Depart

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake is safe (hub task 542)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 542). From the first approach of the run of `TwoRadius2Algo.r2Algo` (agent `A` starts the
observation, mode 2; the other agent `B` starts it in the same round, or is asleep on its start
node, or has stopped) until the first round in which both agents start the synchronised phase
(`TwoRadius2Run.JointStart`), the agents are on distinct nodes: observe, signal and settle
(modes 2, 3, 4), with adversarial wake-up.

| source | Lean name | status |
|---|---|---|
| the start of the observation (`TwoRadius2Algo.startObs`) | `ObsStart` | DEFINED |
| [Papin2026Deterministic] §4 synchronisation, own handshake of `TwoRadius2Algo` (safe ports, Def. 4.1) | `r2_handshake_safe` | PROVED (via subtasks 563, 564 of hub task 553, both sorry-free) |
| one round of the settling; from `TwoRadius2Depart.Settled` to `JointStart` two rounds later | `settle_step`, `settled_tail` | PROVED |

Proof (hub task 553): if `B` has stopped it stays on its node and `TwoRadius2Frozen.frozen_cycle`
(subtask 563) keeps `A` on its base or a safe node, never on `B`'s node. If `B` is asleep, the same
holds until its wake-up round `s`; there `B` sees `A` (a safe node is within distance 2 of the other
base) and starts its observation, so `TwoRadius2Depart.handshake_settles` (subtask 564) applies with
`TB = s + 1`, `r0 = s`; if both start together it applies with `TB = r0 = T`. It gives distinct
nodes, or a `Settled` round `s' ≤ t`, after which both agents stay on their (distinct) bases and
round `s' + 2` is a `JointStart`, so `t ≤ s' + 2` by the hypothesis on `t`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Handshake

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- Agent `i` is at the **start of its observation** at round `t`: the memory `startObs` leaves
(mode 2, counter 1, the first observation recorded), with no excursion node and no signal kind
recorded (exploration and wait never set them). -/
def ObsStart (w : CFInstance) (t : ℕ) (i : Fin w.k) : Prop :=
  (memAt w t i).mode = 2 ∧ (memAt w t i).cnt = 1 ∧
    (memAt w t i).seen = [otherAt (viewOf w t i)] ∧ (memAt w t i).last = otherAt (viewOf w t i) ∧
    (memAt w t i).moved = false ∧ (memAt w t i).ox = none ∧ (memAt w t i).kind = .none

/-- One round of the settling with counter below `3`, at the base: stay, count. -/
theorem settle_step (w : CFInstance) (r : ℕ) (i : Fin w.k) (ha : Active w r i)
    (hm : (memAt w r i).mode = 4) (hc : (memAt w r i).cnt < 3)
    (haw : (memAt w r i).away = false) :
    Active w (r + 1) i ∧ (memAt w (r + 1) i).mode = 4 ∧
      (memAt w (r + 1) i).cnt = (memAt w r i).cnt + 1 ∧ (memAt w (r + 1) i).away = false ∧
      (st w (r + 1) i).pos = (st w r i).pos := by
  have hu : ∀ (m : Mem) (v : View), (upd m v).mode = m.mode ∧ (upd m v).cnt = m.cnt ∧
      (upd m v).away = m.away := by
    intro m v; unfold upd; split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hu (memAt w r i) (viewOf w r i)
  have htr : tr w.bound (memAt w r i) (viewOf w r i) =
      ({ upd (memAt w r i) (viewOf w r i) with cnt := (memAt w r i).cnt + 1 }, .stay) := by
    unfold tr
    generalize upd (memAt w r i) (viewOf w r i) = m at h1 h2 h3 ⊢
    rw [hm] at h1
    simp only [h1, settleStep]
    split_ifs with c1 c2
    · omega
    · simp [h3, haw] at c2
    · rw [h2]
  have hact : Active w (r + 1) i := by
    refine ⟨by have := ha.1; omega, ?_⟩
    rw [st_succ_active w r i ha, htr]; rfl
  rw [memAt_succ_active w r i ha, pos_succ_active w r i ha, htr]
  exact ⟨hact, h1.trans hm, rfl, h3.trans haw, rfl⟩

open TwoRadius2Depart in
/-- From `Settled` at round `s`: both agents stay on their bases two more rounds and round
`s + 2` is a `JointStart`. -/
theorem settled_tail (w : CFInstance) (hk : w.k = 2) (s : ℕ) (A B : Fin w.k) (hAB : A ≠ B)
    (u v : Fin w.g.n) (h : Settled w s A B u v) :
    (∀ r, s ≤ r → r ≤ s + 2 → (st w r A).pos = u ∧ (st w r B).pos = v) ∧ JointStart w (s + 2) := by
  obtain ⟨haA, haB, hmA, hcA, hwA, hmB, hcB, hwB, hpA, hpB⟩ := h
  obtain ⟨a1, m1, c1, w1, p1⟩ := settle_step w s A haA hmA (by omega) hwA
  obtain ⟨a2, m2, c2, -, p2⟩ := settle_step w (s + 1) A a1 m1 (by omega) w1
  obtain ⟨b1, n1, d1, x1, q1⟩ := settle_step w s B haB hmB (by omega) hwB
  obtain ⟨b2, n2, d2, -, q2⟩ := settle_step w (s + 1) B b1 n1 (by omega) x1
  refine ⟨fun r h1 h2 => ?_, fun i => ?_⟩
  · rcases (show r = s ∨ r = s + 1 ∨ r = s + 2 by omega) with rfl | rfl | rfl
    · exact ⟨hpA, hpB⟩
    · exact ⟨p1.trans hpA, q1.trans hpB⟩
    · exact ⟨p2.trans (p1.trans hpA), q2.trans (q1.trans hpB)⟩
  · by_cases hiA : i = A
    · rw [hiA]; exact ⟨a2, m2, show (memAt w (s + 1 + 1) A).cnt = 3 by rw [c2, c1, hcA]⟩
    · rw [other_eq w hk (Ne.symm hAB) hiA]; exact ⟨b2, n2, show (memAt w (s + 1 + 1) B).cnt = 3 by rw [d2, d1, hcB]⟩

/-- **The handshake is safe**: from the first approach (round `T`: agent `A` has just started the
observation; `B` too, or `B` is asleep on its node, or has stopped; the two nodes are distinct
and within distance 2) the agents are on distinct nodes at every round `t ≥ T` before which no
round is a `JointStart`. -/
theorem r2_handshake_safe (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T : ℕ)
    (A B : Fin w.k) (hAB : A ≠ B) (hd : (st w T A).pos ≠ (st w T B).pos)
    (hnear : Near w.g (st w T A).pos (st w T B).pos) (hA : ObsStart w T A)
    (hB : ObsStart w T B ∨ (T ≤ w.wake B ∧ memAt w T B = Mem.init) ∨ (st w T B).stopped = true)
    (t : ℕ) (hTt : T ≤ t) (hJ : ∀ t' < t, ¬ JointStart w t') :
    ∀ i j : Fin w.k, i ≠ j → (st w t i).pos ≠ (st w t j).pos := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hBA : B ≠ A := Ne.symm hAB
  suffices key : (st w t A).pos ≠ (st w t B).pos by
    intro i j hij
    by_cases hiA : i = A
    · subst hiA
      rw [other_eq w hk hBA (Ne.symm hij)]; exact key
    · have hiB : i = B := other_eq w hk hBA hiA
      have hjA : j = A := by
        by_contra hjA; exact hij (hiB.trans (other_eq w hk hBA hjA).symm)
      subst hiB hjA; exact fun h => key h.symm
  -- `A` against a frozen `B`: on its base or on a safe node
  have frozen : ∀ t', (∀ r, T ≤ r → r ≤ t' → (st w r B).pos = (st w T B).pos) →
      ∀ r, T ≤ r → r ≤ t' + 1 →
        (st w r A).pos ≠ (st w T B).pos ∧ Near w.g (st w r A).pos (st w T B).pos := by
    intro t' hQ r h1 h2
    rcases TwoRadius2Frozen.frozen_cycle w hw T A B hAB hd hnear hA t' hQ with
      ⟨-, hr⟩ | ⟨p, -, hs, hr⟩
    · rw [hr r h1 h2]; exact ⟨hd, hnear⟩
    · rw [hr r h1 h2]
      split
      · exact ⟨hs.2.1, hs.2.2.1⟩
      · exact ⟨hd, hnear⟩
  -- after `Settled`
  have tail : ∀ s, T < s → s ≤ t →
      TwoRadius2Depart.Settled w s A B (st w T A).pos (st w T B).pos →
        (st w t A).pos ≠ (st w t B).pos := by
    intro s _ hst hs
    obtain ⟨h1, h2⟩ := settled_tail w hk s A B hAB _ _ hs
    by_cases hts : t ≤ s + 2
    · rw [(h1 t hst hts).1, (h1 t hst hts).2]; exact hd
    · exact absurd h2 (hJ (s + 2) (by omega))
  rcases hB with hB | ⟨hwk, hinit⟩ | hB
  · rcases TwoRadius2Depart.handshake_settles w hw T T T A B hAB hd hnear hA (Or.inl ⟨rfl, rfl⟩)
        (fun r h1 h2 => by rw [show r = T by omega]) hB t hTt with h | ⟨s, h1, h2, h3⟩
    · exact h
    · exact tail s h1 h2 h3
  · -- `B` asleep until its wake-up round
    have hpos : ∀ r, r ≤ w.wake B → (st w r B).pos = (st w T B).pos := by
      intro r hr
      rw [st_of_le_wake w B r hr, st_of_le_wake w B T hwk]
    by_cases ht : t ≤ w.wake B
    · have := frozen t (fun r _ h2 => hpos r (by omega)) t hTt (by omega)
      rw [hpos t ht]; exact this.1
    · set s := w.wake B with hs
      have haB : Active w s B := ⟨le_rfl, by rw [st_of_le_wake w B s le_rfl]⟩
      have hnS : Near w.g (st w s B).pos (st w s A).pos := by
        rw [hpos s le_rfl]
        exact near_symm w.g hp (frozen s (fun r _ h2 => hpos r h2) s hwk (by omega)).2
      have ho : (otherAt (viewOf w s B)).isSome = true :=
        (otherAt_viewOf_isSome_iff w s B A hk hAB).2 hnS
      have htr : tr w.bound (memAt w s B) (viewOf w s B) = startObs Mem.init (viewOf w s B) := by
        rw [memAt_of_le_wake w B s le_rfl]
        simp only [tr, upd, Mem.init, ho]
        rfl
      have hm1 : memAt w (s + 1) B = (startObs Mem.init (viewOf w s B)).1 := by
        rw [memAt_succ_active w s B haB, htr]
      have hp1 : (st w (s + 1) B).pos = (st w s B).pos := by
        rw [pos_succ_active w s B haB, htr]; rfl
      rcases TwoRadius2Depart.handshake_settles w hw T (s + 1) s A B hAB hd hnear hA
          (Or.inr ⟨hwk, rfl⟩)
          (fun r _ h2 => by
            rcases (show r ≤ s ∨ r = s + 1 by omega) with h | rfl
            · exact hpos r h
            · rw [hp1]; exact hpos s le_rfl)
          (by rw [hm1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) t hTt with
        h | ⟨s', h1, h2, h3⟩
      · exact h
      · exact tail s' h1 h2 h3
  · -- `B` has stopped: it stays on its node
    have hpos : ∀ r, T ≤ r → (st w r B).pos = (st w T B).pos ∧ (st w r B).stopped = true := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact ⟨rfl, hB⟩
      | succ r _ ih =>
        rw [st_succ_idle w r B (fun ha => by simp [Active, ih.2] at ha)]; exact ih
    have := frozen t (fun r h1 _ => (hpos r h1).1) t hTt (by omega)
    rw [(hpos t hTt).1]; exact this.1


end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Handshake
