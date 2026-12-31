module

public import MobilityMatters.Survey.PatternSequences.Lights.Central
public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricPlans
public import MobilityMatters.Survey.PatternSequences.Lights.ConeSegments

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S6: central and non-central patterns in one sequence

Hub task #6869.  **Theorem 17 of [Das2020Luminous] (p. 90595) for `q(start) > 1` and mixed
sequences**, and more generally whenever every pattern has fewer points than there are robots
(`SpareTarget`).  The source is one paragraph of section VI (p. 90596), without a proof: the extra
classes become BLACK and wait at the centre `c`; "if the next pattern to be formed is central, the
BLACK will occupy `c`; otherwise, after all other classes have occupied their final destinations"
they "choose as destination one of the points of any other class", and "once the pattern has been
formed they will move back to the center".  The instances are those of the ruling on #6844: `Feasible`
has the printed condition (3) and (3') (`size(S_i) < n` for mixed sequences).

The results are proved **from `Ranks`** (proved in `ClassRank.lean`, not imported here because of the
import closure).  They do not use the phase statements `Phases` of #6884: the phases are proved here,
with `arrive_all` of `Turns.lean`.  No survey row is proved here.

## The rule (`MAns`, `mprog`)

It follows design B of #6867 (frame class, leaders, groups, plan) with one BLACK class, and not the
printed Algorithms 1 to 10.  A round for pattern `i`, with the plan of the core `S_i⁻`:
1. the leaders stand at the level of `i` and the frame class shows `form`: the leaders cross, the
   groups go to their places, and BLACK goes to the centre (`phase_form`);
2. when all are there, the frame class shows `done` (`phase_done`), and the leaders go down to their
   places (`phase_down`);
3. if `i` is not central, each BLACK robot goes from the centre to a point of the frame class
   (`phase_out`).  These points are occupied, so joining them adds no point.  Pattern `i` is formed;
4. the leaders turn and go up to the next level (`phase_up`), but only when BLACK is where pattern `i`
   needs it; then the frame class shows `form` (`phase_next`).

*The bit of the leaders.*  A central and a non-central pattern can have the same core and the same
number among the patterns similar to them.  During step 2 BLACK is at the centre in both cases.  So the
leaders show in their colour whether the pattern is central (`up b`, `down b`).  With `2 μ(S)` colours
`done` instead, the colour bound would be lost.

*Two classes* (`α(start) = 2`).  Then there is a frame class and BLACK, but no class for the leaders.
All cores are regular `q`-gons, so central and non-central patterns alternate (`alternate`), and two
frame colours are enough (`two_home`, `two_turn`, `two_out`).

*Extra classes* join the leaders if there are more classes than colours.

## Stale looks and the way back

* BLACK goes back only while the whole frame class shows `form`, and no other phase of the rule reads
  that as a pattern: the frame class shows `done` again only when BLACK, leaders and groups have
  arrived.  The points on the way back are not a pattern that a robot could react to, since patterns
  are recognised by colours and coordinates of the leaders and groups, never by the set of points.
* A BLACK robot at the centre has no sector, so it may choose any point of the frame class (a set of
  answers); once it has left the centre, only the point on its ray is left.  The destination is not
  fixed in advance, so `arrive_all` does not apply; `scatter` is the lemma for this case.
* In all other phases the destinations are fixed and `arrive_all` covers stale decisions.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| the rule, in place of the paragraph of p. 90596 and Algorithms 1 to 10 | `MAns`, `mprog` | DEFINED |
| the rule commutes with direct similarities (chirality only) | `MAns.mv` | PROVED |
| robots do not see multiplicity, p. 90580, footnote 1 | `mprog_readsPairs` | PROVED |
| the palette has `g + μ + 10` colours, `off` counted | `mprog_c` | PROVED |
| set-up, in place of Lemma 3 | `phase_paint`, `crew_exists` | PROVED (from `Ranks`) |
| "if the next pattern to be formed is central, the BLACK will occupy `c`", p. 90596 | `phase_form` | PROVED |
| "each of them will choose as destination one of the points of any other class", p. 90596 | `phase_out`, `scatter` | PROVED |
| "they will move back to the center", p. 90596 | `phase_form`, `two_home` | PROVED |
| plans, with one number for each pattern among the similar ones | `exists_fits` | PROVED |
| the robots show the pattern | `shows` | PROVED |
| one instance is solved | `solves` | PROVED (from `Ranks`) |
| Theorem 17, p. 90595, `q(start) > 1`, every `size(S_i) < n` | `SpareTarget`; `spareTarget_of` | PROVED (from `Ranks`) |
| Theorem 17, p. 90595, `q(start) > 1`, mixed sequences | `MixedTarget`; `mixedTarget_of` | PROVED (from `Ranks`) |
| at most `max α(start) α(S) + μ(S) + 8` colours, cf. eq. (1) | `SpareColours`, `MixedColours`; `spareColours_of`, `mixedColours_of` | PROVED (from `Ranks`) |
| reduction to `α(S)` classes as a separate first phase, p. 90596 | — | NOT FORMALISED (one BLACK class; the other extra classes are groups or leaders) |
| the paragraph of p. 90596 with the printed Algorithms 1 to 10 | — | NOT FORMALISED (gaps of Algorithms 3 to 9: `SymmetricDesign.lean`) |
| Theorem 17 for all of `F(start)` | — | NOT STATED here (#6870) |

`SpareTarget` also covers central sequences, and non-central ones with a class to spare, without the
hypothesis `Phases` of `SymmetricDesign.lean` and `Central.lean`.  Not covered: a non-central sequence
with a pattern of `n` points.

## Simulation (no part of the proof)

Look, Compute and Move as separate events, moves stopped anywhere after `δ`; robots in turn, at
random, and with one slow robot; `q = 2, 3`; six instances, two of them with two classes.  144 runs, no
failure.  Rules changed on purpose fail: without the bit of the leaders 36 of 72 runs, if the leaders do
not wait until BLACK has joined 43 of 72, if the frame class does not wait for BLACK at the centre 26 of
72.  *Limit:* one plan for each instance.

Import closure: 63 library files, over the budget of 60 (`Central.lean` alone has 60; from it come the sectors of the start,
the cores of central patterns and `mem_ofPairs`).  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Mixed

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps
open MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign (rel Cone Plan rank rank_dirSim
  Ranks PlansExist plansExist rel_centroid_dirSim dirSim_injective Loc framePts Seen framePts_mv)
open MobilityMatters.Survey.PatternSequences.Lights.ConeSegments
open MobilityMatters.Survey.PatternSequences.Lights.Turns (Null Harmless arrived arrived_of_mem
  arrived_of_notMem harmless_step nonRigid_self arrive_all segment_split At)

noncomputable section

open Classical

variable {g μ m n q : ℕ}

/-! ### Robots that leave the centre for different points -/

section Scatter
variable {c : ℕ} {R : Rule c}

/-- `y` is the own point, or on the way from there to a point of `K` on the ray of the robot. -/
def Toward (c0 : P) (K : Set P) (x y : P) : Prop :=
  y = x ∨ ∃ k ∈ K, x ∈ segment ℝ c0 k ∧ y ∈ segment ℝ x k

/-- What the robot holds from an old *Look* keeps its colour and leads towards a point of `K`. -/
def Bound (c0 : P) (K : Set P) (s : GS n c) (i : Fin n) : Prop :=
  (∀ cf l y, s.ph i = .looked cf l y → l = s.lt i ∧ Toward c0 K (s.pos i) y) ∧
    ∀ y, s.ph i = .moving y → Toward c0 K (s.pos i) y

theorem ray_trans {c0 x y k : P} (h1 : x ∈ segment ℝ c0 k) (h2 : y ∈ segment ℝ x k) :
    y ∈ segment ℝ c0 k :=
  (convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h2

theorem Toward.on {c0 : P} {K : Set P} {x y : P} (h : Toward c0 K x y)
    (hx : ∃ k ∈ K, x ∈ segment ℝ c0 k) : ∃ k ∈ K, y ∈ segment ℝ c0 k := by
  rcases h with rfl | ⟨k, hk, h1, h2⟩
  · exact hx
  · exact ⟨k, hk, ray_trans h1 h2⟩

theorem Toward.dist {c0 : P} {K : Set P} {x y : P} (h : Toward c0 K x y) :
    dist c0 y = dist c0 x + dist x y := by
  rcases h with rfl | ⟨k, -, h1, h2⟩
  · simp
  · exact (dist_add_dist_of_mem_segment (segment_split' h1 h2)).symm
where
  segment_split' {x y k : P} (h1 : x ∈ segment ℝ c0 k) (h2 : y ∈ segment ℝ x k) :
      x ∈ segment ℝ c0 y := by
    simp only [mem_segment_iff_wbtw] at *
    exact h1.trans_right_left h2

theorem bound_step {a b : GS n c} (h : Step R a b) {i : Fin n} {c0 : P} {K : Set P}
    (hi : Bound c0 K a i)
    (hn : a.ph i = .idle → ∀ o ∈ R (obs (cur a)) (a.pos i) (a.lt i),
      o.1 = a.lt i ∧ Toward c0 K (a.pos i) o.2) :
    Bound c0 K b i ∧ b.lt i = a.lt i ∧ Toward c0 K (a.pos i) (b.pos i) := by
  cases hp : a.ph i with
  | idle =>
    obtain ⟨h1, h2, h3⟩ := h.of_idle hp
    refine ⟨?_, h2, .inl h1⟩
    rcases h3 with h3 | ⟨l, y, h3, D, hD, hm⟩
    · constructor <;> intros <;> simp_all
    · have hm : NonRigidMove 1 (a.pos i) D y := hm
      obtain ⟨e1, e2⟩ := hn hp _ hD
      have e1 : l = a.lt i := e1
      have e2 : Toward c0 K (a.pos i) D := e2
      refine ⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩ <;> rw [h3] at h' <;> cases h'
      rw [h1, h2]
      refine ⟨e1, ?_⟩
      rcases e2 with rfl | ⟨k, hk, k1, k2⟩
      · exact .inl (nonRigid_self hm)
      · exact .inr ⟨k, hk, k1, (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) k2 hm.1⟩
  | looked cf l y =>
    obtain ⟨e1, e2⟩ := hi.1 _ _ _ hp
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.of_looked hp
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h2, .inl h1⟩ <;> rw [h3] at h' <;>
        cases h'
      rw [h1, h2]; exact ⟨e1, e2⟩
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h2.trans e1, .inl h1⟩ <;>
        rw [h3] at h' <;> cases h'
      rw [h1]; exact e2
  | moving y =>
    have e := hi.2 _ hp
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.of_moving hp
    · rcases e with e | ⟨k, hk, k1, k2⟩
      · rw [e, segment_same] at h3
        have h3 : b.pos i = a.pos i := h3
        refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h1, .inl h3⟩ <;> rw [h2] at h' <;>
          cases h'
        exact .inl (e.trans h3.symm)
      · obtain ⟨j1, j2⟩ := segment_split h3 k2
        refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h1, .inr ⟨k, hk, k1, j1⟩⟩ <;>
          rw [h2] at h' <;> cases h'
        exact .inr ⟨k, hk, ray_trans k1 j1, j2⟩
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h1, by rw [h3]; exact e⟩ <;>
        rw [h2] at h' <;> cases h'

/-- **Robots leave the centre for different points.**  Every robot of `A` is on a segment from `c0`
to a point of `K`.  As long as some robot of `A` is not in `K`, the robots outside `A` have nothing to
do, and every answer of a robot of `A` keeps its colour and leads to a point of `K` on its ray; at
`c0` this can be any point of `K`, so the destination is not fixed in advance and `arrive_all` does
not apply.  Then all robots of `A` arrive in `K`, in every fair run, and no old decision is pending. -/
theorem scatter {h : ℕ → GS n c} (hg : Run R h) (hf : Fair h) {t : ℕ} {C : Snap n c}
    (hC : At h t C) (A : Set (Fin n)) (c0 : P) (K : Set P) (hKf : ∃ M : ℝ, ∀ k ∈ K, dist c0 k ≤ M)
    (hK : ∀ k ∈ K, ∀ k' ∈ K, k ∈ segment ℝ c0 k' → k = k')
    (h0 : ∀ i ∈ A, ∃ k ∈ K, (C i).1 ∈ segment ℝ c0 k)
    (H : ∀ C' : Snap n c, (∀ i ∉ A, C' i = C i) →
      (∀ i ∈ A, (C' i).2 = (C i).2 ∧ ∃ k ∈ K, (C' i).1 ∈ segment ℝ c0 k) →
      (¬ ∀ i ∈ A, (C' i).1 ∈ K) → (∀ j ∉ A, Null R C' j) ∧
        ∀ i ∈ A, ∀ o ∈ R (obs C') (C' i).1 (C' i).2,
          o.1 = (C' i).2 ∧ o.2 ∈ K ∧ (C' i).1 ∈ segment ℝ c0 o.2) :
    ∃ t' ≥ t, ∃ C', At h t' C' ∧ (∀ i ∉ A, C' i = C i) ∧
      ∀ i ∈ A, (C' i).2 = (C i).2 ∧ (C' i).1 ∈ K := by
  obtain ⟨hq, hC⟩ := hC
  obtain ⟨M, hM⟩ := hKf
  let I : ℕ → Prop := fun s => (∀ i ∉ A, cur (h s) i = C i) ∧
    (∀ i ∈ A, (cur (h s) i).2 = (C i).2 ∧ ∃ k ∈ K, (cur (h s) i).1 ∈ segment ℝ c0 k) ∧
    (∀ j ∉ A, Harmless (h s) j) ∧ ∀ i ∈ A, Bound c0 K (h s) i
  let Dn : ℕ → Prop := fun s => ∀ i ∈ A, (cur (h s) i).1 ∈ K
  have hI0 : I t := by
    refine ⟨fun i _ => by rw [hC], fun i hi => by rw [hC]; exact ⟨rfl, h0 i hi⟩, fun j _ => hq j,
      fun i _ => ⟨fun _ _ _ e => ?_, fun _ e => .inl ((hq i).2 _ e)⟩⟩
    exact ⟨((hq i).1 _ _ _ e).1, .inl ((hq i).1 _ _ _ e).2⟩
  have hs : ∀ s, I s → ¬ Dn s → I (s + 1) ∧ ∀ i ∈ A, Toward c0 K ((h s).pos i) ((h (s + 1)).pos i) := by
    rintro s ⟨b1, b2, b3, b4⟩ hne
    obtain ⟨n1, n2⟩ := H _ b1 b2 hne
    have k1 := fun j (hj : j ∉ A) => harmless_step (hg s) (b3 j hj) fun _ => .inl (n1 j hj)
    have k2 := fun i (hi : i ∈ A) => bound_step (hg s) (b4 i hi) fun _ o ho => by
      obtain ⟨e1, e2, e3⟩ := n2 i hi o ho
      exact ⟨e1, .inr ⟨o.2, e2, e3, right_mem_segment ℝ _ _⟩⟩
    refine ⟨⟨fun j hj => ?_, fun i hi => ⟨?_, ?_⟩, fun j hj => (k1 j hj).1,
      fun i hi => (k2 i hi).1⟩, fun i hi => (k2 i hi).2.2⟩
    · exact (Prod.ext (k1 j hj).2.1 (k1 j hj).2.2 : cur (h (s + 1)) j = cur (h s) j).trans (b1 j hj)
    · exact (k2 i hi).2.1.trans (b2 i hi).1
    · exact (k2 i hi).2.2.on (b2 i hi).2
  have fix : ∀ {x y : P}, x ∈ K → Toward c0 K x y → y = x := by
    rintro x y hx (e | ⟨k, hk, h1, h2⟩)
    · exact e
    · rw [← hK x hx k hk h1, segment_same] at h2; exact h2
  have hex : ∃ s, t ≤ s ∧ Dn s := by
    by_contra hcon
    have hne : ∀ s ≥ t, ¬ Dn s := fun s h h' => hcon ⟨s, h, h'⟩
    have hI : ∀ s ≥ t, I s := fun s h => by
      induction s, h using Nat.le_induction with
      | base => exact hI0
      | succ s h ih => exact (hs s ih (hne s h)).1
    have each : ∀ i, ∃ s ≥ t, ∀ u ≥ s, i ∈ A → (h u).pos i ∈ K := by
      intro i
      by_cases hi : i ∈ A
      swap
      · exact ⟨t, le_rfl, fun _ _ h => absurd h hi⟩
      have mv := fun s (h : s ≥ t) => (hs s (hI s h) (hne s h)).2 i hi
      have dst : ∀ s ≥ t, ∀ u ≥ s, dist c0 ((h s).pos i) ≤ dist c0 ((h u).pos i) :=
        fun s h' u hu => by
          induction u, hu using Nat.le_induction with
          | base => exact le_rfl
          | succ u hu ih =>
            have := (mv u (h'.le.trans hu)).dist
            have := dist_nonneg (x := (h u).pos i) (y := (h (u + 1)).pos i)
            linarith
      have top : ∀ s ≥ t, dist c0 ((h s).pos i) ≤ M := fun s h' => by
        obtain ⟨k, hk, hx⟩ := ((hI s h').2.1 i hi).2
        have := dist_add_dist_of_mem_segment hx
        have := hM k hk
        have := dist_nonneg (x := (h s).pos i) (y := k)
        have : dist c0 ((h s).pos i) + dist ((h s).pos i) k = dist c0 k := by assumption
        linarith
      have key : ∀ N : ℕ, ∀ s ≥ t, M - dist c0 ((h s).pos i) ≤ N → ∃ u ≥ s, (h u).pos i ∈ K := by
        intro N
        induction N with
        | zero =>
          intro s h' hd
          obtain ⟨u, hu⟩ := hg.fair_iff_epoch.1 hf s
          obtain ⟨a, b, d, l', y, h1, -, cy⟩ := hu.cycle hg i
          obtain ⟨D', hD, hm⟩ := cy.outcome
          have h2 : a ≥ t := h'.le.trans h1
          obtain ⟨-, e2, e3⟩ := (H _ (hI a h2).1 (hI a h2).2.1 (hne a h2)).2 i hi _ hD
          have hab := cy.look_lt
          have hbd := cy.compute_lt
          have e4 : (h (d + 1)).pos i = y := cy.done.2.1
          rcases hm.2 with e | e
          · exact ⟨d + 1, by omega, by rw [e4]; rw [show y = D' from e]; exact e2⟩
          · have e5 : Toward c0 K ((h a).pos i) y := .inr ⟨D', e2, e3, hm.1⟩
            have a1 := e5.dist
            have a2 := top (d + 1) (by omega)
            have a3 := dst s h' a h1
            rw [e4] at a2
            push_cast at hd
            linarith
        | succ N ih =>
          intro s h' hd
          obtain ⟨u, hu⟩ := hg.fair_iff_epoch.1 hf s
          obtain ⟨a, b, d, l', y, h1, -, cy⟩ := hu.cycle hg i
          obtain ⟨D', hD, hm⟩ := cy.outcome
          have h2 : a ≥ t := h'.le.trans h1
          obtain ⟨-, e2, e3⟩ := (H _ (hI a h2).1 (hI a h2).2.1 (hne a h2)).2 i hi _ hD
          have hab := cy.look_lt
          have hbd := cy.compute_lt
          have e4 : (h (d + 1)).pos i = y := cy.done.2.1
          rcases hm.2 with e | e
          · exact ⟨d + 1, by omega, by rw [e4]; rw [show y = D' from e]; exact e2⟩
          · have e5 : Toward c0 K ((h a).pos i) y := .inr ⟨D', e2, e3, hm.1⟩
            have a1 := e5.dist
            have a3 := dst s h' a h1
            obtain ⟨v, h3, h4⟩ := ih (d + 1) (by omega) (by
              rw [e4]; push_cast at hd; linarith)
            exact ⟨v, by omega, h4⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (M - dist c0 ((h t).pos i))
      obtain ⟨u, h3, h4⟩ := key N t le_rfl hN
      refine ⟨u, h3, fun v hv _ => ?_⟩
      induction v, hv using Nat.le_induction with
      | base => exact h4
      | succ v hv ih => rw [fix ih (mv v (h3.le.trans hv))]; exact ih
    choose s hst hsa using each
    refine hne (max t (Finset.univ.sup s)) (le_max_left _ _) fun i hi => hsa i _ ?_ hi
    exact (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hI : ∀ s, t ≤ s → s ≤ Nat.find hex → I s := fun s h => by
    induction s, h using Nat.le_induction with
    | base => exact fun _ => hI0
    | succ s h ih =>
      exact fun h' => (hs s (ih (by omega)) fun hd => Nat.find_min hex (by omega) ⟨h, hd⟩).1
  obtain ⟨b1, b2, b3, b4⟩ := hI _ h1 le_rfl
  refine ⟨_, h1, _, ⟨fun j => ?_, rfl⟩, b1, fun i hi => ⟨(b2 i hi).1, h2 i hi⟩⟩
  by_cases hj : j ∈ A
  · exact ⟨fun cf l y e => ⟨((b4 j hj).1 _ _ _ e).1, fix (h2 j hj) ((b4 j hj).1 _ _ _ e).2⟩,
      fun y e => fix (h2 j hj) ((b4 j hj).2 _ e)⟩
  · exact b3 j hj

end Scatter

/-! ### Colours -/

/-- The colours: `off`; the frame class shows `init`, `form`, `done k`, or `two b` if there are only
two classes; the leaders show `up b` or `down b`, where `b` says if the current pattern is central;
a group `j` keeps its own colour; BLACK is the class that waits at the centre. -/
inductive MC (g μ : ℕ) where
  | off | init | form | black
  | two (b : Bool) | up (b : Bool) | down (b : Bool)
  | done (k : Fin μ)
  | grp (j : Fin g)
  deriving DecidableEq, Fintype

/-- The colours of the frame class. -/
def MC.isFrame : MC g μ → Prop
  | .init | .form | .two _ | .done _ => True
  | _ => False

/-- The colours of the leaders. -/
def MC.isLead : MC g μ → Prop
  | .up _ | .down _ => True
  | _ => False

theorem card_mc : Fintype.card (MC g μ) = g + μ + 10 := by
  let e : MC g μ ≃ ((Fin 4 ⊕ (Bool ⊕ Bool ⊕ Bool)) ⊕ Fin μ) ⊕ Fin g :=
    { toFun := fun
        | .off => .inl (.inl (.inl 0)) | .init => .inl (.inl (.inl 1))
        | .form => .inl (.inl (.inl 2)) | .black => .inl (.inl (.inl 3))
        | .two b => .inl (.inl (.inr (.inl b))) | .up b => .inl (.inl (.inr (.inr (.inl b))))
        | .down b => .inl (.inl (.inr (.inr (.inr b)))) | .done k => .inl (.inr k) | .grp j => .inr j
      invFun := fun
        | .inl (.inl (.inl 0)) => .off | .inl (.inl (.inl 1)) => .init
        | .inl (.inl (.inl 2)) => .form | .inl (.inl (.inl 3)) => .black
        | .inl (.inl (.inr (.inl b))) => .two b | .inl (.inl (.inr (.inr (.inl b)))) => .up b
        | .inl (.inl (.inr (.inr (.inr b)))) => .down b | .inl (.inr k) => .done k | .inr j => .grp j
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by
        rintro (((i | b | b | b) | k) | j)
        · fin_cases i <;> rfl
        all_goals rfl }
  rw [Fintype.card_congr e]; simp; omega

/-! ### What a robot sees -/

/-- What a robot sees: the set of the occupied pairs (point, colour). -/
abbrev SeenM (g μ : ℕ) := Finset (P × MC g μ)

/-- The points of the frame class. -/
def fr (V : SeenM g μ) : Finset P := (V.filter fun a => a.2.isFrame).image Prod.fst

/-- The frame class alone, in the colours of `SymmetricDesign.lean`, whose sector coordinates
(`Is`, `Dest`) are used here. -/
def mark (K : Finset P) : Seen 0 0 := K.image fun k => (k, .init)

theorem framePts_mark (K : Finset P) : framePts (mark K) = K := by
  ext x
  simp only [framePts, mark, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨k, hk, rfl⟩, -⟩, rfl⟩; exact hk
  · exact fun h => ⟨(x, .init), ⟨⟨x, h, rfl⟩, trivial⟩, rfl⟩

/-- `x` has the coordinate `z` in its sector. -/
def Pl (V : SeenM g μ) (x : P) (z : ℂ) : Prop := SymmetricDesign.Is (mark (fr V)) x z

/-- `D` is the point with the coordinate `w` in the sector of `x`. -/
def Go (V : SeenM g μ) (x : P) (w : ℂ) (D : P) : Prop := SymmetricDesign.Dest (mark (fr V)) x w D

/-- Nobody is `off`. -/
def NoOff (V : SeenM g μ) : Prop := ∀ a ∈ V, a.2 ≠ .off

/-- Nobody is `off`, and the whole frame class shows `l`. -/
def AllFr (V : SeenM g μ) (l : MC g μ) : Prop := NoOff V ∧ ∀ a ∈ V, a.2.isFrame → a.2 = l

/-- All leaders show `l` at the coordinate `w`. -/
def LA (V : SeenM g μ) (l : MC g μ) (w : ℂ) : Prop := ∀ a ∈ V, a.2.isLead → a.2 = l ∧ Pl V a.1 w

/-- Every group `j` that is present is at the coordinate `t j`. -/
def GA (V : SeenM g μ) (t : Fin g → ℂ) : Prop := ∀ a ∈ V, ∀ j, a.2 = .grp j → Pl V a.1 (t j)

/-- Every BLACK robot is at the centre. -/
def Home (V : SeenM g μ) : Prop := ∀ a ∈ V, a.2 = .black → a.1 = centroid (fr V)

/-- Every BLACK robot has joined a point of the frame class. -/
def Out (V : SeenM g μ) : Prop := ∀ a ∈ V, a.2 = .black → a.1 ∈ fr V

/-- The BLACK robots are where a central (`b`) or a non-central (`¬ b`) pattern needs them. -/
def Joined (V : SeenM g μ) (b : Bool) : Prop := (b = true → Home V) ∧ (b = false → Out V)

/-- `D` is a point of the frame class, and `x` is between the centre and `D`. -/
def Ray (K : Finset P) (x D : P) : Prop := D ∈ K ∧ x ∈ segment ℝ (centroid K) D

/-- The colours of the classes.  With three classes or more: the frame, the leaders, BLACK, the
groups, and the classes that are left join the leaders.  With two classes: the frame and BLACK. -/
def mrole (g μ : ℕ) (W : Finset P) (x : P) : MC g μ :=
  if ∃ y ∈ W, rank W y = 2 then
    if rank W x = 0 then .init else if rank W x = 1 then .up false else if rank W x = 2 then .black
    else if h : rank W x - 3 < g then .grp ⟨rank W x - 3, h⟩ else .up false
  else if rank W x = 0 then .two false else .black

/-- **The rule**: the robot at `x` may take the second colour and go to the last argument.
`cen i` says if pattern `i` is central. -/
inductive MAns (p : Plan m g μ) (cen : Fin m → Bool) (V : SeenM g μ) (x : P) :
    MC g μ → MC g μ → P → Prop
  /-- set-up: colours by the rank of the class; nobody moves while a robot is `off` -/
  | paint (h : (V.image Prod.fst).Nonempty) : MAns p cen V x .off (mrole g μ (V.image Prod.fst) x) x
  /-- BLACK goes (back) to the centre at the start of the formation of a pattern -/
  | home (hK : (fr V).Nonempty) (h : AllFr V (.two false) ∨ AllFr V .form) :
      MAns p cen V x .black .black (centroid (fr V))
  /-- BLACK joins the points of the frame class at the end of a non-central pattern -/
  | out {D : P} (h : AllFr V (.two true) ∨ ∃ k i, AllFr V (.done k) ∧ LA V (.down false) (p.lead i))
      (hD : Ray (fr V) x D) : MAns p cen V x .black .black D
  /-- two classes only: the pattern with the centre, then the one without -/
  | twoIn (h : NoOff V) (hB : Home V) : MAns p cen V x (.two false) (.two true) x
  | twoOut (h : NoOff V) (hB : Out V) : MAns p cen V x (.two true) (.two false) x
  /-- first signal -/
  | upInit {D : P} (h : AllFr V .init) (hD : Go V x (p.above p.first p.first) D) :
      MAns p cen V x (.up false) (.up false) D
  | initForm (h : NoOff V) (hL : LA V (.up false) (p.above p.first p.first)) :
      MAns p cen V x .init .form x
  /-- formation -/
  | cross {D : P} {l : MC g μ} (hl : l.isLead) (h : AllFr V .form) (i : Fin m) (z : ℂ)
      (hz : Pl V x z) (hi : p.height z = p.lvl i) (hD : Go V x (p.above i i) D) :
      MAns p cen V x l (.down (cen i)) D
  | group {D : P} (j : Fin g) (h : AllFr V .form) (i : Fin m)
      (hL : ∀ a ∈ V, a.2.isLead → ∃ z, Pl V a.1 z ∧ p.height z = p.lvl i)
      (hD : Go V x (p.tar i j) D) : MAns p cen V x (.grp j) (.grp j) D
  | formDone (i : Fin m) (h : NoOff V) (hL : LA V (.down (cen i)) (p.above i i))
      (hG : GA V (p.tar i)) (hB : Home V) : MAns p cen V x .form (.done (p.occ i)) x
  /-- the leaders go down their lane -/
  | descend {D : P} {b : Bool} (k : Fin μ) (h : AllFr V (.done k)) (i : Fin m) (z : ℂ)
      (hz : Pl V x z) (hi : p.lane z = p.lane (p.lead i)) (hne : z ≠ p.lead i)
      (hD : Go V x (p.lead i) D) : MAns p cen V x (.down b) (.down b) D
  /-- the next signal: only when the BLACK robots are where the pattern needs them -/
  | turn {b : Bool} (k : Fin μ) (h : AllFr V (.done k)) (i : Fin m) (hx : Pl V x (p.lead i))
      (hL : (LA V (.down b) (p.lead i) ∧ Joined V b) ∨ ∃ a ∈ V, ∃ b', a.2 = .up b') :
      MAns p cen V x (.down b) (.up b) x
  | upNext {D : P} (i : Fin m) (h : AllFr V (.done (p.occ i))) (hG : GA V (p.tar i))
      (z : ℂ) (hz : Pl V x z) (hi : p.lane z = p.lane (p.lead i))
      (hD : Go V x (p.above i (p.nxt i)) D) : MAns p cen V x (.up (cen i)) (.up (cen i)) D
  | doneForm (i : Fin m) (h : NoOff V) (hG : GA V (p.tar i))
      (hL : LA V (.up (cen i)) (p.above i (p.nxt i))) : MAns p cen V x (.done (p.occ i)) .form x

/-! ### Equivariance -/

section Equi
variable {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) {V : SeenM g μ}

/-- The image of the seen pairs under a direct similarity; the colours stay. -/
def mvM (r θ : ℝ) (b : P) (V : SeenM g μ) : SeenM g μ := V.image fun a => (dirSim r θ b a.1, a.2)

theorem all_mvM {Q : P × MC g μ → Prop} :
    (∀ a ∈ mvM r θ b V, Q a) ↔ ∀ a ∈ V, Q (dirSim r θ b a.1, a.2) := by
  simp only [mvM, Finset.forall_mem_image]

theorem fr_mvM : fr (mvM r θ b V) = (fr V).image (dirSim r θ b) := by
  ext y
  simp only [fr, mvM, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hf⟩, rfl⟩
    exact ⟨a.1, ⟨a, ⟨ha, hf⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ⟨ha, hf⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨a, ha, rfl⟩, hf⟩, rfl⟩

theorem fst_mvM : (mvM r θ b V).image Prod.fst = (V.image Prod.fst).image (dirSim r θ b) := by
  simp only [mvM, Finset.image_image]; rfl

theorem mark_mv (K : Finset P) :
    mark (K.image (dirSim r θ b)) = SymmetricDesign.mv r θ b (mark K) := by
  simp only [mark, SymmetricDesign.mv, Finset.image_image]; rfl

theorem NoOff.mv (h : NoOff V) : NoOff (mvM r θ b V) := (all_mvM θ b).2 h
theorem AllFr.mv {l : MC g μ} (h : AllFr V l) : AllFr (mvM r θ b V) l :=
  ⟨h.1.mv θ b, (all_mvM θ b).2 h.2⟩

include hr

theorem centroid_mv {K : Finset P} (hK : K.Nonempty) :
    centroid (K.image (dirSim r θ b)) = dirSim r θ b (centroid K) := Central.centroid_dirSim hK hr θ b

theorem Pl.mv {x : P} {z : ℂ} (h : Pl V x z) : Pl (mvM r θ b V) (dirSim r θ b x) z := by
  rw [Pl, fr_mvM, mark_mv]; exact SymmetricDesign.Is.mv hr θ b h

theorem Go.mv {x D : P} {w : ℂ} (h : Go V x w D) :
    Go (mvM r θ b V) (dirSim r θ b x) w (dirSim r θ b D) := by
  rw [Go, fr_mvM, mark_mv]; exact SymmetricDesign.Dest.mv hr θ b h

theorem LA.mv {l : MC g μ} {w : ℂ} (h : LA V l w) : LA (mvM r θ b V) l w :=
  (all_mvM θ b).2 fun a ha hl => ⟨(h a ha hl).1, (h a ha hl).2.mv hr θ b⟩

theorem GA.mv {t : Fin g → ℂ} (h : GA V t) : GA (mvM r θ b V) t :=
  (all_mvM θ b).2 fun a ha j hj => (h a ha j hj).mv hr θ b

theorem Home.mv (hK : (fr V).Nonempty) (h : Home V) : Home (mvM r θ b V) :=
  (all_mvM θ b).2 fun a ha hl => by
    rw [fr_mvM, centroid_mv hr θ b hK]; exact congrArg (dirSim r θ b) (h a ha hl)

omit hr in
theorem Out.mv (h : Out V) : Out (mvM r θ b V) :=
  (all_mvM θ b).2 fun a ha hl => by
    rw [fr_mvM]; exact Finset.mem_image_of_mem _ (h a ha hl)

theorem Ray.mv {K : Finset P} {x D : P} (h : Ray K x D) :
    Ray (K.image (dirSim r θ b)) (dirSim r θ b x) (dirSim r θ b D) := by
  refine ⟨Finset.mem_image_of_mem _ h.1, ?_⟩
  obtain ⟨t, h0, h1, e⟩ := mem_segment_centre.1 h.2
  exact mem_segment_centre.2 ⟨t, h0, h1, SymmetricDesign.rel_mv hr θ b h.1 e⟩

omit hr in
/-- A robot of the frame class sees its own class. -/
theorem fr_nonempty {x : P} {l : MC g μ} (hx : (x, l) ∈ V) (hl : l.isFrame) : (fr V).Nonempty :=
  ⟨x, Finset.mem_image.2 ⟨(x, l), Finset.mem_filter.2 ⟨hx, hl⟩, rfl⟩⟩

omit hr in
theorem Pl.ne {x : P} {z : ℂ} (h : Pl V x z) : (fr V).Nonempty := by
  obtain ⟨k, hk, -⟩ := h
  rw [framePts_mark] at hk
  exact ⟨k, hk⟩

/-- **Equivariance of the rule** under direct similarities. -/
theorem MAns.mv {p : Plan m g μ} {cen : Fin m → Bool} {x D : P} {l l' : MC g μ}
    (hx : (fr V).Nonempty ∨ ¬ l.isFrame) (h : MAns p cen V x l l' D) :
    MAns p cen (mvM r θ b V) (dirSim r θ b x) l l' (dirSim r θ b D) := by
  cases h with
  | paint h =>
    have := MAns.paint (p := p) (cen := cen) (V := mvM r θ b V) (x := dirSim r θ b x)
      (by rw [fst_mvM]; exact h.image _)
    have e : mrole g μ ((V.image Prod.fst).image (dirSim r θ b)) (dirSim r θ b x) =
        mrole g μ (V.image Prod.fst) x := by
      simp only [mrole, rank_dirSim _ hr, Finset.exists_mem_image]
    rwa [fst_mvM, e] at this
  | home hK h =>
    rw [← centroid_mv hr θ b hK, ← fr_mvM]
    exact .home (by rw [fr_mvM]; exact hK.image _) (h.imp (·.mv θ b) (·.mv θ b))
  | out h hD =>
    refine .out (h.imp (·.mv θ b) ?_) (by rw [fr_mvM]; exact hD.mv hr θ b)
    rintro ⟨k, i, h1, h2⟩
    exact ⟨k, i, h1.mv θ b, h2.mv hr θ b⟩
  | twoIn h hB => exact .twoIn (h.mv θ b) (hB.mv hr θ b (hx.resolve_right fun h => h trivial))
  | twoOut h hB => exact .twoOut (h.mv θ b) (hB.mv θ b)
  | upInit h hD => exact .upInit (h.mv θ b) (hD.mv hr θ b)
  | initForm h hL => exact .initForm (h.mv θ b) (hL.mv hr θ b)
  | cross hl h i z hz hi hD => exact .cross hl (h.mv θ b) i z (hz.mv hr θ b) hi (hD.mv hr θ b)
  | group j h i hL hD =>
    refine .group j (h.mv θ b) i ((all_mvM θ b).2 fun a ha hl => ?_) (hD.mv hr θ b)
    obtain ⟨z, hz, hh⟩ := hL a ha hl
    exact ⟨z, hz.mv hr θ b, hh⟩
  | formDone i h hL hG hB =>
    exact .formDone i (h.mv θ b) (hL.mv hr θ b) (hG.mv hr θ b)
      (hB.mv hr θ b (hx.resolve_right fun h => h trivial))
  | descend k h i z hz hi hne hD =>
    exact .descend k (h.mv θ b) i z (hz.mv hr θ b) hi hne (hD.mv hr θ b)
  | turn k h i hx' hL =>
    refine .turn k (h.mv θ b) i (hx'.mv hr θ b) (hL.imp (fun h => ⟨h.1.mv hr θ b,
      fun e => (h.2.1 e).mv hr θ b hx'.ne, fun e => (h.2.2 e).mv θ b⟩) ?_)
    rintro ⟨a, ha, b', hu⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, b', hu⟩
  | upNext i h hG z hz hi hD =>
    exact .upNext i (h.mv θ b) (hG.mv hr θ b) z (hz.mv hr θ b) hi (hD.mv hr θ b)
  | doneForm i h hG hL => exact .doneForm i (h.mv θ b) (hG.mv hr θ b) (hL.mv hr θ b)
end Equi

/-! ### The program -/

/-- The colours as numbers, as `RuleProg` needs them. -/
def mcode (g μ : ℕ) : MC g μ ≃ Fin (Fintype.card (MC g μ)) := Fintype.equivFin _

/-- The seen pairs with the colours of `MC`. -/
def decV (V : Finset (P × Fin (Fintype.card (MC g μ)))) : SeenM g μ :=
  V.image fun a => (a.1, (mcode g μ).symm a.2)

/-- **The protocol of S6.**  The plan is that of the number of the frame points, `q`.  A robot of the
frame class acts only if it sees itself (it always does). -/
def mprog (p : ℕ → Plan m g μ) (cen : Fin m → Bool) : RuleProg :=
  .ofPairs (mcode g μ .off) (fun V x l => {o | ((fr (decV V)).Nonempty ∨
      ¬ ((mcode g μ).symm l).isFrame) ∧ MAns (p (fr (decV V)).card) cen (decV V) x
        ((mcode g μ).symm l) ((mcode g μ).symm o.1) o.2})
    fun r hr θ b V x l l' D h => by
      have hs : decV (V.image fun a => (dirSim r θ b a.1, a.2)) = mvM r θ b (decV V) := by
        simp only [decV, mvM, Finset.image_image]; rfl
      show _ ∧ MAns _ _ _ _ _ _ _
      rw [hs, fr_mvM, Finset.card_image_of_injective _ (dirSim_injective hr θ b)]
      exact ⟨h.1.imp_left (·.image _), MAns.mv hr θ b h.1 h.2⟩

/-- The rule does not use the marks for multiplicity (p. 90580, footnote 1). -/
theorem mprog_readsPairs (p : ℕ → Plan m g μ) (cen : Fin m → Bool) : (mprog p cen).ReadsPairs :=
  RuleProg.ofPairs_readsPairs _ _ _

theorem mprog_c (p : ℕ → Plan m g μ) (cen : Fin m → Bool) : (mprog p cen).c = g + μ + 10 := card_mc

/-- The rule of `mprog`, with the palette written out. -/
def mrule (p : ℕ → Plan m g μ) (cen : Fin m → Bool) : Rule (Fintype.card (MC g μ)) :=
  (mprog p cen).R

/-! ### Configurations with named colours -/

/-- A configuration with the colours of `MC`. -/
abbrev Cf (n g μ : ℕ) := Fin n → P × MC g μ

/-- The configuration for the engine. -/
def enc (C : Cf n g μ) : Snap n (Fintype.card (MC g μ)) := fun i => ((C i).1, mcode g μ (C i).2)

/-- What the robots see. -/
def vis (C : Cf n g μ) : SeenM g μ := Finset.univ.image C

theorem all_vis {C : Cf n g μ} {Q : P × MC g μ → Prop} : (∀ a ∈ vis C, Q a) ↔ ∀ i, Q (C i) := by
  simp [vis]

theorem decV_enc (C : Cf n g μ) : decV (Finset.univ.image (enc C)) = vis C := by
  rw [decV, vis, Finset.image_image]
  exact Finset.image_congr fun i _ => by simp [enc]

theorem enc_injective : Function.Injective (enc : Cf n g μ → _) := fun C C' h => funext fun i => by
  have := congrFun h i
  simp only [enc, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2

/-- The configuration read back from the engine. -/
def dec (Y : Snap n (Fintype.card (MC g μ))) : Cf n g μ := fun i => ((Y i).1, (mcode g μ).symm (Y i).2)

theorem enc_dec (Y : Snap n (Fintype.card (MC g μ))) : enc (dec Y) = Y := by
  funext i; simp [enc, dec]

section Go
variable (p : ℕ → Plan m g μ) (cen : Fin m → Bool)

/-- In the configuration `C` robot `i` may take the colour `l` and go to `D`. -/
def Act (C : Cf n g μ) (i : Fin n) (l : MC g μ) (D : P) : Prop :=
  MAns (p (fr (vis C)).card) cen (vis C) (C i).1 (C i).2 l D

variable {p cen}

theorem mem_mrule (C : Cf n g μ) (i : Fin n) (o : Fin (Fintype.card (MC g μ)) × P) :
    o ∈ mrule p cen (obs (enc C)) (enc C i).1 (enc C i).2 ↔
      Act p cen C i ((mcode g μ).symm o.1) o.2 ∨
        ((¬ ∃ l D, Act p cen C i l D) ∧ o = ((enc C i).2, (enc C i).1)) := by
  have hf : (fr (vis C)).Nonempty ∨ ¬ (C i).2.isFrame := by
    by_cases h : (C i).2.isFrame
    · exact .inl (fr_nonempty (x := (C i).1) (Finset.mem_image_of_mem C (Finset.mem_univ i)) h)
    · exact .inr h
  refine (Central.mem_ofPairs _ _ _ (enc C) _ _ o).trans (or_congr ?_ (and_congr_left fun _ =>
    not_congr ?_))
  · show _ ∧ MAns _ _ _ _ _ _ _ ↔ _
    rw [decV_enc]
    simp only [enc, Equiv.symm_apply_apply]
    exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
  · constructor
    · rintro ⟨o, ho⟩
      have ho : _ ∧ MAns _ _ _ _ _ _ _ := ho
      rw [decV_enc] at ho
      simp only [enc, Equiv.symm_apply_apply] at ho
      exact ⟨_, _, ho.2⟩
    · rintro ⟨l, D, h⟩
      refine ⟨(mcode g μ l, D), ?_⟩
      show _ ∧ MAns _ _ _ _ _ _ _
      rw [decV_enc]
      simp only [enc, Equiv.symm_apply_apply]
      exact ⟨hf, h⟩

variable (p cen)

/-- Every action of robot `i` keeps its colour and its point. -/
def Rests (C : Cf n g μ) (i : Fin n) : Prop := ∀ l D, Act p cen C i l D → l = (C i).2 ∧ D = (C i).1

/-- Every action of robot `i` leads to the colour and the point `a`, or changes only its colour to
that of `a`; and it has an action, or it is there. -/
def Aims (C : Cf n g μ) (i : Fin n) (a : P × MC g μ) : Prop :=
  (∀ l D, Act p cen C i l D → l = a.2 ∧ (D = a.1 ∨ (C i).2 ≠ a.2 ∧ D = (C i).1)) ∧
    ((∃ l D, Act p cen C i l D) ∨ C i = a)

/-- `C'` is on the way from `C` to `X`, where the robots of `A` move. -/
def Btw (C : Cf n g μ) (A : Set (Fin n)) (X C' : Cf n g μ) : Prop := (∀ i ∉ A, C' i = C i) ∧
  ∀ i ∈ A, C' i = C i ∨ ((C' i).2 = (X i).2 ∧ (C' i).1 ∈ segment ℝ (C i).1 (X i).1)

variable {p cen}

theorem Rests.null {C : Cf n g μ} {i : Fin n} (h : Rests p cen C i) : Null (mrule p cen) (enc C) i := by
  intro o ho
  rcases (mem_mrule C i o).1 ho with h' | ⟨-, h'⟩
  · obtain ⟨e1, e2⟩ := h _ _ h'
    exact Prod.ext ((Equiv.symm_apply_eq _).1 e1) e2
  · exact h'

/-- **One phase**: the robots of `A` go from `C` to `X`. -/
theorem go {h : ℕ → GS n (Fintype.card (MC g μ))} (hg : Run (mrule p cen) h) (hf : Fair h)
    {C X : Cf n g μ} (A : Set (Fin n)) (hX : ∀ i ∉ A, X i = C i)
    (H : ∀ C', Btw C A X C' → C' ≠ X → (∀ j ∉ A, Rests p cen C' j) ∧ ∀ i ∈ A, Aims p cen C' i (X i))
    {t : ℕ} (ht : At h t (enc C)) : ∃ t' ≥ t, At h t' (enc X) := by
  have hlast : arrived (enc C) A (fun i => mcode g μ (X i).2) (fun i => (X i).1) = enc X := by
    funext i
    by_cases hi : i ∈ A
    · rw [arrived_of_mem hi]; rfl
    · rw [arrived_of_notMem hi, enc, enc, hX i hi]
  have key : ∀ Y, Turns.Between (enc C) A (fun i => mcode g μ (X i).2) (fun i => (X i).1) Y →
      Y ≠ arrived (enc C) A (fun i => mcode g μ (X i).2) (fun i => (X i).1) →
      ∃ C', Y = enc C' ∧ Btw C A X C' ∧ C' ≠ X := by
    intro Y hY hne
    refine ⟨dec Y, (enc_dec Y).symm, ⟨fun i hi => ?_, fun i hi => ?_⟩, fun e => hne ?_⟩
    · have := hY.1 i hi
      simp [dec, this, enc]
    · rcases hY.2 i hi with e | ⟨e1, e2⟩
      · exact .inl (by simp [dec, e, enc])
      · exact .inr ⟨by simp [dec, e1], e2⟩
    · rw [hlast, ← e, enc_dec]
  obtain ⟨t', h1, h2, h3, -⟩ := arrive_all hg hf ht.1 ht.2 A (fun i => mcode g μ (X i).2)
    (fun i => (X i).1)
    (fun Y hY hne j hj => by
      obtain ⟨C', rfl, hB, hn⟩ := key Y hY hne
      exact ((H C' hB hn).1 j hj).null)
    (fun Y hY hne i hi o ho => by
      obtain ⟨C', rfl, hB, hn⟩ := key Y hY hne
      obtain ⟨a1, a2⟩ := (H C' hB hn).2 i hi
      rcases (mem_mrule C' i o).1 ho with h' | ⟨hno, h'⟩
      · obtain ⟨e1, e2⟩ := a1 _ _ h'
        refine ⟨(Equiv.symm_apply_eq _).1 e1, e2.imp_right fun e => ⟨fun h => e.1 ?_, e.2⟩⟩
        exact (mcode g μ).injective h
      · have e := a2.resolve_left hno
        rw [h']
        exact ⟨by simp [enc, e], .inl (by simp [enc, e])⟩)
  exact ⟨t', h1, h2, h3.trans hlast⟩
end Go

/-! ### The crew: the classes of the start -/

open Central (ω) in
/-- The fixed data of a run: the frame class `K`, a regular `q`-gon that never moves; for every robot
the point of `K` in whose sector it is, and its colour after the set-up. -/
structure Crew (n q g μ : ℕ) where
  /-- the points of the frame class -/
  K : Finset P
  /-- the point of the frame class in whose sector the robot is -/
  sec : Fin n → P
  /-- the colour after the set-up -/
  job : Fin n → MC g μ
  two_le : 2 ≤ q
  card : K.card = q
  turns : ∃ β : ℂ, β ≠ 0 ∧ ∀ y, y ∈ K ↔ ∃ a < q, rel (centroid K) y = β * ω q a
  sec_mem : ∀ i, sec i ∈ K
  job_ok : ∀ i, (job i).isFrame ∨ job i = .black ∨ job i = .up false ∨ ∃ j, job i = .grp j
  frames : ∀ k ∈ K, ∃ i, (job i).isFrame ∧ sec i = k
  blacks : ∃ i, job i = .black

namespace Crew
variable (T : Crew n q g μ)

/-- The centre. -/
def c : P := centroid T.K

/-- Every sector has a leader and a robot of each of the first `u` groups. -/
def Full (u : ℕ) : Prop := (∀ k ∈ T.K, ∃ i, T.job i = .up false ∧ T.sec i = k) ∧
  ∀ j : Fin g, j.1 < u → ∀ k ∈ T.K, ∃ i, T.job i = .grp j ∧ T.sec i = k

variable {T}

theorem rel_ne {k : P} (hk : k ∈ T.K) : rel T.c k ≠ 0 := by
  obtain ⟨β, hβ, h⟩ := T.turns
  obtain ⟨a, -, e⟩ := (h k).1 hk
  rw [c, e]; exact mul_ne_zero hβ (Complex.exp_ne_zero _)

theorem c_notMem : T.c ∉ T.K := fun h => rel_ne h (sub_self _)

/-- A point is in one sector only, with one coordinate. -/
theorem uniq {k k' : P} (hk : k ∈ T.K) (hk' : k' ∈ T.K) {z z' : ℂ} (hz : z ∈ Cone q)
    (hz' : z' ∈ Cone q) (h : z * rel T.c k = z' * rel T.c k') : k = k' ∧ z = z' := by
  obtain ⟨β, hβ, ht⟩ := T.turns
  obtain ⟨a, ha, e⟩ := (ht k).1 hk
  obtain ⟨b, hb, e'⟩ := (ht k').1 hk'
  rw [c, e, e'] at h
  have h' : SymmetricDesign.Fan.turnBy q a * z = SymmetricDesign.Fan.turnBy q b * z' :=
    mul_left_cancel₀ hβ (by unfold SymmetricDesign.Fan.turnBy; linear_combination h)
  obtain ⟨rfl, rfl⟩ := SymmetricDesign.Fan.sector_inj T.two_le ha hb hz hz' h'
  exact ⟨rel_inj (e.trans e'.symm), rfl⟩

/-- No point of `K` is between the centre and another one. -/
theorem ray_eq {k k' : P} (hk : k ∈ T.K) (hk' : k' ∈ T.K) (h : k ∈ segment ℝ T.c k') : k = k' := by
  obtain ⟨t, h0, -, e⟩ := mem_segment_centre.1 h
  have ht : 0 < t := h0.lt_of_ne (by rintro rfl; exact rel_ne hk (by rw [e]; simp))
  have h1 := SymmetricDesign.Fan.one_mem_cone T.two_le
  exact (uniq hk hk' h1 (by simpa using cone_smul ht h1) (by rw [one_mul, e])).1

theorem frame_job {i : Fin n} (h : (T.job i).isFrame) : T.job i ≠ .black ∧ T.job i ≠ .up false ∧
    ∀ j, T.job i ≠ .grp j := by
  refine ⟨fun e => ?_, fun e => ?_, fun j e => ?_⟩ <;> rw [e] at h <;> exact h

theorem exists_frame (T : Crew n q g μ) : ∃ i, (T.job i).isFrame := by
  obtain ⟨i, -⟩ := T.blacks
  obtain ⟨j, hj, -⟩ := T.frames _ (T.sec_mem i)
  exact ⟨j, hj⟩
end Crew

/-! ### Configurations after the set-up -/

/-- A configuration after the set-up: the frame class stands and shows a frame colour; leaders and
groups are at the coordinate `W i` of their sector; every robot has a colour of its class. -/
structure Shape (T : Crew n q g μ) (C : Cf n g μ) (W : Fin n → ℂ) : Prop where
  frame : ∀ i, (T.job i).isFrame → (C i).2.isFrame ∧ (C i).1 = T.sec i
  lead : ∀ i, T.job i = .up false → (C i).2.isLead ∧ W i ∈ Cone q ∧
    (C i).1 = place T.c (T.sec i) (W i)
  grp : ∀ i j, T.job i = .grp j → (C i).2 = .grp j ∧ W i ∈ Cone q ∧
    (C i).1 = place T.c (T.sec i) (W i)
  black : ∀ i, T.job i = .black → (C i).2 = .black

namespace Shape
variable {T : Crew n q g μ} {C : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W)
include S

theorem col_frame (i : Fin n) : (C i).2.isFrame ↔ (T.job i).isFrame := by
  refine ⟨fun h => ?_, fun h => (S.frame i h).1⟩
  rcases T.job_ok i with e | e | e | ⟨j, e⟩
  · exact e
  · rw [S.black i e] at h; exact h.elim
  · have := (S.lead i e).1
    revert h this
    cases (C i).2 <;> simp [MC.isFrame, MC.isLead]
  · rw [(S.grp i j e).1] at h; exact h.elim

theorem col_lead (i : Fin n) : (C i).2.isLead ↔ T.job i = .up false := by
  refine ⟨fun h => ?_, fun h => (S.lead i h).1⟩
  rcases T.job_ok i with e | e | e | ⟨j, e⟩
  · have := (S.frame i e).1
    revert h this
    cases (C i).2 <;> simp [MC.isFrame, MC.isLead]
  · rw [S.black i e] at h; exact h.elim
  · exact e
  · rw [(S.grp i j e).1] at h; exact h.elim

theorem col_grp (i : Fin n) (j : Fin g) : (C i).2 = .grp j ↔ T.job i = .grp j := by
  refine ⟨fun h => ?_, fun h => (S.grp i j h).1⟩
  rcases T.job_ok i with e | e | e | ⟨j', e⟩
  · have := (S.frame i e).1; rw [h] at this; exact this.elim
  · rw [S.black i e] at h; cases h
  · have := (S.lead i e).1; rw [h] at this; exact this.elim
  · rw [(S.grp i j' e).1] at h; rw [e]; exact h

theorem col_black (i : Fin n) : (C i).2 = .black ↔ T.job i = .black := by
  refine ⟨fun h => ?_, S.black i⟩
  rcases T.job_ok i with e | e | e | ⟨j, e⟩
  · have := (S.frame i e).1; rw [h] at this; exact this.elim
  · exact e
  · have := (S.lead i e).1; rw [h] at this; exact this.elim
  · rw [(S.grp i j e).1] at h; cases h

theorem fr_eq : fr (vis C) = T.K := by
  ext x
  simp only [fr, vis, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, h⟩, rfl⟩
    rw [(S.frame i ((S.col_frame i).1 h)).2]; exact T.sec_mem i
  · intro hx
    obtain ⟨i, hi, e⟩ := T.frames x hx
    exact ⟨C i, ⟨⟨i, rfl⟩, (S.frame i hi).1⟩, (S.frame i hi).2.trans e⟩

theorem noOff : NoOff (vis C) := all_vis.2 fun i h => by
  rcases T.job_ok i with e | e | e | ⟨j, e⟩
  · have := (S.frame i e).1; rw [h] at this; exact this
  · rw [S.black i e] at h; cases h
  · have := (S.lead i e).1; rw [h] at this; exact this
  · rw [(S.grp i j e).1] at h; cases h

theorem at_place {i : Fin n} (hi : T.job i = .up false ∨ ∃ j, T.job i = .grp j) :
    W i ∈ Cone q ∧ (C i).1 = place T.c (T.sec i) (W i) := by
  rcases hi with h | ⟨j, h⟩
  · exact (S.lead i h).2
  · exact (S.grp i j h).2

theorem pl {i : Fin n} (hi : T.job i = .up false ∨ ∃ j, T.job i = .grp j) {z : ℂ} :
    Pl (vis C) (C i).1 z ↔ z = W i := by
  obtain ⟨h1, h2⟩ := S.at_place hi
  simp only [Pl, SymmetricDesign.Is, Loc, framePts_mark, S.fr_eq, T.card]
  constructor
  · rintro ⟨k, hk, hz, e⟩
    rw [h2] at e
    exact (Crew.uniq hk (T.sec_mem i) hz h1 (e.symm.trans (rel_place _ _ _))).2
  · rintro rfl
    exact ⟨_, T.sec_mem i, h1, by rw [h2]; exact rel_place _ _ _⟩

theorem dest {i : Fin n} (hi : T.job i = .up false ∨ ∃ j, T.job i = .grp j) {w : ℂ} {D : P} :
    Go (vis C) (C i).1 w D ↔ D = place T.c (T.sec i) w := by
  obtain ⟨h1, h2⟩ := S.at_place hi
  simp only [Go, SymmetricDesign.Dest, Loc, framePts_mark, S.fr_eq, T.card]
  constructor
  · rintro ⟨z, k, ⟨hk, hz, e⟩, hD⟩
    rw [h2] at e
    obtain ⟨rfl, -⟩ := Crew.uniq hk (T.sec_mem i) hz h1 (e.symm.trans (rel_place _ _ _))
    exact eq_place.2 hD
  · intro h
    exact ⟨W i, _, ⟨T.sec_mem i, h1, by rw [h2]; exact rel_place _ _ _⟩, eq_place.1 h⟩

theorem allFr {l : MC g μ} : AllFr (vis C) l ↔ ∀ i, (T.job i).isFrame → (C i).2 = l := by
  rw [AllFr, all_vis]
  exact ⟨fun h i hi => h.2 i ((S.col_frame i).2 hi), fun h =>
    ⟨S.noOff, fun i hi => h i ((S.col_frame i).1 hi)⟩⟩

theorem la {l : MC g μ} {w : ℂ} :
    LA (vis C) l w ↔ ∀ i, T.job i = .up false → (C i).2 = l ∧ W i = w := by
  rw [LA, all_vis]
  refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
  · obtain ⟨a, b⟩ := h ((S.col_lead i).2 hi)
    exact ⟨a, ((S.pl (.inl hi)).1 b).symm⟩
  · have hi := (S.col_lead i).1 hi
    exact ⟨(h hi).1, (S.pl (.inl hi)).2 (h hi).2.symm⟩

theorem ga {t : Fin g → ℂ} : GA (vis C) t ↔ ∀ i j, T.job i = .grp j → W i = t j := by
  rw [GA, all_vis]
  refine forall_congr' fun i => forall_congr' fun j => ⟨fun h hi => ?_, fun h hi => ?_⟩
  · exact ((S.pl (.inr ⟨j, hi⟩)).1 (h ((S.col_grp i j).2 hi))).symm
  · have hi := (S.col_grp i j).1 hi
    exact (S.pl (.inr ⟨j, hi⟩)).2 (h hi).symm

theorem home : Home (vis C) ↔ ∀ i, T.job i = .black → (C i).1 = T.c := by
  rw [Home, all_vis, S.fr_eq]
  exact forall_congr' fun i => imp_congr_left (S.col_black i)

theorem out : Out (vis C) ↔ ∀ i, T.job i = .black → (C i).1 ∈ T.K := by
  rw [Out, all_vis, S.fr_eq]
  exact forall_congr' fun i => imp_congr_left (S.col_black i)

variable {p : ℕ → Plan m g μ} {cen : Fin m → Bool} {i : Fin n} {l : MC g μ} {D : P}

theorem act_iff : Act p cen C i l D ↔ MAns (p q) cen (vis C) (C i).1 (C i).2 l D := by
  rw [Act, S.fr_eq, T.card]

/-- What a robot of the frame class may do. -/
theorem act_frame (hi : (T.job i).isFrame) (h : Act p cen C i l D) : D = (C i).1 ∧
    (((C i).2 = .two false ∧ l = .two true ∧ ∀ i, T.job i = .black → (C i).1 = T.c) ∨
    ((C i).2 = .two true ∧ l = .two false ∧ ∀ i, T.job i = .black → (C i).1 ∈ T.K) ∨
    ((C i).2 = .init ∧ l = .form ∧
      ∀ i, T.job i = .up false → (C i).2 = .up false ∧ W i = (p q).above (p q).first (p q).first) ∨
    ((C i).2 = .form ∧ ∃ i0, l = .done ((p q).occ i0) ∧
      (∀ i, T.job i = .up false → (C i).2 = .down (cen i0) ∧ W i = (p q).above i0 i0) ∧
      (∀ i j, T.job i = .grp j → W i = (p q).tar i0 j) ∧ ∀ i, T.job i = .black → (C i).1 = T.c) ∨
    ∃ i0, (C i).2 = .done ((p q).occ i0) ∧ l = .form ∧
      (∀ i j, T.job i = .grp j → W i = (p q).tar i0 j) ∧
      ∀ i, T.job i = .up false → (C i).2 = .up (cen i0) ∧ W i = (p q).above i0 ((p q).nxt i0)) := by
  have hc := (S.col_frame i).2 hi
  rw [S.act_iff] at h
  generalize hx : (C i).1 = x at h ⊢
  generalize hl : (C i).2 = l0 at h hc ⊢
  cases h with
  | twoIn h hB => exact ⟨rfl, .inl ⟨rfl, rfl, S.home.1 hB⟩⟩
  | twoOut h hB => exact ⟨rfl, .inr (.inl ⟨rfl, rfl, S.out.1 hB⟩)⟩
  | initForm h hL => exact ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl, S.la.1 hL⟩))⟩
  | formDone i0 h hL hG hB =>
    exact ⟨rfl, .inr (.inr (.inr (.inl ⟨rfl, i0, rfl, S.la.1 hL, S.ga.1 hG, S.home.1 hB⟩)))⟩
  | doneForm i0 h hG hL =>
    exact ⟨rfl, .inr (.inr (.inr (.inr ⟨i0, rfl, rfl, S.ga.1 hG, S.la.1 hL⟩)))⟩
  | cross hl' => cases l0 <;> simp_all [MC.isFrame, MC.isLead]
  | _ => exact hc.elim

/-- What a BLACK robot may do. -/
theorem act_black (hi : T.job i = .black) (h : Act p cen C i l D) : l = .black ∧
    (((AllFr (vis C) (.two false) ∨ AllFr (vis C) .form) ∧ D = T.c) ∨
      ((AllFr (vis C) (.two true) ∨ ∃ k i0, AllFr (vis C) (.done k) ∧
        ∀ i, T.job i = .up false → (C i).2 = .down false ∧ W i = (p q).lead i0) ∧
        D ∈ T.K ∧ (C i).1 ∈ segment ℝ T.c D)) := by
  have hc := S.black i hi
  rw [S.act_iff] at h
  generalize hx : (C i).1 = x at h ⊢
  rw [hc] at h
  cases h with
  | home hK h => exact ⟨rfl, .inl ⟨h, by rw [S.fr_eq]; rfl⟩⟩
  | out h hD =>
    rw [S.fr_eq] at hD
    refine ⟨rfl, .inr ⟨h.imp_right ?_, hD.1, hD.2⟩⟩
    rintro ⟨k, i0, h1, h2⟩
    exact ⟨k, i0, h1, S.la.1 h2⟩
  | cross hl' => exact hl'.elim

/-- What a robot of a group may do. -/
theorem act_grp {j : Fin g} (hi : T.job i = .grp j) (h : Act p cen C i l D) : l = .grp j ∧
    AllFr (vis C) .form ∧ ∃ i0, (∀ i, T.job i = .up false → (p q).height (W i) = (p q).lvl i0) ∧
      D = place T.c (T.sec i) ((p q).tar i0 j) := by
  have hc := (S.grp i j hi).1
  rw [S.act_iff] at h
  have hd := fun w D => S.dest (.inr ⟨j, hi⟩) (w := w) (D := D)
  generalize hx : (C i).1 = x at h hd
  rw [hc] at h
  cases h with
  | group j h i0 hL hD =>
    refine ⟨rfl, h, i0, fun i' hi' => ?_, (hd _ _).1 hD⟩
    obtain ⟨z, hz, e⟩ := all_vis.1 hL i' ((S.col_lead i').2 hi')
    rwa [(S.pl (.inl hi')).1 hz] at e
  | cross hl' => exact hl'.elim

/-- What a leader may do. -/
theorem act_lead (hi : T.job i = .up false) (h : Act p cen C i l D) :
    (AllFr (vis C) .init ∧ (C i).2 = .up false ∧ l = .up false ∧
      D = place T.c (T.sec i) ((p q).above (p q).first (p q).first)) ∨
    (AllFr (vis C) .form ∧ ∃ i0, (p q).height (W i) = (p q).lvl i0 ∧ l = .down (cen i0) ∧
      D = place T.c (T.sec i) ((p q).above i0 i0)) ∨
    (∃ b k i0, (C i).2 = .down b ∧ AllFr (vis C) (.done k) ∧
      (p q).lane (W i) = (p q).lane ((p q).lead i0) ∧ W i ≠ (p q).lead i0 ∧ l = .down b ∧
      D = place T.c (T.sec i) ((p q).lead i0)) ∨
    (∃ b k i0, (C i).2 = .down b ∧ AllFr (vis C) (.done k) ∧ W i = (p q).lead i0 ∧
      (((∀ i, T.job i = .up false → (C i).2 = .down b ∧ W i = (p q).lead i0) ∧ Joined (vis C) b) ∨
        ∃ i b', T.job i = .up false ∧ (C i).2 = .up b') ∧ l = .up b ∧ D = (C i).1) ∨
    ∃ i0, (C i).2 = .up (cen i0) ∧ AllFr (vis C) (.done ((p q).occ i0)) ∧
      (∀ i j, T.job i = .grp j → W i = (p q).tar i0 j) ∧
      (p q).lane (W i) = (p q).lane ((p q).lead i0) ∧ l = .up (cen i0) ∧
      D = place T.c (T.sec i) ((p q).above i0 ((p q).nxt i0)) := by
  have hc := (S.lead i hi).1
  rw [S.act_iff] at h
  have hd := fun w D => S.dest (.inl hi) (w := w) (D := D)
  have hp := fun z => S.pl (.inl hi) (z := z)
  generalize hx : (C i).1 = x at h hd hp ⊢
  generalize hl : (C i).2 = l0 at h hc ⊢
  cases h with
  | upInit h hD => exact .inl ⟨h, rfl, rfl, (hd _ _).1 hD⟩
  | cross hl' h i0 z hz e hD =>
    exact .inr (.inl ⟨h, i0, by rw [← (hp _).1 hz]; exact e, rfl, (hd _ _).1 hD⟩)
  | descend k h i0 z hz e hne hD =>
    obtain rfl := (hp _).1 hz
    exact .inr (.inr (.inl ⟨_, k, i0, rfl, h, e, hne, rfl, (hd _ _).1 hD⟩))
  | turn k h i0 hx' hL =>
    refine .inr (.inr (.inr (.inl ⟨_, k, i0, rfl, h, ((hp _).1 hx').symm, ?_, rfl, rfl⟩)))
    refine hL.imp (fun h => ⟨S.la.1 h.1, h.2⟩) ?_
    rintro ⟨a, ha, b', e⟩
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨i', b', (S.col_lead i').1 (by rw [e]; trivial), e⟩
  | upNext i0 h hG z hz e hD =>
    obtain rfl := (hp _).1 hz
    exact .inr (.inr (.inr (.inr ⟨i0, rfl, h, S.ga.1 hG, e, rfl, (hd _ _).1 hD⟩)))
  | _ => exact hc.elim

theorem allFr_unique {l l' : MC g μ} (h : AllFr (vis C) l) (h' : AllFr (vis C) l') : l = l' := by
  obtain ⟨i, hi⟩ := T.exists_frame
  exact (S.allFr.1 h i hi).symm.trans (S.allFr.1 h' i hi)

theorem not_allFr {l l' : MC g μ} (h : AllFr (vis C) l) (hne : l ≠ l') : ¬ AllFr (vis C) l' :=
  fun h' => hne (S.allFr_unique h h')
end Shape

/-- The configuration in which the frame class shows `f`, the leaders show `l`, leaders and groups are
at the coordinates `U`, and BLACK is at `B`. -/
def cfg (T : Crew n q g μ) (f l : MC g μ) (U : Fin n → ℂ) (B : Fin n → P) : Cf n g μ := fun i =>
  if (T.job i).isFrame then (T.sec i, f) else if T.job i = .black then (B i, .black)
  else (place T.c (T.sec i) (U i), if T.job i = .up false then l else T.job i)

section Cfg
variable {T : Crew n q g μ} {f l : MC g μ} {U : Fin n → ℂ} {B : Fin n → P} {i : Fin n}

theorem cfg_frame (h : (T.job i).isFrame) : cfg T f l U B i = (T.sec i, f) := by simp [cfg, h]
theorem cfg_black (h : T.job i = .black) : cfg T f l U B i = (B i, .black) := by
  simp [cfg, h, MC.isFrame]
theorem cfg_lead (h : T.job i = .up false) :
    cfg T f l U B i = (place T.c (T.sec i) (U i), l) := by simp [cfg, h, MC.isFrame]
theorem cfg_grp {j : Fin g} (h : T.job i = .grp j) :
    cfg T f l U B i = (place T.c (T.sec i) (U i), .grp j) := by simp [cfg, h, MC.isFrame]

theorem cfg_shape (hf : f.isFrame) (hl : l.isLead)
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q) :
    Shape T (cfg T f l U B) U where
  frame i h := by rw [cfg_frame h]; exact ⟨hf, rfl⟩
  lead i h := by rw [cfg_lead h]; exact ⟨hl, hU i (.inl h), rfl⟩
  grp i j h := by rw [cfg_grp h]; exact ⟨rfl, hU i (.inr ⟨j, h⟩), rfl⟩
  black i h := by rw [cfg_black h]

theorem Shape.eq_cfg {C : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W)
    (h1 : ∀ i, (T.job i).isFrame → (C i).2 = f)
    (h2 : ∀ i, T.job i = .up false → (C i).2 = l ∧ W i = U i)
    (h3 : ∀ i j, T.job i = .grp j → W i = U i) (h4 : ∀ i, T.job i = .black → (C i).1 = B i) :
    C = cfg T f l U B := by
  funext i
  rcases T.job_ok i with e | e | e | ⟨j, e⟩
  · rw [cfg_frame e]; exact Prod.ext (S.frame i e).2 (h1 i e)
  · rw [cfg_black e]; exact Prod.ext (h4 i e) (S.black i e)
  · rw [cfg_lead e, ← (h2 i e).2]; exact Prod.ext (S.lead i e).2.2 (h2 i e).1
  · rw [cfg_grp e, ← h3 i j e]; exact Prod.ext (S.grp i j e).2.2 (S.grp i j e).1

/-- On the way from one configuration to another one, every robot is in its sector. -/
theorem Shape.btw {C X C' : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W) (S' : Shape T X U)
    {A : Set (Fin n)} (h : Btw C A X C') : ∃ W', Shape T C' W' ∧ ∀ i, (C' i = C i ∧ W' i = W i) ∨
      (i ∈ A ∧ (C' i).2 = (X i).2 ∧ W' i ∈ segment ℝ (W i) (U i)) := by
  have key : ∀ i, ∃ w, ((T.job i = .up false ∨ ∃ j, T.job i = .grp j) → w ∈ Cone q ∧
      (C' i).1 = place T.c (T.sec i) w) ∧ ((C' i = C i ∧ w = W i) ∨
      (i ∈ A ∧ (C' i).2 = (X i).2 ∧ w ∈ segment ℝ (W i) (U i))) := by
    intro i
    have hsame : C' i = C i → ∃ w, ((T.job i = .up false ∨ ∃ j, T.job i = .grp j) → w ∈ Cone q ∧
        (C' i).1 = place T.c (T.sec i) w) ∧ ((C' i = C i ∧ w = W i) ∨
        (i ∈ A ∧ (C' i).2 = (X i).2 ∧ w ∈ segment ℝ (W i) (U i))) := fun e =>
      ⟨W i, fun hi => by rw [e]; exact S.at_place hi, .inl ⟨e, rfl⟩⟩
    by_cases hA : i ∈ A
    swap
    · exact hsame (h.1 i hA)
    rcases h.2 i hA with e | ⟨e1, e2⟩
    · exact hsame e
    by_cases hi : T.job i = .up false ∨ ∃ j, T.job i = .grp j
    · obtain ⟨a1, a2⟩ := S.at_place hi
      obtain ⟨b1, b2⟩ := S'.at_place hi
      rw [a2, b2] at e2
      obtain ⟨w, hw, e⟩ := place_segment e2
      exact ⟨w, fun _ => ⟨cone_segment T.two_le a1 b1 hw, e⟩, .inr ⟨hA, e1, hw⟩⟩
    · exact ⟨W i, fun h => absurd h hi, .inr ⟨hA, e1, left_mem_segment ℝ _ _⟩⟩
  choose W' h1 h2 using key
  refine ⟨W', ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi => ?_, fun i hi => ?_⟩, h2⟩
  · by_cases hA : i ∈ A
    · rcases h.2 i hA with e | ⟨e1, e2⟩
      · rw [e]; exact S.frame i hi
      · rw [(S.frame i hi).2, (S'.frame i hi).2, segment_same] at e2
        rw [e1]; exact ⟨(S'.frame i hi).1, e2⟩
    · rw [h.1 i hA]; exact S.frame i hi
  · refine ⟨?_, h1 i (.inl hi)⟩
    rcases h2 i with ⟨e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    · exact (S.lead i hi).1
    · exact (S'.lead i hi).1
  · refine ⟨?_, h1 i (.inr ⟨j, hi⟩)⟩
    rcases h2 i with ⟨e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    · exact (S.grp i j hi).1
    · exact (S'.grp i j hi).1
  · rcases h2 i with ⟨e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    · exact S.black i hi
    · exact S'.black i hi
end Cfg

/-! ### Plans for sequences with central and non-central patterns -/

/-- What the proofs need of a plan for the cores `S_i⁻`, when the leaders also show if the pattern is
central.  `ident` is weaker than `Plan.Good.occ_inj`: `occ` counts the similar patterns `S_i`, not the
similar cores. -/
structure Fits (p : Plan m g μ) (q : ℕ) (S : Fin m → Finset P) (cen : Fin m → Bool) : Prop where
  cen_iff : ∀ i, cen i = true ↔ Central (S i)
  tar_mem : ∀ i j, p.tar i j ∈ Cone q
  lead_mem : ∀ i, p.lead i ∈ Cone q
  dir_mem : p.dir ∈ Cone q
  dir_norm : ‖p.dir‖ = 1
  lane_inj : ∀ i i', p.lane (p.lead i) = p.lane (p.lead i') → p.lead i = p.lead i'
  lvl_inj : Function.Injective p.lvl
  below : ∀ i j, p.height (p.lead i) < p.lvl j
  tar_marks : ∀ i j, p.tar i j ∈ p.marks i
  ident : ∀ i i', cen i = cen i' → p.occ i = p.occ i' → p.lead i = p.lead i' →
    (∀ j, j.1 < p.used → p.tar i j = p.tar i' j) → i = i'
  forms : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ (core (S i)).image (rel (centroid (core (S i)))) =
    (Finset.range q ×ˢ p.marks i).image
      fun a => s * Complex.exp (2 * Real.pi * a.1 / q * Complex.I) * a.2

theorem Fits.above_mem {p : Plan m g μ} {S : Fin m → Finset P} {cen : Fin m → Bool}
    (F : Fits p q S cen) (hq : 2 ≤ q) (i j : Fin m) : p.above i j ∈ Cone q :=
  ConeSegments.above_mem F.dir_norm hq (F.lead_mem i) F.dir_mem (F.below i j)

/-- The coordinates: the leaders at `a`, group `j` at `G j`. -/
def cw (T : Crew n q g μ) (a : ℂ) (G : Fin g → ℂ) (i : Fin n) : ℂ :=
  match T.job i with
  | .grp j => G j
  | _ => a

section CW
variable {T : Crew n q g μ} {a : ℂ} {G : Fin g → ℂ} {i : Fin n}

theorem cw_lead (h : T.job i = .up false) : cw T a G i = a := by simp [cw, h]
theorem cw_grp {j : Fin g} (h : T.job i = .grp j) : cw T a G i = G j := by simp [cw, h]
theorem cw_mem (ha : a ∈ Cone q) (hG : ∀ j, G j ∈ Cone q) :
    ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → cw T a G i ∈ Cone q := by
  rintro i (h | ⟨j, h⟩)
  · rw [cw_lead h]; exact ha
  · rw [cw_grp h]; exact hG j
end CW

/-! ### The phases -/

section Phases
variable {p : ℕ → Plan m g μ} {cen : Fin m → Bool} {h : ℕ → GS n (Fintype.card (MC g μ))}
  {T : Crew n q g μ} {S : Fin m → Finset P}

/-- From `C` the run comes to `X`. -/
def Reach (h : ℕ → GS n (Fintype.card (MC g μ))) (C X : Cf n g μ) : Prop :=
  ∀ t, At h t (enc C) → ∃ t' ≥ t, At h t' (enc X)

/-- **The frame class changes its colour** from `f` to `f'`, and nothing else happens. -/
theorem frame_phase (hg : Run (mrule p cen) h) (hf : Fair h) {f f' l : MC g μ} {U : Fin n → ℂ}
    {B : Fin n → P} (h1 : f.isFrame) (h2 : f'.isFrame) (hl : l.isLead)
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (H : ∀ C', Shape T C' U → (∀ i, ¬ (T.job i).isFrame → C' i = cfg T f l U B i) →
      (∀ i, (T.job i).isFrame → (C' i).2 = f ∨ (C' i).2 = f') →
      (¬ AllFr (vis C') f') → (∀ i, ¬ (T.job i).isFrame → Rests p cen C' i) ∧
      ∀ i, (T.job i).isFrame → ((C' i).2 = f → (∃ l D, Act p cen C' i l D) ∧
        ∀ l D, Act p cen C' i l D → l = f') ∧
        ((C' i).2 = f' → ∀ l D, Act p cen C' i l D → l = f')) :
    Reach h (cfg T f l U B) (cfg T f' l U B) := by
  intro t ht
  have hoff : ∀ i, ¬ (T.job i).isFrame → cfg T f' l U B i = cfg T f l U B i :=
    fun i hi => by simp [cfg, hi]
  refine go hg hf {i | (T.job i).isFrame} hoff (fun C' hB hne => ?_) ht
  have S0 := cfg_shape (B := B) h1 hl hU
  have S1 := cfg_shape (B := B) h2 hl hU
  obtain ⟨W', S', hc⟩ := S0.btw S1 hB
  have hW : W' = U := funext fun i => by
    rcases hc i with ⟨-, e⟩ | ⟨-, -, e⟩
    · exact e
    · rw [segment_same] at e; exact e
  subst hW
  have hn : ¬ AllFr (vis C') f' := fun h => hne (by
    refine S'.eq_cfg (S'.allFr.1 h) (fun i hi => ⟨?_, rfl⟩) (fun _ _ _ => rfl) fun i hi => ?_
    · rw [hB.1 i (fun h : (T.job i).isFrame => by rw [hi] at h; exact h), cfg_lead hi]
    · rw [hB.1 i (fun h : (T.job i).isFrame => by rw [hi] at h; exact h), cfg_black hi])
  have hcol : ∀ i, (T.job i).isFrame → (C' i).2 = f ∨ (C' i).2 = f' := fun i hi => by
    rcases hc i with ⟨e, -⟩ | ⟨-, e, -⟩ <;> rw [e, cfg_frame hi]
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨a1, a2⟩ := H C' S' hB.1 hcol hn
  refine ⟨a1, fun i hi => ?_⟩
  have hi : (T.job i).isFrame := hi
  obtain ⟨b1, b2⟩ := a2 i hi
  rw [cfg_frame hi]
  have hpos := (S'.frame i hi).2
  refine ⟨fun l D hA => ⟨?_, .inl ((S'.act_frame hi hA).1.trans hpos)⟩, ?_⟩
  · exact (hcol i hi).elim (fun e => (b1 e).2 l D hA) fun e => b2 e l D hA
  · exact (hcol i hi).elim (fun e => .inl (b1 e).1) fun e => .inr (Prod.ext hpos e)

/-- **Leaders, groups or BLACK move** while the frame class shows `f`. -/
theorem move_phase (hg : Run (mrule p cen) h) (hf : Fair h) {f l l' : MC g μ} {U U' : Fin n → ℂ}
    {B B' : Fin n → P} (h1 : f.isFrame) (hl : l.isLead) (hl' : l'.isLead)
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (hU' : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U' i ∈ Cone q)
    (A : Set (Fin n)) (hA : ∀ i ∈ A, ¬ (T.job i).isFrame)
    (hX : ∀ i ∉ A, cfg T f l' U' B' i = cfg T f l U B i)
    (H : ∀ C' W', Shape T C' W' → AllFr (vis C') f → (∀ i, (C' i = cfg T f l U B i ∧ W' i = U i) ∨
      (i ∈ A ∧ (C' i).2 = (cfg T f l' U' B' i).2 ∧ W' i ∈ segment ℝ (U i) (U' i))) →
      C' ≠ cfg T f l' U' B' → (∀ i ∉ A, Rests p cen C' i) ∧
        ∀ i ∈ A, Aims p cen C' i (cfg T f l' U' B' i)) :
    Reach h (cfg T f l U B) (cfg T f l' U' B') := by
  intro t ht
  refine go hg hf A hX (fun C' hB hne => ?_) ht
  obtain ⟨W', S', hc⟩ := (cfg_shape (B := B) h1 hl hU).btw (cfg_shape (B := B') h1 hl' hU') hB
  refine H C' W' S' (S'.allFr.2 fun i hi => ?_) hc hne
  rw [hB.1 i fun h => hA i h hi, cfg_frame hi]

theorem Crew.Full.exists_lead {u : ℕ} (hT : T.Full u) : ∃ i, T.job i = .up false := by
  obtain ⟨i, -⟩ := T.blacks
  obtain ⟨j, hj, -⟩ := hT.1 _ (T.sec_mem i)
  exact ⟨j, hj⟩

/-- The groups, the lane of the leaders, their bit and the colour of the frame tell the pattern. -/
theorem Fits.which {pl : Plan m g μ} (F : Fits pl q S cen) (hT : T.Full pl.used) {W : Fin n → ℂ}
    {i i' : Fin m} (h1 : ∀ k j, T.job k = .grp j → W k = pl.tar i j)
    (h2 : ∀ k j, T.job k = .grp j → W k = pl.tar i' j) (hl : pl.lane (pl.lead i) = pl.lane (pl.lead i'))
    (hc : cen i = cen i') (ho : pl.occ i = pl.occ i') : i = i' := by
  refine F.ident i i' hc ho (F.lane_inj _ _ hl) fun j hj => ?_
  obtain ⟨k, -⟩ := T.blacks
  obtain ⟨r, hr, -⟩ := hT.2 j hj _ (T.sec_mem k)
  exact (h1 r j hr).symm.trans (h2 r j hr)

/-- A robot of the frame class has a colour that is not `f`: the class does not show `f`. -/
theorem Shape.no {C : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W) {f f' : MC g μ}
    (h : ∀ i, (T.job i).isFrame → (C i).2 = f ∨ (C i).2 = f') {x : MC g μ} (h1 : f ≠ x)
    (h2 : f' ≠ x) : ¬ AllFr (vis C) x := fun hx => by
  obtain ⟨i, hi⟩ := T.exists_frame
  have := S.allFr.1 hx i hi
  rcases h i hi with e | e
  · exact h1 (e.symm.trans this)
  · exact h2 (e.symm.trans this)

theorem job_ne {i : Fin n} : (T.job i = .up false → ¬ (T.job i).isFrame) ∧
    (T.job i = .black → ¬ (T.job i).isFrame) ∧ ∀ j, T.job i = .grp j → ¬ (T.job i).isFrame := by
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun j h h' => ?_⟩ <;> rw [h] at h' <;> exact h'

/-- BLACK has nothing to do: neither the start nor the end of a pattern is shown, or it is already
where it should be. -/
theorem Shape.rest_black {C : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W) {i : Fin n}
    (hi : T.job i = .black)
    (h1 : AllFr (vis C) (.two false) ∨ AllFr (vis C) .form → (C i).1 = T.c)
    (h2 : (AllFr (vis C) (.two true) ∨ ∃ k i0, AllFr (vis C) (.done k) ∧
      ∀ i, T.job i = .up false → (C i).2 = .down false ∧ W i = (p q).lead i0) → (C i).1 ∈ T.K) :
    Rests p cen C i := by
  intro l D hA
  obtain ⟨e, h | ⟨h, h', h''⟩⟩ := S.act_black hi hA
  · exact ⟨e.trans (S.black i hi).symm, h.2.trans (h1 h.1).symm⟩
  · exact ⟨e.trans (S.black i hi).symm, (Crew.ray_eq (h2 h) h' h'').symm⟩

theorem Shape.rest_grp {C : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W) {i : Fin n} {j : Fin g}
    (hi : T.job i = .grp j) (h : ¬ AllFr (vis C) .form) : Rests p cen C i := fun _ _ hA =>
  absurd (S.act_grp hi hA).2.1 h

section
variable (F : Fits (p q) q S cen) (hT : T.Full (p q).used)
include F

/-- First signal: the leaders go to the level of the first pattern. -/
theorem phase_init (hg : Run (mrule p cen) h) (hf : Fair h) {U U' : Fin n → ℂ} {B : Fin n → P}
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (h1 : ∀ i, T.job i = .up false → U' i = (p q).above (p q).first (p q).first)
    (h2 : ∀ i, T.job i ≠ .up false → U' i = U i) :
    Reach h (cfg T .init (.up false) U B) (cfg T .init (.up false) U' B) := by
  have hU' : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U' i ∈ Cone q := fun i hi => by
    by_cases e : T.job i = .up false
    · rw [h1 i e]; exact F.above_mem T.two_le _ _
    · rw [h2 i e]; exact hU i hi
  refine move_phase hg hf trivial trivial trivial hU hU' {i | T.job i = .up false}
    (fun i hi => job_ne.1 hi)
    (fun i (hi : ¬ T.job i = .up false) => by simp [cfg, hi, h2 i hi]) fun C' W' S' hF hc hne => ?_
  have col : ∀ i, T.job i = .up false → (C' i).2 = .up false := fun i hi => by
    rcases hc i with ⟨e, -⟩ | ⟨-, e, -⟩ <;> rw [e, cfg_lead hi]
  have oth : ∀ i, T.job i ≠ .up false → C' i = cfg T .init (.up false) U B i ∧ W' i = U i :=
    fun i hi => (hc i).resolve_right fun h => hi h.1
  have hnot : ¬ ∀ i, T.job i = .up false → W' i = (p q).above (p q).first (p q).first := fun h' =>
    hne (S'.eq_cfg (S'.allFr.1 hF) (fun i hi => ⟨col i hi, by rw [h' i hi, h1 i hi]⟩)
      (fun i j hi => by
        have hi' : T.job i ≠ .up false := by rw [hi]; simp
        rw [h2 i hi']; exact (oth i hi').2)
      fun i hi => by rw [(oth i (by rw [hi]; simp)).1, cfg_black hi])
  constructor
  · intro i hi
    rcases T.job_ok i with e | e | e | ⟨j, e⟩
    · intro l D hA
      have hci := S'.allFr.1 hF i e
      obtain ⟨-, h' | h' | h' | h' | ⟨_, h', _⟩⟩ := S'.act_frame e hA
      · rw [hci] at h'; cases h'.1
      · rw [hci] at h'; cases h'.1
      · exact absurd (fun i hi => (h'.2.2 i hi).2) hnot
      · rw [hci] at h'; cases h'.1
      · rw [hci] at h'; cases h'
    · refine S'.rest_black e (fun h' => ?_) fun h' => ?_
      · rcases h' with h' | h' <;> exact absurd h' (S'.not_allFr hF (by simp))
      · rcases h' with h' | ⟨k, i0, h', _⟩ <;> exact absurd h' (S'.not_allFr hF (by simp))
    · exact absurd e hi
    · exact S'.rest_grp e (S'.not_allFr hF (by simp))
  · intro i hi
    have hi : T.job i = .up false := hi
    have hd := fun D => S'.dest (.inl hi) (w := (p q).above (p q).first (p q).first) (D := D)
    rw [cfg_lead hi, h1 i hi]
    refine ⟨fun l D hA => ?_, .inl ⟨.up false, place T.c (T.sec i) ((p q).above (p q).first (p q).first), S'.act_iff.2 ?_⟩⟩
    · rcases S'.act_lead hi hA with ⟨_, _, e1, e2⟩ | ⟨h', _⟩ | ⟨b, k, i0, _, h', _⟩ |
        ⟨b, k, i0, _, h', _⟩ | ⟨i0, _, h', _⟩
      · exact ⟨e1, .inl e2⟩
      all_goals exact absurd h' (S'.not_allFr hF (by simp))
    · rw [col i hi]; exact .upInit hF ((hd _).2 rfl)

include hT
omit F in
/-- The frame class shows `form` as soon as the first signal is complete. -/
theorem phase_start (hg : Run (mrule p cen) h) (hf : Fair h) {U : Fin n → ℂ} {B : Fin n → P}
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (hL : ∀ i, T.job i = .up false → U i = (p q).above (p q).first (p q).first) :
    Reach h (cfg T .init (.up false) U B) (cfg T .form (.up false) U B) := by
  refine frame_phase hg hf trivial trivial trivial hU fun C' S' hC hcol hn => ?_
  have lead : ∀ i, T.job i = .up false → C' i = (place T.c (T.sec i) (U i), .up false) :=
    fun i hi => by rw [hC i (job_ne.1 hi), cfg_lead hi]
  obtain ⟨r, hr⟩ := hT.exists_lead
  constructor
  · intro i hi
    rcases T.job_ok i with e | e | e | ⟨j, e⟩
    · exact absurd e hi
    · refine S'.rest_black e (fun h' => ?_) fun h' => ?_
      · rcases h' with h' | h'
        · exact absurd h' (S'.no hcol (by simp) (by simp))
        · exact absurd h' hn
      · rcases h' with h' | ⟨k, i0, h', _⟩ <;> exact absurd h' (S'.no hcol (by simp) (by simp))
    · intro l D hA
      rcases S'.act_lead e hA with ⟨_, _, e1, e2⟩ | ⟨h', _⟩ | ⟨b, k, i0, _, h', _⟩ |
        ⟨b, k, i0, _, h', _⟩ | ⟨i0, _, h', _⟩
      · rw [lead i e]; rw [hL i e]; exact ⟨e1, e2⟩
      · exact absurd h' hn
      all_goals exact absurd h' (S'.no hcol (by simp) (by simp))
    · exact S'.rest_grp e hn
  · intro i hi
    refine ⟨fun e => ⟨⟨.form, (C' i).1, S'.act_iff.2 ?_⟩, fun l D hA => ?_⟩, fun e l D hA => ?_⟩
    · rw [e]
      exact .initForm S'.noOff (S'.la.2 fun i hi => ⟨by rw [lead i hi], hL i hi⟩)
    · obtain ⟨-, h' | h' | h' | h' | ⟨_, h', _⟩⟩ := S'.act_frame hi hA
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · exact h'.2.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'
    · obtain ⟨-, h' | h' | h' | ⟨_, i0, _, h', _⟩ | ⟨_, h', _⟩⟩ := S'.act_frame hi hA
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · have := (h' r hr).1; rw [lead r hr] at this; cases this
      · rw [e] at h'; cases h'

include F
/-- **Formation**: the leaders cross at level `i`, the groups go to their places, and BLACK goes to
the centre. -/
theorem phase_form (hg : Run (mrule p cen) h) (hf : Fair h) (i : Fin m) {b : Bool} {U : Fin n → ℂ}
    {B : Fin n → P} (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (hL : ∀ k, T.job k = .up false → (p q).height (U k) = (p q).lvl i) :
    Reach h (cfg T .form (.up b) U B)
      (cfg T .form (.down (cen i)) (cw T ((p q).above i i) ((p q).tar i)) fun _ => T.c) := by
  refine move_phase hg hf trivial trivial trivial hU
    (cw_mem (F.above_mem T.two_le _ _) (F.tar_mem i)) {i | ¬ (T.job i).isFrame} (fun i hi => hi)
    (fun i hi => ?_) fun C' W' S' hF hc hne => ?_
  · have hi : (T.job i).isFrame := not_not.1 hi
    rw [cfg_frame hi, cfg_frame hi]
  obtain ⟨r, hr⟩ := hT.exists_lead
  have hgt : ∀ k, T.job k = .up false → (p q).height (W' k) = (p q).lvl i := fun k hk => by
    rcases hc k with ⟨_, e⟩ | ⟨_, _, e⟩
    · rw [e]; exact hL k hk
    · rw [cw_lead hk] at e
      rw [height_segment _ e (by rw [hL k hk, height_above F.dir_norm]), hL k hk]
  have lvl : ∀ {i0}, (p q).height (W' r) = (p q).lvl i0 → i0 = i := fun h' =>
    F.lvl_inj (h'.symm.trans (hgt r hr))
  constructor
  · intro k hk
    have hk : (T.job k).isFrame := not_not.1 hk
    have hck := S'.allFr.1 hF k hk
    intro l D hA
    obtain ⟨-, h' | h' | h' | ⟨_, i0, _, a1, a2, a3⟩ | ⟨_, h', _⟩⟩ := S'.act_frame hk hA
    · rw [hck] at h'; cases h'.1
    · rw [hck] at h'; cases h'.1
    · rw [hck] at h'; cases h'.1
    · obtain rfl := lvl (i0 := i0) (by rw [(a1 r hr).2, height_above F.dir_norm])
      refine absurd (S'.eq_cfg (S'.allFr.1 hF) (fun i hi => ?_) (fun k j hk => ?_) a3) hne
      · rw [cw_lead hi]; exact a1 i hi
      · rw [cw_grp hk]; exact a2 k j hk
    · rw [hck] at h'; cases h'
  · intro k hk
    rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · exact absurd e hk
    · rw [cfg_black e]
      refine ⟨fun l D hA => ?_, .inl ⟨.black, centroid (fr (vis C')), S'.act_iff.2 ?_⟩⟩
      · obtain ⟨e1, ⟨_, e2⟩ | ⟨h' | ⟨_, i0, h', _⟩, _⟩⟩ := S'.act_black e hA
        · exact ⟨e1, .inl e2⟩
        all_goals exact absurd h' (S'.not_allFr hF (by simp))
      · rw [S'.black k e]
        exact .home (by rw [S'.fr_eq]; exact ⟨_, T.sec_mem k⟩) (.inr hF)
    · rw [cfg_lead e, cw_lead e]
      refine ⟨fun l D hA => ?_, .inl ⟨.down (cen i), _, S'.act_iff.2 (.cross (S'.lead k e).1 hF i _
        ((S'.pl (.inl e)).2 rfl) (hgt k e) ((S'.dest (.inl e)).2 rfl))⟩⟩
      rcases S'.act_lead e hA with ⟨h', _⟩ | ⟨_, i0, e1, e2, e3⟩ | ⟨b, k, i0, _, h', _⟩ |
        ⟨b, k, i0, _, h', _⟩ | ⟨i0, _, h', _⟩
      · exact absurd h' (S'.not_allFr hF (by simp))
      · obtain rfl : i0 = i := F.lvl_inj (e1.symm.trans (hgt k e))
        exact ⟨e2, .inl e3⟩
      all_goals exact absurd h' (S'.not_allFr hF (by simp))
    · rw [cfg_grp e, cw_grp e]
      refine ⟨fun l D hA => ?_, .inl ⟨.grp j, place T.c (T.sec k) ((p q).tar i j), S'.act_iff.2 ?_⟩⟩
      · obtain ⟨e1, _, i0, e2, e3⟩ := S'.act_grp e hA
        obtain rfl := lvl (e2 r hr)
        exact ⟨e1, .inl e3⟩
      · rw [(S'.grp k j e).1]
        refine .group j hF i (all_vis.2 fun i' hi' => ?_) ((S'.dest (.inr ⟨j, e⟩)).2 rfl)
        have hi' := (S'.col_lead i').1 hi'
        exact ⟨_, (S'.pl (.inl hi')).2 rfl, hgt i' hi'⟩

/-- The frame class shows `done` when all others are there. -/
theorem phase_done (hg : Run (mrule p cen) h) (hf : Fair h) (i : Fin m) :
    Reach h (cfg T .form (.down (cen i)) (cw T ((p q).above i i) ((p q).tar i)) fun _ => T.c)
      (cfg T (.done ((p q).occ i)) (.down (cen i)) (cw T ((p q).above i i) ((p q).tar i))
        fun _ => T.c) := by
  refine frame_phase hg hf trivial trivial trivial
    (cw_mem (F.above_mem T.two_le _ _) (F.tar_mem i)) fun C' S' hC hcol hn => ?_
  have lead : ∀ k, T.job k = .up false →
      C' k = (place T.c (T.sec k) ((p q).above i i), .down (cen i)) :=
    fun k hk => by rw [hC k (job_ne.1 hk), cfg_lead hk, cw_lead hk]
  have done : ∀ {k}, AllFr (vis C') (.done k) → k = (p q).occ i := fun h' => by
    by_contra hk
    exact S'.no hcol (by simp) (by simpa using Ne.symm hk) h'
  have hh : (p q).height ((p q).above i i) = (p q).lvl i := height_above F.dir_norm i i
  obtain ⟨r, hr⟩ := hT.exists_lead
  constructor
  · intro k hk
    rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · exact absurd e hk
    · refine S'.rest_black e (fun _ => by rw [hC k hk, cfg_black e]) fun h' => ?_
      rcases h' with h' | ⟨k, i0, h', _⟩
      · exact absurd h' (S'.no hcol (by simp) (by simp))
      · rw [done h'] at h'; exact absurd h' hn
    · intro l D hA
      rcases S'.act_lead e hA with ⟨h', _⟩ | ⟨_, i0, e1, e2, e3⟩ | ⟨b, k, i0, _, h', _⟩ |
        ⟨b, k, i0, _, h', _⟩ | ⟨i0, _, h', _⟩
      · exact absurd h' (S'.no hcol (by simp) (by simp))
      · rw [cw_lead e, hh] at e1
        obtain rfl := F.lvl_inj e1
        rw [lead k e]; exact ⟨e2, e3⟩
      all_goals · rw [done h'] at h'; exact absurd h' hn
    · intro l D hA
      obtain ⟨e1, _, i0, e2, e3⟩ := S'.act_grp e hA
      have e2 := e2 r hr
      rw [cw_lead hr, hh] at e2
      obtain rfl := F.lvl_inj e2
      rw [hC k hk, cfg_grp e, cw_grp e]; exact ⟨e1, e3⟩
  · intro k hk
    refine ⟨fun e => ⟨⟨.done ((p q).occ i), (C' k).1, S'.act_iff.2 ?_⟩, fun l D hA => ?_⟩,
      fun e l D hA => ?_⟩
    · rw [e]
      refine .formDone i S'.noOff (S'.la.2 fun i hi => ⟨by rw [lead i hi], cw_lead hi⟩)
        (S'.ga.2 fun i j hi => cw_grp hi) (S'.home.2 fun i hi => ?_)
      rw [hC i (job_ne.2.1 hi), cfg_black hi]
    · obtain ⟨-, h' | h' | h' | ⟨_, i0, e1, a1, _⟩ | ⟨_, h', _⟩⟩ := S'.act_frame hk hA
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · have e2 := congrArg (p q).height (a1 r hr).2
        rw [cw_lead hr, hh, height_above F.dir_norm] at e2
        obtain rfl := F.lvl_inj e2
        exact e1
      · rw [e] at h'; cases h'
    · obtain ⟨-, h' | h' | h' | h' | ⟨i0, _, _, _, a1⟩⟩ := S'.act_frame hk hA
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · have := (a1 r hr).1; rw [lead r hr] at this; cases this

/-- The leaders go down their lane. -/
theorem phase_down (hg : Run (mrule p cen) h) (hf : Fair h) (i : Fin m) :
    Reach h (cfg T (.done ((p q).occ i)) (.down (cen i)) (cw T ((p q).above i i) ((p q).tar i))
        fun _ => T.c)
      (cfg T (.done ((p q).occ i)) (.down (cen i)) (cw T ((p q).lead i) ((p q).tar i))
        fun _ => T.c) := by
  refine move_phase hg hf trivial trivial trivial (cw_mem (F.above_mem T.two_le _ _) (F.tar_mem i))
    (cw_mem (F.lead_mem i) (F.tar_mem i)) {k | T.job k = .up false} (fun k hk => job_ne.1 hk)
    (fun k (hk : ¬ T.job k = .up false) => ?_) fun C' W' S' hF hc hne => ?_
  · rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · rw [cfg_frame e, cfg_frame e]
    · rw [cfg_black e, cfg_black e]
    · exact absurd e hk
    · rw [cfg_grp e, cfg_grp e, cw_grp e, cw_grp e]
  have col : ∀ k, T.job k = .up false → (C' k).2 = .down (cen i) := fun k hk => by
    rcases hc k with ⟨e, _⟩ | ⟨_, e, _⟩ <;> rw [e, cfg_lead hk]
  have lane : ∀ k, T.job k = .up false → (p q).lane (W' k) = (p q).lane ((p q).lead i) :=
    fun k hk => by
      rcases hc k with ⟨_, e⟩ | ⟨_, _, e⟩
      · rw [e, cw_lead hk, lane_above F.dir_norm]
      · rw [cw_lead hk, cw_lead hk] at e
        rw [lane_segment _ e (lane_above F.dir_norm i i), lane_above F.dir_norm]
  have oth : ∀ k, T.job k ≠ .up false → C' k = _ ∧ W' k = _ :=
    fun k hk => (hc k).resolve_right fun h => hk h.1
  have hnot : ∀ i0, ¬ ∀ k, T.job k = .up false → W' k = (p q).lead i0 := fun i0 h' => by
    obtain ⟨r, hr⟩ := hT.exists_lead
    have e0 : (p q).lead i0 = (p q).lead i := F.lane_inj _ _ (by rw [← h' r hr, lane r hr])
    refine hne (S'.eq_cfg (S'.allFr.1 hF) (fun k hk => ⟨col k hk, by rw [h' k hk, e0, cw_lead hk]⟩)
      (fun k j hk => ?_) fun k hk => by rw [(oth k (by rw [hk]; simp)).1, cfg_black hk])
    rw [(oth k (by rw [hk]; simp)).2, cw_grp hk, cw_grp hk]
  obtain ⟨r, hr⟩ := hT.exists_lead
  constructor
  · intro k hk
    rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · intro l D hA
      have hck := S'.allFr.1 hF k e
      obtain ⟨-, h' | h' | h' | h' | ⟨i0, _, _, _, a1⟩⟩ := S'.act_frame e hA
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · have := (a1 r hr).1; rw [col r hr] at this; cases this
    · refine S'.rest_black e (fun h' => ?_) fun h' => ?_
      · rcases h' with h' | h' <;> exact absurd h' (S'.not_allFr hF (by simp))
      · rcases h' with h' | ⟨_, i0, _, h'⟩
        · exact absurd h' (S'.not_allFr hF (by simp))
        · exact absurd (fun k hk => (h' k hk).2) (hnot i0)
    · exact absurd e hk
    · exact S'.rest_grp e (S'.not_allFr hF (by simp))
  · intro k hk
    have hk : T.job k = .up false := hk
    rw [cfg_lead hk, cw_lead hk]
    refine ⟨fun l D hA => ?_, ?_⟩
    · rcases S'.act_lead hk hA with ⟨h', _⟩ | ⟨h', _⟩ | ⟨b, _, i0, e1, _, e2, _, e3, e4⟩ |
        ⟨b, _, i0, _, _, _, ⟨a1, _⟩ | ⟨r', b', a1, a2⟩, _⟩ | ⟨i0, h', _⟩
      · exact absurd h' (S'.not_allFr hF (by simp))
      · exact absurd h' (S'.not_allFr hF (by simp))
      · rw [col k hk] at e1
        rw [lane k hk] at e2
        rw [← F.lane_inj _ _ e2] at e4
        exact ⟨e3.trans e1.symm, .inl e4⟩
      · exact absurd (fun k hk => (a1 k hk).2) (hnot i0)
      · rw [col r' a1] at a2; cases a2
      · rw [col k hk] at h'; cases h'
    · by_cases e : W' k = (p q).lead i
      · exact .inr (Prod.ext (by rw [(S'.lead k hk).2.2, e]) (col k hk))
      · refine .inl ⟨.down (cen i), place T.c (T.sec k) ((p q).lead i), S'.act_iff.2 ?_⟩
        rw [col k hk]
        exact .descend _ hF i _ ((S'.pl (.inl hk)).2 rfl) (lane k hk) e ((S'.dest (.inl hk)).2 rfl)

/-- **The next signal**: the leaders turn and go up their lane.  BLACK stays where the pattern needs
it. -/
theorem phase_up (hg : Run (mrule p cen) h) (hf : Fair h) (i : Fin m) {B : Fin n → P}
    (hB : (cen i = true → ∀ k, T.job k = .black → B k = T.c) ∧
      (cen i = false → ∀ k, T.job k = .black → B k ∈ T.K)) :
    Reach h (cfg T (.done ((p q).occ i)) (.down (cen i)) (cw T ((p q).lead i) ((p q).tar i)) B)
      (cfg T (.done ((p q).occ i)) (.up (cen i))
        (cw T ((p q).above i ((p q).nxt i)) ((p q).tar i)) B) := by
  refine move_phase hg hf trivial trivial trivial (cw_mem (F.lead_mem i) (F.tar_mem i))
    (cw_mem (F.above_mem T.two_le _ _) (F.tar_mem i)) {k | T.job k = .up false}
    (fun k hk => job_ne.1 hk) (fun k (hk : ¬ T.job k = .up false) => ?_) fun C' W' S' hF hc hne => ?_
  · rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · rw [cfg_frame e, cfg_frame e]
    · rw [cfg_black e, cfg_black e]
    · exact absurd e hk
    · rw [cfg_grp e, cfg_grp e, cw_grp e, cw_grp e]
  have col : ∀ k, T.job k = .up false → ((C' k).2 = .down (cen i) ∧ W' k = (p q).lead i) ∨
      (C' k).2 = .up (cen i) := fun k hk => by
    rcases hc k with ⟨e, e'⟩ | ⟨_, e, _⟩
    · exact .inl ⟨by rw [e, cfg_lead hk], by rw [e', cw_lead hk]⟩
    · exact .inr (by rw [e, cfg_lead hk])
  have lane : ∀ k, T.job k = .up false → (p q).lane (W' k) = (p q).lane ((p q).lead i) :=
    fun k hk => by
      rcases hc k with ⟨_, e⟩ | ⟨_, _, e⟩
      · rw [e, cw_lead hk]
      · rw [cw_lead hk, cw_lead hk] at e
        exact lane_segment _ e (lane_above F.dir_norm i _).symm
  have oth : ∀ k, T.job k ≠ .up false → C' k = _ ∧ W' k = _ :=
    fun k hk => (hc k).resolve_right fun h => hk h.1
  have grps : ∀ k j, T.job k = .grp j → W' k = (p q).tar i j := fun k j hk => by
    rw [(oth k (by rw [hk]; simp)).2, cw_grp hk]
  have blk : ∀ k, T.job k = .black → (C' k).1 = B k := fun k hk => by
    rw [(oth k (by rw [hk]; simp)).1, cfg_black hk]
  obtain ⟨r, hr⟩ := hT.exists_lead
  have bit : ∀ {k b}, T.job k = .up false → (C' k).2 = .up b → b = cen i := fun {k b} hk e => by
    rcases col k hk with ⟨e', _⟩ | e' <;> rw [e] at e' <;> cases e'
    rfl
  have bit' : ∀ {k b}, T.job k = .up false → (C' k).2 = .down b → b = cen i := fun {k b} hk e => by
    rcases col k hk with ⟨e', _⟩ | e' <;> rw [e] at e' <;> cases e'
    rfl
  have occ : ∀ {i0}, AllFr (vis C') (.done ((p q).occ i0)) → (p q).occ i0 = (p q).occ i :=
    fun h' => by simpa using S'.allFr_unique h' hF
  constructor
  · intro k hk
    rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · intro l D hA
      have hck := S'.allFr.1 hF k e
      obtain ⟨-, h' | h' | h' | h' | ⟨i0, e1, _, a1, a2⟩⟩ := S'.act_frame e hA
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · have e2 : (p q).occ i = (p q).occ i0 := by rw [hck] at e1; simpa using e1
        have e3 : (p q).lane ((p q).lead i0) = (p q).lane ((p q).lead i) := by
          rw [← lane r hr, (a2 r hr).2, lane_above F.dir_norm]
        obtain rfl := F.which hT a1 grps e3 (bit hr (a2 r hr).1) e2.symm
        refine absurd (S'.eq_cfg (S'.allFr.1 hF) (fun k hk => ?_) (fun k j hk => ?_) blk) hne
        · rw [cw_lead hk]; exact a2 k hk
        · rw [cw_grp hk]; exact a1 k j hk
    · refine S'.rest_black e (fun h' => ?_) fun h' => ?_
      · rcases h' with h' | h' <;> exact absurd h' (S'.not_allFr hF (by simp))
      · rcases h' with h' | ⟨_, i0, _, h'⟩
        · exact absurd h' (S'.not_allFr hF (by simp))
        · rw [blk k e]; exact hB.2 (bit' hr (h' r hr).1).symm k e
    · exact absurd e hk
    · exact S'.rest_grp e (S'.not_allFr hF (by simp))
  · intro k hk
    have hk : T.job k = .up false := hk
    rw [cfg_lead hk, cw_lead hk]
    refine ⟨fun l D hA => ?_, .inl ⟨.up (cen i), ?_⟩⟩
    · rcases S'.act_lead hk hA with ⟨h', _⟩ | ⟨h', _⟩ | ⟨b, _, i0, e1, _, e2, e3, _⟩ |
        ⟨b, _, i0, e1, _, _, _, e2, e3⟩ | ⟨i0, e1, h', a1, e2, e3, e4⟩
      · exact absurd h' (S'.not_allFr hF (by simp))
      · exact absurd h' (S'.not_allFr hF (by simp))
      · rcases col k hk with ⟨_, e'⟩ | e'
        · rw [lane k hk] at e2
          exact absurd (e'.trans (F.lane_inj _ _ e2)) e3
        · rw [e1] at e'; cases e'
      · obtain rfl := bit' hk e1
        exact ⟨e2, .inr ⟨by rw [e1]; simp, e3⟩⟩
      · obtain rfl := F.which hT a1 grps (by rw [← e2, lane k hk]) (bit hk e1) (occ h')
        exact ⟨e3, .inl e4⟩
    · rcases col k hk with ⟨e1, e2⟩ | e1
      · refine ⟨(C' k).1, S'.act_iff.2 ?_⟩
        rw [e1]
        refine .turn _ hF i ((S'.pl (.inl hk)).2 e2.symm) ?_
        by_cases hup : ∃ k', T.job k' = .up false ∧ (C' k').2 = .up (cen i)
        · obtain ⟨k', _, e'⟩ := hup
          exact .inr ⟨_, Finset.mem_image_of_mem C' (Finset.mem_univ k'), _, e'⟩
        · refine .inl ⟨S'.la.2 fun k' hk' => (col k' hk').resolve_right fun e' => hup ⟨k', hk', e'⟩,
            fun hb => S'.home.2 fun k' hk' => ?_, fun hb => S'.out.2 fun k' hk' => ?_⟩
          · rw [blk k' hk']; exact hB.1 hb k' hk'
          · rw [blk k' hk']; exact hB.2 hb k' hk'
      · refine ⟨place T.c (T.sec k) ((p q).above i ((p q).nxt i)), S'.act_iff.2 ?_⟩
        rw [e1]
        exact .upNext i hF (S'.ga.2 grps) _ ((S'.pl (.inl hk)).2 rfl) (lane k hk)
          ((S'.dest (.inl hk)).2 rfl)

/-- The frame class shows `form` when the next signal is complete. -/
theorem phase_next (hg : Run (mrule p cen) h) (hf : Fair h) (i : Fin m) {B : Fin n → P} :
    Reach h (cfg T (.done ((p q).occ i)) (.up (cen i))
        (cw T ((p q).above i ((p q).nxt i)) ((p q).tar i)) B)
      (cfg T .form (.up (cen i)) (cw T ((p q).above i ((p q).nxt i)) ((p q).tar i)) B) := by
  refine frame_phase hg hf trivial trivial trivial
    (cw_mem (F.above_mem T.two_le _ _) (F.tar_mem i)) fun C' S' hC hcol hn => ?_
  have lead : ∀ k, T.job k = .up false →
      C' k = (place T.c (T.sec k) ((p q).above i ((p q).nxt i)), .up (cen i)) :=
    fun k hk => by rw [hC k (job_ne.1 hk), cfg_lead hk, cw_lead hk]
  obtain ⟨r, hr⟩ := hT.exists_lead
  have grps : ∀ k j, T.job k = .grp j → cw T ((p q).above i ((p q).nxt i)) ((p q).tar i) k =
      (p q).tar i j := fun k j hk => cw_grp hk
  have which : ∀ {i0}, (∀ k j, T.job k = .grp j → cw T ((p q).above i ((p q).nxt i))
      ((p q).tar i) k = (p q).tar i0 j) → (p q).lane ((p q).lead i0) = (p q).lane ((p q).lead i) →
      cen i0 = cen i → (p q).occ i0 = (p q).occ i → i0 = i := fun a1 a2 a3 a4 =>
    F.which hT a1 grps a2 a3 a4
  constructor
  · intro k hk
    rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · exact absurd e hk
    · refine S'.rest_black e (fun h' => ?_) fun h' => ?_
      · rcases h' with h' | h'
        · exact absurd h' (S'.no hcol (by simp) (by simp))
        · exact absurd h' hn
      · rcases h' with h' | ⟨_, i0, _, h'⟩
        · exact absurd h' (S'.no hcol (by simp) (by simp))
        · have := (h' r hr).1; rw [lead r hr] at this; cases this
    · intro l D hA
      rcases S'.act_lead e hA with ⟨h', _⟩ | ⟨h', _⟩ | ⟨b, _, i0, h', _⟩ | ⟨b, _, i0, h', _⟩ |
        ⟨i0, e1, h', a1, e2, e3, e4⟩
      · exact absurd h' (S'.no hcol (by simp) (by simp))
      · exact absurd h' hn
      · rw [lead k e] at h'; cases h'
      · rw [lead k e] at h'; cases h'
      · have o : (p q).occ i0 = (p q).occ i := by
          by_contra ho
          exact S'.no hcol (by simpa using Ne.symm ho) (by simp) h'
        rw [lead k e] at e1 ⊢
        obtain rfl := which a1 (by rw [← e2, cw_lead e, lane_above F.dir_norm])
          (by simpa using e1.symm) o
        exact ⟨e3, e4⟩
    · exact S'.rest_grp e hn
  · intro k hk
    refine ⟨fun e => ⟨⟨.form, (C' k).1, S'.act_iff.2 ?_⟩, fun l D hA => ?_⟩, fun e l D hA => ?_⟩
    · rw [e]
      exact .doneForm i S'.noOff (S'.ga.2 grps)
        (S'.la.2 fun k hk => ⟨by rw [lead k hk], cw_lead hk⟩)
    · obtain ⟨-, h' | h' | h' | h' | ⟨_, _, e1, _⟩⟩ := S'.act_frame hk hA
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · exact e1
    · obtain ⟨-, h' | h' | h' | ⟨_, i0, _, h', _⟩ | ⟨_, h', _⟩⟩ := S'.act_frame hk hA
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · rw [e] at h'; cases h'.1
      · have := (h' r hr).1; rw [lead r hr] at this; cases this
      · rw [e] at h'; cases h'
end
end Phases

/-! ### BLACK joins the frame class -/

section Spread
variable {p : ℕ → Plan m g μ} {cen : Fin m → Bool} {h : ℕ → GS n (Fintype.card (MC g μ))}
  {T : Crew n q g μ}

/-- The BLACK robots leave the centre, each for a point of the frame class of its choice, and the
others wait. -/
theorem phase_out (hg : Run (mrule p cen) h) (hf : Fair h) {f l : MC g μ} {U : Fin n → ℂ}
    (h1 : f.isFrame) (hl : l.isLead)
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (H : ∀ C', Shape T C' U → AllFr (vis C') f →
      (∀ i, T.job i ≠ .black → C' i = cfg T f l U (fun _ => T.c) i) →
      (¬ ∀ i, T.job i = .black → (C' i).1 ∈ T.K) → (∀ i, T.job i ≠ .black → Rests p cen C' i) ∧
      (AllFr (vis C') (.two true) ∨ ∃ k i0, AllFr (vis C') (.done k) ∧
        ∀ i, T.job i = .up false → (C' i).2 = .down false ∧ U i = (p q).lead i0))
    {t : ℕ} (ht : At h t (enc (cfg T f l U fun _ => T.c))) :
    ∃ t' ≥ t, ∃ B : Fin n → P, (∀ i, T.job i = .black → B i ∈ T.K) ∧
      At h t' (enc (cfg T f l U B)) := by
  have S0 := cfg_shape (T := T) (B := fun _ => T.c) h1 hl hU
  have shp : ∀ C' : Cf n g μ, (∀ i, T.job i ≠ .black → C' i = cfg T f l U (fun _ => T.c) i) →
      (∀ i, T.job i = .black → (C' i).2 = .black) → Shape T C' U := fun C' a1 a2 =>
    ⟨fun i hi => by rw [a1 i (Crew.frame_job hi).1]; exact S0.frame i hi,
      fun i hi => by rw [a1 i (by rw [hi]; simp)]; exact S0.lead i hi,
      fun i j hi => by rw [a1 i (by rw [hi]; simp)]; exact S0.grp i j hi, a2⟩
  have sam : ∀ Y : Snap n (Fintype.card (MC g μ)),
      (∀ i ∉ {i | T.job i = .black}, Y i = enc (cfg T f l U fun _ => T.c) i) →
      ∀ i, T.job i ≠ .black → dec Y i = cfg T f l U (fun _ => T.c) i := fun Y a i hi => by
    have := a i hi
    simp [dec, this, enc]
  have blk : ∀ Y : Snap n (Fintype.card (MC g μ)), ∀ i, T.job i = .black →
      (Y i).2 = (enc (cfg T f l U fun _ => T.c) i).2 → (dec Y i).2 = .black := fun Y i hi e => by
    simp [dec, e, enc, cfg_black hi]
  have hfr : ∀ C' : Cf n g μ, Shape T C' U →
      (∀ i, T.job i ≠ .black → C' i = cfg T f l U (fun _ => T.c) i) → AllFr (vis C') f :=
    fun C' S' a => S'.allFr.2 fun i hi => by rw [a i (Crew.frame_job hi).1, cfg_frame hi]
  obtain ⟨t', h2, Y, h3, h4, h5⟩ := scatter hg hf ht {i | T.job i = .black} T.c T.K
    ⟨∑ k ∈ T.K, dist T.c k, fun k hk =>
      Finset.single_le_sum (f := fun k => dist T.c k) (fun _ _ => dist_nonneg) hk⟩
    (fun k hk k' hk' => Crew.ray_eq hk hk')
    (fun i hi => ⟨_, T.sec_mem i, by
      rw [enc, cfg_black hi]; exact left_mem_segment ℝ _ _⟩)
    (fun Y a1 a2 a3 => by
      have b1 := sam Y a1
      have S' := shp (dec Y) b1 fun i hi => blk Y i hi (a2 i hi).1
      have hF := hfr _ S' b1
      obtain ⟨c1, c2⟩ := H (dec Y) S' hF b1 a3
      rw [← enc_dec Y]
      refine ⟨fun j hj => (c1 j hj).null, fun i hi o ho => ?_⟩
      have hi : T.job i = .black := hi
      have hcol := S'.black i hi
      rcases (mem_mrule _ i o).1 ho with h' | ⟨hno, -⟩
      · obtain ⟨e1, ⟨h', -⟩ | ⟨-, e2, e3⟩⟩ := S'.act_black hi h'
        · exfalso
          rcases c2 with c2 | ⟨k, i0, c2, -⟩ <;> rcases h' with h' | h' <;>
            exact absurd h' (S'.not_allFr c2 (by simp))
        · refine ⟨?_, e2, e3⟩
          rw [(Equiv.symm_apply_eq _).1 e1, enc, hcol]
      · obtain ⟨k, hk, hx⟩ := (a2 i hi).2
        refine absurd ⟨.black, k, S'.act_iff.2 ?_⟩ hno
        rw [hcol]
        refine .out (c2.imp_right ?_) (by rw [S'.fr_eq]; exact ⟨hk, hx⟩)
        rintro ⟨k', i0, c3, c4⟩
        exact ⟨k', i0, c3, S'.la.2 c4⟩)
  have b1 := sam Y h4
  have S' := shp (dec Y) b1 fun i hi => blk Y i hi (h5 i hi).1
  refine ⟨t', h2, fun i => (Y i).1, fun i hi => (h5 i hi).2, ?_⟩
  have e : dec Y = cfg T f l U fun i => (Y i).1 := S'.eq_cfg (S'.allFr.1 (hfr _ S' b1))
    (fun i hi => ⟨by rw [b1 i (by rw [hi]; simp), cfg_lead hi], rfl⟩) (fun _ _ _ => rfl)
    fun _ _ => rfl
  rw [← e, enc_dec]; exact h3
end Spread

/-! ### The rounds with three classes or more -/

/-- A step to a configuration with another colour takes time. -/
theorem lt_of_ne {h : ℕ → GS n (Fintype.card (MC g μ))} {C X : Cf n g μ} {t t' : ℕ}
    (h1 : At h t (enc C)) (h2 : At h t' (enc X)) (hle : t ≤ t') {i : Fin n} (hne : C i ≠ X i) :
    t < t' := by
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  exact hne (congrFun (enc_injective (h1.2.symm.trans h2.2)) i)

/-- From round to round for ever. -/
theorem series {m : ℕ} (hm : 0 < m) {G : Fin m → ℕ → Prop} (h0 : ∃ t, G ⟨0, hm⟩ t)
    (hs : ∀ i t, G i t → ∃ t' > t, G ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ t') :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, G ⟨k % m, Nat.mod_lt k hm⟩ (τ k) := by
  have next : ∀ k t, G ⟨k % m, Nat.mod_lt k hm⟩ t →
      ∃ t' > t, G ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ t' := fun k t ht => by
    obtain ⟨t', h1, h2⟩ := hs _ t ht
    refine ⟨t', h1, ?_⟩
    have e : (⟨(k % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ :=
      Fin.ext (Nat.mod_add_mod k m 1)
    rwa [e] at h2
  let σ : ∀ k, {t // G ⟨k % m, Nat.mod_lt k hm⟩ t} := fun k =>
    Nat.rec ⟨h0.choose, by simpa using h0.choose_spec⟩
      (fun k t => ⟨(next k t.1 t.2).choose, (next k t.1 t.2).choose_spec.2⟩) k
  exact ⟨fun k => (σ k).1, strictMono_nat_of_lt_succ fun k => (next k _ (σ k).2).choose_spec.1,
    fun k => (σ k).2⟩

section Rounds
variable {p : ℕ → Plan m g μ} {cen : Fin m → Bool} {h : ℕ → GS n (Fintype.card (MC g μ))}
  {T : Crew n q g μ} {S : Fin m → Finset P}

/-- Pattern `i` is formed: BLACK is at the centre if the pattern is central, and at points of the
frame class otherwise. -/
def FormedAt (p : ℕ → Plan m g μ) (cen : Fin m → Bool) (h : ℕ → GS n (Fintype.card (MC g μ)))
    (T : Crew n q g μ) (i : Fin m) (t : ℕ) : Prop :=
  ∃ B : Fin n → P, ((cen i = true → ∀ k, T.job k = .black → B k = T.c) ∧
      (cen i = false → ∀ k, T.job k = .black → B k ∈ T.K)) ∧
    At h t (enc (cfg T (.done ((p q).occ i)) (.down (cen i)) (cw T ((p q).lead i) ((p q).tar i)) B))

variable (F : Fits (p q) q S cen) (hT : T.Full (p q).used) (hg : Run (mrule p cen) h) (hf : Fair h)
include F hT hg hf

/-- From the signal to the pattern. -/
theorem round_form (i : Fin m) {b : Bool} {U : Fin n → ℂ} {B : Fin n → P}
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q)
    (hL : ∀ k, T.job k = .up false → (p q).height (U k) = (p q).lvl i) {t : ℕ}
    (ht : At h t (enc (cfg T .form (.up b) U B))) : ∃ t' ≥ t, FormedAt p cen h T i t' := by
  obtain ⟨t1, a1, ht⟩ := phase_form F hT hg hf i hU hL t ht
  obtain ⟨t2, a2, ht⟩ := phase_done F hT hg hf i t1 ht
  obtain ⟨t3, a3, ht⟩ := phase_down F hT hg hf i t2 ht
  cases hc : cen i with
  | true =>
    exact ⟨t3, by omega, fun _ => T.c, ⟨fun _ _ _ => rfl, fun h => by rw [hc] at h; cases h⟩, ht⟩
  | false =>
    obtain ⟨r, hr⟩ := hT.exists_lead
    refine (phase_out hg hf (f := .done ((p q).occ i)) (l := .down (cen i)) trivial trivial
      (cw_mem (F.lead_mem i) (F.tar_mem i)) (fun C' S' hF hC hn => ?_) ht).elim ?_
    swap
    · rintro t4 ⟨a4, B', hB, ht⟩
      exact ⟨t4, by omega, B', ⟨fun h => (by rw [hc] at h; cases h), fun _ => hB⟩, ht⟩
    have lead : ∀ k, T.job k = .up false → (C' k).2 = .down false := fun k hk => by
      rw [hC k (by rw [hk]; simp), cfg_lead hk, hc]
    refine ⟨fun k hk => ?_, .inr ⟨_, i, hF, fun k hk => ⟨lead k hk, cw_lead hk⟩⟩⟩
    rcases T.job_ok k with e | e | e | ⟨j, e⟩
    · intro l D hA
      have hck := S'.allFr.1 hF k e
      obtain ⟨-, h' | h' | h' | h' | ⟨i0, _, _, _, a1⟩⟩ := S'.act_frame e hA
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · rw [hck] at h'; cases h'.1
      · have := (a1 r hr).1; rw [lead r hr] at this; cases this
    · exact absurd e hk
    · intro l D hA
      rcases S'.act_lead e hA with ⟨h', _⟩ | ⟨h', _⟩ | ⟨b, _, i0, _, _, e2, e3, _⟩ |
        ⟨b, _, i0, e1, _, _, ⟨_, a1⟩ | ⟨r', b', a1, a2⟩, _⟩ | ⟨i0, h', _⟩
      · exact absurd h' (S'.not_allFr hF (by simp))
      · exact absurd h' (S'.not_allFr hF (by simp))
      · rw [cw_lead e] at e2 e3
        exact absurd (F.lane_inj _ _ e2) e3
      · rw [lead k e] at e1; cases e1
        exact absurd (S'.out.1 (a1.2 rfl)) hn
      · rw [lead r' a1] at a2; cases a2
      · rw [lead k e] at h'; cases h'
    · exact S'.rest_grp e (S'.not_allFr hF (by simp))

/-- From one pattern to the next one. -/
theorem round_next (i : Fin m) (t : ℕ) (ht : FormedAt p cen h T i t) :
    ∃ t' > t, FormedAt p cen h T ((p q).nxt i) t' := by
  obtain ⟨B, hB, ht⟩ := ht
  obtain ⟨t1, a1, ht1⟩ := phase_up F hT hg hf i hB t ht
  obtain ⟨t2, a2, ht2⟩ := phase_next F hT hg hf i t1 ht1
  obtain ⟨k, hk⟩ := T.exists_frame
  have := lt_of_ne ht ht2 (a1.trans a2) (i := k) (by rw [cfg_frame hk, cfg_frame hk]; simp)
  obtain ⟨t3, a3, ht3⟩ := round_form F hT hg hf ((p q).nxt i)
    (cw_mem (F.above_mem T.two_le _ _) (F.tar_mem i))
    (fun k hk => by rw [cw_lead hk, height_above F.dir_norm]) ht2
  exact ⟨t3, by omega, ht3⟩

/-- The first pattern. -/
theorem round_first {U : Fin n → ℂ} {B : Fin n → P}
    (hU : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone q) {t : ℕ}
    (ht : At h t (enc (cfg T .init (.up false) U B))) :
    ∃ t', FormedAt p cen h T (p q).first t' := by
  let U' : Fin n → ℂ := fun i => if T.job i = .up false then (p q).above (p q).first (p q).first
    else U i
  have h1 : ∀ i, T.job i = .up false → U' i = (p q).above (p q).first (p q).first :=
    fun i hi => ite_eq_left hi
  have h2 : ∀ i, T.job i ≠ .up false → U' i = U i := fun i hi => ite_eq_right hi
  have hU' : ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U' i ∈ Cone q := fun i hi => by
    by_cases e : T.job i = .up false
    · rw [h1 i e]; exact F.above_mem T.two_le _ _
    · rw [h2 i e]; exact hU i hi
  obtain ⟨t1, _, ht⟩ := phase_init F hg hf hU h1 h2 t ht
  obtain ⟨t2, _, ht⟩ := phase_start hT hg hf hU' h1 t1 ht
  obtain ⟨t3, _, ht⟩ := round_form F hT hg hf (p q).first hU'
    (fun k hk => by rw [h1 k hk, height_above F.dir_norm]) ht
  exact ⟨t3, ht⟩
end Rounds

/-! ### The rounds with two classes: the frame class and BLACK -/

section Two
variable {p : ℕ → Plan m g μ} {cen : Fin m → Bool} {h : ℕ → GS n (Fintype.card (MC g μ))}
  {T : Crew n q g μ}

/-- The configurations with two classes. -/
abbrev cfg2 (T : Crew n q g μ) (b : Bool) (B : Fin n → P) : Cf n g μ :=
  cfg T (.two b) (.down false) (fun _ => 0) B

theorem cfg2_frame {b : Bool} {B : Fin n → P} {i : Fin n} (h : (T.job i).isFrame) :
    cfg2 T b B i = (T.sec i, .two b) := cfg_frame h

theorem cfg2_black {b : Bool} {B : Fin n → P} {i : Fin n} (h : T.job i = .black) :
    cfg2 T b B i = (B i, .black) := cfg_black h

variable (h2 : ∀ i, (T.job i).isFrame ∨ T.job i = .black) (hg : Run (mrule p cen) h) (hf : Fair h)
include h2

theorem no_sector (i : Fin n) : ¬ (T.job i = .up false ∨ ∃ j, T.job i = .grp j) := by
  rintro (e | ⟨j, e⟩) <;> rcases h2 i with h | h <;> rw [e] at h
  · exact h
  · cases h
  · exact h
  · cases h

omit h2 in
theorem Shape.act_two {C : Cf n g μ} {W : Fin n → ℂ} (S : Shape T C W) {i : Fin n}
    (hi : (T.job i).isFrame) {b : Bool} (hb : (C i).2 = .two b) {l : MC g μ} {D : P}
    (h : Act p cen C i l D) : D = (C i).1 ∧ l = .two (!b) ∧
      ((b = false ∧ ∀ i, T.job i = .black → (C i).1 = T.c) ∨
        (b = true ∧ ∀ i, T.job i = .black → (C i).1 ∈ T.K)) := by
  obtain ⟨e, h' | h' | h' | h' | ⟨_, h', _⟩⟩ := S.act_frame hi h
  · obtain rfl : b = false := by have := hb.symm.trans h'.1; simpa using this
    exact ⟨e, h'.2.1, .inl ⟨rfl, h'.2.2⟩⟩
  · obtain rfl : b = true := by have := hb.symm.trans h'.1; simpa using this
    exact ⟨e, h'.2.1, .inr ⟨rfl, h'.2.2⟩⟩
  · rw [hb] at h'; cases h'.1
  · rw [hb] at h'; cases h'.1
  · rw [hb] at h'; cases h'

include hg hf

/-- BLACK goes to the centre: the pattern with the centre. -/
theorem two_home {B : Fin n → P} : Reach h (cfg2 T false B) (cfg2 T false fun _ => T.c) := by
  refine move_phase hg hf trivial trivial trivial (fun i hi => absurd hi (no_sector h2 i))
    (fun i hi => absurd hi (no_sector h2 i)) {i | T.job i = .black} (fun i hi => job_ne.2.1 hi)
    (fun i hi => ?_) fun C' W' S' hF hc hne => ?_
  · rw [cfg_frame ((h2 i).resolve_right hi), cfg_frame ((h2 i).resolve_right hi)]
  constructor
  · intro i hi l D hA
    have e := (h2 i).resolve_right hi
    obtain ⟨-, -, ⟨-, h'⟩ | ⟨h', -⟩⟩ := S'.act_two e (S'.allFr.1 hF i e) hA
    · exact absurd (S'.eq_cfg (S'.allFr.1 hF) (fun i hi => absurd (.inl hi) (no_sector h2 i))
        (fun i j hi => absurd (.inr ⟨j, hi⟩) (no_sector h2 i)) h') hne
    · cases h'
  · intro i hi
    have hi : T.job i = .black := hi
    rw [cfg_black hi]
    refine ⟨fun l D hA => ?_, .inl ⟨.black, centroid (fr (vis C')), S'.act_iff.2 ?_⟩⟩
    · obtain ⟨e1, ⟨-, e2⟩ | ⟨h' | ⟨k, i0, h', _⟩, -⟩⟩ := S'.act_black hi hA
      · exact ⟨e1, .inl e2⟩
      all_goals exact absurd h' (S'.not_allFr hF (by simp))
    · rw [S'.black i hi]
      exact .home (by rw [S'.fr_eq]; exact ⟨_, T.sec_mem i⟩) (.inl hF)

/-- The frame class shows that BLACK is where the pattern needs it. -/
theorem two_turn (b : Bool) {B : Fin n → P} (hB : ∀ i, T.job i = .black →
    (b = false → B i = T.c) ∧ (b = true → B i ∈ T.K)) :
    Reach h (cfg2 T b B) (cfg2 T (!b) B) := by
  refine frame_phase hg hf trivial trivial trivial (fun i hi => absurd hi (no_sector h2 i))
    fun C' S' hC hcol hn => ?_
  have blk : ∀ i, T.job i = .black → (C' i).1 = B i := fun i hi => by
    rw [hC i (job_ne.2.1 hi), cfg_black hi]
  constructor
  · intro i hi
    have e := (h2 i).resolve_left hi
    refine S'.rest_black e (fun h' => ?_) fun h' => ?_
    · rw [blk i e]
      rcases h' with h' | h'
      · cases b
        · exact (hB i e).1 rfl
        · exact absurd h' hn
      · exact absurd h' (S'.no hcol (by simp) (by simp))
    · rw [blk i e]
      rcases h' with h' | ⟨k, i0, h', _⟩
      · cases b
        · exact absurd h' hn
        · exact (hB i e).2 rfl
      · exact absurd h' (S'.no hcol (by simp) (by simp))
  · intro i hi
    refine ⟨fun e => ⟨⟨.two (!b), (C' i).1, S'.act_iff.2 ?_⟩, fun l D hA =>
      (S'.act_two hi e hA).2.1⟩, fun e l D hA => ?_⟩
    · rw [e]
      cases b
      · exact .twoIn S'.noOff (S'.home.2 fun i hi => (blk i hi).trans ((hB i hi).1 rfl))
      · exact .twoOut S'.noOff (S'.out.2 fun i hi => by rw [blk i hi]; exact (hB i hi).2 rfl)
    · exfalso
      obtain ⟨r, hr⟩ := T.blacks
      obtain ⟨-, -, ⟨h', a⟩ | ⟨h', a⟩⟩ := S'.act_two hi e hA
      · have hb : b = true := by simpa using h'
        have := (hB r hr).2 hb
        rw [← blk r hr, a r hr] at this
        exact Crew.c_notMem this
      · have hb : b = false := by simpa using h'
        have := a r hr
        rw [blk r hr, (hB r hr).1 hb] at this
        exact Crew.c_notMem this

/-- BLACK joins the points of the frame class: the pattern without the centre. -/
theorem two_out {t : ℕ} (ht : At h t (enc (cfg2 T true fun _ => T.c))) :
    ∃ t' ≥ t, ∃ B : Fin n → P, (∀ i, T.job i = .black → B i ∈ T.K) ∧
      At h t' (enc (cfg2 T true B)) := by
  refine phase_out hg hf (f := .two true) (l := .down false) trivial trivial
    (fun i hi => absurd hi (no_sector h2 i))
    (fun C' S' hF hC hn => ⟨fun i hi l D hA => ?_, .inl hF⟩) ht
  have e := (h2 i).resolve_right hi
  obtain ⟨-, -, ⟨h', -⟩ | ⟨-, h'⟩⟩ := S'.act_two e (S'.allFr.1 hF i e) hA
  · cases h'
  · exact absurd h' hn

/-- Pattern `i` is formed, with two classes. -/
def FormedTwo (cen : Fin m → Bool) (h : ℕ → GS n (Fintype.card (MC g μ))) (T : Crew n q g μ)
    (i : Fin m) (t : ℕ) : Prop :=
  ∃ B : Fin n → P, ((cen i = true → ∀ k, T.job k = .black → B k = T.c) ∧
    (cen i = false → ∀ k, T.job k = .black → B k ∈ T.K)) ∧ At h t (enc (cfg2 T (!cen i) B))

theorem two_next (i i' : Fin m) (halt : cen i' = !cen i) (t : ℕ) (ht : FormedTwo cen h T i t) :
    ∃ t' > t, FormedTwo cen h T i' t' := by
  obtain ⟨B, hB, ht⟩ := ht
  obtain ⟨k, hk⟩ := T.exists_frame
  unfold FormedTwo
  rw [halt]
  cases hc : cen i with
  | true =>
    rw [hc] at ht hB
    have hB0 := hB.1 rfl
    obtain ⟨t1, a1, h1⟩ := two_turn h2 hg hf false
      (fun i hi => ⟨fun _ => hB0 i hi, fun h => (by cases h)⟩) t ht
    have := lt_of_ne ht h1 a1 (i := k) (by rw [cfg2_frame hk, cfg2_frame hk]; simp)
    have e : cfg2 T true B = cfg2 T true fun _ => T.c := funext fun i => by
      rcases h2 i with e | e
      · rw [cfg2_frame e, cfg2_frame e]
      · rw [cfg2_black e, cfg2_black e, hB0 i e]
    obtain ⟨t2, a2, B', hB', h2'⟩ := two_out h2 hg hf (t := t1) (by rw [← e]; exact h1)
    exact ⟨t2, by omega, B', ⟨fun h => (by cases h), fun _ => hB'⟩, h2'⟩
  | false =>
    rw [hc] at ht hB
    have hB0 := hB.2 rfl
    obtain ⟨t1, a1, h1⟩ := two_turn h2 hg hf true
      (fun i hi => ⟨fun h => (by cases h), fun _ => hB0 i hi⟩) t ht
    have := lt_of_ne ht h1 a1 (i := k) (by rw [cfg2_frame hk, cfg2_frame hk]; simp)
    obtain ⟨t2, a2, h2'⟩ := two_home h2 hg hf t1 h1
    exact ⟨t2, by omega, _, ⟨fun _ _ _ => rfl, fun h => (by cases h)⟩, h2'⟩

theorem two_first (i : Fin m) {B : Fin n → P} {t : ℕ} (ht : At h t (enc (cfg2 T false B))) :
    ∃ t', FormedTwo cen h T i t' := by
  obtain ⟨t1, _, h1⟩ := two_home h2 hg hf t ht
  unfold FormedTwo
  cases hc : cen i with
  | true => exact ⟨t1, _, ⟨fun _ _ _ => rfl, fun h => (by cases h)⟩, h1⟩
  | false =>
    obtain ⟨t2, _, h3⟩ := two_turn h2 hg hf false (fun i hi => ⟨fun _ => rfl, fun h => (by cases h)⟩)
      t1 h1
    obtain ⟨t3, _, B', hB', h4⟩ := two_out h2 hg hf h3
    exact ⟨t3, B', ⟨fun h => (by cases h), fun _ => hB'⟩, h4⟩
end Two

/-! ### Set-up -/

theorem mrole_ne_off (W : Finset P) (x : P) : mrole g μ W x ≠ .off := by
  unfold mrole; split_ifs <;> simp

/-- While a robot is `off`, only the set-up acts. -/
theorem MAns.setup {p : Plan m g μ} {cen : Fin m → Bool} {V : SeenM g μ} {x D : P} {l l' : MC g μ}
    (h : MAns p cen V x l l' D) :
    NoOff V ∨ (l = .off ∧ l' = mrole g μ (V.image Prod.fst) x ∧ D = x) := by
  cases h with
  | paint => exact .inr ⟨rfl, rfl, rfl⟩
  | home _ h => exact .inl (h.elim And.left And.left)
  | out h => exact .inl (h.elim And.left fun ⟨_, _, h, _⟩ => h.1)
  | twoIn h | twoOut h | initForm h | formDone _ h | doneForm _ h => exact .inl h
  | upInit h | cross _ h | group _ h | descend _ h | turn _ h | upNext _ h => exact .inl h.1

/-- **Set-up**: all robots take the colour of their class, and nobody moves. -/
theorem phase_paint {p : ℕ → Plan m g μ} {cen : Fin m → Bool}
    {h : ℕ → GS n (Fintype.card (MC g μ))} (hg : Run (mrule p cen) h) (hf : Fair h) (st : Fin n → P)
    {t : ℕ} (ht : At h t (enc fun i => (st i, .off))) :
    ∃ t' ≥ t, At h t' (enc fun i => (st i, mrole g μ (Finset.univ.image st) (st i))) := by
  refine go hg hf Set.univ (fun i hi => absurd (Set.mem_univ i) hi) (fun C hC hne =>
    ⟨fun j hj => absurd (Set.mem_univ j) hj, fun i _ => ?_⟩) ht
  have hC' : ∀ i, (C i).1 = st i ∧ ((C i).2 = .off ∨
      (C i).2 = mrole g μ (Finset.univ.image st) (st i)) := fun i => by
    rcases hC.2 i (Set.mem_univ i) with e | ⟨e1, e2⟩
    · rw [e]; exact ⟨rfl, .inl rfl⟩
    · rw [segment_same] at e2; exact ⟨e2, .inr e1⟩
  have hfst : (vis C).image Prod.fst = Finset.univ.image st := by
    rw [vis, Finset.image_image]; exact Finset.image_congr fun i _ => (hC' i).1
  have hoff : ¬ NoOff (vis C) := fun h => hne (funext fun i =>
    Prod.ext (hC' i).1 ((hC' i).2.resolve_left (all_vis.1 h i)))
  refine ⟨fun l D hA => ?_, ?_⟩
  · obtain ⟨-, e2, e3⟩ := (MAns.setup hA).resolve_left hoff
    rw [hfst, (hC' i).1] at e2
    exact ⟨e2, .inl (e3.trans (hC' i).1)⟩
  · rcases (hC' i).2 with e | e
    · refine .inl ⟨mrole g μ ((vis C).image Prod.fst) (C i).1, (C i).1, ?_⟩
      unfold Act
      rw [e]
      exact .paint (by rw [hfst]; exact ⟨_, Finset.mem_image_of_mem st (Finset.mem_univ i)⟩)
    · exact .inr (Prod.ext (hC' i).1 e)

/-! ### The crew of a start -/

section Start
open Central (ω frame0)
variable {V : Finset P} {st : Fin n → P}

private theorem job0_three {a r : ℕ} (_h : 3 ≤ r) (hr : r < a) :
    Central.job0 (a - 3) 0 r = .grp ⟨r - 3, by omega⟩ := by
  unfold Central.job0 SymmetricDesign.role
  rw [ite_eq_right (by omega : ¬ r < 2), ite_eq_right (by omega : ¬ r - 1 = 0),
    dite_eq_left (⟨by omega, by omega⟩ : 2 ≤ r - 1 ∧ r - 1 - 2 < a - 3)]
  congr 1

private theorem job0_inj {a r s : ℕ} (_h : 3 ≤ a) (hr : r < a) (hs : s < a) (hr2 : r ≠ 2) (hs2 : s ≠ 2)
    (e : Central.job0 (a - 3) 0 r = Central.job0 (a - 3) 0 s) : r = s := by
  have h1 : Central.job0 (a - 3) 0 1 = .up := by simp [Central.job0, SymmetricDesign.role]
  have h0 : Central.job0 (a - 3) 0 0 = .init := by simp [Central.job0, SymmetricDesign.role]
  obtain rfl | rfl | r3 : r = 0 ∨ r = 1 ∨ 3 ≤ r := by omega
  all_goals obtain rfl | rfl | s3 : s = 0 ∨ s = 1 ∨ 3 ≤ s := by omega
  all_goals first | rfl | skip
  all_goals try simp only [h0, h1] at e
  all_goals try rw [job0_three r3 hr] at e
  all_goals try rw [job0_three s3 hs] at e
  all_goals first | (simp at e; done) | (simp at e; omega)

/-- **Sectors of the start** (from `Central.team_exists`), with three classes or more: every robot
that is not of rank 2 is in the sector of a point of the frame class, and every sector has a robot
of every rank but 2. -/
theorem sectors (hR : Ranks) (hV : V = Finset.univ.image st) (hq : 1 < symQ V) (h3 : 3 ≤ alpha V) :
    ∃ sec : Fin n → P, (∀ i, sec i ∈ frame0 V) ∧
      (∀ i, rank V (st i) ≠ 2 → ∃ z ∈ Cone (symQ V),
        rel (centroid V) (st i) = z * rel (centroid V) (sec i)) ∧
      (∀ i, rank V (st i) = 0 → sec i = st i) ∧
      ∀ k ∈ frame0 V, ∀ r < alpha V, r ≠ 2 → ∃ i, rank V (st i) = r ∧ sec i = k := by
  have hmem : ∀ i, st i ∈ V := fun i => hV ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsur : ∀ x ∈ V, ∃ i, st i = x := fun x hx => by
    rw [hV] at hx; simpa using hx
  have hc := Central.free_of_symQ hq
  obtain ⟨-, hlt, h5⟩ := hR V hc
  let e := (Fintype.equivFin {i : Fin n // rank V (st i) ≠ 2}).symm
  let E : Fin (Fintype.card {i : Fin n // rank V (st i) ≠ 2}) → Fin n := fun j => (e j).1
  have hE : ∀ i, rank V (st i) ≠ 2 → ∃ j, E j = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [E]⟩
  have hE2 : ∀ j, rank V (st (E j)) ≠ 2 := fun j => (e j).2
  obtain ⟨T, T1, T2, T3⟩ := Central.team_exists (g := alpha V - 3) (μ := 0) (u := alpha V - 3) hR hq
    (fun j => st (E j)) (fun j => ⟨hmem _, hE2 j⟩) (fun x hx hx2 => by
      obtain ⟨i, rfl⟩ := hsur x hx
      obtain ⟨j, hj⟩ := hE i hx2
      exact ⟨j, by rw [hj]⟩) (by omega)
  -- the sector of a robot is that of a point of the frame class
  have hk : ∀ j, ∃ k ∈ frame0 V, rel (centroid V) k = T.sec j := fun j => by
    have hj : T.sec j ∈ (Finset.univ.filter fun i => T.job i = .init).image T.sec := by
      rw [T.cover .init (.inl rfl)]
      obtain ⟨a, ha, h⟩ := T.sec_mem j
      exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, h.symm⟩
    obtain ⟨j', hj', h⟩ := Finset.mem_image.1 hj
    have h0 : rank V (st (E j')) = 0 :=
      (Central.job0_eq_init (hE2 j')).1 ((T2 j').symm.trans (Finset.mem_filter.1 hj').2)
    refine ⟨st (E j'), Finset.mem_filter.2 ⟨hmem _, h0⟩, ?_⟩
    rw [← T1, (T3 j').2 h0, h]
  choose k hk1 hk2 using hk
  obtain ⟨x0, hx0, hx1⟩ := h5 0 (by omega)
  let sec : Fin n → P := fun i => if h : rank V (st i) ≠ 2 then k (e.symm ⟨i, h⟩) else x0
  have hsec : ∀ j, sec (E j) = k j := fun j => by
    have : sec (E j) = k (e.symm ⟨E j, hE2 j⟩) := dite_eq_left (hE2 j)
    rw [this]; congr 1
    exact (Equiv.symm_apply_eq _).2 rfl
  refine ⟨sec, fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun y hy r hr h2 => ?_⟩
  · by_cases hi : rank V (st i) = 2
    · rw [show sec i = x0 from dite_eq_right (not_not.2 hi)]
      exact Finset.mem_filter.2 ⟨hx0, hx1⟩
    · obtain ⟨j, rfl⟩ := hE i hi
      rw [hsec]; exact hk1 j
  · obtain ⟨j, rfl⟩ := hE i hi
    rw [hsec, hk2, ← T1]; exact (T3 j).1
  · obtain ⟨j, rfl⟩ := hE i (by omega)
    apply rel_inj (c := centroid V)
    rw [hsec, hk2, ← (T3 j).2 hi, T1]
  · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨i0, rfl⟩ := hsur y hy1
    obtain ⟨j0, rfl⟩ := hE i0 (by omega)
    have hcov : (Central.job0 (alpha V - 3) 0 r = .init ∨ Central.job0 (alpha V - 3) 0 r = .up ∨
        ∃ j : Fin (alpha V - 3), j.1 < alpha V - 3 ∧ Central.job0 (alpha V - 3) 0 r = .grp j) := by
      rcases Central.job0_ok (g := alpha V - 3) (μ := 0) r with h | h | ⟨j, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨j, j.2, h⟩)
    have hj : T.sec j0 ∈ (Finset.univ.filter fun i => T.job i =
        Central.job0 (alpha V - 3) 0 r).image T.sec := by
      rw [T.cover _ hcov]
      obtain ⟨a, ha, h⟩ := T.sec_mem j0
      exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, h.symm⟩
    obtain ⟨j, hj', h⟩ := Finset.mem_image.1 hj
    have h6 := (T2 j).symm.trans (Finset.mem_filter.1 hj').2
    have h7 := hlt _ (hmem (E j))
    have h8 := hE2 j
    refine ⟨E j, ?_, ?_⟩
    · exact job0_inj h3 h7 hr h8 h2 h6
    · apply rel_inj (c := centroid V)
      rw [hsec, hk2, h, ← (T3 j0).2 hy2, T1]

/-- The frame class of the start is a regular polygon about the centre. -/
theorem frame0_turns (hR : Ranks) (hq : 1 < symQ V) : ∃ β : ℂ, β ≠ 0 ∧
    ∀ y, y ∈ frame0 V ↔ ∃ a < symQ V, rel (centroid (frame0 V)) y = β * ω (symQ V) a := by
  obtain ⟨x, hx, -, hne, he⟩ := Central.frame0_eq hR hq
  rw [(Central.frame0_centroid hR hq).2.1, he]
  refine ⟨rel (centroid V) x, fun h => hne (rel_inj (h.trans (sub_self _).symm)), fun y =>
    ⟨fun hy => Central.rel_of_mem_orbit hy, ?_⟩⟩
  rintro ⟨a, ha, e⟩
  refine mem_orbit.2 ⟨a, ha, rel_inj (c := centroid V) ?_⟩
  rw [e, rel, pgC_rotAbout, rel]; push_cast; ring

/-- **The crew of the start**: the set-up gives the colours of `mrole`, and the frame class, the
sectors and, with three classes or more, a leader and the first groups in every sector. -/
theorem crew_exists (hR : Ranks) (hV : V = Finset.univ.image st) (hq : 1 < symQ V)
    (h2 : 2 ≤ alpha V) : ∃ T : Crew n (symQ V) g μ, (∀ i, T.job i = mrole g μ V (st i)) ∧
      (∀ i, (T.job i).isFrame → T.sec i = st i) ∧
      (3 ≤ alpha V → (∀ i, (T.job i).isFrame → T.job i = .init) ∧ (∀ u, u + 3 ≤ alpha V → T.Full u) ∧
        ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) →
          ∃ z ∈ Cone (symQ V), st i = place T.c (T.sec i) z) ∧
      (alpha V < 3 → ∀ i, T.job i = .two false ∨ T.job i = .black) := by
  have hmem : ∀ i, st i ∈ V := fun i => hV ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsur : ∀ x ∈ V, ∃ i, st i = x := fun x hx => by
    rw [hV] at hx; simpa using hx
  obtain ⟨-, hlt, h5⟩ := hR V (Central.free_of_symQ hq)
  obtain ⟨k1, k2, k3⟩ := Central.frame0_centroid hR hq
  have hturn := frame0_turns hR hq
  by_cases h3 : 3 ≤ alpha V
  · have hex : ∃ y ∈ V, rank V y = 2 := h5 2 (by omega)
    obtain ⟨sec, s1, s2, s3, s4⟩ := sectors hR hV hq h3
    have hjob : ∀ i, mrole g μ V (st i) = if rank V (st i) = 0 then .init
        else if rank V (st i) = 1 then .up false else if rank V (st i) = 2 then .black
        else if h : rank V (st i) - 3 < g then .grp ⟨rank V (st i) - 3, h⟩ else .up false :=
      fun i => ite_eq_left hex
    have h0 : ∀ i, (mrole g μ V (st i)).isFrame → rank V (st i) = 0 := fun i h => by
      rw [hjob] at h; split_ifs at h <;> first | assumption | exact h.elim
    let T : Crew n (symQ V) g μ :=
      { K := frame0 V, sec := sec, job := fun i => mrole g μ V (st i), two_le := hq, card := k3,
        turns := hturn, sec_mem := s1
        job_ok := fun i => by
          rw [hjob]
          split_ifs
          · exact .inl trivial
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inr ⟨_, rfl⟩))
          · exact .inr (.inr (.inl rfl))
        frames := fun k hk => by
          obtain ⟨i, hi, e⟩ := s4 k hk 0 (by omega) (by omega)
          exact ⟨i, by rw [hjob, ite_eq_left hi]; trivial, e⟩
        blacks := by
          obtain ⟨y, hy, e⟩ := hex
          obtain ⟨i, rfl⟩ := hsur y hy
          exact ⟨i, by rw [hjob]; simp [e]⟩ }
    refine ⟨T, fun i => rfl, fun i hi => s3 i (h0 i hi), fun _ => ⟨fun i hi => ?_, fun u hu =>
      ⟨fun k hk => ?_, fun j hj k hk => ?_⟩, fun i hi => ?_⟩, fun h => absurd h3 (by omega)⟩
    · exact (hjob i).trans (ite_eq_left (h0 i hi))
    · obtain ⟨i, hi, e⟩ := s4 k hk 1 (by omega) (by omega)
      exact ⟨i, (hjob i).trans (by simp [hi]), e⟩
    · obtain ⟨i, hi, e⟩ := s4 k hk (j.1 + 3) (by omega) (by omega)
      exact ⟨i, (hjob i).trans (by simp [hi]), e⟩
    · have hne : rank V (st i) ≠ 2 := fun h => by
        have e : T.job i = .black := (hjob i).trans (by simp [h])
        rw [e] at hi
        rcases hi with h | ⟨_, h⟩ <;> cases h
      obtain ⟨z, hz, e⟩ := s2 i hne
      refine ⟨z, hz, eq_place.2 ?_⟩
      have hc : T.c = centroid V := k2
      rw [hc]; exact e
  · have hex : ¬ ∃ y ∈ V, rank V y = 2 := by
      rintro ⟨y, hy, e⟩
      have := hlt y hy
      omega
    have hjob : ∀ i, mrole g μ V (st i) = if rank V (st i) = 0 then .two false else .black :=
      fun i => ite_eq_right hex
    obtain ⟨x0, hx0⟩ := k1
    let T : Crew n (symQ V) g μ :=
      { K := frame0 V, sec := fun i => if rank V (st i) = 0 then st i else x0
        job := fun i => mrole g μ V (st i), two_le := hq, card := k3, turns := hturn
        sec_mem := fun i => by
          split_ifs with h
          · exact Finset.mem_filter.2 ⟨hmem i, h⟩
          · exact hx0
        job_ok := fun i => by
          rw [hjob]
          split_ifs
          · exact .inl trivial
          · exact .inr (.inl rfl)
        frames := fun k hk => by
          obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
          obtain ⟨i, rfl⟩ := hsur k a
          exact ⟨i, by rw [hjob, ite_eq_left b]; trivial, ite_eq_left b⟩
        blacks := by
          obtain ⟨y, hy, e⟩ := h5 1 (by omega)
          obtain ⟨i, rfl⟩ := hsur y hy
          exact ⟨i, by rw [hjob, e]; rfl⟩ }
    refine ⟨T, fun i => rfl, fun i hi => ?_, fun h => absurd h h3, fun _ i => ?_⟩
    · have hi : (mrole g μ V (st i)).isFrame := hi
      by_cases h : rank V (st i) = 0
      · exact ite_eq_left h
      · rw [hjob, ite_eq_right h] at hi; exact hi.elim
    · show mrole g μ V (st i) = _ ∨ mrole g μ V (st i) = _
      rw [hjob]; split_ifs
      · exact .inl rfl
      · exact .inr rfl
end Start

/-! ### The patterns -/

/-- Is the pattern central? -/
def cenOf {m : ℕ} (S : Fin m → Finset P) (i : Fin m) : Bool := decide (Central (S i))

theorem cenOf_iff {m : ℕ} (S : Fin m → Finset P) (i : Fin m) :
    cenOf S i = true ↔ Central (S i) := decide_eq_true_iff

theorem core_of_not {W : Finset P} (h : ¬ Central W) : core W = W := Finset.erase_eq_of_notMem h

theorem centroid_core' {W : Finset P} (hne : (core W).Nonempty) : centroid (core W) = centroid W := by
  by_cases h : Central W
  · exact Central.centroid_core h hne
  · rw [core_of_not h]

/-- Patterns with similar cores are similar if both are central or both are not. -/
theorem directSim_of_cores {W W' : Finset P} (hc : Central W ↔ Central W')
    (hne : (core W).Nonempty) (h : DirectSim (core W) (core W')) : DirectSim W W' := by
  by_cases hW : Central W
  · exact Central.directSim_of_core hW (hc.1 hW) hne h
  · rwa [core_of_not hW, core_of_not fun h' => hW (hc.2 h')] at h

/-- **The robots show the pattern**: they are at the marks of the core in all sectors, and at the
centre iff the pattern is central. -/
theorem shows {T : Crew n q g μ} {W : Finset P} {M : Finset ℂ} {s : ℂ} (hs : s ≠ 0)
    (hne : (core W).Nonempty)
    (hf : (core W).image (rel (centroid (core W))) = (Finset.range q ×ˢ M).image
      fun a => s * Complex.exp (2 * Real.pi * a.1 / q * Complex.I) * a.2)
    {Y : Fin n → P} (h1 : ∀ i, (Y i = T.c ∧ Central W) ∨
      ∃ k ∈ T.K, ∃ z ∈ M, rel T.c (Y i) = z * rel T.c k)
    (h2 : ∀ k ∈ T.K, ∀ z ∈ M, ∃ i, rel T.c (Y i) = z * rel T.c k)
    (h3 : Central W → ∃ i, Y i = T.c) : DirectSim W (Finset.univ.image Y) := by
  obtain ⟨β, hβ, ht⟩ := T.turns
  rw [centroid_core' hne] at hf
  refine Central.directSim_of_rel (c := T.c) (d := centroid W) (div_ne_zero hβ hs) ?_ ?_
  · intro v hv
    by_cases hc : v = centroid W
    · obtain ⟨i, hi⟩ := h3 (show centroid W ∈ W from hc ▸ hv)
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [hi, hc, rel, rel, sub_self, sub_self, mul_zero]
    · have := Finset.mem_image_of_mem (rel (centroid W)) (show v ∈ core W from Finset.mem_erase.2 ⟨hc, hv⟩)
      rw [hf] at this
      obtain ⟨⟨a, z⟩, haz, e⟩ := Finset.mem_image.1 this
      obtain ⟨ha, hz⟩ := Finset.mem_product.1 haz
      obtain ⟨k, hk⟩ : ∃ k, rel T.c k = β * SymmetricDesign.Fan.turnBy q a := ⟨place T.c (T.c + !₂[1, 0]) (β * SymmetricDesign.Fan.turnBy q a), by
        rw [rel_place]
        have : rel T.c (T.c + !₂[1, 0]) = 1 := by
          rw [rel]; apply Complex.ext <;> simp [pgC]
        rw [this, mul_one]⟩
      have hkK : k ∈ T.K := (ht k).2 ⟨a, Finset.mem_range.1 ha, hk⟩
      obtain ⟨i, hi⟩ := h2 k hkK z hz
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      have e : s * SymmetricDesign.Fan.turnBy q a * z = rel (centroid W) v := e
      rw [hi, hk, ← e]; field_simp
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases h1 i with ⟨e, hc⟩ | ⟨k, hk, z, hz, e⟩
    · exact ⟨_, hc, by rw [e, rel, rel, sub_self, sub_self, mul_zero]⟩
    · obtain ⟨a, ha, e'⟩ := (ht k).1 hk
      have : s * SymmetricDesign.Fan.turnBy q a * z ∈ (core W).image (rel (centroid W)) := by
        rw [hf]
        exact Finset.mem_image.2 ⟨(a, z), Finset.mk_mem_product (Finset.mem_range.2 ha) hz, rfl⟩
      obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1 this
      refine ⟨v, Finset.mem_of_mem_erase hv, ?_⟩
      have e' : rel T.c k = β * SymmetricDesign.Fan.turnBy q a := e'
      rw [e, e', hv']; field_simp

/-- **Plans exist** for sequences with central and non-central patterns, with `μ(S)` colours `done`. -/
theorem exists_fits (S : Fin m → Finset P) (hm : 0 < m) (hq : 2 ≤ q) {u : ℕ} (hu : u ≤ g)
    (hS : ∀ i, (core (S i)).Nonempty ∧ centroid (core (S i)) ∉ core (S i) ∧ q ∣ symQ (core (S i)) ∧
      (core (S i)).card ≤ (u + 2) * q) :
    ∃ p : Plan m g (muS S), p.used = u ∧ Fits p q S (cenOf S) := by
  obtain ⟨p, hu', G⟩ := plansExist m g (muS fun i => core (S i)) q u (fun i => core (S i)) hm hq hu
    hS le_rfl
  let p' : Plan m g (muS S) := ⟨p.pos, p.tar, p.lead, fun i =>
    ⟨SymmetricDesign.Fan.occN S i, SymmetricDesign.Fan.occN_lt S i⟩, p.dir, p.lvl, p.used⟩
  refine ⟨p', hu', cenOf_iff S, G.tar_mem, G.lead_mem, G.dir_mem.1, G.dir_mem.2.2, G.lane_inj,
    G.lvl_inj, G.below, G.tar_marks, fun i i' hc ho hl ht => ?_, G.forms⟩
  have ho : SymmetricDesign.Fan.occN S i = SymmetricDesign.Fan.occN S i' := congrArg Fin.val ho
  have hM : p.marks i = p.marks i' := by
    have hl : p.lead i = p.lead i' := hl
    unfold Plan.marks
    rw [hl]
    congr 2
    exact Finset.image_congr fun j hj => ht j (Finset.mem_filter.1 hj).2
  have hcen : Central (S i) ↔ Central (S i') := by rw [← cenOf_iff, ← cenOf_iff, hc]
  obtain ⟨s, hs, e⟩ := G.forms i
  obtain ⟨s', hs', e'⟩ := G.forms i'
  rw [← hM] at e'
  have h1 := directSim_of_cores hcen (hS i).1 (SymmetricDesign.Fan.directSim_of_fan hs hs' e e')
  have h2 := directSim_of_cores hcen.symm (hS i').1
    (SymmetricDesign.Fan.directSim_of_fan hs' hs e' e)
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd ho (SymmetricDesign.Fan.occN_strict S h h1).ne
  · exact h
  · exact absurd ho (SymmetricDesign.Fan.occN_strict S h h2).ne'

/-! ### One instance -/

/-- The counts of an instance in which every pattern has fewer points than there are robots. -/
theorem counts {w : SeqWorld} (hw : Feasible w) (hq : 1 < symQ (startSet w))
    (hs : ∀ i, (w.2.2.seq i).card < w.1) :
    w.1 = alpha (startSet w) * symQ (startSet w) ∧ 2 ≤ alpha (startSet w) ∧
      ∀ i, (core (w.2.2.seq i)).Nonempty ∧ centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) ∧
        symQ (startSet w) ∣ symQ (core (w.2.2.seq i)) ∧
        ∃ k, 1 ≤ k ∧ k < alpha (startSet w) ∧ (core (w.2.2.seq i)).card = k * symQ (startSet w) := by
  have hn : w.1 = alpha (startSet w) * symQ (startSet w) := by
    rw [← Central.card_eq_alpha_mul (Central.nonempty_of_symQ hq) (Central.free_of_symQ hq), startSet,
      Finset.card_image_of_injective _ w.2.2.startDistinct, Finset.card_univ, Fintype.card_fin]
  have key : ∀ i, (core (w.2.2.seq i)).Nonempty ∧
      centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) ∧
      symQ (startSet w) ∣ symQ (core (w.2.2.seq i)) ∧
      ∃ k, 1 ≤ k ∧ k < alpha (startSet w) ∧ (core (w.2.2.seq i)).card = k * symQ (startSet w) := by
    intro i
    have hne : (core (w.2.2.seq i)).Nonempty := by
      by_cases hc : Central (w.2.2.seq i)
      · have h1 : (core (w.2.2.seq i)).card + 1 = (w.2.2.seq i).card := Finset.card_erase_add_one hc
        rw [← Finset.card_pos]
        by_contra h
        have := hw.point i (by omega)
        omega
      · rw [core_of_not hc]; exact w.2.2.nonempty i
    have hf : centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) := by
      rw [centroid_core' hne]; exact Finset.notMem_erase _ _
    obtain ⟨k, hk⟩ : symQ (startSet w) ∣ (core (w.2.2.seq i)).card := by
      rw [Central.card_eq_alpha_mul hne hf]; exact (hw.sym i).mul_left _
    have hle : (core (w.2.2.seq i)).card ≤ (w.2.2.seq i).card := Finset.card_erase_le
    refine ⟨hne, hf, hw.sym i, k, ?_, ?_, by rw [hk, mul_comm]⟩
    · by_contra h
      obtain rfl : k = 0 := by omega
      have := hne.card_pos
      omega
    · have h1 := (hs i).trans_eq hn
      refine Nat.lt_of_mul_lt_mul_left (a := symQ (startSet w)) ?_
      rw [← hk, mul_comm _ (alpha _)]; omega
  obtain ⟨-, -, -, k, h1, h2, -⟩ := key ⟨0, w.2.2.length⟩
  exact ⟨hn, by omega, key⟩

/-- With two classes, central and non-central patterns alternate: all cores are regular `q`-gons. -/
theorem alternate {w : SeqWorld} (hq : 1 < symQ (startSet w))
    (hS : ∀ i, (core (w.2.2.seq i)).Nonempty ∧ centroid (core (w.2.2.seq i)) ∉ core (w.2.2.seq i) ∧
      symQ (startSet w) ∣ symQ (core (w.2.2.seq i)) ∧
      (core (w.2.2.seq i)).card = symQ (startSet w)) :
    (∀ i, ∃ s : ℂ, s ≠ 0 ∧ (core (w.2.2.seq i)).image (rel (centroid (core (w.2.2.seq i)))) =
      (Finset.range (symQ (startSet w)) ×ˢ {1}).image
        fun a => s * Complex.exp (2 * Real.pi * a.1 / symQ (startSet w) * Complex.I) * a.2) ∧
    ∀ i : Fin w.2.1, cenOf w.2.2.seq ⟨(i.1 + 1) % w.2.1, Nat.mod_lt _ w.2.2.length⟩ =
      !cenOf w.2.2.seq i := by
  have key : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ (core (w.2.2.seq i)).image
      (rel (centroid (core (w.2.2.seq i)))) = (Finset.range (symQ (startSet w)) ×ˢ {1}).image
        fun a => s * Complex.exp (2 * Real.pi * a.1 / symQ (startSet w) * Complex.I) * a.2 := by
    intro i
    obtain ⟨a, b, c, d⟩ := hS i
    obtain ⟨s, hs, M, h1, -, h3, h4⟩ := SymmetricDesign.Fan.exists_fan a b hq c
    have hM : M.card = 1 := by
      rw [d] at h3
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < symQ (startSet w)) (h3.trans (one_mul _).symm)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hM
    obtain rfl := Finset.mem_singleton.1 h1
    exact ⟨s, hs, h4⟩
  refine ⟨key, fun i => ?_⟩
  by_contra h
  have h : cenOf w.2.2.seq i = cenOf w.2.2.seq ⟨(i.1 + 1) % w.2.1, Nat.mod_lt _ w.2.2.length⟩ := by
    revert h
    cases cenOf w.2.2.seq i <;>
      cases cenOf w.2.2.seq ⟨(i.1 + 1) % w.2.1, Nat.mod_lt _ w.2.2.length⟩ <;> simp
  obtain ⟨s, hs, e⟩ := key i
  obtain ⟨s', hs', e'⟩ := key ⟨(i.1 + 1) % w.2.1, Nat.mod_lt _ w.2.2.length⟩
  exact w.2.2.consecutive i (directSim_of_cores (by rw [← cenOf_iff, ← cenOf_iff, h]) (hS i).1
    (SymmetricDesign.Fan.directSim_of_fan hs hs' e e'))

/-- **One instance is solved** if every pattern has fewer points than there are robots. -/
theorem solves (hR : Ranks) (w : SeqWorld) (p : ℕ → Plan w.2.1 g μ) (hw : Feasible w)
    (hq : 1 < symQ (startSet w)) (hs : ∀ i, (w.2.2.seq i).card < w.1)
    (hp : 3 ≤ alpha (startSet w) → (p (symQ (startSet w))).used + 3 ≤ alpha (startSet w) ∧
      Fits (p (symQ (startSet w))) (symQ (startSet w)) w.2.2.seq (cenOf w.2.2.seq)) :
    SolvesAbs (mprog p (cenOf w.2.2.seq)).R (mprog p (cenOf w.2.2.seq)).off w := by
  intro h hg hf h0
  replace hg : Run (mrule p (cenOf w.2.2.seq)) h := hg
  obtain ⟨hn, h2, hS⟩ := counts hw hq hs
  have ht0 : At h 0 (enc fun i => (w.2.2.start i, (.off : MC g μ))) := by
    show Turns.Quiet (h 0) ∧ cur (h 0) = _
    rw [h0]
    exact ⟨fun j => ⟨fun _ _ _ e => by simp [start] at e, fun _ e => by simp [start] at e⟩, rfl⟩
  obtain ⟨t1, -, ht1⟩ := phase_paint hg hf w.2.2.start ht0
  obtain ⟨T, T1, T2, T3, T4⟩ := crew_exists (g := g) (μ := μ) (st := w.2.2.start) hR rfl hq h2
  -- a formed state shows the pattern
  suffices ∃ G : Fin w.2.1 → ℕ → Prop, (∃ t, G ⟨0, w.2.2.length⟩ t) ∧
      (∀ i t, G i t → ∃ t' > t, G ⟨(i.1 + 1) % w.2.1, Nat.mod_lt _ w.2.2.length⟩ t') ∧
      ∀ i t, G i t → DirectSim (w.2.2.seq i) (points (h t).pos) by
    obtain ⟨G, g0, g1, g2⟩ := this
    obtain ⟨τ, hτ, hG⟩ := series w.2.2.length g0 g1
    exact ⟨τ, hτ, fun k => g2 _ _ (hG k)⟩
  have pos : ∀ {C : Cf w.1 g μ} {t}, At h t (enc C) → (h t).pos = fun i => (C i).1 :=
    fun hC => funext fun i => congrArg Prod.fst (congrFun hC.2 i)
  -- where the BLACK robots are, for the shown pattern
  have black : ∀ (i : Fin w.2.1) (B : Fin w.1 → P) (M : Finset ℂ), 1 ∈ M →
      ((cenOf w.2.2.seq i = true → ∀ k, T.job k = .black → B k = T.c) ∧
        (cenOf w.2.2.seq i = false → ∀ k, T.job k = .black → B k ∈ T.K)) →
      ∀ k, T.job k = .black → (B k = T.c ∧ Central (w.2.2.seq i)) ∨
        ∃ k' ∈ T.K, ∃ z ∈ M, rel T.c (B k) = z * rel T.c k' := by
    intro i B M h1 hB k hk
    cases hc : cenOf w.2.2.seq i with
    | true => exact .inl ⟨hB.1 hc k hk, (cenOf_iff _ _).1 hc⟩
    | false => exact .inr ⟨_, hB.2 hc k hk, 1, h1, (one_mul _).symm⟩
  by_cases h3 : 3 ≤ alpha (startSet w)
  · obtain ⟨hu, F⟩ := hp h3
    obtain ⟨T5, T6, T7⟩ := T3 h3
    have hT := T6 _ hu
    -- the painted configuration
    obtain ⟨U, hU, hUp⟩ : ∃ U : Fin w.1 → ℂ,
        (∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) → U i ∈ Cone (symQ (startSet w))) ∧
        ∀ i, (T.job i = .up false ∨ ∃ j, T.job i = .grp j) →
          w.2.2.start i = place T.c (T.sec i) (U i) := by
      choose! U a b using T7
      exact ⟨U, a, b⟩
    have hC : (fun i => (w.2.2.start i, mrole g μ (Finset.univ.image w.2.2.start) (w.2.2.start i))) =
        cfg T .init (.up false) U w.2.2.start := funext fun i => by
      have e1 : mrole g μ (Finset.univ.image w.2.2.start) (w.2.2.start i) = T.job i := (T1 i).symm
      rw [e1]
      rcases T.job_ok i with e | e | e | ⟨j, e⟩
      · rw [cfg_frame e, T2 i e, T5 i e]
      · rw [cfg_black e, e]
      · rw [cfg_lead e, e, hUp i (.inl e)]
      · rw [cfg_grp e, e, hUp i (.inr ⟨j, e⟩)]
    rw [hC] at ht1
    refine ⟨FormedAt p (cenOf w.2.2.seq) h T, round_first F hT hg hf hU ht1,
      fun i t ht => round_next F hT hg hf i t ht, fun i t ht => ?_⟩
    obtain ⟨B, hB, ht⟩ := ht
    obtain ⟨s, hs0, hform⟩ := F.forms i
    have m1 : (1 : ℂ) ∈ (p (symQ (startSet w))).marks i := Finset.mem_insert_self _ _
    rw [pos ht]
    refine shows (T := T) hs0 (hS i).1 hform (fun k => ?_) (fun k hk z hz => ?_) fun hc => ?_
    · rcases T.job_ok k with e | e | e | ⟨j, e⟩
      · rw [cfg_frame e]; exact .inr ⟨_, T.sec_mem k, 1, m1, (one_mul _).symm⟩
      · rw [cfg_black e]; exact black i B _ m1 hB k e
      · rw [cfg_lead e, cw_lead e]
        exact .inr ⟨_, T.sec_mem k, _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          rel_place _ _ _⟩
      · rw [cfg_grp e, cw_grp e]
        exact .inr ⟨_, T.sec_mem k, _, F.tar_marks i j, rel_place _ _ _⟩
    · simp only [Plan.marks, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      rcases hz with rfl | rfl | ⟨j, hj, rfl⟩
      · obtain ⟨r, hr, e⟩ := T.frames k hk
        exact ⟨r, by rw [cfg_frame hr, e, one_mul]⟩
      · obtain ⟨r, hr, e⟩ := hT.1 k hk
        exact ⟨r, by rw [cfg_lead hr, cw_lead hr, e]; exact rel_place _ _ _⟩
      · obtain ⟨r, hr, e⟩ := hT.2 j hj k hk
        exact ⟨r, by rw [cfg_grp hr, cw_grp hr, e]; exact rel_place _ _ _⟩
    · obtain ⟨r, hr⟩ := T.blacks
      exact ⟨r, by rw [cfg_black hr]; exact hB.1 ((cenOf_iff _ _).2 hc) r hr⟩
  · have hjob := T4 (not_le.1 h3)
    have htwo : ∀ i, (T.job i).isFrame ∨ T.job i = .black := fun i =>
      (hjob i).imp_left fun e => by rw [e]; trivial
    obtain ⟨hform, halt⟩ := alternate hq fun i => by
      obtain ⟨a, b, c, k, k1, k2, k3⟩ := hS i
      obtain rfl : k = 1 := by omega
      exact ⟨a, b, c, by rw [k3, one_mul]⟩
    have hC : (fun i => (w.2.2.start i, mrole g μ (Finset.univ.image w.2.2.start) (w.2.2.start i))) =
        cfg2 T false w.2.2.start := funext fun i => by
      have e1 : mrole g μ (Finset.univ.image w.2.2.start) (w.2.2.start i) = T.job i := (T1 i).symm
      rw [e1]
      rcases hjob i with e | e
      · have e' : (T.job i).isFrame := by rw [e]; trivial
        rw [cfg2_frame e', T2 i e', e]
      · rw [cfg2_black e, e]
    rw [hC] at ht1
    refine ⟨FormedTwo (cenOf w.2.2.seq) h T, two_first htwo hg hf _ ht1,
      fun i t ht => two_next htwo hg hf i _ (halt i) t ht, fun i t ht => ?_⟩
    obtain ⟨B, hB, ht⟩ := ht
    obtain ⟨s, hs0, hform⟩ := hform i
    rw [pos ht]
    refine shows (T := T) hs0 (hS i).1 hform (fun k => ?_) (fun k hk z hz => ?_) fun hc => ?_
    · rcases htwo k with e | e
      · rw [cfg2_frame e]
        exact .inr ⟨_, T.sec_mem k, 1, Finset.mem_singleton_self _, (one_mul _).symm⟩
      · rw [cfg2_black e]; exact black i B _ (Finset.mem_singleton_self _) hB k e
    · obtain rfl := Finset.mem_singleton.1 hz
      obtain ⟨r, hr, e⟩ := T.frames k hk
      exact ⟨r, by rw [cfg2_frame hr, e, one_mul]⟩
    · obtain ⟨r, hr⟩ := T.blacks
      exact ⟨r, by rw [cfg2_black hr]; exact hB.1 ((cenOf_iff _ _).2 hc) r hr⟩

/-! ### The results -/

/-- Theorem 17 for `q(start) > 1` when every pattern has fewer points than there are robots: one
protocol, which reads only the sequence and the set of the occupied pairs. -/
def SpareTarget : Prop := ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧ ∀ w : SeqWorld,
  Feasible w → 1 < symQ (startSet w) → (∀ i, (w.2.2.seq i).card < w.1) →
    SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w

/-- The colour bound for the same instances. -/
def SpareColours : Prop := ∀ w : SeqWorld, Feasible w → 1 < symQ (startSet w) →
  (∀ i, (w.2.2.seq i).card < w.1) → ∃ A : RuleProg, A.ReadsPairs ∧
    A.c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + 8 ∧ SolvesAbs A.R A.off w

/-- The target of S6 for Theorem 17: sequences with central and non-central patterns. -/
def MixedTarget : Prop := ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧ ∀ w : SeqWorld,
  Feasible w → 1 < symQ (startSet w) → Mixed w →
    SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w

/-- The target of S6 for the colour bound. -/
def MixedColours : Prop := ∀ w : SeqWorld, Feasible w → 1 < symQ (startSet w) → Mixed w →
  ∃ A : RuleProg, A.ReadsPairs ∧
    A.c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + 8 ∧ SolvesAbs A.R A.off w

/-- A feasible mixed sequence leaves a class free: condition (3') of the ruling on #6844. -/
theorem spare_of_mixed {w : SeqWorld} (hw : Feasible w) (hq : 1 < symQ (startSet w))
    (hm : Mixed w) (i : Fin w.2.1) : (w.2.2.seq i).card < w.1 :=
  lt_of_le_of_ne (hw.size i) fun h => hw.mixedSize ⟨hm, hq, i, h⟩

/-- A plan that is never used, for the numbers of frame points that do not occur. -/
def noPlan (S : Fin m → Finset P) (hm : 0 < m) : Plan m g (muS S) :=
  ⟨hm, fun _ _ => 0, fun _ => 0, fun i =>
    ⟨SymmetricDesign.Fan.occN S i, SymmetricDesign.Fan.occN_lt S i⟩, 0, fun _ => 0, 0⟩

/-- **The colour bound** `max (α(start)) (α(S)) + μ(S) + 8`, from `Ranks`. -/
theorem spareColours_of (hR : Ranks) : SpareColours := by
  intro w hw hq hs
  obtain ⟨hn, h2, hS⟩ := counts hw hq hs
  obtain ⟨p, hp⟩ : ∃ p : Plan w.2.1 (alpha (startSet w) - 3) (muS w.2.2.seq),
      3 ≤ alpha (startSet w) → p.used + 3 ≤ alpha (startSet w) ∧
        Fits p (symQ (startSet w)) w.2.2.seq (cenOf w.2.2.seq) := by
    by_cases h3 : 3 ≤ alpha (startSet w)
    · obtain ⟨p, hu, F⟩ := exists_fits (g := alpha (startSet w) - 3) w.2.2.seq w.2.2.length hq
        le_rfl fun i => by
          obtain ⟨a, b, c, k, -, k2, k3⟩ := hS i
          exact ⟨a, b, c, by rw [k3]; exact Nat.mul_le_mul_right _ (by omega)⟩
      exact ⟨p, fun _ => ⟨by omega, F⟩⟩
    · exact ⟨noPlan _ w.2.2.length, fun h => absurd h h3⟩
  refine ⟨mprog (fun _ => p) (cenOf w.2.2.seq), mprog_readsPairs _ _, ?_,
    solves hR w _ hw hq hs hp⟩
  rw [mprog_c]
  have := le_max_left (alpha (startSet w)) (alphaS w.2.2.seq)
  omega

/-- The largest size of a core. -/
def coreMax (S : SeqData) : ℕ := Finset.univ.sup fun i => (core (S.2 i)).card

/-- The plan for the sequence `S` and `q` frame points, if there is one. -/
def planOf (S : SeqData) (hm : 0 < S.1) (q : ℕ) : Plan S.1 (coreMax S) (muS S.2) :=
  if h : ∃ p : Plan S.1 (coreMax S) (muS S.2),
    p.used = coreMax S / q - 2 ∧ Fits p q S.2 (cenOf S.2) then h.choose else noPlan S.2 hm

/-- The protocol: it reads the sequence only. -/
def protocol (S : SeqData) : RuleProg :=
  if hm : 0 < S.1 then mprog (planOf S hm) (cenOf S.2)
  else mprog (m := 1) (g := 0) (fun _ => noPlan (fun _ => ∅) one_pos) fun _ => false

/-- **Theorem 17 for `q(start) > 1` when every pattern leaves a robot free**, from `Ranks`. -/
theorem spareTarget_of (hR : Ranks) : SpareTarget := by
  refine ⟨protocol, fun S => ?_, fun w hw hq hs => ?_⟩
  · unfold protocol; split_ifs <;> exact mprog_readsPairs _ _
  · obtain ⟨hn, h2, hS⟩ := counts hw hq hs
    have e : protocol w.2.2.data = mprog (planOf w.2.2.data w.2.2.length) (cenOf w.2.2.seq) :=
      dite_eq_left w.2.2.length
    rw [e]
    refine solves hR w _ hw hq hs fun h3 => ?_
    set q := symQ (startSet w) with hqd
    have hle : ∀ i, (core (w.2.2.seq i)).card ≤ coreMax w.2.2.data :=
      fun i => Finset.le_sup (f := fun i => (core (w.2.2.seq i)).card) (Finset.mem_univ i)
    have hsup : coreMax w.2.2.data < alpha (startSet w) * q := by
      refine (Finset.sup_lt_iff ?_).2 fun i _ => ?_
      · exact Nat.mul_pos (by omega) (by omega)
      · obtain ⟨-, -, -, k, -, k2, k3⟩ := hS i
        show (core (w.2.2.seq i)).card < _
        rw [k3]; exact Nat.mul_lt_mul_of_pos_right k2 (by omega)
    have hdiv : coreMax w.2.2.data / q < alpha (startSet w) :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsup)
    have hex : ∃ p : Plan w.2.2.data.1 (coreMax w.2.2.data) (muS w.2.2.data.2),
        p.used = coreMax w.2.2.data / q - 2 ∧ Fits p q w.2.2.data.2 (cenOf w.2.2.data.2) :=
      exists_fits (g := coreMax w.2.2.data) w.2.2.seq w.2.2.length hq
        ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)) fun i => by
          obtain ⟨a, b, c, k, -, -, k3⟩ := hS i
          refine ⟨a, b, c, ?_⟩
          have h1 : k ≤ coreMax w.2.2.data / q := by
            rw [Nat.le_div_iff_mul_le (by omega), ← k3]; exact hle i
          rw [k3]; exact Nat.mul_le_mul_right _ (by omega)
    have hp : planOf w.2.2.data w.2.2.length q = hex.choose := dite_eq_left hex
    rw [hp]
    exact ⟨by rw [hex.choose_spec.1]; omega, hex.choose_spec.2⟩

/-- **Theorem 17 for `q(start) > 1` and mixed sequences** (S6), from `Ranks`. -/
theorem mixedTarget_of (hR : Ranks) : MixedTarget := by
  obtain ⟨A, h1, h2⟩ := spareTarget_of hR
  exact ⟨A, h1, fun w hw hq hm => h2 w hw hq (spare_of_mixed hw hq hm)⟩

/-- **The colour bound for mixed sequences** (S6), from `Ranks`. -/
theorem mixedColours_of (hR : Ranks) : MixedColours := fun w hw hq hm =>
  spareColours_of hR w hw hq (spare_of_mixed hw hq hm)

end

end MobilityMatters.Survey.PatternSequences.Lights.Mixed
