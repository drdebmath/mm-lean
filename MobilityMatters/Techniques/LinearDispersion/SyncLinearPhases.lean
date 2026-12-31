module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearDesign

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: bulk test, joint invariant of phase G, round 0 (hub task 7583)

`SyncLinearDesign` reduces general-start synchronous dispersion in `O(k)` rounds to eight named
obligations about the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1 p. 21
(Theorem 8.1; merging idea p. 20), never the printed algorithm**.  This file

* proves the first obligation, `StartOk` (`startOk`);
* defines the joint invariant of the growth phase for all trees together, `GrowInv`, which the
  obligations `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk` need, and states it as `GrowInvOk`;
* proves that the other clauses of `Grown` do not give the clause `met` (`grown_without_door`);
* reports a bulk test of the rule.

## Status

| source | Lean name | status |
|---|---|---|
| our completion, round 0: obligation 1 | `startOk` | PROVED (no hypothesis beyond those in `StartOk`) |
| one round from the initial light | `round_zero`, `start_reg` | PROVED (synchronous run) |
| a snapshot without pointers is a `Forest` | `Flat`, `Flat.same_iff`, `Flat.forest` | PROVED (hypothesis: `Flat`) |
| child lists as binary trees, the walk of a tour | `Kids`, `Visit`, `Kids.tour`, `pairs` | DEFINED |
| joint invariant of phase G at a slot boundary | `GrowInv` | DEFINED |
| `GrowInv` holds at every slot boundary of phase G | `GrowInvOk` | PROVED in `SyncLinearClaim` (`growInvOk`); the induction step is assembled there from `SyncLinearGrow`, `SyncLinearCover`, `SyncLinearExpand` and the claimed and foreign slots of EXPAND |
| the clause `met` of `Grown`, and the other clauses | `GrownMet`, `GrownButMet` | DEFINED; that runs satisfy them is tested, not proved |
| `Grown` is `GrownButMet` and `GrownMet` | `grown_iff` | PROVED (no hypothesis) |
| `GrownButMet` allows a leader with event `meet` and no `MeetAt` | `grown_without_door` | PROVED (one snapshot, not a run) |
| obligations 2 to 8 of `SyncLinearDesign` | `UnifyOk` … `RegOk` | `UnifyOk`, `CoverOk`, `UncoverOk`, `LinkOk` PROVED (see above and `SyncLinearClaim`); `GrowEndOk` and `ExpandOk` PROVED in `SyncLinearSettle` (`growEndOk`, `expandOk`, from `SyncLinearEnd.ExpandBy`, proved there as `expandBy`); `RegOk 1792` PROVED in `SyncLinearSettle` (`regOk`) |

No survey row follows from this file.

## The joint invariant

At a slot boundary (`T % 8 = 0`) every settled robot is at its first home and every coverer has
finished its trip, so a tree is a set of *sites*: the homes, and the second homes of the robots that
cover two nodes.  `GrowInv` says: all sites and neutral robots are on different nodes; frozen trees and
neutral robots are as they were at the end of phase U; the sites of an active label form one tree, given
by a term `τ : Kids Site` whose pointers are the registers; and the leader is at an entry of the walk
`τ.tour`, with a description of its team for each mode:

* COVER: the sites emitted so far are paired in order, one coverer for each pair, and nobody else covers;
* EXPAND: every site the tour has entered before leads only to own sites (this is what excludes a dead
  end), `⌊t₀/2⌋` coverers with `t₀ = t - added`, and the state of the probe or of the claim;
* RET, UNCOVER: no second home among the sites already visited;
* a claim under way: the first child of the leader's site is the claimed port already, so the tree is
  read with the old value `vf` there (`fix`).

It is a candidate.  That it is inductive is proved for the modes RET, UNCOVER and COVER and for stopped
leaders (`SyncLinearGrow`, `SyncLinearCover`), for the slots of EXPAND in which no leader claims or
meets a foreign node (`SyncLinearExpand.growInv_plain`), and for the claimed and foreign slots of EXPAND
(`SyncLinearClaim`); `SyncLinearClaim.growInvOk` assembles these into `GrowInvOk`.

**Changed on 29 Dec 2026** (hub task 7610).  The first version was not inductive.  Three things were added:

* `carry`: from slot 1 on a leader has `carry = true`; otherwise its unsettled robots do not follow it;
* `answer`: a leader without a claim has `ok = 0`; the next claim begins with this value (`ClaimAway`);
* in `ExpandInv`, `scan = 0` before the leader begins to work at an entry.

These clauses were **not** part of the bulk test below.  They were checked by a smaller program, which
runs `core` from this library: 150 random runs, 3 to 10 nodes, 1 to 3 groups, `k = n`, stages
`N = 1, …, 8`, 15620 pairs of a leader and a slot, and no clause failed.  No planted fault was tried
with that program.

**Changed again on 29 Dec 2026** (hub task 7717).  `ExpandInv` now also says `scan ≤ 1` while the robots
probe or claim.  Without it the slot step is false: `SyncLinearExpand.gap_old`, `gap_breaks` (one snapshot,
not a run).  This clause and the three above were then tested together with `core` on 160 random runs, and
planted faults were caught; the numbers are in `SyncLinearExpand`.

## What the test covered (evidence, not a proof)

The registers, `core` and `fields` were cut out of `SyncLinearDesign.lean` by line numbers and compiled
as they are (Lean 4.35.0-rc4, without Mathlib); no translation of the rule.  The *checker* is a separate
hand-written Lean program that decides the clauses, so it could differ from the Props; it is not verified.
At the phase boundaries: every clause of `StageInv`, `Unified`, `Grown`, `Linked`; at the tour
boundaries: `IterAt`, `ExpandAt`, `UncoverAt` with their slot bounds, and `Stopped`; at the slot
boundaries of phase G: `GrowInv`; after every executed round: the bound of `FieldsOk`; at the end: the
time bound and the dispersion of `SyncLinearCert`.

* All connected port-labelled graphs with 4 nodes and no loop, all starts, all `k ≤ 4`: 36380 runs,
  one for each class under renaming of the nodes (873120 before renaming).
* The same with at most 3 nodes, with and without self-loops: 4761 runs.
* Random graphs of nine kinds, up to 40 nodes, about a quarter of them with self-loops, about two thirds
  of the runs with `k = n`, several groups: 17160 runs, among them 500 with the co-located lights in
  the exact order of `views`; the others in the order of the labels or shuffled.
* **No clause failed.**  Least number of spare slots: COVER 4, EXPAND 33, UNCOVER 3.  Growth used at
  most `56 N` of its `300 N + 40` slots; at most 5626 rounds per robot.  These runs were made before the clause `Forest.top` was added (29 Dec 2026), and it is not said here that they tested it.

A stretch in which only the clocks change is skipped; 105 runs with and without skipping gave the same
end state and time.  Controls: 14 broken variants of `core` were each caught, and each clause of the four
snapshot structures and of `GrowInv` rejected at least one planted fault (about half of the faults in a
single register change nothing that is read again, and pass).  *Not tested*: graphs with 4 nodes and loops exhaustively, 5 nodes
exhaustively, more than 40 nodes.

## `Grown` and `LinkOk`

`Grown.stopped` is satisfied by a component of at least `2N` robots whatever its leader's event is.  A
leader with event `meet` starts the tours of phase L to a door, and `grown_without_door` shows that the
clauses `GrownButMet` do not give it one.  So `Grown` has the clause `met`, which is `GrownMet`
(`grown_iff`).  In all tested runs each such leader had a `MeetAt`.

Import closure: that of `SyncLinearDesign` (37 files, measured by the coordinator) and this file, 38.

Moved from `Survey/Dispersion/SyncLinearPhases.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.SyncLinearPhases

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.LinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign

variable {n D k : ℕ}

/-! ## Snapshots without pointers -/

/-- Nobody is neutral, no settled robot has a pointer, and on the node of each robot there is exactly
one settled robot, whose identifier is the label. -/
structure Flat (S : Snap n D k) : Prop where
  roles : ∀ i, S.role i = .stl ∨ S.role i = .free ∨ S.role i = .lead
  par : ∀ i, S.role i = .stl → (S.reg i).rec0.par = none
  link : ∀ i, S.role i = .stl → (S.reg i).rec0.link = none
  kid : ∀ i, S.role i = .stl → (S.reg i).rec0.kid = none
  root : ∀ i, S.role i = .stl → (S.reg i).rec0.root = true
  boss : ∀ i, ∃ r, S.role r = .stl ∧ S.pos i = S.pos r ∧ (S.reg r).id = (S.reg i).lab
  uniq : ∀ i j, S.role i = .stl → S.role j = .stl → S.pos i = S.pos j → i = j

namespace Flat

variable {S : Snap n D k}

theorem upPort_none (h : Flat S) (i : Fin k) (hi : S.role i = .stl) (b : Bool) :
    upPort (S.reg i) b = none := by
  cases b
  · exact h.link i hi
  · exact h.par i hi

theorem not_points (h : Flat S) (i : Fin k) (b : Bool) (j : Fin k) : ¬ S.Points i b j := by
  rintro ⟨hi, -, p, hp, -⟩
  rw [h.upPort_none i hi b] at hp
  exact absurd hp (by simp)

theorem same_boss (h : Flat S) (i r : Fin k) (hr : S.role r = .stl) (hp : S.pos i = S.pos r) :
    S.Same i r := by
  rcases h.roles i with hi | hi
  · rw [h.uniq i r hi hr hp]
    exact Snap.Same.refl r
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨hi, hr, hp⟩)

/-- The components are the groups of the nodes. -/
theorem same_iff (h : Flat S) (i j : Fin k) : S.Same i j ↔ S.pos i = S.pos j := by
  constructor
  · intro hij
    induction hij with
    | rel a b hab =>
      rcases hab with ⟨c, hc⟩ | ⟨-, -, hc⟩
      · exact absurd hc (h.not_points a c b)
      · exact hc
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hp
    obtain ⟨r, hr, hir, -⟩ := h.boss i
    exact (h.same_boss i r hr hir).trans (h.same_boss j r hr (hp.symm.trans hir)).symm

theorem forest (h : Flat S) : S.Forest where
  apart := by
    intro i j hij hi hj hp
    have h1 : ∀ a, S.role a = .stl ∨ S.role a = .neu → S.role a = .stl := by
      intro a ha
      rcases ha with ha | ha
      · exact ha
      · rcases h.roles a with h2 | h2 | h2
        · exact h2
        · rw [ha] at h2; exact absurd h2 (by decide)
        · rw [ha] at h2; exact absurd h2 (by decide)
    exact hij (h.uniq i j (h1 i hi) (h1 j hj) hp)
  home := by
    intro i _
    obtain ⟨r, hr, hp, -⟩ := h.boss i
    exact ⟨r, hr, hp⟩
  ups := fun i b hi hb => absurd (h.upPort_none i hi b) hb
  kids := by
    intro j hj
    refine ⟨[], List.nodup_nil, fun x => ⟨fun hx => absurd hx (by simp), fun hx => ?_⟩, ?_⟩
    · exact absurd hx (h.not_points x.1 x.2 j)
    · exact h.kid j hj
  tree := by
    intro i _
    obtain ⟨r, hr, hp, -⟩ := h.boss i
    have h1 : S.edges i = ∅ := by
      ext x
      constructor
      · intro hx
        simp only [Snap.edges, Finset.mem_filter] at hx
        exact absurd (h.upPort_none x.1 hx.2.2.1 x.2) hx.2.2.2
      · intro hx
        exact absurd hx (Finset.notMem_empty x)
    have h2 : S.settled i = {r} := by
      ext j
      rw [Finset.mem_singleton]
      constructor
      · intro hj
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
        exact h.uniq j r h4 hr (((h.same_iff i j).1 (S.mem_team.1 h3)).symm.trans hp)
      · rintro rfl
        exact Finset.mem_filter.2 ⟨S.mem_team.2 ((h.same_iff i j).2 hp), hr⟩
    rw [h1, h2, Finset.card_empty, Finset.card_singleton]
  root := by
    intro i _
    obtain ⟨r, hr, hp, -⟩ := h.boss i
    refine ⟨r, ⟨(h.same_iff i r).2 hp, hr, h.root r hr⟩, ?_⟩
    rintro j ⟨h1, h2, -⟩
    exact h.uniq j r h2 hr (((h.same_iff i j).1 h1).symm.trans hp)
  label := by
    intro i _
    obtain ⟨r, -, hp, hl⟩ := h.boss i
    exact ⟨r, (h.same_iff i r).2 hp, hl⟩
  top := fun i hi _ => ⟨h.par i hi, h.link i hi⟩

end Flat

/-! ## Round 0 -/

/-- The least element of a list and a further number. -/
theorem foldr_min_le (l : List ℕ) (b : ℕ) : l.foldr min b ≤ b ∧ ∀ x ∈ l, l.foldr min b ≤ x := by
  induction l with
  | nil => exact ⟨le_rfl, fun x hx => absurd hx (by simp)⟩
  | cons a l ih =>
    refine ⟨(min_le_right _ _).trans ih.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 x hx)

theorem foldr_min_mem (l : List ℕ) (b : ℕ) : l.foldr min b = b ∨ l.foldr min b ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rcases min_choice a (l.foldr min b) with h | h
    · exact Or.inr (by rw [List.foldr_cons, h]; exact List.mem_cons_self)
    · rcases ih with h1 | h1
      · exact Or.inl (by rw [List.foldr_cons, h, h1])
      · exact Or.inr (by rw [List.foldr_cons, h]; exact List.mem_cons_of_mem _ h1)

/-- The decoded light at the beginning. -/
theorem view_zero (R : Run n D k) (i : Fin k) :
    view (R.lt 0 i) = { id := R.lab i, fresh := true } := by
  rw [R.hlt0 i]
  simp only [view, slInit, decode_encode, Option.getD_some]

theorem mem_views_of_mem {co : Multiset (AMem 1 D)} {m : AMem 1 D} (hm : m ∈ co) :
    view m ∈ views co :=
  List.mem_map.2 ⟨key m, (Multiset.mem_sort _).2 (Multiset.mem_map_of_mem key hm), unkey_key m⟩

theorem firstStep_id (o : Reg) (co : List Reg) : (firstStep o co).id = o.id := by
  unfold firstStep
  dsimp only
  split <;> rfl

/-- The first round of a synchronous run: nobody moves, and `firstStep` gives the registers. -/
theorem round_zero (R : Run n D k) (hs : Sync R) (i : Fin k) :
    R.pos (0 + 1) i = R.pos 0 i ∧
    view (R.lt (0 + 1) i) = firstStep { id := R.lab i, fresh := true }
      (views (coLights (R.pos 0) (R.lt 0) i)) := by
  obtain ⟨hp, hl⟩ := R.hact 0 i (by rw [hs]; trivial)
  have hc : core (R.G.degree (R.pos 0 i)) (revN (R.G.rev (R.pos 0 i))) (view (R.lt 0 i))
      (views (coLights (R.pos 0) (R.lt 0) i)) =
      (firstStep { id := R.lab i, fresh := true } (views (coLights (R.pos 0) (R.lt 0) i)), none) := by
    rw [view_zero R i]
    exact ite_eq_left rfl
  have hr : slRule D (R.G.degree (R.pos 0 i)) (R.G.rev (R.pos 0 i)) (R.lt 0 i)
      (coLights (R.pos 0) (R.lt 0) i) =
      (store (R.lt 0 i) (firstStep { id := R.lab i, fresh := true }
        (views (coLights (R.pos 0) (R.lt 0) i))), .stay) := by
    simp only [slRule, hc]
    rfl
  rw [hr] at hp hl
  refine ⟨hp, ?_⟩
  have hid : (firstStep { id := R.lab i, fresh := true }
      (views (coLights (R.pos 0) (R.lt 0) i))).id = (R.lt 0 i).label.getD 0 := by
    rw [firstStep_id, R.label_eq 0 i]
    rfl
  clear hr hc hp
  generalize firstStep { id := R.lab i, fresh := true }
    (views (coLights (R.pos 0) (R.lt 0) i)) = a at hl hid ⊢
  dsimp only at hl
  rw [hl]
  exact view_store (R.lt 0 i) a hid

/-- After round 0 the least identifier `r` of each node is settled there, and it is the label of all
robots of the node. -/
theorem start_reg (R : Run n D k) (hs : Sync R) (i : Fin k) :
    ∃ r, R.pos 0 r = R.pos 0 i ∧ (∀ j, R.pos 0 j = R.pos 0 i → R.lab r ≤ R.lab j) ∧
      ((r = i ∧ view (R.lt 1 i) = stlReg (R.lab i) (R.lab r) 1 0 { root := true }) ∨
        (r ≠ i ∧ view (R.lt 1 i) = freeReg (R.lab i) (R.lab r) 1 0)) := by
  have h1 : view (R.lt 1 i) = _ := (round_zero R hs i).2
  have hle := foldr_min_le ((views (coLights (R.pos 0) (R.lt 0) i)).map (·.id)) (R.lab i)
  have hmem := foldr_min_mem ((views (coLights (R.pos 0) (R.lt 0) i)).map (·.id)) (R.lab i)
  unfold firstStep at h1
  dsimp only at h1
  generalize ((views (coLights (R.pos 0) (R.lt 0) i)).map (·.id)).foldr min (R.lab i) = m
    at h1 hle hmem
  have hall : ∀ j, R.pos 0 j = R.pos 0 i → m ≤ R.lab j := by
    intro j hj
    by_cases hji : j = i
    · rw [hji]; exact hle.1
    · have h2 : R.lt 0 j ∈ coLights (R.pos 0) (R.lt 0) i :=
        Multiset.mem_map.2 ⟨j, Finset.mem_def.1 (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji, hj⟩), rfl⟩
      have h3 : R.lab j = (view (R.lt 0 j)).id := by rw [view_zero R j]
      rw [h3]
      exact hle.2 _ (List.mem_map_of_mem (mem_views_of_mem h2))
  obtain ⟨r, hr, hrm⟩ : ∃ r, R.pos 0 r = R.pos 0 i ∧ R.lab r = m := by
    rcases hmem with h2 | h2
    · exact ⟨i, rfl, h2.symm⟩
    · obtain ⟨b, hb, hbm⟩ := List.mem_map.1 h2
      obtain ⟨x, hx, rfl⟩ := mem_views hb
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
      refine ⟨j, (Finset.mem_filter.1 (Finset.mem_def.2 hj)).2.2, ?_⟩
      rw [← hbm, view_zero R j]
  refine ⟨r, hr, fun j hj => hrm ▸ hall j hj, ?_⟩
  by_cases hri : r = i
  · refine Or.inl ⟨hri, ?_⟩
    have h2 : (m == R.lab i) = true := by rw [← hrm, hri]; exact beq_self_eq_true _
    rw [h1, ite_eq_left h2, hrm]
  · refine Or.inr ⟨hri, ?_⟩
    have h2 : ¬ (m == R.lab i) = true := by
      intro h3
      exact hri (R.hlab (hrm.trans (beq_iff_eq.1 h3)))
    rw [h1, ite_eq_right h2, hrm]

theorem flat_one (R : Run n D k) (hs : Sync R) : Flat (snap R 1) := by
  have hpos : ∀ i, R.pos 1 i = R.pos 0 i := fun i => (round_zero R hs i).1
  -- a settled robot is the least of its node
  have hstl : ∀ i, (snap R 1).role i = .stl →
      view (R.lt 1 i) = stlReg (R.lab i) (R.lab i) 1 0 { root := true } ∧
      ∀ j, R.pos 0 j = R.pos 0 i → R.lab i ≤ R.lab j := by
    intro i hi
    obtain ⟨r, _, h2, h3 | h3⟩ := start_reg R hs i
    · obtain ⟨rfl, h3⟩ := h3
      exact ⟨h3, h2⟩
    · have h4 : (view (R.lt 1 i)).role = .stl := hi
      rw [h3.2] at h4
      exact absurd h4 (by simp [freeReg])
  have hrec : ∀ i, (snap R 1).role i = .stl → ((snap R 1).reg i).rec0 = { root := true } := by
    intro i hi
    change (view (R.lt 1 i)).rec0 = _
    rw [(hstl i hi).1]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨r, _, _, h3 | h3⟩ := start_reg R hs i
    · left
      change (view (R.lt 1 i)).role = _
      rw [h3.2]; rfl
    · right; left
      change (view (R.lt 1 i)).role = _
      rw [h3.2]; rfl
  · intro i hi; rw [hrec i hi]
  · intro i hi; rw [hrec i hi]
  · intro i hi; rw [hrec i hi]
  · intro i hi; rw [hrec i hi]
  · intro i
    obtain ⟨r, h1, h2, h3⟩ := start_reg R hs i
    have hlab : (view (R.lt 1 i)).lab = R.lab r := by
      rcases h3 with h3 | h3 <;> rw [h3.2] <;> rfl
    -- `r` is its own least robot
    obtain ⟨r', h4, h5, h6⟩ := start_reg R hs r
    have h7 : r' = r := R.hlab (le_antisymm (h5 r rfl) (h2 r' (h4.trans h1)))
    have h8 : view (R.lt 1 r) = stlReg (R.lab r) (R.lab r') 1 0 { root := true } := by
      rcases h6 with h6 | h6
      · exact h6.2
      · exact absurd h7 h6.1
    refine ⟨r, ?_, ?_, ?_⟩
    · change (view (R.lt 1 r)).role = _
      rw [h8]; rfl
    · change R.pos 1 i = R.pos 1 r
      rw [hpos, hpos, h1]
    · change (view (R.lt 1 r)).id = (view (R.lt 1 i)).lab
      rw [hlab, h8]; rfl
  · intro i j hi hj hij
    have h1 : R.pos 0 i = R.pos 0 j := by
      have h2 : R.pos 1 i = R.pos 1 j := hij
      rwa [hpos, hpos] at h2
    exact R.hlab (le_antisymm ((hstl i hi).2 j h1.symm) ((hstl j hj).2 i h1))

/-- **Obligation 1 of `SyncLinearDesign`**: the invariant `I(1)` holds after the first round. -/
theorem startOk : StartOk := by
  intro n D k R hs
  refine ⟨(flat_one R hs).forest, fun i => ?_, fun i _ => ?_⟩
  · change StageReg 1 (view (R.lt 1 i))
    obtain ⟨r, _, _, h3 | h3⟩ := start_reg R hs i
    · rw [h3.2]
      exact Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)
    · rw [h3.2]
      exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Finset.card_pos.2 ⟨i, (snap R 1).mem_team.2 (Snap.Same.refl i)⟩

/-! ## The other clauses of `Grown` say nothing about the door of a large tree -/

/-- The clause `met` of `Grown`: every leader with the event `meet` has met a foreign tree. -/
def GrownMet (S : Snap n D k) (N : ℕ) : Prop :=
  ∀ ld, S.role ld = .lead → (S.reg ld).ev = .meet → ∃ v p y, MeetAt S N ld v p y

/-- The path of 2 nodes. -/
def twoNodes : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v.rev
  nbr_inj := fun _ p q _ _ h => absurd (Subsingleton.elim p q) h
  rev := fun _ p => p
  rev_valid := fun _ p _ => p.2
  rev_spec := fun v _ _ => Fin.rev_rev v

/-- A settled robot and a leader with the event `meet` on one node, at the end of phase G, `N = 1`. -/
def noDoor : Snap 2 1 2 where
  G := twoNodes
  pos := fun _ => 0
  reg := ![stlReg 0 0 1 (L0 1) { root := true }, leadReg 1 0 1 (L0 1) 2 1 .meet]

theorem noDoor_flat : Flat noDoor where
  roles := by intro i; fin_cases i <;> simp [noDoor, Snap.role, stlReg, leadReg]
  par := by intro i; fin_cases i <;> simp [noDoor, Snap.role, stlReg, leadReg]
  link := by intro i; fin_cases i <;> simp [noDoor, Snap.role, stlReg, leadReg]
  kid := by intro i; fin_cases i <;> simp [noDoor, Snap.role, stlReg, leadReg]
  root := by intro i; fin_cases i <;> simp [noDoor, Snap.role, stlReg, leadReg]
  boss := by
    intro i
    refine ⟨0, rfl, rfl, ?_⟩
    fin_cases i <;> simp [noDoor, stlReg, leadReg]
  uniq := by
    intro i j hi hj _
    fin_cases i <;> fin_cases j <;> simp_all [noDoor, Snap.role, stlReg, leadReg]

theorem noDoor_team (i : Fin 2) : (noDoor.team i).card = 2 := by
  have h : noDoor.team i = Finset.univ := by
    ext j
    exact ⟨fun _ => Finset.mem_univ j, fun _ => noDoor.mem_team.2 ((noDoor_flat.same_iff i j).2 rfl)⟩
  rw [h]
  rfl

/-- All clauses of `Grown` but `met`. -/
structure GrownButMet (S₀ S : Snap n D k) (N : ℕ) : Prop where
  forest : S.Forest
  regs : ∀ i, PhaseReg N (L0 N) (S.reg i)
  mono : ∀ i j, S₀.Same i j → S.Same i j
  old : ∀ i, S.role i ≠ .neu → ∃ j, S₀.role j ≠ .neu ∧ S.Same i j
  stopped : ∀ i, S.role i = .free ∨ S.role i = .lead →
    2 * N ≤ (S.team i).card ∨ ∃ ld v p y, S.Same i ld ∧ MeetAt S N ld v p y

/-- `Grown` is `GrownButMet` together with the clause `GrownMet`. -/
theorem grown_iff (S₀ S : Snap n D k) (N : ℕ) :
    Grown S₀ S N ↔ GrownButMet S₀ S N ∧ GrownMet S N :=
  ⟨fun h => ⟨⟨h.forest, h.regs, h.mono, h.old, h.stopped⟩, h.met⟩,
    fun h => ⟨h.1.forest, h.1.regs, h.1.mono, h.1.old, h.1.stopped, h.2⟩⟩

/-- **The other clauses of `Grown` do not give a leader with the event `meet` a door**: the snapshot
`noDoor` satisfies them for `N = 1` (its only component has `2N` robots), and `GrownMet` fails. -/
theorem grown_without_door : GrownButMet noDoor noDoor 1 ∧ ¬ GrownMet noDoor 1 := by
  refine ⟨⟨noDoor_flat.forest, ?_, fun _ _ h => h, fun i hi => ⟨i, hi, Snap.Same.refl i⟩, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inr (Or.inl ⟨0, { root := true }, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨0, 2, 1, .meet, rfl⟩))
  · intro i _
    exact Or.inl (by rw [noDoor_team i])
  · intro h
    obtain ⟨v, p, y, hM⟩ := h 1 rfl rfl
    have h1 := hM.active.small
    rw [noDoor_team 1] at h1
    omega

/-! ## Trees as child lists, and the walk of a tour -/

/-- A child list as a binary tree: `node x kid sib` is the node `x` with its child list `kid`, followed
by the list `sib` of its later siblings.  This is the shape of the registers. -/
inductive Kids (α : Type) where
  | nil
  | node (x : α) (kid sib : Kids α)

/-- One entry of a tour: the site, its depth, and the child from which the tour came back; `none` when
the tour enters the site from its parent. -/
structure Visit (α : Type) where
  site : α
  dep : ℕ
  came : Option α

namespace Kids

variable {α : Type}

/-- All sites, parents first. -/
def sites : Kids α → List α
  | nil => []
  | node x a b => x :: (a.sites ++ b.sites)

/-- The walk through a child list of `y`, which has depth `d`. -/
def walk (y : α) (d : ℕ) : Kids α → List (Visit α)
  | nil => []
  | node x a b => ⟨x, d + 1, none⟩ :: (walk x (d + 1) a ++ ⟨y, d, some x⟩ :: walk y d b)

/-- The tour of a tree from its root. -/
def tour : Kids α → List (Visit α)
  | nil => []
  | node r a _ => ⟨r, 0, none⟩ :: walk r 0 a

end Kids

/-- Consecutive pairs of a list; a last single entry is dropped. -/
def pairs {α : Type} : List α → List (α × α)
  | x :: y :: l => (x, y) :: pairs l
  | _ => []

/-! ## Sites -/

/-- A home of a settled robot: the first (`false`) or, for a coverer, the second (`true`). -/
abbrev Site (k : ℕ) : Type := Fin k × Bool

/-- The way out of a coverer, as a list of ports. -/
def outs (a : Reg) : List ℕ := [a.o0, a.o1, a.o2].take a.plen

/-- The way back of a coverer. -/
def backs (a : Reg) : List ℕ := [a.b0, a.b1, a.b2].take a.plen

section Sites

variable (S : Snap n D k)

/-- The node at the end of a list of ports. -/
def pathEnd : Fin n → List ℕ → Option (Fin n)
  | v, [] => some v
  | v, p :: l => (S.hop v p).bind fun u => pathEnd u l

/-- Is `x` a site? -/
def IsSite (x : Site k) : Prop := S.role x.1 = .stl ∧ (x.2 = true → (S.reg x.1).two = true)

/-- The node of a site, at a slot boundary. -/
def sitePos (x : Site k) : Option (Fin n) :=
  if x.2 then pathEnd S (S.pos x.1) (outs (S.reg x.1)) else some (S.pos x.1)

/-- The record of a site. -/
def siteRec (x : Site k) : NodeRec := if x.2 then (S.reg x.1).rec1 else (S.reg x.1).rec0

/-- A site of the tree with the label `l`. -/
def OwnSite (l : ℕ) (x : Site k) : Prop := IsSite S x ∧ (S.reg x.1).lab = l

/-- The node `v` is a site of the tree with the label `l`. -/
def Own (l : ℕ) (v : Fin n) : Prop := ∃ x, OwnSite S l x ∧ sitePos S x = some v

/-- The node `v` is a site of another labelled tree. -/
def Foreign (l : ℕ) (v : Fin n) : Prop :=
  ∃ x, IsSite S x ∧ (S.reg x.1).lab ≠ l ∧ sitePos S x = some v

/-- All ports `p < d` of the node `v` lead to sites of the tree `l`. -/
def ClosedTo (l : ℕ) (v : Fin n) (d : ℕ) : Prop := ∀ p < d, ∃ u, S.hop v p = some u ∧ Own S l u

/-- The first child of a site; `fix = some (w, o)` reads `o` at the site `w`. -/
def kidOf (fix : Option (Site k × Option ℕ)) (x : Site k) : Option ℕ :=
  match fix with
  | some (w, o) => if w = x then o else (siteRec S x).kid
  | none => (siteRec S x).kid

/-- The registers hold the child list `F` of the site `y`, beginning at the port `o` of `y`. -/
def Rep (fix : Option (Site k × Option ℕ)) : Site k → Option ℕ → Kids (Site k) → Prop
  | _, o, .nil => o = none
  | y, o, .node x a b => ∃ p v u, o = some p ∧ sitePos S y = some v ∧ S.hop v p = some u ∧
      sitePos S x = some u ∧ (siteRec S x).par = some (revN (S.G.rev v) p) ∧
      Rep fix x (kidOf S fix x) a ∧ Rep fix y (siteRec S x).sib b

/-- The next port of the tour at an entry: the first child, or the sibling after the child from which
it came. -/
def nxt (v : Visit (Site k)) : Option ℕ :=
  match v.came with
  | none => (siteRec S v.site).kid
  | some c => (siteRec S c).sib

/-- Does COVER take the site into its order at this entry?  Even depth: at the first visit; odd depth:
at the last. -/
def emits (v : Visit (Site k)) : Bool :=
  if v.dep % 2 = 0 then v.came.isNone else (nxt S v).isNone

/-- **The tree of the label `l`** is `τ`, with the root `r`; `door`: it met a foreign tree. -/
structure TreeInv (l : ℕ) (fix : Option (Site k × Option ℕ)) (door : Prop) (r : Site k)
    (τ : Kids (Site k)) : Prop where
  shape : ∃ a, τ = .node r a .nil ∧ Rep S fix r (kidOf S fix r) a
  rootRec : (siteRec S r).root = true ∧ (siteRec S r).par = none ∧ (siteRec S r).sib = none
  oneRoot : ∀ x, OwnSite S l x → (siteRec S x).root = true → x = r
  all : ∀ x, x ∈ τ.sites ↔ OwnSite S l x
  nodup : τ.sites.Nodup
  plain : ∀ x, OwnSite S l x →
    (siteRec S x).link = none ∧ (siteRec S x).lsib = none ∧ (siteRec S x).minIn = none
  /-- after a meeting there is exactly one door, and it leads to a foreign tree -/
  doors : door → ∃ x v p u, OwnSite S l x ∧ sitePos S x = some v ∧ (siteRec S x).door = some p ∧
    S.hop v p = some u ∧ Foreign S l u ∧ ∀ y, OwnSite S l y → (siteRec S y).door ≠ none → y = x
  noDoors : ¬ door → ∀ x, OwnSite S l x → (siteRec S x).door = none

/-! ## The leader and its team -/

/-- The unsettled robots of the tree of `ld`. -/
def Mate (ld i : Fin k) : Prop := mate (S.reg ld) (S.reg i) = true

/-- The unsettled robots of `ld` wait at the node `v`. -/
def Resting (ld : Fin k) (v : Fin n) : Prop :=
  ∀ i, Mate S ld i → S.pos i = v ∧ (S.reg i).probe ≠ 2 ∧ (S.reg i).claim = 0

/-- The register `L` of the leader is at the entry `v` of the tour. -/
def AtVisit (L : Reg) (v : Visit (Site k)) : Prop :=
  L.dep = v.dep ∧ L.down = v.came.isNone ∧ (v.came ≠ none → L.nx = nxt S v)

/-- The second homes among the sites of `τ`. -/
def covered (τ : Kids (Site k)) : ℕ := (τ.sites.filter fun x => x.2).length

/-- At rest: before the first iteration (`j = 0`), or after the last one. -/
def IdleInv (j : ℕ) (ld : Fin k) (b : Fin n) (w r : Site k) (τ : Kids (Site k)) : Prop :=
  let L := S.reg ld
  w = r ∧ Resting S ld b ∧ covered τ = 0 ∧ L.dep = 0 ∧ L.probe = 0 ∧ L.claim = 0 ∧
    ((j = 0 ∧ L.ev = .no) ∨ (0 < j ∧ (L.ev = .big ∨ L.ev = .meet)))

/-- **COVER.**  `pre` are the entries behind the leader and `v` is its own; `em` are the sites taken
into the order so far.  The robot settled at the later site of a pair covers both. -/
def CoverInv (ld : Fin k) (b : Fin n) (w : Site k) (τ : Kids (Site k)) : Prop :=
  let L := S.reg ld
  Resting S ld b ∧ L.probe = 0 ∧ L.claim = 0 ∧ L.ev = .no ∧
  ∃ pre v post, τ.tour = pre ++ v :: post ∧ v.site = w ∧ L.dep = v.dep ∧
    let em := ((if L.wait then pre ++ [v] else pre).filter (emits S)).map (·.site)
    (∀ x ∈ pairs em, x.1 = (x.2.1, true) ∧ x.2.2 = false) ∧
    covered τ = (pairs em).length ∧
    (L.pend = true ↔ em.length % 2 = 1) ∧
    (L.wait = false → AtVisit S L v) ∧
    -- the second slot at a paired site: the next move is stored
    (L.wait = true → emits S v = true ∧
      ((L.lk = 1 ∧ L.ln ≠ none ∧ L.ln = nxt S v) ∨
        (L.lk = 2 ∧ nxt S v = none ∧ 0 < v.dep ∧ L.ln = (siteRec S w).par ∧
          L.nx = (siteRec S w).sib) ∨
        (L.lk = 0 ∧ nxt S v = none ∧ v.dep = 0))) ∧
    -- the way from the last single site to the leader has at most 3 links
    (L.pend = true → ∃ pre' u mid x, pre = pre' ++ u :: mid ∧ emits S u = true ∧
      (∀ z ∈ mid, emits S z = false) ∧ L.plen = mid.length + 1 ∧ L.plen ≤ 3 ∧
      sitePos S u.site = some x ∧ pathEnd S x (outs L) = some b ∧
      pathEnd S b (backs L).reverse = some x)

/-- The robots probe: they are away (`probe = 2`) or back (`probe = 3`).  The ports from `off` on are
probed by one robot each. -/
def ProbeInv (ld : Fin k) (b : Fin n) (w : Site k) : Prop :=
  let L := S.reg ld
  let l := L.lab
  let deg := S.G.degree b
  (L.probe = 2 ∨ L.probe = 3) ∧ L.vf = (siteRec S w).kid ∧ (∀ i, Mate S ld i → (S.reg i).claim = 0) ∧
  (∀ p, L.off ≤ p → p < deg → p ≤ L.off + (Finset.univ.filter fun i => mate L (S.reg i) = true).card →
    ∃! i, (i = ld ∨ Mate S ld i) ∧ (S.reg i).resp = some p) ∧
  ∀ i, i = ld ∨ Mate S ld i →
    ((S.reg i).resp = none ∧ (S.reg i).probe = 3 ∧ S.pos i = b) ∨
    ∃ p u, (S.reg i).resp = some p ∧ L.off ≤ p ∧ p < deg ∧ S.hop b p = some u ∧
      (S.reg i).retp = some (revN (S.G.rev b) p) ∧ (S.reg i).probe = L.probe ∧
      (L.probe = 2 → S.pos i = u) ∧
      (L.probe = 3 → S.pos i = b ∧
        (((S.reg i).res = 2 ∧ Own S l u) ∨ ((S.reg i).res = 3 ∧ Foreign S l u) ∨
          ((S.reg i).res ≤ 1 ∧ ¬ Own S l u)))

/-- The leader is at the node `u` it wants to take, with one unsettled robot if there is one. -/
def ClaimAway (ld : Fin k) (b u : Fin n) : Prop :=
  let L := S.reg ld
  L.claim = 3 ∧ L.ok = 0 ∧ S.pos ld = u ∧ ¬ Own S L.lab u ∧
  (∀ i, Mate S ld i → (S.reg i).probe ≠ 2) ∧
  ((∃ i, Mate S ld i) → ∃ i, Mate S ld i ∧ S.pos i = u ∧ (S.reg i).claim ≠ 0 ∧
    ∀ i', Mate S ld i' → i' ≠ i → S.pos i' = b ∧ (S.reg i').claim = 0)

/-- The leader is back: `ok = 0`, another tree has the node `u`; `ok = 1, 2`, it is a new leaf. -/
def ClaimBack (ld : Fin k) (b u : Fin n) : Prop :=
  let L := S.reg ld
  L.claim = 4 ∧ Resting S ld b ∧ L.ok ≤ 2 ∧
  (L.ok = 0 → ¬ Own S L.lab u ∧ Foreign S L.lab u) ∧
  (L.ok ≠ 0 → ∃ i, OwnSite S L.lab (i, false) ∧ sitePos S (i, false) = some u ∧
    (S.reg i).two = false ∧ (S.reg i).rec0.kid = none ∧ (S.reg i).rec0.sib = L.vf)

/-- **EXPAND.**  Every site entered before the current entry is closed. -/
def ExpandInv (ld : Fin k) (b : Fin n) (w : Site k) (τ : Kids (Site k)) : Prop :=
  let L := S.reg ld
  let l := L.lab
  let deg := S.G.degree b
  L.ev = .no ∧ covered τ = (L.t - L.added) / 2 ∧ L.quota = (L.t - L.added + 3) / 4 ∧
  L.added < L.quota ∧
  (∃ pre v post, τ.tour = pre ++ v :: post ∧ v.site = w ∧ AtVisit S L v ∧
    (∀ z ∈ pre, z.came = none → ∃ x, sitePos S z.site = some x ∧ ClosedTo S l x (S.G.degree x)) ∧
    (v.came ≠ none → L.probe = 0 ∧ L.claim = 0 ∧ ClosedTo S l b deg)) ∧
  ((L.probe = 0 ∧ L.claim = 0 ∧ L.scan = 0 ∧ Resting S ld b) ∨
    (L.off < deg ∧ L.scan ≤ 1 ∧ ClosedTo S l b L.off ∧
      ((L.claim = 0 ∧ ProbeInv S ld b w) ∨
        (L.probe = 0 ∧ ∃ p u, L.clp = some p ∧ (siteRec S w).kid = some p ∧
          L.retp = some (revN (S.G.rev b) p) ∧ S.hop b p = some u ∧
          (ClaimAway S ld b u ∨ ClaimBack S ld b u)))))

/-- On the way to the root after an event. -/
def RetInv (ld : Fin k) (b : Fin n) (w : Site k) (τ : Kids (Site k)) : Prop :=
  let L := S.reg ld
  Resting S ld b ∧ L.probe = 0 ∧ L.claim = 0 ∧ L.ev ≠ .no ∧ 2 * covered τ ≤ L.t ∧
    ∃ v ∈ τ.tour, v.site = w ∧ L.dep = v.dep

/-- **UNCOVER.**  No site behind the leader is a second home. -/
def UncoverInv (ld : Fin k) (b : Fin n) (w : Site k) (τ : Kids (Site k)) : Prop :=
  let L := S.reg ld
  Resting S ld b ∧ L.probe = 0 ∧ L.claim = 0 ∧ L.ev ≠ .no ∧
    ∃ pre v post, τ.tour = pre ++ v :: post ∧ v.site = w ∧ AtVisit S L v ∧
      ∀ z ∈ pre, z.site.2 = false

/-- The numbers of robots and nodes that fit the event of a leader. -/
def EventOk (N : ℕ) (L : Reg) : Prop :=
  match L.ev with
  | .full => L.t = L.s
  | .big => L.t < L.s ∧ 2 * N ≤ L.s
  | _ => L.t < L.s ∧ L.s < 2 * N

open Classical in
/-- **The tree of the leader `ld` at slot `j`**: `b` is the node of the tree at which it works, and `w`
the site there. -/
def LeadInv (N j : ℕ) (ld : Fin k) : Prop :=
  let L := S.reg ld
  let failed : Prop := L.claim = 3 ∨ (L.claim = 4 ∧ L.ok = 0)
  ∃ b w r τ, OwnSite S L.lab w ∧ sitePos S w = some b ∧
    (if L.probe = 2 ∨ L.claim = 3 then ∃ q, L.retp = some q ∧ S.hop (S.pos ld) q = some b
      else S.pos ld = b) ∧
    TreeInv S L.lab (if failed then some (w, L.vf) else none) (L.ev = .meet) r τ ∧
    τ.sites.length = L.t + (if L.claim = 4 ∧ L.ok ≠ 0 then 1 else 0) ∧
    (Finset.univ.filter fun i => S.role i ≠ .neu ∧ (S.reg i).lab = L.lab).card =
      L.s + (if L.claim = 4 ∧ L.ok = 2 then 1 else 0) ∧
    EventOk N L ∧
    match L.mode with
    | .idle => IdleInv S j ld b w r τ
    | .cover => CoverInv S ld b w τ
    | .expand => ExpandInv S ld b w τ
    | .ret => RetInv S ld b w τ
    | .uncover => UncoverInv S ld b w τ
    | _ => False

end Sites

/-- The label `l` had a leader at the end of phase U. -/
def Active (S₀ : Snap n D k) (l : ℕ) : Prop := ∃ i, S₀.role i = .lead ∧ (S₀.reg i).lab = l

/-- **The joint invariant of phase G** at the beginning of slot `j`, compared with the end `S₀` of
phase U. -/
structure GrowInv (S₀ S : Snap n D k) (N j : ℕ) : Prop where
  /-- different leaders of phase U have different labels -/
  labels : ∀ i i', S₀.role i = .lead → S₀.role i' = .lead → (S₀.reg i).lab = (S₀.reg i').lab → i = i'
  /-- the way of a coverer leads to its second home and back -/
  paths : ∀ i, IsSite S (i, true) →
    ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)
  /-- all sites are on different nodes, and no neutral robot is on one -/
  apart : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y
  neutralApart : ∀ i, S.role i = .neu →
    (∀ x, IsSite S x → sitePos S x ≠ some (S.pos i)) ∧ ∀ j, S.role j = .neu → S.pos i = S.pos j → i = j
  /-- a neutral robot has not changed -/
  neutral : ∀ i, S.role i = .neu → S₀.role i = .neu ∧ S.reg i = S₀.reg i ∧ S.pos i = S₀.pos i
  /-- between two slots: one clock, no pending move or command, all coverers at the first home -/
  rest : ∀ i, S.role i ≠ .neu → (S.reg i).N = N ∧ (S.reg i).T = G0 N + 8 * j ∧
    (S.reg i).fresh = false ∧ (S.reg i).walk = false ∧ (S.reg i).transit = false ∧
    (S.reg i).mv = none ∧ (S.reg i).cmd = .no ∧ (S.reg i).got = false
  home : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧
    (S.reg i).trip = if (S.reg i).two then 2 else 0
  /-- a robot keeps its label; a neutral robot is taken only by a tree with a leader -/
  keep : ∀ i, S₀.role i ≠ .neu → S.role i ≠ .neu ∧ (S.reg i).lab = (S₀.reg i).lab
  taken : ∀ i, S₀.role i = .neu → S.role i ≠ .neu → Active S₀ (S.reg i).lab
  /-- a tree without a leader has not changed -/
  frozen : ∀ i, S.role i ≠ .neu → ¬ Active S₀ (S.reg i).lab →
    S.reg i = { S₀.reg i with T := (S.reg i).T } ∧ S.pos i = S₀.pos i
  /-- nodes stay in their tree; a neutral robot's node stays occupied -/
  oldSite : ∀ i, S₀.role i = .stl → Own S (S₀.reg i).lab (S₀.pos i)
  oldNeutral : ∀ i, S₀.role i = .neu →
    (∃ i', S.role i' = .neu ∧ S.pos i' = S₀.pos i) ∨ ∃ x, IsSite S x ∧ sitePos S x = some (S₀.pos i)
  /-- only the leaders of phase U lead -/
  leads : ∀ i, S.role i = .lead → S₀.role i = .lead
  lead : ∀ i, S.role i = .lead → LeadInv S N j i
  /-- from the first slot on the unsettled robots follow their leader -/
  carry : ∀ i, S.role i = .lead → ((S.reg i).mode = .idle ∧ j = 0) ∨ (S.reg i).carry = true
  /-- no answer of an old claim is left -/
  answer : ∀ i, S.role i = .lead → (S.reg i).claim = 0 → (S.reg i).ok = 0
  /-- a tree whose leader has settled: all its robots are settled, each on one node -/
  done : ∀ l, Active S₀ l → (∀ i, S.role i = .lead → (S.reg i).lab ≠ l) →
    (∀ i, S.role i ≠ .neu → (S.reg i).lab = l → S.role i = .stl ∧ (S.reg i).two = false) ∧
    ∃ r τ, TreeInv S l none False r τ

/-- **The statement to prove by induction on `j`**: the joint invariant holds at every slot boundary
of phase G before the last one, where `norm` resets the scratch fields.  PROVED in `SyncLinearClaim` (`growInvOk`). -/
def GrowInvOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    ∀ j < growSlots s, GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j

end MobilityMatters.Survey.Dispersion.SyncLinearPhases
