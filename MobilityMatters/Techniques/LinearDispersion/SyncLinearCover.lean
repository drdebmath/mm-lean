module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearGrow

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: one slot of phase G, mode COVER (hub task 7716)

The growth phase (phase G) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  `SyncLinearGrow` proves the slots
in which every leader is in the mode RET or UNCOVER or has stopped.  This file proves the slots of COVER,
the first slot of the phase, and a joint step in which the sites of a tree may change.

In COVER the leader walks once around its tree and takes the nodes into an order (even depth at the first
visit, odd depth at the last).  For every two consecutive nodes the robot at the later one walks to the
earlier one, takes over its record and covers both; the robot at the earlier one becomes free.

## Status

| source | Lean name | hypotheses | status |
|---|---|---|---|
| our completion: joint step of all trees, sites may change, **any modes** | `growInv_tree` | `SlotRun`; `GrowInv` at `j`; `PhaseReg` at the end of phase U; `TreeStep` for every leader | PROVED (CONDITIONAL: `TreeStep` for every leader) |
| RET, UNCOVER, stopped leaders are instances of `TreeStep` | `treeStep_of_next` | same graph; `GrowInv` at `j`; `TreeNext` (given by `ret_next`, `unc_next`, `idle_next`) | PROVED |
| each node is taken once into the order | `ems_tour` | `TreeInv` with no pending claim | PROVED |
| L1 of the design: of three consecutive entries one is taken | `emits_three` | two steps `NextV` of the tour | PROVED |
| COVER, slot without a pair | `go_slot` | `SlotRun`, `TreeOk`, `CoReady`; `wait = false`; the leader is at a site; not (node taken and a node waits) | PROVED |
| COVER, second slot at a paired node | `leave_slot` | `SlotRun`, `TreeOk`; mode COVER; `probe = claim = 0`; `carry`, `wait` true | PROVED |
| COVER, slot that forms a pair: rounds 1 to 7, and the tree after them | `pair_rounds`, `coRes_pair` | `SlotRun` (`pair_rounds`), same graph (`coRes_pair`); `PairOk`; `PairSt` at round 1, at round 8 | PROVED |
| COVER, one slot, all cases, and the first slot | `cover_slot` | `SlotRun`, `TreeOk`, `CoReady`, `ok = 0`, `LeadCov` | PROVED |
| the same as a step of the tree | `cover_next` | `SlotRun`; `GrowInv` at `j`; `WaitOk`; different identifiers; the robot leads; `Covers` | PROVED |
| the clause that `CoverInv` lacks, one slot, **all modes** | `waitOk_slot`; at the start `waitOk_start` | `SlotRun`, `WaitOk` before the slot; `PhaseReg` for every robot | PROVED |
| the induction step of `GrowInvOk` in a run, all modes but EXPAND | `growInv_run` | `Sync R`, `Unified`, `j + 1 < growSlots s`, `GrowInv` and `WaitOk` at `j`; every leader is `Light` or `Covers` | PROVED (CONDITIONAL: no leader is in the mode EXPAND) |
| the COVER tour takes at most `3m + 2` slots | `cover_tour` | `Sync R`, `Unified`, `IterAt`, `j + (3m + 2) ≤ growSlots s`; **`GrowInv` at the slots `j, …, j + 3m + 1`** | PROVED (CONDITIONAL: `GrowInv` at these slots) |
| the conclusion of `CoverOk` from `GrowInvOk` | `cover_of_grow` | `GrowInvOk`; `Sync R`, `StageInv`, `Unified`, `IterAt`, the same bound | PROVED (CONDITIONAL: `GrowInvOk`, now proved in `SyncLinearClaim`) |
| the step of EXPAND | not in this file; partly in `SyncLinearExpand` | | the plain slots are in `SyncLinearExpand`; the claimed and foreign slots are proved in `SyncLinearClaim`, and `SyncLinearSettle.expandBy` proves `SyncLinearEnd.ExpandBy` |
| `GrowInv` at `j = 0`, from `StageInv` at the start of the stage | `SyncLinearTours.growInv_start` | `Sync R`; `StageInv` | PROVED there (`Unified` alone does not give it) |
| `CoverOk`, `UncoverOk` as stated | `SyncLinearTours.coverOk_of_grow`, `uncoverOk_of_grow` | `GrowInvOk` | PROVED there (CONDITIONAL: `GrowInvOk`, now proved in `SyncLinearClaim`) |
| `GrowInvOk`; `ExpandOk`, `GrowEndOk` | `SyncLinearClaim.growInvOk`; `SyncLinearSettle.expandOk`, `growEndOk` | | all PROVED there (the latter two from `SyncLinearSettle.expandBy`) |

No survey row follows from this file.

## A clause that `GrowInv` lacks

`CoverInv` does not say that no node waits for a partner (`pend = false`) while the leader has a stored
move (`wait = true`).  The slot step needs it.  It is kept here as a separate invariant `WaitOk`, which
holds at the end of phase U and goes on in every slot whatever the leaders do.  An induction for
`GrowInvOk` should carry `GrowInv` and `WaitOk` together.  That `CoverInv` lacks the clause was found by
reading; no counterexample is proved here.

## What is not covered

* EXPAND is not treated in this file (its slot has to give `TreeStep`; `SiteStep` allows new nodes, and a neutral
  robot that the tree takes).  It is proved elsewhere: the plain slots in `SyncLinearExpand`, the claimed and
  foreign slots in `SyncLinearClaim`, and `ExpandBy` in `SyncLinearSettle`.
* The base case `j = 0` of `GrowInvOk`; it is proved in `SyncLinearTours` (`growInv_start`).
* `CoverOk` without `GrowInv` at the slots of the tour: `cover_tour` here assumes `GrowInv` at these slots.  The
  assumption is discharged by `GrowInvOk`, proved in `SyncLinearClaim` (`growInvOk`), and `CoverOk` itself is
  `SyncLinearTours.coverOk_of_grow`; `SyncLinearSettle` proves `ExpandOk` and `GrowEndOk`.
* The bound for the tour of EXPAND, the bound for UNCOVER (in `SyncLinearTours`), and the end of phase G.

## The argument

* `SiteStep`: every node of a tree stays one, and a new node is a site of nobody else.  This is all that
  the other trees need, so `growInv_tree` does not ask how the sites are renamed.
* A new pair renames one site: the first home of the freed robot `m` becomes the second home of the
  coverer `i` (`join`).  So the shape of the tree does not change (`Moved`, `treeInv_moved`).
* `PairSt` gives the registers and nodes of the leader, `i` and `m` before each round; the other robots of
  the tree do not notice them, because all sites are on different nodes (`pair_others`).
* The way of a waiting node to the leader has at most 3 links, because one of three consecutive entries is
  taken (`way_short`).
* `CovDat` counts: the entries that follow, and half of the nodes still to be taken.  Each slot lowers the
  number by one, and at the start it is at most `2m - 2 + m/2` (`covDat_le`).

Import closure: 40 files (that of `SyncLinearGrow`, 39, and this file).

Moved from `Survey/Dispersion/SyncLinearCover.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.Dispersion.SyncLinearCover

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow

variable {n D k : ℕ}

/-! ## The step of a tree whose sites may change -/

/-- **What a slot may do to the sites of the tree `l`.**  Sites may be renamed, be paired or be added:
every node of the tree stays a node of the tree; a node that is new to the tree is a site of nobody else
and holds no neutral robot at the end of the slot. -/
structure SiteStep (S S' : Snap n D k) (l : ℕ) : Prop where
  keep : ∀ x v, OwnSite S l x → sitePos S x = some v → Own S' l v
  new : ∀ y v, OwnSite S' l y → sitePos S' y = some v → Own S l v ∨
    ((∀ z, IsSite S' z → sitePos S' z = some v → z = y) ∧ ∀ i, S'.role i = .neu → S'.pos i ≠ v)
  inj : ∀ y z v, OwnSite S' l y → OwnSite S' l z → sitePos S' y = some v → sitePos S' z = some v → y = z
  /-- a neutral robot that the tree takes settles where it is -/
  taken : ∀ i, S.role i = .neu → S'.role i ≠ .neu → (S'.reg i).lab = l →
    S'.role i = .stl ∧ S'.pos i = S.pos i
  still : ∀ i, S'.role i ≠ .neu → (S'.reg i).lab = l → (S'.reg i).transit = false ∧
    (S'.reg i).mv = none ∧ (S'.reg i).cmd = .no ∧ (S'.reg i).got = false
  home : ∀ i, S'.role i = .stl → (S'.reg i).lab = l →
    (S'.reg i).here = 1 ∧ (S'.reg i).plen ≤ 3 ∧ (S'.reg i).trip = if (S'.reg i).two then 2 else 0
  paths : ∀ i, OwnSite S' l (i, true) →
    ∃ u, sitePos S' (i, true) = some u ∧ pathEnd S' u (backs (S'.reg i)) = some (S'.pos i)

/-- **The step of the tree of the leader `ld` in one slot**, all modes: `SiteStep`, and `LeadInv` at the
next slot `j`, or the leader has settled and the tree is finished.  `next` may use that nodes of other
trees stay nodes of other trees. -/
structure TreeStep (S S' : Snap n D k) (N j : ℕ) (ld : Fin k) : Prop where
  sites : SiteStep S S' (S.reg ld).lab
  next : (∀ u, Foreign S (S.reg ld).lab u → Foreign S' (S.reg ld).lab u) →
    (S'.role ld = .lead ∧ LeadInv S' N j ld ∧ ((S'.reg ld).claim = 0 → (S'.reg ld).ok = 0)) ∨
    (S'.role ld = .stl ∧
      (∀ i, S'.role i ≠ .neu → (S'.reg i).lab = (S.reg ld).lab →
        S'.role i = .stl ∧ (S'.reg i).two = false) ∧
      ∃ r τ, TreeInv S' (S.reg ld).lab none False r τ)

section
variable {S₀ S S' : Snap n D k} {N j j' l : ℕ}

/-- A renaming of the sites (`Moved`) is a `SiteStep`, if the sites were on different nodes. -/
theorem siteStep_of_moved {σ : Site k → Site k}
    (hap : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y)
    (hM : Moved S S' l σ)
    (hs : ∀ i, S'.role i ≠ .neu → (S'.reg i).lab = l → S.role i ≠ .neu)
    (hst : ∀ i, S'.role i ≠ .neu → (S'.reg i).lab = l → (S'.reg i).transit = false ∧
      (S'.reg i).mv = none ∧ (S'.reg i).cmd = .no ∧ (S'.reg i).got = false)
    (hh : ∀ i, S'.role i = .stl → (S'.reg i).lab = l →
      (S'.reg i).here = 1 ∧ (S'.reg i).plen ≤ 3 ∧ (S'.reg i).trip = if (S'.reg i).two then 2 else 0)
    (hp : ∀ i, OwnSite S' l (i, true) →
      ∃ u, sitePos S' (i, true) = some u ∧ pathEnd S' u (backs (S'.reg i)) = some (S'.pos i)) :
    SiteStep S S' l := by
  refine ⟨fun x v h1 h2 => (hM.own_iff v).2 ⟨x, h1, h2⟩, fun y v h1 h2 => Or.inl ((hM.own_iff v).1 ⟨y, h1, h2⟩),
    fun y z v h1 h2 h3 h4 => ?_, fun i h1 h2 h3 => absurd h1 (hs i h2 h3), hst, hh, hp⟩
  obtain ⟨x, a1, rfl⟩ := hM.onto y h1
  obtain ⟨x', b1, rfl⟩ := hM.onto z h2
  rw [hap x x' v a1.1 b1.1 ((hM.own x a1).2.2.symm.trans h3) ((hM.own x' b1).2.2.symm.trans h4)]

/-- **RET, UNCOVER and stopped leaders are instances**: `TreeNext` of `SyncLinearGrow` gives `TreeStep`. -/
theorem treeStep_of_next (hG : S'.G = S.G) (h : GrowInv S₀ S N j) {ld : Fin k}
    (hN : TreeNext S S' N j' ld) : TreeStep S S' N j' ld := by
  obtain ⟨σ, hM⟩ := hN.sites
  refine ⟨siteStep_of_moved h.apart hM (fun i h1 h2 => ((hN.same i).1 ⟨h1, h2⟩).1) hN.still
    (fun i h1 h2 => (hN.home i h1 h2).1) fun i hi => ?_, hN.next⟩
  obtain ⟨T, g1, g2⟩ := (hN.home i hi.1.1 hi.2).2 (hi.1.2 rfl)
  obtain ⟨g3, -, g4⟩ := site_same (l := (S.reg ld).lab) hG g1 g2 true
  obtain ⟨u, q1, q2⟩ := h.paths i (g3.1 hi).1
  refine ⟨u, g4.trans q1, ?_⟩
  rw [pathEnd_congr hG, g2, g1]; exact q2
end

section
variable {S₀ : Snap n D k} {sn : ℕ → Snap n D k} {N j : ℕ}

/-- **The joint induction step when the sites of a tree may change.**  If in a slot every tree with a
leader makes a step in the sense of `TreeStep`, then the invariant of all trees goes on. -/
theorem growInv_tree (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hstep : ∀ ld, (sn 0).role ld = .lead → TreeStep (sn 0) (sn 8) N (j + 1) ld) :
    GrowInv S₀ (sn 8) N (j + 1) := by
  have hG := hsn.graph 8 le_rfl
  have hist := slot_hist hsn 8 le_rfl
  have hgood := hsn.goods 8 le_rfl
  have hcalm : ∀ l, (∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab ≠ l) →
      ∀ i, (((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) ∨
          ((sn 8).role i ≠ .neu ∧ ((sn 8).reg i).lab = l)) →
          ((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) ∧
          (sn 8).reg i = { (sn 0).reg i with T := G0 N + 8 * j + 8 } ∧ (sn 8).pos i = (sn 0).pos i :=
    fun l hl => calm_slot hsn (growInv_calmOk h hP hl)
  have hcase : ∀ l, (∃ ld, (sn 0).role ld = .lead ∧ ((sn 0).reg ld).lab = l) ∨
      (∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab ≠ l) := by
    intro l
    by_cases hl : ∃ ld, (sn 0).role ld = .lead ∧ ((sn 0).reg ld).lab = l
    · exact Or.inl hl
    · exact Or.inr fun i g1 g2 => hl ⟨i, g1, g2⟩
  -- a tree without a leader only has its clock changed
  have hmoved : ∀ l, (∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab ≠ l) → Moved (sn 0) (sn 8) l id := by
    intro l hl
    refine moved_id hG fun i hi => ?_
    obtain ⟨-, g1, g2⟩ := hcalm l hl i
      (hi.imp (fun g => ⟨by rw [g.1]; decide, g.2⟩) fun g => ⟨by rw [g.1]; decide, g.2⟩)
    exact ⟨_, g1, g2⟩
  have hS : ∀ l, SiteStep (sn 0) (sn 8) l := by
    intro l
    rcases hcase l with ⟨ld, h1, rfl⟩ | h1
    · exact (hstep ld h1).sites
    · have hc := hcalm l h1
      have key : ∀ i, (sn 8).role i = .stl → ((sn 8).reg i).lab = l → (sn 0).role i = .stl := by
        intro i g1 g2
        obtain ⟨-, g3, -⟩ := hc i (Or.inr ⟨by rw [g1]; decide, g2⟩)
        unfold Snap.role at g1 ⊢; rw [g3] at g1; exact g1
      refine siteStep_of_moved h.apart (hmoved l h1) (fun i g1 g2 => (hc i (Or.inr ⟨g1, g2⟩)).1.1)
        (fun i g1 g2 => ?_) (fun i g1 g2 => ?_) fun i hi => ?_
      · obtain ⟨q1, q2, -⟩ := hc i (Or.inr ⟨g1, g2⟩)
        obtain ⟨-, -, -, -, q3⟩ := h.rest i q1.1
        rw [q2]; exact q3
      · obtain ⟨q1, q2, -⟩ := hc i (Or.inr ⟨by rw [g1]; decide, g2⟩)
        rw [q2]; exact h.home i (key i g1 g2)
      · obtain ⟨-, g1, g2⟩ := hc i (Or.inr ⟨by rw [hi.1.1]; decide, hi.2⟩)
        obtain ⟨g3, -, g4⟩ := site_same (l := l) hG g1 g2 true
        obtain ⟨u, q1, q2⟩ := h.paths i (g3.1 hi).1
        refine ⟨u, g4.trans q1, ?_⟩
        rw [pathEnd_congr hG, g2, g1]; exact q2
  have hF : ∀ l u, Foreign (sn 0) l u → Foreign (sn 8) l u := by
    rintro l u ⟨x, h1, h2, h3⟩
    obtain ⟨y, g1, g2⟩ := (hS ((sn 0).reg x.1).lab).keep x u ⟨h1, rfl⟩ h3
    exact ⟨y, g1.1, by rw [g1.2]; exact h2, g2⟩
  have hneu : ∀ i, (sn 8).role i = .neu → (sn 0).role i = .neu ∧
      (sn 8).reg i = (sn 0).reg i ∧ (sn 8).pos i = (sn 0).pos i := by
    intro i h1
    have h2 : (sn 0).role i = .neu := by
      by_contra h2; exact ((hist i).2.2.1 h2).1 h1
    rcases (hist i).2.2.2 h2 with g | g
    · exact ⟨h2, g⟩
    · exact absurd h1 g.1
  have hlead : ∀ i, (sn 8).role i = .lead → LeadInv (sn 8) N (j + 1) i ∧
      (((sn 8).reg i).claim = 0 → ((sn 8).reg i).ok = 0) := by
    intro i hi
    rcases (hstep i ((hist i).2.1 hi)).next (hF _) with g | g
    · exact g.2
    · rw [hi] at g; cases g.1
  refine ⟨h.labels, fun i hi => (hS _).paths i ⟨hi, rfl⟩, ?_, ?_, ?_, ?_, fun i hi => (hS _).home i hi rfl,
    ?_, ?_, ?_, ?_, ?_, fun i hi => h.leads i ((hist i).2.1 hi), fun i hi => (hlead i hi).1, ?_,
    fun i hi => (hlead i hi).2, ?_⟩
  · -- apart
    intro x y v hx hy h1 h2
    rcases (hS _).new x v ⟨hx, rfl⟩ h1 with ⟨x', a1, a2⟩ | ⟨g, -⟩
    · rcases (hS _).new y v ⟨hy, rfl⟩ h2 with ⟨y', b1, b2⟩ | ⟨g, -⟩
      · have e := h.apart x' y' v a1.1 b1.1 a2 b2
        subst e
        exact (hS ((sn 8).reg x.1).lab).inj x y v ⟨hx, rfl⟩ ⟨hy, b1.2.symm.trans a1.2⟩ h1 h2
      · exact g x hx h1
    · exact (g y hy h2).symm
  · -- neutralApart
    intro i hi
    obtain ⟨hi0, -, hp⟩ := hneu i hi
    obtain ⟨g1, g2⟩ := h.neutralApart i hi0
    refine ⟨fun x hx g => ?_, fun m hm g => ?_⟩
    · rcases (hS _).new x _ ⟨hx, rfl⟩ g with ⟨x', a1, a2⟩ | ⟨-, q⟩
      · exact g1 x' a1.1 (a2.trans (by rw [hp]))
      · exact q i hi rfl
    · obtain ⟨hm0, -, hp'⟩ := hneu m hm
      exact g2 m hm0 (by rw [← hp, ← hp']; exact g)
  · -- neutral
    intro i hi
    obtain ⟨hi0, q1, q2⟩ := hneu i hi
    obtain ⟨g1, g2, g3⟩ := h.neutral i hi0
    exact ⟨g1, q1.trans g2, q2.trans g3⟩
  · -- rest
    intro i hi
    have e : G0 N + 8 * (j + 1) = G0 N + 8 * j + 8 := by omega
    rw [e]
    have g1 : ((sn 8).reg i).N = N ∧ ((sn 8).reg i).T = G0 N + 8 * j + 8 ∧
        ((sn 8).reg i).fresh = false ∧ ((sn 8).reg i).walk = false := by
      rcases hgood i with g | g | g | g | ⟨-, -, -, g⟩
      · exfalso; apply hi; unfold Snap.role; rw [g]; rfl
      all_goals exact ⟨g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
    exact ⟨g1.1, g1.2.1, g1.2.2.1, g1.2.2.2, (hS _).still i hi rfl⟩
  · -- keep
    intro i hi
    obtain ⟨g1, g2⟩ := h.keep i hi
    obtain ⟨g3, g4⟩ := (hist i).2.2.1 g1
    exact ⟨g3, g4.trans g2⟩
  · -- taken
    intro i h1 h2
    by_cases h3 : (sn 0).role i = .neu
    · rcases (hist i).2.2.2 h3 with ⟨g, -⟩ | ⟨-, m, g1, g2⟩
      · unfold Snap.role at h2 h3; rw [g] at h2; exact absurd h3 h2
      · rw [g2]; exact growInv_active h g1
    · rw [((hist i).2.2.1 h3).2]; exact h.taken i h1 h3
  · -- frozen
    intro i h1 h2
    rcases hcase ((sn 8).reg i).lab with ⟨ld, h3, h4⟩ | h3
    · exact absurd (h4 ▸ growInv_active h h3) h2
    · obtain ⟨q1, q2, q3⟩ := hcalm _ h3 i (Or.inr ⟨h1, rfl⟩)
      obtain ⟨q4, q5⟩ := h.frozen i q1.1 (by rw [q1.2]; exact h2)
      refine ⟨?_, q3.trans q5⟩
      rw [q2, q4]
  · -- oldSite
    intro i hi
    obtain ⟨x, g1, g2⟩ := h.oldSite i hi
    exact (hS _).keep x _ g1 g2
  · -- oldNeutral
    intro i hi
    rcases h.oldNeutral i hi with ⟨m, g1, g2⟩ | ⟨x, g1, g2⟩
    · by_cases h3 : (sn 8).role m = .neu
      · exact Or.inl ⟨m, h3, (hneu m h3).2.2.trans g2⟩
      · obtain ⟨q1, q2⟩ := (hS _).taken m g1 h3 rfl
        refine Or.inr ⟨(m, false), ⟨q1, fun g => by cases g⟩, ?_⟩
        rw [← g2, ← q2]; rfl
    · obtain ⟨y, q1, q2⟩ := (hS _).keep x _ ⟨g1, rfl⟩ g2
      exact Or.inr ⟨y, q1.1, q2⟩
  · -- carry
    intro i hi
    right
    rcases hgood i with g | g | g | g | ⟨g, -⟩
    · unfold Snap.role at hi; rw [g] at hi; cases hi
    · exact absurd (hi.symm.trans g.2.2.2.2.2.1) (by decide)
    · exact absurd (hi.symm.trans g.2.2.2.2.2.1) (by decide)
    · exact g.2.2.2.2.2.2.1
    · omega
  · -- done
    intro l ha hl
    rcases hcase l with ⟨ld, h3, h4⟩ | h2
    · subst h4
      rcases (hstep ld h3).next (hF _) with g | ⟨-, g⟩
      · refine absurd ?_ (hl ld g.1)
        exact ((hist ld).2.2.1 (by rw [h3]; decide)).2
      · exact g
    · obtain ⟨g1, r, τ, g2⟩ := h.done l ha h2
      refine ⟨fun i q1 q2 => ?_, _, _, treeInv_moved hG (hmoved l h2) (fun g => g.elim) g2⟩
      obtain ⟨q3, q4, -⟩ := hcalm l h2 i (Or.inr ⟨q1, q2⟩)
      obtain ⟨q5, q6⟩ := g1 i q3.1 q3.2
      unfold Snap.role at q5 ⊢
      rw [q4]; exact ⟨q5, q6⟩
end

/-! ## Lists of pairs -/

section Pairs
variable {α β : Type}

theorem pairs_length : ∀ l : List α, (pairs l).length = l.length / 2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | _ :: _ :: l => by
    simp only [pairs, List.length_cons, pairs_length l]; omega

theorem pairs_append : ∀ l m : List α, l.length % 2 = 0 → pairs (l ++ m) = pairs l ++ pairs m
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: l, m, h => by
    have h' : l.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    simp only [List.cons_append, pairs, pairs_append l m h']

theorem pairs_map (f : α → β) : ∀ l : List α, pairs (l.map f) = (pairs l).map (Prod.map f f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp only [List.map_cons, pairs, pairs_map f l, Prod.map]

theorem pairs_mem : ∀ (l : List α) (x : α × α), x ∈ pairs l → x.1 ∈ l ∧ x.2 ∈ l
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: l, x, h => by
    simp only [pairs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · obtain ⟨h1, h2⟩ := pairs_mem l x h
      exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inr h2)⟩

theorem pairs_fst : ∀ l : List α, ((pairs l).map Prod.fst).Sublist l
  | [] => List.Sublist.refl _
  | [_] => List.nil_sublist _
  | a :: b :: l => by
    simp only [pairs, List.map_cons]
    exact ((pairs_fst l).cons b).cons_cons a

/-- A list of odd length has a last entry, which is in no pair. -/
theorem odd_last (l : List α) (h : l.length % 2 = 1) :
    ∃ l' a, l = l' ++ [a] ∧ l'.length % 2 = 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp at h
  · exact ⟨l', a, by simp, by simp at h; omega⟩
end Pairs

/-! ## The entries that COVER takes into its order -/

section Emits
variable {S S' : Snap n D k} {l : ℕ} {door : Prop} {r : Site k} {τ : Kids (Site k)}

/-- The sites taken into the order at the entries `m`. -/
def ems (S : Snap n D k) (m : List (Visit (Site k))) : List (Site k) := (m.filter (emits S)).map (·.site)

theorem ems_append (a b : List (Visit (Site k))) : ems S (a ++ b) = ems S a ++ ems S b := by
  simp [ems]

theorem ems_cons (v : Visit (Site k)) (b : List (Visit (Site k))) :
    ems S (v :: b) = (if emits S v then [v.site] else []) ++ ems S b := by
  unfold ems; rw [List.filter_cons]; split <;> simp

/-- **Each site is taken exactly once** in a walk. -/
theorem ems_walk (F : Kids (Site k)) : ∀ v : Visit (Site k), Rep S none v.site (nxt S v) F →
    (ems S (v :: F.walk v.site v.dep)).Perm
      ((if v.dep % 2 = 0 ∧ v.came ≠ none then [] else [v.site]) ++ F.sites) := by
  induction F with
  | nil =>
    intro v h
    have h : nxt S v = none := h
    rw [ems_cons]
    unfold emits
    simp only [Kids.walk, Kids.sites, ems, List.filter_nil, List.map_nil, List.append_nil, h]
    by_cases h1 : v.dep % 2 = 0 <;> cases h2 : v.came <;> simp [h1]
  | node x a b iha ihb =>
    intro v h
    obtain ⟨p, y, u, h1, h2, h3, h4, h5, h6, h7⟩ := h
    have ea := iha ⟨x, v.dep + 1, none⟩ h6
    have eb := ihb ⟨v.site, v.dep, some x⟩ h7
    dsimp only at ea eb
    rw [ite_eq_right (by simp)] at ea
    have e : ems S (v :: (Kids.node x a b).walk v.site v.dep) =
        (if emits S v then [v.site] else []) ++ (ems S (⟨x, v.dep + 1, none⟩ :: a.walk x (v.dep + 1)) ++
          ems S (⟨v.site, v.dep, some x⟩ :: b.walk v.site v.dep)) := by
      rw [ems_cons, ← ems_append]; rfl
    rw [e]
    refine ((ea.append eb).append_left _).trans ?_
    simp only [Kids.sites]
    unfold emits
    rw [h1]
    by_cases h8 : v.dep % 2 = 0
    · cases h9 : v.came <;> simp [h8]
    · simp only [h8, ite_false, false_and, Option.isNone_some, Bool.false_eq_true, List.nil_append]
      rw [List.singleton_append, List.singleton_append, List.singleton_append]
      exact List.perm_middle

theorem ems_tour (hT : TreeInv S l none door r τ) : (ems S τ.tour).Perm τ.sites := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  have := ems_walk (S := S) a ⟨r, 0, none⟩ hrep
  rw [ha]
  simpa [Kids.tour, Kids.sites] using this

theorem walk_length (F : Kids (Site k)) : ∀ y d, (F.walk y d).length = 2 * F.sites.length := by
  induction F with
  | nil => intro y d; rfl
  | node x a b iha ihb =>
    intro y d; simp only [Kids.walk, Kids.sites, List.length_cons, List.length_append, iha, ihb]; omega

theorem tour_length (hT : TreeInv S l none door r τ) : τ.tour.length + 1 = 2 * τ.sites.length := by
  obtain ⟨a, ha, -⟩ := hT.shape
  rw [ha]; simp [Kids.tour, Kids.sites, walk_length]; omega

/-- **L1 of the design, for one tour**: of three consecutive entries one is taken. -/
theorem emits_three {z₁ z₂ z₃ : Visit (Site k)} (h1 : NextV S z₁ z₂) (h2 : NextV S z₂ z₃)
    (e1 : emits S z₁ = false) (e2 : emits S z₂ = false) : emits S z₃ = true := by
  have key : ∀ z z' : Visit (Site k), NextV S z z' → emits S z = false → z.dep % 2 ≠ 0 →
      emits S z' = true := by
    intro z z' g1 g2 g3
    unfold emits at g2 ⊢
    rw [ite_eq_right g3] at g2
    rcases g1 with ⟨p, x, u, -, g4, g5, -⟩ | ⟨g4, -⟩
    · rw [ite_eq_left (by omega), g4]; rfl
    · rw [g4] at g2; cases g2
  by_cases h3 : z₁.dep % 2 = 0
  · refine key z₂ z₃ h2 e2 ?_
    rcases h1 with ⟨p, x, u, -, -, g5, -⟩ | ⟨-, g5, -⟩ <;> omega
  · rw [key z₁ z₂ h1 e1 h3] at e2; cases e2

theorem emits_vmap {σ : Site k → Site k} (h : Moved S S' l σ) {v : Visit (Site k)}
    (h1 : OwnSite S l v.site) (h2 : ∀ c, v.came = some c → OwnSite S l c) :
    emits S' (vmap σ v) = emits S v := by
  unfold emits
  rw [nxt_vmap h h1 h2]
  unfold vmap; cases v.came <;> rfl

theorem ems_vmap {σ : Site k → Site k} (h : Moved S S' l σ) (m : List (Visit (Site k)))
    (hm : ∀ v ∈ m, OwnSite S l v.site ∧ ∀ c, v.came = some c → OwnSite S l c) :
    ems S' (m.map (vmap σ)) = (ems S m).map σ := by
  induction m with
  | nil => rfl
  | cons v m ih =>
    rw [List.map_cons, ems_cons, ems_cons, ih fun x hx => hm x (List.mem_cons_of_mem _ hx),
      emits_vmap h (hm v List.mem_cons_self).1 (hm v List.mem_cons_self).2]
    split <;> simp [vmap]

/-- The pairs formed so far: in each pair the robot settled at the later site covers both, and there is
no other second home. -/
structure Paired (τ : Kids (Site k)) (E : List (Site k)) : Prop where
  prs : ∀ x ∈ pairs E, x.1 = (x.2.1, true) ∧ x.2.2 = false
  cov : covered τ = (pairs E).length

/-- A site that is in no pair is the only home of its robot. -/
theorem Paired.single {E E' : List (Site k)} (h : Paired τ E) (hp : pairs E = pairs E') (hn : E'.Nodup)
    (hs : ∀ x ∈ E', x ∈ τ.sites) {z : Site k} (hz : z ∈ τ.sites) (hz' : z ∉ E') :
    z.2 = false ∧ (z.1, true) ∉ τ.sites := by
  have h1 : ((pairs E').map Prod.fst).Nodup := (pairs_fst E').nodup hn
  have h2 : (pairs E').map Prod.fst ⊆ τ.sites.filter fun x => x.2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine List.mem_filter.2 ⟨hs _ (pairs_mem E' x hx).1, ?_⟩
    rw [(h.prs x (hp ▸ hx)).1]
  have h3 := (List.subperm_of_subset h1 h2).perm_of_length_le (by
    have := h.cov; unfold covered at this; rw [this, hp, List.length_map])
  have key : ∀ y ∈ τ.sites, y.2 = true → ∃ x ∈ pairs E', x.1 = y := by
    intro y hy hy2
    exact List.mem_map.1 (h3.mem_iff.2 (List.mem_filter.2 ⟨hy, hy2⟩))
  have a1 : z.2 = false := by
    by_contra g
    obtain ⟨x, hx, rfl⟩ := key z hz (by simpa using g)
    exact hz' (pairs_mem E' x hx).1
  refine ⟨a1, fun g => ?_⟩
  obtain ⟨x, hx, hx1⟩ := key _ g rfl
  obtain ⟨g1, g2⟩ := h.prs x (hp ▸ hx)
  rw [hx1] at g1
  have : x.2 = z := Prod.ext (congrArg Prod.fst g1).symm (g2.trans a1.symm)
  exact hz' (this ▸ (pairs_mem E' x hx).2)

/-- The way of the last single site to the node `b` of the leader. -/
def WayTo (S : Snap n D k) (L : Reg) (b : Fin n) (pre : List (Visit (Site k))) : Prop :=
  ∃ pre' u mid x, pre = pre' ++ u :: mid ∧ emits S u = true ∧ (∀ z ∈ mid, emits S z = false) ∧
    L.plen = mid.length + 1 ∧ L.plen ≤ 3 ∧ sitePos S u.site = some x ∧ pathEnd S x (outs L) = some b ∧
    pathEnd S b (backs L).reverse = some x

/-- The leader is about to read the entry `v`. -/
structure Going (S : Snap n D k) (L : Reg) (b : Fin n) (τ : Kids (Site k)) (pre : List (Visit (Site k)))
    (v : Visit (Site k)) : Prop where
  wait : L.wait = false
  at' : AtVisit S L v
  paired : Paired τ (ems S pre)
  odd : L.pend = true ↔ (ems S pre).length % 2 = 1
  way : L.pend = true → WayTo S L b pre

/-- The leader has formed a pair at the entry `v` and has stored its next move. -/
structure Holding (S : Snap n D k) (L : Reg) (τ : Kids (Site k)) (pre : List (Visit (Site k)))
    (v : Visit (Site k)) : Prop where
  wait : L.wait = true
  pend : L.pend = false
  dep : L.dep = v.dep
  paired : Paired τ (ems S (pre ++ [v]))
  even : (ems S (pre ++ [v])).length % 2 = 0
  emit : emits S v = true
  next : (L.lk = 1 ∧ L.ln ≠ none ∧ L.ln = nxt S v) ∨
    (L.lk = 2 ∧ nxt S v = none ∧ 0 < v.dep ∧ L.ln = (siteRec S v.site).par ∧
      L.nx = (siteRec S v.site).sib) ∨
    (L.lk = 0 ∧ nxt S v = none ∧ v.dep = 0)

/-- `CoverInv` without the unsettled robots, for a leader with the register `L`, and an upper bound `c`
for the slots that remain before the last one. -/
def CovDat (S : Snap n D k) (L : Reg) (b : Fin n) (w : Site k) (τ : Kids (Site k)) (c : ℕ) : Prop :=
  ∃ pre v post, τ.tour = pre ++ v :: post ∧ v.site = w ∧
    ((Going S L b τ pre v ∧ c = post.length + ((ems S (v :: post)).length + if L.pend then 1 else 0) / 2) ∨
      (Holding S L τ pre v ∧ c = post.length + (ems S post).length / 2))

/-- The invariant `CoverInv`, taken apart. -/
theorem covDat_of_inv {ld : Fin k} {b : Fin n} {w : Site k} (h : CoverInv S ld b w τ)
    (hw : (S.reg ld).wait = true → (S.reg ld).pend = false) : ∃ c, CovDat S (S.reg ld) b w τ c := by
  obtain ⟨-, -, -, -, pre, v, post, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases hc : (S.reg ld).wait with
  | false =>
    rw [hc] at h4 h5 h6
    exact ⟨_, pre, v, post, h1, h2, Or.inl ⟨⟨hc, h7 hc, ⟨h4, h5⟩, h6, h9⟩, rfl⟩⟩
  | true =>
    rw [hc] at h4 h5 h6
    have hp := hw hc
    obtain ⟨g1, g2⟩ := h8 hc
    refine ⟨_, pre, v, post, h1, h2, Or.inr ⟨⟨hc, hp, h3, ⟨h4, h5⟩, ?_, g1, by rw [h2]; exact g2⟩, rfl⟩⟩
    have : ¬ (ems S (pre ++ [v])).length % 2 = 1 := fun g => by rw [hp] at h6; exact absurd (h6.2 g) (by simp)
    omega

/-- The invariant `CoverInv`, put together. -/
theorem inv_of_covDat {ld : Fin k} {b : Fin n} {w : Site k} {c : ℕ} (h : CovDat S (S.reg ld) b w τ c)
    (h1 : Resting S ld b) (h2 : (S.reg ld).probe = 0) (h3 : (S.reg ld).claim = 0)
    (h4 : (S.reg ld).ev = .no) : CoverInv S ld b w τ := by
  obtain ⟨pre, v, post, g1, g2, ⟨g, -⟩ | ⟨g, -⟩⟩ := h
  · refine ⟨h1, h2, h3, h4, pre, v, post, g1, g2, g.at'.1, ?_⟩
    dsimp only
    rw [g.wait]
    exact ⟨g.paired.prs, g.paired.cov, g.odd, fun _ => g.at', fun q => (by cases q), g.way⟩
  · refine ⟨h1, h2, h3, h4, pre, v, post, g1, g2, g.dep, ?_⟩
    dsimp only
    rw [g.wait, g.pend]
    refine ⟨g.paired.prs, g.paired.cov, ?_, fun q => (by cases q), fun _ => ⟨g.emit, by rw [← g2]; exact g.next⟩,
      fun q => (by cases q)⟩
    have := g.even
    exact ⟨fun q => (by cases q), fun q => absurd q (by unfold ems at this; simp only [ite_true]; omega)⟩

/-- At most `2t - 2 + t/2` slots remain before the last one. -/
theorem covDat_le {L : Reg} {b : Fin n} {w : Site k} {c : ℕ} (hT : TreeInv S l none door r τ)
    (h : CovDat S L b w τ c) : c + 2 ≤ 2 * τ.sites.length + τ.sites.length / 2 := by
  obtain ⟨pre, v, post, g1, g2, g⟩ := h
  have e1 := tour_length hT
  have e2 := (ems_tour hT).length_eq
  rw [g1] at e1 e2
  rw [ems_append, List.length_append] at e2
  simp only [List.length_append, List.length_cons] at e1
  rcases g with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · have : (if L.pend then 1 else 0) ≤ (ems S pre).length := by
      split
      · rename_i q; have := g.odd.1 q; omega
      · omega
    omega
  · rw [ems_cons, List.length_append] at e2
    omega
end Emits

/-! ## The leader in the mode COVER -/

/-- The register with which COVER begins the slot: an idle leader starts the tour. -/
def coStart (Y : Reg) : Reg :=
  if Y.mode = .idle then
    { startTour Y .cover with dep := 0, carry := true, ev := .no, pend := false, plen := 0 } else Y

/-- Is the entry taken into the order?  Read from the register `Z` and the record `R`. -/
def coEmit (Z : Reg) (R : NodeRec) : Bool := if Z.dep % 2 = 0 then Z.down else (nextQ Z R).isNone

/-- The register after reading `R`, if no pair is formed. -/
def goRes (Z : Reg) (R : NodeRec) : Reg :=
  let b : Reg := if coEmit Z R then { Z with got := true, pend := true, plen := 0 } else { Z with got := true }
  match tourStep b R with
  | some c => c
  | none => endCover b

/-- The register after reading `R`, if a pair is formed. -/
def pairRes (Z : Reg) (R : NodeRec) : Reg :=
  let b : Reg := { issue { Z with got := true } .pair none none none with
    pend := false, wait := true
    o0 := backAt Z (Z.plen - 1), o1 := backAt Z (Z.plen - 2), o2 := backAt Z (Z.plen - 3)
    b0 := Z.o0, b1 := Z.o1, b2 := Z.o2 }
  match nextQ Z R with
  | some p => { b with lk := 1, ln := some p }
  | none => if Z.dep = 0 then { b with lk := 0 } else { b with lk := 2, ln := R.par, nx := R.sib }

/-- The register after the second slot at a paired site. -/
def leaveRes (Z : Reg) : Reg :=
  let b : Reg := { Z with got := true, wait := false }
  { (if Z.lk = 1 then { b with mv := Z.ln, dmv := 1, down := true }
    else if Z.lk = 2 then { b with mv := Z.ln, dmv := 2, down := false }
    else endCover b : Reg) with lk := 0, ln := none }

/-- In round 7 the leader notes the port of its move, if a site waits for its partner. -/
def push (rv : ℕ → ℕ) (Y : Reg) : Reg :=
  if Y.mode = .cover ∧ Y.pend = true then
    match Y.mv with
    | some p =>
      { (match Y.plen with
          | 0 => { Y with o0 := p, b0 := rv p }
          | 1 => { Y with o1 := p, b1 := rv p }
          | _ => { Y with o2 := p, b2 := rv p } : Reg) with plen := Y.plen + 1 }
    | none => Y
  else Y

section
variable {deg : ℕ} {rv : ℕ → ℕ} {Y Z h : Reg} {co : List Reg} {r N T : ℕ}

theorem leader_co (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hr : r < 7)
    (hp : Y.probe = 0) (hc : Y.claim = 0) (hm : Y.mode = .cover ∨ (Y.mode = .idle ∧ T = G0 N)) :
    leader deg rv Y co r = (coverStep (coStart Y) co r, none) := by
  have hs : leadStart Y = coStart Y := by
    rcases hm with hm | ⟨hm, h2⟩
    · rw [leadStart_eq hN hT h1 (by rw [hm]; exact fun h => by cases h)]
      unfold coStart; rw [hm]; rfl
    · unfold leadStart coStart
      rw [ite_eq_left (by simp [hN, hT, h2, hm]), ite_eq_left hm]
  have hm' : (coStart Y).mode = .cover := by
    unfold coStart
    rcases hm with hm | ⟨hm, h2⟩
    · rw [hm]; exact hm
    · rw [ite_eq_left hm]; rfl
  have hc' : (coStart Y).claim = 0 := by unfold coStart; split <;> exact hc
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [hs, ite_eq_right (by simp [hc']), ite_eq_right (by simp [hc']), hm']

theorem coStart_T (t : ℕ) : coStart { Y with T := t } = { coStart Y with T := t } := by
  unfold coStart; split <;> rfl

theorem coStart_cover (h : Y.mode = .cover) : coStart Y = Y := by unfold coStart; rw [h]; rfl

theorem cover_quiet (hw : Y.wait = false) (hrd : rd Y co r = none) : coverStep Y co r = Y := by
  unfold coverStep; rw [hrd]; simp [hw]

theorem cover_wait (hw : Y.wait = true) (hg : r ≠ 4 ∨ Y.got = true) : coverStep Y co r = Y := by
  unfold coverStep
  rw [ite_eq_left hw, ite_eq_right]
  rcases hg with hg | hg <;> simp [hg]

theorem cover_leave (hw : Y.wait = true) (hg : Y.got = false) : coverStep Y co 4 = leaveRes Y := by
  unfold coverStep leaveRes
  rw [ite_eq_left hw, ite_eq_left (by simp [hg])]
  simp only [beq_iff_eq]

theorem cover_go (hw : Y.wait = false) (hrd : rd Y co r = some h)
    (hne : ¬ (coEmit Y (recHere h) = true ∧ Y.pend = true)) : coverStep Y co r = goRes Y (recHere h) := by
  unfold coverStep goRes
  rw [ite_eq_right (by simp [hw]), hrd]
  unfold coEmit nextQ at *
  dsimp only
  simp only [beq_iff_eq]
  rw [ite_eq_right (by simpa [Bool.and_eq_true] using hne)]
  rfl

theorem cover_pair (hw : Y.wait = false) (hrd : rd Y co r = some h)
    (hem : coEmit Y (recHere h) = true) (hpe : Y.pend = true) :
    coverStep Y co r = pairRes Y (recHere h) := by
  unfold coverStep pairRes
  rw [ite_eq_right (by simp [hw]), hrd]
  unfold coEmit nextQ at *
  dsimp only
  simp only [beq_iff_eq]
  rw [ite_eq_left (by simpa [Bool.and_eq_true] using And.intro hem hpe)]
  cases (if Y.down = true then (recHere h).kid else Y.nx) <;> rfl

theorem goRes_T (R : NodeRec) (t : ℕ) : goRes { Z with T := t } R = { goRes Z R with T := t } := by
  have e : coEmit { Z with T := t } R = coEmit Z R := rfl
  unfold goRes tourStep
  rw [e]
  cases coEmit Z R <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
  · cases (if Z.down = true then R.kid else Z.nx) with
    | some p => rfl
    | none =>
      dsimp only
      by_cases h2 : Z.dep = 0
      · simp only [h2, beq_self_eq_true, ite_true]; rfl
      · simp only [beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ite_false]; rfl

theorem pairRes_T (R : NodeRec) (t : ℕ) : pairRes { Z with T := t } R = { pairRes Z R with T := t } := by
  have e : nextQ { Z with T := t } R = nextQ Z R := rfl
  unfold pairRes
  rw [e]
  cases nextQ Z R with
  | some p => rfl
  | none => dsimp only; split <;> rfl

theorem leaveRes_T (t : ℕ) : leaveRes { Z with T := t } = { leaveRes Z with T := t } := by
  unfold leaveRes; dsimp only; split
  · rfl
  · split <;> rfl

theorem push_T (t : ℕ) : push rv { Y with T := t } = { push rv Y with T := t } := by
  unfold push; dsimp only
  split
  · cases Y with
    | mk =>
      rename_i mv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dsimp only
      split
      · split <;> rfl
      · rfl
  · rfl

theorem push_same : (push rv Y).id = Y.id ∧ (push rv Y).mv = Y.mv := by
  unfold push
  split
  · cases h : Y.mv with
    | none => exact ⟨rfl, h⟩
    | some p => dsimp only; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- After it has read, a leader in the mode COVER, or at the beginning of EXPAND, waits. -/
def Rests (Y : Reg) : Prop :=
  Y.role = .lead ∧ Y.carry = true ∧ Y.probe = 0 ∧ Y.claim = 0 ∧ Y.got = true ∧
    (Y.mode = .cover ∨ (Y.mode = .expand ∧ Y.scan = 0))

theorem leader_rests (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hr : r < 7) (hw : Rests Y) :
    leader deg rv Y co r = (Y, none) := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hw
  have hrd : rd Y co r = none := rd_got (Or.inl h5)
  rcases h6 with h6 | ⟨h6, h7⟩
  · rw [leader_co hN hT h1 hr h3 h4 (Or.inl h6), coStart_cover h6]
    cases hw : Y.wait with
    | true => rw [cover_wait hw (Or.inr h5)]
    | false => rw [cover_quiet hw hrd]
  · unfold leader
    rw [ite_eq_right (by simp [h3]), ite_eq_right (by simp; omega)]
    dsimp only
    rw [leadStart_eq hN hT h1 (by rw [h6]; exact fun h => by cases h),
      ite_eq_right (by simp [h4]), ite_eq_right (by simp [h4]), h6]
    dsimp only
    unfold expandStep
    simp [h3, h7, hrd]

theorem leader_push (hw : Rests Y) : leader deg rv Y co 7 = (endLead (push rv Y), Y.mv) := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hw
  unfold leader
  rw [ite_eq_right (by simp [h3]), ite_eq_left (by rfl), ite_eq_right (by simp [h3])]
  unfold push endLead
  cases hmv : Y.mv with
  | none =>
    by_cases h7 : Y.mode = .cover ∧ Y.pend = true
    · simp [h4, h7, newDep, hmv]
    · simp [h4, h7, newDep, hmv]
  | some p =>
    by_cases h7 : Y.mode = .cover ∧ Y.pend = true
    · simp only [h7.1, h7.2, beq_self_eq_true, Bool.and_self, ite_true, and_self]
      rcases hpl : Y.plen with _ | _ | q <;> simp [h4, newDep, hmv]
    · have h8 : (Y.mode == Mode.cover && Y.pend) = false := by
        rw [← Bool.not_eq_true]; simpa [Bool.and_eq_true] using h7
      simp [h4, h7, h8, newDep, hmv]
end

/-! ## What the registers of the leader say after a slot of COVER -/

/-- The fields that COVER does not change. -/
def SameLead (Y Z : Reg) : Prop :=
  Y.role = Z.role ∧ Y.carry = Z.carry ∧ Y.probe = Z.probe ∧ Y.claim = Z.claim ∧ Y.lab = Z.lab ∧
    Y.id = Z.id ∧ Y.N = Z.N ∧ Y.s = Z.s ∧ Y.t = Z.t ∧ Y.ev = Z.ev ∧ Y.ok = Z.ok ∧ Y.transit = Z.transit

/-- The next register begins EXPAND at the root. -/
def Begins (Y : Reg) (t : ℕ) : Prop :=
  Y.mode = .expand ∧ Y.mv = none ∧ newDep Y = 0 ∧ Y.down = true ∧ Y.scan = 0 ∧ Y.added = 0 ∧
    Y.quota = (t + 3) / 4

theorem goRes_spec (Z : Reg) (R : NodeRec) (hm : Z.mode = .cover) (hmv : Z.mv = none)
    (hw : Z.wait = false) (hp : Z.probe = 0) (hc : Z.claim = 0) :
    let Y := goRes Z R
    SameLead Y Z ∧ Y.got = true ∧ Y.cmd = Z.cmd ∧
      ((Y.mode = .cover ∧ Y.wait = false ∧ Y.pend = (coEmit Z R || Z.pend) ∧
          Y.plen = (if coEmit Z R then 0 else Z.plen) ∧ outs { Y with plen := 3 } = outs { Z with plen := 3 } ∧
          backs { Y with plen := 3 } = backs { Z with plen := 3 } ∧
          ((∃ p, nextQ Z R = some p ∧ Y.mv = some p ∧ newDep Y = Z.dep + 1 ∧ Y.down = true) ∨
            (nextQ Z R = none ∧ Z.dep ≠ 0 ∧ Y.mv = R.par ∧ (Y.mv ≠ none → newDep Y = Z.dep - 1) ∧
              Y.down = false ∧ Y.nx = R.sib))) ∨
        (nextQ Z R = none ∧ Z.dep = 0 ∧ Begins Y Z.t)) := by
  intro Y
  have hY : Y = goRes Z R := rfl
  clear_value Y
  unfold goRes tourStep at hY
  cases he : coEmit Z R <;> rw [he] at hY <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_or, Bool.false_or] at hY ⊢ <;>
  · unfold nextQ
    cases hq : (if Z.down = true then R.kid else Z.nx) with
    | some p =>
      rw [hq] at hY
      subst hY
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        Or.inl ⟨hm, hw, rfl, rfl, rfl, rfl, Or.inl ⟨p, rfl, rfl, rfl, rfl⟩⟩⟩
    | none =>
      rw [hq] at hY
      dsimp only at hY
      by_cases h2 : Z.dep = 0
      · simp only [h2, beq_self_eq_true, ite_true] at hY
        subst hY
        exact ⟨⟨rfl, rfl, hp.symm, hc.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
          Or.inr ⟨rfl, h2, rfl, hmv, by simp [newDep, endCover, startTour, hmv, h2], rfl, rfl, rfl, rfl⟩⟩
      · simp only [beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ite_false] at hY
        subst hY
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
          Or.inl ⟨hm, hw, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, h2, rfl, fun g => ?_, rfl, rfl⟩⟩⟩
        unfold newDep goUp at *
        dsimp only at g ⊢
        cases hp : R.par with
        | none => exact absurd hp g
        | some p => simp

theorem pairRes_spec (Z : Reg) (R : NodeRec) (hm : Z.mode = .cover) (hmv : Z.mv = none) :
    let Y := pairRes Z R
    SameLead Y Z ∧ Y.got = true ∧ Y.cmd = .pair ∧ Y.mode = .cover ∧ Y.wait = true ∧ Y.pend = false ∧
      Y.mv = none ∧ newDep Y = Z.dep ∧ Y.plen = Z.plen ∧
      Y.o0 = backAt Z (Z.plen - 1) ∧ Y.o1 = backAt Z (Z.plen - 2) ∧ Y.o2 = backAt Z (Z.plen - 3) ∧
      Y.b0 = Z.o0 ∧ Y.b1 = Z.o1 ∧ Y.b2 = Z.o2 ∧
      ((Y.lk = 1 ∧ Y.ln ≠ none ∧ Y.ln = nextQ Z R) ∨
        (Y.lk = 2 ∧ nextQ Z R = none ∧ 0 < Z.dep ∧ Y.ln = R.par ∧ Y.nx = R.sib) ∨
        (Y.lk = 0 ∧ nextQ Z R = none ∧ Z.dep = 0)) := by
  intro Y
  have hY : Y = pairRes Z R := rfl
  clear_value Y
  unfold pairRes at hY
  cases hq : nextQ Z R with
  | some p =>
    rw [hq] at hY; subst hY
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hm, rfl, rfl, hmv,
      by simp [newDep, issue, hmv], rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, by simp, rfl⟩⟩
  | none =>
    rw [hq] at hY; dsimp only at hY
    by_cases h2 : Z.dep = 0
    · rw [ite_eq_left h2] at hY; subst hY
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hm, rfl, rfl, hmv,
        by simp [newDep, issue, hmv], rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, h2⟩)⟩
    · rw [ite_eq_right h2] at hY; subst hY
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hm, rfl, rfl, hmv,
        by simp [newDep, issue, hmv], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, rfl, by omega, rfl, rfl⟩)⟩

theorem leaveRes_spec (Z : Reg) (hm : Z.mode = .cover) (hmv : Z.mv = none) (hp : Z.probe = 0)
    (hc : Z.claim = 0) :
    let Y := leaveRes Z
    SameLead Y Z ∧ Y.got = true ∧ Y.cmd = Z.cmd ∧
      ((Z.lk = 1 → Y.mode = .cover ∧ Y.wait = false ∧ Y.pend = Z.pend ∧ Y.mv = Z.ln ∧
          (Y.mv ≠ none → newDep Y = Z.dep + 1) ∧ Y.down = true) ∧
        (Z.lk = 2 → Y.mode = .cover ∧ Y.wait = false ∧ Y.pend = Z.pend ∧ Y.mv = Z.ln ∧
          (Y.mv ≠ none → newDep Y = Z.dep - 1) ∧ Y.down = false ∧ Y.nx = Z.nx) ∧
        (Z.lk = 0 → Z.dep = 0 → Begins Y Z.t)) := by
  intro Y
  have hY : Y = leaveRes Z := rfl
  clear_value Y
  have hd : ∀ (A : Reg) (d : ℕ), A.mv ≠ none → A.dmv = d → newDep A =
      if d = 1 then A.dep + 1 else if d = 2 then A.dep - 1 else A.dep := by
    intro A d g1 g2
    unfold newDep
    cases h : A.mv with
    | none => exact absurd h g1
    | some p => simp [g2]
  unfold leaveRes at hY
  dsimp only at hY
  by_cases h1 : Z.lk = 1
  · rw [ite_eq_left h1] at hY; subst hY
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      fun _ => ⟨hm, rfl, rfl, rfl, fun g => ?_, rfl⟩, fun g => absurd (h1.symm.trans g) (by decide),
      fun g => absurd (h1.symm.trans g) (by decide)⟩
    rw [hd _ 1 g rfl]; rfl
  · rw [ite_eq_right h1] at hY
    by_cases h2 : Z.lk = 2
    · rw [ite_eq_left h2] at hY; subst hY
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        fun g => absurd g h1, fun _ => ⟨hm, rfl, rfl, rfl, fun g => ?_, rfl, rfl⟩,
        fun g => absurd (h2.symm.trans g) (by decide)⟩
      rw [hd _ 2 g rfl]; rfl
    · rw [ite_eq_right h2] at hY; subst hY
      exact ⟨⟨rfl, rfl, hp.symm, hc.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        fun g => absurd g h1, fun g => absurd g h2,
        fun _ g => ⟨rfl, hmv, by simp [newDep, endCover, startTour, hmv, g], rfl, rfl, rfl, rfl⟩⟩

/-- What a round-7 note changes: only the way. -/
theorem push_spec (rv : ℕ → ℕ) (Y : Reg) :
    let E := endLead (push rv Y)
    SameLead E Y ∧ E.mode = Y.mode ∧ E.wait = Y.wait ∧ E.pend = Y.pend ∧ E.down = Y.down ∧ E.nx = Y.nx ∧
      E.dep = newDep Y ∧ E.lk = Y.lk ∧ E.ln = Y.ln ∧ E.scan = Y.scan ∧ E.added = Y.added ∧
      E.quota = Y.quota ∧
      (Y.mode = .cover → Y.pend = true → Y.plen ≤ 2 → ∀ p, Y.mv = some p →
        E.plen = Y.plen + 1 ∧ outs E = outs Y ++ [p] ∧ backs E = backs Y ++ [rv p]) := by
  intro E
  have hE : E = endLead (push rv Y) := rfl
  clear_value E
  unfold push at hE
  by_cases h : Y.mode = .cover ∧ Y.pend = true
  · rw [ite_eq_left h] at hE
    cases hmv : Y.mv with
    | none =>
      rw [hmv] at hE; subst hE
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, fun _ _ _ p g => by cases g⟩
    | some p =>
      rw [hmv] at hE; dsimp only at hE
      have h3 : newDep Y = if Y.dmv = 1 then Y.dep + 1 else if Y.dmv = 2 then Y.dep - 1 else Y.dep := by
        unfold newDep; simp [hmv]
      rcases hpl : Y.plen with _ | _ | q <;> rw [hpl] at hE
      · subst hE
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
          by rw [h3]; simp [endLead, newDep, hmv], rfl, rfl, rfl, rfl, rfl, fun _ _ _ q g => ?_⟩
        cases g; simp [endLead, outs, backs, hpl]
      · subst hE
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
          by rw [h3]; simp [endLead, newDep, hmv], rfl, rfl, rfl, rfl, rfl, fun _ _ _ q g => ?_⟩
        cases g; simp [endLead, outs, backs, hpl]
      · subst hE
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
          by rw [h3]; simp [endLead, newDep, hmv], rfl, rfl, rfl, rfl, rfl, fun _ _ g2 q' g => ?_⟩
        obtain rfl : q = 0 := by omega
        cases g; simp [endLead, outs, backs, hpl]
  · rw [ite_eq_right h] at hE; subst hE
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, fun g1 g2 => absurd ⟨g1, g2⟩ h⟩

theorem coStart_spec (Y : Reg) (hm : Y.mode = .cover ∨ Y.mode = .idle) :
    let Z := coStart Y
    Z.mode = .cover ∧ Z.role = Y.role ∧ Z.probe = Y.probe ∧ Z.claim = Y.claim ∧ Z.lab = Y.lab ∧
      Z.id = Y.id ∧ Z.N = Y.N ∧ Z.s = Y.s ∧ Z.t = Y.t ∧ Z.ok = Y.ok ∧ Z.transit = Y.transit ∧
      Z.cmd = Y.cmd ∧ Z.mv = Y.mv ∧ Z.got = Y.got := by
  intro Z
  have hZ : Z = coStart Y := rfl
  clear_value Z
  unfold coStart at hZ
  rcases hm with hm | hm
  · rw [ite_eq_right (by rw [hm]; decide)] at hZ; subst hZ
    exact ⟨hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_left hm] at hZ; subst hZ
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The slots of COVER in which no settled robot changes -/

section
variable {sn : ℕ → Snap n D k} {N T₀ l r : ℕ} {ld : Fin k} {B : Fin k → Reg} {b : Fin n} {Y : Reg}

/-- The rounds from `r` to 7, in which the leader waits, notes its port, and moves. -/
theorem cover_tail (hsn : SlotRun sn N T₀) (hC : Cast N l (· = ld) B) (hW : Ways (sn 0) l ld B (sn 0).pos)
    (hf2 : ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l → (sn 0).pos i = b)
    (hN : Y.N = N) (hw : Rests Y) (hcmd : Y.cmd = .no) :
    ∀ m r, r + m = 7 → St (sn 0) (sn r) l ld B (sn 0).pos b (T₀ + r) r Y →
      Slot8 (sn 0) (sn 8) l ld b (fun i => endReg (B i)) (T₀ + 8) (push (revN ((sn 0).G.rev b)) Y) := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  intro m
  induction m with
  | succ m ih =>
    intro r hm h
    refine ih (r + 1) (by omega) ?_
    exact lead_step hsn (by omega) h hC hw.1 (Or.inl hcmd) h.lab rfl fun co _ deg rv =>
      leader_rests (Y := { Y with T := T₀ + r }) (T := T₀ + r) hN rfl (by omega) (by omega) hw
  | zero =>
    intro r hm h
    obtain rfl : r = 7 := by omega
    have hg := hsn.goods 7 (by omega)
    have hr' : (T₀ + 7) % 8 = 7 := by omega
    have hR := hsn.round 7 (by omega)
    have hG := hsn.graph 7 (by omega)
    have hrole : (sn 7).role ld = .lead := by unfold Snap.role; rw [h.reg]; exact hw.1
    have hlab : ((sn 7).reg ld).lab = l := by rw [h.reg]; exact h.lab
    have hS : Still (sn 7) l (· = ld) 7 := by
      intro i hi _ _
      subst hi
      refine ⟨Or.inl ?_, fun h4 => by rw [hrole] at h4; cases h4⟩
      rw [h.reg]; exact hcmd
    have hmv := (push_same (rv := revN ((sn 0).G.rev b)) (Y := Y)).2
    refine ⟨fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, ?_⟩
    · rw [(endReg_role _).1] at h4
      rw [(endReg_role _).2] at h5
      obtain ⟨h6, h7⟩ := mid_stl hR hG hg (by omega) (by omega) hr' h.mid hC hS i hi h4 h5
      rw [ite_eq_left rfl] at h6
      exact ⟨h6, h7.trans (hW.home i hi h4 h5)⟩
    · rw [(endReg_role _).1] at h4
      rw [(endReg_role _).2] at h5
      have h8 := endReg_free h4
      have h9 := hf2 i hi h4 h5
      obtain ⟨h6, h7⟩ := mid_free_end (q := Y.mv) hR hG hg (by omega) (by omega) hr' h.mid hC hS i hi
        h4 h5 (by
          intro j hj _ _
          subst hj
          rw [h.reg]; exact ⟨hw.2.2.1, hw.2.2.2.1, hw.2.1, rfl⟩)
        ⟨ld, rfl, hrole, hlab, h.pos.trans h9.symm⟩
      dsimp only
      rw [h8, h6, h7, h9, hmv]
      exact ⟨rfl, rfl⟩
    · rw [(endReg_role _).1, (endReg_role _).2]
      refine mid_back hR hg (by omega) (by omega) h.mid (fun j hj _ _ => ?_) i hi h4 h5
      subst hj
      rw [h.reg]
      change Y.cmd ≠ _
      rw [hcmd]; decide
    · obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
      unfold outOf at hreg hpos
      rw [core_lead ((hg ld).lead hrole) (by omega) (by omega), hr', h.reg, h.pos,
        leader_push (Y := { Y with T := T₀ + 7 }) hw, push_T, hG] at hreg hpos
      refine ⟨?_, ?_⟩
      · rw [hreg]
        have := (push_same (rv := revN ((sn 0).G.rev b)) (Y := Y)).1
        generalize push (revN ((sn 0).G.rev b)) Y = E at this
        change ({ endLead E with T := T₀ + 7 + 1, id := Y.id } : Reg) = _
        rw [← this]; rfl
      · rw [hpos, goTo_congr hG, hmv]

/-- The rounds 0 to 4 if the leader acts in round 4. -/
theorem cover_to5 {Z : Reg} (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hZr : Z.role = .lead) (hZc : Z.cmd = .no) (hZl : Z.lab = l) (hZi : Z.id = ((sn 0).reg ld).id)
    (hZ0 : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      ({ Z with T := T₀ }, none))
    (hZ : ∀ r, 0 < r → r < 4 → ∀ co deg rv, leader deg rv { Z with T := T₀ + r } co r =
      ({ Z with T := T₀ + r }, none))
    (hYl : Y.lab = l) (hYi : Y.id = Z.id)
    (hY : St (sn 0) (sn 4) l ld (sn 0).reg (sn 0).pos b (T₀ + 4) 4 Z → ∀ co, CoOf (sn 4) ld co →
      ∀ deg rv, leader deg rv { Z with T := T₀ + 4 } co 4 = ({ Y with T := T₀ + 4 }, none)) :
    St (sn 0) (sn 5) l ld (sn 0).reg (sn 0).pos b (T₀ + 5) 5 Y := by
  have hc := (h.rest ld (by rw [h.lead]; decide)).2.2.2.2
  have s1 := lead_step (r := 0) hsn (by omega) h.st h.cast h.lead (Or.inl hc) hZl hZi hZ0
  have s2 := lead_step (r := 1) hsn (by omega) s1 h.cast hZr (Or.inl hZc) hZl rfl
    fun co _ deg rv => hZ 1 (by omega) (by omega) co deg rv
  have s3 := lead_step (r := 2) hsn (by omega) s2 h.cast hZr (Or.inl hZc) hZl rfl
    fun co _ deg rv => hZ 2 (by omega) (by omega) co deg rv
  have s4 := lead_step (r := 3) hsn (by omega) s3 h.cast hZr (Or.inl hZc) hZl rfl
    fun co _ deg rv => hZ 3 (by omega) (by omega) co deg rv
  exact lead_step (r := 4) hsn (by omega) s4 h.cast hZr (Or.inl hZc) hYl hYi (hY s4)

/-- What the slots of COVER need about the register `L` of the leader. -/
structure CoReady (L : Reg) (N T₀ : ℕ) : Prop where
  mode : L.mode = .cover ∨ (L.mode = .idle ∧ T₀ = G0 N)
  probe : L.probe = 0
  claim : L.claim = 0
  carry : (coStart L).carry = true

theorem CoReady.mode' {L : Reg} (h : CoReady L N T₀) : L.mode = .cover ∨ L.mode = .idle :=
  h.mode.imp id And.left

theorem goRes_rests {Z : Reg} {R : NodeRec} (hm : Z.mode = .cover) (hmv : Z.mv = none)
    (hw : Z.wait = false) (hr : Z.role = .lead) (hcar : Z.carry = true) (hp : Z.probe = 0)
    (hc : Z.claim = 0) : Rests (goRes Z R) := by
  obtain ⟨⟨a1, a2, a3, a4, -⟩, a5, -, a6⟩ := goRes_spec Z R hm hmv hw hp hc
  exact ⟨a1.trans hr, a2.trans hcar, a3.trans hp, a4.trans hc, a5,
    a6.imp (fun g => g.1) fun g => ⟨g.2.2.1, g.2.2.2.2.2.2.1⟩⟩

/-- **COVER, a slot without a pair**: the leader reads its record and makes one step of the tour. -/
theorem go_slot (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hr : CoReady ((sn 0).reg ld) N T₀) (hw : (coStart ((sn 0).reg ld)).wait = false) {w : Site k}
    (hown : OwnSite (sn 0) l w) (hp : sitePos (sn 0) w = some b)
    (hne : ¬ (coEmit (coStart ((sn 0).reg ld)) (siteRec (sn 0) w) = true ∧
      (coStart ((sn 0).reg ld)).pend = true)) :
    Res (sn 0) (sn 8) l ld b (T₀ + 8) id (push (revN ((sn 0).G.rev b))
      (goRes (coStart ((sn 0).reg ld)) (siteRec (sn 0) w))) := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  obtain ⟨hN, -, -, -, hc⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14⟩ := coStart_spec _ hr.mode'
  have hcar := hr.carry
  have hl0 : ∀ co, ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      (coverStep { coStart ((sn 0).reg ld) with T := T₀ } co 0, none) := by
    intro co deg rv
    rw [leader_co (Y := { (sn 0).reg ld with T := T₀ }) (T := T₀) hN rfl (by omega) (by omega)
      hr.probe hr.claim hr.mode, coStart_T]
  generalize coStart ((sn 0).reg ld) = Z at *
  have hZr := z2.trans h.lead
  have hZl := z5.trans h.lab
  have hZp := z3.trans hr.probe
  have hZcl := z4.trans hr.claim
  have hZmv := z13.trans hmv
  have hZg := z14.trans hgot
  have hrs := goRes_rests (R := siteRec (sn 0) w) z1 hZmv hw hZr hcar hZp hZcl
  obtain ⟨⟨y1, y2, y3, y4, y5, y6, y7, -⟩, -, y8, -⟩ := goRes_spec Z (siteRec (sn 0) w) z1 hZmv hw hZp hZcl
  have hps := push_spec (revN ((sn 0).G.rev b)) (goRes Z (siteRec (sn 0) w))
  refine res_id (hsn.graph 8 le_rfl) h (hps.1.1.trans hrs.1) (hps.1.2.2.2.2.1.trans (y5.trans hZl)) ?_
  have hYN := y7.trans (z7.trans hN)
  have hYc := y8.trans (z12.trans hc)
  obtain ⟨i, c⟩ := w
  cases c with
  | false =>
    refine cover_tail hsn h.cast h.ways (fun i _ => h.free_pos i) hYN hrs hYc 6 1 rfl ?_
    refine lead_step (r := 0) hsn (by omega) h.st h.cast h.lead (Or.inl hc) (y5.trans hZl) (y6.trans z6) ?_
    intro co hco deg rv
    obtain ⟨c, g1, -, g3⟩ := read0 h hown hp hZl hZg hgot hco T₀
    rw [← g3] at hne ⊢
    refine (hl0 co deg rv).trans ?_
    rw [cover_go (Y := { Z with T := T₀ }) hw g1 hne, goRes_T]
    rfl
  | true =>
    refine cover_tail hsn h.cast h.ways (fun i _ => h.free_pos i) hYN hrs hYc 2 5 rfl ?_
    have hlr : ∀ r, 0 < r → r < 7 → ∀ co deg rv, leader deg rv { Z with T := T₀ + r } co r =
        (coverStep { Z with T := T₀ + r } co r, none) := by
      intro r _ _ co deg rv
      rw [leader_co (Y := { Z with T := T₀ + r }) (T := T₀ + r) (z7.trans hN) rfl (by omega) (by omega)
        hZp hZcl (Or.inl z1), coStart_T, coStart_cover z1]
    refine cover_to5 (Z := Z) hsn h hZr (z12.trans hc) hZl z6 (fun co hco deg rv => ?_)
      (fun r g1 g2 co deg rv => ?_) (y5.trans hZl) y6 (fun h4 co hco deg rv => ?_)
    · rw [hl0, cover_quiet (Y := { Z with T := T₀ }) hw (read0_none h hown hp hZl hZg hgot hco T₀)]
    · rw [hlr r g1 (by omega), cover_quiet (Y := { Z with T := T₀ + r }) hw (rd_got (Or.inr ⟨by omega, by omega⟩))]
    · obtain ⟨g1, -, g3⟩ := read4 h hown hp hZg hZr h4 hco (T₀ + 4)
      rw [← g3] at hne ⊢
      rw [hlr 4 (by omega) (by omega), cover_go (Y := { Z with T := T₀ + 4 }) hw g1 hne, goRes_T]

theorem leaveRes_rests {Z : Reg} (hm : Z.mode = .cover) (hmv : Z.mv = none) (hr : Z.role = .lead)
    (hcar : Z.carry = true) (hp : Z.probe = 0) (hc : Z.claim = 0) : Rests (leaveRes Z) := by
  obtain ⟨⟨a1, a2, a3, a4, -⟩, a5, -⟩ := leaveRes_spec Z hm hmv hp hc
  refine ⟨a1.trans hr, a2.trans hcar, a3.trans hp, a4.trans hc, a5, ?_⟩
  unfold leaveRes; dsimp only
  by_cases h1 : Z.lk = 1
  · rw [ite_eq_left h1]; exact Or.inl hm
  · rw [ite_eq_right h1]
    by_cases h2 : Z.lk = 2
    · rw [ite_eq_left h2]; exact Or.inl hm
    · rw [ite_eq_right h2]; exact Or.inr ⟨rfl, rfl⟩

/-- **COVER, the second slot at a paired site**: the leader makes the move that it has stored. -/
theorem leave_slot (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hm : ((sn 0).reg ld).mode = .cover) (hpr : ((sn 0).reg ld).probe = 0) (hcl : ((sn 0).reg ld).claim = 0)
    (hcar : ((sn 0).reg ld).carry = true) (hw : ((sn 0).reg ld).wait = true) :
    Res (sn 0) (sn 8) l ld b (T₀ + 8) id
      (push (revN ((sn 0).G.rev b)) (leaveRes ((sn 0).reg ld))) := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  obtain ⟨hN, -, -, -, hc⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  have hrs := leaveRes_rests hm hmv h.lead hcar hpr hcl
  obtain ⟨⟨y1, y2, y3, y4, y5, y6, y7, -⟩, -, y8, -⟩ := leaveRes_spec _ hm hmv hpr hcl
  have hps := push_spec (revN ((sn 0).G.rev b)) (leaveRes ((sn 0).reg ld))
  refine res_id (hsn.graph 8 le_rfl) h (hps.1.1.trans hrs.1) (hps.1.2.2.2.2.1.trans (y5.trans h.lab)) ?_
  refine cover_tail hsn h.cast h.ways (fun i _ => h.free_pos i) (y7.trans hN) hrs (y8.trans hc) 2 5 rfl ?_
  have hlr : ∀ r, r < 7 → ∀ co deg rv, leader deg rv { (sn 0).reg ld with T := T₀ + r } co r =
      (coverStep { (sn 0).reg ld with T := T₀ + r } co r, none) := by
    intro r _ co deg rv
    rw [leader_co (Y := { (sn 0).reg ld with T := T₀ + r }) (T := T₀ + r) hN rfl (by omega) (by omega)
      hpr hcl (Or.inl hm), coStart_T, coStart_cover hm]
  refine cover_to5 (Z := (sn 0).reg ld) hsn h h.lead hc h.lab rfl (fun co hco deg rv => ?_)
    (fun r g1 g2 co deg rv => ?_) (y5.trans h.lab) y6 (fun h4 co hco deg rv => ?_)
  · have := hlr 0 (by omega) co deg rv
    rw [cover_wait (Y := { (sn 0).reg ld with T := T₀ + 0 }) hw (Or.inl (by decide))] at this
    exact this
  · rw [hlr r (by omega), cover_wait (Y := { (sn 0).reg ld with T := T₀ + r }) hw (Or.inl (by omega))]
  · rw [hlr 4 (by omega), cover_leave (Y := { (sn 0).reg ld with T := T₀ + 4 }) hw hgot, leaveRes_T]
end

/-! ## The robots of a pair -/

/-- The register of the robot settled at the later site of a pair, on its way to the earlier one. -/
def pairReg (Y a : Reg) : Reg :=
  { a with
    two := true, trip := 1, here := 1, plen := Y.plen, o0 := Y.o0, o1 := Y.o1, o2 := Y.o2
    b0 := Y.b0, b1 := Y.b1, b2 := Y.b2 }

/-- The same after it has taken over the record `R` of the earlier site. -/
def pairReg2 (Y a : Reg) (R : NodeRec) : Reg := { pairReg Y a with trip := 2, rec1 := R }

/-- The register of the robot that is freed at the earlier site. -/
def freedReg (Y : Reg) (i l N T : ℕ) : Reg :=
  { freeReg i l N T with transit := true, plen := Y.plen, b0 := Y.b0, b1 := Y.b1, b2 := Y.b2 }

section
variable {l N T r : ℕ} {B Y a : Reg} {R : NodeRec} {co : List Reg}

/-- A coverer makes its trip, also next to the command `pair`. -/
theorem settler_two_loose (hc : B.cmd = .no) (h2 : B.two = true)
    (ht : r = 4 → B.trip ≠ 1) (h3 : B.trip ≠ 3) (hr : r < 8)
    (hq : ∀ b ∈ co, b.lab = B.lab → (b.role = .lead ∨ b.role = .stl) → b.cmd = .no ∨ b.cmd = .pair) :
    settler (midReg B T r) co r = (midReg B T (r + 1), tripPort B r) := by
  have hc' : (midReg B T r).cmd = .no := hc
  have h4 : (co.find? fun b => (b.role == .lead || b.role == .stl) &&
          b.lab == (midReg B T r).lab && b.cmd != .no && b.cmd != .take && b.cmd != .pair) = none := by
    rw [List.find?_eq_none]
    intro b hb h8
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h8
    rcases hq b hb h8.1.1.1.2 h8.1.1.1.1 with h9 | h9
    · exact h8.1.1.2 h9
    · exact h8.2 h9
  have ht' : (midReg B T r).trip = B.trip := rfl
  have hs' : (midReg B T r).two = true := h2
  have h1 : (r == 4 && (midReg B T r).trip == 1) = false := by
    rw [ht', ← Bool.not_eq_true]; simp only [Bool.and_eq_true, beq_iff_eq, not_and]; exact ht
  unfold settler
  simp only [hs', Bool.true_or, ite_true, hc', bne_self_eq_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false]
  unfold settlerTwo
  rw [h4]
  simp only [ite_self, h1, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [ht']
  interval_cases r <;> simp [tripPort, midReg, hereAt, h2, outAt, backAt, h3]

/-- A settled robot with one home does nothing without a command for it. -/
theorem settler_one_loose (hN : a.N = N) (hT : a.T = T) (h : T < L0 N) (h2 : a.two = false) (h3 : a.trip = 0)
    (hc : a.cmd = .no) (hq : ∀ b ∈ co, b.walk = false ∧ (b.lab = a.lab → (b.role = .lead ∨ b.role = .stl) →
      b.cmd = .no) ∧ (r = 4 → b.lab = a.lab → b.role = .stl → b.trip = 1 → b.here ≠ 2)) :
    settler a co r = (a, none) := by
  have h5 : (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
      b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == a.lab)) = none := by
    rw [List.find?_eq_none]
    intro b hb h6
    obtain ⟨h7, h8, -⟩ := hq b hb
    simp only [h7, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.false_eq_true,
      false_or] at h6
    exact h6.1.1.1.2 (h8 h6.2 h6.1.1.1.1)
  have h6 : settlerRest a co r = (a, none) := by
    unfold settlerRest
    have h1 : (decide (L0 a.N ≤ a.T) && r == 0) = false := by rw [hN, hT]; simp; omega
    dsimp only
    rw [h1]
    simp only [Bool.false_eq_true, ite_false]
    have h2 : (if (r == 4) = true then co.find? fun b => b.role == .stl && b.trip == 1 && b.lab == a.lab &&
        b.here == 2 else none) = none := by
      split
      · rename_i hr
        rw [List.find?_eq_none]
        intro b hb h3
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        exact (hq b hb).2.2 (by simpa using hr) h3.1.2 h3.1.1.1 h3.1.1.2 h3.2
      · rfl
    rw [h2]
  unfold settler
  simp only [h2, h3, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false]
  unfold settlerOne
  rw [h5]
  dsimp only
  rw [h6]
  simp [hc]

/-- Round 1: the robot of the leader's node obeys the command `pair`. -/
theorem settler_pair (h2 : a.two = false) (h3 : a.trip = 0) (hc : a.cmd = .no)
    (hq : ∀ b ∈ co, b.walk = false ∧ (b.lab = a.lab → (b.role = .lead ∨ b.role = .stl) → b.cmd ≠ .no →
      b.cmd = .pair ∧ b.plen = Y.plen ∧ b.o0 = Y.o0 ∧ b.o1 = Y.o1 ∧ b.o2 = Y.o2 ∧ b.b0 = Y.b0 ∧
        b.b1 = Y.b1 ∧ b.b2 = Y.b2))
    (hu : ∃ b ∈ co, b.role = .lead ∧ b.lab = a.lab ∧ b.cmd = .pair) (hp : 1 ≤ Y.plen) :
    settler a co 1 = (midReg (pairReg Y a) a.T 2, tripPort Y 1) := by
  obtain ⟨b, h5, h6⟩ : ∃ b, (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) &&
      b.cmd != .no && b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == a.lab)) = some b ∧
      (b.cmd = .pair ∧ b.plen = Y.plen ∧ b.o0 = Y.o0 ∧ b.o1 = Y.o1 ∧ b.o2 = Y.o2 ∧ b.b0 = Y.b0 ∧
        b.b1 = Y.b1 ∧ b.b2 = Y.b2) := by
    cases h8 : (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) &&
      b.cmd != .no && b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == a.lab)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at h8
      obtain ⟨b, hb, h9, h10, h11⟩ := hu
      exact h8 b hb (by simp [h9, h10, h11])
    | some b =>
      have h9 := List.find?_some h8
      obtain ⟨h7, h10⟩ := hq b (List.mem_of_find?_eq_some h8)
      simp only [h7, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.false_eq_true,
        false_or] at h9
      exact ⟨b, rfl, h10 h9.2 h9.1.1.1.1 h9.1.1.1.2⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h6
  have hp' : 0 < Y.plen := hp
  unfold settler
  simp only [h2, h3, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false]
  unfold settlerOne
  rw [h5]
  simp [g1, g2, g3, g4, g5, g6, g7, g8, hc, midReg, pairReg, hereAt, tripPort, outAt, hp']

/-- Round 4: it takes over the record of the earlier site. -/
theorem settler_arrive (hc : a.cmd = .no)
    (hq : ∀ b ∈ co, b.lab = a.lab → (b.role = .lead ∨ b.role = .stl) → b.cmd = .no ∨ b.cmd = .pair)
    (h0 : ∀ b ∈ co, b.role = .stl → b.lab = a.lab → b.trip = 0 → b.rec0 = R)
    (hu : ∃ b ∈ co, b.role = .stl ∧ b.lab = a.lab ∧ b.trip = 0) :
    settler (midReg (pairReg Y a) T 4) co 4 = (midReg (pairReg2 Y a R) T 5, none) := by
  have h4 : (co.find? fun b => (b.role == .lead || b.role == .stl) &&
          b.lab == a.lab && b.cmd != .no && b.cmd != .take && b.cmd != .pair) = none := by
    rw [List.find?_eq_none]
    intro b hb h8
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h8
    rcases hq b hb h8.1.1.1.2 h8.1.1.1.1 with h9 | h9
    · exact h8.1.1.2 h9
    · exact h8.2 h9
  obtain ⟨b, h5, h6⟩ : ∃ b, (co.find? fun b => b.role == .stl && b.lab == a.lab && b.trip == 0) = some b ∧
      b.rec0 = R := by
    cases h8 : (co.find? fun b => b.role == .stl && b.lab == a.lab && b.trip == 0) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at h8
      obtain ⟨b, hb, h9, h10, h11⟩ := hu
      exact h8 b hb (by simp [h9, h10, h11])
    | some b =>
      have h9 := List.find?_some h8
      simp only [Bool.and_eq_true, beq_iff_eq] at h9
      exact ⟨b, rfl, h0 b (List.mem_of_find?_eq_some h8) h9.1.1 h9.1.2 h9.2⟩
  unfold settler settlerTwo
  simp only [midReg, pairReg, pairReg2, hereAt] at *
  simp [h4, h5, h6, hc]

/-- Round 4: the robot of the earlier site is freed. -/
theorem settler_freed (hN : a.N = N) (hT : a.T = T) (h2 : a.two = false) (h3 : a.trip = 0)
    (hq : ∀ b ∈ co, b.walk = false ∧ (b.lab = a.lab → (b.role = .lead ∨ b.role = .stl) →
      b.cmd = .no))
    (h0 : ∀ b ∈ co, b.role = .stl → b.lab = a.lab → b.trip = 1 →
      b.plen = Y.plen ∧ b.b0 = Y.b0 ∧ b.b1 = Y.b1 ∧ b.b2 = Y.b2)
    (hu : ∃ b ∈ co, b.role = .stl ∧ b.trip = 1 ∧ b.lab = a.lab ∧ b.here = 2) :
    settler a co 4 = (freedReg Y a.id a.lab N T, none) := by
  have h5 : (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
      b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == a.lab)) = none := by
    rw [List.find?_eq_none]
    intro b hb h6
    obtain ⟨h7, h8⟩ := hq b hb
    simp only [h7, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.false_eq_true,
      false_or] at h6
    exact h6.1.1.1.2 (h8 h6.2 h6.1.1.1.1)
  obtain ⟨b, h6, g1, g2, g3, g4⟩ : ∃ b, (co.find? fun b => b.role == .stl && b.trip == 1 &&
      b.lab == a.lab && b.here == 2) = some b ∧ b.plen = Y.plen ∧ b.b0 = Y.b0 ∧ b.b1 = Y.b1 ∧ b.b2 = Y.b2 := by
    cases h8 : (co.find? fun b => b.role == .stl && b.trip == 1 && b.lab == a.lab && b.here == 2) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at h8
      obtain ⟨b, hb, h9, h10, h11, h12⟩ := hu
      exact h8 b hb (by simp [h9, h10, h11, h12])
    | some b =>
      have h9 := List.find?_some h8
      simp only [Bool.and_eq_true, beq_iff_eq] at h9
      exact ⟨b, rfl, h0 b (List.mem_of_find?_eq_some h8) h9.1.1.1 h9.1.2 h9.1.1.2⟩
  unfold settler
  simp only [h2, h3, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false]
  unfold settlerOne
  rw [h5]
  dsimp only
  unfold settlerRest
  have h1 : (decide (L0 a.N ≤ a.T) && (4 : ℕ) == 0) = false := by simp
  dsimp only
  rw [h1]
  simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  rw [h6]
  simp [freedReg, freeReg, g1, g2, g3, g4, hN, hT]

/-- Rounds 5 to 7: the freed robot walks back with the coverer. -/
theorem free_back {deg : ℕ} {rv : ℕ → ℕ} (h : a.transit = true) (h5 : 5 ≤ r) (h7 : r ≤ 7) :
    freeStep deg rv a co r = (if r = 7 then { a with transit := false, plen := 0 } else a, tripPort a r) := by
  unfold freeStep tripPort
  rw [ite_eq_left h]
  obtain rfl | rfl | rfl : r = 5 ∨ r = 6 ∨ r = 7 := by omega
  all_goals simp [backAt]
end

/-! ## The slot in which a pair is formed -/

section
variable {sn : ℕ → Snap n D k} {N T₀ l r : ℕ} {ld i m : Fin k} {b u : Fin n} {Y : Reg}

theorem stl_round (hsn : SlotRun sn N T₀) (hr : r < 8) (j : Fin k) (hs : ((sn r).reg j).role = .stl) :
    ∃ co, CoOf (sn r) j co ∧ (∀ b ∈ co, b.walk = false) ∧
      (sn (r + 1)).reg j = { (settler ((sn r).reg j) co r).1 with
        T := T₀ + (r + 1), id := ((sn r).reg j).id } ∧
      (sn (r + 1)).pos j = goTo (sn 0) ((sn r).pos j) (settler ((sn r).reg j) co r).2 := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods r (by omega)
  obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round r hr).step j
  have hc := hco.good hg
  unfold outOf at hreg hpos
  rw [core_stl ((hg j).stl hs) hc (by omega) (by omega), show (T₀ + r) % 8 = r by omega] at hreg hpos
  exact ⟨co, hco, fun b hb => (good_cmd (hc b hb)).2, hreg, hpos.trans (goTo_congr (hsn.graph r (by omega)) _ _)⟩

theorem free_round (hsn : SlotRun sn N T₀) (hr : r < 8) (j : Fin k) (hs : ((sn r).reg j).role = .free) :
    ∃ co deg rv, CoOf (sn r) j co ∧ (∀ b ∈ co, b.walk = false) ∧
      (sn (r + 1)).reg j = { (freeStep deg rv ((sn r).reg j) co r).1 with
        T := T₀ + (r + 1), id := ((sn r).reg j).id } ∧
      (sn (r + 1)).pos j = goTo (sn 0) ((sn r).pos j) (freeStep deg rv ((sn r).reg j) co r).2 := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods r (by omega)
  obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round r hr).step j
  have hc := hco.good hg
  unfold outOf at hreg hpos
  rw [core_free ((hg j).free hs) hc (by omega) (by omega), show (T₀ + r) % 8 = r by omega] at hreg hpos
  exact ⟨co, _, _, hco, fun b hb => (good_cmd (hc b hb)).2, hreg,
    hpos.trans (goTo_congr (hsn.graph r (by omega)) _ _)⟩

/-- The three robots that take part in forming a pair. -/
def Trio (ld i m : Fin k) (j : Fin k) : Prop := j = ld ∨ j = i ∨ j = m

/-- The register of the coverer before round `r`. -/
def walkReg (Y a : Reg) (R : NodeRec) (T r : ℕ) : Reg :=
  if r ≤ 1 then { a with T := T } else if r ≤ 4 then midReg (pairReg Y a) T r
  else midReg (pairReg2 Y a R) T r

/-- The register of the freed robot before round `r`. -/
def mateReg (Y a : Reg) (N T r : ℕ) : Reg :=
  if r ≤ 4 then { a with T := T } else if r ≤ 7 then freedReg Y a.id a.lab N T
  else { freedReg Y a.id a.lab N T with transit := false, plen := 0 }

/-- **The tree before round `r` of the slot that forms a pair**, `1 ≤ r ≤ 8`. -/
structure PairSt (S₀ S : Snap n D k) (l N : ℕ) (ld i m : Fin k) (Y : Reg) (b u : Fin n) (T r : ℕ) :
    Prop where
  mid : Mid S₀ S l (Trio ld i m) S₀.reg S₀.pos T r
  lead : S.reg ld = { (if r = 8 then endLead Y else Y) with T := T } ∧ S.pos ld = b
  walker : S.reg i = walkReg Y (S₀.reg i) (S₀.reg m).rec0 T r ∧ S.pos i = tripPos S₀ Y b r
  mate : S.reg m = mateReg Y (S₀.reg m) N T r ∧ S.pos m = if r ≤ 4 then u else tripPos S₀ Y b r

/-- What holds at the beginning of the slot that forms a pair at `b`, with the earlier site at `u`. -/
structure PairOk (S : Snap n D k) (N T l : ℕ) (ld i m : Fin k) (b u : Fin n) (Y : Reg) : Prop where
  ok : TreeOk S N T l ld b
  walker : S.role i = .stl ∧ (S.reg i).lab = l ∧ (S.reg i).two = false ∧ S.pos i = b
  mate : S.role m = .stl ∧ (S.reg m).lab = l ∧ (S.reg m).two = false ∧ S.pos m = u
  ne : i ≠ m
  rests : Rests Y
  mode : Y.mode = .cover
  cmd : Y.cmd = .pair
  mv : Y.mv = none
  pend : Y.pend = false
  size : Y.N = N
  lab : Y.lab = l
  id : Y.id = (S.reg ld).id
  plen : 1 ≤ Y.plen ∧ Y.plen ≤ 3
  out : pathEnd S b (outs Y) = some u
  back : pathEnd S u (backs Y) = some b

theorem PairOk.apart {S : Snap n D k} {T : ℕ} (h : PairOk S N T l ld i m b u Y) {j : Fin k}
    (hj : S.role j = .stl) (h2 : S.pos j = b ∨ S.pos j = u) : j = i ∨ j = m := by
  have key : ∀ j', S.role j' = .stl → S.pos j = S.pos j' → j = j' := fun j' g1 g2 =>
    congrArg Prod.fst (h.ok.apart (j, false) (j', false) (S.pos j) ⟨hj, fun g => by cases g⟩
      ⟨g1, fun g => by cases g⟩ rfl (by unfold sitePos; simp [g2]))
  rcases h2 with g | g
  · exact Or.inl (key i h.walker.1 (g.trans h.walker.2.2.2.symm))
  · exact Or.inr (key m h.mate.1 (g.trans h.mate.2.2.2.symm))

theorem PairOk.bu {S : Snap n D k} {T : ℕ} (h : PairOk S N T l ld i m b u Y) : b ≠ u := by
  intro g
  refine h.ne (congrArg Prod.fst (h.ok.apart (i, false) (m, false) b ⟨h.walker.1, fun g => by cases g⟩
      ⟨h.mate.1, fun g => by cases g⟩ ?_ ?_))
  · unfold sitePos; simp [h.walker.2.2.2]
  · unfold sitePos; simp [h.mate.2.2.2, g]

theorem PairOk.nld {S : Snap n D k} {T : ℕ} (h : PairOk S N T l ld i m b u Y) : i ≠ ld ∧ m ≠ ld := by
  constructor
  · intro g; have := h.walker.1; rw [g, h.ok.lead] at this; cases this
  · intro g; have := h.mate.1; rw [g, h.ok.lead] at this; cases this

theorem walkReg_eq (Y a : Reg) (R : NodeRec) (T r : ℕ) : (walkReg Y a R T r).role = a.role ∧
    (walkReg Y a R T r).lab = a.lab ∧ (walkReg Y a R T r).cmd = a.cmd ∧ (walkReg Y a R T r).id = a.id := by
  unfold walkReg; split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Whoever gives a command in the tree is the leader, or an unsettled robot. -/
theorem PairSt.quiet {S₀ S : Snap n D k} {T : ℕ} (h : PairOk S₀ N T₀ l ld i m b u Y)
    (hS : PairSt S₀ S l N ld i m Y b u T r) {j : Fin k} (h1 : S.role j = .lead ∨ S.role j = .stl)
    (h2 : (S.reg j).lab = l) (h3 : (S.reg j).cmd ≠ .no) : j = ld := by
  by_contra hne
  have hci := (h.ok.rest i (by rw [h.walker.1]; decide)).2.2.2.2
  have hcm := (h.ok.rest m (by rw [h.mate.1]; decide)).2.2.2.2
  by_cases hX : Trio ld i m j
  · rcases hX with rfl | rfl | rfl
    · exact hne rfl
    · rw [hS.walker.1, (walkReg_eq _ _ _ _ _).2.2.1] at h3; exact h3 hci
    · rw [hS.mate.1] at h3
      unfold mateReg at h3
      split at h3
      · exact h3 hcm
      · split at h3 <;> exact h3 rfl
  · obtain ⟨g1, g2 | g2⟩ := hS.mid.back j hX (by rcases h1 with g | g <;> rw [g] <;> decide) h2
    · rw [(hS.mid.stl j hX g2 g1).1] at h3
      exact h3 (h.ok.rest j (by unfold Snap.role; rw [g2]; decide)).2.2.2.2
    · unfold Snap.role at h1; rw [(hS.mid.free j hX g2 g1).1] at h1
      rcases h1 with g | g <;> exact absurd (g2.symm.trans g) (by decide)

theorem PairSt.ldcmd {S₀ S : Snap n D k} {T : ℕ} (_ : PairOk S₀ N T₀ l ld i m b u Y)
    (hS : PairSt S₀ S l N ld i m Y b u T r) (hr : r < 8) : S.reg ld = { Y with T := T } := by
  have := hS.lead.1; rwa [ite_eq_right (by omega)] at this

/-- The other robots of the tree in the rounds 1 to 7. -/
theorem pair_others (hsn : SlotRun sn N T₀) (h : PairOk (sn 0) N T₀ l ld i m b u Y) (hr1 : 1 ≤ r)
    (hr : r ≤ 7) (hS : PairSt (sn 0) (sn r) l N ld i m Y b u (T₀ + r) r) :
    Mid (sn 0) (sn (r + 1)) l (Trio ld i m) (sn 0).reg (sn 0).pos (T₀ + (r + 1)) (r + 1) := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hld := hS.ldcmd h (by omega)
  have hrole : (sn r).role ld = .lead := by unfold Snap.role; rw [hld]; exact h.rests.1
  have hlab : ((sn r).reg ld).lab = l := by rw [hld]; exact h.lab
  have hcmd : ((sn r).reg ld).cmd = .pair := by rw [hld]; exact h.cmd
  have hq : ∀ j, ((sn r).role j = .lead ∨ (sn r).role j = .stl) → ((sn r).reg j).lab = l →
      ((sn r).reg j).cmd = .no ∨ ((sn r).reg j).cmd = .pair := by
    intro j g1 g2
    by_cases g3 : ((sn r).reg j).cmd = .no
    · exact Or.inl g3
    · right; rw [hS.quiet h g1 g2 g3]; exact hcmd
  refine ⟨fun j hX h5 h6 => ?_, fun j hX h5 h6 => ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := hS.mid.stl j hX h5 h6
    have hrs := h.ok.rest j (by unfold Snap.role; rw [h5]; decide)
    have hhm := h.ok.home j h5
    obtain ⟨co, hco, hwk, hreg, hpos⟩ := stl_round hsn (r := r) (by omega) j (by rw [g1]; exact h5)
    rw [g1] at hreg hpos
    cases htw : ((sn 0).reg j).two with
    | true =>
      have ht : ((sn 0).reg j).trip = 2 := by rw [hhm.2.2, htw]; rfl
      have E := settler_two_loose (B := (sn 0).reg j) (T := T₀ + r) (r := r) (co := co) hrs.2.2.2.2 htw
        (fun _ => by omega) (by omega) (by omega) (by
          intro c hc g3 g4
          obtain ⟨j', -, -, rfl⟩ := hco.mem.1 hc
          exact hq j' g4 (g3.trans h6))
      rw [E] at hreg hpos
      refine ⟨hreg, ?_⟩
      rw [hpos, g2]; simp only [midPos, htw, ite_true]; rfl
    | false =>
      have ht : ((sn 0).reg j).trip = 0 := by rw [hhm.2.2, htw]; rfl
      have e : midReg ((sn 0).reg j) (T₀ + r) r = { (sn 0).reg j with T := T₀ + r } := by
        simp [midReg, htw]
      have hv : midPos (sn 0) ((sn 0).reg j) ((sn 0).pos j) r = (sn 0).pos j := by simp [midPos, htw]
      have hap : (sn 0).pos j ≠ b ∧ (sn 0).pos j ≠ u := by
        refine ⟨fun g => hX (Or.inr (h.apart h5 (Or.inl g))), fun g => hX (Or.inr (h.apart h5 (Or.inr g)))⟩
      have E : settler { (sn 0).reg j with T := T₀ + r } co r = ({ (sn 0).reg j with T := T₀ + r }, none) := by
        refine settler_one_loose (a := { (sn 0).reg j with T := T₀ + r }) (T := T₀ + r) hrs.1 rfl (by omega) htw ht
          hrs.2.2.2.2 ?_
        intro c hc
        refine ⟨hwk c hc, ?_⟩
        obtain ⟨j', hj1, hj2, rfl⟩ := hco.mem.1 hc
        rw [g2, hv] at hj2
        refine ⟨fun g3 g4 => ?_, fun g3 g4 g5 g6 g7 => ?_⟩
        · by_contra g5
          have := hS.quiet h g4 (g3.trans h6) g5
          rw [this, hS.lead.2] at hj2
          exact hap.1 hj2.symm
        · have g4 : ((sn r).reg j').lab = l := g4.trans h6
          by_cases hX' : Trio ld i m j'
          · rcases hX' with rfl | rfl | rfl
            · unfold Snap.role at hrole; rw [hrole] at g5; cases g5
            · rw [hS.walker.2, g3, (tripPos_out h.plen.2 h.out).1] at hj2
              exact hap.2 hj2.symm
            · rw [hS.mate.2, ite_eq_left (by omega)] at hj2
              exact hap.2 hj2.symm
          · obtain ⟨q1, q2⟩ := hS.mid.of_stl j' hX' g5 g4
            rw [(hS.mid.stl j' hX' q1 q2).1] at g6
            have q3 := (h.ok.home j' q1).2.2
            have g6 : ((sn 0).reg j').trip = 1 := g6
            rw [q3] at g6; split at g6 <;> cases g6
      rw [e, E] at hreg hpos
      refine ⟨by rw [hreg]; simp [midReg, htw], ?_⟩
      rw [hpos, g2, hv]; simp only [midPos, htw]; rfl
  · obtain ⟨g1, g2⟩ := hS.mid.free j hX h5 h6
    have hjl : j ≠ ld := fun g => hX (Or.inl g)
    obtain ⟨b1, b2, b3⟩ := h.ok.cast.free j hjl h5 h6
    obtain ⟨co, deg, rv, hco, hwk, hreg, hpos⟩ := free_round hsn (r := r) (by omega) j (by rw [g1]; exact h5)
    rw [g1] at hreg hpos
    have hu : ∀ c ∈ co, c.role = .lead → c.lab = ((sn 0).reg j).lab → c.cmd = .unpair →
        ∀ c' ∈ co, c'.role = .stl → c'.lab = ((sn 0).reg j).lab → c'.here ≠ 2 := by
      intro c hc q1 q2 q3
      obtain ⟨j', -, -, rfl⟩ := hco.mem.1 hc
      rcases hq j' (Or.inl q1) (q2.trans h6) with q | q <;> rw [q] at q3 <;> cases q3
    have e : freeStep deg rv { (sn 0).reg j with T := T₀ + r } co r = ({ (sn 0).reg j with T := T₀ + r }, none) := by
      by_cases hr7 : r = 7
      · subst hr7
        refine free_follow (o := { (sn 0).reg j with T := T₀ + 7 }) (q := none) b1 b2 b3 hwk hu ?_ ?_
        · intro c hc q1 q2
          obtain ⟨j', -, -, rfl⟩ := hco.mem.1 hc
          have q2 : ((sn 7).reg j').lab = l := q2.trans h6
          have : j' = ld := by
            by_contra hne
            by_cases hX' : Trio ld i m j'
            · rcases hX' with q | rfl | rfl
              · exact hne q
              · rw [hS.walker.1, (walkReg_eq _ _ _ _ _).1] at q1
                exact absurd (h.walker.1.symm.trans q1) (by decide)
              · rw [hS.mate.1] at q1; exact absurd q1 (by simp [mateReg, freedReg, freeReg])
            · exact hS.mid.not_lead j' hX' q1 q2
          rw [this, hld]
          exact ⟨h.rests.2.2.1, h.rests.2.2.2.1, h.rests.2.1, h.mv⟩
        · refine ⟨_, hco.mem.2 ⟨ld, hjl.symm, ?_, rfl⟩, hrole, hlab.trans h6.symm⟩
          rw [hS.lead.2, g2, h.ok.free_pos j h5 h6]
      · exact free_quiet (o := { (sn 0).reg j with T := T₀ + r }) b1 b2 b3 (by omega) hwk hu
    rw [e] at hreg hpos
    exact ⟨hreg, hpos.trans g2⟩
  · refine mid_back (hsn.round r (by omega)) (hsn.goods r (by omega)) (by omega) (by omega) hS.mid ?_
    intro j _ g1 g2 g3
    rcases hq j (Or.inl g1) g2 with q | q <;> rw [q] at g3 <;> cases g3

/-- The leader in the rounds 1 to 7. -/
theorem pair_lead (hsn : SlotRun sn N T₀) (h : PairOk (sn 0) N T₀ l ld i m b u Y)
    (hr : r ≤ 7) (hS : PairSt (sn 0) (sn r) l N ld i m Y b u (T₀ + r) r) :
    (sn (r + 1)).reg ld = { (if r + 1 = 8 then endLead Y else Y) with T := T₀ + (r + 1) } ∧
      (sn (r + 1)).pos ld = b := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hld := hS.ldcmd h (by omega)
  have hg := hsn.goods r (by omega)
  obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round r (by omega)).step ld
  unfold outOf at hreg hpos
  rw [core_lead ((hg ld).lead (by rw [hld]; exact h.rests.1)) (by omega) (by omega),
    show (T₀ + r) % 8 = r by omega, hld] at hreg hpos
  by_cases hr7 : r = 7
  · subst hr7
    rw [leader_push (Y := { Y with T := T₀ + 7 }) h.rests] at hreg hpos
    have e : ∀ rv, push rv { Y with T := T₀ + 7 } = { Y with T := T₀ + 7 } := by
      intro rv; unfold push; rw [ite_eq_right (by simp [h.pend])]
    rw [e] at hreg
    refine ⟨by rw [hreg]; rfl, ?_⟩
    rw [hpos, hS.lead.2]
    change goTo _ b Y.mv = b
    rw [h.mv]; rfl
  · rw [leader_rests (Y := { Y with T := T₀ + r }) (T := T₀ + r) h.size rfl (by omega) (by omega) h.rests] at hreg hpos
    rw [ite_eq_right (by omega)]
    exact ⟨hreg, hpos.trans hS.lead.2⟩

/-- The coverer in the rounds 1 to 7. -/
theorem pair_walker (hsn : SlotRun sn N T₀) (h : PairOk (sn 0) N T₀ l ld i m b u Y) (hr1 : 1 ≤ r)
    (hr : r ≤ 7) (hS : PairSt (sn 0) (sn r) l N ld i m Y b u (T₀ + r) r) :
    (sn (r + 1)).reg i = walkReg Y ((sn 0).reg i) ((sn 0).reg m).rec0 (T₀ + (r + 1)) (r + 1) ∧
      (sn (r + 1)).pos i = tripPos (sn 0) Y b (r + 1) := by
  have hld := hS.ldcmd h (by omega)
  have hrole : ((sn r).reg ld).role = .lead := by rw [hld]; exact h.rests.1
  have hlab : ((sn r).reg ld).lab = l := by rw [hld]; exact h.lab
  have hcmd : ((sn r).reg ld).cmd = .pair := by rw [hld]; exact h.cmd
  obtain ⟨w1, w2, w3, w4⟩ := h.walker
  have hrs := h.ok.rest i (by rw [w1]; decide)
  have hhm := h.ok.home i w1
  rw [w3] at hhm
  obtain ⟨g1, g2⟩ := hS.walker
  obtain ⟨co, hco, hwk, hreg, hpos⟩ := stl_round hsn (r := r) (by omega) i
    (by rw [g1, (walkReg_eq _ _ _ _ _).1]; exact w1)
  rw [g1] at hreg hpos
  rw [g2] at hpos
  have hq : ∀ c ∈ co, c.lab = l → (c.role = .lead ∨ c.role = .stl) → c.cmd = .no ∨ c.cmd = .pair := by
    intro c hc q1 q2
    obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hc
    by_cases q3 : ((sn r).reg j).cmd = .no
    · exact Or.inl q3
    · right; rw [hS.quiet h q2 q1 q3]; exact hcmd
  obtain rfl | hr2 | rfl | hr5 : r = 1 ∨ (2 ≤ r ∧ r ≤ 3) ∨ r = 4 ∨ 5 ≤ r := by omega
  · have e : walkReg Y ((sn 0).reg i) ((sn 0).reg m).rec0 (T₀ + 1) 1 = { (sn 0).reg i with T := T₀ + 1 } := rfl
    have E : settler { (sn 0).reg i with T := T₀ + 1 } co 1 =
        (midReg (pairReg Y { (sn 0).reg i with T := T₀ + 1 }) (T₀ + 1) 2, tripPort Y 1) := by
      refine settler_pair (Y := Y) (a := { (sn 0).reg i with T := T₀ + 1 }) w3 hhm.2.2 hrs.2.2.2.2 ?_ ?_ h.plen.1
      · intro c hc
        refine ⟨hwk c hc, fun q1 q2 q3 => ?_⟩
        obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hc
        rw [hS.quiet h q2 (q1.trans w2) q3, hld]
        exact ⟨h.cmd, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨_, hco.mem.2 ⟨ld, h.nld.1.symm, ?_, rfl⟩, hrole, hlab.trans w2.symm, hcmd⟩
        rw [hS.lead.2, g2]; rfl
    rw [e, E] at hreg hpos
    exact ⟨hreg, hpos⟩
  · have e : ∀ q, 2 ≤ q → q ≤ 4 → ∀ t, walkReg Y ((sn 0).reg i) ((sn 0).reg m).rec0 t q =
        midReg (pairReg Y ((sn 0).reg i)) t q := by
      intro q q1 q2 t; unfold walkReg; rw [ite_eq_right (by omega), ite_eq_left q2]
    rw [e r hr2.1 (by omega), settler_two_loose (B := pairReg Y ((sn 0).reg i)) hrs.2.2.2.2 rfl
      (fun _ => by omega) (show (_ : ℕ) ≠ 3 from fun g => by cases g) (by omega) (fun c hc q1 q2 => hq c hc (q1.trans w2) q2)] at hreg hpos
    rw [e (r + 1) (by omega) (by omega)]
    exact ⟨hreg, hpos⟩
  · have e : walkReg Y ((sn 0).reg i) ((sn 0).reg m).rec0 (T₀ + 4) 4 = midReg (pairReg Y ((sn 0).reg i)) (T₀ + 4) 4 := rfl
    have hp4 := (tripPos_out h.plen.2 h.out).1
    have E : settler (midReg (pairReg Y ((sn 0).reg i)) (T₀ + 4) 4) co 4 =
        (midReg (pairReg2 Y ((sn 0).reg i) ((sn 0).reg m).rec0) (T₀ + 4) 5, none) := by
      refine settler_arrive (Y := Y) (a := (sn 0).reg i) (T := T₀ + 4) (R := ((sn 0).reg m).rec0) hrs.2.2.2.2
        (fun c hc q1 q2 => hq c hc (q1.trans w2) q2) ?_ ?_
      · intro c hc q1 q2 q3
        obtain ⟨j, hj1, hj2, rfl⟩ := hco.mem.1 hc
        rw [g2, hp4] at hj2
        have q2 : ((sn 4).reg j).lab = l := q2.trans w2
        by_cases hX : Trio ld i m j
        · rcases hX with rfl | rfl | rfl
          · rw [hrole] at q1; cases q1
          · exact absurd rfl hj1
          · rw [hS.mate.1]; rfl
        · exfalso
          obtain ⟨p1, p2⟩ := hS.mid.of_stl j hX q1 q2
          obtain ⟨p3, p4⟩ := hS.mid.stl j hX p1 p2
          rw [p3] at q3
          have q3 : ((sn 0).reg j).trip = 0 := q3
          have p5 := (h.ok.home j p1).2.2
          cases htw : ((sn 0).reg j).two with
          | true => rw [p5, htw] at q3; cases q3
          | false =>
            have : midPos (sn 0) ((sn 0).reg j) ((sn 0).pos j) 4 = (sn 0).pos j := by simp [midPos, htw]
            rw [p4, this] at hj2
            exact hX (Or.inr (h.apart p1 (Or.inr hj2)))
      · have hm := h.ok.home m h.mate.1
        rw [h.mate.2.2.1] at hm
        refine ⟨_, hco.mem.2 ⟨m, h.ne.symm, ?_, rfl⟩, ?_, ?_, ?_⟩
        · rw [hS.mate.2, g2, hp4]; rfl
        · rw [hS.mate.1]; exact h.mate.1
        · rw [hS.mate.1]; exact h.mate.2.1.trans w2.symm
        · rw [hS.mate.1]; exact hm.2.2
    rw [e, E] at hreg hpos
    exact ⟨hreg, hpos⟩
  · have e : ∀ q, 5 ≤ q → ∀ t, walkReg Y ((sn 0).reg i) ((sn 0).reg m).rec0 t q =
        midReg (pairReg2 Y ((sn 0).reg i) ((sn 0).reg m).rec0) t q := by
      intro q q1 t; unfold walkReg; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e r hr5, settler_two_loose (B := pairReg2 Y ((sn 0).reg i) ((sn 0).reg m).rec0) hrs.2.2.2.2 rfl
      (fun _ => by omega) (show (_ : ℕ) ≠ 3 from fun g => by cases g) (by omega) (fun c hc q1 q2 => hq c hc (q1.trans w2) q2)] at hreg hpos
    rw [e (r + 1) (by omega)]
    exact ⟨hreg, hpos⟩

/-- The robot of the earlier site in the rounds 1 to 7. -/
theorem pair_mate (hsn : SlotRun sn N T₀) (h : PairOk (sn 0) N T₀ l ld i m b u Y) (hr1 : 1 ≤ r)
    (hr : r ≤ 7) (hS : PairSt (sn 0) (sn r) l N ld i m Y b u (T₀ + r) r) :
    (sn (r + 1)).reg m = mateReg Y ((sn 0).reg m) N (T₀ + (r + 1)) (r + 1) ∧
      (sn (r + 1)).pos m = if r + 1 ≤ 4 then u else tripPos (sn 0) Y b (r + 1) := by
  have h2 := hsn.hi
  obtain ⟨w1, w2, w3, w4⟩ := h.mate
  have hrs := h.ok.rest m (by rw [w1]; decide)
  have hhm := h.ok.home m w1
  rw [w3] at hhm
  obtain ⟨g1, g2⟩ := hS.mate
  by_cases hr5 : 5 ≤ r
  · have e : mateReg Y ((sn 0).reg m) N (T₀ + r) r = freedReg Y ((sn 0).reg m).id ((sn 0).reg m).lab N (T₀ + r) := by
      unfold mateReg; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [e] at g1
    obtain ⟨co, deg, rv, hco, hwk, hreg, hpos⟩ := free_round hsn (r := r) (by omega) m (by rw [g1]; rfl)
    rw [g1, free_back (a := freedReg Y ((sn 0).reg m).id ((sn 0).reg m).lab N (T₀ + r)) rfl hr5 hr] at hreg hpos
    rw [g2, ite_eq_right (by omega)] at hpos
    refine ⟨?_, ?_⟩
    rotate_left
    · rw [hpos, ite_eq_right (show ¬ r + 1 ≤ 4 by omega)]
      obtain rfl | rfl | rfl : r = 5 ∨ r = 6 ∨ r = 7 := by omega
      all_goals rfl
    rw [hreg]
    unfold mateReg
    obtain rfl | rfl | rfl : r = 5 ∨ r = 6 ∨ r = 7 := by omega
    all_goals rfl
  · have e : ∀ q, q ≤ 4 → ∀ t, mateReg Y ((sn 0).reg m) N t q = { (sn 0).reg m with T := t } := by
      intro q hq t; unfold mateReg; rw [ite_eq_left hq]
    rw [e r (by omega)] at g1
    rw [ite_eq_left (by omega)] at g2
    obtain ⟨co, hco, hwk, hreg, hpos⟩ := stl_round hsn (r := r) (by omega) m (by rw [g1]; exact w1)
    rw [g1] at hreg hpos
    have hq : ∀ c ∈ co, c.lab = ((sn 0).reg m).lab → (c.role = .lead ∨ c.role = .stl) → c.cmd = .no := by
      intro c hc q1 q2
      obtain ⟨j, -, hj, rfl⟩ := hco.mem.1 hc
      by_contra q3
      rw [hS.quiet h q2 (q1.trans w2) q3, hS.lead.2, g2] at hj
      exact h.bu hj
    have hone : ∀ c ∈ co, c.role = .stl → c.lab = ((sn 0).reg m).lab → c.trip = 1 → c = (sn r).reg i := by
      intro c hc q1 q2 q3
      obtain ⟨j, hj1, -, rfl⟩ := hco.mem.1 hc
      by_cases hX : Trio ld i m j
      · rcases hX with rfl | rfl | rfl
        · rw [hS.ldcmd h (by omega)] at q1; exact absurd (h.rests.1.symm.trans q1) (by decide)
        · rfl
        · exact absurd rfl hj1
      · exfalso
        obtain ⟨p1, p2⟩ := hS.mid.of_stl j hX q1 (q2.trans w2)
        rw [(hS.mid.stl j hX p1 p2).1] at q3
        have q3 : ((sn 0).reg j).trip = 1 := q3
        rw [(h.ok.home j p1).2.2] at q3; split at q3 <;> cases q3
    by_cases hr4 : r = 4
    · subst hr4
      have hp4 := (tripPos_out h.plen.2 h.out).1
      have hi4 : (sn 4).reg i = midReg (pairReg Y ((sn 0).reg i)) (T₀ + 4) 4 := hS.walker.1
      have E : settler { (sn 0).reg m with T := T₀ + 4 } co 4 =
          (freedReg Y ((sn 0).reg m).id ((sn 0).reg m).lab N (T₀ + 4), none) := by
        refine settler_freed (Y := Y) (a := { (sn 0).reg m with T := T₀ + 4 }) (T := T₀ + 4) hrs.1 rfl w3 hhm.2.2
          (fun c hc => ⟨hwk c hc, hq c hc⟩) ?_ ?_
        · intro c hc q1 q2 q3
          rw [hone c hc q1 q2 q3, hi4]; exact ⟨rfl, rfl, rfl, rfl⟩
        · refine ⟨_, hco.mem.2 ⟨i, h.ne, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
          · rw [hS.walker.2, g2, hp4]
          · rw [hi4]; exact h.walker.1
          · rw [hi4]; rfl
          · rw [hi4]; exact h.walker.2.1.trans w2.symm
          · rw [hi4]; rfl
      rw [E] at hreg hpos
      refine ⟨hreg, ?_⟩
      rw [hpos, g2]; exact ((tripPos_out h.plen.2 h.out).2).symm
    · rw [settler_one_loose (a := { (sn 0).reg m with T := T₀ + r }) (T := T₀ + r) hrs.1 rfl (by omega) w3 hhm.2.2
        hrs.2.2.2.2 fun c hc => ⟨hwk c hc, hq c hc, fun g => absurd g hr4⟩] at hreg hpos
      rw [e (r + 1) (by omega), ite_eq_left (by omega)]
      exact ⟨hreg, hpos.trans g2⟩

/-- **The rounds 1 to 7 of the slot that forms a pair.** -/
theorem pair_rounds (hsn : SlotRun sn N T₀) (h : PairOk (sn 0) N T₀ l ld i m b u Y)
    (hS : PairSt (sn 0) (sn 1) l N ld i m Y b u (T₀ + 1) 1) :
    ∀ q ≤ 7, PairSt (sn 0) (sn (q + 1)) l N ld i m Y b u (T₀ + (q + 1)) (q + 1) := by
  intro q
  induction q with
  | zero => intro _; exact hS
  | succ q ih =>
    intro hq
    have := ih (by omega)
    exact ⟨pair_others hsn h (by omega) hq this, pair_lead hsn h hq this, pair_walker hsn h (by omega) hq this,
      pair_mate hsn h (by omega) hq this⟩

/-- The state after round 0, in which the leader has given the command `pair`. -/
theorem pair_first (h : PairOk (sn 0) N T₀ l ld i m b u Y)
    (h1 : St (sn 0) (sn 1) l ld (sn 0).reg (sn 0).pos b (T₀ + 1) 1 Y) :
    PairSt (sn 0) (sn 1) l N ld i m Y b u (T₀ + 1) 1 := by
  have key : ∀ j, j ≠ ld → (sn 0).role j = .stl → ((sn 0).reg j).lab = l → ((sn 0).reg j).two = false →
      (sn 1).reg j = { (sn 0).reg j with T := T₀ + 1 } ∧ (sn 1).pos j = (sn 0).pos j := by
    intro j g1 g2 g3 g4
    obtain ⟨g5, g6⟩ := h1.mid.stl j g1 g2 g3
    refine ⟨by rw [g5]; simp [midReg, g4], by rw [g6]; simp [midPos, g4]⟩
  obtain ⟨w1, w2, w3, w4⟩ := h.walker
  obtain ⟨m1, m2, m3, m4⟩ := h.mate
  have hi := key i h.nld.1 w1 w2 w3
  have hm := key m h.nld.2 m1 m2 m3
  refine ⟨⟨fun j hX => h1.mid.stl j fun g => hX (Or.inl g), fun j hX => h1.mid.free j fun g => hX (Or.inl g),
    fun j hX => h1.mid.back j fun g => hX (Or.inl g)⟩, ⟨h1.reg, h1.pos⟩, ⟨hi.1, hi.2.trans w4⟩, ⟨hm.1, hm.2.trans m4⟩⟩
end

/-! ## What a slot of COVER does to the tree -/

/-- **What a slot of COVER does to the tree `l`**: the sites go over by `σ`, the leader ends its rounds
0 to 6 with the register `Y` and makes its move with the unsettled robots. -/
structure CoRes (S S' : Snap n D k) (l : ℕ) (ld : Fin k) (b : Fin n) (T : ℕ) (σ : Site k → Site k)
    (Y : Reg) : Prop where
  moved : Moved S S' l σ
  lead : S'.reg ld = { endLead Y with T := T } ∧ S'.pos ld = goTo S b Y.mv
  mates : ∀ i, i ≠ ld → S'.role i = .free → (S'.reg i).lab = l →
    (S'.reg i).probe ≠ 2 ∧ (S'.reg i).claim = 0 ∧ S'.pos i = goTo S b Y.mv
  same : ∀ i, (S'.role i ≠ .neu ∧ (S'.reg i).lab = l) ↔ (S.role i ≠ .neu ∧ (S.reg i).lab = l)
  still : ∀ i, i ≠ ld → S'.role i ≠ .neu → (S'.reg i).lab = l → (S'.reg i).transit = false ∧
    (S'.reg i).mv = none ∧ (S'.reg i).cmd = .no ∧ (S'.reg i).got = false
  home : ∀ i, S'.role i = .stl → (S'.reg i).lab = l →
    (S'.reg i).here = 1 ∧ (S'.reg i).plen ≤ 3 ∧ (S'.reg i).trip = if (S'.reg i).two then 2 else 0
  paths : ∀ i, OwnSite S' l (i, true) →
    ∃ u, sitePos S' (i, true) = some u ∧ pathEnd S' u (backs (S'.reg i)) = some (S'.pos i)

/-- The site `(m, false)` becomes the second home of `i`. -/
def join (i m : Fin k) (x : Site k) : Site k := if x = (m, false) then (i, true) else x

section
variable {S S' : Snap n D k} {l N T T' : ℕ} {ld i m : Fin k} {b b' u : Fin n} {Y : Reg}

/-- The slots without a pair. -/
theorem coRes_of_res {σ : Site k → Site k} (hG : S'.G = S.G) (h : TreeOk S N T l ld b)
    (hR : Res S S' l ld b T' σ Y) (hL : ∀ i, S'.role i = .lead → S.role i = .lead) :
    CoRes S S' l ld b T' σ Y := by
  refine ⟨hR.moved, hR.lead, fun i h1 h2 h3 => ?_, hR.same, fun i h1 h2 h3 => ?_,
    fun i h1 h2 => (hR.home i h1 h2).1, fun i hi => ?_⟩
  · obtain ⟨g1, g2, g3, g4⟩ := hR.mates i h1 h2 h3
    obtain ⟨-, g5, g6⟩ := h.cast.free i h1 g1 g2
    rw [g3]; exact ⟨g5, g6, g4⟩
  · cases h4 : S'.role i with
    | neu => exact absurd h4 h2
    | stl => exact (hR.home i h4 h3).2.1
    | free =>
      obtain ⟨g1, g2, g3, -⟩ := hR.mates i h1 h4 h3
      have h6 := h.rest i (by rw [g1]; decide)
      have h7 := h.rest2 i (by rw [g1]; decide)
      rw [g3]; exact ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩
    | lead => exact absurd (h.only i (hL i h4) ((hR.same i).1 ⟨h2, h3⟩).2) h1
  · obtain ⟨g1, g2⟩ := (hR.home i hi.1.1 hi.2).2.2 (hi.1.2 rfl)
    obtain ⟨g3, -, g4⟩ := site_same (l := l) hG g1 g2 true
    obtain ⟨u, q1, q2⟩ := h.paths i (g3.1 hi).1
    exact ⟨u, g4.trans q1, by rw [pathEnd_congr hG, g2, g1]; exact q2⟩

/-- **The slot that forms a pair**, for the whole tree. -/
theorem coRes_pair (hG : S'.G = S.G) (h : PairOk S N T l ld i m b u Y)
    (hS : PairSt S S' l N ld i m Y b u T' 8) : CoRes S S' l ld b T' (join i m) Y := by
  obtain ⟨w1, w2, w3, w4⟩ := h.walker
  obtain ⟨m1, m2, m3, m4⟩ := h.mate
  have hne := h.ne
  have h8 := tripPos_back h.plen.2 (tripPos_out h.plen.2 h.out).2 h.back
  have hld : S'.reg ld = { endLead Y with T := T' } := hS.lead.1
  have hi : S'.reg i = midReg (pairReg2 Y (S.reg i) (S.reg m).rec0) T' 8 := hS.walker.1
  have hm : S'.reg m = { freedReg Y (S.reg m).id (S.reg m).lab N T' with transit := false, plen := 0 } :=
    hS.mate.1
  have hip : S'.pos i = b := hS.walker.2.trans h8
  have hmp : S'.pos m = b := hS.mate.2.trans h8
  have hgo : goTo S b Y.mv = b := by rw [h.mv]; rfl
  have hldr : S'.role ld = .lead := by unfold Snap.role; rw [hld]; exact h.rests.1
  have hir : S'.role i = .stl := by unfold Snap.role; rw [hi]; exact w1
  have hmr : S'.role m = .free := by unfold Snap.role; rw [hm]; rfl
  have hil : (S'.reg i).lab = l := by rw [hi]; exact w2
  have hrsi := h.ok.rest i (by rw [w1]; decide)
  have hrsi2 := h.ok.rest2 i (by rw [w1]; decide)
  have hsi : siteRec S' (i, false) = siteRec S (i, false) ∧ sitePos S' (i, false) = sitePos S (i, false) := by
    refine ⟨by unfold siteRec; rw [hi]; rfl, ?_⟩
    unfold sitePos; simp [hip, w4]
  have hsm : siteRec S' (i, true) = siteRec S (m, false) ∧ sitePos S' (i, true) = sitePos S (m, false) := by
    refine ⟨by unfold siteRec; rw [hi]; rfl, ?_⟩
    have e1 : sitePos S' (i, true) = pathEnd S' (S'.pos i) (outs (S'.reg i)) := rfl
    have e2 : sitePos S (m, false) = some (S.pos m) := rfl
    rw [e1, e2, pathEnd_congr hG, hip, m4, hi]; exact h.out
  -- the other settled robots
  have hoth : ∀ j, ¬ Trio ld i m j →
      (S.role j = .stl ∧ (S.reg j).lab = l) ∨ (S'.role j = .stl ∧ (S'.reg j).lab = l) →
      S.role j = .stl ∧ (S.reg j).lab = l ∧ S'.reg j = { S.reg j with T := T' } ∧ S'.pos j = S.pos j := by
    intro j hX hj
    obtain ⟨g1, g2⟩ : S.role j = .stl ∧ (S.reg j).lab = l := by
      rcases hj with g | g
      · exact g
      · exact hS.mid.of_stl j hX g.1 g.2
    obtain ⟨g3, g4⟩ := hS.mid.stl j hX g1 g2
    refine ⟨g1, g2, ?_, g4.trans (h.ok.ways.home j (fun g => hX (Or.inl g)) g1 g2)⟩
    rw [g3]; exact midReg_end (h.ok.home j g1).1 T' T'
  have hmoved : Moved S S' l (join i m) := by
    have hnew : OwnSite S' l (i, true) := ⟨⟨hir, fun _ => by rw [hi]; rfl⟩, hil⟩
    have hold : OwnSite S' l (i, false) := ⟨⟨hir, fun g => by cases g⟩, hil⟩
    have hstl : ∀ j c, OwnSite S l (j, c) → j ≠ ld := by
      rintro j c hx rfl
      have := hx.1.1; rw [h.ok.lead] at this; cases this
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, c⟩ hx
      unfold join
      by_cases h2 : ((j, c) : Site k) = (m, false)
      · rw [ite_eq_left h2, h2]; exact ⟨hnew, hsm⟩
      · rw [ite_eq_right h2]
        by_cases h3 : j = i
        · subst h3
          cases c with
          | false => exact ⟨hold, hsi⟩
          | true => exact absurd (hx.1.2 rfl) (by simp [w3])
        · by_cases h4 : j = m
          · subst h4
            cases c with
            | false => exact absurd rfl h2
            | true => exact absurd (hx.1.2 rfl) (by simp [m3])
          · have hX : ¬ Trio ld i m j := by
              rintro (g | g | g)
              · exact hstl j c hx g
              · exact h3 g
              · exact h4 g
            obtain ⟨-, -, g3, g4⟩ := hoth j hX (Or.inl ⟨hx.1.1, hx.2⟩)
            obtain ⟨h7, h8, h9⟩ := site_same (l := l) hG g3 g4 c
            exact ⟨h7.2 hx, h8, h9⟩
    · rintro ⟨j, c⟩ hx
      by_cases h3 : j = i
      · subst h3
        cases c with
        | false => exact ⟨(j, false), ⟨⟨w1, fun g => by cases g⟩, w2⟩, by simp [join, hne]⟩
        | true => exact ⟨(m, false), ⟨⟨m1, fun g => by cases g⟩, m2⟩, by simp [join]⟩
      · have h4 : j ≠ m := by
          rintro rfl; have := hx.1.1; rw [hmr] at this; cases this
        have h5 : j ≠ ld := by
          rintro rfl; have := hx.1.1; rw [hldr] at this; cases this
        have hX : ¬ Trio ld i m j := by rintro (g | g | g) <;> contradiction
        obtain ⟨-, -, g3, g4⟩ := hoth j hX (Or.inr ⟨hx.1.1, hx.2⟩)
        exact ⟨(j, c), (site_same (l := l) hG g3 g4 c).1.1 hx, by simp [join, h4]⟩
    · intro x z hx hz hxz
      have hno : ¬ OwnSite S l (i, true) := fun g => by have := g.1.2 rfl; simp [w3] at this
      unfold join at hxz
      split at hxz <;> split at hxz
      · rename_i g1 g2; rw [g1, g2]
      · exact absurd (hxz ▸ hz) hno
      · exact absurd (hxz ▸ hx) hno
      · exact hxz
  -- the unsettled robots that were unsettled before
  have hfr : ∀ j, ¬ Trio ld i m j → S'.role j = .free → (S'.reg j).lab = l →
      S.role j = .free ∧ (S.reg j).lab = l ∧ S'.reg j = { S.reg j with T := T' } ∧ S'.pos j = b := by
    intro j hX g1 g2
    obtain ⟨g3, g4⟩ := hS.mid.of_free j hX g1 g2
    obtain ⟨g5, g6⟩ := hS.mid.free j hX g3 g4
    exact ⟨g3, g4, g5, g6.trans (h.ok.free_pos j g3 g4)⟩
  refine ⟨hmoved, ⟨hld, hS.lead.2.trans hgo.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h1 h2 h3
    rw [hgo]
    by_cases hX : Trio ld i m j
    · rcases hX with rfl | rfl | rfl
      · exact absurd rfl h1
      · rw [hir] at h2; cases h2
      · rw [hm]; exact ⟨by simp [freedReg, freeReg], rfl, hmp⟩
    · obtain ⟨g1, g2, g3, g4⟩ := hfr j hX h2 h3
      obtain ⟨-, g5, g6⟩ := h.ok.cast.free j h1 g1 g2
      rw [g3]; exact ⟨g5, g6, g4⟩
  · intro j
    by_cases hX : Trio ld i m j
    · rcases hX with rfl | rfl | rfl
      · exact iff_of_true ⟨by rw [hldr]; decide, by rw [hld]; exact h.lab⟩ ⟨by rw [h.ok.lead]; decide, h.ok.lab⟩
      · exact iff_of_true ⟨by rw [hir]; decide, hil⟩ ⟨by rw [w1]; decide, w2⟩
      · exact iff_of_true ⟨by rw [hmr]; decide, by rw [hm]; exact m2⟩ ⟨by rw [m1]; decide, m2⟩
    · constructor
      · rintro ⟨g1, g2⟩
        obtain ⟨g3, g4⟩ := hS.mid.back j hX g1 g2
        refine ⟨?_, g3⟩
        unfold Snap.role; rcases g4 with g | g <;> rw [g] <;> decide
      · rintro ⟨g1, g2⟩
        cases h4 : S.role j with
        | neu => exact absurd h4 g1
        | lead => exact absurd (Or.inl (h.ok.only j h4 g2)) hX
        | stl =>
          obtain ⟨-, -, g3, -⟩ := hoth j hX (Or.inl ⟨h4, g2⟩)
          unfold Snap.role at h4 ⊢; rw [g3]; exact ⟨by rw [show ({ S.reg j with T := T' } : Reg).role = _ from h4]; decide, g2⟩
        | free =>
          have g3 := (hS.mid.free j hX h4 g2).1
          unfold Snap.role at h4 ⊢; rw [g3]; exact ⟨by rw [show ({ S.reg j with T := T' } : Reg).role = _ from h4]; decide, g2⟩
  · intro j h1 h2 h3
    by_cases hX : Trio ld i m j
    · rcases hX with rfl | rfl | rfl
      · exact absurd rfl h1
      · rw [hi]; exact ⟨hrsi.2.2.1, hrsi2.1, hrsi.2.2.2.2, hrsi2.2⟩
      · rw [hm]; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨g3, g4⟩ := hS.mid.back j hX h2 h3
      have hj : S'.reg j = { S.reg j with T := T' } := by
        rcases g4 with g | g
        · exact (hoth j hX (Or.inl ⟨g, g3⟩)).2.2.1
        · exact (hS.mid.free j hX g g3).1
      have g5 : S.role j ≠ .neu := by unfold Snap.role; rcases g4 with g | g <;> rw [g] <;> decide
      have h6 := h.ok.rest j g5
      have h7 := h.ok.rest2 j g5
      rw [hj]; exact ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩
  · intro j h1 h2
    by_cases hX : Trio ld i m j
    · rcases hX with rfl | rfl | rfl
      · rw [hldr] at h1; cases h1
      · rw [hi]; exact ⟨rfl, h.plen.2, rfl⟩
      · rw [hmr] at h1; cases h1
    · obtain ⟨g1, g2, g3, -⟩ := hoth j hX (Or.inr ⟨h1, h2⟩)
      rw [g3]; exact h.ok.home j g1
  · intro j hj
    by_cases hX : Trio ld i m j
    · rcases hX with rfl | rfl | rfl
      · have := hj.1.1; rw [hldr] at this; cases this
      · refine ⟨u, hsm.2.trans (by unfold sitePos; simp [m4]), ?_⟩
        rw [pathEnd_congr hG, hip, hi]; exact h.back
      · have := hj.1.1; rw [hmr] at this; cases this
    · obtain ⟨g1, g2, g3, g4⟩ := hoth j hX (Or.inr ⟨hj.1.1, hj.2⟩)
      obtain ⟨g5, -, g6⟩ := site_same (l := l) hG g3 g4 true
      obtain ⟨u', q1, q2⟩ := h.ok.paths j (g5.1 hj).1
      exact ⟨u', g6.trans q1, by rw [pathEnd_congr hG, g4, g3]; exact q2⟩

/-- `SiteStep` for a slot of COVER. -/
theorem CoRes.siteStep {σ : Site k → Site k} (h : TreeOk S N T l ld b) (hR : CoRes S S' l ld b T' σ Y)
    (hYt : Y.transit = false) : SiteStep S S' l := by
  refine siteStep_of_moved h.apart hR.moved (fun i h1 h2 => ((hR.same i).1 ⟨h1, h2⟩).1) (fun i h1 h2 => ?_)
    hR.home hR.paths
  by_cases h3 : i = ld
  · rw [h3, hR.lead.1]; exact ⟨hYt, rfl, rfl, rfl⟩
  · exact hR.still i h3 h1 h2

theorem CoRes.resting {σ : Site k → Site k} (hR : CoRes S S' l ld b T' σ Y)
    (hr : Y.role = .lead) (hl : Y.lab = l) (hb : goTo S b Y.mv = b') : Resting S' ld b' := by
  intro i hi
  unfold Mate mate at hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  have hll : (S'.reg ld).lab = l := by rw [hR.lead.1]; exact hl
  have hne : i ≠ ld := by
    intro g; have := hi.1.1; rw [g, hR.lead.1] at this; exact absurd (hr.symm.trans this) (by decide)
  obtain ⟨g1, g2, g3⟩ := hR.mates i hne hi.1.1 (hi.1.2.trans hll)
  exact ⟨g3.trans hb, g1, g2⟩

/-- `LeadInv` after a slot of COVER, from the part for the new mode. -/
theorem CoRes.leadInv {j : ℕ} {σ : Site k → Site k} {r w₁ : Site k} {τ : Kids (Site k)}
    (hG : S'.G = S.G) (hR : CoRes S S' l ld b T' σ Y)
    (hT : TreeInv S l none False r τ) (hlen : τ.sites.length = Y.t) (hs : crew S l = Y.s)
    (hl : Y.lab = l) (hp : Y.probe = 0) (hc : Y.claim = 0) (hev : Y.ev = .no) (hE : EventOk N Y)
    (hw : OwnSite S l w₁) (hwp : sitePos S w₁ = some b') (hb : goTo S b Y.mv = b')
    (hmode : ModeInv S' j ld b' (σ w₁) (σ r) (kmap σ τ)) : LeadInv S' N j ld := by
  have e1 : (S'.reg ld).lab = l := by rw [hR.lead.1]; exact hl
  have e2 : (S'.reg ld).probe = 0 := by rw [hR.lead.1]; exact hp
  have e3 : (S'.reg ld).claim = 0 := by rw [hR.lead.1]; exact hc
  have e4 : (S'.reg ld).t = Y.t := by rw [hR.lead.1]; rfl
  have e5 : (S'.reg ld).s = Y.s := by rw [hR.lead.1]; rfl
  have e6 : ((S'.reg ld).ev = .meet) = False := by
    rw [hR.lead.1]; change (Y.ev = .meet) = False; rw [hev]; simp
  have e7 : EventOk N (S'.reg ld) := by rw [hR.lead.1]; exact hE
  unfold LeadInv
  dsimp only
  refine ⟨b', σ w₁, σ r, kmap σ τ, ?_, ?_, ?_, ?_, ?_, ?_, e7, ?_⟩
  · rw [e1]; exact (hR.moved.own w₁ hw).1
  · exact (hR.moved.own w₁ hw).2.2.trans hwp
  · rw [ite_eq_right (by rw [e2, e3]; decide)]
    exact hR.lead.2.trans hb
  · rw [ite_eq_right (by rw [e3]; simp), e1, e6]
    exact treeInv_moved hG hR.moved (fun g => g.elim) hT
  · rw [ite_eq_right (by rw [e3]; simp), e4, sites_kmap, List.length_map, hlen]; rfl
  · rw [ite_eq_right (by rw [e3]; simp), e5, e1]
    exact (crew_congr hR.same).trans hs
  · unfold ModeInv at hmode
    exact hmode
end

/-! ## The tour goes on -/

section
variable {S S' : Snap n D k} {l : ℕ} {ld i m : Fin k} {b b' : Fin n} {L E : Reg} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v w' : Visit (Site k)} {r : Site k} {door : Prop} {σ : Site k → Site k}

theorem pathEnd_append (S : Snap n D k) {x y z : Fin n} {p : List ℕ} :
    ∀ {q}, pathEnd S x p = some y → pathEnd S y q = some z → pathEnd S x (p ++ q) = some z := by
  induction p generalizing x with
  | nil => intro q h1 h2; cases h1; exact h2
  | cons a p ih =>
    intro q h1 h2
    rw [List.cons_append]
    unfold pathEnd at h1 ⊢
    cases h3 : S.hop x a with
    | none => rw [h3] at h1; cases h1
    | some u => rw [h3] at h1; exact ih h1 h2

theorem pathEnd_one {x y : Fin n} {p : ℕ} (h : S.hop x p = some y) : pathEnd S x [p] = some y := by
  unfold pathEnd; rw [h]; rfl

theorem nextQ_eq (h : AtVisit S L v) : nextQ L (siteRec S v.site) = nxt S v := by
  obtain ⟨-, q2, q3⟩ := h
  unfold nextQ
  unfold nxt at q3 ⊢
  cases hca : v.came with
  | none => rw [q2, hca]; rfl
  | some x => rw [q2, hca, ite_eq_right (by simp), q3 (by rw [hca]; simp), hca]

theorem coEmit_eq (h : AtVisit S L v) : coEmit L (siteRec S v.site) = emits S v := by
  unfold coEmit emits
  rw [nextQ_eq h, h.1, h.2.1]

theorem outs_eq (h : outs { E with plen := 3 } = outs { L with plen := 3 }) (hp : E.plen = L.plen) :
    outs E = outs L := by
  have e : ∀ A : Reg, outs A = (outs { A with plen := 3 }).take A.plen := fun _ => rfl
  rw [e E, e L, h, hp]

theorem backs_eq (h : backs { E with plen := 3 } = backs { L with plen := 3 }) (hp : E.plen = L.plen) :
    backs E = backs L := by
  have e : ∀ A : Reg, backs A = (backs { A with plen := 3 }).take A.plen := fun _ => rfl
  rw [e E, e L, h, hp]

/-- The next entry of the tour, with the port that leads to it. -/
theorem next_port (h : NextV S v w') (hb : sitePos S v.site = some b) :
    ∃ p b', S.hop b p = some b' ∧ sitePos S w'.site = some b' ∧
      ((nxt S v = some p ∧ w'.came = none ∧ w'.dep = v.dep + 1) ∨
        (nxt S v = none ∧ (siteRec S v.site).par = some p ∧ v.dep = w'.dep + 1 ∧ w'.came = some v.site)) := by
  rcases h with ⟨p, x, u, g1, g2, g3, g4, g5, g6⟩ | ⟨g1, g2, g3, p, u, v', g4, g5, g6, g7⟩
  · rw [hb] at g4; cases g4
    exact ⟨p, u, g5, g6, Or.inl ⟨g1, g2, g3⟩⟩
  · rw [hb] at g5; cases g5
    exact ⟨p, v', g7, g6, Or.inr ⟨g1, g4, g2, g3⟩⟩

/-- The invariant of the tour goes to the next snapshot. -/
theorem going_moved (hG : S'.G = S.G) (hM : Moved S S' l σ) (hT : TreeInv S l none door r τ)
    (ht : τ.tour = pre ++ v :: post) (h : Going S L b τ pre v)
    (hP : Paired (kmap σ τ) ((ems S pre).map σ)) :
    Going S' L b (kmap σ τ) (pre.map (vmap σ)) (vmap σ v) := by
  have own : ∀ z ∈ τ.tour, OwnSite S l z.site ∧ ∀ c, z.came = some c → OwnSite S l c :=
    fun z hz => tour_own hT hz
  have hpre : ∀ z ∈ pre, z ∈ τ.tour := fun z hz => by rw [ht]; exact List.mem_append_left _ hz
  have hv : v ∈ τ.tour := by rw [ht]; simp
  have e := ems_vmap hM pre fun z hz => own z (hpre z hz)
  refine ⟨h.wait, atVisit_vmap hM (own v hv).1 (own v hv).2 h.at', by rw [e]; exact hP,
    by rw [e, List.length_map]; exact h.odd, fun g => ?_⟩
  obtain ⟨pre', u, mid, x, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.way g
  have hu := own u (hpre u (by rw [g1]; simp))
  refine ⟨pre'.map (vmap σ), vmap σ u, mid.map (vmap σ), x, by rw [g1]; simp, ?_, ?_, by simpa using g4, g5, ?_, ?_, ?_⟩
  · rw [emits_vmap hM hu.1 hu.2]; exact g2
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    have hz2 := own z' (hpre z' (by rw [g1]; simp [hz']))
    rw [emits_vmap hM hz2.1 hz2.2]; exact g3 z' hz'
  · exact (hM.own _ hu.1).2.2.trans g6
  · rw [pathEnd_congr hG]; exact g7
  · rw [pathEnd_congr hG]; exact g8

/-- **L1 for the way**: the way of a waiting site that is not paired yet has at most two links. -/
theorem way_short (hT : TreeInv S l none door r τ) (ht : τ.tour = pre ++ v :: post)
    (h : WayTo S L b pre) (he : emits S v = false) : L.plen ≤ 2 := by
  obtain ⟨pre', u, mid, x, g1, g2, g3, g4, g5, -⟩ := h
  by_contra hc
  obtain ⟨a, h1, h2, -⟩ := tour_steps hT
  match mid, g3, g4, g1 with
  | [], _, g4, _ => simp at g4; omega
  | [_], _, g4, _ => simp at g4; omega
  | [z₁, z₂], g3, _, g1 =>
    have e : ⟨r, 0, none⟩ :: Kids.walk r 0 a = (pre' ++ [u]) ++ z₁ :: (z₂ :: v :: post) := by
      rw [← h1, ht, g1]; simp
    obtain ⟨h5, -⟩ := steps_mid e h2
    have := emits_three h5.1 h5.2.1 (g3 z₁ (by simp)) (g3 z₂ (by simp))
    rw [he] at this; cases this
  | _ :: _ :: _ :: _, _, g4, _ => simp at g4; omega

/-- One more link of the way. -/
theorem way_next (h : WayTo S L b pre) (he : emits S v = false) {p : ℕ} (hs : L.plen ≤ 2)
    (h1 : E.plen = L.plen + 1) (h2 : outs E = outs L ++ [p]) (h3 : backs E = backs L ++ [revN (S.G.rev b) p])
    (hp : S.hop b p = some b') : WayTo S E b' (pre ++ [v]) := by
  obtain ⟨pre', u, mid, x, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  refine ⟨pre', u, mid ++ [v], x, by rw [g1]; simp, g2, ?_, by rw [h1, g4]; simp, by omega, g6, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact g3 z hz
    · rw [List.mem_singleton.1 hz]; exact he
  · rw [h2]; exact pathEnd_append S g7 (pathEnd_one hp)
  · rw [h3, List.reverse_append]
    exact pathEnd_append S (pathEnd_one (hop_rev hp)) g8

/-- The first link of the way. -/
theorem way_new (hv : sitePos S v.site = some b) (he : emits S v = true) {p : ℕ}
    (h1 : E.plen = 1) (h2 : outs E = [p]) (h3 : backs E = [revN (S.G.rev b) p])
    (hp : S.hop b p = some b') : WayTo S E b' (pre ++ [v]) :=
  ⟨pre, v, [], b, rfl, he, fun z hz => (by cases hz), by simpa using h1, by omega, hv,
    by rw [h2]; exact pathEnd_one hp, by rw [h3]; exact pathEnd_one (hop_rev hp)⟩

theorem ems_length_one (v : Visit (Site k)) : (ems S [v]).length = if emits S v then 1 else 0 := by
  rw [ems_cons]; split <;> simp [ems]

/-- A site that finds no partner yet forms no pair. -/
theorem paired_go (h : Paired τ (ems S pre))
    (hne : ¬ (emits S v = true ∧ (ems S pre).length % 2 = 1)) : Paired τ (ems S (pre ++ [v])) := by
  have e : pairs (ems S (pre ++ [v])) = pairs (ems S pre) := by
    rw [ems_append]
    by_cases he : emits S v = true
    · have g : (ems S pre).length % 2 = 0 := by
        have : ¬ (ems S pre).length % 2 = 1 := fun g => hne ⟨he, g⟩
        omega
      rw [pairs_append _ _ g, ems_cons]
      simp [he, ems, pairs]
    · rw [ems_cons]; simp [he, ems]
  exact ⟨by rw [e]; exact h.prs, by rw [e]; exact h.cov⟩

/-! ## A new pair -/

theorem countP_new {α : Type} [DecidableEq α] (p : α → Bool) (a : α) (hp : p a = false) :
    ∀ q : List α, q.Nodup → a ∈ q → q.countP (fun x => p x || decide (x = a)) = q.countP p + 1
  | [], _, h => by cases h
  | x :: q, hn, h => by
    rw [List.nodup_cons] at hn
    by_cases hx : x = a
    · subst hx
      have : q.countP (fun y => p y || decide (y = x)) = q.countP p := by
        refine List.countP_congr fun y hy => ?_
        have : y ≠ x := fun g => hn.1 (g ▸ hy)
        simp [this]
      rw [List.countP_cons, List.countP_cons, this]; simp [hp]
    · have h' : a ∈ q := by
        rcases List.mem_cons.1 h with g | g
        · exact absurd g.symm hx
        · exact g
      rw [List.countP_cons, List.countP_cons, countP_new p a hp q hn.2 h']
      simp only [hx, decide_false, Bool.or_false]; omega

theorem covered_join (hn : τ.sites.Nodup) (hm : (m, false) ∈ τ.sites) :
    covered (kmap (join i m) τ) = covered τ + 1 := by
  unfold covered
  rw [sites_kmap, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map,
    ← countP_new (fun x : Site k => x.2) (m, false) rfl _ hn hm]
  refine List.countP_congr fun x _ => ?_
  unfold join
  dsimp only [Function.comp]
  by_cases h : x = (m, false)
  · simp [h]
  · simp [h]

/-- The two sites of a new pair: both are the only homes of their robots. -/
theorem pair_sites (hT : TreeInv S l none door r τ) (ht : τ.tour = pre ++ v :: post)
    (hP : Paired τ (ems S pre)) (hodd : (ems S pre).length % 2 = 1) (he : emits S v = true)
    (hw : WayTo S L b pre) :
    ∃ i m u, v.site = (i, false) ∧ i ≠ m ∧ (S.role i = .stl ∧ (S.reg i).lab = l ∧ (S.reg i).two = false) ∧
      (S.role m = .stl ∧ (S.reg m).lab = l ∧ (S.reg m).two = false ∧ S.pos m = u) ∧
      1 ≤ L.plen ∧ L.plen ≤ 3 ∧ pathEnd S u (outs L) = some b ∧ pathEnd S b (backs L).reverse = some u ∧
      Paired (kmap (join i m) τ) ((ems S (pre ++ [v])).map (join i m)) := by
  obtain ⟨pre', u₀, mid, x, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hw
  have hmid : ems S mid = [] := by
    unfold ems
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro z hz; rw [g3 z hz]; decide
  have e1 : ems S pre = ems S pre' ++ [u₀.site] := by
    rw [g1, ems_append, ems_cons, hmid, ite_eq_left g2]; simp
  have hev : (ems S pre').length % 2 = 0 := by rw [e1] at hodd; simp at hodd; omega
  have e2 : pairs (ems S pre) = pairs (ems S pre') := by
    rw [e1, pairs_append _ _ hev]; simp [pairs]
  have e3 : ems S τ.tour = ems S pre' ++ u₀.site :: v.site :: ems S post := by
    rw [ht, ems_append, e1, ems_cons, ite_eq_left he]; simp
  have hperm := ems_tour hT
  have hnd : (ems S pre' ++ u₀.site :: v.site :: ems S post).Nodup := by
    rw [← e3]; exact hperm.nodup_iff.2 hT.nodup
  have hsub : ∀ y ∈ ems S pre' ++ u₀.site :: v.site :: ems S post, y ∈ τ.sites := by
    intro y hy; rw [← e3] at hy; exact hperm.mem_iff.1 hy
  rw [List.nodup_append] at hnd
  obtain ⟨n1, n2, n3⟩ := hnd
  have hu : u₀.site ∈ τ.sites := hsub _ (by simp)
  have hvs : v.site ∈ τ.sites := hsub _ (by simp)
  have hu' : u₀.site ∉ ems S pre' := fun g => n3 _ g _ (by simp) rfl
  have hv' : v.site ∉ ems S pre' := fun g => n3 _ g _ (by simp) rfl
  have huv : u₀.site ≠ v.site := by
    intro g; rw [List.nodup_cons] at n2; exact n2.1 (by rw [g]; simp)
  have hsE : ∀ y ∈ ems S pre', y ∈ τ.sites := fun y hy => hsub y (List.mem_append_left _ hy)
  obtain ⟨a1, a2⟩ := hP.single e2 n1 hsE hu hu'
  obtain ⟨b1, b2⟩ := hP.single e2 n1 hsE hvs hv'
  rcases hum : u₀.site with ⟨m, cm⟩
  rcases hiv : v.site with ⟨i, ci⟩
  rw [hum] at a1 a2 hu hu' huv g6
  rw [hiv] at b1 b2 hvs hv' huv
  dsimp only at a1 a2 b1 b2
  subst a1; subst b1
  have hone : ∀ q, (q, false) ∈ τ.sites → (q, true) ∉ τ.sites →
      S.role q = .stl ∧ (S.reg q).lab = l ∧ (S.reg q).two = false := by
    intro q q1 q2
    have q3 := (hT.all _).1 q1
    refine ⟨q3.1.1, q3.2, ?_⟩
    by_contra q4
    exact q2 ((hT.all _).2 ⟨⟨q3.1.1, fun _ => by simpa using q4⟩, q3.2⟩)
  have him : i ≠ m := fun g => huv (by rw [g])
  obtain ⟨o1, o2, o3⟩ := hone m hu a2
  refine ⟨i, m, x, rfl, him, hone i hvs b2, ⟨o1, o2, o3, ?_⟩, by omega, g5, g7, g8, ?_⟩
  · have : sitePos S (m, false) = some (S.pos m) := rfl
    rw [this] at g6; exact Option.some.inj g6
  · have e4 : ems S (pre ++ [v]) = ems S pre' ++ [(m, false), (i, false)] := by
      rw [ems_append, e1, ems_cons, ite_eq_left he, hum, hiv]; simp [ems]
    have e5 : pairs ((ems S (pre ++ [v])).map (join i m)) =
        pairs (ems S pre') ++ [((i, true), (i, false))] := by
      rw [e4, List.map_append, pairs_append _ _ (by simpa using hev)]
      congr 1
      · congr 1
        rw [List.map_congr_left (g := id), List.map_id]
        intro y hy
        unfold join; rw [ite_eq_right]; rfl
        rintro rfl; exact hu' hy
      · simp [pairs, join, him]
    refine ⟨?_, ?_⟩
    · rw [e5]
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hP.prs y (e2 ▸ hy)
      · rw [List.mem_singleton.1 hy]; exact ⟨rfl, rfl⟩
    · rw [e5, covered_join hT.nodup hu, hP.cov, e2, List.length_append]; rfl
end

/-! ## The step of a tree in the mode COVER -/

/-- **`LeadInv` for a leader in the mode COVER**, or at the beginning of the first slot, with an upper
bound `c` for the slots that remain before the last one. -/
def LeadCov (S : Snap n D k) (N : ℕ) (ld : Fin k) (c : ℕ) : Prop :=
  ∃ b w r τ, OwnSite S (S.reg ld).lab w ∧ sitePos S w = some b ∧ S.pos ld = b ∧
    TreeInv S (S.reg ld).lab none False r τ ∧ τ.sites.length = (S.reg ld).t ∧
    crew S (S.reg ld).lab = (S.reg ld).s ∧ EventOk N (S.reg ld) ∧ (S.reg ld).ev = .no ∧
    (S.reg ld).probe = 0 ∧ (S.reg ld).claim = 0 ∧ Resting S ld b ∧ CovDat S (coStart (S.reg ld)) b w τ c

section
variable {S S' : Snap n D k} {l N T T' j c : ℕ} {ld : Fin k} {b : Fin n} {Y : Reg} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)} {r : Site k}

theorem LeadCov.inv (h : LeadCov S N ld c) (hm : (S.reg ld).mode = .cover) : LeadInv S N j ld := by
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rw [coStart_cover hm] at h12
  have e6 : ((S.reg ld).ev = .meet) = False := by rw [h8]; simp
  unfold LeadInv
  dsimp only
  refine ⟨b, w, r, τ, h1, h2, ?_, ?_, ?_, ?_, h7, ?_⟩
  · rw [ite_eq_right (by rw [h9, h10]; decide)]; exact h3
  · rw [ite_eq_right (by rw [h10]; simp), e6]; exact h4
  · rw [ite_eq_right (by rw [h10]; simp)]; exact h5
  · rw [ite_eq_right (by rw [h10]; simp)]; exact h6
  · rw [hm]; exact inv_of_covDat h12 h11 h9 h10 h8

/-- **The invariant of a leader before a slot of COVER**, also before the first slot of the phase. -/
theorem leadCov_of_inv (h : LeadInv S N j ld)
    (hw : (S.reg ld).mode = .cover → (S.reg ld).wait = true → (S.reg ld).pend = false)
    (hm : (S.reg ld).mode = .cover ∨ ((S.reg ld).mode = .idle ∧ j = 0)) : ∃ c, LeadCov S N ld c := by
  have h0 : (S.reg ld).probe = 0 ∧ (S.reg ld).claim = 0 := by
    unfold LeadInv at h
    dsimp only at h
    obtain ⟨b, w, r, τ, -, -, -, -, -, -, -, h8⟩ := h
    rcases hm with hm | ⟨hm, -⟩ <;> rw [hm] at h8
    · exact ⟨h8.2.1, h8.2.2.1⟩
    · exact ⟨h8.2.2.2.2.1, h8.2.2.2.2.2.1⟩
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data h h0.1 h0.2
  unfold ModeInv at h8
  rcases hm with hm | ⟨hm, hj⟩
  · rw [hm] at h8
    obtain ⟨c, hc⟩ := covDat_of_inv h8 (hw hm)
    have hev : (S.reg ld).ev = .no := h8.2.2.2.1
    have e6 : ((S.reg ld).ev = .meet) = False := by rw [hev]; simp
    rw [e6] at h4
    exact ⟨c, b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, hev, h0.1, h0.2, h8.1, by rw [coStart_cover hm]; exact hc⟩
  · rw [hm] at h8
    obtain ⟨m1, m2, m3, m4, -, -, m5⟩ := h8
    have hev : (S.reg ld).ev = .no := by
      rcases m5 with g | g
      · exact g.2
      · omega
    have e6 : ((S.reg ld).ev = .meet) = False := by rw [hev]; simp
    rw [e6] at h4
    obtain ⟨a, ha, -⟩ := h4.shape
    refine ⟨_, b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, hev, h0.1, h0.2, m2, [], ⟨r, 0, none⟩, Kids.walk r 0 a,
      by rw [ha]; rfl, m1.symm, Or.inl ⟨⟨?_, ⟨?_, ?_, fun g => absurd rfl g⟩, ⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩⟩
    · unfold coStart; rw [ite_eq_left hm]; rfl
    · unfold coStart; rw [ite_eq_left hm]
    · unfold coStart; rw [ite_eq_left hm]; rfl
    · intro x hx; simp [ems, pairs] at hx
    · rw [m3]; simp [ems, pairs]
    · unfold coStart; rw [ite_eq_left hm]; simp [ems]
    · unfold coStart; rw [ite_eq_left hm]; intro g; cases g

/-- **The tour goes on, or EXPAND begins**: `Y` is the register of the leader before its move. -/
theorem go_on (hG : S'.G = S.G) (hR : CoRes S S' l ld b T' id Y)
    (hYr : Y.role = .lead) (hYl : Y.lab = l) (hYp : Y.probe = 0) (hYc : Y.claim = 0) (hYe : Y.ev = .no)
    (hT : TreeInv S l none False r τ) (hlen : τ.sites.length = Y.t) (hs : crew S l = Y.s) (hE : EventOk N Y)
    (ht : τ.tour = pre ++ v :: post) (hv : sitePos S v.site = some b)
    (hP : Paired τ (ems S (pre ++ [v])))
    (hodd : (endLead Y).mode = .cover → ((endLead Y).pend = true ↔ (ems S (pre ++ [v])).length % 2 = 1))
    (hcase : ((endLead Y).mode = .cover ∧ (endLead Y).wait = false ∧
        ((∃ p, nxt S v = some p ∧ Y.mv = some p ∧ (endLead Y).dep = v.dep + 1 ∧ (endLead Y).down = true) ∨
          (nxt S v = none ∧ v.dep ≠ 0 ∧ Y.mv = (siteRec S v.site).par ∧
            (Y.mv ≠ none → (endLead Y).dep = v.dep - 1) ∧ (endLead Y).down = false ∧
            (endLead Y).nx = (siteRec S v.site).sib))) ∨
      (nxt S v = none ∧ v.dep = 0 ∧ Y.mv = none ∧ (endLead Y).mode = .expand ∧ (endLead Y).dep = 0 ∧
        (endLead Y).down = true ∧ (endLead Y).scan = 0 ∧ (endLead Y).added = 0 ∧ (endLead Y).quota = (Y.t + 3) / 4))
    (hway : (endLead Y).pend = true → ∀ p b', Y.mv = some p → S.hop b p = some b' →
      WayTo S (endLead Y) b' (pre ++ [v])) :
    LeadInv S' N j ld ∧
      (((S'.reg ld).mode = .cover ∧ ∃ w' post', post = w' :: post' ∧
          LeadCov S' N ld (post'.length + ((ems S post).length + if (endLead Y).pend then 1 else 0) / 2)) ∨
        ExpandAt S' N ld Y.t) := by
  have hvt : v ∈ τ.tour := by rw [ht]; simp
  have e1 : (S'.reg ld).lab = l := by rw [hR.lead.1]; exact hYl
  have hnx := tour_next hT ht
  have hT' := treeInv_moved hG hR.moved (fun g => g.elim) hT
  rcases hcase with ⟨c1, c2, hc⟩ | ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  · -- one more step
    obtain ⟨w', post', hpost, hN⟩ : ∃ w' post', post = w' :: post' ∧ NextV S v w' := by
      rcases hnx with ⟨-, g1, g2⟩ | g
      · exfalso
        rcases hc with ⟨p, g, -⟩ | ⟨-, g, -⟩
        · rw [g1] at g; cases g
        · exact g g2
      · exact g
    obtain ⟨p, b', q1, q2, q3⟩ := next_port hN hv
    have hmv : Y.mv = some p := by
      rcases q3 with ⟨g1, -⟩ | ⟨g1, g2, -⟩
      · rcases hc with ⟨p', g, g', -⟩ | ⟨g, -⟩
        · rw [g1] at g; cases g; exact g'
        · rw [g1] at g; cases g
      · rcases hc with ⟨p', g, -⟩ | ⟨-, -, g, -⟩
        · rw [g1] at g; cases g
        · exact g.trans g2
    have hgo : goTo S b Y.mv = b' := by rw [hmv]; exact goTo_hop q1
    have hat : AtVisit S (endLead Y) w' := by
      rcases q3 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩
      · rcases hc with ⟨p', -, -, d1, d2⟩ | ⟨g, -⟩
        · exact ⟨d1.trans g3.symm, by rw [g2]; exact d2, fun g => absurd g2 g⟩
        · rw [g1] at g; cases g
      · rcases hc with ⟨p', g, -⟩ | ⟨-, -, -, d1, d2, d3⟩
        · rw [g1] at g; cases g
        · refine ⟨(d1 (by rw [hmv]; simp)).trans (by omega), by rw [g4]; exact d2, fun _ => ?_⟩
          unfold nxt; rw [g4]; exact d3
    have ht' : τ.tour = (pre ++ [v]) ++ w' :: post' := by rw [ht, hpost]; simp
    have hgoing : Going S (endLead Y) b' τ (pre ++ [v]) w' :=
      ⟨c2, hat, hP, hodd c1, fun g => hway g p b' hmv q1⟩
    have hgm := going_moved hG hR.moved hT ht' hgoing (by rw [kmap_id, List.map_id]; exact hP)
    have hw't : w' ∈ τ.tour := by rw [ht']; simp
    have ow := (tour_own hT hw't).1
    have hmode : (S'.reg ld).mode = .cover := by rw [hR.lead.1]; exact c1
    have hems : (ems S' ((w' :: post').map (vmap id))).length = (ems S post).length := by
      rw [ems_vmap hR.moved (w' :: post') fun z hz => tour_own hT (by rw [ht']; exact List.mem_append_right _ hz),
        List.length_map, hpost]
    have hcov : LeadCov S' N ld (post'.length + ((ems S post).length + if (endLead Y).pend then 1 else 0) / 2) := by
      refine ⟨b', id w'.site, id r, kmap id τ, by rw [e1]; exact (hR.moved.own _ ow).1,
        (hR.moved.own _ ow).2.2.trans q2, hR.lead.2.trans hgo, by rw [e1]; exact hT', ?_, ?_, ?_, ?_, ?_, ?_,
        hR.resting hYr hYl hgo, (pre ++ [v]).map (vmap id), vmap id w', post'.map (vmap id), ?_, rfl, Or.inl ⟨?_, ?_⟩⟩
      · rw [sites_kmap, List.length_map, hlen, hR.lead.1]; rfl
      · rw [e1, crew_congr hR.same, hs, hR.lead.1]; rfl
      · rw [hR.lead.1]; exact hE
      · rw [hR.lead.1]; exact hYe
      · rw [hR.lead.1]; exact hYp
      · rw [hR.lead.1]; exact hYc
      · rw [tour_kmap, ht']; simp
      · rw [coStart_cover hmode, hR.lead.1]
        exact ⟨hgm.wait, hgm.at', hgm.paired, hgm.odd, hgm.way⟩
      · rw [coStart_cover hmode, hR.lead.1, List.length_map, ← List.map_cons, hems]
    exact ⟨hcov.inv hmode, Or.inl ⟨hmode, w', post', hpost, hcov⟩⟩
  · -- the end of the tour
    have hpost : post = [] := by
      rcases hnx with ⟨g, -⟩ | ⟨w', post', -, g⟩
      · exact g
      · exfalso
        rcases g with ⟨p, x, u, g, -⟩ | ⟨-, g, -⟩
        · rw [c1] at g; cases g
        · omega
    have hgo : goTo S b Y.mv = b := by rw [c3]; rfl
    have hvr : v.site = r := tour_root hT hvt c2
    have ow := (tour_own hT hvt).1
    have hlenE : (ems S (pre ++ [v])).length = Y.t := by
      rw [← hlen, ← (ems_tour hT).length_eq, ht, hpost]
    have hcovd : covered τ = Y.t / 2 := by rw [hP.cov, pairs_length, hlenE]
    obtain ⟨a, ha, -⟩ := hT.shape
    have hpos : 0 < Y.t := by rw [← hlen, ha]; simp [Kids.sites]
    have hmode : (S'.reg ld).mode = .expand := by rw [hR.lead.1]; exact c4
    refine ⟨hR.leadInv (w₁ := v.site) hG hT hlen hs hYl hYp hYc hYe hE ow hv hgo ?_, Or.inr ?_⟩
    · unfold ModeInv
      rw [hmode, kmap_id]
      dsimp only
      unfold ExpandInv
      rw [hR.lead.1]
      refine ⟨hYe, ?_, ?_, ?_, ⟨[], ⟨id r, 0, none⟩, Kids.walk (id r) 0 a, by rw [ha]; rfl, hvr.symm,
        ⟨c5, c6, fun g => absurd rfl g⟩, fun z hz => (by cases hz), fun g => absurd rfl g⟩,
        Or.inl ⟨hYp, hYc, c7, hR.resting hYr hYl hgo⟩⟩
      · change covered τ = (Y.t - (endLead Y).added) / 2
        rw [c8]; exact hcovd
      · change (endLead Y).quota = (Y.t - (endLead Y).added + 3) / 4
        rw [c8, c9]; rfl
      · change (endLead Y).added < (endLead Y).quota
        rw [c8, c9]; omega
    · have hE' : Y.t < Y.s ∧ Y.s < 2 * N := by unfold EventOk at hE; rw [hYe] at hE; exact hE
      refine ⟨by unfold Snap.role; rw [hR.lead.1]; exact hYr, by rw [hR.lead.1]; rfl, hpos,
        by rw [hR.lead.1]; exact hE'.1, by rw [hR.lead.1]; exact hE'.2, ?_⟩
      rw [hR.lead.1]
      exact ⟨c4, c5, c6, hYp, c7, hYc, c8, c9⟩
end

section
variable {sn : ℕ → Snap n D k} {N T₀ j c : ℕ} {ld : Fin k}

/-- What a slot of COVER gives for the tree of `ld`. -/
structure CoverStep (S S' : Snap n D k) (N j : ℕ) (ld : Fin k) (c : ℕ) : Prop where
  sites : SiteStep S S' (S.reg ld).lab
  role : S'.role ld = .lead
  ok : (S'.reg ld).ok = 0
  t : (S'.reg ld).t = (S.reg ld).t
  lead : LeadInv S' N j ld
  next : ((S'.reg ld).mode = .cover ∧ ∃ c' < c, LeadCov S' N ld c') ∨ ExpandAt S' N ld (S.reg ld).t

/-- **The slot step of the mode COVER, and the first slot of the phase.** -/
theorem cover_slot (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld ((sn 0).pos ld))
    (hr : CoReady ((sn 0).reg ld) N T₀) (hok : ((sn 0).reg ld).ok = 0) (hI : LeadCov (sn 0) N ld c) :
    CoverStep (sn 0) (sn 8) N j ld c := by
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, pre, v, post, t1, t2, hD⟩ := hI
  rw [h3] at h
  have hG := hsn.graph 8 le_rfl
  have hL : ∀ i, (sn 8).role i = .lead → (sn 0).role i = .lead := fun i => (slot_hist hsn 8 le_rfl i).2.1
  obtain ⟨hN, hTT, htr, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14⟩ := coStart_spec _ hr.mode'
  have hcar := hr.carry
  have hv : sitePos (sn 0) v.site = some b := by rw [t2]; exact h2
  have hvt : v ∈ τ.tour := by rw [t1]; simp
  subst t2
  -- the register that the leader has in the tour
  have hZev : (coStart ((sn 0).reg ld)).ev = .no := by
    unfold coStart; split
    · rfl
    · exact h8
  rcases hD with ⟨hD, hc⟩ | ⟨hD, hc⟩
  · have hq := nextQ_eq hD.at'
    have hem := coEmit_eq hD.at'
    by_cases hne : emits (sn 0) v = true ∧ (coStart ((sn 0).reg ld)).pend = true
    · -- a pair is formed
      obtain ⟨he, hpe⟩ := hne
      have hm : ((sn 0).reg ld).mode = .cover := by
        rcases hr.mode' with g | g
        · exact g
        · unfold coStart at hpe; rw [ite_eq_left g] at hpe; cases hpe
      have hm0 := hr.mode
      rw [coStart_cover hm] at *
      obtain ⟨i, m, u, hvi, him, ⟨i1, i2, i3⟩, ⟨m1, m2, m3, m4⟩, p1, p2, p3, p4, hP⟩ :=
        pair_sites h4 t1 hD.paired (hD.odd.1 hpe) he (hD.way hpe)
      have hps := pairRes_spec ((sn 0).reg ld) (siteRec (sn 0) v.site) hm hmv
      dsimp only at hps
      obtain ⟨⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12⟩, y13, y14, y15, y16, y17, y18, y19, y20,
        y21, y22, y23, y24, y25, y26, y27⟩ := hps
      have hrd0 : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
          ({ pairRes ((sn 0).reg ld) (siteRec (sn 0) v.site) with T := T₀ }, none) := by
        intro co hco deg rv
        have hlo := hsn.lo
        have hhi := hsn.hi
        rw [hvi] at h1 h2 hem ⊢
        obtain ⟨a, g1, -, g3⟩ := read0 h h1 h2 rfl hgot hgot hco T₀
        rw [leader_co (Y := { (sn 0).reg ld with T := T₀ }) (T := T₀) hN rfl (by omega) (by omega)
          h9 h10 (Or.inl hm), coStart_cover (Y := { (sn 0).reg ld with T := T₀ }) hm]
        rw [← g3] at hem ⊢
        rw [cover_pair (Y := { (sn 0).reg ld with T := T₀ }) hD.wait g1 (hem.trans he) hpe, pairRes_T]
      generalize pairRes ((sn 0).reg ld) (siteRec (sn 0) v.site) = Y at *
      have hout : outs Y = (backs ((sn 0).reg ld)).reverse := by
        unfold outs backs
        obtain g | g | g : ((sn 0).reg ld).plen = 1 ∨ ((sn 0).reg ld).plen = 2 ∨ ((sn 0).reg ld).plen = 3 := by omega
        all_goals rw [y20, y21, y22, y23, g]; simp [backAt]
      have hback : backs Y = outs ((sn 0).reg ld) := by
        unfold outs backs; rw [y20, y24, y25, y26]
      have hib : (sn 0).pos i = b := by
        rw [hvi] at h2; exact Option.some.inj h2
      have hOk : PairOk (sn 0) N T₀ ((sn 0).reg ld).lab ld i m b u Y := by
        refine ⟨h, ⟨i1, i2, i3, hib⟩, ⟨m1, m2, m3, m4⟩, him,
          ⟨y1.trans h.lead, y2.trans hcar, y3.trans h9, y4.trans h10, y13, Or.inl y15⟩, y15, y14, y18, y17,
          y7.trans hN, y5, y6, by omega, by rw [hout]; exact p4, by rw [hback]; exact p3⟩
      have hst := lead_step (r := 0) hsn (by omega) h.st h.cast h.lead (Or.inl hcmd) y5 y6 hrd0
      have hR := coRes_pair hG hOk (pair_rounds hsn hOk (pair_first hOk hst) 7 le_rfl)
      have hgo : goTo (sn 0) b Y.mv = b := by rw [y18]; rfl
      have hmode : ((sn 8).reg ld).mode = .cover := by rw [hR.lead.1]; exact y15
      have hlab : ((sn 8).reg ld).lab = ((sn 0).reg ld).lab := by rw [hR.lead.1]; exact y5
      have own : ∀ z ∈ τ.tour, OwnSite (sn 0) ((sn 0).reg ld).lab z.site ∧
          ∀ c, z.came = some c → OwnSite (sn 0) ((sn 0).reg ld).lab c := fun z hz => tour_own h4 hz
      have epre := ems_vmap hR.moved (pre ++ [v]) fun z hz => own z (by
        rw [t1]; simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hz ⊢; tauto)
      have epost := ems_vmap hR.moved post fun z hz => own z (by rw [t1]; simp [hz])
      have hvo := own v hvt
      have hrecw := (hR.moved.own _ hvo.1).2.1
      have hnx := nxt_vmap hR.moved hvo.1 hvo.2
      have hE8 : EventOk N ((sn 8).reg ld) := by
        rw [hR.lead.1]; unfold EventOk at h7 ⊢
        change match Y.ev with | .full => Y.t = Y.s | .big => Y.t < Y.s ∧ 2 * N ≤ Y.s | _ => Y.t < Y.s ∧ Y.s < 2 * N
        rw [y10, y8, y9]; exact h7
      have hcov : LeadCov (sn 8) N ld (post.length + (ems (sn 0) post).length / 2) := by
        refine ⟨b, join i m v.site, join i m r, kmap (join i m) τ, by rw [hlab]; exact (hR.moved.own _ hvo.1).1,
          (hR.moved.own _ hvo.1).2.2.trans hv, hR.lead.2.trans hgo,
          by rw [hlab]; exact treeInv_moved hG hR.moved (fun g => g.elim) h4, ?_, ?_, hE8, ?_, ?_, ?_,
          hR.resting (y1.trans h.lead) y5 hgo, pre.map (vmap (join i m)), vmap (join i m) v,
          post.map (vmap (join i m)), ?_, rfl, Or.inr ⟨?_, ?_⟩⟩
        · rw [sites_kmap, List.length_map, h5, hR.lead.1]; exact y9.symm
        · rw [hlab, crew_congr hR.same, h6, hR.lead.1]; exact y8.symm
        · rw [hR.lead.1]; exact y10.trans h8
        · rw [hR.lead.1]; exact y3.trans h9
        · rw [hR.lead.1]; exact y4.trans h10
        · rw [tour_kmap, t1]; simp
        · rw [coStart_cover hmode, hR.lead.1]
          have e : pre.map (vmap (join i m)) ++ [vmap (join i m) v] = (pre ++ [v]).map (vmap (join i m)) := by simp
          refine ⟨y16, y17, y19.trans hD.at'.1, by rw [e, epre]; exact hP, ?_, ?_, ?_⟩
          · rw [e, epre, List.length_map, ems_append, List.length_append, ems_length_one, ite_eq_left he]
            have := hD.odd.1 hpe; omega
          · rw [emits_vmap hR.moved hvo.1 hvo.2]; exact he
          · rw [hnx]
            change (Y.lk = 1 ∧ Y.ln ≠ none ∧ Y.ln = _) ∨ (Y.lk = 2 ∧ _ ∧ _ ∧ Y.ln = (siteRec (sn 8) (join i m v.site)).par ∧
              Y.nx = (siteRec (sn 8) (join i m v.site)).sib) ∨ (Y.lk = 0 ∧ _ ∧ _)
            rw [hrecw, ← hq]
            have hd : v.dep = ((sn 0).reg ld).dep := hD.at'.1.symm
            change _ ∨ (_ ∧ _ ∧ 0 < v.dep ∧ _) ∨ (_ ∧ _ ∧ v.dep = 0)
            rw [hd]; exact y27
        · rw [List.length_map, epost, List.length_map]
      refine ⟨hR.siteStep h (y12.trans htr), by unfold Snap.role; rw [hR.lead.1]; exact y1.trans h.lead,
        by rw [hR.lead.1]; exact y11.trans hok, by rw [hR.lead.1]; exact y9, hcov.inv hmode,
        Or.inl ⟨hmode, _, ?_, hcov⟩⟩
      rw [hc, ems_cons, ite_eq_left he, hpe]; simp; omega
    · -- no pair is formed
      have hRes := go_slot hsn h hr hD.wait h1 h2 (by rw [hem]; exact hne)
      have hR := coRes_of_res hG h hRes hL
      have hgs := goRes_spec (coStart ((sn 0).reg ld)) (siteRec (sn 0) v.site) z1 (z13.trans hmv) hD.wait
        (z3.trans h9) (z4.trans h10)
      have hps := push_spec (revN ((sn 0).G.rev b)) (goRes (coStart ((sn 0).reg ld)) (siteRec (sn 0) v.site))
      have hpm := (push_same (rv := revN ((sn 0).G.rev b))
        (Y := goRes (coStart ((sn 0).reg ld)) (siteRec (sn 0) v.site))).2
      rw [hem, hq] at hgs
      generalize goRes (coStart ((sn 0).reg ld)) (siteRec (sn 0) v.site) = X at *
      generalize coStart ((sn 0).reg ld) = Z at *
      generalize push (revN ((sn 0).G.rev b)) X = Y at *
      dsimp only at hps hgs
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, -, -, hgs⟩ := hgs
      obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := hps
      have hYt : Y.t = ((sn 0).reg ld).t := b9.trans (a9.trans z9)
      have hYs : Y.s = ((sn 0).reg ld).s := b8.trans (a8.trans z8)
      have hYe : Y.ev = .no := b10.trans (a10.trans hZev)
      have hEY : EventOk N Y := by
        unfold EventOk at h7 ⊢; rw [hYe, hYt, hYs]; rw [h8] at h7; exact h7
      have hne' : ¬ (emits (sn 0) v = true ∧ (ems (sn 0) pre).length % 2 = 1) := fun g => hne ⟨g.1, hD.odd.2 g.2⟩
      have hP := paired_go hD.paired hne'
      have hlen1 : (ems (sn 0) (pre ++ [v])).length = (ems (sn 0) pre).length + if emits (sn 0) v then 1 else 0 := by
        rw [ems_append, List.length_append, ems_length_one]
      have hodd : X.mode = .cover → ((endLead Y).pend = true ↔ (ems (sn 0) (pre ++ [v])).length % 2 = 1) := by
        intro hXm
        rcases hgs with ⟨-, -, g, -⟩ | ⟨-, -, g, -⟩
        · rw [d3, g, hlen1]
          have ho := hD.odd
          have hn := hne
          cases he : emits (sn 0) v <;> cases hpe : Z.pend <;> simp [he, hpe] at ho hn ⊢ <;> omega
        · rw [hXm] at g; cases g
      have hd : Z.dep = v.dep := hD.at'.1
      have hgo := go_on (j := j) hG hR (b1.trans (a1.trans (z2.trans h.lead))) (b5.trans (a5.trans z5))
        (b3.trans (a3.trans (z3.trans h9))) (b4.trans (a4.trans (z4.trans h10))) hYe h4 (h5.trans hYt.symm)
        (h6.trans hYs.symm) hEY t1 hv hP (fun g => hodd (d1.symm.trans g)) ?_ ?_
      · obtain ⟨g1, g2⟩ := hgo
        refine ⟨hR.siteStep h (b12.trans (a12.trans (z11.trans htr))),
          by unfold Snap.role; rw [hR.lead.1]; exact b1.trans (a1.trans (z2.trans h.lead)),
          by rw [hR.lead.1]; exact b11.trans (a11.trans (z10.trans hok)), by rw [hR.lead.1]; exact hYt, g1, ?_⟩
        rcases g2 with ⟨g2, w', post', g3, g4⟩ | g2
        · refine Or.inl ⟨g2, _, ?_, g4⟩
          have hXm : X.mode = .cover := by rw [hR.lead.1] at g2; exact d1.symm.trans g2
          rcases hgs with ⟨-, -, g, -⟩ | ⟨-, -, g, -⟩
          · rw [hc, d3, g, ems_cons, g3, List.length_cons, List.length_append]
            have hn := hne
            cases he : emits (sn 0) v <;> cases hpe : Z.pend <;> simp [he, hpe] at hn ⊢
            omega
          · rw [hXm] at g; cases g
        · right; rw [← hYt]; exact g2
      · rcases hgs with ⟨c1, c2, -, -, -, -, c7⟩ | ⟨g1, g2, e1, e2, e3, e4, e5, e6, e7⟩
        · refine Or.inl ⟨d1.trans c1, d2.trans c2, ?_⟩
          rcases c7 with ⟨p, g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4, g5, g6⟩
          · exact Or.inl ⟨p, g1, hpm.trans g2, d6.trans (g3.trans (by rw [hd])), d4.trans g4⟩
          · exact Or.inr ⟨g1, by rw [← hd]; exact g2, hpm.trans g3,
              fun g => d6.trans ((g4 (by rw [← hpm]; exact g)).trans (by rw [hd])), d4.trans g5, d5.trans g6⟩
        · exact Or.inr ⟨g1, by rw [← hd]; exact g2, hpm.trans e2, d1.trans e1, d6.trans e3, d4.trans e4,
            d9.trans e5, d10.trans e6, d11.trans (e7.trans (by rw [hYt, z9]))⟩
      · intro q p b' q1 q2
        have q1 := hpm.symm.trans q1
        have q := d3.symm.trans q
        rcases hgs with ⟨c1, c2, c3, c4, c5, c6, -⟩ | ⟨-, -, -, e2, -⟩
        · cases he : emits (sn 0) v with
          | true =>
            rw [he] at c4
            have c4 : X.plen = 0 := c4
            obtain ⟨f1, f2, f3⟩ := d12 c1 q (by omega) p q1
            refine way_new hv he (by omega) ?_ ?_ q2
            · rw [f2]; simp [outs, c4]
            · rw [f3]; simp [backs, c4]
          | false =>
            rw [he] at c4 c3
            have c4 : X.plen = Z.plen := c4
            have hw := hD.way (c3.symm.trans q)
            have hs := way_short h4 t1 hw he
            obtain ⟨f1, f2, f3⟩ := d12 c1 q (by omega) p q1
            exact way_next hw he hs (by omega) (by rw [f2, outs_eq c5 c4]) (by rw [f3, backs_eq c6 c4]) q2
        · rw [e2] at q1; cases q1
  · -- the leader makes the move that it has stored
    have hm : ((sn 0).reg ld).mode = .cover := by
      rcases hr.mode' with g | g
      · exact g
      · have := hD.wait; unfold coStart at this; rw [ite_eq_left g] at this; cases this
    have hm0 := hr.mode
    rw [coStart_cover hm] at *
    have hR := coRes_of_res hG h (leave_slot hsn h hm h9 h10 hcar hD.wait) hL
    have hgs := leaveRes_spec ((sn 0).reg ld) hm hmv h9 h10
    have hps := push_spec (revN ((sn 0).G.rev b)) (leaveRes ((sn 0).reg ld))
    have hpm := (push_same (rv := revN ((sn 0).G.rev b)) (Y := leaveRes ((sn 0).reg ld))).2
    generalize leaveRes ((sn 0).reg ld) = X at *
    generalize push (revN ((sn 0).G.rev b)) X = Y at *
    dsimp only at hps hgs
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, -, -, k1, k2, k0⟩ := hgs
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := hps
    have hYt : Y.t = ((sn 0).reg ld).t := b9.trans a9
    have hYs : Y.s = ((sn 0).reg ld).s := b8.trans a8
    have hYe : Y.ev = .no := b10.trans (a10.trans h8)
    have hEY : EventOk N Y := by
      unfold EventOk at h7 ⊢; rw [hYe, hYt, hYs]; rw [h8] at h7; exact h7
    have hd : ((sn 0).reg ld).dep = v.dep := hD.dep
    have hpd : X.mode = .cover → (endLead Y).pend = false := by
      intro g
      rcases hD.next with ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -, q'⟩
      · exact d3.trans ((k1 q).2.2.1.trans hD.pend)
      · exact d3.trans ((k2 q).2.2.1.trans hD.pend)
      · have := (k0 q (hd.trans q')).1; rw [g] at this; cases this
    have hgo := go_on (j := j) hG hR (b1.trans (a1.trans h.lead)) (b5.trans a5)
      (b3.trans (a3.trans h9)) (b4.trans (a4.trans h10)) hYe h4 (h5.trans hYt.symm)
      (h6.trans hYs.symm) hEY t1 hv hD.paired (fun g => ?_) ?_ ?_
    · obtain ⟨g1, g2⟩ := hgo
      refine ⟨hR.siteStep h (b12.trans (a12.trans htr)),
        by unfold Snap.role; rw [hR.lead.1]; exact b1.trans (a1.trans h.lead),
        by rw [hR.lead.1]; exact b11.trans (a11.trans hok), by rw [hR.lead.1]; exact hYt, g1, ?_⟩
      rcases g2 with ⟨g2, w', post', g3, g4⟩ | g2
      · refine Or.inl ⟨g2, _, ?_, g4⟩
        rw [hpd (by rw [hR.lead.1] at g2; exact d1.symm.trans g2), hc, g3, List.length_cons]; simp
      · right; rw [← hYt]; exact g2
    · rw [hpd (d1.symm.trans g)]
      have := hD.even
      exact ⟨fun q => (by cases q), fun q => by omega⟩
    · rcases hD.next with ⟨q, q1, q2⟩ | ⟨q, q1, q2, q3, q4⟩ | ⟨q, q1, q2⟩
      · obtain ⟨e1, e2, -, e4, e5, e6⟩ := k1 q
        cases hln : ((sn 0).reg ld).ln with
        | none => exact absurd hln q1
        | some p =>
          refine Or.inl ⟨d1.trans e1, d2.trans e2, Or.inl ⟨p, q2.symm.trans hln, hpm.trans (e4.trans hln), ?_, d4.trans e6⟩⟩
          exact d6.trans ((e5 (by rw [e4, hln]; simp)).trans (by rw [hd]))
      · obtain ⟨e1, e2, -, e4, e5, e6, e7⟩ := k2 q
        exact Or.inl ⟨d1.trans e1, d2.trans e2, Or.inr ⟨q1, by omega, hpm.trans (e4.trans q3),
          fun g => d6.trans ((e5 (by rw [← hpm]; exact g)).trans (by rw [hd])), d4.trans e6, d5.trans (e7.trans q4)⟩⟩
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := k0 q (hd.trans q2)
        exact Or.inr ⟨q1, q2, hpm.trans e2, d1.trans e1, d6.trans e3, d4.trans e4,
          d9.trans e5, d10.trans e6, d11.trans (e7.trans (by rw [hYt]))⟩
    · intro q p b' q1 _
      by_cases g : X.mode = .cover
      · rw [hpd g] at q; cases q
      · exfalso
        rcases hD.next with ⟨q', -⟩ | ⟨q', -⟩ | ⟨q', -, q''⟩
        · exact g (k1 q').1
        · exact g (k2 q').1
        · have := (k0 q' (hd.trans q'')).2.1; rw [← hpm, q1] at this; cases this
end

/-! ## The clause that `CoverInv` lacks -/

/-- In the mode COVER a leader that has stored its move has no site that waits for a partner. -/
def WaitReg (a : Reg) : Prop := a.mode = .cover → a.wait = true → a.pend = false

section
variable {a b : Reg} {co : List Reg} {r deg : ℕ} {rv : ℕ → ℕ}

theorem waitReg_same (h : WaitReg a) (h1 : b.mode = a.mode) (h2 : b.wait = a.wait) (h3 : b.pend = a.pend) :
    WaitReg b := by unfold WaitReg at *; rw [h1, h2, h3]; exact h

theorem waitReg_no (h : b.mode ≠ .cover) : WaitReg b := fun g => absurd g h

theorem waitReg_nowait (h : b.wait = false) : WaitReg b := fun _ g => by rw [h] at g; cases g

theorem waitReg_event (e : Ev) : WaitReg (event a e) := by
  unfold event; split <;> exact waitReg_no (by simp [startTour])

theorem waitReg_becomeSet (R : NodeRec) (x y : Option ℕ) : WaitReg (becomeSet a R x y) := by
  unfold becomeSet; intro g1 g2; simp_all [WaitReg, stlReg]

theorem waitReg_tour (h : WaitReg a) (R : NodeRec) (hb : tourStep a R = some b) : WaitReg b := by
  unfold tourStep at hb
  split at hb
  · cases hb; exact h
  · split at hb
    · cases hb
    · cases hb; exact h

theorem tourStep_wait {R : NodeRec} (hb : tourStep a R = some b) : b.wait = a.wait := by
  unfold tourStep at hb
  split at hb
  · cases hb; rfl
  · split at hb
    · cases hb
    · cases hb; rfl

theorem waitReg_prober (h : WaitReg a) : WaitReg (prober a co r).1 := by
  unfold prober; repeat' split
  all_goals exact h

theorem waitReg_startProbe (h : WaitReg a) (p : ℕ) : WaitReg (startProbe deg rv a p).1 := by
  unfold startProbe; repeat' split
  all_goals exact h

theorem waitReg_claimAway (h : WaitReg a) : WaitReg (claimAway a co r) := by
  unfold claimAway; dsimp only; repeat' split
  all_goals first
    | exact h
    | exact waitReg_becomeSet (a := { a with ok := _ }) _ _ _

theorem waitReg_claimBack (h : WaitReg a) : WaitReg (claimBack a) := by
  unfold claimBack; dsimp only; repeat' split
  all_goals first
    | exact h
    | exact waitReg_event _

theorem waitReg_cover (h : WaitReg a) : WaitReg (coverStep a co r) := by
  by_cases hw : a.wait = true
  · by_cases hg : r = 4 ∧ a.got = false
    · obtain ⟨rfl, hg⟩ := hg
      rw [cover_leave hw hg]; unfold leaveRes
      dsimp only; repeat' split
      all_goals exact waitReg_nowait rfl
    · rw [cover_wait hw (by by_cases h4 : r = 4 <;> simp_all)]; exact h
  · have hw : a.wait = false := by simpa using hw
    cases hrd : rd a co r with
    | none => rw [cover_quiet hw hrd]; exact h
    | some c =>
      by_cases hne : coEmit a (recHere c) = true ∧ a.pend = true
      · rw [cover_pair hw hrd hne.1 hne.2]; unfold pairRes
        dsimp only; repeat' split
        all_goals exact fun _ _ => rfl
      · rw [cover_go hw hrd hne]; unfold goRes
        dsimp only
        split
        · rename_i hb
          refine waitReg_nowait ((tourStep_wait hb).trans ?_)
          split <;> exact hw
        · exact waitReg_no (by simp [endCover, startTour])

theorem waitReg_decide (h : WaitReg a) : WaitReg (expandDecide deg rv a co) := by
  unfold expandDecide; dsimp only; repeat' split
  all_goals exact h

theorem waitReg_expand (h : WaitReg a) : WaitReg (expandStep deg rv a co r) := by
  unfold expandStep
  split
  · exact h
  · dsimp only
    have h' : WaitReg (if (a.probe == 3) = true then expandDecide deg rv a co else a) := by
      split
      · exact waitReg_decide h
      · exact h
    generalize (if (a.probe == 3) = true then expandDecide deg rv a co else a) = A at h'
    repeat' split
    all_goals first
      | exact h'
      | exact waitReg_event _

theorem waitReg_uncover (h : WaitReg a) : WaitReg (uncoverStep a co r) := by
  unfold uncoverStep
  split
  · exact h
  · dsimp only
    split
    · exact waitReg_no (by simp [becomeSet, stlReg])
    · split
      · rename_i hb
        refine waitReg_tour ?_ _ hb
        split <;> exact h
      · repeat' split
        all_goals first
          | exact waitReg_nowait rfl
          | exact waitReg_no (by simp)

theorem waitReg_ret (h : WaitReg a) : WaitReg (retStep a co r) := by
  unfold retStep
  split
  · exact waitReg_uncover (waitReg_no (by simp [startTour]))
  · split
    · exact h
    · exact h

theorem waitReg_start (h : WaitReg a) : WaitReg (leadStart a) := by
  unfold leadStart; repeat' split
  · exact waitReg_nowait rfl
  · exact waitReg_no (by simp [startTour])
  · exact h
  · exact h

theorem waitReg_leader {l N T : ℕ} (h0 : LL0 l N T a) (hT : T < L0 N) (h : WaitReg a) :
    WaitReg (leader deg rv a co r).1 := by
  have hs := leadStart_ll h0 hT
  have hw := waitReg_start h
  unfold leader
  split
  · exact waitReg_prober h
  · split
    · split
      · exact waitReg_startProbe (a := { a with cmd := .no, got := false }) h _
      · dsimp only
        refine waitReg_same h ?_ ?_ ?_ <;> dsimp only <;> repeat' split
        all_goals rfl
    · dsimp only
      generalize leadStart a = c at hs hw
      split
      · exact waitReg_claimAway hw
      · split
        · split
          · exact hw
          · exact waitReg_claimBack (a := { c with got := true }) hw
        · split
          · exact waitReg_cover hw
          · exact waitReg_expand hw
          · exact waitReg_ret hw
          · exact waitReg_uncover hw
          · rw [linkStep_idle hs.2.2.2.2.2.2.2.2] <;> assumption
end

/-- **The clause that `CoverInv` lacks**, for all leaders and all modes. -/
def WaitOk (S : Snap n D k) : Prop := ∀ i, S.role i = .lead → WaitReg (S.reg i)

/-- It goes on in every slot of phase G, whatever the leaders do. -/
theorem waitOk_slot {sn : ℕ → Snap n D k} {N T₀ : ℕ} (hsn : SlotRun sn N T₀) (h : WaitOk (sn 0)) :
    ∀ r ≤ 8, WaitOk (sn r) := by
  intro r
  induction r with
  | zero => intro _; exact h
  | succ r ih =>
    intro hr i hi
    have h1 := hsn.lo
    have h2 := hsn.hi
    have hg := hsn.goods r (by omega)
    have hl : (sn r).role i = .lead :=
      (round_good (hsn.round r (by omega)) hg (by omega) (by omega) i).2.2.1 hi
    obtain ⟨co, -, hreg, -⟩ := (hsn.round r (by omega)).step i
    unfold outOf at hreg
    rw [core_lead ((hg i).lead hl) (by omega) (by omega)] at hreg
    rw [hreg]
    exact waitReg_leader ((hg i).lead hl) (by omega) (ih (by omega) i hl)

theorem waitOk_start {S : Snap n D k} {N T : ℕ} (h : ∀ i, PhaseReg N T (S.reg i)) : WaitOk S := by
  intro i hi
  unfold Snap.role at hi
  rcases h i with g | ⟨lab, r, g, -⟩ | ⟨lab, g⟩ | ⟨lab, s, t, e, g⟩ <;> rw [g] at hi ⊢
  · cases hi
  · cases hi
  · cases hi
  · exact waitReg_nowait rfl

/-! ## The joint step, and the length of the tour -/

section
variable {S₀ : Snap n D k} {sn : ℕ → Snap n D k} {N j c : ℕ} {ld : Fin k}

/-- The leader is in the mode COVER, or it begins the first iteration in this slot. -/
def Covers (S : Snap n D k) (j : ℕ) (ld : Fin k) : Prop :=
  (S.reg ld).mode = .cover ∨ ((S.reg ld).mode = .idle ∧ j = 0)

/-- The slot step from the joint invariant. -/
theorem cover_step (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') (hl : (sn 0).role ld = .lead)
    (hm : Covers (sn 0) j ld) (hc : LeadCov (sn 0) N ld c) :
    CoverStep (sn 0) (sn 8) N (j + 1) ld c := by
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := id hc
  have hT := growInv_treeOk h hid hl (by rw [h3]; exact h11)
  refine cover_slot hsn hT ⟨hm.imp id fun g => ⟨g.1, by rw [g.2]; rfl⟩, h9, h10, ?_⟩ (h.answer ld hl h10) hc
  unfold coStart
  split
  · rfl
  · rename_i g
    rcases h.carry ld hl with g' | g'
    · exact absurd g'.1 g
    · exact g'

/-- **`TreeStep` for the mode COVER and for the first slot.** -/
theorem cover_next (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') (hl : (sn 0).role ld = .lead)
    (hm : Covers (sn 0) j ld) : TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  obtain ⟨c, hc⟩ := leadCov_of_inv (h.lead ld hl) (hW ld hl) hm
  have hs := cover_step hsn h hid hl hm hc
  exact ⟨hs.sites, fun _ => Or.inl ⟨hs.role, hs.lead, fun _ => hs.ok⟩⟩

/-- **The joint induction step for all modes but EXPAND.** -/
theorem growInv_next (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hm : ∀ ld, (sn 0).role ld = .lead → Light (sn 0) j ld ∨ Covers (sn 0) j ld) :
    GrowInv S₀ (sn 8) N (j + 1) ∧ WaitOk (sn 8) := by
  refine ⟨growInv_tree hsn h hP fun ld hl => ?_, waitOk_slot hsn hW 8 le_rfl⟩
  rcases hm ld hl with g | g
  · exact treeStep_of_next (hsn.graph 8 le_rfl) h (light_next hsn h hid hl g)
  · exact cover_next hsn h hW hid hl g

theorem slotRun_run (R : Run n D k) (hs : Sync R) (s j : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (hj : j + 1 < growSlots s)
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j) :
    SlotRun (fun r => snap R (slotT s j + r)) (2 ^ s) (G0 (2 ^ s) + 8 * j) ∧
      ∀ i i', ((snap R (slotT s j + 0)).reg i).id = ((snap R (slotT s j + 0)).reg i').id → i = i' := by
  refine ⟨⟨fun r _ => snap_round R hs _, growInv_good h hU.regs, ?_, by omega, ?_⟩, fun i i' g => ?_⟩
  · unfold G0; omega
  · unfold L0; unfold growSlots at hj; omega
  · have e2 : ∀ i, ((snap R (slotT s j + 0)).reg i).id = R.lab i := fun i => by
      unfold snap
      rw [view_id, R.label_eq]; rfl
    exact R.hlab (by rw [← e2, ← e2]; exact g)

/-- **The induction step of `GrowInvOk` in a run**, for the slots in which no leader is in the mode EXPAND. -/
theorem growInv_run (R : Run n D k) (hs : Sync R) (s j : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (hj : j + 1 < growSlots s)
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j) (hW : WaitOk (snap R (slotT s j)))
    (hm : ∀ ld, (snap R (slotT s j)).role ld = .lead →
      Light (snap R (slotT s j)) j ld ∨ Covers (snap R (slotT s j)) j ld) :
    GrowInv (snap R (slotT s 0)) (snap R (slotT s (j + 1))) (2 ^ s) (j + 1) ∧
      WaitOk (snap R (slotT s (j + 1))) := by
  obtain ⟨hsn, hid⟩ := slotRun_run R hs s j hU hj h
  have e : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
  rw [e]
  exact growInv_next hsn h hW hU.regs hid hm

/-- **The COVER tour in a run**: if the joint invariant holds at the slots of the tour, then an iteration
that begins at slot `j` with `m` nodes comes to EXPAND within `3m + 2` slots. -/
theorem cover_tour (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (j : ℕ) (i : Fin k) (m : ℕ)
    (hI : IterAt (snap R (slotT s j)) (2 ^ s) j i m) (hj : j + (3 * m + 2) ≤ growSlots s)
    (h : ∀ j', j ≤ j' → j' < j + (3 * m + 2) →
      GrowInv (snap R (slotT s 0)) (snap R (slotT s j')) (2 ^ s) j') :
    ∃ j' ≤ j + (3 * m + 2), ExpandAt (snap R (slotT s j')) (2 ^ s) i m := by
  have key : ∀ c j', j ≤ j' → j' + c + 2 ≤ j + (3 * m + 2) → (snap R (slotT s j')).role i = .lead →
      ((snap R (slotT s j')).reg i).t = m → Covers (snap R (slotT s j')) j' i →
      LeadCov (snap R (slotT s j')) (2 ^ s) i c →
      ∃ j'' ≤ j + (3 * m + 2), ExpandAt (snap R (slotT s j'')) (2 ^ s) i m := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro j' g1 g2 g3 g4 g5 g6
      have hg := h j' g1 (by omega)
      obtain ⟨hsn, hid⟩ := slotRun_run R hs s j' hU (by omega) hg
      have hst := cover_step hsn hg hid g3 g5 g6
      have e : slotT s (j' + 1) = slotT s j' + 8 := by unfold slotT; omega
      obtain ⟨-, q1, -, q2, -, q3⟩ := hst
      rw [← e] at q1 q2 q3
      rcases q3 with ⟨q4, c', q5, q6⟩ | q3
      · exact ih c' q5 (j' + 1) (by omega) (by omega) q1 (q2.trans g4) (Or.inl q4) q6
      · refine ⟨j' + 1, by omega, ?_⟩
        have : ((snap R (slotT s j' + 0)).reg i).t = m := g4
        rw [this] at q3; exact q3
  have hpos := hI.pos
  have hg := h j le_rfl (by omega)
  have hm : Covers (snap R (slotT s j)) j i := hI.mode.elim Or.inr fun g => Or.inl g.1
  obtain ⟨c, hc⟩ := leadCov_of_inv (hg.lead i hI.lead) (fun g1 g2 => by
    rcases hI.mode with ⟨g, -⟩ | ⟨-, -, -, g, -⟩
    · rw [g1] at g; cases g
    · exact g) hm
  have hle : c + 2 ≤ 2 * m + m / 2 := by
    obtain ⟨b, w, r, τ, -, -, -, h4, h5, -, -, -, -, -, -, h12⟩ := hc
    have := covDat_le h4 h12
    rw [h5, hI.t] at this; exact this
  exact key c j le_rfl (by omega) hI.lead hI.t hm hc

/-- **The conclusion of `CoverOk` follows from `GrowInvOk`**, for the stages that begin with `StageInv`, a
hypothesis of both (`SyncLinearTours.coverOk_of_grow` is `CoverOk` itself). -/
theorem cover_of_grow (hGrow : GrowInvOk) (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hS : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (j : ℕ) (i : Fin k) (m : ℕ)
    (hI : IterAt (snap R (slotT s j)) (2 ^ s) j i m) (hj : j + (3 * m + 2) ≤ growSlots s) :
    ∃ j' ≤ j + (3 * m + 2), ExpandAt (snap R (slotT s j')) (2 ^ s) i m :=
  cover_tour R hs s hU j i m hI hj fun j' _ h2 => hGrow n D k R hs s hS hU j' (by omega)
end

end MobilityMatters.Survey.Dispersion.SyncLinearCover
