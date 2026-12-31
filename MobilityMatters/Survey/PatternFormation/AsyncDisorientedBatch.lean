module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedStop
public import MobilityMatters.Survey.PatternFormation.Shared.CompletesNextCommon
public import MobilityMatters.Survey.PatternFormation.Goal
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Pattern formation without agreement: a batch certificate solves the ASYNC model (split of hub task 1732)

Disoriented analogue of `ChiralityRule.batch_solves` (ChiralityBatch.lean, hub task 1739):
[Cicerone2020Methodology] Thm 1 (H1-H4), read with fixed straight-line targets, for
`model_async_disoriented` (any similarity frame, reflections included, chosen at every Look;
non-rigid moves, δ = 1) and a similarity-equivariant global rule; the admissible starts are the
injective leader configurations (`IsLeaderConfig`, [Cicerone2019Asynchronous] Def. 6).

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2020Methodology] Thm 1 (H1-H4), fixed-target reading | `batch_solves` | PROVED (similarity-equivariant `D` with a `BatchCert`; every admitted ASYNC event run of `model_async_disoriented`) |
| one event keeps the batch invariant | `batchInv_step` | PROVED (helper) |
| a finished batch starts the next one | `batchInv_rebase` | PROVED (helper) |
| every batch ends (fairness, non-rigid progress `≥ min(1, remaining)`) | `batch_ends` | PROVED (helper) |
| induction on the measure; final stop by `stopped_of_stationary` | `batch_goal` | PROVED (helper) |

Proof: the per-robot invariant `BatchInvAt` of the batch from `c` says that the robot, the point
its held snapshot leads to and the point of its pending move all lie, in this order, between its
position in `c` and its target in `c` (`Wbtw`).  A *Look* in an unfinished batch computes the
target in `c` (`keep`); a *Compute* moves to `stopPoint` on the segment (`move_compute`); moves
only approach the target.  When every robot has arrived, a stale snapshot or move of the finished
batch leads to the robot's own position (`wbtw_swap_right_iff`), so the invariant holds for the
next batch.  A robot that never arrives would, after each fresh cycle (fairness, `moving_target`),
be at least `1` closer to its target (`stopPoint_reaches_or_far`): impossible.  The measure
decreases at each batch (`next`); a fixed good configuration is stationary, final and similar to
the pattern (`final`).
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-- The **target** of robot `i` in the configuration `c`: the global rule applied to the
strong snapshot of `c` at the robot's own position. -/
def batchTarget {k : ℕ} (D : GlobalRule) (F : Multiset P) (c : Config k) (i : Fin k) : P :=
  D F (strongSnapshot c) (c i)

/-- `c'` is an **unfinished intermediate configuration of the move batch from `c`**: every robot
stands on the segment from its position in `c` to its target in `c` (robots whose target is their
own position therefore stand still), and some robot has not reached its target yet. -/
def BatchIntermediate {k : ℕ} (D : GlobalRule) (F : Multiset P) (c c' : Config k) : Prop :=
  (∀ i, c' i ∈ segment ℝ (c i) (batchTarget D F c i)) ∧ ∃ i, c' i ≠ batchTarget D F c i

/-- A **batch certificate** for the rule `D`, the pattern `F` and `k` robots (the methodology of
[Cicerone2020Methodology] Thm 1, read with fixed straight-line targets): a class `Good` of
configurations containing every admissible start, a measure, and
* `final`: a good configuration in which the rule moves nobody is similar to `F`;
* `keep`: while the batch of moves of a good configuration `c` is unfinished, every robot that
  looks computes the same target as in `c` (stale snapshots of ASYNC are harmless);
* `next`: when some robot moves, the configuration in which every robot reached its target is
  good again and has a smaller measure. -/
structure BatchCert (D : GlobalRule) (F : Multiset P) (k : ℕ) where
  Good : Config k → Prop
  measure : Config k → ℕ
  start : ∀ c : Config k, Function.Injective c → IsLeaderConfig c → Good c
  final : ∀ c, Good c → (∀ i, batchTarget D F c i = c i) → MobilityMatters.Specs.SimilarTo c F
  keep : ∀ c, Good c → ∀ c', BatchIntermediate D F c c' →
    ∀ i, batchTarget D F c' i = batchTarget D F c i
  next : ∀ c, Good c → (∃ i, batchTarget D F c i ≠ c i) →
    Good (batchTarget D F c) ∧ measure (batchTarget D F c) < measure c

open MobilityMatters.Assemble.PlaneEvents in
/-- The **per-robot invariant of the batch from `c`** at time `t`: robot `j` stands between its
position in `c` and its target in `c`; a held snapshot was taken where the robot stands and
leads to a point between its position and its target in `c`; a pending move goes to a point
between its position and its target in `c`. -/
def BatchInvAt {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c : Config k) (t : ℕ) (j : Fin k) :
    Prop :=
  Wbtw ℝ (c j) (r.posAt t j) (batchTarget D F c j) ∧
  (∀ (a : PlaneAdv k) (cf : Fin k → P × Unit), (r.state t).phase j = .looked a cf →
    (cf j).1 = r.posAt t j ∧
    Wbtw ℝ (c j) (r.posAt t j) (D F (strongSnapshot fun l => (cf l).1) (cf j).1) ∧
    Wbtw ℝ (c j) (D F (strongSnapshot fun l => (cf l).1) (cf j).1) (batchTarget D F c j)) ∧
  (∀ y : P, (r.state t).phase j = .moving y →
    Wbtw ℝ (c j) (r.posAt t j) y ∧ Wbtw ℝ (c j) y (batchTarget D F c j))

/-- **One event keeps the invariant of an unfinished batch**, and no robot moves away from its
target. -/
theorem batchInv_step {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (_hfr : parts_async_disoriented.framesOkRun axes_async_disoriented (globalAlgo k D F) r.adv)
    (c : Config k)
    (hkeep : ∀ c', BatchIntermediate D F c c' → ∀ i, batchTarget D F c' i = batchTarget D F c i)
    (t : ℕ) (hI : ∀ j, BatchInvAt D F r c t j) (hun : ∃ i, r.posAt t i ≠ batchTarget D F c i)
    (j : Fin k) :
    BatchInvAt D F r c (t + 1) j ∧
      dist (r.posAt (t + 1) j) (batchTarget D F c j) ≤ dist (r.posAt t j) (batchTarget D F c j) := by
  obtain ⟨ha, hb, hc⟩ := hI j
  have hposr := Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes_async_disoriented
    (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths axes_async_disoriented
    (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) j
  change r.posAt (t + 1) j = r.posAt t j ∨ ∃ y', (r.state t).phase j = .moving y' ∧
    (r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y' ∨ r.posAt (t + 1) j = y') at hposr
  have hpos : r.posAt (t + 1) j = r.posAt t j ∨ ∃ y', (r.state t).phase j = .moving y' ∧
      Wbtw ℝ (r.posAt t j) (r.posAt (t + 1) j) y' := by
    rcases hposr with h | ⟨y', hy', h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y', hy', mem_segment_iff_wbtw.1 h⟩
    · refine Or.inr ⟨y', hy', ?_⟩
      rw [h]; exact wbtw_self_right ℝ _ _
  have hnotmov : (∀ y, (r.state t).phase j ≠ .moving y) → r.posAt (t + 1) j = r.posAt t j := by
    intro hn
    rcases hpos with h | ⟨y', hy', -⟩
    · exact h
    · exact absurd hy' (hn y')
  have hA : Wbtw ℝ (c j) (r.posAt (t + 1) j) (batchTarget D F c j) ∧
      dist (r.posAt (t + 1) j) (batchTarget D F c j) ≤
        dist (r.posAt t j) (batchTarget D F c j) := by
    rcases hpos with h | ⟨y', hy', hw⟩
    · rw [h]; exact ⟨ha, le_rfl⟩
    · obtain ⟨h1, h2⟩ := hc y' hy'
      have hpyg := h2.trans_left_right h1
      have hpqg := hpyg.trans_left hw
      have hcqy := h1.trans_right hw
      refine ⟨h2.trans_left hcqy, ?_⟩
      have := hpqg.dist_add_dist
      linarith [dist_nonneg (x := r.posAt t j) (y := r.posAt (t + 1) j)]
  refine ⟨⟨hA.1, ?_, ?_⟩, hA.2⟩
  · intro a cf hph
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase j = .looked a cf := hph
    rcases looked_step (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.state t) (r.ev t) j a cf h2 with h | ⟨-, hidle, rfl, rfl⟩
    · have hq := hnotmov (fun y hy => by rw [h] at hy; cases hy)
      rw [hq]; exact hb a cf h
    · have hq := hnotmov (fun y hy => by rw [hidle] at hy; cases hy)
      rw [hq]
      have hx : batchTarget D F (r.posAt t) j = batchTarget D F c j :=
        hkeep (r.posAt t) ⟨fun i => mem_segment_iff_wbtw.2 (hI i).1, hun⟩ j
      refine ⟨rfl, ?_, ?_⟩
      · show Wbtw ℝ (c j) (r.posAt t j) (batchTarget D F (r.posAt t) j)
        rw [hx]; exact ha
      · show Wbtw ℝ (c j) (batchTarget D F (r.posAt t) j) (batchTarget D F c j)
        rw [hx]; exact wbtw_self_right ℝ _ _
  · intro y' hph
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase j = .moving y' := hph
    rcases Assemble.PlaneEvents.EState.phase_run (alg := PlaneAlgo.algorithm axes_async_disoriented
      (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths axes_async_disoriented
      (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) j with h3 | h3 | h3 | ⟨a, cf, h4, h3⟩
    · rw [h2] at h3
      have hmov := hc y' h3.symm
      rcases hpos with h | ⟨y'', hy'', hw⟩
      · rw [h]; exact hmov
      · rw [← h3] at hy''
        cases hy''
        exact ⟨hmov.1.trans_right hw, hmov.2⟩
    · rw [h2] at h3; cases h3
    · rw [h2] at h3; cases h3
    · rw [h2] at h3
      injection h3 with h3
      rw [move_compute D hD F a j cf] at h3
      have hq := hnotmov (fun y hy => by rw [h4] at hy; cases hy)
      obtain ⟨hcf1, hb1, hb2⟩ := hb a cf h4
      rw [hq, h3]
      have hw : Wbtw ℝ (r.posAt t j)
          (stopPoint (cf j).1 (D F (strongSnapshot fun l => (cf l).1) (cf j).1) (a.travel j) 1)
          (D F (strongSnapshot fun l => (cf l).1) (cf j).1) := by
        rw [← hcf1]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
      exact ⟨hb1.trans_right_left hw, hb2.trans_left (hb1.trans_right hw)⟩

/-- **When every robot has reached its target, the invariant holds for the next batch**: a stale
snapshot or pending move of the finished batch leads to the robot's own position. -/
theorem batchInv_rebase {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c : Config k) (t : ℕ)
    (hI : ∀ j, BatchInvAt D F r c t j) (hdone : ∀ j, r.posAt t j = batchTarget D F c j)
    (j : Fin k) : BatchInvAt D F r (batchTarget D F c) t j := by
  obtain ⟨-, hb, hc⟩ := hI j
  refine ⟨?_, ?_, ?_⟩
  · rw [hdone j]; exact wbtw_self_left ℝ _ _
  · intro a cf hph
    obtain ⟨h0, h1, h2⟩ := hb a cf hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    rw [hdone j, ← hx]
    exact ⟨h0.trans (hdone j), wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩
  · intro y hph
    obtain ⟨h1, h2⟩ := hc y hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    rw [hdone j, ← hx]
    exact ⟨wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩

/-- A robot that completes a cycle at `b` is idle at `b + 1`, at the end of its move. -/
theorem completes_next {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (b : ℕ) (j : Fin k) (y : P)
    (hev : r.ev b = .arrive j) (hph : (r.state b).phase j = .moving y) :
    (r.state (b + 1)).phase j = .idle ∧ r.posAt (b + 1) j = y :=
  completes_next_common r b j y hev hph

/-- **Every batch ends**: from an invariant time of the batch from `c`, some later time has every
robot at its target, with the invariant still holding. -/
theorem batch_ends {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfr : parts_async_disoriented.framesOkRun axes_async_disoriented (globalAlgo k D F) r.adv)
    (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i)
    (c : Config k)
    (hkeep : ∀ c', BatchIntermediate D F c c' → ∀ i, batchTarget D F c' i = batchTarget D F c i)
    (t0 : ℕ) (hI : ∀ j, BatchInvAt D F r c t0 j) :
    ∃ T ≥ t0, (∀ j, r.posAt T j = batchTarget D F c j) ∧ ∀ j, BatchInvAt D F r c T j := by
  by_contra hne
  push Not at hne
  set g := batchTarget D F c
  -- the invariant holds and the batch is unfinished at every time from `t0` on
  have hall : ∀ m, (∀ j, BatchInvAt D F r c (t0 + m) j) ∧ ∃ i, r.posAt (t0 + m) i ≠ g i := by
    intro m
    induction m with
    | zero =>
      refine ⟨hI, ?_⟩
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := hne t0 le_rfl h
      exact hi (hI i)
    | succ m ih =>
      have hI' : ∀ j, BatchInvAt D F r c (t0 + m + 1) j := fun j =>
        (batchInv_step D hD F r hfr c hkeep (t0 + m) ih.1 ih.2 j).1
      refine ⟨hI', ?_⟩
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := hne (t0 + m + 1) (by omega) h
      exact hi (hI' i)
  have hinv : ∀ t ≥ t0, (∀ j, BatchInvAt D F r c t j) ∧ ∃ i, r.posAt t i ≠ g i := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hall m
  -- distances to the targets never grow
  have hmono : ∀ j, ∀ a, t0 ≤ a → ∀ m, dist (r.posAt (a + m) j) (g j) ≤ dist (r.posAt a j) (g j) := by
    intro j a ha m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h := hinv (a + m) (by omega)
      exact ((batchInv_step D hD F r hfr c hkeep (a + m) h.1 h.2 j).2).trans ih
  have hmono' : ∀ j a b, t0 ≤ a → a ≤ b → dist (r.posAt b j) (g j) ≤ dist (r.posAt a j) (g j) := by
    intro j a b ha hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hmono j a ha m
  -- some robot never reaches its target
  obtain ⟨j, hj⟩ : ∃ j, ∀ t ≥ t0, r.posAt t j ≠ g j := by
    by_contra h
    push Not at h
    choose tj htj using h
    set T := t0 + Finset.univ.sup tj
    obtain ⟨i, hi⟩ := (hinv T (by omega)).2
    apply hi
    have hle : tj i ≤ T := le_trans (Finset.le_sup (Finset.mem_univ i)) (by omega)
    have := hmono' i (tj i) T (htj i).1 hle
    rw [(htj i).2, dist_self] at this
    exact dist_le_zero.1 this
  -- every later time is followed by a time at which robot `j` is closer by at least `1`
  have hstep : ∀ T ≥ t0, ∃ T' ≥ t0, dist (r.posAt T' j) (g j) ≤ dist (r.posAt T j) (g j) - 1 := by
    intro T hT
    obtain ⟨b1, hb1, hev1, y1, hph1⟩ := hfair j T
    obtain ⟨b2, hb2, hev2, y2, hph2⟩ := hfair j (b1 + 1)
    have hidle1 := (completes_next D F r b1 j y1 hev1 hph1).1
    obtain ⟨s, hs, hl, hy, hu⟩ := moving_target D hD F r hfr b2 j y2 hph2
    have hsb : b1 + 1 ≤ s := by
      by_contra hlt
      exact (hu (b1 + 1) (by omega) hb2).1 hidle1
    have hsI := hinv s (by omega)
    have hx : batchTarget D F (r.posAt s) j = g j :=
      hkeep (r.posAt s) ⟨fun i => mem_segment_iff_wbtw.2 (hsI.1 i).1, hsI.2⟩ j
    have hy' : y2 = stopPoint (r.posAt s j) (g j) ((r.adv s).travel j) 1 := by
      rw [hy]; exact congrArg (fun z => stopPoint (r.posAt s j) z ((r.adv s).travel j) 1) hx
    have harr := (completes_next D F r b2 j y2 hev2 hph2).2
    refine ⟨b2 + 1, by omega, ?_⟩
    rw [harr]
    rcases stopPoint_reaches_or_far (r.posAt s j) (g j) ((r.adv s).travel j) 1 with h | h
    · exact absurd (harr.trans (hy'.trans h)) (hj (b2 + 1) (by omega))
    · rw [← hy'] at h
      have hw : Wbtw ℝ (r.posAt s j) y2 (g j) := by
        rw [hy']; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
      have := hw.dist_add_dist
      have := hmono' j T s hT (by omega)
      linarith
  have hiter : ∀ n : ℕ, ∃ T ≥ t0, dist (r.posAt T j) (g j) ≤ dist (r.posAt t0 j) (g j) - n := by
    intro n
    induction n with
    | zero => exact ⟨t0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨T, hT, hd⟩ := ih
      obtain ⟨T', hT', hd'⟩ := hstep T hT
      exact ⟨T', hT', by push_cast; linarith⟩
  obtain ⟨T, -, hd⟩ := hiter (⌊dist (r.posAt t0 j) (g j)⌋₊ + 1)
  have := Nat.lt_floor_add_one (dist (r.posAt t0 j) (g j))
  push_cast at hd
  linarith [dist_nonneg (x := r.posAt T j) (y := g j)]

/-- **The batches of a certificate end in the pattern**: from an invariant time of the batch from
a good configuration, the run forms the pattern and stops. -/
theorem batch_goal {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (cert : BatchCert D F k)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfr : parts_async_disoriented.framesOkRun axes_async_disoriented (globalAlgo k D F) r.adv)
    (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i) :
    ∀ m, ∀ c t, cert.measure c = m → cert.Good c → (∀ j, BatchInvAt D F r c t j) →
      GoalTerminating r.posAt F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c t hm hG hI
  by_cases hfix : ∀ j, batchTarget D F c j = c j
  · have hp : ∀ j, r.posAt t j = c j := by
      intro j
      have h := (hI j).1
      rw [hfix j] at h
      exact (wbtw_self_iff ℝ).1 h
    have hst : ∀ j, StationaryAt D F r t j := by
      intro j
      obtain ⟨-, hb, hc⟩ := hI j
      rcases hph : (r.state t).phase j with _ | ⟨a, cf⟩ | y
      · exact Or.inl hph
      · obtain ⟨h0, -, h2⟩ := hb a cf hph
        rw [hfix j] at h2
        have hx := (wbtw_self_iff ℝ).1 h2
        refine Or.inr (Or.inl ⟨a, cf, hph, ?_⟩)
        show D F (strongSnapshot fun l => (cf l).1) (cf j).1 = (cf j).1
        rw [hx, h0, hp j]
      · obtain ⟨-, h2⟩ := hc y hph
        rw [hfix j] at h2
        have hx := (wbtw_self_iff ℝ).1 h2
        refine Or.inr (Or.inr ?_)
        rw [hph, hx, hp j]
    have hpc : r.posAt t = c := funext hp
    have hfix' : ∀ j, D F (strongSnapshot (r.posAt t)) (r.posAt t j) = r.posAt t j := by
      intro j
      rw [hpc]; exact hfix j
    refine ⟨t, stopped_of_stationary D hD F r hfr t hst hfix', ?_⟩
    rw [hpc]
    exact cert.final c hG hfix
  · push Not at hfix
    obtain ⟨hG', hlt⟩ := cert.next c hG hfix
    obtain ⟨T, -, hdone, hIT⟩ := batch_ends D hD F r hfr hfair c (cert.keep c hG) t hI
    exact ih _ (hm ▸ hlt) (batchTarget D F c) T rfl hG' (batchInv_rebase D F r c T hIT hdone)


/-- **A batch certificate solves pattern formation in every admitted ASYNC event run of
`model_async_disoriented`** (terminating reading, reflections allowed). -/
theorem batch_solves {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (w : PlaneWorld)
    (h : w.1 = k) (cert : BatchCert D w.2.pattern k)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D w.2.pattern)) (d : PlaneEventCrash r)
    (hinj : Function.Injective w.2.start) (hlead : IsLeaderConfig w.2.start)
    (hadm : parts_async_disoriented.eventAdmitted axes_async_disoriented
      (PlaneInstance.initialConf axes_async_disoriented (globalAlgo k D w.2.pattern) h w.2) r d) :
    GoalTerminating r.posAt w.2.pattern := by
  obtain ⟨k', inst⟩ := w
  dsimp only at h
  subst h
  have hfr := hadm.2.1
  have hcr : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hadm.2.2.1
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  have hfair : ∀ i T, ∃ t ≥ T, r.Completes t i := fun i =>
    hadm.2.2.2.1 i (by rw [hcr]; exact Set.notMem_empty i)
      (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i)
  have hc0 : r.posAt 0 = inst.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hadm.1]
    rfl
  have hG : cert.Good (r.posAt 0) := by
    rw [hc0]; exact cert.start _ hinj hlead
  refine batch_goal D hD _ cert r hfr hfair _ (r.posAt 0) 0 rfl hG fun j => ⟨?_, ?_, ?_⟩
  · exact wbtw_self_left ℝ _ _
  · intro a cf hph
    exact absurd hph (by simp [Assemble.PlaneEvents.ERun.state])
  · intro y hph
    exact absurd hph (by simp [Assemble.PlaneEvents.ERun.state])

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
