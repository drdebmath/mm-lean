module

public import MobilityMatters.Survey.Separation.Async.OrderTwo
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The second revision of the program for `separation/async`: the phases of a run (frame, way up, row)

Hub task 6901.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Sections II to IV, pp. 184-189.  The program is **the revised program** (second revision, `Async/RevisedTwo.lean`,
task 6900), never the algorithm as printed.  The statements are ours (P2 and the second half of P3 of the design), not
the paper's.  **`SkewRow` is false** (`not_skewRow`, `Async/SkewRowRefuted.lean`, task 6916), so every result with this
hypothesis says nothing and is named `_vacuous`.  `P2_order`, `P2_collision` and `P3_columns` are themselves false
(`Async/OrderTwoMain.lean`).  The invariants of the phases do not use `SkewRow`.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| what the rules give a leader and a follower (ours) | `leaderStep_move`, `followerStep_move` | PROVED (CONDITIONAL: `σ = ±1`; `FrameFacts`; the robot is at a base, or is a follower) |
| the invariant of a frame is kept by every move and every *Look* (ours) | `FrameInv.move`, `FrameInv.look_foll`, `FrameInv.look_lead`, `frame_succ`, `frame_since` | PROVED (CONDITIONAL: `n ≥ 5`; two colours; an admitted run; a frame whose break is not complete; no unfinished row; for `frame_since` nobody has a move left at the first moment) |
| at a complete break no leader has a move left (ours) | `FrameInv.broken`, `Up.of_broken` | PROVED (CONDITIONAL: `FrameInv`; `n ≥ 5`) |
| the way up (p. 187, rule B) | `Up.move`, `Up.look`, `Up.row_idle` | PROVED (CONDITIONAL: `Up`) |
| the row (p. 187, rule C) | `OnRow.move`, `OnRow.look`, `OnRow.equi_idle` | PROVED (CONDITIONAL: `OnRow`; `n ≥ 5`) |
| no two targets cross while the columns are left (p. 187, repaired rule A) | `Loose.apart`, `looseAt` | PROVED (CONDITIONAL: for `Loose.apart` the invariant `Loose S p g` and distinct places at the start; for `looseAt` an admitted run and `n ≤ 4` or one colour) |
| P2 for at most four robots or one colour: the order is kept; no collision (ours) | `order_small`, `no_collision_small` | PROVED (CONDITIONAL: an admitted run; `n ≤ 4` or one colour); `SkewRow` is not used |
| **a row inside a frame** (ours) | `SkewRow` | REFUTED: `not_skewRow` in `Async/SkewRowRefuted.lean` |
| what a leader at `α/2` can rely on; the complete break; the unfinished row (ours) | `P2_high_aim_vacuous`, `P2_break_aim_vacuous`, `P2_row_aim_vacuous` | VACUOUS: the hypothesis `SkewRow` is false; `P2_row_aim` is refuted, the other two are not decided |
| P2: the order of the abscissae is kept; no collision (ours) | `P2_order_vacuous`, `P2_collision_vacuous` | VACUOUS: the hypothesis `SkewRow` is false; `P2_order` and `P2_collision` are refuted in `Async/OrderTwoMain.lean` |
| P3: distinct columns after `n` epochs and for ever (p. 187) | `P3_columns_vacuous` | VACUOUS: the hypothesis `SkewRow` is false; `P3_columns` is refuted in `Async/OrderTwoMain.lean` |

## The proof

With `n ≥ 5` and two colours a run is before the first row (`EarlyAt`, from `Async/OrderTwo.lean`), or in one of
three phases (`PhaseAt`).
* `FrameInv`: a frame whose break is not complete.  A follower has at most `1/2` to go up.  A leader at `1/2`, or on
  its way there, is `1/2` above all places and targets of followers, or it was there when nobody had a move left and no
  follower has moved since.  A leader at `1/2` has a move left only if the other leader is at `1/2`, higher, and stays, or
  if a follower that stays is too high.  Both reasons fail at a complete break.
* `Up`: all go up.  A robot is on its way up, or place and target are below the highest robot.  So on the row nobody
  has a move left.
* `OnRow`: every robot is on the way to its equidistant place.  When the row is equidistant nobody has a move left.
In each phase no two targets cross (`Apart`).  With at most four robots or one colour all moves are vertical once the
abscissae are distinct (`Loose`).

## `SkewRow` is false

All robots can come to one height inside a frame while a leader is off its base, with old moves pending
(`not_skewRow`).  The search of `ownscratch/lane7/6901b/bf8.cpp` did not find such a row: the run needs both halves of
the team at once.  A row of this kind gives a robot an outdated sideways target, and then two robots meet
(`Async/OrderTwoMain.lean`).
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Two

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## What the rules of a frame give -/

section rules

variable {m n : ℕ} {σ : ℝ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

theorem wide_self (b : ℝ) : Wide b b := by
  unfold Wide
  split_ifs with h
  · rw [h]; norm_num
  · rw [sub_self, mul_zero]; norm_num

theorem wide_outward (hσ : σ = 1 ∨ σ = -1) (b u : ℝ) : Wide (b + outward σ b u / 2) b := by
  have h := outward_abs hσ b u
  unfold Wide
  split_ifs with hb
  · rw [hb] at h ⊢
    rw [zero_add, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  · have e : outward σ b u = Real.sign b := by unfold outward; rw [ite_eq_right hb]
    rw [e]
    rcases sign_cases hb with e | e <;> rw [e] <;> norm_num

/-- The abscissae at one base are an interval. -/
theorem wide_conv {u v b β : ℝ} (hu : Wide u b) (hv : Wide v b) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    Wide (u + β * (v - u)) b := by
  unfold Wide at *
  split_ifs with hb
  · rw [ite_eq_left hb] at hu hv
    have a := abs_le.1 hu
    have c := abs_le.1 hv
    rw [abs_le]; constructor <;> nlinarith
  · rw [ite_eq_right hb] at hu hv
    generalize Real.sign b = s at *
    have e : s * (u + β * (v - u) - b) = (1 - β) * (s * (u - b)) + β * (s * (v - b)) := by ring
    rw [e]
    constructor
    · rcases h1.eq_or_lt with rfl | h1
      · linarith [hv.1]
      · nlinarith [hu.1, hv.1, mul_pos (sub_pos.2 h1) (by linarith [hu.1] : 0 < s * (u - b) + 1 / 3),
          mul_nonneg h0 (by linarith [hv.1] : 0 ≤ s * (v - b) + 1 / 3)]
    · nlinarith [hu.2, hv.2]

/-- A signal point is at the base of its leader. -/
theorem wide_sig {κ k i : ℕ} (hn : 0 < n) (hb : Base n b) (hi : i < n)
    (hnb : ¬ Base n (i - half n)) (h1 : 1 ≤ k) (h2 : k ≤ κ) (Ξ : ℝ) :
    Wide (sig n κ b Ξ (i - half n) k).1 b := by
  have hp := Real.pi_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : (0 : ℝ) < κ := by exact_mod_cast (h1.trans h2)
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k : ℝ) ≤ κ := by exact_mod_cast h2
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨j, hj, hbj⟩ := base_index hn hb
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hne : i ≠ j := by rintro rfl; exact hnb (hbj ▸ hb)
  have e : ((i : ℝ) - half n) - b = i - j := by rw [hbj]; ring
  have hlow : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hup : |(i : ℝ) - j| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hq : 0 < Real.pi / (n * κ) := by positivity
  have a0 : 0 < ang n κ b (i - half n) k := by
    unfold ang; rw [e]
    have : 0 ≤ (|(i : ℝ) - j| - 1) * κ := mul_nonneg (by linarith) hκ.le
    exact mul_pos (by linarith) hq
  have a1 : ang n κ b (i - half n) k < Real.pi := by
    unfold ang; rw [e]
    calc _ < (n * κ : ℝ) * (Real.pi / (n * κ)) := by
          refine mul_lt_mul_of_pos_right ?_ hq
          nlinarith
      _ = Real.pi := by field_simp
  have hs := Real.sin_pos_of_pos_of_lt_pi a0 a1
  have hc := Real.sin_sq_add_cos_sq (ang n κ b (i - half n) k)
  have hc1 : |Real.cos (ang n κ b (i - half n) k)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  rw [abs_lt] at hc1
  have hne' : ((i : ℝ) - half n) - b ≠ 0 := by
    rw [e]; intro h; rw [h, abs_zero] at hlow; linarith
  unfold sig Wide
  simp only
  generalize Real.cos (ang n κ b (i - half n) k) = C at hc1
  rcases sign_cases hne' with e1 | e1 <;> rw [e1]
  · split_ifs with h0
    · rw [h0, abs_le]; constructor <;> linarith
    · rcases sign_cases h0 with e2 | e2 <;> rw [e2] <;> constructor <;> linarith
  · split_ifs with h0
    · rw [h0, abs_le]; constructor <;> linarith
    · rcases sign_cases h0 with e2 | e2 <;> rw [e2] <;> constructor <;> linarith

theorem Higher.high {A : Finset (ℝ × ℝ)} {v : ℝ} (h : Higher n A v) : High n A v :=
  fun p hp hi => by linarith [h p hp hi]

/-- What a leader does: it stays at its base (`Wide`); it gets a target at `1/2` only by the way out; and
from `1/2` it has no move but the one back to its base column, for one of two reasons. -/
structure LeadMove (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop where
  wide : Wide t.1 b
  out : |t.1 - b| = 1 / 2 → |u - b| ≠ 1 / 2 → t.2 = 0 ∧ (Higher n (pts Q u) 0 ∨
    ∃ l ∈ Q, Gone n b l ∧ l.1.2 = 0 ∧ High n (pts Q u) 0)
  back : |u - b| = 1 / 2 → t = (u, 0) ∨
    (t = (b, 0) ∧ (¬ High n (pts Q u) 0 ∨ ∃ l ∈ Q, Gone n b l ∧ 0 < l.1.2))

theorem LeadMove.stay (hu : Wide u b) : LeadMove n Q b u (u, 0) :=
  ⟨hu, fun h h' => absurd h h', fun _ => .inl rfl⟩

theorem not_half (b : ℝ) : ¬ |b - b| = 1 / 2 := by rw [sub_self, abs_zero]; norm_num

theorem upStep_move (hσ : σ = 1 ∨ σ = -1) (hu : Wide u b) {t : ℝ × ℝ}
    (h : UpStep σ n Q b u t) : LeadMove n Q b u t := by
  rcases h with ⟨⟨hu', hh⟩, ⟨a, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨n1, ⟨-, l, hl, hg, hh, ⟨h0, rfl⟩ | ⟨-, ⟨hub, rfl⟩ |
      ⟨hub, rfl⟩⟩⟩ | ⟨-, ⟨-, ⟨hub, rfl⟩ | ⟨hub, h⟩⟩ | ⟨hn, h⟩⟩⟩
  · exact ⟨wide_self b, fun h => absurd h (not_half b), fun _ => .inr ⟨rfl, .inr a⟩⟩
  · exact .stay hu
  · rw [h0] at hh
    exact ⟨wide_outward hσ b u, fun _ _ => ⟨rfl, .inr ⟨l, hl, hg, h0, hh⟩⟩, fun h => absurd ⟨h, hh⟩ n1⟩
  · exact ⟨wide_self b, fun h => absurd h (not_half b), fun h => .inr ⟨rfl, .inl fun h' => n1 ⟨h, h'⟩⟩⟩
  · have e := not_not.1 hub
    exact ⟨wide_self b, fun h => absurd h (not_half b), fun h => absurd (e ▸ h) (not_half _)⟩
  · exact ⟨wide_self b, fun h => absurd h (not_half b), fun h => .inr ⟨rfl, .inl fun h' => n1 ⟨h, h'⟩⟩⟩
  · have e := not_not.1 hub
    have ht : t.1 = b := by
      rcases h with ⟨-, l, -, -, -, rfl⟩ | ⟨-, p, -, -, -, rfl⟩ <;> rfl
    exact ⟨ht ▸ wide_self b, fun h => absurd (ht ▸ h) (not_half _),
      fun h => absurd (e ▸ h) (not_half _)⟩
  · have hH : Higher n (pts Q u) 0 := by by_contra h'; exact hn (.inl h')
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .stay hu
    · exact ⟨wide_outward hσ b u, fun _ _ => ⟨rfl, .inl hH⟩, fun h => absurd ⟨h, hH.high⟩ n1⟩

/-- **All rules of a leader.** -/
theorem leaderStep_move (hσ : σ = 1 ∨ σ = -1) (hF : FrameFacts n K Q u) (hK : ∀ q ∈ Q, q.2 ∈ K)
    (hb : Base n b) (hu : Wide u b) {t : ℝ × ℝ} (h : LeaderStep σ n K Q b u t) :
    LeadMove n Q b u t := by
  have hn : 0 < n := by have := hF.n5; omega
  -- a target in the base column or at a signal point, for a leader that is `Tight`
  have tight : Tight n (pts Q u) → ∀ {t : ℝ × ℝ}, Wide t.1 b → |t.1 - b| ≠ 1 / 2 →
      LeadMove n Q b u t := by
    intro ht t h1 h2
    refine ⟨h1, fun h => absurd h h2, fun h => ?_⟩
    have := ht _ (Finset.mem_insert_self _ _) b hb hu
    unfold Near at this
    change |u - b| < 1 / 3 at this
    rw [h] at this; norm_num at this
  have base : Tight n (pts Q u) → ∀ {t : ℝ × ℝ}, t.1 = b → LeadMove n Q b u t := by
    intro ht t h1
    exact tight ht (h1 ▸ wide_self b) (h1 ▸ not_half _)
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨⟨hub, p, hp, -, -, -, hi, -, h0, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, h⟩ |
    ⟨ht, ⟨-, rfl⟩ | ⟨-, ⟨-, Ξ, -, h⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, Ξ, -, h⟩ | ⟨-, h⟩⟩⟩⟩⟩⟩⟩⟩
  · exact .stay hu
  · refine ⟨wide_self b, fun h => absurd h (not_half b), fun _ => .inr ⟨rfl, .inl fun h => ?_⟩⟩
    have := h p hp hi
    rw [h0] at this; norm_num at this
  · exact .stay hu
  · exact upStep_move hσ hu h
  · exact base (not_not.1 ht) rfl
  · have ht := not_not.1 ht
    have hG := hF.grid ht
    have hs : ∀ q ∈ Q, Todo n K b Ξ q → LeadMove n Q b u (sigOf n K b Ξ q) := by
      intro q hq hT
      obtain ⟨i, hi, hc⟩ := hG.col q hq
      obtain ⟨hv, -⟩ := hc.foll hT.1
      have hnb : ¬ Base n (i - half n) := fun h =>
        hT.1 _ h (by unfold Near; rw [hv, sub_self, abs_zero]; norm_num)
      refine tight ht ?_ ?_
      · unfold sigOf; rw [hv]
        refine wide_sig hn hb hi hnb ?_ ?_ Ξ
        · exact Finset.card_pos.2 ⟨q.2, Finset.mem_filter.2 ⟨hK q hq, le_rfl⟩⟩
        · exact Finset.card_le_card (Finset.filter_subset _ _)
      · have hne : q.1.1 ≠ b := fun e => hT.1 b hb (by
          unfold Near; rw [e, sub_self, abs_zero]; norm_num)
        have := sig_circle (n := n) (κ := K.card) (Ξ := Ξ) (k := rk K q.2) hne
        intro e
        unfold sigOf at e
        have e2 := sq_abs ((sig n K.card b Ξ q.1.1 (rk K q.2)).1 - b)
        rw [e] at e2
        nlinarith [sq_nonneg ((sig n K.card b Ξ q.1.1 (rk K q.2)).2 - Ξ)]
    rcases h with ⟨-, ⟨-, q, hq, hT, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, hq, hT, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hs q hq hT
    · exact .stay hu
    · exact hs q hq hT
    · exact base ht rfl
  · exact .stay hu
  · have ht := not_not.1 ht
    rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩
    · exact base ht rfl
    · exact base ht rfl
    · exact base ht rfl
    · exact base ht rfl
    · exact .stay hu
  · exact upStep_move hσ hu h

/-- What a follower does, or the robot stays since no rule applies. -/
structure FollMove (n : ℕ) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop where
  vert : t.1 = u
  low : t.2 ≤ 1 / 2
  wait : ¬ Tight n (pts Q u) → t = (u, 0)
  cap : ∀ b, Base n b → ∀ l ∈ Q, Wide l.1.1 b → High n (pts Q u) l.1.2 →
    t.2 ≤ 0 ∨ t.2 + 1 / 2 ≤ l.1.2

theorem FollMove.stay : FollMove n Q u (u, 0) :=
  ⟨rfl, by norm_num, fun _ => rfl, fun _ _ _ _ _ _ => .inl le_rfl⟩

theorem followerStep_move (hu : Inner n u) {t : ℝ × ℝ} (h : FollowerStep n K Q u t) :
    FollMove n Q u t := by
  refine ⟨followerStep_vertical h, followerStep_low hu.foll h, fun ht => ?_, fun b hb l hl hw hh => ?_⟩
  · rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd ht h
  · rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, z, -, hz⟩⟩⟩
    · exact .inl le_rfl
    · obtain ⟨_, _, _, _, _, _, _, _, hr, _, rfl⟩ := h
      exact .inl hr
    · exact .inl le_rfl
    · exact .inl le_rfl
    · rcases hz with ⟨-, rfl⟩ | ⟨hc, rfl⟩
      · exact .inl le_rfl
      · right
        by_contra h'
        exact hc ⟨b, hb, l, hl, hw, hh, by linarith⟩

end rules

/-! ## The invariant of a frame, in grid units -/

section inv

variable {n : ℕ}

/-- Robot `l` is the leader with base `b`. -/
def Lead (n : ℕ) (Z : Fin n → ℝ × ℝ) (l : Fin n) (b : ℝ) : Prop := Base n b ∧ Wide (Z l).1 b

/-- **The invariant of the frame phase**, `Z` the places and `T` the targets in grid units.  It holds at a
moment when nobody has a move left, and every move and every *Look* in the frame keeps it. -/
structure FrameInv (n : ℕ) (Z T : Fin n → ℝ × ℝ) : Prop where
  /-- places and targets are on the columns of the frame -/
  cols : ∃ e : Fin n ≃ Fin n, ∀ j, FCol n (e j) (Z j).1 ∧ FCol n (e j) (T j).1
  /-- a follower has at most `1/2` to go up -/
  rise : ∀ j, Inner n (Z j).1 → (T j).2 ≤ (Z j).2 + 1 / 2
  /-- a move of a leader from or to the distance `1/2` is horizontal -/
  flat : ∀ l b, Lead n Z l b → (|(Z l).1 - b| = 1 / 2 ∨ |(T l).1 - b| = 1 / 2) → (T l).2 = (Z l).2
  /-- there is no move from `1/2` to `1/2` -/
  still : ∀ l b, Lead n Z l b → |(Z l).1 - b| = 1 / 2 → |(T l).1 - b| = 1 / 2 → (T l).1 = (Z l).1
  /-- a leader at `1/2`, or going there, is `1/2` above all places and targets of followers; or it was there
  from the start of the phase and the followers have not moved -/
  high : ∀ l b, Lead n Z l b → (|(Z l).1 - b| = 1 / 2 ∨ |(T l).1 - b| = 1 / 2) →
    (∀ j, Inner n (Z j).1 → (Z j).2 + 1 / 2 ≤ (Z l).2 ∧ (T j).2 + 1 / 2 ≤ (Z l).2) ∨
      ((∀ j, Inner n (Z j).1 → T j = Z j) ∧ |(Z l).1 - b| = 1 / 2)
  /-- why a leader at `1/2` has a move left: the other leader is at `1/2` and higher, and stays; or a
  follower is too high, and stays -/
  why : ∀ l b, Lead n Z l b → |(Z l).1 - b| = 1 / 2 → T l ≠ Z l →
    ((∃ l' b', Lead n Z l' b' ∧ l' ≠ l ∧ |(Z l').1 - b'| = 1 / 2 ∧ (Z l).2 < (Z l').2 ∧ T l' = Z l') ∧
      ∀ j, Inner n (Z j).1 → (Z j).2 + 1 / 2 ≤ (Z l).2 ∧ (T j).2 + 1 / 2 ≤ (Z l).2) ∨
    ((∀ j, Inner n (Z j).1 → T j = Z j) ∧ (∃ j, Inner n (Z j).1 ∧ (Z l).2 < (Z j).2 + 1 / 2) ∧
      ((∀ l' b', Lead n Z l' b' → |(Z l').1 - b'| = 1 / 2 ∧ (Z l').2 = (Z l).2) →
        ∃ j, Inner n (Z j).1 ∧ (Z l).2 < (Z j).2))

theorem fcol_wide_iff (hn : 5 ≤ n) {k : ℕ} {x y b : ℝ} (hx : FCol n k x) (hy : FCol n k y)
    (hb : Base n b) (h : Wide x b) : Wide y b := by
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide hn hb h
  obtain rfl := hx.index hn hc
  rcases hy with ⟨-, hy⟩ | ⟨h', -⟩
  · exact hy
  · exact absurd hb h'

theorem fcol_inner (hn : 5 ≤ n) {k : ℕ} {x y : ℝ} (hx : FCol n k x) (hy : FCol n k y)
    (h : Inner n x) : Inner n y := fun b hb hw => h b hb (fcol_wide_iff hn hy hx hb hw)

theorem fcol_inner_eq {k : ℕ} {x y : ℝ} (hx : FCol n k x) (hy : FCol n k y)
    (h : Inner n x) : y = x := by
  rcases hx with ⟨hb, hw⟩ | ⟨hb, hx⟩
  · exact absurd hw (h _ hb)
  · rcases hy with ⟨hb', -⟩ | ⟨-, hy⟩
    · exact absurd hb' hb
    · rw [hx, hy]

theorem fcol_conv {k : ℕ} {x y β : ℝ} (hx : FCol n k x) (hy : FCol n k y) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    FCol n k (x + β * (y - x)) := by
  rcases hx with ⟨hb, hw⟩ | ⟨hb, hx⟩
  · rcases hy with ⟨-, hy⟩ | ⟨h', -⟩
    · exact .inl ⟨hb, wide_conv hw hy h0 h1⟩
    · exact absurd hb h'
  · rcases hy with ⟨h', -⟩ | ⟨-, hy⟩
    · exact absurd h' hb
    · exact .inr ⟨hb, by rw [hx, hy]; ring⟩

theorem lead_or_inner {Z : Fin n → ℝ × ℝ} (j : Fin n) : Inner n (Z j).1 ∨ ∃ b, Lead n Z j b := by
  by_cases h : Inner n (Z j).1
  · exact .inl h
  · unfold Inner at h
    push Not at h
    obtain ⟨b, h1, h2⟩ := h
    exact .inr ⟨b, h1, h2⟩

/-- A point at `1/2` on a way that starts nearer is its end. -/
theorem conv_half {x y b β : ℝ} (hx : |x - b| ≤ 1 / 2) (hy : |y - b| ≤ 1 / 2) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (h : |x + β * (y - x) - b| = 1 / 2) (hne : |x - b| ≠ 1 / 2) : |y - b| = 1 / 2 ∧ β = 1 := by
  have hx' := abs_lt.1 (lt_of_le_of_ne hx hne)
  have hy' := abs_le.1 hy
  have hβ : β = 1 := by
    by_contra hb
    have hb' : 0 < 1 - β := sub_pos.2 (lt_of_le_of_ne h1 hb)
    refine absurd h (ne_of_lt (abs_lt.2 ⟨?_, ?_⟩))
    · nlinarith [mul_pos hb' (by linarith [hx'.1] : 0 < x - b + 1 / 2), mul_nonneg h0 (by linarith [hy'.1] : 0 ≤ y - b + 1 / 2)]
    · nlinarith [mul_pos hb' (by linarith [hx'.2] : 0 < 1 / 2 - (x - b)), mul_nonneg h0 (by linarith [hy'.2] : 0 ≤ 1 / 2 - (y - b))]
  refine ⟨?_, hβ⟩
  rw [hβ] at h
  rwa [show x + 1 * (y - x) - b = y - b by ring] at h

theorem base_three {b b' b'' : ℝ} (h : Base n b) (h' : Base n b') (h'' : Base n b'') (h1 : b' ≠ b)
    (h2 : b'' ≠ b) : b' = b'' := by
  unfold Base at h h' h''
  split_ifs at h h' h'' with ho
  · exact absurd (h'.trans h.symm) h1
  · rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rcases h'' with rfl | rfl <;>
      first | rfl | exact absurd rfl h1 | exact absurd rfl h2

namespace FrameInv

variable {Z T : Fin n → ℝ × ℝ}

/-- Nobody has a move left. -/
theorem idle (hc : ∃ e : Fin n ≃ Fin n, ∀ j, FCol n (e j) (Z j).1) : FrameInv n Z Z where
  cols := hc.imp fun _ h j => ⟨h j, h j⟩
  rise _ _ := by linarith
  flat _ _ _ _ := rfl
  still _ _ _ _ _ := rfl
  high _ _ _ h := .inr ⟨fun _ _ => rfl, h.elim id id⟩
  why _ _ _ _ h := absurd rfl h

theorem lead_inj (h : FrameInv n Z T) (hn : 5 ≤ n) {l l' : Fin n} {b : ℝ} (h1 : Lead n Z l b)
    (h2 : Lead n Z l' b) : l = l' := by
  obtain ⟨e, he⟩ := h.cols
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide hn h1.1 h1.2
  have a := (he l).1.index hn hc
  have c := (he l').1.index hn (.inl ⟨h1.1, h2.2⟩)
  exact e.injective (Fin.ext (a.trans c.symm))

theorem lead_three (h : FrameInv n Z T) (hn : 5 ≤ n) {x y z : Fin n} {a b c : ℝ} (hx : Lead n Z x a)
    (hy : Lead n Z y b) (hz : Lead n Z z c) (h1 : x ≠ y) (h2 : z ≠ y) : x = z := by
  have e : a = c := base_three hy.1 hx.1 hz.1
    (fun e => h1 (h.lead_inj hn hx (e ▸ hy))) (fun e => h2 (h.lead_inj hn hz (e ▸ hy)))
  subst e
  exact h.lead_inj hn hx hz

theorem wideT (h : FrameInv n Z T) (hn : 5 ≤ n) {l : Fin n} {b : ℝ} (hl : Lead n Z l b) :
    Wide (T l).1 b := by
  obtain ⟨e, he⟩ := h.cols
  exact fcol_wide_iff hn (he l).1 (he l).2 hl.1 hl.2

/-- Followers move vertically. -/
theorem vert (h : FrameInv n Z T) {j : Fin n} (hj : Inner n (Z j).1) : (T j).1 = (Z j).1 := by
  obtain ⟨e, he⟩ := h.cols
  exact fcol_inner_eq (he j).1 (he j).2 hj

/-- **One robot advances towards its target.** -/
theorem move (h : FrameInv n Z T) (hn : 5 ≤ n) {i : Fin n} {Z' : Fin n → ℝ × ℝ} {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hZ : ∀ j, j ≠ i → Z' j = Z j) (e1 : (Z' i).1 = (Z i).1 + β * ((T i).1 - (Z i).1))
    (e2 : (Z' i).2 = (Z i).2 + β * ((T i).2 - (Z i).2)) : FrameInv n Z' T := by
  obtain ⟨e, he⟩ := h.cols
  have hc' : ∀ j, FCol n (e j) (Z' j).1 := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [e1]; exact fcol_conv (he j).1 (he j).2 h0 h1
    · rw [hZ j hj]; exact (he j).1
  have hI : ∀ j, Inner n (Z' j).1 → Inner n (Z j).1 := fun j => fcol_inner hn (hc' j) (he j).1
  have hL : ∀ l b, Lead n Z' l b ↔ Lead n Z l b := fun l b =>
    ⟨fun h => ⟨h.1, fcol_wide_iff hn (hc' l) (he l).1 h.1 h.2⟩,
      fun h => ⟨h.1, fcol_wide_iff hn (he l).1 (hc' l) h.1 h.2⟩⟩
  have hsame : T i = Z i → Z' i = Z i := fun ht => Prod.ext (by rw [e1, ht]; ring) (by rw [e2, ht]; ring)
  -- if the leader `i` is at `1/2` after the move, it has not moved, or it has arrived
  have arr : ∀ b, Lead n Z i b → |(Z' i).1 - b| = 1 / 2 →
      Z' i = Z i ∨ (|(Z i).1 - b| ≠ 1 / 2 ∧ |(T i).1 - b| = 1 / 2 ∧ Z' i = T i) := by
    intro b hb ho
    by_cases hz : |(Z i).1 - b| = 1 / 2
    · left
      have hf := h.flat i b hb (.inl hz)
      by_cases ht : |(T i).1 - b| = 1 / 2
      · exact hsame (Prod.ext (h.still i b hb hz ht) hf)
      · -- from `1/2` to a nearer target
        have hrev : |(T i).1 + (1 - β) * ((Z i).1 - (T i).1) - b| = 1 / 2 := by
          rw [← ho, e1]; congr 1; ring
        obtain ⟨-, hβ⟩ := conv_half (h.wideT hn hb).abs hb.2.abs (by linarith) (by linarith) hrev ht
        have : β = 0 := by linarith
        subst this
        exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)
    · right
      rw [e1] at ho
      obtain ⟨a, rfl⟩ := conv_half hb.2.abs (h.wideT hn hb).abs h0 h1 ho hz
      exact ⟨hz, a, Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)⟩
  have hght : ∀ b, Lead n Z i b → (|(Z' i).1 - b| = 1 / 2 ∨ |(T i).1 - b| = 1 / 2) →
      (|(Z i).1 - b| = 1 / 2 ∨ |(T i).1 - b| = 1 / 2) ∧ (Z' i).2 = (Z i).2 := by
    intro b hb ho
    have ho' : |(Z i).1 - b| = 1 / 2 ∨ |(T i).1 - b| = 1 / 2 := by
      rcases ho with ho | ho
      · rcases arr b hb ho with a | ⟨-, a, -⟩
        · rw [a] at ho; exact .inl ho
        · exact .inr a
      · exact .inr ho
    exact ⟨ho', by rw [e2, h.flat i b hb ho']; ring⟩
  -- followers
  have foll : ∀ v : ℝ, (∀ j, Inner n (Z j).1 → (Z j).2 + 1 / 2 ≤ v ∧ (T j).2 + 1 / 2 ≤ v) →
      ∀ j, Inner n (Z' j).1 → (Z' j).2 + 1 / 2 ≤ v ∧ (T j).2 + 1 / 2 ≤ v := by
    intro v hv j hj
    have := hv j (hI j hj)
    refine ⟨?_, this.2⟩
    by_cases hji : j = i
    · subst hji; rw [e2]; nlinarith [this.1, this.2]
    · rw [hZ j hji]; exact this.1
  have stat : (∀ j, Inner n (Z j).1 → T j = Z j) → ∀ j, Inner n (Z' j).1 → Z' j = Z j := by
    intro hs j hj
    by_cases hji : j = i
    · subst hji; exact hsame (hs j (hI j hj))
    · exact hZ j hji
  have hI' : ∀ j, Inner n (Z j).1 → Inner n (Z' j).1 := fun j => fcol_inner hn (he j).1 (hc' j)
  refine ⟨⟨e, fun j => ⟨hc' j, (he j).2⟩⟩, fun j hj => ?_, fun l b hl ho => ?_, fun l b hl hz ht => ?_,
    fun l b hl ho => ?_, fun l b hl ho hne => ?_⟩
  · have := h.rise j (hI j hj)
    by_cases hji : j = i
    · subst hji; rw [e2]; nlinarith
    · rwa [hZ j hji]
  · rw [hL] at hl
    by_cases hli : l = i
    · subst hli
      obtain ⟨a, c⟩ := hght b hl ho
      rw [c]; exact h.flat l b hl a
    · rw [hZ l hli] at ho ⊢; exact h.flat l b hl ho
  · rw [hL] at hl
    by_cases hli : l = i
    · subst hli
      rcases arr b hl hz with a | ⟨-, -, a⟩
      · rw [a] at hz ⊢; exact h.still l b hl hz ht
      · rw [a]
    · rw [hZ l hli] at hz ⊢; exact h.still l b hl hz ht
  · rw [hL] at hl
    have key : (|(Z l).1 - b| = 1 / 2 ∨ |(T l).1 - b| = 1 / 2) ∧ (Z' l).2 = (Z l).2 := by
      by_cases hli : l = i
      · subst hli; exact hght b hl ho
      · rw [hZ l hli] at ho ⊢; exact ⟨ho, rfl⟩
    rw [key.2]
    rcases h.high l b hl key.1 with a | ⟨a, c⟩
    · exact .inl (foll _ a)
    · refine .inr ⟨fun j hj => (a j (hI j hj)).trans (stat a j hj).symm, ?_⟩
      by_cases hli : l = i
      · subst hli
        rcases ho with ho | ho
        · exact ho
        · have : T l = Z l := Prod.ext (h.still l b hl c ho) (h.flat l b hl (.inl c))
          rw [hsame this]; exact c
      · rw [hZ l hli]; exact c
  · rw [hL] at hl
    have hZl : Z' l = Z l := by
      by_cases hli : l = i
      · subst hli
        rcases arr b hl ho with a | ⟨-, -, a⟩
        · exact a
        · exact absurd a.symm hne
      · exact hZ l hli
    rw [hZl] at ho hne ⊢
    rcases h.why l b hl ho hne with ⟨⟨l', b', hl', hll, ho', hlt, hT⟩, hf⟩ | ⟨a, ⟨j, hj, hj'⟩, hall⟩
    · have : Z' l' = Z l' := by
        by_cases hli : l' = i
        · subst hli; exact hsame hT
        · exact hZ l' hli
      exact .inl ⟨⟨l', b', (hL _ _).2 hl', hll, by rwa [this], by rwa [this], by rw [this, hT]⟩, foll _ hf⟩
    · refine .inr ⟨fun k hk => (a k (hI k hk)).trans (stat a k hk).symm,
        ⟨j, hI' j hj, by rwa [stat a j (hI' j hj)]⟩, fun hA => ?_⟩
      obtain ⟨k, hk, hk'⟩ := hall fun l' b' hl' => by
        have hA' := hA l' b' ((hL _ _).2 hl')
        by_cases hli : l' = i
        · subst hli
          rcases arr b' hl' hA'.1 with c | ⟨y, c, d⟩
          · rwa [c] at hA'
          · -- the other leader arrives at `1/2`: then it is high, against the follower `j`
            have hq := (hght b' hl' (.inr c)).2
            rcases h.high l' b' hl' (.inr c) with x | ⟨-, x⟩
            · have := (x j hj).1
              rw [hq] at hA'
              linarith [hA'.2]
            · exact absurd x y
        · rwa [hZ l' hli] at hA'
      exact ⟨k, hI' k hk, by rwa [stat a k (hI' k hk)]⟩

/-- What robot `i` sees. -/
structure Sees {m : ℕ} (Z : Fin n → ℝ × ℝ) (i : Fin n) (Q : GridView m) : Prop where
  pts_iff : ∀ x, x ∈ pts Q (Z i).1 ↔ ∃ j, x = ((Z j).1, (Z j).2 - (Z i).2)
  mem : ∀ q ∈ Q, ∃ j, j ≠ i ∧ q.1 = ((Z j).1, (Z j).2 - (Z i).2)
  ex : ∀ j, j ≠ i → ∃ q ∈ Q, q.1 = ((Z j).1, (Z j).2 - (Z i).2)

theorem Sees.high_iff {m : ℕ} {i : Fin n} {Q : GridView m} (s : Sees Z i Q) (v : ℝ) :
    High n (pts Q (Z i).1) v ↔ ∀ j, Inner n (Z j).1 → (Z j).2 + 1 / 2 ≤ (Z i).2 + v := by
  constructor
  · intro h j hj
    have := h _ ((s.pts_iff _).2 ⟨j, rfl⟩) hj
    simp only at this; linarith
  · intro h x hx hi
    obtain ⟨j, rfl⟩ := (s.pts_iff _).1 hx
    have := h j hi
    simp only; linarith

theorem Sees.higher {m : ℕ} {i : Fin n} {Q : GridView m} (s : Sees Z i Q) {v : ℝ}
    (h : Higher n (pts Q (Z i).1) v) : ∀ j, Inner n (Z j).1 → (Z j).2 + 1 ≤ (Z i).2 + v := by
  intro j hj
  have := h _ ((s.pts_iff _).2 ⟨j, rfl⟩) hj
  simp only at this; linarith

variable {m : ℕ} {Q : GridView m} {T' : Fin n → ℝ × ℝ} {β : ℝ} {t : ℝ × ℝ} {i : Fin n}

/-- **A follower looks.** -/
theorem look_foll (h : FrameInv n Z T) (hi : T i = Z i) (hI : Inner n (Z i).1)
    (s : Sees Z i Q) (hm : FollMove n Q (Z i).1 t) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hT : ∀ j, j ≠ i → T' j = T j) (e1 : (T' i).1 = (Z i).1 + β * (t.1 - (Z i).1))
    (e2 : (T' i).2 = (Z i).2 + β * t.2) : FrameInv n Z T' := by
  have e1' : (T' i).1 = (Z i).1 := by rw [e1, hm.vert]; ring
  by_cases hout : ∃ l b, Lead n Z l b ∧ |(Z l).1 - b| = 1 / 2
  · obtain ⟨l, b, hl, ho⟩ := hout
    have ht := hm.wait fun ht => by
      have := ht _ ((s.pts_iff _).2 ⟨l, rfl⟩) b hl.1 hl.2
      unfold Near at this
      simp only at this
      rw [ho] at this; norm_num at this
    have : T' = T := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [hi]; exact Prod.ext e1' (by rw [e2, ht]; ring)
      · exact hT j hj
    rwa [this]
  push Not at hout
  have hli : ∀ l b, Lead n Z l b → l ≠ i := by
    rintro l b hl rfl; exact hI b hl.1 hl.2
  obtain ⟨e, he⟩ := h.cols
  refine ⟨⟨e, fun j => ⟨(he j).1, ?_⟩⟩, fun j hj => ?_, fun l b hl ho => ?_, fun l b hl hz _ => ?_,
    fun l b hl ho => ?_, fun l b hl ho _ => absurd ho (hout l b hl)⟩
  · by_cases hj : j = i
    · subst hj; rw [e1']; exact (he j).1
    · rw [hT j hj]; exact (he j).2
  · by_cases hji : j = i
    · subst hji; rw [e2]; nlinarith [hm.low]
    · rw [hT j hji]; exact h.rise j hj
  · rw [hT l (hli l b hl)] at ho ⊢; exact h.flat l b hl ho
  · exact absurd hz (hout l b hl)
  · rw [hT l (hli l b hl)] at ho
    rcases h.high l b hl ho with a | ⟨-, a⟩
    · refine .inl fun j hj => ⟨(a j hj).1, ?_⟩
      by_cases hji : j = i
      · subst hji
        obtain ⟨q, hq, hq1⟩ := s.ex l (hli l b hl)
        have hc := hm.cap b hl.1 q hq (by rw [hq1]; exact hl.2)
          (by rw [hq1, s.high_iff]; intro k hk; simp only; linarith [(a k hk).1])
        rw [hq1] at hc
        simp only at hc
        have := (a j hj).1
        rw [e2]
        rcases hc with hc | hc <;> nlinarith
      · rw [hT j hji]; exact (a j hj).2
    · exact absurd a (hout l b hl)

/-- **A leader looks**, in a frame whose break is not complete. -/
theorem look_lead (h : FrameInv n Z T) (hn : 5 ≤ n) {b : ℝ} (hi : T i = Z i) (hl : Lead n Z i b)
    (s : Sees Z i Q) (hm : LeadMove n Q b (Z i).1 t)
    (hB : ¬ ∀ l b, Lead n Z l b → |(Z l).1 - b| = 1 / 2 ∧ ∀ j, (Z j).2 ≤ (Z l).2)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hT : ∀ j, j ≠ i → T' j = T j)
    (e1 : (T' i).1 = (Z i).1 + β * (t.1 - (Z i).1)) (e2 : (T' i).2 = (Z i).2 + β * t.2) :
    FrameInv n Z T' := by
  have hni : ∀ j, Inner n (Z j).1 → j ≠ i := by rintro j hj rfl; exact hj b hl.1 hl.2
  have hb : ∀ b', Lead n Z i b' → b' = b := fun b' h' => wide_unique hn h'.1 hl.1 h'.2 hl.2
  obtain ⟨e, he⟩ := h.cols
  -- a target at `1/2` from a place that is nearer
  have go : |(Z i).1 - b| ≠ 1 / 2 → |(T' i).1 - b| = 1 / 2 → t.2 = 0 ∧
      (Higher n (pts Q (Z i).1) 0 ∨ ∃ l ∈ Q, Gone n b l ∧ l.1.2 = 0 ∧ High n (pts Q (Z i).1) 0) := by
    intro hz ho
    rw [e1] at ho
    exact hm.out (conv_half hl.2.abs hm.wide.abs h0 h1 ho hz).1 hz
  have back : |(Z i).1 - b| = 1 / 2 → t.2 = 0 ∧ (|(T' i).1 - b| = 1 / 2 → (T' i).1 = (Z i).1) := by
    intro hz
    rcases hm.back hz with e | ⟨e, -⟩
    · exact ⟨by rw [e], fun _ => by rw [e1, e]; ring⟩
    · refine ⟨by rw [e], fun ho => ?_⟩
      have : (T' i).1 - b = (1 - β) * ((Z i).1 - b) := by rw [e1, e]; ring
      rw [this, abs_mul, hz, abs_of_nonneg (by linarith)] at ho
      rw [e1, show β = 0 by linarith]; ring
  have gone : ∀ q ∈ Q, Gone n b q → ∃ l' b', Lead n Z l' b' ∧ l' ≠ i ∧ |(Z l').1 - b'| = 1 / 2 ∧
      q.1.2 = (Z l').2 - (Z i).2 := by
    rintro q hq ⟨b', hb', -, hw, ho⟩
    obtain ⟨j, hj, e⟩ := s.mem q hq
    rw [e] at hw ho ⊢
    exact ⟨j, b', ⟨hb', hw⟩, hj, ho, rfl⟩
  refine ⟨⟨e, fun j => ⟨(he j).1, ?_⟩⟩, fun j hj => ?_, fun l b' hl' ho => ?_, fun l b' hl' hz ho => ?_,
    fun l b' hl' ho => ?_, fun l b' hl' ho hne => ?_⟩
  · by_cases hj : j = i
    · subst hj
      obtain ⟨k, -, hk, hc⟩ := fcol_of_wide hn hl.1 hl.2
      rw [(he j).1.index hn hc]
      refine .inl ⟨hk ▸ hl.1, ?_⟩
      rw [← hk, e1]; exact wide_conv hl.2 hm.wide h0 h1
    · rw [hT j hj]; exact (he j).2
  · rw [hT j (hni j hj)]; exact h.rise j hj
  · by_cases hli : l = i
    · subst hli
      obtain rfl := hb b' hl'
      have : t.2 = 0 := by
        by_cases hz : |(Z l).1 - b'| = 1 / 2
        · exact (back hz).1
        · exact (go hz (ho.resolve_left hz)).1
      rw [e2, this]; ring
    · rw [hT l hli] at ho ⊢; exact h.flat l b' hl' ho
  · by_cases hli : l = i
    · subst hli
      obtain rfl := hb b' hl'
      exact (back hz).2 ho
    · rw [hT l hli] at ho ⊢; exact h.still l b' hl' hz ho
  · have old : (∀ j, Inner n (Z j).1 → (Z j).2 + 1 / 2 ≤ (Z l).2 ∧ (T j).2 + 1 / 2 ≤ (Z l).2) ∨
        ((∀ j, Inner n (Z j).1 → T j = Z j) ∧ |(Z l).1 - b'| = 1 / 2) := by
      by_cases hli : l = i
      · subst hli
        obtain rfl := hb b' hl'
        by_cases hz : |(Z l).1 - b'| = 1 / 2
        · exact h.high l b' hl' (.inl hz)
        left
        obtain ⟨-, hh | ⟨q, hq, hg, hq0, hh⟩⟩ := go hz (ho.resolve_left hz)
        · intro j hj
          have := s.higher hh j hj
          have := h.rise j hj
          constructor <;> linarith
        · rw [s.high_iff] at hh
          obtain ⟨l', b'', hl'', -, ho', e⟩ := gone q hq hg
          have e : (Z l').2 = (Z l).2 := by linarith
          rcases h.high l' b'' hl'' (.inl ho') with a | ⟨a, -⟩
          · rw [e] at a; exact a
          · intro j hj
            have := hh j hj
            rw [a j hj]; constructor <;> linarith
      · rw [hT l hli] at ho; exact h.high l b' hl' ho
    rcases old with a | ⟨a, c⟩
    · exact .inl fun j hj => by rw [hT j (hni j hj)]; exact a j hj
    · exact .inr ⟨fun j hj => by rw [hT j (hni j hj)]; exact a j hj, c⟩
  · by_cases hli : l = i
    · subst hli
      obtain rfl := hb b' hl'
      have hht := h.high l b' hl' (.inl ho)
      by_cases hH : ∀ j, Inner n (Z j).1 → (Z j).2 + 1 / 2 ≤ (Z l).2
      · left
        have hq : ∃ q ∈ Q, Gone n b' q ∧ 0 < q.1.2 := by
          rcases hm.back ho with a | ⟨-, a | a⟩
          · exact absurd (Prod.ext (by rw [e1, a]; ring) (by rw [e2, a]; ring)) hne
          · exact absurd ((s.high_iff 0).2 fun j hj => by linarith [hH j hj]) a
          · exact a
        obtain ⟨q, hq, hg, hpos⟩ := hq
        obtain ⟨l', b'', hl'', hll, ho', e⟩ := gone q hq hg
        rw [e] at hpos
        refine ⟨⟨l', b'', hl'', hll, ho', by linarith, ?_⟩, fun j hj => ?_⟩
        · rw [hT l' hll]
          by_contra hne'
          rcases h.why l' b'' hl'' ho' hne' with ⟨⟨k, c, hk, hkl, -, hlt, -⟩, -⟩ | ⟨-, ⟨j, hj, hlt⟩, -⟩
          · have := h.lead_three hn hl' hl'' hk (Ne.symm hll) hkl
            subst this; linarith
          · linarith [hH j hj]
        · refine ⟨hH j hj, ?_⟩
          rw [hT j (hni j hj)]
          rcases hht with a | ⟨a, -⟩
          · exact (a j hj).2
          · rw [a j hj]; exact hH j hj
      · right
        obtain ⟨a, -⟩ := hht.resolve_left fun a => hH fun j hj => (a j hj).1
        push Not at hH
        refine ⟨fun j hj => by rw [hT j (hni j hj)]; exact a j hj, hH, fun hA => ?_⟩
        by_contra hno
        push Not at hno
        refine hB fun k c hk => ⟨(hA k c hk).1, fun j => ?_⟩
        rw [(hA k c hk).2]
        rcases lead_or_inner (Z := Z) j with hj | ⟨d, hd⟩
        · exact hno j hj
        · exact (hA j d hd).2.le
    · rw [hT l hli] at hne
      rcases h.why l b' hl' ho hne with ⟨⟨l', b'', hl'', hll, ho', hlt, hTl⟩, hf⟩ | ⟨a, c, d⟩
      · left
        obtain rfl : i = l' := h.lead_three hn hl hl' hl'' (Ne.symm hli) hll
        obtain rfl := hb b'' hl''
        refine ⟨⟨i, b'', hl'', hll, ho', hlt, ?_⟩, fun j hj => by rw [hT j (hni j hj)]; exact hf j hj⟩
        rcases hm.back ho' with a | ⟨-, a | ⟨q, hq, hg, hpos⟩⟩
        · exact Prod.ext (by rw [e1, a]; ring) (by rw [e2, a]; ring)
        · exact absurd ((s.high_iff 0).2 fun j hj => by linarith [(hf j hj).1]) a
        · obtain ⟨k, c, hk, hki, -, e⟩ := gone q hq hg
          have := h.lead_three hn hl' hl'' hk (Ne.symm hll) hki
          subst this
          rw [e] at hpos; linarith
      · exact .inr ⟨fun j hj => by rw [hT j (hni j hj)]; exact a j hj, c, d⟩

/-- **When the break is complete, no leader has a move left**, and every target of a follower is at most at
the height of the leaders; a follower that is not `1/2` below them has no move left either. -/
theorem broken (h : FrameInv n Z T)
    (hB : ∀ l b, Lead n Z l b → |(Z l).1 - b| = 1 / 2 ∧ ∀ j, (Z j).2 ≤ (Z l).2) :
    (∀ l b, Lead n Z l b → T l = Z l) ∧ ∀ l b, Lead n Z l b → ∀ j, T j = Z j ∨
      ((T j).1 = (Z j).1 ∧ (Z j).2 < (Z l).2 ∧ (T j).2 < (Z l).2) := by
  have hL : ∀ l b, Lead n Z l b → T l = Z l := by
    intro l b hl
    by_contra hne
    rcases h.why l b hl (hB l b hl).1 hne with ⟨⟨l', b', hl', -, -, hlt, -⟩, -⟩ | ⟨-, -, d⟩
    · linarith [(hB l b hl).2 l']
    · obtain ⟨j, -, hj⟩ := d fun l' b' hl' =>
        ⟨(hB l' b' hl').1, le_antisymm ((hB l b hl).2 l') ((hB l' b' hl').2 l)⟩
      linarith [(hB l b hl).2 j]
  refine ⟨hL, fun l b hl j => ?_⟩
  rcases lead_or_inner (Z := Z) j with hj | ⟨d, hd⟩
  · rcases h.high l b hl (.inl (hB l b hl).1) with a | ⟨a, -⟩
    · exact .inr ⟨h.vert hj, by linarith [(a j hj).1], by linarith [(a j hj).2]⟩
    · exact .inl (a j hj)
  · exact .inl (hL j d hd)

end FrameInv

end inv

/-! ## One *Look*, for every world -/

section look

variable {n m : ℕ}

/-- What robot `i` sees, in terms of all robots. -/
structure ViewOf (p : Fin n → P) (c : Fin n → Fin m) (i : Fin n) (O : Seen m) : Prop where
  mem : ∀ q, q ∈ O ↔ ∃ j, j ≠ i ∧ q = (p j, c j)
  pos_eq : pos (p i) O = Finset.univ.image p
  card : O.card + 1 = n
  pal_iff : (pal O).card ≤ 1 ↔ ∀ a b, c a = c b
  shared : Shared (p i) O ↔ SharedIn p
  row : AllRow (p i) O ↔ ∀ a b, p a 1 = p b 1

theorem viewOf {p : Fin n → P} {c : Fin n → Fin m} (hp : Function.Injective p)
    (hc : ∀ i, ∃ j, j ≠ i ∧ c j = c i) (i : Fin n) :
    ViewOf p c i (othersOf (fun j => (p j, c j)) i) := by
  have hm : ∀ q, q ∈ othersOf (fun j => (p j, c j)) i ↔ ∃ j, j ≠ i ∧ q = (p j, c j) := by
    intro q
    rw [Columns.mem_othersOf]
    exact ⟨fun ⟨j, a, b⟩ => ⟨j, a, b.symm⟩, fun ⟨j, a, b⟩ => ⟨j, a, b.symm⟩⟩
  generalize othersOf (fun j => (p j, c j)) i = O at hm
  have hpos : pos (p i) O = Finset.univ.image p := by
    ext q
    unfold pos
    rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨q', hq', rfl⟩)
      · exact ⟨i, Finset.mem_univ _, rfl⟩
      · obtain ⟨k, -, rfl⟩ := (hm _).1 hq'
        exact ⟨k, Finset.mem_univ _, rfl⟩
    · rintro ⟨k, -, rfl⟩
      by_cases hk : k = i
      · exact .inl (by rw [hk])
      · exact .inr ⟨(p k, c k), (hm _).2 ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨hm, hpos, ?_, ?_, ?_, ?_⟩
  · have h1 : (pos (p i) O).card = O.card + 1 := by
      unfold pos
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
      · intro a ha b hb hab
        obtain ⟨u, -, rfl⟩ := (hm _).1 (Finset.mem_coe.1 ha)
        obtain ⟨v, -, rfl⟩ := (hm _).1 (Finset.mem_coe.1 hb)
        rw [hp hab]
      · rw [Finset.mem_image]
        rintro ⟨q, hq, h⟩
        obtain ⟨u, hu, rfl⟩ := (hm _).1 hq
        exact hu (hp h)
    rw [← h1, hpos, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  · have hmc : ∀ k, c k ∈ pal O := by
      intro k
      unfold pal
      rw [Finset.mem_image]
      by_cases hk : k = i
      · obtain ⟨j, hj, hjc⟩ := hc i
        exact ⟨(p j, c j), (hm _).2 ⟨j, hj, rfl⟩, by rw [hk]; exact hjc⟩
      · exact ⟨(p k, c k), (hm _).2 ⟨k, hk, rfl⟩, rfl⟩
    rw [Finset.card_le_one]
    constructor
    · exact fun h a b => h _ (hmc a) _ (hmc b)
    · intro h a ha b hb
      unfold pal at ha hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨u, -, rfl⟩ := (hm _).1 hq
      obtain ⟨v, -, rfl⟩ := (hm _).1 hq'
      exact h u v
  · unfold Shared
    rw [hpos]
    constructor
    · rintro ⟨a, ha, b, hb, hab, h⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨u, v, fun e => hab (by rw [e]), h⟩
    · rintro ⟨u, v, huv, h⟩
      exact ⟨p u, Finset.mem_image_of_mem _ (Finset.mem_univ _), p v,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), fun e => huv (hp e), h⟩
  · constructor
    · intro h
      have key : ∀ j, p j 1 = p i 1 := fun j => by
        by_cases hj : j = i
        · rw [hj]
        · exact h (p j, c j) ((hm _).2 ⟨j, hj, rfl⟩)
      exact fun a b => (key a).trans (key b).symm
    · rintro h q hq
      obtain ⟨j, -, rfl⟩ := (hm _).1 hq
      exact h j i

variable {δ : ℝ} {w : SepWorld}

/-- **What a robot aims at after a *Look***: a point between its place and the destination `D` of the
rules; `D` is its own place if no rule applies (`Waits`). -/
theorem stop_spec {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (β : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (∀ k, stopBy program δ adv (fun j => (p j, w.1.col j)) i k = p i k + β * (D k - p i k)) ∧
      (Step σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) D ∨
        (Waits (p i) (othersOf (fun j => (p j, w.1.col j)) i) ∧ D = p i)) := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  obtain ⟨β, h0, h1, hb⟩ := Pre.seg hmv.1
  exact ⟨_, _, β, hσ, h0, h1, hb, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

end look

/-! ## Frames in the plane -/

section units

variable {n : ℕ} {α c : ℝ} {p g : Fin n → P}

/-- The places in grid units. -/
def inUnits (α c : ℝ) (p : Fin n → P) (j : Fin n) : ℝ × ℝ := unit α c 0 (p j)

theorem iu1 (α c : ℝ) (p : Fin n → P) (j : Fin n) : (inUnits α c p j).1 = (p j 0 - c) / α := rfl
theorem iu2 (α c : ℝ) (p : Fin n → P) (j : Fin n) : (inUnits α c p j).2 = p j 1 / α := by
  unfold inUnits unit; simp

theorem isFrame_iff : IsFrame n α c (Finset.univ.image p) ↔
    0 < α ∧ ∀ i < n, ∃ j, FCol n i ((p j 0 - c) / α) := by
  unfold IsFrame
  refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨p j, Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩

theorem isFrame_of_cols (hα : 0 < α) (h : ∃ e : Fin n ≃ Fin n, ∀ j, FCol n (e j) (inUnits α c p j).1) :
    IsFrame n α c (Finset.univ.image p) := by
  obtain ⟨e, he⟩ := h
  refine isFrame_iff.2 ⟨hα, fun i hi => ⟨e.symm ⟨i, hi⟩, ?_⟩⟩
  have := he (e.symm ⟨i, hi⟩)
  rwa [e.apply_symm_apply] at this

/-- All leaders are at `1/2` and at the greatest height. -/
def AllOut (n : ℕ) (Z : Fin n → ℝ × ℝ) : Prop :=
  ∀ l b, Lead n Z l b → |(Z l).1 - b| = 1 / 2 ∧ ∀ j, (Z j).2 ≤ (Z l).2

theorem broken_iff (hα : 0 < α) :
    Broken n α c (Finset.univ.image p) ↔ AllOut n (inUnits α c p) := by
  unfold Broken AllOut
  constructor
  · intro h l b hl
    obtain ⟨a, d⟩ := h (p l) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) b hl.1 hl.2
    refine ⟨a, fun j => ?_⟩
    rw [iu2, iu2, div_le_div_iff_of_pos_right hα]
    exact d _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro h q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨a, d⟩ := h l b ⟨hb, hw⟩
    refine ⟨a, fun q hq => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have := d j
    rwa [iu2, iu2, div_le_div_iff_of_pos_right hα] at this

/-- The robots are on one row and not equidistant: the row is unfinished. -/
def Uneven (n : ℕ) (p : Fin n → P) : Prop :=
  (∀ a b, p a 1 = p b 1) ∧ ¬ ∃ α c, Equi n α c (Finset.univ.image p)

theorem sees_of {m : ℕ} {col : Fin n → Fin m} {i : Fin n} {O : Seen m} (hv : ViewOf p col i O) :
    (unitView α c (p i 1) O).image Prod.snd ⊆ pal O ∧
      FrameInv.Sees (inUnits α c p) i (unitView α c (p i 1) O) := by
  have hu : ∀ j, unit α c (p i 1) (p j) =
      ((inUnits α c p j).1, (inUnits α c p j).2 - (inUnits α c p i).2) := by
    intro j
    rw [iu1, iu2, iu2]
    unfold unit
    exact Prod.ext rfl (sub_div _ _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold unitView at hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ hq'
  · intro x
    have := pts_unit α c (p i) O
    change pts (unitView α c (p i 1) O) (inUnits α c p i).1 = _ at this
    rw [this, hv.pos_eq, Finset.image_image, Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨j, hu j⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, hu j⟩
  · intro q hq
    unfold unitView at hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq'
    exact ⟨j, hj, hu j⟩
  · intro j hj
    exact ⟨_, Finset.mem_image_of_mem _ ((hv.mem _).2 ⟨j, hj, rfl⟩), hu j⟩

end units

/-! ## No two targets cross -/

/-- Places and targets of two robots are in the same order. -/
def Apart {n : ℕ} (p g : Fin n → P) : Prop :=
  ∀ i j, p i 0 < p j 0 → g i 0 < p j 0 ∧ p i 0 < g j 0 ∧ g i 0 < g j 0

/-- One robot advances towards its target. -/
theorem Apart.step {n : ℕ} {p g p' : Fin n → P} (h : Apart p g) {i : Fin n} {q : P}
    (hq : q ∈ segment ℝ (p i) (g i)) (hp : p' = Function.update p i q) {a b : Fin n}
    (hab : p a 0 < p b 0) : p' a 0 < p' b 0 := by
  obtain ⟨β, h0, h1, e⟩ := Pre.seg hq
  obtain ⟨x, y, -⟩ := h a b hab
  subst hp
  by_cases ha : a = i
  · subst ha
    have hb : b ≠ a := fun e => by rw [e] at hab; exact lt_irrefl _ hab
    rw [Function.update_self, Function.update_of_ne hb, e 0]
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hab), mul_nonneg h0 (sub_pos.2 x).le]
  · rw [Function.update_of_ne ha]
    by_cases hb : b = i
    · subst hb
      rw [Function.update_self, e 0]
      rcases h1.eq_or_lt with rfl | h1
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hab), mul_nonneg h0 (sub_pos.2 y).le]
    · rwa [Function.update_of_ne hb]

theorem Apart.inj {n : ℕ} {p g p' : Fin n → P} (h : Apart p g) (hx : Function.Injective fun i => p i 0)
    {i : Fin n} {q : P} (hq : q ∈ segment ℝ (p i) (g i)) (hp : p' = Function.update p i q) :
    Function.Injective fun i => p' i 0 := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (hx e) : p a 0 ≠ p b 0) with hl | hl
  · exact absurd hab (h.step hq hp hl).ne
  · exact absurd hab (h.step hq hp hl).ne'

theorem apart_of_vert {n : ℕ} {p g : Fin n → P} (h : ∀ i, g i 0 = p i 0) : Apart p g :=
  fun i j hij => by rw [h i, h j]; exact ⟨hij, hij, hij⟩

theorem FrameInv.apart {n : ℕ} {α c : ℝ} {p g : Fin n → P} (hn : 5 ≤ n) (hα : 0 < α)
    (h : FrameInv n (inUnits α c p) (inUnits α c g)) : Apart p g := by
  obtain ⟨e, he⟩ := h.cols
  have un : ∀ x y : ℝ, (x - c) / α < (y - c) / α ↔ x < y := fun x y => by
    rw [div_lt_div_iff_of_pos_right hα]; exact sub_lt_sub_iff_right c
  intro i j hij
  have hlt : (e i : ℕ) < e j := by
    rcases lt_trichotomy (e i : ℕ) (e j) with hl | hl | hl
    · exact hl
    · rw [e.injective (Fin.ext hl)] at hij; exact absurd hij (lt_irrefl _)
    · have := (he j).1.lt hn (he i).1 hl
      rw [iu1, iu1, un] at this
      exact absurd hij this.not_gt
  exact ⟨(un _ _).1 ((he i).2.lt hn (he j).1 hlt), (un _ _).1 ((he i).1.lt hn (he j).2 hlt),
    (un _ _).1 ((he i).2.lt hn (he j).2 hlt)⟩

/-! ## The way up -/

/-- **The invariant while all go up**: every target is vertical; a robot is on its way up, not above the
highest robot, or it still has an old move, and place and target are lower than the highest robot; if the places
are a frame, all leaders are at the greatest height, at `1/2` from their bases. -/
structure Up {n : ℕ} (p g : Fin n → P) : Prop where
  vert : ∀ i, g i 0 = p i 0
  top : ∃ k, ∀ j, p j 1 ≤ p k 1 ∧ ((p j 1 ≤ g j 1 ∧ g j 1 ≤ p k 1) ∨ (p j 1 < p k 1 ∧ g j 1 < p k 1))
  out : ∀ α c, IsFrame n α c (Finset.univ.image p) → AllOut n (inUnits α c p)

namespace Up

variable {n : ℕ} {p g : Fin n → P}

/-- A robot at the greatest height has no move left. -/
theorem top_idle (h : Up p g) {l : Fin n} (hl : ∀ j, p j 1 ≤ p l 1) : g l = p l := by
  obtain ⟨k, hk⟩ := h.top
  refine Columns.plane_ext (h.vert l) ?_
  have h1 := hl k
  rcases (hk l).2 with ⟨a, b⟩ | ⟨a, -⟩ <;> linarith

/-- On a row nobody has a move left. -/
theorem row_idle (h : Up p g) (hr : ∀ a b, p a 1 = p b 1) : g = p :=
  funext fun l => h.top_idle fun j => (hr j l).le

theorem le_top (h : Up p g) {l : Fin n} (hl : ∀ j, p j 1 ≤ p l 1) (i : Fin n) : g i 1 ≤ p l 1 := by
  obtain ⟨k, hk⟩ := h.top
  have h1 := hl k
  rcases (hk i).2 with ⟨-, b⟩ | ⟨-, b⟩ <;> linarith

theorem move (h : Up p g) {i : Fin n} {q : P} (hq : q ∈ segment ℝ (p i) (g i)) :
    Up (Function.update p i q) g := by
  obtain ⟨β, h0, h1, e⟩ := Pre.seg hq
  obtain ⟨k, hk⟩ := h.top
  have hx : ∀ j, Function.update p i q j 0 = p j 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, e 0, h.vert]; ring
    · rw [Function.update_of_ne hj]
  have htop : ∀ l, (∀ j, p j 1 ≤ p l 1) → Function.update p i q l = p l := by
    intro l hl
    by_cases hj : l = i
    · subst hj
      rw [Function.update_self]
      have := h.top_idle hl
      exact Columns.plane_ext (by rw [e 0, this]; ring) (by rw [e 1, this]; ring)
    · rw [Function.update_of_ne hj]
  have hkt := htop k fun j => (hk j).1
  have hle : ∀ j, Function.update p i q j 1 ≤ p k 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, e 1]
      rcases hk j with ⟨a, ⟨b, c⟩ | ⟨b, c⟩⟩ <;> nlinarith
    · rw [Function.update_of_ne hj]; exact (hk j).1
  refine ⟨fun j => by rw [hx]; exact h.vert j, ⟨k, fun j => ⟨by rw [hkt]; exact hle j, ?_⟩⟩,
    fun α c hF l b hl => ?_⟩
  · rw [hkt]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, e 1]
      rcases (hk j).2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨by nlinarith, b⟩
      · refine .inr ⟨?_, b⟩
        rcases h1.eq_or_lt with rfl | h1
        · linarith
        · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 a), mul_nonneg h0 (sub_pos.2 b).le]
    · rw [Function.update_of_ne hj]; exact (hk j).2
  · have hF' : IsFrame n α c (Finset.univ.image p) := by
      rw [isFrame_iff] at hF ⊢
      simpa only [hx] using hF
    have hl' : Lead n (inUnits α c p) l b := by
      refine ⟨hl.1, ?_⟩
      have := hl.2
      rwa [iu1, hx] at this
    obtain ⟨a, d⟩ := h.out α c hF' l b hl'
    have hd : ∀ j, p j 1 ≤ p l 1 := fun j => by
      have := d j
      rwa [iu2, iu2, div_le_div_iff_of_pos_right hF.1] at this
    refine ⟨by rw [iu1, hx]; exact a, fun j => ?_⟩
    rw [iu2, iu2, div_le_div_iff_of_pos_right hF.1, htop l hd]
    exact (hle j).trans (hd k)

/-- A robot looks: it goes straight up, not above the highest robot. -/
theorem look (h : Up p g) {i : Fin n} {z : P} (z0 : z 0 = p i 0) (z1 : p i 1 ≤ z 1)
    (hz : ∃ j, z 1 ≤ p j 1) : Up p (Function.update g i z) := by
  obtain ⟨k, hk⟩ := h.top
  refine ⟨fun j => ?_, ⟨k, fun j => ⟨(hk j).1, ?_⟩⟩, h.out⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact z0
    · rw [Function.update_of_ne hj]; exact h.vert j
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      obtain ⟨a, ha⟩ := hz
      exact .inl ⟨z1, ha.trans (hk a).1⟩
    · rw [Function.update_of_ne hj]; exact (hk j).2

/-- **After a complete break all go up.** -/
theorem of_broken (hn : 5 ≤ n) {α c : ℝ} (hα : 0 < α)
    (h : FrameInv n (inUnits α c p) (inUnits α c g)) (hB : AllOut n (inUnits α c p)) : Up p g := by
  have hc : IsFrame n α c (Finset.univ.image p) := isFrame_of_cols hα (h.cols.imp fun _ a j => (a j).1)
  -- there is a leader
  obtain ⟨l, b, hl⟩ : ∃ l b, Lead n (inUnits α c p) l b := by
    obtain ⟨b, hb⟩ : ∃ b, Base n b := by
      unfold Base; split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨_, .inl rfl⟩
    obtain ⟨j, hj, rfl⟩ := base_index (by omega) hb
    obtain ⟨k, hk⟩ := (isFrame_iff.1 hc).2 j hj
    rcases hk with ⟨-, hk⟩ | ⟨a, -⟩
    · exact ⟨k, _, hb, hk⟩
    · exact absurd hb a
  obtain ⟨-, h2⟩ := h.broken hB
  have ht : ∀ j, p j 1 ≤ p l 1 := fun j => by
    have := (hB l b hl).2 j
    rwa [iu2, iu2, div_le_div_iff_of_pos_right hα] at this
  have key : ∀ j, g j 0 = p j 0 ∧ ((p j 1 ≤ g j 1 ∧ g j 1 ≤ p l 1) ∨ (p j 1 < p l 1 ∧ g j 1 < p l 1)) := by
    intro j
    rcases h2 l b hl j with e | ⟨a, d, e⟩
    · have : g j = p j := unit_inj hα e
      rw [this]; exact ⟨rfl, .inl ⟨le_rfl, ht j⟩⟩
    · rw [iu1, iu1, div_left_inj' hα.ne', sub_left_inj] at a
      rw [iu2, iu2, div_lt_div_iff_of_pos_right hα] at d e
      exact ⟨a, .inr ⟨d, e⟩⟩
  refine ⟨fun j => (key j).1, ⟨l, fun j => ⟨ht j, (key j).2⟩⟩, fun α' c' hF => ?_⟩
  have hx : Function.Injective fun i => p i 0 := by
    intro a b hab
    by_contra hne
    have h1 := frame_far hn hc hne
    simp only at hab
    rw [hab, sub_self, abs_zero] at h1
    linarith
  have hcard : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ fun a b e => hx (congrArg (fun q : P => q 0) e),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨rfl, rfl⟩ : α' = α ∧ c' = c :=
    frame_unique (S := Finset.univ.image p) (by rw [hcard]; exact hn) (by rw [hcard]; exact hF)
      (by rw [hcard]; exact hc)
  exact hB

end Up

/-! ## The row -/

/-- The equidistant place number `k` between `L` and `R`. -/
def place (n : ℕ) (L R : ℝ) (k : ℕ) : ℝ := L + (R - L) * (k / ((n : ℝ) - 1))

theorem place_lt {n : ℕ} (hn : 5 ≤ n) {L R : ℝ} (h : L < R) {k k' : ℕ} (hk : k < k') :
    place n L R k < place n L R k' := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) < k' := by exact_mod_cast hk
  unfold place
  have : (k : ℝ) / ((n : ℝ) - 1) < k' / ((n : ℝ) - 1) := div_lt_div_of_pos_right hk' (by linarith)
  nlinarith [mul_lt_mul_of_pos_left this (sub_pos.2 h)]

/-- **The invariant on the row**: every robot is on the way to its equidistant place, and places and
targets of different robots are in one order. -/
structure OnRow {n : ℕ} (p g : Fin n → P) (L R : ℝ) (k : Fin n ≃ Fin n) : Prop where
  lt : L < R
  row : ∀ i j, p i 1 = p j 1
  flat : ∀ i, g i 1 = p i 1
  ord : ∀ i j, k i < k j → p i 0 < p j 0 ∧ g i 0 < p j 0 ∧ p i 0 < g j 0 ∧ g i 0 < g j 0
  way : ∀ i, (p i 0 ≤ g i 0 ∧ g i 0 ≤ place n L R (k i)) ∨ (place n L R (k i) ≤ g i 0 ∧ g i 0 ≤ p i 0)
  left : ∀ i, (k i : ℕ) = 0 → p i 0 = L
  right : ∀ i, (k i : ℕ) = n - 1 → p i 0 = R

namespace OnRow

variable {n : ℕ} {p g : Fin n → P} {L R : ℝ} {k : Fin n ≃ Fin n}

theorem lt_iff (h : OnRow p g L R k) (i j : Fin n) : p i 0 < p j 0 ↔ k i < k j := by
  refine ⟨fun hp => ?_, fun hk => (h.ord i j hk).1⟩
  rcases lt_trichotomy (k i) (k j) with hl | hl | hl
  · exact hl
  · rw [k.injective hl] at hp; exact absurd hp (lt_irrefl _)
  · exact absurd hp (h.ord j i hl).1.not_gt

theorem apart (h : OnRow p g L R k) : Apart p g := fun i j hij => (h.ord i j ((h.lt_iff i j).1 hij)).2

theorem inj (h : OnRow p g L R k) : Function.Injective fun i => p i 0 := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (k.injective e) : k a ≠ k b) with hl | hl
  · exact absurd hab (h.ord a b hl).1.ne
  · exact absurd hab (h.ord b a hl).1.ne'

theorem start (hn : 5 ≤ n) (hx : Function.Injective fun i => p i 0) (hr : ∀ i j, p i 1 = p j 1) :
    ∃ L R k, OnRow p p L R k := by
  let s := Tuple.sort fun i => p i 0
  have hm : Monotone ((fun i => p i 0) ∘ s) := Tuple.monotone_sort _
  have hs : StrictMono ((fun i => p i 0) ∘ s) := hm.strictMono_of_injective (hx.comp s.injective)
  have ho : ∀ i j, s.symm i < s.symm j → p i 0 < p j 0 := fun i j hij => by
    have := hs hij
    simpa using this
  have hl : ∀ i : Fin n, (s.symm i : ℕ) = 0 → p i 0 = p (s ⟨0, by omega⟩) 0 := fun i hi => by
    rw [show (⟨0, by omega⟩ : Fin n) = s.symm i from Fin.ext hi.symm, Equiv.apply_symm_apply]
  have hrr : ∀ i : Fin n, (s.symm i : ℕ) = n - 1 → p i 0 = p (s ⟨n - 1, by omega⟩) 0 := fun i hi => by
    rw [show (⟨n - 1, by omega⟩ : Fin n) = s.symm i from Fin.ext hi.symm, Equiv.apply_symm_apply]
  refine ⟨p (s ⟨0, by omega⟩) 0, p (s ⟨n - 1, by omega⟩) 0, s.symm, ?_, hr, fun _ => rfl,
    fun i j hij => ⟨ho i j hij, ho i j hij, ho i j hij, ho i j hij⟩, fun i => ?_, hl, hrr⟩
  · exact hs (show (⟨0, _⟩ : Fin n) < ⟨n - 1, _⟩ from by rw [Fin.lt_def]; simp only; omega)
  · rcases le_total (p i 0) (place n (p (s ⟨0, by omega⟩) 0) (p (s ⟨n - 1, by omega⟩) 0) (s.symm i)) with h | h
    · exact .inl ⟨le_rfl, h⟩
    · exact .inr ⟨h, le_rfl⟩

theorem move (h : OnRow p g L R k) {i : Fin n} {q : P} (hq : q ∈ segment ℝ (p i) (g i)) :
    OnRow (Function.update p i q) g L R k := by
  obtain ⟨β, h0, h1, e⟩ := Pre.seg hq
  have hy : ∀ j, Function.update p i q j 1 = p j 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, e 1, h.flat]; ring
    · rw [Function.update_of_ne hj]
  have cv : ∀ {x y v : ℝ}, x < v → y < v → x + β * (y - x) < v := by
    intro x y v a b
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 a), mul_nonneg h0 (sub_pos.2 b).le]
  have cv' : ∀ {x y v : ℝ}, v < x → v < y → v < x + β * (y - x) := by
    intro x y v a b
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 a), mul_nonneg h0 (sub_pos.2 b).le]
  have ends : ∀ j, Function.update p i q j 0 = p j 0 ∨ (j = i ∧ Function.update p i q j 0 = q 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact .inr ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hj]; exact .inl rfl
  refine ⟨h.lt, fun a b => by rw [hy, hy]; exact h.row a b, fun a => by rw [hy]; exact h.flat a,
    fun a b hab => ?_, fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨x1, x2, x3, x4⟩ := h.ord a b hab
    refine ⟨h.apart.step hq rfl x1, ?_, ?_, x4⟩
    · rcases ends b with e' | ⟨rfl, e'⟩ <;> rw [e']
      · exact x2
      · rw [e 0]; exact cv' x2 x4
    · rcases ends a with e' | ⟨rfl, e'⟩ <;> rw [e']
      · exact x3
      · rw [e 0]; exact cv x3 x4
  · rcases ends a with e' | ⟨rfl, e'⟩ <;> rw [e']
    · exact h.way a
    · rw [e 0]
      rcases h.way a with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact .inl ⟨by nlinarith, a2⟩
      · exact .inr ⟨a1, by nlinarith⟩
  · have hp := h.left a ha
    have hz : place n L R (k a) = L := by unfold place; rw [ha]; simp
    have hg : g a 0 = p a 0 := by
      rcases h.way a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [hz] at * <;> linarith
    rcases ends a with e' | ⟨rfl, e'⟩ <;> rw [e']
    · exact hp
    · rw [e 0, hg, hp]; ring
  · have hp := h.right a ha
    have hz : place n L R (k a) = R := by
      have hlt := (k a).isLt
      unfold place
      rw [ha, Nat.cast_sub (by omega)]
      by_cases hn1 : n = 1
      · exfalso
        have := h.left a (by omega)
        linarith [h.lt]
      · have : (n : ℝ) - 1 ≠ 0 := by
          intro h'; apply hn1
          have : (n : ℝ) = 1 := by linarith
          exact_mod_cast this
        rw [Nat.cast_one, div_self this]; ring
    have hg : g a 0 = p a 0 := by
      rcases h.way a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [hz] at * <;> linarith
    rcases ends a with e' | ⟨rfl, e'⟩ <;> rw [e']
    · exact hp
    · rw [e 0, hg, hp]; ring

theorem ends (h : OnRow p g L R k) (hn : 5 ≤ n) (i : Fin n) : L ≤ p i 0 ∧ p i 0 ≤ R := by
  constructor
  · have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
    rw [← h.left _ h0]
    by_contra hlt
    have := (h.lt_iff _ _).1 (not_le.1 hlt)
    rw [Fin.lt_def, h0] at this; omega
  · have h0 : ((k (k.symm ⟨n - 1, by omega⟩) : Fin n) : ℕ) = n - 1 := by rw [Equiv.apply_symm_apply]
    rw [← h.right _ h0]
    by_contra hlt
    have := (h.lt_iff _ _).1 (not_le.1 hlt)
    rw [Fin.lt_def, h0] at this
    have := (k i).isLt; omega

/-- The spot of the rule is the equidistant place. -/
theorem spot (h : OnRow p g L R k) (hn : 5 ≤ n) {i : Fin n} {a b : P} {z : ℝ}
    (hab : ∀ q ∈ Finset.univ.image p, a 0 ≤ q 0 ∧ q 0 ≤ b 0) (ha : a ∈ Finset.univ.image p)
    (hb : b ∈ Finset.univ.image p) (hz : IsSpot (Finset.univ.image p) (p i) a b z) :
    z = place n L R (k i) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have mm : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨n - 1, by omega⟩) : Fin n) : ℕ) = n - 1 := by rw [Equiv.apply_symm_apply]
  have ea : a 0 = L := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    refine le_antisymm ?_ (h.ends hn j).1
    rw [← h.left _ h0]; exact (hab _ (mm _)).1
  have eb : b 0 = R := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    refine le_antisymm (h.ends hn j).2 ?_
    rw [← h.right _ h1]; exact (hab _ (mm _)).2
  have hinj : Function.Injective p := fun a b e => h.inj (congrArg (fun q : P => q 0) e)
  have el : leftOf (Finset.univ.image p) (p i 0) = k i := by
    unfold leftOf
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : (Finset.univ.filter fun j => p j 0 < p i 0) = (Finset.Iio (k i)).map k.symm.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.mem_Iio,
        Equiv.symm_symm, h.lt_iff]
    rw [this, Finset.card_map, Fin.card_Iio]
  have er : rightOf (Finset.univ.image p) (p i 0) = n - 1 - k i := by
    unfold rightOf
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : (Finset.univ.filter fun j => p i 0 < p j 0) = (Finset.Ioi (k i)).map k.symm.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.mem_Ioi,
        Equiv.symm_symm, h.lt_iff]
    rw [this, Finset.card_map, Fin.card_Ioi]
  unfold IsSpot at hz
  have hki := (k i).isLt
  rw [el, er, ea, eb, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hz
  unfold place
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  linarith

/-- **A robot looks on an unfinished row** (rule C). -/
theorem look {m : ℕ} {col : Fin n → Fin m} (h : OnRow p g L R k) (hn : 5 ≤ n) {i : Fin n}
    {O : Seen m} (hv : ViewOf p col i O) {D z : P} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hD : Line (p i) O D) (hz : ∀ l, z l = p i l + β * (D l - p i l)) :
    OnRow p (Function.update g i z) L R k := by
  obtain ⟨d1, a, ha, b, hb, hab, s, hs, hD0⟩ := hD
  rw [hv.pos_eq] at ha hb hab hs
  obtain rfl := h.spot hn hab ha hb hs
  have cv : ∀ {x y v : ℝ}, x < v → y < v → x + β * (y - x) < v := by
    intro x y v a b
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 a), mul_nonneg h0 (sub_pos.2 b).le]
  have cv' : ∀ {x y v : ℝ}, v < x → v < y → v < x + β * (y - x) := by
    intro x y v a b
    rcases h1.eq_or_lt with rfl | h1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 a), mul_nonneg h0 (sub_pos.2 b).le]
  -- the destination is on the same side of the places and targets of the others
  have low : ∀ j, k j < k i → p j 0 < D 0 ∧ g j 0 < D 0 := by
    intro j hj
    obtain ⟨x1, x2, -, -⟩ := h.ord j i hj
    rcases hD0 with ⟨-, e⟩ | ⟨hf, e⟩
    · rw [e]; exact ⟨x1, x2⟩
    · rw [e]
      have hp : p j 0 < place n L R (k i) := by
        by_contra hle
        exact hf ⟨(p j, col j), (hv.mem _).2 ⟨j, fun e => by rw [e] at hj; exact lt_irrefl _ hj, rfl⟩,
          mul_nonpos_of_nonpos_of_nonneg (by simp only; linarith) (by simp only; linarith)⟩
      have := place_lt hn h.lt (Fin.lt_def.1 hj)
      refine ⟨hp, ?_⟩
      rcases h.way j with ⟨-, c⟩ | ⟨-, c⟩ <;> linarith
  have high : ∀ j, k i < k j → D 0 < p j 0 ∧ D 0 < g j 0 := by
    intro j hj
    obtain ⟨x1, -, x3, -⟩ := h.ord i j hj
    rcases hD0 with ⟨-, e⟩ | ⟨hf, e⟩
    · rw [e]; exact ⟨x1, x3⟩
    · rw [e]
      have hp : place n L R (k i) < p j 0 := by
        by_contra hle
        exact hf ⟨(p j, col j), (hv.mem _).2 ⟨j, fun e => by rw [e] at hj; exact lt_irrefl _ hj, rfl⟩,
          mul_nonpos_of_nonneg_of_nonpos (by simp only; linarith) (by simp only; linarith)⟩
      have := place_lt hn h.lt (Fin.lt_def.1 hj)
      refine ⟨hp, ?_⟩
      rcases h.way j with ⟨c, -⟩ | ⟨c, -⟩ <;> linarith
  refine ⟨h.lt, h.row, fun j => ?_, fun x y hxy => ?_, fun j => ?_, h.left, h.right⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self, hz 1, d1]; ring
    · rw [Function.update_of_ne hj]; exact h.flat j
  · obtain ⟨x1, x2, x3, x4⟩ := h.ord x y hxy
    by_cases hx : x = i
    · subst hx
      have hy : y ≠ x := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
      rw [Function.update_self, Function.update_of_ne hy, hz 0]
      obtain ⟨a, b⟩ := high y hxy
      exact ⟨x1, cv x1 a, x3, cv x3 b⟩
    · rw [Function.update_of_ne hx]
      by_cases hy : y = i
      · subst hy
        rw [Function.update_self, hz 0]
        obtain ⟨a, b⟩ := low x hxy
        exact ⟨x1, x2, cv' x1 a, cv' x2 b⟩
      · rw [Function.update_of_ne hy]; exact ⟨x1, x2, x3, x4⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hz 0]
      rcases hD0 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · rw [sub_self, mul_zero, add_zero]
        rcases le_total (p j 0) (place n L R (k j)) with h | h
        · exact .inl ⟨le_rfl, h⟩
        · exact .inr ⟨h, le_rfl⟩
      · rcases le_total (p j 0) (place n L R (k j)) with h | h
        · exact .inl ⟨by nlinarith, by nlinarith⟩
        · exact .inr ⟨by nlinarith, by nlinarith⟩
    · rw [Function.update_of_ne hj]; exact h.way j

/-- **When the row is equidistant, nobody has a move left.** -/
theorem equi_idle (h : OnRow p g L R k) (hn : 5 ≤ n) {α c : ℝ} (he : Equi n α c (Finset.univ.image p)) :
    g = p := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : ∀ i : Fin n, ∃ j, (p j 0 - c) / α = i - half n := fun i => by
    obtain ⟨q, hq, e⟩ := he.2 i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e⟩
  choose f hf using h'
  have hf' : ∀ i, p (f i) 0 = c + α * (i - half n) := fun i => by
    have := hf i
    rw [div_eq_iff he.1.ne'] at this; linarith
  have hm : StrictMono (k ∘ f) := by
    intro i j hij
    show k (f i) < k (f j)
    rw [← h.lt_iff, hf', hf']
    have : (i : ℝ) < j := by exact_mod_cast Fin.lt_def.1 hij
    nlinarith [mul_pos he.1 (sub_pos.2 this)]
  have hid : k ∘ f = id := by
    refine (hm.range_inj_of_wellFoundedLT strictMono_id).1 ?_
    rw [Set.range_id, Set.range_eq_univ]
    exact Finite.surjective_of_injective hm.injective
  have hx : ∀ j, p j 0 = c + α * (((k j : Fin n) : ℕ) - half n) := by
    intro j
    have e : f (k j) = j := k.injective (congrFun hid (k j))
    have := hf' (k j)
    rwa [e] at this
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨n - 1, by omega⟩) : Fin n) : ℕ) = n - 1 := by rw [Equiv.apply_symm_apply]
  have eL := h.left _ h0
  have eR := h.right _ h1
  rw [hx, h0] at eL
  rw [hx, h1, Nat.cast_sub (by omega)] at eR
  funext j
  refine Columns.plane_ext ?_ (h.flat j)
  have hpl : place n L R (k j) = p j 0 := by
    rw [hx j, ← eL, ← eR]
    unfold place
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rcases h.way j with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [hpl] at * <;> linarith

end OnRow

/-! ## Before the abscissae are distinct: any number of robots and colours -/

section loose

variable {n : ℕ} {S p g : Fin n → P}

/-- The part of `Pre` that does not need five robots or two colours. -/
structure Loose (S p g : Fin n → P) : Prop where
  inv : Columns.Inv S (flatten S p) (flatten S g)
  fifth : ∀ i j, S i 0 = S j 0 → S i 1 < S j 1 → g j 0 ≠ S j 0 →
    5 * |g j 0 - S j 0| ≤ |p i 0 - S j 0|
  shared : SharedIn p → ∀ i, p i 1 = S i 1 ∧ g i 1 = S i 1

theorem Pre.loose (h : Pre S p g) : Loose S p g := ⟨h.inv, h.fifth, h.shared⟩

namespace Loose

theorem le (h : Loose S p g) (i : Fin n) : |p i 0 - S i 0| ≤ |g i 0 - S i 0| := by
  have := h.inv.le i
  rwa [Pre.fl0, Pre.fl0] at this

theorem injective (h : Loose S p g) (hS : Function.Injective S) : Function.Injective p := by
  intro i j e
  by_contra hne
  have hs := h.shared ⟨i, j, hne, by rw [e]⟩
  have hh := h.inv.home hS hne (by rw [Pre.fl0, Pre.fl0, e])
  exact hne (hS (Columns.plane_ext hh.1 (by rw [← (hs i).1, ← (hs j).1, e])))

/-- **No two targets cross** while robots leave their starting columns. -/
theorem apart (h : Loose S p g) (hS : Function.Injective S) : Apart p g := by
  have bt : ∀ i, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ p i 0 - S i 0 = l * (g i 0 - S i 0) := fun i => by
    have := h.inv.btw i
    rwa [Pre.fl0, Pre.fl0] at this
  intro i j hij
  have li := h.le i
  have lj := h.le j
  by_cases hs : S i 0 = S j 0
  · -- one starting column
    have hy : S i 1 ≠ S j 1 := fun e => by
      rw [hS (Columns.plane_ext hs e)] at hij; exact lt_irrefl _ hij
    obtain ⟨a, a0, a1, ea⟩ := bt i
    obtain ⟨b, b0, b1, eb⟩ := bt j
    rw [hs] at li ea
    rcases lt_or_gt_of_ne hy with hl | hl
    · -- `i` is the lower one, and leaves first
      have hpi : p i 0 < S j 0 := by
        by_contra hle
        have hle := not_lt.1 hle
        rw [abs_of_nonneg (by linarith)] at li
        by_cases hg : g j 0 = S j 0
        · rw [hg, sub_self, mul_zero] at eb; linarith
        · have := h.fifth i j hs hl hg
          rw [abs_of_nonneg (by linarith : 0 ≤ p i 0 - S j 0)] at this
          have := le_abs_self (p j 0 - S j 0)
          linarith
      have hgi : g i 0 ≤ p i 0 := by
        have hs' : g i 0 - S j 0 < 0 := by
          by_contra hle
          linarith [mul_nonneg a0 (not_lt.1 hle)]
        linarith [mul_nonneg (sub_nonneg.2 a1) (neg_pos.2 hs').le]
      have hj : p i 0 < g j 0 := by
        by_cases hg : g j 0 = S j 0
        · rw [hg]; exact hpi
        · have := h.fifth i j hs hl hg
          rw [abs_of_neg (by linarith : p i 0 - S j 0 < 0)] at this
          have := neg_abs_le (g j 0 - S j 0)
          linarith
      exact ⟨by linarith, hj, by linarith⟩
    · have hpj : S j 0 < p j 0 := by
        by_contra hle
        have hle := not_lt.1 hle
        by_cases hg : g i 0 = S i 0
        · rw [hg, hs, sub_self, mul_zero] at ea; linarith
        · have := h.fifth j i hs.symm hl hg
          rw [hs, abs_of_nonpos (by linarith : p j 0 - S j 0 ≤ 0)] at this
          have := neg_abs_le (p i 0 - S j 0)
          linarith
      have hgj : p j 0 ≤ g j 0 := by
        have hs' : 0 < g j 0 - S j 0 := by
          by_contra hle
          linarith [mul_nonneg b0 (neg_nonneg.2 (not_lt.1 hle))]
        linarith [mul_nonneg (sub_nonneg.2 b1) hs'.le]
      have hi : g i 0 < p j 0 := by
        by_cases hg : g i 0 = S i 0
        · rw [hg, hs]; exact hpj
        · have := h.fifth j i hs.symm hl hg
          rw [hs, abs_of_pos (by linarith : 0 < p j 0 - S j 0)] at this
          have := le_abs_self (g i 0 - S j 0)
          linarith
      exact ⟨hi, by linarith, by linarith⟩
  · have h1 := h.inv.inter i j (Ne.symm hs)
    have h2 := h.inv.inter j i hs
    rw [Pre.fl0] at h1 h2
    have a1 := abs_le.1 (le_refl |g i 0 - S i 0|)
    have a2 := abs_le.1 (le_refl |g j 0 - S j 0|)
    have a3 := abs_le.1 li
    have a4 := abs_le.1 lj
    rcases lt_or_gt_of_ne hs with hl | hl
    · rw [abs_of_pos (sub_pos.2 hl)] at h1
      rw [abs_of_neg (sub_neg.2 hl)] at h2
      exact ⟨by linarith [a1.2, a4.1], by linarith [a3.2, a2.1], by linarith [a1.2, a2.1]⟩
    · rw [abs_of_neg (sub_neg.2 hl)] at h1
      rw [abs_of_pos (sub_pos.2 hl)] at h2
      exfalso; linarith [a3.1, a4.2]

theorem move (h : Loose S p g) (hS : Function.Injective S) {i : Fin n} {q : P}
    (hq : q ∈ segment ℝ (p i) (g i)) : Loose S (Function.update p i q) g := by
  obtain ⟨b, b0, b1, hb⟩ := Pre.seg hq
  have hq' : pt (q 0) (S i 1) ∈ segment ℝ (flatten S p i) (flatten S g i) := by
    refine ⟨1 - b, b, by linarith, b0, by ring, ?_⟩
    refine Columns.plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pre.fl0, pt_zero]
      rw [hb 0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pre.fl1, pt_one]
      ring
  have hfl : flatten S (Function.update p i q) =
      Function.update (flatten S p) i (pt (q 0) (S i 1)) := by
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; unfold flatten; rw [Function.update_self]
    · rw [Function.update_of_ne hj]; unfold flatten; rw [Function.update_of_ne hj]
  obtain ⟨hI, hle⟩ := h.inv.move hq'
  rw [Pre.fl0, pt_zero] at hle
  refine ⟨by rw [hfl]; exact hI, fun j k hjk hlt hk => ?_, fun hs j => ?_⟩
  · have := h.fifth j k hjk hlt hk
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ← hjk]
      rw [← hjk] at this
      exact this.trans hle
    · rwa [Function.update_of_ne hj]
  · -- robots that share an abscissa now shared it before
    have old : SharedIn p := by
      by_contra hno
      have hx : Function.Injective fun i => p i 0 := fun a b hab => by
        by_contra hne; exact hno ⟨a, b, hne, hab⟩
      obtain ⟨a, c, hac, he⟩ := hs
      exact hac ((h.apart hS).inj hx hq rfl he)
    have := h.shared old
    by_cases hj : j = i
    · subst hj
      obtain ⟨e1, e2⟩ := this j
      rw [Function.update_self]
      exact ⟨by rw [hb 1, e1, e2]; ring, e2⟩
    · rw [Function.update_of_ne hj]; exact this j

/-- A *Look* while two robots share an abscissa. -/
theorem look_spread (h : Loose S p g) (hS : Function.Injective S) (hs : SharedIn p) {i : Fin n} {z : P}
    (hl : Columns.LowAt p i) (z1 : z 1 = p i 1)
    (hz : ∀ j, p j 0 ≠ p i 0 → 5 * |z 0 - p i 0| ≤ |p j 0 - p i 0|) :
    Loose S p (Function.update g i z) := by
  have hsh := h.shared hs
  have ep : flatten S p = p := funext fun j => (eq_pt rfl (hsh j).1).symm
  have eg : flatten S g = g := funext fun j => (eq_pt rfl (hsh j).2).symm
  have hI := h.inv
  rw [ep, eg] at hI
  have hI' := hI.look hS hl z1 hz
  have hgh : ∀ j, Function.update g i z j 1 = S j 1 := hI'.hg
  have eg' : flatten S (Function.update g i z) = Function.update g i z :=
    funext fun j => (eq_pt rfl (hgh j)).symm
  refine ⟨by rw [ep, eg']; exact hI', fun j k hjk hlt hk => ?_, fun _ j => ⟨(hsh j).1, hgh j⟩⟩
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self]
    obtain ⟨⟨a, hak, ha0⟩, hlow⟩ := hl
    have hk0 : p k 0 = S k 0 := (hI.home hS (Ne.symm hak) ha0.symm).2
    have hjk' : j ≠ k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hne : p j 0 ≠ p k 0 := fun e => by
      have := hlow j hjk' e
      rw [(hsh j).1, (hsh k).1] at this
      exact absurd this hlt.not_gt
    have := hz j hne
    rwa [hk0] at this
  · rw [Function.update_of_ne hki] at hk ⊢
    exact h.fifth j k hjk hlt hk

/-- A *Look* with distinct abscissae and a vertical destination. -/
theorem look_vert (h : Loose S p g) (hs : ¬ SharedIn p) {i : Fin n} {z : P} (hi : g i = p i)
    (z0 : z 0 = p i 0) : Loose S p (Function.update g i z) := by
  have e0 : ∀ j, Function.update g i z j 0 = g j 0 := fun j => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, z0, hi]
    · rw [Function.update_of_ne hj]
  have eg : flatten S (Function.update g i z) = flatten S g := by
    funext j; unfold flatten; rw [e0]
  refine ⟨by rw [eg]; exact h.inv, fun j k hjk hlt hk => ?_, fun h' => absurd h' hs⟩
  rw [e0] at hk ⊢
  exact h.fifth j k hjk hlt hk

end Loose

/-- **Rule A**, for any number of colours: the target of the lowest robot of a shared column. -/
theorem spread_far {m : ℕ} {col : Fin n → Fin m} {i : Fin n} {O : Seen m} (hv : ViewOf p col i O)
    {σ β : ℝ} {D z : P} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hD : Spread σ (p i) O D)
    (hz : ∀ l, z l = p i l + β * (D l - p i l)) : z = p i ∨
      (Columns.LowAt p i ∧ z 1 = p i 1 ∧
        ∀ j, p j 0 ≠ p i 0 → 5 * |z 0 - p i 0| ≤ |p j 0 - p i 0|) := by
  rcases hD with ⟨⟨⟨q, hq, hq0⟩, hlow⟩, d1, hD⟩ | ⟨-, rfl⟩
  · right
    have ho : ∀ j, j ≠ i → (p j, col j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hv.mem _).1 hq
    refine ⟨⟨⟨a, ha, hq0⟩, fun j hj e => hlow _ (ho j hj) e⟩, by rw [hz 1, d1]; ring, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => hj (by rw [e])
    rcases hD with ⟨hc, -⟩ | ⟨-, q', -, -, hnear, e⟩
    · exact absurd (hc _ (ho j hji)) hj
    · have h2 : |q'.1 0 - p i 0| ≤ |p j 0 - p i 0| := by
        rcases hnear _ (ho j hji) hj with h | h
        · exact h.le
        · exact h.1.le
      have e2 : z 0 - p i 0 = β * ((q'.1 0 - p i 0) / 5) := by rw [hz 0, ← e]; ring
      rw [e2, abs_mul, abs_div, abs_of_nonneg h0, show |(5 : ℝ)| = 5 by norm_num]
      nlinarith [abs_nonneg (q'.1 0 - p i 0)]
  · left
    exact Columns.plane_ext (by rw [hz 0]; ring) (by rw [hz 1]; ring)

end loose

/-! ## One event of a run -/

section event

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **One event of an admitted run**: nothing changes, one robot advances towards its target, or a waiting
robot looks and gets a target between its place and the destination of the rules. -/
theorem event (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hc : Columns.Coloured w.1.col (r.state t))
    (hp : Function.Injective (r.posAt t)) : Columns.Coloured w.1.col (r.state (t + 1)) ∧
    ((r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m), aimAt r t i = r.posAt t i ∧
        r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
        ViewOf (r.posAt t) w.1.col i O ∧ Scene (r.posAt t i) (w.1.col i) O ∧ (σ = 1 ∨ σ = -1) ∧
        0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
        Step σ (r.posAt t i) O D) := by
  obtain ⟨hc', hcase⟩ := run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  refine ⟨hc', ?_⟩
  rcases hcase with h | h | ⟨i, hph, hpos, hg⟩
  · exact .inl h
  · exact .inr (.inl h)
  have hidle : aimAt r t i = r.posAt t i := by
    show aimBy program (r.state t) i = _
    unfold aimBy; rw [hph]; rfl
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (hc j).1
  rw [e] at hg
  obtain ⟨σ, D, β, hσ, h0, h1, hz, hD | ⟨-, hD⟩⟩ := stop_spec (hr.2.2.left t) hp i
  · exact .inr (.inr ⟨i, _, σ, D, β, _, hidle, hpos, hg, viewOf hp w.2.2.2 i, scene_of_world w.2 hp i,
      hσ, h0, h1, hz, hD⟩)
  · refine .inl ⟨hpos, ?_⟩
    have : stopBy program δ (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i = aimAt r t i := by
      rw [hidle]
      exact Columns.plane_ext (by rw [hz 0, hD]; ring) (by rw [hz 1, hD]; ring)
    rw [hg, this, Function.update_eq_self]

theorem start_eq (hr : EAdmitted (axesAt δ) w.1 r) :
    r.posAt 0 = w.1.start ∧ aimAt r 0 = w.1.start ∧ Columns.Coloured w.1.col (r.state 0) := by
  have hp : r.posAt 0 = w.1.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hr.1]; rfl
  refine ⟨hp, by rw [← hp]; rfl, fun i => ?_⟩
  show (r.c₀ i).1.2 = _ ∧ (r.c₀ i).2 = _
  rw [hr.1]; exact ⟨rfl, rfl⟩

/-- **At most four robots, or one colour**: the invariant holds for ever; after the abscissae are distinct all
moves are vertical. -/
theorem looseAt (hr : EAdmitted (axesAt δ) w.1 r) (hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b) :
    ∀ t, Loose w.1.start (r.posAt t) (aimAt r t) ∧ Columns.Coloured w.1.col (r.state t) := by
  intro t
  induction t with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := start_eq hr
    rw [h1, h2]
    exact ⟨(Pre.start _).loose, h3⟩
  | succ t ih =>
    obtain ⟨h, hc⟩ := ih
    obtain ⟨hc', hcase⟩ := event hr hc (h.injective w.2.2.1)
    refine ⟨?_, hc'⟩
    rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · rw [hp, hg]; exact h
    · rw [hp, hg]; exact h.move w.2.2.1 hq
    rw [hp, hg]
    have stay : D = r.posAt t i → Loose w.1.start (r.posAt t) (Function.update (aimAt r t) i z) := by
      intro e
      have : z = aimAt r t i := by
        rw [hi]; exact Columns.plane_ext (by rw [hz 0, e]; ring) (by rw [hz 1, e]; ring)
      rw [this, Function.update_eq_self]; exact h
    rcases hD with ⟨-, e⟩ | ⟨-, ⟨hsh, hD⟩ | ⟨hsh, hD⟩⟩
    · exact stay e
    · rcases spread_far hv h0 h1 hD hz with e | ⟨a, b, c⟩
      · rw [e, ← hi, Function.update_eq_self]; exact h
      · exact h.look_spread w.2.2.1 (hv.shared.1 hsh) a b c
    · rw [hv.shared] at hsh
      have hd : D 0 = r.posAt t i 0 := by
        rcases hD with ⟨-, hD⟩ | ⟨hK, ⟨-, hD⟩ | ⟨h3, -⟩⟩
        · exact hD.1
        · exact hD.1
        · exfalso
          have := hsc.three_le hK
          have := hv.card
          rcases hs with hs | hs
          · omega
          · exact hK (hv.pal_iff.2 hs)
      exact h.look_vert hsh hi (by rw [hz 0, hd]; ring)

end event

/-! ## The phases of a run -/

section phases

/-- **A row inside a frame: FALSE**, see `not_skewRow` in `Async/SkewRowRefuted.lean`.  Let the robots have distinct abscissae and no move left at time `s`; from `s`
on let them be in one frame whose break is not complete, and not on an unfinished row before `t`.  If they are on
an unfinished row at `t` (some leader is off its base, at the height of all others), then no wrong move is
pending: every robot is on the way to its equidistant place, and no two targets cross. -/
def SkewRow : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ (α c : ℝ) (s t : ℕ), s ≤ t →
  Function.Injective (fun i => r.posAt s i 0) → (∀ i, aimAt r s i = r.posAt s i) →
  (∀ u, s ≤ u → u < t → InFrame w.1.n α c (Finset.univ.image (r.posAt u)) ∧
    ¬ Uneven w.1.n (r.posAt u)) →
  InFrame w.1.n α c (Finset.univ.image (r.posAt t)) → Uneven w.1.n (r.posAt t) →
  ∃ L R k, OnRow (r.posAt t) (aimAt r t) L R k

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **The phase of a run at time `t`**: an unfinished row; a frame whose break is not complete, since a time at
which nobody had a move left; or all go up. -/
inductive PhaseAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop
  | row (L R : ℝ) (k : Fin w.1.n ≃ Fin w.1.n) (h : OnRow (r.posAt t) (aimAt r t) L R k)
      (hu : Uneven w.1.n (r.posAt t))
  | frame (α c : ℝ) (s : ℕ) (h : FrameInv w.1.n (inUnits α c (r.posAt t)) (inUnits α c (aimAt r t)))
      (hs : s ≤ t) (hx : Function.Injective fun i => r.posAt s i 0)
      (hi : ∀ i, aimAt r s i = r.posAt s i)
      (hf : ∀ u, s ≤ u → u ≤ t → InFrame w.1.n α c (Finset.univ.image (r.posAt u)) ∧
        ¬ Uneven w.1.n (r.posAt u))
  | up (h : Up (r.posAt t) (aimAt r t)) (hr : ¬ RowAt r t)

theorem equi_inFrame {n : ℕ} (hn : 5 ≤ n) {α c : ℝ} {S : Finset P} (h : Equi n α c S) :
    InFrame n α c S := by
  refine ⟨⟨h.1, fun i hi => ?_⟩, fun hB => ?_⟩
  · obtain ⟨q, hq, e⟩ := h.2 i hi
    refine ⟨q, hq, ?_⟩
    by_cases hb : Base n (i - half n)
    · exact .inl ⟨hb, by rw [e]; exact wide_self _⟩
    · exact .inr ⟨hb, e⟩
  · obtain ⟨b, hb⟩ : ∃ b, Base n b := by
      unfold Base; split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨_, .inl rfl⟩
    obtain ⟨j, hj, rfl⟩ := base_index (by omega) hb
    obtain ⟨q, hq, e⟩ := h.2 j hj
    have := (hB q hq _ hb (by rw [e]; exact wide_self _)).1
    rw [e] at this
    exact not_half _ this

theorem frame_eq {n : ℕ} (hn : 5 ≤ n) {p : Fin n → P} (hx : Function.Injective fun i => p i 0)
    {α c α' c' : ℝ} (h : IsFrame n α c (Finset.univ.image p))
    (h' : IsFrame n α' c' (Finset.univ.image p)) : α' = α ∧ c' = c := by
  have hcard : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ fun a b e => hx (congrArg (fun q : P => q 0) e),
      Finset.card_univ, Fintype.card_fin]
  exact frame_unique (S := Finset.univ.image p) (by rw [hcard]; exact hn) (by rw [hcard]; exact h')
    (by rw [hcard]; exact h)

/-- **When nobody has a move left, the run is in a phase.** -/
theorem idle_phase (hn : 5 ≤ w.1.n) {t : ℕ} (hx : Function.Injective fun i => r.posAt t i 0)
    (hi : aimAt r t = r.posAt t) : PhaseAt r t := by
  by_cases hu : Uneven w.1.n (r.posAt t)
  · obtain ⟨L, R, k, h⟩ := OnRow.start hn hx hu.1
    exact .row L R k (by rw [hi]; exact h) hu
  by_cases hf : ∃ α c, InFrame w.1.n α c (Finset.univ.image (r.posAt t))
  · obtain ⟨α, c, hf⟩ := hf
    refine .frame α c t ?_ le_rfl hx (fun i => by rw [hi]) fun u h1 h2 => ?_
    · rw [hi]; exact .idle (frame_index hn hf.1)
    · obtain rfl := le_antisymm h1 h2; exact ⟨hf, hu⟩
  · refine .up ?_ fun hr => ?_
    · rw [hi]
      obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun j => r.posAt t j 1)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine ⟨fun _ => rfl, ⟨k, fun j => ⟨hk j (Finset.mem_univ _), .inl ⟨le_rfl, hk j (Finset.mem_univ _)⟩⟩⟩,
        fun α c hF => (broken_iff hF.1).1 ?_⟩
      by_contra hB
      exact hf ⟨α, c, hF, hB⟩
    · by_cases he : ∃ α c, Equi w.1.n α c (Finset.univ.image (r.posAt t))
      · obtain ⟨α, c, he⟩ := he
        exact hf ⟨α, c, equi_inFrame hn he⟩
      · exact hu ⟨hr, he⟩

theorem PhaseAt.apart (hn : 5 ≤ w.1.n) {t : ℕ} (h : PhaseAt r t) : Apart (r.posAt t) (aimAt r t) := by
  cases h with
  | row L R k h hu => exact h.apart
  | frame α c s h hs hx hi hf => exact h.apart hn (hf t hs le_rfl).1.1.1
  | up h hr => exact apart_of_vert h.vert

theorem next_row (hn : 5 ≤ w.1.n) {t : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (h : OnRow (r.posAt t) (aimAt r t) L R k) : PhaseAt r t := by
  by_cases he : ∃ α c, Equi w.1.n α c (Finset.univ.image (r.posAt t))
  · obtain ⟨α, c, he⟩ := he
    exact idle_phase hn h.inj (h.equi_idle hn he)
  · exact .row L R k h ⟨h.row, he⟩

theorem next_up (hn : 5 ≤ w.1.n) {t : ℕ} (hx : Function.Injective fun i => r.posAt t i 0)
    (h : Up (r.posAt t) (aimAt r t)) : PhaseAt r t := by
  by_cases hr : RowAt r t
  · exact idle_phase hn hx (h.row_idle hr)
  · exact .up h hr

/-- The rules that apply to five or more robots of two colours with distinct abscissae. -/
theorem step_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Uneven n p ∧ Line (p i) O D) ∨ (¬ Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧ Rise (p i) O D)) := by
  have hK : ¬ (pal O).card ≤ 1 := by
    rw [hv.pal_iff]; obtain ⟨a, b, hab⟩ := h2; exact fun h => hab (h a b)
  have hs : ¬ Shared (p i) O := by
    rw [hv.shared]; rintro ⟨a, b, hab, e⟩; exact hab (hx e)
  have h3 : ¬ O.card = 3 := by have := hv.card; omega
  have hu : (AllRow (p i) O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos (p i) O)) ↔ Uneven n p := by
    rw [hv.row, hv.card, hv.pos_eq]; rfl
  unfold Step at h
  rw [hu, hv.card, hv.pos_eq] at h
  simpa only [Sel, hK, hs, h3, false_and, not_false_eq_true, true_and, false_or] using h

variable (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)

include hr hn h2

/-- **One event inside a frame** whose break is not complete, off an unfinished row, keeps the invariant. -/
theorem frame_succ {t : ℕ} (hc : Columns.Coloured w.1.col (r.state t))
    (hx : Function.Injective fun i => r.posAt t i 0) {α c : ℝ}
    (hF : InFrame w.1.n α c (Finset.univ.image (r.posAt t))) (hU : ¬ Uneven w.1.n (r.posAt t))
    (h : FrameInv w.1.n (inUnits α c (r.posAt t)) (inUnits α c (aimAt r t))) :
    FrameInv w.1.n (inUnits α c (r.posAt (t + 1))) (inUnits α c (aimAt r (t + 1))) := by
  have hα := hF.1.1
  have hinj : Function.Injective (r.posAt t) := fun a b e => hx (congrArg (fun q : P => q 0) e)
  obtain ⟨-, hcase⟩ := event hr hc hinj
  rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
    ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
  · rw [hp, hg]; exact h
  · rw [hp, hg]
    obtain ⟨β, h0, h1, e⟩ := Pre.seg hq
    refine h.move hn h0 h1 (i := i) (fun j hj => ?_) ?_ ?_
    · unfold inUnits; rw [Function.update_of_ne hj]
    · simp only [iu1, Function.update_self, e 0]; ring
    · simp only [iu2, Function.update_self, e 1]; ring
  · rcases step_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨-, α', c', hf', hG⟩ | ⟨hf', -⟩⟩
    · exact absurd hu hU
    · rw [hv.card, hv.pos_eq] at hf'
      obtain ⟨rfl, rfl⟩ := frame_eq hn hx hF.1 hf'.1
      obtain ⟨hpal, hsee⟩ := sees_of (α := α') (c := c') hv
      rw [hv.card] at hG
      have hT : ∀ j, j ≠ i → inUnits α' c' (aimAt r (t + 1)) j = inUnits α' c' (aimAt r t) j :=
        fun j hj => by rw [hg]; unfold inUnits; rw [Function.update_of_ne hj]
      have e1 : (inUnits α' c' (aimAt r (t + 1)) i).1 = (inUnits α' c' (r.posAt t) i).1 +
          β * ((unit α' c' (r.posAt t i 1) D).1 - (inUnits α' c' (r.posAt t) i).1) := by
        rw [hg]; simp only [iu1, unit, Function.update_self, hz 0]; ring
      have e2 : (inUnits α' c' (aimAt r (t + 1)) i).2 = (inUnits α' c' (r.posAt t) i).2 +
          β * (unit α' c' (r.posAt t i 1) D).2 := by
        rw [hg]; simp only [iu2, unit, Function.update_self, hz 1]; ring
      have hi' : inUnits α' c' (aimAt r t) i = inUnits α' c' (r.posAt t) i := by
        unfold inUnits; rw [hi]
      rw [hp]
      rcases hG with ⟨hI, hG⟩ | ⟨-, b, hb, hw, hG⟩
      · exact h.look_foll hi' hI hsee (followerStep_move hI hG) h0 h1 hT e1 e2
      · have hFF := frameFacts hsc (by rw [hv.card]; exact hn) (α := α') (c := c')
          (by rw [hv.card, hv.pos_eq]; exact hf'.1)
        rw [hv.card] at hFF
        refine h.look_lead hn hi' ⟨hb, hw⟩ hsee (leaderStep_move hσ hFF (fun q hq =>
          hpal (Finset.mem_image_of_mem _ hq)) hb hw hG) (fun hB => ?_) h0 h1 hT e1 e2
        exact hf'.2 ((broken_iff hα).2 hB)
    · exact absurd ⟨α, c, hF⟩ hf'

/-- **One event keeps the run in a phase.** -/
theorem phase_succ_vacuous (hδ : 0 < δ) (hgap : SkewRow) {t : ℕ} (hc : Columns.Coloured w.1.col (r.state t))
    (hx : Function.Injective fun i => r.posAt t i 0) (h : PhaseAt r t) :
    PhaseAt r (t + 1) ∧ Columns.Coloured w.1.col (r.state (t + 1)) ∧
      ∀ a b, r.posAt t a 0 < r.posAt t b 0 → r.posAt (t + 1) a 0 < r.posAt (t + 1) b 0 := by
  have hinj : Function.Injective (r.posAt t) := fun a b e => hx (congrArg (fun q : P => q 0) e)
  obtain ⟨hc', hcase⟩ := event hr hc hinj
  have hord : ∀ a b, r.posAt t a 0 < r.posAt t b 0 → r.posAt (t + 1) a 0 < r.posAt (t + 1) b 0 := by
    intro a b hab
    rcases hcase with ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ | ⟨i, z, _, _, _, _, -, hp, -⟩
    · rwa [hp]
    · exact (h.apart hn).step hq hp hab
    · rwa [hp]
  have hx' : Function.Injective fun i => r.posAt (t + 1) i 0 := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hx e) : r.posAt t a 0 ≠ r.posAt t b 0) with hl | hl
    · exact absurd hab (hord a b hl).ne
    · exact absurd hab (hord b a hl).ne'
  refine ⟨?_, hc', hord⟩
  cases h with
  | row L R k h hu =>
    rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · exact next_row hn (by rw [hp, hg]; exact h)
    · exact next_row hn (by rw [hp, hg]; exact h.move hq)
    · rcases step_cases hn hv h2 hx hD with ⟨-, hD⟩ | ⟨hu', -⟩
      · exact next_row hn (by rw [hp, hg]; exact h.look hn hv h0 h1 hD hz)
      · exact absurd hu hu'
  | up h hnr =>
    rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · exact next_up hn hx' (by rw [hp, hg]; exact h)
    · exact next_up hn hx' (by rw [hp, hg]; exact h.move hq)
    · rcases step_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨⟨α, c, hf⟩, -⟩ | ⟨-, d0, ⟨q, hq, d1⟩, hle⟩⟩
      · exact absurd hu.1 hnr
      · exact absurd ((broken_iff hf.1.1).2 (h.out α c hf.1)) hf.2
      · rw [hv.pos_eq] at hq hle
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        have h3 := hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        refine next_up hn hx' (by
          rw [hp, hg]
          refine h.look (by rw [hz 0, d0]; ring) (by rw [hz 1]; nlinarith) ⟨j, ?_⟩
          rw [← d1, hz 1]; nlinarith)
  | frame α c s h hs hxs his hf =>
    have hα := (hf t hs le_rfl).1.1.1
    -- the invariant after the event
    have h' := frame_succ hr hn h2 hc hx (hf t hs le_rfl).1 (hf t hs le_rfl).2 h
    by_cases hB : AllOut w.1.n (inUnits α c (r.posAt (t + 1)))
    · exact next_up hn hx' (.of_broken hn hα h' hB)
    · have hI : InFrame w.1.n α c (Finset.univ.image (r.posAt (t + 1))) :=
        ⟨isFrame_of_cols hα (h'.cols.imp fun _ a j => (a j).1), fun h => hB ((broken_iff hα).1 h)⟩
      by_cases hU : Uneven w.1.n (r.posAt (t + 1))
      · obtain ⟨L, R, k, hk⟩ := hgap δ hδ w r hr hn h2 α c s (t + 1) (by omega) hxs his
          (fun u h1 h2 => hf u h1 (by omega)) hI hU
        exact .row L R k hk hU
      · refine .frame α c s h' (by omega) hxs his fun u h1 h2 => ?_
        rcases Nat.lt_or_ge t u with hl | hl
        · obtain rfl : u = t + 1 := by omega
          exact ⟨hI, hU⟩
        · exact hf u h1 hl

omit hn h2 in
/-- The robots keep their colours. -/
theorem coloured_all (t : ℕ) : Columns.Coloured w.1.col (r.state t) := by
  induction t with
  | zero => exact (start_eq hr).2.2
  | succ t ih => exact (run_casesBy program w.junk (r.state t) ih (r.adv t) (r.ev t) _ rfl).1

/-- **The invariant from a quiet moment on** (without `SkewRow`, which is false): from a time `s` at which nobody has a move left, the invariant of the frame holds
as long as the frame is not broken and there is no unfinished row, and at the next moment. -/
theorem frame_since {α c : ℝ} {s t : ℕ} (hst : s ≤ t)
    (hi : ∀ i, aimAt r s i = r.posAt s i) (hF : IsFrame w.1.n α c (Finset.univ.image (r.posAt s)))
    (hf : ∀ u, s ≤ u → u < t → InFrame w.1.n α c (Finset.univ.image (r.posAt u)) ∧
      ¬ Uneven w.1.n (r.posAt u)) :
    FrameInv w.1.n (inUnits α c (r.posAt t)) (inUnits α c (aimAt r t)) := by
  induction t, hst using Nat.le_induction with
  | base => rw [funext hi]; exact .idle (frame_index hn hF)
  | succ t hst ih =>
    have h := ih fun u h1 h2 => hf u h1 (by omega)
    obtain ⟨hI, hU⟩ := hf t hst (Nat.lt_succ_self t)
    refine frame_succ hr hn h2 (coloured_all hr t) (fun a b hab => ?_) hI hU h
    by_contra hne
    have h1 := frame_far hn hI.1 hne
    simp only at hab
    rw [hab, sub_self, abs_zero] at h1
    linarith [hI.1.1]

/-- Before the first row, if two robots share an abscissa at the start. -/
structure EarlyAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop where
  pre : PreAt r t
  noFrame : ¬ FrameAt r t
  noRow : (Function.Injective fun i => r.posAt t i 0) → ¬ RowAt r t

/-- **Every moment of an admitted run** with at least five robots and two colours is before the first row, or
in a phase with distinct abscissae. -/
theorem early_or_phase_vacuous (hδ : 0 < δ) (hgap : SkewRow) (t : ℕ) : EarlyAt r t ∨
    (PhaseAt r t ∧ (Function.Injective fun i => r.posAt t i 0) ∧
      Columns.Coloured w.1.col (r.state t)) := by
  by_cases hsh : SharedIn w.1.start
  · -- the invariant before the first row gives one of the two
    have key : ∀ t, PreAt r t → EarlyAt r t ∨ (PhaseAt r t ∧
        (Function.Injective fun i => r.posAt t i 0) ∧ Columns.Coloured w.1.col (r.state t)) := by
      intro t h
      by_cases hx : (Function.Injective fun i => r.posAt t i 0) ∧ RowAt r t
      · exact .inr ⟨idle_phase hn hx.1 (funext (h.1.row_idle hx.2)), hx.1, h.2⟩
      · exact .inl ⟨h, fun ⟨α, c, hF⟩ => h.1.not_frame hn w.2.2.1 hsh α c hF, fun a b => hx ⟨a, b⟩⟩
    induction t with
    | zero => exact key 0 (preAt_zero hr)
    | succ t ih =>
      rcases ih with h | ⟨h, hx, hc⟩
      · exact key _ (preAt_succ hδ hr hn h2 h.pre fun hx => ⟨h.noRow hx, h.noFrame⟩)
      · obtain ⟨a, b, d⟩ := phase_succ_vacuous hr hn h2 hδ hgap hc hx h
        refine .inr ⟨a, fun x y hxy => ?_, b⟩
        by_contra hne
        rcases lt_or_gt_of_ne (fun e => hne (hx e) : r.posAt t x 0 ≠ r.posAt t y 0) with hl | hl
        · exact absurd hxy (d x y hl).ne
        · exact absurd hxy (d y x hl).ne'
  · right
    induction t with
    | zero =>
      obtain ⟨h1, h3, h4⟩ := start_eq hr
      have hx : Function.Injective fun i => r.posAt 0 i 0 := fun a b hab => by
        by_contra hne
        exact hsh ⟨a, b, hne, by rw [← h1]; exact hab⟩
      exact ⟨idle_phase hn hx (by rw [h1, h3]), hx, h4⟩
    | succ t ih =>
      obtain ⟨h, hx, hc⟩ := ih
      obtain ⟨a, b, d⟩ := phase_succ_vacuous hr hn h2 hδ hgap hc hx h
      refine ⟨a, fun x y hxy => ?_, b⟩
      by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (hx e) : r.posAt t x 0 ≠ r.posAt t y 0) with hl | hl
      · exact absurd hxy (d x y hl).ne
      · exact absurd hxy (d y x hl).ne'

omit hr hn h2 in
/-- A frame occurs only in a phase. -/
theorem phase_of_frame {t : ℕ} (h : EarlyAt r t ∨ (PhaseAt r t ∧
    (Function.Injective fun i => r.posAt t i 0) ∧ Columns.Coloured w.1.col (r.state t)))
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) : PhaseAt r t :=
  h.elim (fun h => absurd ⟨α, c, hF⟩ h.noFrame) fun h => h.1

end phases

/-! ## The statements from `SkewRow`, which is false: vacuous -/

/-- **What a leader at `α/2` can rely on**, from `SkewRow`. -/
theorem P2_high_aim_vacuous (hgap : SkewRow) : P2_high_aim := by
  intro δ hδ w r hr hn h2 t hx α c hF l b hb hw ho hh i hi
  have hα := hF.1.1
  cases phase_of_frame (early_or_phase_vacuous hr hn h2 hδ hgap t) hF.1 with
  | row L R k h hu =>
    have := hh i hi
    rw [hu.1 i l] at this
    linarith
  | up h hnr => exact absurd ((broken_iff hα).2 (h.out α c hF.1)) hF.2
  | frame α' c' s h hs hxs his hf =>
    obtain ⟨rfl, rfl⟩ := frame_eq hn hx (hf t hs le_rfl).1.1 hF.1
    rcases h.high l b ⟨hb, hw⟩ (.inl ho) with a | ⟨a, -⟩
    · have := (a i hi).2
      rw [iu2, iu2, div_add' _ _ _ hα.ne', div_le_div_iff_of_pos_right hα] at this
      linarith
    · have : aimAt r t i = r.posAt t i := unit_inj hα (a i hi)
      rw [this]; exact hh i hi

/-- **No leader has a move left when the break is complete**, from `SkewRow`. -/
theorem P2_break_aim_vacuous (hgap : SkewRow) : P2_break_aim := by
  intro δ hδ w r hr hn h2 t hx hnr α c hF hB l hl
  cases phase_of_frame (early_or_phase_vacuous hr hn h2 hδ hgap t) hF with
  | row L R k h hu => exact absurd hu.1 hnr
  | up h _ => exact ⟨h.top_idle hl, fun i => ⟨h.vert i, h.le_top hl i⟩⟩
  | frame α' c' s h hs hxs his hf =>
    obtain ⟨rfl, rfl⟩ := frame_eq hn hx (hf t hs le_rfl).1.1 hF
    exact absurd hB (hf t hs le_rfl).1.2

/-- **No other move is pending on an unfinished row**, from `SkewRow`. -/
theorem P2_row_aim_vacuous (hgap : SkewRow) : P2_row_aim := by
  intro δ hδ w r hr hn h2 t hx hrow hne i a b hab z hz
  have hu : Uneven w.1.n (r.posAt t) := ⟨hrow, hne⟩
  rcases early_or_phase_vacuous hr hn h2 hδ hgap t with h | ⟨h, -, -⟩
  · exact absurd hrow (h.noRow hx)
  cases h with
  | up h hnr => exact absurd hrow hnr
  | frame α' c' s h hs hxs his hf => exact absurd hu (hf t hs le_rfl).2
  | row L R k h _ =>
    have mm : ∀ j, r.posAt t j ∈ Finset.univ.image (r.posAt t) := fun j =>
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain rfl := h.spot hn (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq; exact hab j) (mm a) (mm b) hz
    refine ⟨h.flat i, ?_⟩
    rw [Set.mem_uIcc]
    exact (h.way i).imp id id

/-- **One event keeps the order of the abscissae** when no two targets cross. -/
theorem order_succ {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hc : Columns.Coloured w.1.col (r.state t))
    (hinj : Function.Injective (r.posAt t)) (hap : Apart (r.posAt t) (aimAt r t)) {a b : Fin w.1.n}
    (hab : r.posAt t a 0 < r.posAt t b 0) : r.posAt (t + 1) a 0 < r.posAt (t + 1) b 0 := by
  rcases (event hr hc hinj).2 with ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ | ⟨i, z, _, _, _, _, -, hp, -⟩
  · rwa [hp]
  · exact hap.step hq hp hab
  · rwa [hp]

/-- **No collision with at most four robots, or with one colour**: the part of `P2_collision` that is true. -/
theorem no_collision_small {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b) (t : ℕ) :
    Function.Injective (r.posAt t) :=
  (looseAt hr hs t).1.injective w.2.2.1

/-- **The order is kept with at most four robots, or with one colour**: the part of `P2_order` that is true.  It
holds for every two robots with different abscissae, also while others still share one. -/
theorem order_small {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b) {t t' : ℕ}
    (ht : t ≤ t') {i j : Fin w.1.n} (hij : r.posAt t i 0 < r.posAt t j 0) :
    r.posAt t' i 0 < r.posAt t' j 0 := by
  induction t', ht using Nat.le_induction with
  | base => exact hij
  | succ u _ ih =>
    obtain ⟨h, hc⟩ := looseAt hr hs u
    exact order_succ hr hc (h.injective w.2.2.1) (h.apart w.2.2.1) ih

theorem order_aux_vacuous {δ : ℝ} (hδ : 0 < δ) (hgap : SkewRow) {w : SepWorld}
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) (t : ℕ) :
    Function.Injective (r.posAt t) ∧ ∀ a b, r.posAt t a 0 < r.posAt t b 0 →
      r.posAt (t + 1) a 0 < r.posAt (t + 1) b 0 := by
  obtain ⟨hinj, hap, hc⟩ : Function.Injective (r.posAt t) ∧ Apart (r.posAt t) (aimAt r t) ∧
      Columns.Coloured w.1.col (r.state t) := by
    by_cases hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b
    · obtain ⟨h, hc⟩ := looseAt hr hs t
      exact ⟨h.injective w.2.2.1, h.apart w.2.2.1, hc⟩
    · push Not at hs
      have hn : 5 ≤ w.1.n := by omega
      rcases early_or_phase_vacuous hr hn hs.2 hδ hgap t with h | ⟨h, hx, hc⟩
      · exact ⟨h.pre.1.injective w.2.2.1, h.pre.1.loose.apart w.2.2.1, h.pre.2⟩
      · exact ⟨fun a b e => hx (congrArg (fun q : P => q 0) e), h.apart hn, hc⟩
  exact ⟨hinj, fun a b hab => order_succ hr hc hinj hap hab⟩

/-- **P2, first part**, from `SkewRow`: distinct abscissae keep their order for ever; every number of robots
and colours. -/
theorem P2_order_vacuous (hgap : SkewRow) : P2_order := by
  intro δ hδ w r hr t _ t' ht i j hij
  induction t', ht using Nat.le_induction with
  | base => exact hij
  | succ u _ ih => exact (order_aux_vacuous hδ hgap hr u).2 i j ih

/-- **P2, second part**, from `SkewRow`: no two robots ever meet. -/
theorem P2_collision_vacuous (hgap : SkewRow) : P2_collision :=
  fun _ hδ _ _ hr t => (order_aux_vacuous hδ hgap hr t).1

/-- **P3**, from `SkewRow`, with `C = 1`: distinct abscissae after `n` epochs, and for ever. -/
theorem P3_columns_vacuous (hgap : SkewRow) : P3_columns := P3_columns_of_P2_order_vacuous (P2_order_vacuous hgap)

end

end MobilityMatters.Survey.Separation.Async.Revised.Two
