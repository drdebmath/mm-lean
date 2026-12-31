module

public import MobilityMatters.Survey.Separation.Async.SevenLevelEnds
public import MobilityMatters.Survey.Separation.Async.SevenSideEnds

@[expose] public section

/-!
# Seventh revision for `separation/async`: the two rests on the middle column as one statement, for odd `n`

Hub task 7201.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

**`SevenLevelEnds.PartedEnds` and `SevenSideEnds.ServedEnds` are neither proved nor refuted here.**  They are replaced by one
statement, `ColumnEnds` (open), which asks for no more than the two together: it has the history since the dropped row in its
hypotheses, and for a rest of the kind `Parted` (not for `Served`) the bound `ρ - 1/10 ≤ h ≤ ρ`, and in its conclusion the start need not be over, it is enough that the leader is
`Gone`.  What comes after that is proved here.  Everything is for odd `n`; `κ` is the number of colours.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188: with the leader `1/3` or more off the middle column no places are sound | `SevenColumnEnds.not_sound` | PROVED |
| ours: then, with one follower not below the leader and no complete break, a follower that looks stays, the leader breaks | `SevenColumnEnds.past_follower`, `past_leader` | PROVED |
| ours: one event keeps the state `Gone`, if the break is not complete | `SevenColumnEnds.gone_step` | PROVED |
| ours: from `Gone` a settled break in `2 N + 1` epochs, `3 κ + 3 ≤ N min (δ/α) (1/10)` | `SevenColumnEnds.gone_ends` | PROVED |
| ours: from `Gone` the start is over near the row in `61` times `epochs` epochs | `SevenColumnEnds.done_of_gone` | PROVED |
| ours: from a dropped row, over near the row, or a state `Rest` in `197` times `epochs` epochs | `SevenColumnEnds.rest_of_dropped` | PROVED |
| ours, `n = 5`, two colours: the signal points for rank `1` of the two followers of one side differ by `1/6 > 1/10` in height | `SevenColumnEnds.five_cost` | PROVED |
| ours: from a dropped row and a state `Rest`, over near the row or `Gone` | `SevenColumnEnds.ColumnEnds` | STATED ONLY, **OPEN** |
| ours | `ColumnEnds` by `SevenColumnEnds.columnEnds_of` | PROVED (CONDITIONAL: `PartedEnds`, `ServedEnds`) |
| ours, task 7172 | `CalledEnds` by `SevenColumnEnds.calledEnds_of_column` | PROVED (CONDITIONAL: `ColumnEnds`) |
| ours, S5 for all odd `n` | `RowOverFor Odd` by `SevenColumnEnds.rowOver_odd_of_column` | PROVED (CONDITIONAL: `ColumnEnds`) |

`SevenRowRest.far_ends` counts the same phases, but its state needs two followers that never go below the row.  After a service
with wrong targets there may be no such follower.  `Gone` needs one follower not below the leader, and nothing about the row.

## The invariant "at most one deep target" is false

The task proposed: at any time at most one follower has a pending target more than `1/10` below the row, and it is next to the middle.
**A computed run with `n = 7` and three colours reaches two such targets** (a computation, not a Lean theorem).  Ranks: `1` and `-1`
have `2`, `2` and `-2` have `3`, `3` and `-3` and the leader have `1`.  The run starts at a level row at height `0` with old
targets `-0.001`, `-0.0474` and `-0.0948`; that a run reaches this start was argued by hand only.

1. The leader stops on the ray to follower `1`.  Follower `2` moves, so the view is not sound, and the leader breaks straight down.
2. It stops at the signal point of follower `1` for the wrong rank `3`; follower `1` looks and gets the target `-3.501`.
3. The leader breaks outwards and stops where a common sinking of all followers makes the view sound again.  It goes home.
4. The same happens on the other side with follower `-1`, from the ray to follower `-2`.

At the end `1` and `-1` are both on their right row with pending targets `0.906` and `0.954` too low.  The rules were transcribed by
hand; 60 digits, tolerance `10⁻⁴⁰`; places taken as different differ by at least `0.001`.  This refutes the invariant only, not
`PartedEnds`, `ServedEnds`, `ColumnEnds` or the program.

## Why we expect `ColumnEnds` to be true (by hand, not proved)

* The leader serves the nearest follower that is not on its row, so the second follower of a side is called only while both
  followers next to the middle are on their rows.  So only these two can get a wrong deep target.
* For `n ≥ 7` a follower that is not called yet then rests and fixes the common height; for `n = 5` a change of the common height
  through both signal points of a side costs `1/6` (`five_cost`), and the old targets allow only `1/10`.
* With the common height fixed, each break passes at most one more signal point, and a break that has left the disc of the signals
  does not come back.

## What is left (a flat list)

1. `ColumnEnds`, first epoch: the invariant with at most two wrong targets, both next to the middle, while old targets are pending.
2. `ColumnEnds`, after the first epoch: the common height is fixed; a bound for the number of breaks with a sound view after them.
3. `ColumnEnds`: a break without a later sound view reaches `1/3` off the middle column, or the start is over before.
4. Even `n`: nothing is proved here.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenColumnEnds

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (Mode Close toward_side break_dest abs_mix side_mix offs_mid)
open SevenRowRest (mode_look mode_mono mode_step mode_settled off_follower leader_breaks image_places)

/-! ## A leader `1/3` off the middle column -/

section units

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ : ℝ} {κ : ℕ}

/-- **The leader is past the signals**, for odd `n`: at least `1/3` off the middle column, and not above some follower. -/
def Past (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ l, Leads x 0 l → 1 / 3 ≤ |(x l).1| ∧ ∃ f, Inner n (x f).1 ∧ (x l).2 ≤ (x f).2

theorem Past.off (h : Past x) {l : Fin n} (hl : Leads x 0 l) : (x l).1 ≠ 0 := fun e => by
  have := (h l hl).1
  rw [e, abs_zero] at this; norm_num at this

/-- Past the signals the places are no homecoming. -/
theorem Past.not_home (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Past x) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨a, f, hf, a1⟩ := h l hl
  obtain ⟨-, c2⟩ := h2 0 l hl
  rw [offs_mid] at c2
  linarith [h1 f hf]

/-- **Places with the leader `1/3` or more off the middle column are not sound**, whatever the heights and the colours are. -/
theorem not_sound {K : Finset (Fin m)} {S : GridView m} (ho : Odd n) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ S)
    (hw : Wide q.1.1 0) (h : 1 / 3 ≤ |q.1.1|) : ¬ Sound n K S := by
  rintro ⟨h1, -⟩
  refine (h1 0 ((base_odd ho).2 rfl) q hq hw).2 ?_
  unfold Outside
  rw [ite_eq_left rfl]
  exact h

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

/-- **Past the signals a follower stays**, if the break is not complete. -/
theorem past_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Past x) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) := by
  refine (off_follower ho hn hc (fun l hl => h.off hl) hW hQ hs hi).resolve_right ?_
  rintro ⟨Ξ, k, k1, k2, -, -, hsig, -⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨c1, c2, -⟩ := SevenRow.sig_circle ho ⟨e i, (e i).isLt, inner_at hn hc hi⟩ (SevenLevelEnds.foll_of hi) k1 k2 Ξ
  have a := (h l hl).1
  rw [hsig l hl] at a
  have a1 := mul_self_le_mul_self (by norm_num) a
  rw [abs_mul_abs_self] at a1
  nlinarith [mul_pos (sub_pos.2 c2) (sub_pos.2 c2)]

/-- **Past the signals the leader breaks**, if the break is not complete. -/
theorem past_leader (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Past x) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Leads x 0 i) :
    BreakMove σ n (palette col).card Q 0 (x i).1 s := by
  refine leader_breaks ho hW hQ hs hi (fun ⟨H, hH⟩ => h.not_home ho hn hc ⟨_, (homeAt_iff (image_places x)).1 hH⟩) ?_
  rintro ⟨a, -, hS⟩
  exact not_sound ho (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi.2 (h i hi).1 hS

end views

/-- **The leader is gone**, for odd `n`: it is past the signals, in a break, and one follower has place and target not below
it.  All followers are between `ρ - κ - 3/5` and `ρ`, and a follower with place or target below the leader does not rise. -/
structure Gone (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → 1 / 3 ≤ |(x l).1| ∧
    (ρ - 3 * κ - 13 / 5 ≤ (x l).2 ∧ ρ - 3 * κ - 13 / 5 ≤ (y l).2) ∧ Mode κ x ρ (x l) (y l)
  high : ∀ l, Leads x 0 l → ∃ f, Inner n (x f).1 ∧ (x l).2 ≤ (x f).2 ∧ (x l).2 ≤ (y f).2
  foll : ∀ f, Inner n (x f).1 → ((x f).2 ≤ ρ ∧ (y f).2 ≤ ρ) ∧ ρ - κ - 3 / 5 ≤ (x f).2 ∧ ρ - κ - 3 / 5 ≤ (y f).2
  turn : ∀ l, Leads x 0 l → ∀ f, Inner n (x f).1 → ((x l).2 ≤ (x f).2 ∧ (x l).2 ≤ (y f).2) ∨ (y f).2 ≤ (x f).2

theorem Gone.past (h : Gone κ x y ρ) : Past x := fun l hl =>
  ⟨(h.lead l hl).1, let ⟨f, a, b, _⟩ := h.high l hl; ⟨f, a, b⟩⟩

theorem Gone.off (h : Gone κ x y ρ) {l : Fin n} (hl : Leads x 0 l) : (x l).1 ≠ 0 := h.past.off hl

theorem Gone.floor (h : Gone κ x y ρ) {f : Fin n} (hf : Inner n (x f).1) :
    ρ - κ - 3 / 5 ≤ (x f).2 ∧ ρ - κ - 3 / 5 ≤ (y f).2 := (h.foll f hf).2

theorem Gone.below (h : Gone κ x y ρ) {l : Fin n} (hl : Leads x 0 l) : (x l).2 ≤ ρ := by
  obtain ⟨f, hf, a, -⟩ := h.high l hl
  exact a.trans (h.foll f hf).1.1

/-- A pending move of the kinds of `Mode` does not come back inside `1/3`, and stays on its side. -/
theorem mode_out {a z : ℝ × ℝ} {R : ℝ} (hM : Mode κ x R a z) (h : 1 / 3 ≤ |a.1|) : 1 / 3 ≤ |z.1| ∧ 0 ≤ a.1 * z.1 := by
  rcases hM with ⟨c, -⟩ | ⟨-, c1, c2, -⟩ | ⟨-, -, c2, ⟨c3, -⟩ | ⟨c3, -⟩⟩
  · rw [c]; exact ⟨h, mul_self_nonneg _⟩
  · exact ⟨h.trans c2, c1⟩
  · exact ⟨h.trans c3, c2⟩
  · exact ⟨by linarith, c2⟩

theorem Gone.aim_out (h : Gone κ x y ρ) {l : Fin n} (hl : Leads x 0 l) : 1 / 3 ≤ |(y l).1| :=
  (mode_out (h.lead l hl).2.2 (h.lead l hl).1).1

theorem Gone.settled (ho : Odd n) (h : Gone κ x y ρ) (hW : ∃ h, WaitX x h) : Settled x y := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  refine mode_settled ho (fun l hl => (h.lead l hl).2.2) (fun f hf => ?_) hW
  obtain ⟨a, b⟩ := h.floor hf
  constructor <;> linarith

theorem Gone.close (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Gone κ x y ρ) : Close κ x y ρ := fun i => by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rcases inner_or hn hc i with hf | ⟨b, hl⟩
  · obtain ⟨⟨a, a'⟩, b, b'⟩ := h.foll i hf
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · obtain rfl := (base_odd ho).1 hl.1
    obtain ⟨-, ⟨a, a'⟩, hM⟩ := h.lead i hl
    have b := h.below hl
    have b' := SevenRow.mode_le hM
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A move keeps the leader gone. -/
theorem gone_move (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Gone κ x y ρ) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Gone κ x' y ρ := by
  have up : ∀ f (c : ℝ), c ≤ (x f).2 → c ≤ (y f).2 → c ≤ (x' f).2 := fun f c h1 h2 => by
    by_cases hj : f = i
    · subst hj; rw [hi, SevenOver.part_snd]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [hne f hj]; exact h1
  have dn : ∀ f (c : ℝ), (x f).2 ≤ c → (y f).2 ≤ c → (x' f).2 ≤ c := fun f c h1 h2 => by
    by_cases hj : f = i
    · subst hj; rw [hi, SevenOver.part_snd]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [hne f hj]; exact h1
  have fall : ∀ l, Leads x 0 l → (x' l).2 ≤ (x l).2 := fun l hl =>
    dn l _ le_rfl (SevenRow.mode_le (h.lead l hl).2.2)
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun f hf => ?_, fun l hl f hf => ?_⟩
  · have hl := same_lead hn hc' hc hl
    obtain ⟨a, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    have mono : ∀ f, Inner n (x f).1 → (x f).2 + 1 / 10 < (x l).2 → Inner n (x' f).1 ∧ (x' f).2 ≤ (x f).2 := fun f hf hlt => by
      refine ⟨same_inner hn hc hc' hf, dn f _ le_rfl ?_⟩
      rcases h.turn l hl f hf with ⟨d, -⟩ | d
      · linarith
      · exact d
    refine ⟨?_, ⟨up l _ a3 a4, a4⟩, ?_⟩
    · by_cases hj : l = i
      · subst hj
        obtain ⟨m1, m2⟩ := mode_out hM a
        rw [hi, SevenOver.part_fst, abs_mix m2 b0 b1]
        nlinarith [mul_nonneg b0 (sub_nonneg.2 m1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a)]
      · rw [hne l hj]; exact a
    · by_cases hj : l = i
      · subst hj
        obtain ⟨m1, -, ⟨m3, -⟩, -⟩ := mode_step b0 b1 hi (h.off hl) hM
        exact mode_mono m1 fun f hf hlt => mono f hf (hlt.trans_le m3)
      · rw [hne l hj]; exact mode_mono hM mono
  · have hl := same_lead hn hc' hc hl
    obtain ⟨f, hf, a, b⟩ := h.high l hl
    exact ⟨f, same_inner hn hc hc' hf, (fall l hl).trans (up f _ a b), (fall l hl).trans b⟩
  · have hf := same_inner hn hc' hc hf
    obtain ⟨⟨a, a'⟩, b, b'⟩ := h.foll f hf
    exact ⟨⟨dn f _ a a', a'⟩, up f _ b b', b'⟩
  · have hl := same_lead hn hc' hc hl
    exact (h.turn l hl f (same_inner hn hc' hc hf)).imp
      (fun d => ⟨(fall l hl).trans (up f _ d.1 d.2), (fall l hl).trans d.2⟩) fun d => up f _ d le_rfl

/-- A *Look* keeps the leader gone, if the break is not complete. -/
theorem gone_look {q : ℝ} (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {col : Fin n → Fin m}
    (h : Gone (palette col).card x y ρ) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : SevenOver.Toward q (x i) (y' i) s) (hne : ∀ j, j ≠ i → y' j = y j) : Gone (palette col).card x y' ρ := by
  have stay : Inner n (x i).1 → (y' i).2 = (x i).2 := fun hi => by
    rw [past_follower ho hn hc h.past hW hQ hs hi] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact le_antisymm c3 c2
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun f hf => ?_, fun l hl f hf => ?_⟩
  · obtain ⟨a, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    by_cases hj : l = i
    · subst hj
      obtain ⟨W, ⟨f, hf, e1⟩, -, hd⟩ := break_dest ho hn hc (h.off hl) hW hQ (past_leader ho hn hc h.past hW hQ hs hl) hl
      have hR : W ≤ ρ := e1 ▸ (h.foll f hf).1.1
      have hW' := (h.floor hf).1
      rw [e1] at hW'
      obtain ⟨m1, m2, -⟩ := mode_look hq ⟨f, hf, e1⟩ hR hT hd
      exact ⟨a, ⟨a3, m2 _ a3 (by linarith)⟩, m1⟩
    · rw [hne l hj]; exact ⟨a, ⟨a3, a4⟩, hM⟩
  · obtain ⟨f, hf, a, b⟩ := h.high l hl
    refine ⟨f, hf, a, ?_⟩
    by_cases hj : f = i
    · subst hj; rw [stay hf]; exact a
    · rw [hne f hj]; exact b
  · by_cases hj : f = i
    · subst hj
      obtain ⟨⟨a, -⟩, b, -⟩ := h.foll f hf
      rw [stay hf]
      exact ⟨⟨a, a⟩, b, b⟩
    · rw [hne f hj]; exact h.foll f hf
  · by_cases hj : f = i
    · subst hj; exact .inr (stay hf).le
    · rw [hne f hj]; exact h.turn l hl f hf

/-- **Why `1/10` is enough for five robots and two colours**: the signal point for the own row `1` of the follower next to the
middle is `1/6 > 1/10` higher than that of the second follower on the same side. -/
theorem five_cost (Ξ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (sig 5 2 0 Ξ (0 + s * (1 : ℕ)) 1).2 - (sig 5 2 0 Ξ (0 + s * (2 : ℕ)) 1).2 = 1 / 6 := by
  rw [sig_eval 5 2 0 Ξ 1 le_rfl hs, sig_eval 5 2 0 Ξ 1 (by norm_num) hs]
  have e1 : Real.sin (theta 5 2 1 1) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, ← Real.cos_pi_div_two_sub]
    congr 1; unfold theta; push_cast; ring
  have e2 : Real.sin (theta 5 2 2 1) = Real.cos (Real.pi / 5) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1; unfold theta; push_cast; ring
  show Ξ - Real.sin (theta 5 2 1 1) / 3 - (Ξ - Real.sin (theta 5 2 2 1) / 3) = 1 / 6
  rw [e1, e2, Real.cos_pi_div_five]
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

end units

/-! ## Runs: a leader that is gone settles -/

section runs

open SevenOver (Looking unit_event robot_event completes_aims Sinks Falls epochs_falls part_le_max part_fst part_snd)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ}

/-- Every event keeps the leader gone as long as the break is not complete. -/
theorem gone_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t))
    (h : Gone (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    Gone (palette w.1.col).card (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ := by
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact h
  · rw [h3]; exact gone_move hn hc hc' h b0 b1 hj hne
  · rw [h1]; exact gone_look (div_pos hδ hFr.1).le ho hn hc h hW hQ hs hT hne

/-- **From a leader that is gone to a settled break**, for odd `n`, in `2 N + 1` epochs if `3 κ + 3` is at most `N` times the
lesser of `1/10` and the least move in grid units.  The count is that of `SevenRowRest.far_ends`, whose state `Far` needs two
followers that never go below the row. -/
theorem gone_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (h : Gone (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Settled (placesAt r α c t) (aimsAt r α c t) ∧
      Gone (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  have key : ∀ t, s ≤ t → t ≤ T → Gone κ (placesAt r α c t) (aimsAt r α c t) ρ ∧ ¬ ∃ h, WaitX (placesAt r α c t) h := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => ⟨h, fun hW => hno s le_rfl hT (h.settled ho hW) h⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨a, a'⟩ := ih (by omega)
      have b := gone_step hδ hr ho hn h2 (fr t ht) a a'
      exact ⟨b, fun hW => hno (t + 1) (by omega) hT (b.settled ho hW) b⟩
  have cells : ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
    obtain ⟨hα, e, he⟩ := id hFr
    refine ⟨e, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact fun j => (he j).1
    | succ t ht ih =>
      obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
      have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
      exact this ▸ h3
  obtain ⟨e, hc⟩ := cells
  obtain ⟨B, hA, hB⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have sA := epochs_le h1A
  have AB := epochs_le hAB
  have BT := epochs_le hB
  -- the leader
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have wide : ∀ t ≥ s, |(placesAt r α c t l).1| ≤ 1 / 2 ∧ |(aimsAt r α c t l).1| ≤ 1 / 2 := fun t ht => by
    obtain ⟨-, e', he⟩ := fr t ht
    have a := (hl₀ t ht).2
    have a' := (same_lead (x' := aimsAt r α c t) hn (fun j => (he j).1) (fun j => (he j).2) (hl₀ t ht)).2
    unfold Wide at a a'
    rw [ite_eq_left rfl] at a a'
    exact ⟨a, a'⟩
  -- after one epoch the followers rest
  have rest : ∀ t, s ≤ t → t < T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (Looking r α c t f ∨ (aimsAt r α c t f).2 = (placesAt r α c t f).2) →
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 → (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
    intro t ht htT f hf hh
    obtain ⟨a, a'⟩ := key t ht htT.le
    have look : Looking r α c t f → (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 →
          (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
      rintro ⟨h1, -, -, Q, σ, z, hQ, hs, hTo⟩
      rw [past_follower ho hn (hc t ht) a.past a' hQ hs hf] at hTo
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t f).2) hq.le (by rwa [sub_self]) le_rfl
      rw [h1]
      exact ⟨le_antisymm c3 c2, fun _ => rfl⟩
    rcases robot_event hδ hr hn h2 (fr t ht) f with ⟨β, b0, b1, h1, h3⟩ | hk
    · rcases hh with hk | hh
      · exact look hk
      · have : (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := by rw [h1, part_snd, hh]; ring
        exact ⟨by rw [h3, hh, this], fun _ => this⟩
    · exact look hk
  have inn : ∀ t t', s ≤ t → s ≤ t' → ∀ f, Inner w.1.n (placesAt r α c t f).1 → Inner w.1.n (placesAt r α c t' f).1 :=
    fun t t' h1 h3 f hf => same_inner hn (hc t h1) (hc t' h3) hf
  have still : ∀ t, A ≤ t → t ≤ T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 = (placesAt r α c A f).2 := by
    have base : ∀ f, Inner w.1.n (placesAt r α c A f).1 → (aimsAt r α c A f).2 = (placesAt r α c A f).2 := by
      intro f hf
      obtain ⟨u, hu, huA⟩ := h1A
      have huA : u ≤ A := huA
      obtain ⟨a, b, a1, a2, a3, a4, -⟩ := hu.2 f
      have : ∀ t, a + 1 ≤ t → t ≤ A → (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _
          exact (rest a a1 (by omega) f (inn A a sA a1 f hf)
            (.inl ((unit_event hδ hr hn h2 (fr a a1)).2.2 f a4))).1
        | succ t ht ih =>
          intro h3
          exact (rest t (by omega) (by omega) f (inn A t sA (by omega) f hf) (.inr (ih (by omega)))).1
      exact this A (by omega) le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ f hf => ⟨base f hf, rfl⟩
    | succ t ht ih =>
      intro h3 f hf
      have hf := inn (t + 1) t (by omega) (by omega) f hf
      obtain ⟨a, a'⟩ := ih (by omega) f hf
      obtain ⟨b, b'⟩ := rest t (by omega) (by omega) f hf (.inr a)
      exact ⟨b, (b' a).trans a'⟩
  -- the least height of a follower
  obtain ⟨g, hg, hmin⟩ : ∃ g, Inner w.1.n (placesAt r α c A g).1 ∧ ∀ f, Inner w.1.n (placesAt r α c A f).1 →
      (placesAt r α c A g).2 ≤ (placesAt r α c A f).2 := by
    obtain ⟨f₀, hf₀⟩ := inner_ex hn (hc A sA)
    obtain ⟨g, hg, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c A f).1)
      (fun f => (placesAt r α c A f).2) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₀⟩⟩
    exact ⟨g, (Finset.mem_filter.1 hg).2, fun f hf => hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)⟩
  set W := (placesAt r α c A g).2 with hWd
  have hWρ : ρ - κ - 3 / 5 ≤ W := by
    exact ((key A sA (by omega)).1.floor hg).1
  -- a Look of the leader
  have look : ∀ t, A ≤ t → t < T → Looking r α c t l →
      (|(placesAt r α c t l).1| ≤ 2 / 5 ∧ W + 1 / 10 < (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(placesAt r α c t l).1| ≤ |(aimsAt r α c (t + 1) l).1| ∧
        1 / 2 - |(aimsAt r α c (t + 1) l).1| ≤ max 0 (1 / 2 - |(placesAt r α c t l).1| - δ / α)) ∨
      ((placesAt r α c t l).2 ≤ W - 2 * κ - 2 ∧ (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α)) ∨
      (W - 2 * κ - 2 < (placesAt r α c t l).2 ∧ (aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧
        (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) ≤ max 0 ((placesAt r α c t l).2 - (W - 2 * κ - 2) - δ / α)) := by
    rintro t ht htT ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    have hst := sA.trans ht
    obtain ⟨a, a'⟩ := key t hst htT.le
    obtain ⟨V, ⟨f, hf, e1⟩, hV, hd⟩ := break_dest ho hn (hc t hst) (a.off (hl₀ t hst)) a' hQ
        (past_leader ho hn (hc t hst) a.past a' hQ hs (hl₀ t hst)) (hl₀ t hst)
    have eV : V = W := by
      refine le_antisymm ?_ ?_
      · have h1 := inn A t sA hst g hg
        exact (hV g h1).trans (still t ht htT.le g h1).2.le
      · rw [← e1, (still t ht htT.le f hf).2]
        exact hmin f (inn t A hst sA f hf)
    subst eV
    rcases hd with ⟨d, d1, S, t1, t3, rfl⟩ | ⟨d, S, t1, t3, rfl⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, -, g3, -⟩ := toward_side hq.le hTo t1 t3
      obtain ⟨g3, -, g5⟩ := g3 (by linarith)
      exact .inl ⟨d, d1, g1, g3, g5⟩
    · obtain ⟨g1, -, g3, g4⟩ := toward_side hq.le hTo t1 t3
      refine .inr (.inl ⟨by linarith, g1, ?_⟩)
      rcases le_total |(placesAt r α c t l).1| (2 / 5) with k | k
      · obtain ⟨k1, k2, k3⟩ := g3 k
        rw [abs_of_nonpos (show |(aimsAt r α c (t + 1) l).1| - 2 / 5 ≤ 0 by linarith),
          abs_of_nonpos (show |(placesAt r α c t l).1| - 2 / 5 ≤ 0 by linarith), neg_sub, neg_sub]
        exact ⟨by linarith, k3⟩
      · obtain ⟨k1, k2, k3⟩ := g4 k
        rw [abs_of_nonneg (show 0 ≤ |(aimsAt r α c (t + 1) l).1| - 2 / 5 by linarith),
          abs_of_nonneg (show 0 ≤ |(placesAt r α c t l).1| - 2 / 5 by linarith)]
        exact ⟨by linarith, k3⟩
    · obtain ⟨g1, -, g3, g4⟩ := hTo.vert hq.le (by linarith)
      exact .inr (.inr ⟨by linarith, g1, g3, g4⟩)
  have aim_at : ∀ t, Looking r α c t l → aimsAt r α c t l = placesAt r α c t l := fun t hk => hk.2.1
  -- places and targets of the leader: no move up, one side
  have mode : ∀ t, s ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
    intro t ht htT
    obtain ⟨-, -, hM⟩ := (key t ht htT).1.lead l (hl₀ t ht)
    rcases hM with ⟨a, -, a1⟩ | ⟨a, a1, -⟩ | ⟨a, -, a1, -⟩
    · exact ⟨a1, by rw [a]; exact mul_self_nonneg _⟩
    · exact ⟨a.le, a1⟩
    · exact ⟨a.le, a1⟩
  -- the leader comes down
  obtain ⟨u, Au, uB, hu⟩ : ∃ u, A ≤ u ∧ u ≤ B ∧ (aimsAt r α c u l).2 ≤ W - 2 * κ - 2 := by
    by_contra hcon
    push Not at hcon
    have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
    have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
      (X := fun t => (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|))
      (Y := fun t => (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAB
      (fun t h1 h3 => by
        rcases robot_event hδ hr hn h2 (fr t (sA.trans h1)) l with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          have m := (mode t (sA.trans h1) (by omega)).2
          show (placesAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
          rw [k1, part_fst, part_snd, abs_mix m b0 b1]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
            (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)
          have c1 := hcon t h1 h3.le
          rw [aim_at t hk] at c1 ⊢
          rcases look t h1 (by omega) hk with ⟨-, -, a1, a3, -⟩ | ⟨a1, -⟩ | ⟨-, a1, a3, -⟩
          · linarith
          · linarith
          · rw [a1]; linarith)
      (fun t h1 h3 => ⟨fun hk => by
        have hk := (unit_event hδ hr hn h2 (fr t (sA.trans h1))).2.2 l hk
        have c1 := hcon t h1 h3.le
        have c3 := hcon (t + 1) (by omega) (by omega)
        rw [aim_at t hk] at c1
        have m1 := min_le_left (δ / α) (1 / 10)
        have m3 := min_le_right (δ / α) (1 / 10)
        refine le_max_of_le_right ?_
        show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|) - _
        rcases look t h1 (by omega) hk with ⟨a, -, a1, -, a3⟩ | ⟨a1, -⟩ | ⟨-, a1, -, a3⟩
        · rcases le_max_iff.1 a3 with a3 | a3 <;> linarith
        · linarith
        · rw [a1]
          rcases le_max_iff.1 a3 with a3 | a3 <;> linarith,
        fun hk => by simp only [completes_aims hk]⟩)
    have b1 : max ((placesAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c A l).1|))
        ((aimsAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
      have a := (key A sA (by omega)).1.below (hl₀ A sA)
      have a3 := ((key A sA (by omega)).1.lead l (hl₀ A sA)).1
      have a4 := (key A sA (by omega)).1.aim_out (hl₀ A sA)
      have a1 := (mode A sA (by omega)).1
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith
      · linarith
    rw [max_eq_left b1] at f
    have f := (le_max_right _ _).trans f
    have := hcon B AB le_rfl
    linarith [(wide B (sA.trans AB)).2]
  have low : ∀ t, u ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ W - 2 * κ - 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hu
    | succ t ht ih =>
      intro h3
      have i1 := ih (by omega)
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · rw [k3]; exact i1
      · rw [aim_at t hk] at i1
        rcases look t (by omega) (by omega) hk with ⟨-, -, a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, a1, -⟩ <;> linarith
  -- then it goes to `2/5`
  have side : ∀ t, B ≤ t → t < T → Looking r α c t l →
      |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α) := by
    intro t h1 h3 hk
    have i1 := low t (by omega) h3.le
    rw [aim_at t hk] at i1
    rcases look t (by omega) h3 hk with ⟨-, a1, -⟩ | ⟨-, -, a1⟩ | ⟨a1, -⟩
    · linarith
    · exact a1
    · linarith
  have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => |(|(placesAt r α c t l).1| - 2 / 5)|)
    (Y := fun t => |(|(aimsAt r α c t l).1| - 2 / 5)|) N hB
    (fun t h1 h3 => by
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        have m := (mode t (by omega) h3.le).2
        show |(|(placesAt r α c (t + 1) l).1| - 2 / 5)| ≤ max |(|(placesAt r α c t l).1| - 2 / 5)| |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [k1, part_fst, abs_mix m b0 b1]
        refine le_trans ?_ (part_le_max b0 b1)
        have e1 : |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) - 2 / 5 =
            (1 - β) * (|(placesAt r α c t l).1| - 2 / 5) + β * (|(aimsAt r α c t l).1| - 2 / 5) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [aim_at t hk]
        exact (side t h1 h3 hk).1)
    (fun t h1 h3 => ⟨fun hk => (side t h1 h3 ((unit_event hδ hr hn h2 (fr t (by omega))).2.2 l hk)).2,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |(|(placesAt r α c B l).1| - 2 / 5)| |(|(aimsAt r α c B l).1| - 2 / 5)| - N * (δ / α) ≤ 0 := by
    obtain ⟨a, a'⟩ := wide B (by omega)
    have m1 := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sub_nonpos]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [abs_nonneg (placesAt r α c B l).1, abs_nonneg (aimsAt r α c B l).1]
  rw [max_eq_left b1] at f
  have f := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))
  have sT : s ≤ T := by omega
  obtain ⟨a, a'⟩ := key T sT le_rfl
  have hWT : ∀ f, Inner w.1.n (placesAt r α c T f).1 → W ≤ (placesAt r α c T f).2 := fun f hf => by
    rw [(still T (by omega) le_rfl f hf).2]; exact hmin f (inn T A sT sA f hf)
  have hlow := low T (by omega) le_rfl
  have hh : (placesAt r α c T l).2 ≤ W - 2 * κ - 2 := by
    obtain ⟨-, -, hM⟩ := a.lead l (hl₀ T sT)
    rcases hM with ⟨-, d, -⟩ | ⟨d, -, -, f, hf, d1⟩ | ⟨d, -⟩
    · exact absurd (by linarith) d
    · linarith [hWT f hf]
    · linarith
  refine a' ⟨(placesAt r α c T l).2, fun b l' hl' => ?_, fun f hf => by linarith [hWT f hf]⟩
  obtain rfl := (base_odd ho).1 hl'.1
  rw [lead_one hn (hc T sT) hl' (hl₀ T sT), offs_mid]
  exact ⟨by linarith, rfl⟩

/-- **A leader that is gone ends the start**, near the row `ρ`, in `61` times `epochs` epochs. -/
theorem done_of_gone (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (h : Gone (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (61 * epochs δ w.1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u := by
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 hn hsp
  obtain ⟨u, su, uT, a, b⟩ := gone_ends hδ hr ho hn h2 hFr h hN (epochs_fewer hT (by omega))
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  exact ⟨u, su, uT, .inr (.inl a), b.close ho hn (hc u su)⟩

/-! ## One statement for the two rests -/

/-- **The leader rests on the middle column, and a service with wrong targets begins**: either all robots are on one height, the
leader has a good *Look*, and an old move breaks the service of this *Look* at height `h`, `ρ - 1/10 ≤ h ≤ ρ`; or the follower
next to the middle has a target more than `1/10` below the row. -/
def Rest (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (t : ℕ) : Prop :=
  (SevenCalledEnds.Halted r α c ρ t ∧ (∃ l, Leads (placesAt r α c t) 0 l ∧ SevenRowRest.Good r α c t l) ∧
    ∃ h e, (ρ - 1 / 10 ≤ h ∧ h ≤ ρ) ∧ SevenLevelEnds.Parted r α c ρ h t e) ∨ SevenSideEnds.Served r α c ρ t

/-- From a level row with old targets, `98` times `epochs` epochs and `M` more: the start is over near the row, or a state
`Rest` is reached with `M` epochs left. -/
theorem rest_of_halted (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T M : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hH : SevenCalledEnds.Halted r α c ρ s) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hT : r.EpochsBetween (98 * epochs δ w.1 + M) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u) ∨ ∃ t, s ≤ t ∧ Rest r α c ρ t ∧ r.EpochsBetween M t T := by
  have hE := (SevenRowRest.budget hδ hFr.1 hn hsp).1
  obtain ⟨A, hA, hAT⟩ := epochs_add (97 * epochs δ w.1) (epochs_fewer hT (a' := 97 * epochs δ w.1 + (1 + M)) (by omega))
  have AT := epochs_le hAT
  rcases SevenLevelEnds.halted_called hδ hr ho hn h2 hFr hH hsp hA with ⟨u, su, uA, hO, hC⟩ | ⟨t, l, st, tA, hHt, hl, hG⟩
  · exact .inl ⟨u, su, by omega, hO, hC⟩
  have hFt := p2_frame δ hδ w r hr hn h2 α c s hFr t st
  have htT := epochs_earlier tA hAT
  obtain ⟨u, ⟨u', he, hu'⟩, huT⟩ := epochs_add 1 htT
  have hu' : u' ≤ u := hu'
  have uT := epochs_le huT
  obtain ⟨η, ⟨h1, h3⟩, hK⟩ := SevenLevelEnds.kept_of_halted ho hn h2 hFt hHt
  rcases SevenLevelEnds.kept_ends hδ hr ho hn h2 hFt hl hK (SevenLevelEnds.good_eye hδ hr hn h2 hFt hG) h1 h3 he with
    ⟨v, tv, vu, hO, hC⟩ | ⟨e, -, hP⟩
  · exact .inl ⟨v, by omega, by omega, hO, hC⟩
  · exact .inr ⟨t, st, .inl ⟨hHt, ⟨l, hl, hG⟩, η, e, ⟨h1, h3⟩, hP⟩, epochs_fewer htT (by omega)⟩

/-- **From a dropped row**, whether the leader is on the middle column or not, `197` times `epochs` epochs and `M` more: the start
is over near the row, or a state `Rest` is reached with `M` epochs left. -/
theorem rest_of_dropped (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T M : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hD : SevenRowRest.Dropped r α c ρ s) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hT : r.EpochsBetween (197 * epochs δ w.1 + M) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u) ∨ ∃ t, s ≤ t ∧ Rest r α c ρ t ∧ r.EpochsBetween M t T := by
  have halted : ∀ t, s ≤ t → r.EpochsBetween (98 * epochs δ w.1 + M) t T → SevenCalledEnds.Halted r α c ρ t →
      (∃ u, s ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u) ∨ ∃ t, s ≤ t ∧ Rest r α c ρ t ∧ r.EpochsBetween M t T := by
    intro t st htT hH
    rcases rest_of_halted hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hH hsp htT with
      ⟨u, tu, uT, h⟩ | ⟨u, tu, h, h'⟩
    · exact .inl ⟨u, by omega, uT, h⟩
    · exact .inr ⟨u, by omega, h, h'⟩
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  by_cases h0 : (placesAt r α c s l).1 = 0
  · obtain ⟨A, hA, hAT⟩ := epochs_add (95 * epochs δ w.1) (epochs_fewer hT
      (a' := 95 * epochs δ w.1 + (98 * epochs δ w.1 + M)) (by omega))
    have AT := epochs_le hAT
    rcases SevenCalledEnds.middle_ends hδ hr ho hn h2 hFr hl h0 hD hsp hA with ⟨u, su, uA, hO, hC⟩ | ⟨t, st, tA, -, hH⟩
    · exact .inl ⟨u, su, by omega, hO, hC⟩
    · exact halted t st (epochs_earlier tA hAT) hH
  · rcases SevenSideEnds.dropped_ends hδ hr ho hn h2 (M := 98 * epochs δ w.1 + M) hFr hl h0 hD hsp
      (epochs_fewer hT (by omega)) with h | ⟨t, st, htT, hH | hS⟩
    · exact .inl h
    · exact halted t st htT hH
    · exact .inr ⟨t, st, .inr hS, epochs_fewer htT (by omega)⟩

end runs

section final

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **What is left for odd `n`**, STATED ONLY: a run comes from a dropped row (`Dropped` at time `s`) to a state `Rest` at time `t`.
Then in time the start is over near the row `ρ`, **or the leader is gone**: `1/3` off the middle column, in a break, not above
some follower. -/
def ColumnEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → SevenRowRest.Dropped r α c ρ s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ t, s ≤ t → Rest r α c ρ t → ∀ T, r.EpochsBetween (C * epochs δ w.1) t T →
    ∃ u, t ≤ u ∧ u ≤ T ∧ (SevenSideEnds.Done r α c ρ u ∨
      Gone (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ)

/-- `ColumnEnds` asks for no more than the two rests together. -/
theorem columnEnds_of (h : SevenLevelEnds.PartedEnds) (h' : SevenSideEnds.ServedEnds) : ColumnEnds := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', fun δ hδ w hn ho h2 r hr α c ρ s hFr _ hsp t st hR T hT => ?_⟩
  have hFt := p2_frame δ hδ w r hr hn h2 α c s hFr t st
  rcases hR with ⟨hH, hG, η, e, -, hP⟩ | hS
  · obtain ⟨u, tu, uT, hu⟩ := h δ hδ w hn ho h2 r hr α c ρ t hFt hH hG η e hP hsp T
      (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    exact ⟨u, tu, uT, .inl hu⟩
  · obtain ⟨u, tu, uT, hu⟩ := h' δ hδ w hn ho h2 r hr α c ρ t hFt hS hsp T
      (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    exact ⟨u, tu, uT, .inl hu⟩

/-- **`CalledEnds` from the one statement `ColumnEnds`.** -/
theorem calledEnds_of_column (h : ColumnEnds) : SevenRowRest.CalledEnds := by
  obtain ⟨C, h⟩ := h
  refine ⟨197 + (C + 61), fun δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp T hT _ => ?_⟩
  rw [Nat.add_mul] at hT
  rcases rest_of_dropped hδ hr ho hn h2 hFr hD hsp hT with h3 | ⟨t, st, hR, htT⟩
  · exact h3
  rw [Nat.add_mul] at htT
  obtain ⟨B, hB, hBT⟩ := epochs_add _ htT
  have BT := epochs_le hBT
  obtain ⟨u, tu, uB, hu | hu⟩ := h δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp t st hR B hB
  · exact ⟨u, by omega, by omega, hu⟩
  · obtain ⟨v, uv, vT, hv⟩ := done_of_gone hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr u (by omega)) hu hsp
      (epochs_earlier uB hBT)
    exact ⟨v, by omega, vT, hv⟩

/-- **`RowOver` for all odd `n` from the one statement `ColumnEnds`.** -/
theorem rowOver_odd_of_column (h : ColumnEnds) : SevenRowRest.RowOverFor Odd :=
  SevenRowRest.rowOver_odd_of (calledEnds_of_column h)

end final

end SevenColumnEnds

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
