module

public import MobilityMatters.Survey.Separation.Async.SevenPhi
public import MobilityMatters.Survey.Separation.Async.SixRun

@[expose] public section

/-!
# Seventh revision for `separation/async`: `FewReturns` is false, the returns are not bounded

Hub task 7173.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, S3, on pp. 187-189: a leader comes back at most `n` times | `SevenFewReturns.not_fewReturns : ¬ FewReturns` | REFUTED: the negation is PROVED, no hypothesis |
| ours: for every `k` an admitted run from one idle start that is a frame, with `k` returns of one leader | `SevenFewReturns.many_returns` | PROVED, `n = 6`, two colours, `δ = 1/8` |
| ours: no function of `n` bounds the returns | `SevenFewReturns.no_bound` | PROVED, no hypothesis |
| ours: the three *Looks* of the run | `SevenFewReturns.dest_out`, `dest_down`, `dest_up` | PROVED |
| ours: when the places of the run are sound | `SevenFewReturns.sound`, `SevenFewReturns.unsound` | PROVED |
| ours: the start is not over during the run | `SevenFewReturns.not_over` | PROVED, for the states of the run |
| `Span`, `StartEnds`, `RowOver`, `OverClean` | | NOT STATED here: neither proved nor refuted |

## The run

Folded units, spacing `1`, heights from `Ξ = 0`; the robots `2` and `3` lead, with the bases `-5/2` and `5/2`.  The colours
are `0, 0, 1, 1, 0, 0`: no follower has the colour of the leaders.  All robots are idle at the start.

| robot | 0 | 1 | 2 (leads) | 3 (leads) | 4 | 5 |
|---|---|---|---|---|---|---|
| height | -3/2 | -3/2 | 0 | -11/8 | -13/8 | -3/2 |

Both leaders are on their base columns.  The row of colour `0` is `-3/2`; follower `4`, the nearest to leader `3`, is `1/8`
below it.

1. Leader `2` looks.  The places are not sound, and a follower is more than `3/4` below: its target is `1/2` outside.  This
   move stays pending, so the start is not over (neither `Clean` nor `Settled` nor `Homing`).
2. Leader `3` looks at `-11/8`.  The places are sound for no own colour: a leader is between `Ξ` and its row only if it is
   called by a full `1/4`, and follower `4` is off by `1/8`.  No follower is more than `3/4` below, so the break goes
   straight down.  The scheduler stops the leader after `1/8`, exactly on the row `-3/2`.
3. Leader `3` looks at `-3/2`.  It does not know its colour.  For the own colour `0` it is on its row and follower `4` calls
   it: the places are sound.  No follower has the colour of the other leader, so the rule sends leader `3` **up** to `Ξ`.
   The scheduler stops it after `1/8`, at `-11/8`.  Go to 2.

Every turn is one return.  The scheduler can do any number of turns before it lets the other robots act; then the run is
continued fairly.

**Why the argument "one ray gives one return" (`Async/SevenReturns.lean`) does not help.**  It is about a leader inside its
base.  On the base column a sound *Look* can send a leader up and an unsound one down, past the same height.

## What falls and what does not

* `cleanInTime_of`, `main_of_parts`, `theorem2_of_parts` (`Async/RevisedSeven.lean`), `theorem2_of_start`
  (`Async/SevenService.lean`), and `SevenStartEnds.startEnds_of_stretch`, `SevenStartEnds.startEnds_of`,
  `cleanInTime_of_startEnds`, `theorem2_of_startEnds` (`Async/SevenStartEnds.lean`) have the false `FewReturns` as a
  hypothesis: they give nothing until it is replaced.
* `StartEnds`, `Span`, `RowOver`, `OverClean` are not refuted, and neither is the program: by hand (no Lean statement), all
  `k` returns lie inside **one** epoch, since leader `2` does not end its move.  So the time is not affected.
* **A proposal, not proved and not searched.**  The count in `SevenStartEnds.startEnds_of_stretch` uses one bad and one good
  *Look* in different stretches of the run.  It may be enough to bound the returns that have a whole epoch between the two
  *Looks*; this run has none.  No accepted file was changed.

## Search

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`**, about 22 CPU-minutes: beam search scored by returns, stops
at all special points, from starts with one leader low on its base column and the other one near its rays.

* `n = 6`: 10 returns in 45 steps with two colours, 9 with three; no turn uses a ray.  **In that search one colour could
  belong to a single robot, which the model forbids**; the start above is the corrected one.  It was replayed for 8 turns;
  its heights are binary fractions.  The proof does not depend on the search.
* `n = 8`: 5.  Odd `n`: 1 for `n = 5, 7`, where earlier searches had seen none.
* Returns on rays: at most `n/2 - 1`, as in task 7162.
* **Control**: this rule with the starts of task 7162 gave only 2 returns for `n = 6`.  The transient homecoming of task 7160
  was not searched for again.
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

namespace SevenFewReturns

open Dodge (spotX foldX base_six cellOf inner_of in_zero spotX_mono cell_pos frame_at shape_at)
open SevenPhi (base_l base_r offs_l offs_r)

/-! ## The team -/

/-- The colours: all followers have colour `0`, both leaders colour `1`. -/
def hue : Fin 6 → Fin 2 := ![0, 0, 1, 1, 0, 0]

/-- The heights, from `Ξ`: leader `3` is at `h`, follower `4` is `1/8` below its row, the other followers are on it. -/
def hts (h : ℝ) : Fin 6 → ℝ := ![-(3 / 2), -(3 / 2), 0, h, -(13 / 8), -(3 / 2)]

/-- The places in the plane; both leaders stand on their base columns. -/
abbrev plc (h : ℝ) : Fin 6 → P := cexPos (spotX 0 0) (hts h)

/-- The same places in folded grid units. -/
def fld (h : ℝ) (j : Fin 6) : ℝ × ℝ := (foldX 0 0 j, hts h j)

theorem plc_inj (h : ℝ) : Function.Injective (plc h) := cexPos_inj (spotX_mono in_zero.ok in_zero.ok)

theorem hue_two (i : Fin 6) : ∃ j, j ≠ i ∧ hue j = hue i := by revert i; decide

theorem hue_zero : ∀ j, j ≠ 2 → j ≠ 3 → hue j = 0 := by decide

/-- The world: leader `3` starts `1/8` above the row of the followers. -/
def team : ColouredWorld := ⟨6, 2, hue, plc (-(11 / 8))⟩

theorem team_wf : team.WellFormed := ⟨by show 0 < 6; norm_num, plc_inj _, hue_two⟩

/-- The world, with its conditions. -/
abbrev tw : SepWorld := ⟨team, team_wf⟩

theorem shape_plc (h : ℝ) : shape 6 1 0 (plc h) = fld h := funext fun j => shape_at in_zero.ok in_zero.ok _ j

theorem fx2 : foldX 0 0 2 = -(5 / 2) := by show (-(5 / 2) - 0 : ℝ) = _; norm_num
theorem fx3 : foldX 0 0 3 = 5 / 2 := by show (5 / 2 + 0 : ℝ) = _; norm_num

theorem card_pal : (palette hue).card = 2 := by unfold palette; decide
theorem rk_pal : rk (palette hue) 0 = 1 := by unfold rk palette; decide
theorem mem_pal (a : Fin 2) : a ∈ palette hue := by revert a; unfold palette; decide

theorem wide_2 : Wide (foldX 0 0 2) (-(5 / 2)) := by
  rw [fx2, wide_neg_half (by norm_num)]; constructor <;> norm_num
theorem wide_3 : Wide (foldX 0 0 3) (5 / 2) := by
  rw [fx3, wide_half (by norm_num)]; constructor <;> norm_num

/-- A robot leads, or it is a follower: `4` is at `-13/8`, the others at `-3/2`. -/
theorem robot_cases (j : Fin 6) : j = 2 ∨ j = 3 ∨ (Inner 6 (foldX 0 0 j) ∧ hue j = 0 ∧
    ((j = 4 ∧ ∀ h, hts h j = -(13 / 8)) ∨ (j ≠ 4 ∧ ∀ h, hts h j = -(3 / 2)))) := by
  fin_cases j
  · exact .inr (.inr ⟨inner_of (by show |(-(1 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos]), rfl, .inr ⟨by decide, fun _ => rfl⟩⟩)
  · exact .inr (.inr ⟨inner_of (by show |(-(3 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos]), rfl, .inr ⟨by decide, fun _ => rfl⟩⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨inner_of (by show |(3 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos]), rfl, .inl ⟨rfl, fun _ => rfl⟩⟩)
  · exact .inr (.inr ⟨inner_of (by show |(1 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos]), rfl, .inr ⟨by decide, fun _ => rfl⟩⟩)

theorem inner_0 : Inner 6 (foldX 0 0 0) := inner_of (by show |(-(1 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos])
theorem inner_1 : Inner 6 (foldX 0 0 1) := inner_of (by show |(-(3 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos])
theorem inner_4 : Inner 6 (foldX 0 0 4) := inner_of (by show |(3 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos])

/-- Who leads. -/
theorem lead_cases {b : ℝ} {j : Fin 6} (hb : Base 6 b) (hw : Wide (foldX 0 0 j) b) :
    (j = 2 ∧ b = -(5 / 2)) ∨ (j = 3 ∧ b = 5 / 2) := by
  rcases robot_cases j with rfl | rfl | ⟨h, -⟩
  · exact .inl ⟨rfl, wide_unique (by norm_num) hb base_l hw wide_2⟩
  · exact .inr ⟨rfl, wide_unique (by norm_num) hb base_r hw wide_3⟩
  · exact absurd hw (h b hb)

/-- Who follows. -/
theorem foll_cases {j : Fin 6} (hf : Foll 6 (foldX 0 0 j)) : hue j = 0 ∧
    ((j = 4 ∧ ∀ h, hts h j = -(13 / 8)) ∨ (j ≠ 4 ∧ ∀ h, hts h j = -(3 / 2))) := by
  rcases robot_cases j with rfl | rfl | ⟨-, h⟩
  · refine absurd ?_ (hf _ base_l)
    unfold Near; rw [fx2]; norm_num
  · refine absurd ?_ (hf _ base_r)
    unfold Near; rw [fx3]; norm_num
  · exact h

theorem foll_lead {j : Fin 6} (hf : Foll 6 (foldX 0 0 j)) : j ≠ 2 ∧ j ≠ 3 := by
  constructor <;> rintro rfl
  · exact absurd (foll_cases hf).1 (by decide)
  · exact absurd (foll_cases hf).1 (by decide)

/-! ## Which places are sound -/

/-- The robots with the heights of `fld h` from `v` and the colours `d`. -/
def scn (h v : ℝ) (d : Fin 6 → Fin 2) (j : Fin 6) : (ℝ × ℝ) × Fin 2 := ((foldX 0 0 j, hts h j - v), d j)

/-- **Only one `Ξ` can be read**: a set of robots that contains the followers `0`, `1`, `4`, of colour `0`, in which every
follower that is off its row calls a leader, has `Ξ` at the height `0`. -/
theorem xi_eq {S : GridView 2} {h v Ξ : ℝ} {d : Fin 6 → Fin 2} (hd : ∀ j, j ≠ 2 → j ≠ 3 → d j = 0)
    (m : ∀ j, j ≠ 2 → j ≠ 3 → scn h v d j ∈ S)
    (hc : off (palette hue) Ξ (scn h v d 0) ≠ 0 → ∃ b, Calls 6 (palette hue) S Ξ (scn h v d 0) b) : Ξ = -v := by
  have h0 : off (palette hue) Ξ (scn h v d 0) = 0 := by
    by_contra hne
    obtain ⟨b, hb, hcl, -⟩ := hc hne
    rcases (base_six _).1 hb with rfl | rfl
    · have := hcl _ (m 4 (by decide) (by decide)) inner_4.foll ((hd 4 (by decide) (by decide)).trans (hd 0 (by decide) (by decide)).symm)
      change |(-(1 / 2) : ℝ) - 5 / 2| ≤ |(3 / 2 : ℝ) - 5 / 2| at this
      norm_num [abs_of_pos, abs_of_neg] at this
    · have := hcl _ (m 1 (by decide) (by decide)) inner_1.foll ((hd 1 (by decide) (by decide)).trans (hd 0 (by decide) (by decide)).symm)
      change |(-(1 / 2) : ℝ) - -(5 / 2)| ≤ |(-(3 / 2) : ℝ) - -(5 / 2)| at this
      norm_num [abs_of_pos, abs_of_neg] at this
  have e : off (palette hue) Ξ (scn h v d 0) = -(3 / 2) - v - (Ξ - (((rk (palette hue) (d 0) : ℕ) : ℝ) + 1 / 2)) := rfl
  rw [e, hd 0 (by decide) (by decide), rk_pal] at h0
  push_cast at h0
  linarith

/-- The offset of a robot of colour `0`. -/
theorem off_eq {h v : ℝ} {d : Fin 6 → Fin 2} {j : Fin 6} (hd : d j = 0) :
    off (palette hue) (-v) (scn h v d j) = hts h j + 3 / 2 := by
  have e : off (palette hue) (-v) (scn h v d j) = hts h j - v - (-v - (((rk (palette hue) (d j) : ℕ) : ℝ) + 1 / 2)) := rfl
  rw [e, hd, rk_pal]; push_cast; ring

/-- Follower `4` calls only leader `3`. -/
theorem calls_4 {S : GridView 2} {h v b : ℝ} {d : Fin 6 → Fin 2} (hd : d 4 = 0)
    (hc : Calls 6 (palette hue) S (-v) (scn h v d 4) b) : b = 5 / 2 := by
  obtain ⟨hb, -, ⟨-, ho⟩ | ⟨h0, -⟩⟩ := hc
  · rcases (base_six _).1 hb with rfl | rfl
    · rfl
    · change (0 : ℝ) ≤ 3 / 2 * -(5 / 2) at ho; norm_num at ho
  · rw [off_eq hd] at h0
    change (0 : ℝ) < -(13 / 8) + 3 / 2 at h0; norm_num at h0

/-- **Off the row, leader `3` makes the places unsound**, whatever colours the leaders have. -/
theorem unsound {h : ℝ} (h1 : h ≠ -(3 / 2)) (h2 : h ≠ 0) {d : Fin 6 → Fin 2} (hd : ∀ j, j ≠ 2 → j ≠ 3 → d j = 0) :
    ¬ Sound 6 (palette hue) (Finset.univ.image fun j => (fld h j, d j)) := by
  have eS : (Finset.univ.image fun j => (fld h j, d j)) = Finset.univ.image (scn h 0 d) :=
    Finset.image_congr fun j _ => Prod.ext (Prod.ext rfl (sub_zero _).symm) rfl
  rw [eS]
  have m : ∀ j, scn h 0 d j ∈ Finset.univ.image (scn h 0 d) := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rintro ⟨-, Ξ, ⟨⟨q, hq, q', hq', hf, hf', hne⟩, -⟩ | ⟨hF, hL⟩⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
    exact hne ((hd j (foll_lead hf).1 (foll_lead hf).2).trans (hd j' (foll_lead hf').1 (foll_lead hf').2).symm)
  · have hΞ := xi_eq hd (fun j _ _ => m j) fun hne => by
      obtain ⟨b, -, -, -, -, hc⟩ := ((hF _ (m 0) inner_0.foll).2 hne).2.1
      exact ⟨b, hc⟩
    subst hΞ
    have d4 := hd 4 (by decide) (by decide)
    have o4 : off (palette hue) (-0) (scn h 0 d 4) ≠ 0 := by
      rw [off_eq d4]; show (-(13 / 8) + 3 / 2 : ℝ) ≠ 0; norm_num
    obtain ⟨b, l, hl, hw, hcl, hc⟩ := ((hF _ (m 4) inner_4.foll).2 o4).2.1
    obtain rfl := calls_4 d4 hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    rcases lead_cases base_r hw with ⟨-, h⟩ | ⟨rfl, -⟩
    · norm_num at h
    have d3 : d 3 = 0 := hcl.trans d4
    rcases hL _ base_r _ (m 3) wide_3 with ⟨-, -, hR⟩ | hR | ⟨-, -, -, q, hq, hf, -, -, hR⟩ | ⟨hR, -⟩
    · have h3 : off (palette hue) (-0) (scn h 0 d 3) = 0 := sub_eq_zero.2 hR
      rw [off_eq d3] at h3
      change h + 3 / 2 = 0 at h3
      exact h1 (by linarith)
    · have h3 := congrArg Prod.snd hR
      change h - 0 = -0 at h3
      exact h2 (by linarith)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [off_eq (hd j (foll_lead hf).1 (foll_lead hf).2)] at hR
      rcases (foll_cases hf).2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hR <;> norm_num [abs_of_pos, abs_of_neg] at hR
    · exact o4 (sub_eq_zero.2 (hR _ (m 4) inner_4.foll))

/-- **On the row, leader `3` finds the places sound** when it takes `0` for its own colour: it is on the row of this colour,
and follower `4` calls it. -/
theorem sound : Sound 6 (palette hue)
    (Finset.univ.image fun j => (fld (-(3 / 2)) j, if j = 3 then (0 : Fin 2) else hue j)) := by
  obtain ⟨d, ed⟩ : ∃ d : Fin 6 → Fin 2, d = fun j => if j = 3 then (0 : Fin 2) else hue j := ⟨_, rfl⟩
  have hd : ∀ j, j ≠ 2 → d j = 0 := by rw [ed]; decide
  have d2 : d 2 = 1 := by rw [ed]; decide
  have eS : (Finset.univ.image fun j => (fld (-(3 / 2)) j, if j = 3 then (0 : Fin 2) else hue j)) =
      Finset.univ.image (scn (-(3 / 2)) 0 d) :=
    Finset.image_congr fun j _ => Prod.ext (Prod.ext rfl (sub_zero _).symm) (by rw [ed]; rfl)
  rw [eS]
  have m : ∀ j, scn (-(3 / 2)) 0 d j ∈ Finset.univ.image (scn (-(3 / 2)) 0 d) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have o4 : off (palette hue) (-0) (scn (-(3 / 2)) 0 d 4) = -(1 / 8) := by
    rw [off_eq (hd 4 (by decide))]; show (-(13 / 8) + 3 / 2 : ℝ) = _; norm_num
  refine ⟨fun b hb l hl hw => ?_, -0, .inr ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    rcases lead_cases hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show |foldX 0 0 2 - -(5 / 2)| < 1 / 3 ∧ ¬ Outside _ (foldX 0 0 2)
      unfold Outside
      rw [fx2, ite_eq_right (by norm_num)]; norm_num
    · show |foldX 0 0 3 - 5 / 2| < 1 / 3 ∧ ¬ Outside _ (foldX 0 0 3)
      unfold Outside
      rw [fx3, ite_eq_right (by norm_num)]; norm_num
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have dj := hd j (foll_lead hf).1
    have eo := off_eq (h := -(3 / 2)) (v := 0) dj
    rcases (foll_cases hf).2 with ⟨rfl, e⟩ | ⟨-, e⟩
    swap
    · rw [e] at eo
      have e0 : off (palette hue) (-0) (scn (-(3 / 2)) 0 d j) = 0 := by rw [eo]; norm_num
      exact ⟨by rw [e0, abs_zero]; norm_num, fun h => absurd e0 h⟩
    refine ⟨by rw [o4]; norm_num [abs_of_pos], fun _ => ⟨fun q' hq' hf' _ => ?_, ⟨5 / 2, _, m 3, wide_3, ?_, base_r, ?_, .inl ⟨?_, ?_⟩⟩, ?_⟩⟩
    · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
      exact (hd j' (foll_lead hf').1).trans dj.symm
    · exact (hd 3 (by decide)).trans dj.symm
    · intro q' hq' hf' _
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
      show |(3 / 2 : ℝ) - 5 / 2| ≤ |foldX 0 0 j' - 5 / 2|
      have := (foll_lead hf')
      fin_cases j'
      · show _ ≤ |(-(1 / 2) : ℝ) - 5 / 2|; norm_num [abs_of_pos, abs_of_neg]
      · show _ ≤ |(-(3 / 2) : ℝ) - 5 / 2|; norm_num [abs_of_pos, abs_of_neg]
      · exact absurd rfl this.1
      · exact absurd rfl this.2
      · exact le_rfl
      · show _ ≤ |(1 / 2 : ℝ) - 5 / 2|; norm_num [abs_of_pos, abs_of_neg]
    · rw [o4]; norm_num
    · show (0 : ℝ) ≤ 3 / 2 * (5 / 2); norm_num
    · intro b hb l hl hw
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hl
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [o4] at h; norm_num at h
      · change d j' < d 4 at h
        rw [dj] at h; exact absurd h (Fin.not_lt_zero _)
      · change d 4 < d j' at h
        rcases lead_cases hb hw with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · right
          refine Prod.ext fx2 ?_
          show (0 : ℝ) - 0 = -0; norm_num
        · rw [dj, hd 3 (by decide)] at h; exact absurd h (lt_irrefl _)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    rcases lead_cases hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr (.inl (Prod.ext fx2 ?_))
      show (0 : ℝ) - 0 = -0; norm_num
    · refine .inl ⟨⟨_, m 0, inner_0.foll, (hd 0 (by decide)).trans (hd 3 (by decide)).symm⟩, fx3, ?_⟩
      refine sub_eq_zero.1 ((off_eq (h := -(3 / 2)) (v := 0) (hd 3 (by decide))).trans ?_)
      show (-(3 / 2) + 3 / 2 : ℝ) = 0; norm_num

/-! ## The three destinations -/

section view

variable {h : ℝ} {i : Fin 6} {Q : GridView 2}

/-- The places in the view of robot `i`, heights from `i`. -/
theorem mem_view (hQ : Sight (lower (hts h i) (fld h)) hue i Q) {p : ℝ × ℝ} :
    p ∈ pts Q (foldX 0 0 i) ↔ ∃ j, p = (foldX 0 0 j, hts h j - hts h i) := by
  rw [mem_pts]
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨i, by rw [sub_self]⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; left; rw [sub_self]
    · exact .inr ⟨_, hQ.mem hj, rfl⟩

/-- No homecoming: the followers are on two heights. -/
theorem no_home (hQ : Sight (lower (hts h i) (fld h)) hue i Q) : ¬ ∃ H, HomeAt 6 (pts Q (foldX 0 0 i)) H := by
  rintro ⟨H, hH, -⟩
  have h0 := hH _ ((mem_view hQ).2 ⟨0, rfl⟩) inner_0
  have h4 := hH _ ((mem_view hQ).2 ⟨4, rfl⟩) inner_4
  change -(3 / 2) - hts h i = H at h0
  change -(13 / 8) - hts h i = H at h4
  linarith

/-- No complete break: leader `3` is on its base column. -/
theorem no_wait (hQ : Sight (lower (hts h i) (fld h)) hue i Q) : ¬ ∃ H, WaitAt 6 (pts Q (foldX 0 0 i)) H := by
  rintro ⟨H, hH, -⟩
  have h3 := (hH _ ((mem_view hQ).2 ⟨3, rfl⟩) _ base_r wide_3).1
  change offs (5 / 2) (foldX 0 0 3) = _ at h3
  rw [fx3, offs_r] at h3; norm_num at h3

/-- Every leader in the view is near its base. -/
theorem view_tidy (hQ : Sight (lower (hts h i) (fld h)) hue i Q) : tidy 6 Q = Q := by
  refine tidy_eq fun q hq b hb hw => ?_
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  rcases lead_cases hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show |foldX 0 0 2 - -(5 / 2)| < 1 / 3; rw [fx2]; norm_num
  · show |foldX 0 0 3 - 5 / 2| < 1 / 3; rw [fx3]; norm_num

/-- **From sound places to a sound view and back.** -/
theorem view_sound (hQ : Sight (lower (hts h i) (fld h)) hue i Q) (a : Fin 2) :
    Sound 6 (palette hue) (insert ((foldX 0 0 i, 0), a) Q) ↔
      Sound 6 (palette hue) (Finset.univ.image fun j => (fld h j, if j = i then a else hue j)) := by
  have e1 := Length.sight_insert (x := fld h) (hts h i) hQ rfl a
  change insert ((foldX 0 0 i, 0), a) Q = _ at e1
  rw [e1]
  refine ⟨fun hS => ?_, fun hS => Length.sound_down _ hS⟩
  have h1 := Length.sound_down (-(hts h i)) hS
  have e : ∀ S : GridView 2, Length.down (-(hts h i)) (Length.down (hts h i) S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - hts h i - -(hts h i)), q.2) : (ℝ × ℝ) × Fin 2) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rwa [e] at h1

/-- In an unsound view the least height of a follower is that of follower `4`. -/
theorem view_bottom (hQ : Sight (lower (hts h i) (fld h)) hue i Q) (hi : i ≠ 4) {w : ℝ} (hw : Bottom 6 (tidy 6 Q) w) :
    w = -(13 / 8) - hts h i := by
  rw [view_tidy hQ] at hw
  obtain ⟨⟨q, hq, hf, e⟩, hmin⟩ := hw
  have h4 := hmin _ (hQ.mem hi.symm) inner_4.foll
  change w ≤ -(13 / 8) - hts h i at h4
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  change hts h j - hts h i = w at e
  rcases (foll_cases hf).2 with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at e <;> linarith

/-- No leader on its base column shows a signal. -/
theorem no_live (hQ : Sight (lower (hts h i) (fld h)) hue i Q) {b v Ξ : ℝ} (hb : Base 6 b) :
    ¬ Two.Live 6 (palette hue) Q b (b, v) Ξ := by
  rintro ⟨q, hq, k, ⟨e, h1, h2, ho, hf, -⟩, -⟩
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  have hcol : OnCol 6 (foldX 0 0 j) := by
    have hf' : Foll 6 (foldX 0 0 j) := hf
    have := foll_lead hf'
    have hh : half 6 = 5 / 2 := Dodge.half_six
    fin_cases j
    · exact ⟨2, by norm_num, by show (-(1 / 2) : ℝ) = _; rw [hh]; norm_num⟩
    · exact ⟨1, by norm_num, by show (-(3 / 2) : ℝ) = _; rw [hh]; norm_num⟩
    · exact absurd rfl this.1
    · exact absurd rfl this.2
    · exact ⟨4, by norm_num, by show (3 / 2 : ℝ) = _; rw [hh]; norm_num⟩
    · exact ⟨3, by norm_num, by show (1 / 2 : ℝ) = _; rw [hh]; norm_num⟩
  obtain ⟨a, s, ha, ha2, hs, hv⟩ := col_offset hb hcol ho hf
  have hv' : (lower (hts h i) (fld h) j).1 = b + s * a := hv
  rw [hv', sig_eval _ _ b Ξ k ha hs] at e
  have e1 := congrArg Prod.fst e
  simp only at e1
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 h1 h2
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  rcases hs with rfl | rfl <;> linarith

end view

/-- **From the grid rules to the plane**: the destination of robot `i`. -/
theorem dest_of (h : ℝ) (i : Fin 6) {z : ℝ × ℝ}
    (H : ∀ Q t, Sight (lower (hts h i) (fld h)) hue i Q → GridStep 1 6 (palette hue) Q (foldX 0 0 i) t → t = z) :
    worldDest 1 (plc h i) (othersOf (fun j => (plc h j, hue j)) i) =
      pt (spotX 0 0 i + (z.1 - foldX 0 0 i)) (z.2 + hts h i) := by
  have hc := cell_pos in_zero.ok in_zero.ok (hts h)
  have hF : Framed 1 0 (plc h) (plc h) := ⟨one_pos, cellOf, fun j => ⟨hc j, hc j⟩⟩
  have hv := Two.viewOf (plc_inj h) (c := hue) hue_two i
  have hD := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (w := team) team_wf (plc_inj h) i)
  obtain ⟨Q, t, hQ, hg, eD, hcD⟩ := step_units (w := tw) (α := 1) (c := 0) (p := plc h) (e := cellOf)
    (by show 5 ≤ 6; norm_num) (by show ∃ i j, hue i ≠ hue j; decide) hF hc hv (.inl rfl) hD
  have es : shape tw.1.n 1 0 (plc h) = fld h := shape_plc h
  rw [es] at hQ hg
  have hz := H Q t hQ hg
  rw [hz] at eD
  change worldDest 1 (plc h i) (othersOf (fun j => (plc h j, hue j)) i) = _
  change spot 6 1 0 (plc h i 1) (worldDest 1 (plc h i) (othersOf (fun j => (plc h j, hue j)) i)) = z at eD
  change FCol 6 (cellOf i) (fold 6
    ((worldDest 1 (plc h i) (othersOf (fun j => (plc h j, hue j)) i) 0 - 0) / 1)) at hcD
  generalize worldDest 1 (plc h i) (othersOf (fun j => (plc h j, hue j)) i) = D at eD hcD ⊢
  have a1 : fold 6 ((D 0 - 0) / 1) = z.1 := congrArg Prod.fst eD
  have a2 : (D 1 - plc h i 1) / 1 = z.2 := congrArg Prod.snd eD
  have a3 := Service.fold_sub (n := 6) (by norm_num) (cellOf i).isLt (hc i) hcD
  have a4 : fold 6 ((plc h i 0 - 0) / 1) = foldX 0 0 i := congrArg Prod.fst (congrFun (shape_plc h) i)
  have a5 : plc h i 0 = spotX 0 0 i := pt_zero _ _
  have a6 : plc h i 1 = hts h i := pt_one _ _
  rw [a1, a4, a5] at a3
  rw [a6] at a2
  exact eq_pt (by linarith) (by linarith)

/-- **Leader `2`, at the start**: the view is unsound, and follower `4` is more than `3/4` below: out to `1/2`. -/
theorem dest_out : worldDest 1 (plc (-(11 / 8)) 2) (othersOf (fun j => (plc (-(11 / 8)) j, hue j)) 2) =
    pt (spotX (1 / 2) 0 2) 0 := by
  rw [dest_of _ 2 (z := (-3, 0)) fun Q t hQ hg => ?_]
  · rw [fx2]
    show pt (-(1 / 2) - 0 + (-3 - -(5 / 2))) (0 + 0) = pt (-(1 / 2) - 1 / 2) 0
    norm_num
  rcases hg with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨hi, -⟩ | ⟨-, b, hb, hw, hg⟩⟩⟩
  · exact absurd h (no_home hQ)
  · exact absurd h (no_wait hQ)
  · exact absurd wide_2 (hi _ base_l)
  obtain rfl := wide_unique (by norm_num) hb base_l hw wide_2
  rcases hg with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, hbot, hB⟩
  · refine absurd ((view_sound hQ c).1 hS) (unsound (by norm_num) (by norm_num) fun j hj hj' => ?_)
    rw [ite_eq_right hj]
    exact hue_zero j hj hj'
  have e := view_bottom hQ (by decide) hbot
  change w = -(13 / 8) - 0 at e
  subst e
  unfold BreakAt outward at hB
  rw [card_pal, fx2, offs_l, ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at hB
  push_cast at hB
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩⟩
  · norm_num at h
  · norm_num at h
  · rw [h]; norm_num
  · exact absurd (by norm_num) h

/-- **Leader `3` above the row**: the view is unsound, and no follower is more than `3/4` below: straight down. -/
theorem dest_down : worldDest 1 (plc (-(11 / 8)) 3) (othersOf (fun j => (plc (-(11 / 8)) j, hue j)) 3) =
    pt (spotX 0 0 3) (-(61 / 8)) := by
  rw [dest_of _ 3 (z := (5 / 2, -(25 / 4))) fun Q t hQ hg => ?_]
  · rw [fx3]
    show pt (spotX 0 0 3 + (5 / 2 - 5 / 2)) (-(25 / 4) + -(11 / 8)) = _
    norm_num
  rcases hg with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨hi, -⟩ | ⟨-, b, hb, hw, hg⟩⟩⟩
  · exact absurd h (no_home hQ)
  · exact absurd h (no_wait hQ)
  · exact absurd wide_3 (hi _ base_r)
  obtain rfl := wide_unique (by norm_num) hb base_r hw wide_3
  rcases hg with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, hbot, hB⟩
  · refine absurd ((view_sound hQ c).1 hS) (unsound (by norm_num) (by norm_num) fun j hj hj' => ?_)
    rw [ite_eq_right hj']
    exact hue_zero j hj hj'
  have e := view_bottom hQ (by decide) hbot
  change w = -(13 / 8) - -(11 / 8) at e
  subst e
  unfold BreakAt at hB
  rw [card_pal, fx3, offs_r] at hB
  push_cast at hB
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
  · norm_num at h
  · norm_num at h
  · have := h.2; norm_num at this
  · rw [h]; norm_num

/-- **Leader `3` on the row**: the view is sound for the own colour `0`, the reading is `Ξ = 0`, and no follower has the
colour of the other leader: up to `Ξ`. -/
theorem dest_up : worldDest 1 (plc (-(3 / 2)) 3) (othersOf (fun j => (plc (-(3 / 2)) j, hue j)) 3) =
    pt (spotX 0 0 3) 0 := by
  rw [dest_of _ 3 (z := (5 / 2, 3 / 2)) fun Q t hQ hg => ?_]
  · rw [fx3]
    show pt (spotX 0 0 3 + (5 / 2 - 5 / 2)) (3 / 2 + -(3 / 2)) = _
    norm_num
  rcases hg with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨hi, -⟩ | ⟨-, b, hb, hw, hg⟩⟩⟩
  · exact absurd h (no_home hQ)
  · exact absurd h (no_wait hQ)
  · exact absurd wide_3 (hi _ base_r)
  obtain rfl := wide_unique (by norm_num) hb base_r hw wide_3
  rcases hg with ⟨-, ht⟩ | ⟨h, -⟩
  swap
  · exact absurd ⟨0, mem_pal 0, (view_sound hQ 0).2 sound⟩ h
  -- the view
  have m : ∀ j, j ≠ 3 → scn (-(3 / 2)) (-(3 / 2)) hue j ∈ Q := fun j hj => hQ.mem hj
  have mem : ∀ q ∈ Q, ∃ j, j ≠ 3 ∧ q = scn (-(3 / 2)) (-(3 / 2)) hue j := fun q hq => (hQ q).1 hq
  have rows : ∀ j, Foll 6 (foldX 0 0 j) →
      (j = 4 ∧ off (palette hue) (- -(3 / 2)) (scn (-(3 / 2)) (-(3 / 2)) hue j) = -(1 / 8)) ∨
      (j ≠ 4 ∧ off (palette hue) (- -(3 / 2)) (scn (-(3 / 2)) (-(3 / 2)) hue j) = 0) := fun j hf => by
    rw [off_eq (foll_cases hf).1]
    rcases (foll_cases hf).2 with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact .inl ⟨h, by norm_num⟩
    · exact .inr ⟨h, by norm_num⟩
  have one : ∀ Ξ, OnePattern 6 (palette hue) Q Ξ → Ξ = - -(3 / 2) := fun Ξ hP =>
    xi_eq hue_zero (fun j _ hj => m j hj) (hP.1.2.1 _ (m 0 (by decide)) inner_0.foll).2
  have call : Calls 6 (palette hue) Q (- -(3 / 2)) (scn (-(3 / 2)) (-(3 / 2)) hue 4) (5 / 2) := by
    refine ⟨base_r, fun q hq hf _ => ?_, .inl ⟨?_, ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := mem q hq
      show |(3 / 2 : ℝ) - 5 / 2| ≤ |foldX 0 0 j - 5 / 2|
      have := (foll_lead hf)
      fin_cases j
      · show _ ≤ |(-(1 / 2) : ℝ) - 5 / 2|; norm_num [abs_of_pos, abs_of_neg]
      · show _ ≤ |(-(3 / 2) : ℝ) - 5 / 2|; norm_num [abs_of_pos, abs_of_neg]
      · exact absurd rfl this.1
      · exact absurd rfl this.2
      · exact le_rfl
      · show _ ≤ |(1 / 2 : ℝ) - 5 / 2|; norm_num [abs_of_pos, abs_of_neg]
    · rcases rows 4 inner_4.foll with ⟨-, e⟩ | ⟨h, -⟩
      · rw [e]; norm_num
      · exact absurd rfl h
    · show (0 : ℝ) ≤ 3 / 2 * (5 / 2); norm_num
  have pat : OnePattern 6 (palette hue) Q (- -(3 / 2)) := by
    refine ⟨⟨⟨_, m 0 (by decide), inner_0.foll, ?_⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b _ _ => ?_⟩,
      fun q hq q' hq' hf hf' _ _ => ?_⟩
    · rcases rows 0 inner_0.foll with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (by decide)
      · exact sub_eq_zero.1 h
    · obtain ⟨j, hj, rfl⟩ := mem q hq
      rcases rows j hf with ⟨rfl, e⟩ | ⟨-, e⟩
      · exact ⟨by rw [e]; norm_num [abs_of_pos], fun _ => ⟨_, call⟩⟩
      · exact ⟨by rw [e, abs_zero]; norm_num, fun h => absurd e h⟩
    all_goals
      obtain ⟨j, hj, rfl⟩ := mem q hq
      obtain ⟨j', hj', rfl⟩ := mem q' hq'
      exact (foll_cases hf).1.trans (foll_cases hf').1.symm
  have leg : Legit 6 (palette hue) Q (- -(3 / 2)) := by
    intro q hq hf b hc l hl hn
    exfalso
    obtain ⟨j, hj, rfl⟩ := mem q hq
    obtain ⟨j', hj', rfl⟩ := mem l hl
    rcases rows j hf with ⟨rfl, -⟩ | ⟨-, e⟩
    · obtain rfl := calls_4 rfl hc
      have hn' : Near (foldX 0 0 j') (5 / 2) := hn
      rcases robot_cases j' with rfl | rfl | ⟨hi, -⟩
      · unfold Near at hn'; rw [fx2] at hn'; norm_num [abs_of_pos, abs_of_neg] at hn'
      · exact hj' rfl
      · exact hi.foll _ base_r hn'
    · rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [e] at h <;> exact lt_irrefl _ h
  have read : Reading 6 (palette hue) Q (- -(3 / 2)) := ⟨pat, .inl leg, fun Ξ' hP _ => (one Ξ' hP).le⟩
  unfold Three.LeaderStep at ht
  rw [view_tidy hQ, fx3] at ht
  rcases ht with ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨⟨Ξ, b', hb', hne, l, hl, hn, h⟩, -⟩ | ⟨-, ⟨-, Ξ, ⟨hR, -⟩, ht⟩ | ⟨h, -⟩⟩⟩⟩
  · exact absurd h (no_live hQ base_r)
  · exfalso
    rcases hB with hB | ⟨l, hl, b', hb', -, hw', ho⟩
    · unfold Outside at hB
      rw [ite_eq_right (by norm_num)] at hB; norm_num at hB
    · obtain ⟨j, -, rfl⟩ := mem l hl
      rcases lead_cases hb' hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Outside _ (foldX 0 0 2) at ho
        unfold Outside at ho
        rw [fx2, ite_eq_right (by norm_num)] at ho; norm_num at ho
      · change Outside _ (foldX 0 0 3) at ho
        unfold Outside at ho
        rw [fx3, ite_eq_right (by norm_num)] at ho; norm_num at ho
  · exfalso
    obtain ⟨j, hj, rfl⟩ := mem l hl
    rcases robot_cases j with rfl | rfl | ⟨hi, -⟩
    · have hb2 : b' = -(5 / 2) := (base_six _).1 hb' |>.resolve_left hne
      subst hb2
      have e : (scn (-(3 / 2)) (-(3 / 2)) hue 2).1 = (-(5 / 2), 0 - -(3 / 2)) := Prod.ext fx2 rfl
      rw [e] at h
      exact no_live hQ base_l h
    · exact hj rfl
    · exact hi.foll _ hb' hn
  · obtain rfl := one Ξ hR.1
    rcases ht with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]; norm_num
    · refine absurd (.inr ⟨-(5 / 2), base_l, by norm_num, _, m 2 (by decide), ?_, fun q hq hf => ?_⟩) h
      · show |foldX 0 0 2 - -(5 / 2)| < 1 / 3; rw [fx2]; norm_num
      · obtain ⟨j, -, rfl⟩ := mem q hq
        show hue j ≠ hue 2
        rw [(foll_cases hf).1]; decide
  · exact absurd ⟨_, read, leg⟩ h

/-! ## The events -/

/-- The least move. -/
abbrev dl : ℝ := 1 / 8

/-- The event runs on this world. -/
abbrev TRun := SepERun (axesAt dl) program tw.1 tw.junk

/-- The states of these runs. -/
abbrev TState := EState (colouredSystem (axesAt dl) 6 2) (Fin 2)

/-- One event, with compass frames; a *Look* at this event leads to a move that stops at the fraction `τ`. -/
def go (τ : ℝ) (s : TState) (e : Ev 6 P) : TState :=
  s.run (progAlg (axesAt dl) program 6 2 tw.junk) (colouredPaths (axesAt dl) 6 2) (stopAdv τ) e

/-- The robots are at the places `p`. -/
def At (s : TState) (p : Fin 6 → P) : Prop := ∀ j, s.conf j = ((p j, hue j), hue j)

/-- What a robot remembers after a *Look* of the places `p`. -/
abbrev seen (τ : ℝ) (p : Fin 6 → P) : Phase (colouredSystem (axesAt dl) 6 2) := .looked (stopAdv τ) fun j => (p j, hue j)

/-- Where the move of robot `i` stops. -/
theorem stop_at {p : Fin 6 → P} {i : Fin 6} {τ : ℝ} {D q : P} (hD : worldDest 1 (p i) (othersOf (fun j => (p j, hue j)) i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ dl ≤ τ * dist (p i) D ∧ q = p i + τ • (D - p i)) :
    Two.stopBy program dl (stopAdv τ) (fun j => (p j, hue j)) i = q := by
  have hl := program_look dl (stopAdv τ) (fun j => (p j, hue j)) i (stopAdv_ok dl τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hl := hl.trans hD
  rw [← stop_eq (δ := dl) (τ := τ) (p := p i) (D := D) (q := q) hq, ← hl]
  rfl

/-- ***Look*** and ***Compute*** of robot `i`. -/
theorem At.look {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} (hi : s.phase i = .idle) (τ τ' : ℝ) {q : P}
    (hq : Two.stopBy program dl (stopAdv τ) (fun j => (p j, hue j)) i = q) :
    At (go τ s (.look i)) p ∧ (∀ j, j ≠ i → (go τ s (.look i)).phase j = s.phase j) ∧
      (go τ s (.look i)).phase i = seen τ p ∧ At (go τ' (go τ s (.look i)) (.compute i)) p ∧
      (∀ j, j ≠ i → (go τ' (go τ s (.look i)) (.compute i)).phase j = s.phase j) ∧
      (go τ' (go τ s (.look i)) (.compute i)).phase i = .moving q := by
  have hseen : s.seen = fun j => (p j, hue j) := funext fun j => congrArg Prod.fst (h j)
  have e1 : go τ s (.look i) = { s with phase := Function.update s.phase i (.looked (stopAdv τ) s.seen) } :=
    run_look s (stopAdv τ) i hi
  rw [hseen] at e1
  have hc1 : At (go τ s (.look i)) p := fun j => by rw [e1]; exact h j
  have hph : (go τ s (.look i)).phase i = seen τ p := by
    rw [e1]; exact Function.update_self ..
  have hph' : ∀ j, j ≠ i → (go τ s (.look i)).phase j = s.phase j := fun j hj => by
    rw [e1]; exact Function.update_of_ne hj _ _
  refine ⟨hc1, hph', hph, ?_⟩
  generalize go τ s (.look i) = s₁ at *
  have e2 : go τ' s₁ (.compute i) =
      { conf := Function.update s₁.conf i (((s₁.conf i).1.1, (s₁.conf i).2), (s₁.conf i).2),
        phase := Function.update s₁.phase i (.moving (Two.stopBy program dl (stopAdv τ) (fun j => (p j, hue j)) i)) } :=
    run_compute s₁ (stopAdv τ) (stopAdv τ') (fun j => (p j, hue j)) i hph
  refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [e2]
    show Function.update s₁.conf i _ j = _
    by_cases hj : j = i
    · subst hj; exact (Function.update_self ..).trans (by rw [hc1 j]; rfl)
    · exact (Function.update_of_ne hj _ _).trans (hc1 j)
  · rw [e2]; exact (Function.update_of_ne hj _ _).trans (hph' j hj)
  · rw [e2]
    exact (Function.update_self ..).trans (congrArg Phase.moving hq)

/-- The end of a move. -/
theorem At.arrive {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} {y : P} (hi : s.phase i = .moving y) (τ : ℝ) :
    At (go τ s (.arrive i)) (Function.update p i y) ∧ (go τ s (.arrive i)).phase i = .idle ∧
      ∀ j, j ≠ i → (go τ s (.arrive i)).phase j = s.phase j := by
  have e : go τ s (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2),
        phase := Function.update s.phase i .idle } := run_arrive s (stopAdv τ) i y hi
  refine ⟨fun j => ?_, by rw [e]; exact Function.update_self .., fun j hj => by rw [e]; exact Function.update_of_ne hj _ _⟩
  rw [e]
  show Function.update s.conf i _ j = _
  by_cases hj : j = i
  · subst hj; rw [Function.update_self (f := p)]
    exact (Function.update_self ..).trans (by rw [h j]; rfl)
  · rw [Function.update_of_ne (f := p) hj]; exact (Function.update_of_ne hj _ _).trans (h j)

/-! ## The run -/

theorem plc_update (h h' : ℝ) : Function.update (plc h) 3 (pt (spotX 0 0 3) h') = plc h' :=
  (update_ext (f := plc h') (g := plc h) rfl
    fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj).symm

theorem dist_col (x a d : ℝ) : dist (pt x a) (pt x d) = |a - d| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, dist_self, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq dist_nonneg, Real.dist_eq]

theorem mix_col (x a d τ : ℝ) : pt x (a + τ * (d - a)) = pt x a + τ • (pt x d - pt x a) := by
  refine (eq_pt ?_ ?_).symm
  · show (pt x a) 0 + τ * ((pt x d) 0 - (pt x a) 0) = _
    rw [pt_zero, pt_zero]; ring
  · show (pt x a) 1 + τ * ((pt x d) 1 - (pt x a) 1) = _
    rw [pt_one, pt_one]

/-- The *Look* above the row stops exactly on the row. -/
theorem stop_down : Two.stopBy program dl (stopAdv (1 / 50)) (fun j => (plc (-(11 / 8)) j, hue j)) 3 =
    pt (spotX 0 0 3) (-(3 / 2)) := by
  refine stop_at dest_down (.inr ⟨by norm_num, by norm_num, ?_, ?_⟩)
  · show dl ≤ 1 / 50 * dist (pt (spotX 0 0 3) (-(11 / 8))) (pt (spotX 0 0 3) (-(61 / 8)))
    rw [dist_col]; norm_num [abs_of_pos]
  · show _ = pt (spotX 0 0 3) (-(11 / 8)) + (1 / 50 : ℝ) • (pt (spotX 0 0 3) (-(61 / 8)) - pt (spotX 0 0 3) (-(11 / 8)))
    rw [← mix_col]; norm_num

/-- The *Look* on the row stops at the old place above it. -/
theorem stop_up : Two.stopBy program dl (stopAdv (1 / 12)) (fun j => (plc (-(3 / 2)) j, hue j)) 3 =
    pt (spotX 0 0 3) (-(11 / 8)) := by
  refine stop_at dest_up (.inr ⟨by norm_num, by norm_num, ?_, ?_⟩)
  · show dl ≤ 1 / 12 * dist (pt (spotX 0 0 3) (-(3 / 2))) (pt (spotX 0 0 3) 0)
    rw [dist_col]; norm_num [abs_of_pos]
  · show _ = pt (spotX 0 0 3) (-(3 / 2)) + (1 / 12 : ℝ) • (pt (spotX 0 0 3) 0 - pt (spotX 0 0 3) (-(3 / 2)))
    rw [← mix_col]; norm_num

/-- The events of one turn of leader `3`. -/
def turn : ℕ → Ev 6 P
  | 0 => .look 3
  | 1 => .compute 3
  | 2 => .arrive 3
  | 3 => .look 3
  | 4 => .compute 3
  | _ => .arrive 3

/-- Where the moves of one turn stop. -/
def part : ℕ → ℝ
  | 0 => 1 / 50
  | 3 => 1 / 12
  | _ => 1

/-- All events: leader `2` looks, then leader `3` takes turns. -/
def evs : ℕ → Ev 6 P
  | 0 => .look 2
  | t + 1 => turn (t % 6)

/-- The stops. -/
def stops : ℕ → ℝ
  | 0 => 1
  | t + 1 => part (t % 6)

/-- Leader `3` is at `h`, the followers are at their places, and leader `2` still has its first *Look* in mind. -/
def Held (s : TState) (h : ℝ) : Prop := At s (plc h) ∧ s.phase 2 = seen 1 (plc (-(11 / 8)))

/-- **One turn** leads back to the same state. -/
theorem one_turn {s : TState} (h : Held s (-(11 / 8))) (hi : s.phase 3 = .idle) :
    Held (go (1 / 50) s (.look 3)) (-(11 / 8)) ∧
    Held (go 1 (go (1 / 50) s (.look 3)) (.compute 3)) (-(11 / 8)) ∧
    ∀ s₃, s₃ = go 1 (go 1 (go (1 / 50) s (.look 3)) (.compute 3)) (.arrive 3) →
      (Held s₃ (-(3 / 2)) ∧ s₃.phase 3 = .idle) ∧
      Held (go (1 / 12) s₃ (.look 3)) (-(3 / 2)) ∧
      Held (go 1 (go (1 / 12) s₃ (.look 3)) (.compute 3)) (-(3 / 2)) ∧
      Held (go 1 (go 1 (go (1 / 12) s₃ (.look 3)) (.compute 3)) (.arrive 3)) (-(11 / 8)) ∧
      (go 1 (go 1 (go (1 / 12) s₃ (.look 3)) (.compute 3)) (.arrive 3)).phase 3 = .idle := by
  have h23 : (2 : Fin 6) ≠ 3 := by decide
  obtain ⟨a1, b1, -, a2, b2, c2⟩ := h.1.look hi (1 / 50) 1 stop_down
  obtain ⟨a3, c3, b3⟩ := a2.arrive c2 1
  rw [plc_update] at a3
  refine ⟨⟨a1, (b1 2 h23).trans h.2⟩, ⟨a2, (b2 2 h23).trans h.2⟩, ?_⟩
  rintro s₃ rfl
  have p3 := (b3 2 h23).trans ((b2 2 h23).trans h.2)
  obtain ⟨a4, b4, -, a5, b5, c5⟩ := a3.look c3 (1 / 12) 1 stop_up
  obtain ⟨a6, c6, b6⟩ := a5.arrive c5 1
  rw [plc_update] at a6
  exact ⟨⟨⟨a3, p3⟩, c3⟩, ⟨a4, (b4 2 h23).trans p3⟩, ⟨a5, (b5 2 h23).trans p3⟩,
    ⟨a6, (b6 2 h23).trans ((b5 2 h23).trans p3)⟩, c6⟩

/-- The run, before it is made fair. -/
def run₀ : TRun := ⟨startConf (axesAt dl) team, evs, fun t => stopAdv (stops t)⟩

theorem run_next (j : ℕ) {i : ℕ} (hi : i < 6) : run₀.state (6 * j + i + 1 + 1) =
    go (part i) (run₀.state (6 * j + i + 1)) (turn i) := by
  have e : (6 * j + i) % 6 = i := by omega
  show go (part ((6 * j + i) % 6)) (run₀.state (6 * j + i + 1)) (turn ((6 * j + i) % 6)) = _
  rw [e]

/-- **The state at the beginning of every turn.** -/
theorem turn_start (j : ℕ) : Held (run₀.state (6 * j + 1)) (-(11 / 8)) ∧ (run₀.state (6 * j + 1)).phase (3 : Fin 6) = .idle := by
  induction j with
  | zero =>
    have h0 : At (run₀.state 0) (plc (-(11 / 8))) := fun _ => rfl
    obtain ⟨a, b, c, -⟩ := h0.look (i := 2) rfl 1 1 rfl
    exact ⟨⟨a, c⟩, (b 3 (by decide)).trans rfl⟩
  | succ j ih =>
    have h := (one_turn ih.1 ih.2).2.2 _ rfl
    have e : run₀.state (6 * (j + 1) + 1) = _ := (run_next j (i := 5) (by norm_num)).trans
      (congrArg (fun s => go (part 5) s (turn 5)) ((run_next j (i := 4) (by norm_num)).trans
      (congrArg (fun s => go (part 4) s (turn 4)) ((run_next j (i := 3) (by norm_num)).trans
      (congrArg (fun s => go (part 3) s (turn 3)) ((run_next j (i := 2) (by norm_num)).trans
      (congrArg (fun s => go (part 2) s (turn 2)) ((run_next j (i := 1) (by norm_num)).trans
      (congrArg (fun s => go (part 1) s (turn 1)) (run_next j (i := 0) (by norm_num)))))))))))
    rw [e]
    exact h.2.2.2

/-- The state in the middle of every turn. -/
theorem turn_mid (j : ℕ) : Held (run₀.state (6 * j + 4)) (-(3 / 2)) ∧ (run₀.state (6 * j + 4)).phase (3 : Fin 6) = .idle := by
  have ih := turn_start j
  have h := (one_turn ih.1 ih.2).2.2 _ rfl
  have e : run₀.state (6 * j + 4) = _ := (run_next j (i := 2) (by norm_num)).trans
      (congrArg (fun s => go (part 2) s (turn 2)) ((run_next j (i := 1) (by norm_num)).trans
      (congrArg (fun s => go (part 1) s (turn 1)) (run_next j (i := 0) (by norm_num)))))
  rw [e]
  exact h.1

/-- **At every time after the first *Look*** leader `3` is on its base column and leader `2` will still go outside. -/
theorem held (t : ℕ) : ∃ h, Held (run₀.state (t + 1)) h := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 6 ∧ t = 6 * j + i := ⟨t / 6, t % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have s1 := turn_start j
  have s4 := turn_mid j
  have k := one_turn s1.1 s1.2
  have k' := k.2.2 _ rfl
  have e1 := run_next j (i := 0) (by norm_num)
  have e2 := run_next j (i := 1) (by norm_num)
  have e3 := run_next j (i := 2) (by norm_num)
  have e4 := run_next j (i := 3) (by norm_num)
  have e5 := run_next j (i := 4) (by norm_num)
  have f2 : run₀.state (6 * j + 2 + 1) = _ := e2.trans (congrArg (fun s => go (part 1) s (turn 1)) e1)
  have f3 : run₀.state (6 * j + 3 + 1) = _ := e3.trans (congrArg (fun s => go (part 2) s (turn 2)) f2)
  have f4 : run₀.state (6 * j + 4 + 1) = _ := e4.trans (congrArg (fun s => go (part 3) s (turn 3)) f3)
  have f5 : run₀.state (6 * j + 5 + 1) = _ := e5.trans (congrArg (fun s => go (part 4) s (turn 4)) f4)
  interval_cases i
  · exact ⟨_, s1.1⟩
  · exact ⟨_, by rw [show run₀.state (6 * j + 1 + 1) = _ from e1]; exact k.1⟩
  · exact ⟨_, by rw [f2]; exact k.2.1⟩
  · exact ⟨_, s4.1⟩
  · exact ⟨_, by rw [f4]; exact k'.2.1⟩
  · exact ⟨_, by rw [f5]; exact k'.2.2.1⟩

/-! ## The start is not over -/

theorem leads_2 (h : ℝ) : Leads (fld h) (-(5 / 2)) 2 := ⟨base_l, wide_2⟩
theorem leads_3 (h : ℝ) : Leads (fld h) (5 / 2) 3 := ⟨base_r, wide_3⟩

/-- **The start is not over** as long as leader `2` is on its base column, the followers are on two heights, and either all
robots rest and the places are not sound, or the target of leader `2` is outside. -/
theorem not_over {r : TRun} {t : ℕ} {h : ℝ} (hp : r.posAt t = plc h)
    (hg : (aimAt r t = plc h ∧ h ≠ -(3 / 2) ∧ h ≠ 0) ∨ aimAt r t (2 : Fin 6) = pt (spotX (1 / 2) 0 2) 0) : ¬ Over r 1 0 t := by
  have e : shape tw.1.n 1 0 (r.posAt t) = fld h := by rw [hp]; exact shape_plc h
  unfold Over
  rintro (hc | hc | ⟨H, h1, -⟩)
  · rcases hg with ⟨hg, k1, k2⟩ | hg
    · have h1 : Sound 6 (palette hue) (Finset.univ.image fun i : Fin 6 =>
          (((shape 6 1 0 (r.posAt t) i).1 + 0 * ((shape 6 1 0 (aimAt r t) i).1 - (shape 6 1 0 (r.posAt t) i).1),
            (shape 6 1 0 (r.posAt t) i).2 + 0 * ((shape 6 1 0 (aimAt r t) i).2 - (shape 6 1 0 (r.posAt t) i).2)), hue i)) :=
        hc.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
      refine unsound k1 k2 (d := hue) hue_zero
        ((congrArg (Sound 6 (palette hue)) (Finset.image_congr fun i _ => ?_)).mp h1)
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · show _ + 0 * _ = _
        rw [zero_mul, add_zero]; exact congrArg Prod.fst (congrFun e i)
      · show _ + 0 * _ = _
        rw [zero_mul, add_zero]; exact congrArg Prod.snd (congrFun e i)
    · have h1 := (hc.2 (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩).1 (-(5 / 2)) base_l _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 6)))
      have e2 : shape 6 1 0 (aimAt r t) (2 : Fin 6) = (foldX (1 / 2) 0 2, 0) := by
        refine Eq.trans ?_ (shape_at (s := 1 / 2) (s' := 0) ⟨by norm_num, le_rfl⟩ in_zero.ok (hts 0) 2)
        show spot 6 1 0 0 (aimAt r t (2 : Fin 6)) = _
        rw [hg]; rfl
      have e3 : foldX (1 / 2) 0 2 = -3 := by show (-(5 / 2) - 1 / 2 : ℝ) = _; norm_num
      obtain ⟨u, hu⟩ : ∃ u, u = (shape 6 1 0 (r.posAt t) (2 : Fin 6)).1 +
        1 * ((shape 6 1 0 (aimAt r t) (2 : Fin 6)).1 - (shape 6 1 0 (r.posAt t) (2 : Fin 6)).1) := ⟨_, rfl⟩
      have hx : u = -3 := by rw [hu, one_mul, add_sub_cancel, e2]; exact e3
      have h2 : Wide u (-(5 / 2)) → Near u (-(5 / 2)) := by rw [hu]; exact fun hw => (h1 hw).1
      have h3 := h2 (by rw [hx, wide_neg_half (by norm_num)]; constructor <;> norm_num)
      unfold Near at h3
      rw [hx] at h3
      norm_num [abs_of_pos, abs_of_neg] at h3
  · rw [e] at hc
    have h1 := (hc _ (2 : Fin 6) (leads_2 h)).1.1
    change offs (-(5 / 2)) (foldX 0 0 2) = _ at h1
    rw [fx2, offs_l] at h1; norm_num at h1
  · rw [e] at h1
    have h0 := h1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 6))) inner_0
    have h4 := h1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (4 : Fin 6))) inner_4
    change -(3 / 2) = H at h0
    change -(13 / 8) = H at h4
    linarith

/-- The target of leader `2` is outside. -/
theorem aim_out {s : TState} {h : ℝ} (hs : Held s h) : Two.aimBy program s 2 = pt (spotX (1 / 2) 0 2) 0 := by
  unfold Two.aimBy
  rw [hs.2]
  exact stop_at dest_out (.inl ⟨rfl, rfl⟩)

/-! ## The views of leader `3` -/

theorem sees_row {r : TRun} {t : ℕ} (hp : r.posAt t = plc (-(3 / 2))) : Sees r 1 0 t (3 : Fin 6) := by
  have e : shape tw.1.n 1 0 (r.posAt t) = fld (-(3 / 2)) := by rw [hp]; exact shape_plc _
  refine .inr ⟨(0 : Fin 2), mem_pal 0, ?_⟩
  rw [e]
  exact sound

theorem not_sees {r : TRun} {t : ℕ} (hp : r.posAt t = plc (-(11 / 8))) : ¬ Sees r 1 0 t (3 : Fin 6) := by
  have e : shape tw.1.n 1 0 (r.posAt t) = fld (-(11 / 8)) := by rw [hp]; exact shape_plc _
  rintro (⟨H, h1⟩ | ⟨a, -, h1⟩)
  · rw [e] at h1
    have h0 := h1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 6))) inner_0
    have h4 := h1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (4 : Fin 6))) inner_4
    change -(3 / 2) = H at h0
    change -(13 / 8) = H at h4
    linarith
  · rw [e] at h1
    refine unsound (h := -(11 / 8)) (by norm_num) (by norm_num)
      (d := fun j => if j = 3 then (a : Fin 2) else hue j) (fun j hj hj' => (ite_eq_right hj').trans (hue_zero j hj hj')) h1

theorem lead_looks {r : TRun} {t : ℕ} {h : ℝ} (hp : r.posAt t = plc h) (hl : r.Looks t (3 : Fin 6)) :
    LeadLooks r 1 0 t (3 : Fin 6) := by
  have e : shape tw.1.n 1 0 (r.posAt t) = fld h := by rw [hp]; exact shape_plc _
  unfold LeadLooks
  rw [e]
  refine ⟨hl, ⟨_, leads_3 h⟩, ?_⟩
  rintro ⟨H, h1, -⟩
  have h2 := (h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 6))) _ base_r wide_3).1
  change offs (5 / 2) (foldX 0 0 3) = _ at h2
  rw [fx3, offs_r] at h2; norm_num at h2

/-! ## The refutation -/

theorem start_frame : IsFrame tw.1.n 1 0 (Finset.univ.image tw.1.start) := frame_at in_zero.ok in_zero.ok _

/-- **The returns are not bounded at all**: for every `k` one admitted, so fair, run of six robots with two colours from one
idle start that is a frame, in which leader `3` returns `k` times before the start is over. -/
theorem many_returns (k : ℕ) : ∃ r : TRun, EAdmitted (axesAt dl) tw.1 r ∧
    Returns r 1 0 (3 : Fin 6) k (fun i => 6 * i + 1) fun i => 6 * i + 4 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 6 * k + 1 := ⟨_, rfl⟩
  have hs := glue_state run₀ N tailEv (fun _ => stopAdv 1)
  have hev : ∀ t < N, (glue run₀ N tailEv (fun _ => stopAdv 1)).ev t = run₀.ev t := fun t ht => ite_eq_left ht
  have hadm : EAdmitted (axesAt dl) tw.1 (glue run₀ N tailEv (fun _ => stopAdv 1)) :=
    ⟨rfl, glue_fair run₀ N _, glue_adv run₀ N _ _ _ (fun _ => stopAdv_ok dl _) fun _ => stopAdv_ok dl 1⟩
  obtain ⟨r, hr⟩ : ∃ r : TRun, r = glue run₀ N tailEv (fun _ => stopAdv 1) := ⟨_, rfl⟩
  rw [← hr] at hs hev hadm
  have pos : ∀ t ≤ N, ∀ h, At (run₀.state t) (plc h) → r.posAt t = plc h := fun t ht h hA => by
    funext i
    exact (congrArg (fun s : TState => (s.conf i).1.1) (hs t ht)).trans (congrArg (fun c => c.1.1) (hA i))
  have start : ∀ t ≤ N, ¬ Over r 1 0 t := by
    intro t ht
    rcases t with _ | t
    · have h0 : At (run₀.state 0) (plc (-(11 / 8))) := fun _ => rfl
      refine not_over (pos 0 ht _ h0) (.inl ⟨?_, by norm_num, by norm_num⟩)
      funext i
      exact (congrArg (fun s : TState => Two.aimBy program s i) (hs 0 ht)).trans rfl
    · obtain ⟨h, hh⟩ := held t
      exact not_over (pos _ ht _ hh.1)
        (.inr ((congrArg (fun s : TState => Two.aimBy program s 2) (hs _ ht)).trans (aim_out hh)))
  refine ⟨r, hadm, fun i hi => ?_, fun i _ => by show 6 * i + 4 ≤ 6 * (i + 1) + 1; omega⟩
  have n1 : 6 * i + 1 < N := by omega
  have n4 : 6 * i + 4 < N := by omega
  have p1 := pos _ n1.le _ (turn_start i).1.1
  have p4 := pos _ n4.le _ (turn_mid i).1.1
  have m1 : 6 * i % 6 = 0 := by omega
  have m4 : (6 * i + 3) % 6 = 3 := by omega
  refine ⟨by show 6 * i + 1 < 6 * i + 4; omega, ⟨lead_looks p1 ⟨?_, ?_⟩, not_sees p1⟩, lead_looks p4 ⟨?_, ?_⟩, sees_row p4,
    fun s hs' => start s (le_trans hs' n4.le)⟩
  · exact (hev _ n1).trans (by show turn (6 * i % 6) = _; rw [m1]; rfl)
  · exact (congrArg (fun s : TState => s.phase 3) (hs _ n1.le)).trans (turn_start i).2
  · exact (hev _ n4).trans (by show turn ((6 * i + 3) % 6) = _; rw [m4]; rfl)
  · exact (congrArg (fun s : TState => s.phase 3) (hs _ n4.le)).trans (turn_mid i).2

end SevenFewReturns

/-- **`FewReturns` is false**: six robots, two colours, an idle start that is a frame; one leader returns seven times. -/
theorem SevenFewReturns.not_fewReturns : ¬ FewReturns := by
  intro h
  obtain ⟨r, hr, hR⟩ := SevenFewReturns.many_returns 7
  have h7 : 7 ≤ 6 := h _ (by norm_num) SevenFewReturns.tw (by show 5 ≤ 6; norm_num)
    (by show ∃ i j, SevenFewReturns.hue i ≠ SevenFewReturns.hue j; decide) r hr 1 0 SevenFewReturns.start_frame _ 7 _ _ hR
  omega

/-- **No other bound by the number of robots helps**: for every function `B` some run has more than `B n` returns. -/
theorem SevenFewReturns.no_bound (B : ℕ → ℕ) : ¬ ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ l k a b, Returns r α c l k a b → k ≤ B w.1.n := by
  intro h
  obtain ⟨r, hr, hR⟩ := SevenFewReturns.many_returns (B 6 + 1)
  have h7 : B 6 + 1 ≤ B 6 := h _ (by norm_num) SevenFewReturns.tw (by show 5 ≤ 6; norm_num)
    (by show ∃ i j, SevenFewReturns.hue i ≠ SevenFewReturns.hue j; decide) r hr 1 0 SevenFewReturns.start_frame _ _ _ _ hR
  omega

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
