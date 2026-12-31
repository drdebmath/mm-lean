module

public import MobilityMatters.Survey.Separation.Async.SevenService
public import MobilityMatters.Survey.Separation.Async.FourStart

@[expose] public section

/-!
# Seventh revision for `separation/async`: `PhiDrops` is false

Hub task 7160.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, S1, on pp. 187-189: no event raises the potential `phi` before the start is over | `not_phiDrops : ¬ PhiDrops` | REFUTED: the negation is PROVED, no hypothesis |
| one admitted (so fair) run from an idle start that is a frame, in which `phi` rises | `SevenPhi.bad_run` | PROVED, `n = 6`, two colours, `δ = 1` |
| the two *Looks* of the run | `SevenPhi.dest_3`, `SevenPhi.dest_2` | PROVED |
| the start is not over at the times `0, …, 4` | `SevenPhi.not_over` | PROVED, for the states of the run |
| the potential before and after the second *Look* | `SevenPhi.phi_before`, `SevenPhi.phi_after` | PROVED, for every `κ` |
| ours, S4, the length of the start | `SevenPhi.startLength_vacuous : StartLength` | PROVED, but VACUOUS: `StartLength` has the false `PhiDrops` as a hypothesis; no time bound follows |
| `FewReturns`, `Span`, `RowOver`, `OverClean` | | NOT STATED here: neither proved nor refuted |

**What follows for `Async/RevisedSeven.lean`.**  `cleanInTime_of`, `main_of_parts`, `theorem2_of_parts` and
`theorem2_of_start` (`Async/SevenService.lean`) have a hypothesis that is false, so they prove nothing until `PhiDrops` and
`StartLength` are changed.  **The program itself is not refuted**: the run shows no drift and no deadlock, only that `phi`
does not measure the progress of the start.

## The run

Folded units, spacing `1`; the robots `2` and `3` lead, with the bases `-5/2` and `5/2`.  The colours are `0, 1, 1, 1, 1, 0`.
All robots are idle at the start, and nobody has an old target.

| robot | 0 | 1 | 2 (leads) | 3 (leads) | 4 | 5 |
|---|---|---|---|---|---|---|
| outside its base | | | 2/5 | 0 | | |
| height | 0 | 0 | 1/10 | 1/2 | 0 | 0 |

1. Time `0`, *Look* of leader `3`.  The places are not sound, since leader `2` is not near its base.  The rule is the
   break: straight down to `w - 2 κ - 2`, which is the height `-6`.
2. Time `1`, its *Compute*; time `2`, it is on its way at the height `0`, the height of all followers.
3. Time `3`, *Look* of leader `2`.  All followers are on `0`, leader `3` is on its base at `0`, and leader `2` is at `2/5`
   and `0 + (2/5)/4`: rule H, a homecoming.  Its target is its base, at the height `0`.

Before the last *Look* leader `2` waits (stage `0`) and leader `3` is at stage `2`; after it both are at stage `2`.  So
`phi` rises from `2` to `4`.  The start is never over: leader `2` is not near its base (`Clean`), leader `3` is not at `2/5`
(`Settled`), and the place or the target of leader `3` is off its home line (`Homing`).

## Why

**A homecoming can be transient too.**  The text of `RevisedSeven.lean` expects a rise only from level rows with old targets
of rule C.  Here the old target is that of a leader that has just begun its break, and one *Look* before it makes this
target, so no hypothesis on the start excludes it.  Rule H reads places only, like rule W, and calls home a leader that
waits.  `stage` has no value for a leader that a false homecoming calls home.

The searches of task 7113 did not report this rise.  The run needs an exact coincidence (leader `2` on its home line and
leader `3` at the height of the followers at that moment).  By reading, its generator of starts takes the heights of the
leaders outside their bases from a lattice without the step `1/10`, so this start was not among them.  This run was found
by hand; no new search was made.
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

namespace SevenPhi

open Dodge (spotX foldX base_six cellOf inner_of in_zero spotX_mono cell_pos frame_at shape_at not_odd_six half_six)

/-! ## The team -/

/-- The heights: the followers are at `0`, leader `2` is at `a`, leader `3` at `h`. -/
def hts (a h : ℝ) : Fin 6 → ℝ := ![0, 0, a, h, 0, 0]

/-- The places in the plane: leader `2` is `s` outside its base, leader `3` stands on its base column. -/
abbrev plc (s a h : ℝ) : Fin 6 → P := cexPos (spotX s 0) (hts a h)

/-- The same places in folded grid units. -/
def fld (s a h : ℝ) (j : Fin 6) : ℝ × ℝ := (foldX s 0 j, hts a h j)

theorem ok_out : Dodge.Ok (2 / 5) := ⟨by norm_num, by norm_num⟩

theorem plc_inj (a h : ℝ) : Function.Injective (plc (2 / 5) a h) := cexPos_inj (spotX_mono ok_out in_zero.ok)

/-- The world: leader `2` waits `2/5` outside, `1/10` above the followers; leader `3` is `1/2` above them. -/
def team : ColouredWorld := ⟨6, 2, col6, plc (2 / 5) (1 / 10) (1 / 2)⟩

theorem team_wf : team.WellFormed :=
  ⟨by show 0 < 6; norm_num, plc_inj _ _, by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
abbrev tw : SepWorld := ⟨team, team_wf⟩

theorem shape_out (a h : ℝ) : shape 6 1 0 (plc (2 / 5) a h) = fld (2 / 5) a h :=
  funext fun j => shape_at ok_out in_zero.ok _ j

theorem shape_in (a h : ℝ) : shape 6 1 0 (plc 0 a h) = fld 0 a h :=
  funext fun j => shape_at in_zero.ok in_zero.ok _ j

theorem fx2 (s : ℝ) : foldX s 0 2 = -(5 / 2) - s := rfl
theorem fx3 (s : ℝ) : foldX s 0 3 = 5 / 2 := by show (5 / 2 : ℝ) + 0 = _; norm_num

theorem card_pal : (palette col6).card = 2 := by unfold palette; decide

theorem base_l : Base 6 (-(5 / 2)) := (base_six _).2 (.inr rfl)
theorem base_r : Base 6 (5 / 2) := (base_six _).2 (.inl rfl)

theorem wide_2 : Wide (foldX (2 / 5) 0 2) (-(5 / 2)) := by
  rw [fx2, wide_neg_half (by norm_num)]; constructor <;> norm_num
theorem wide_3 (s : ℝ) : Wide (foldX s 0 3) (5 / 2) := by
  rw [fx3, wide_half (by norm_num)]; constructor <;> norm_num

theorem offs_l (u : ℝ) : offs (-(5 / 2)) u = -(5 / 2) - u := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; ring
theorem offs_r (u : ℝ) : offs (5 / 2) u = u - 5 / 2 := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]; ring

/-- A robot leads, or it is a follower at the height `0`. -/
theorem robot_cases (j : Fin 6) : j = 2 ∨ j = 3 ∨
    (Inner 6 (foldX (2 / 5) 0 j) ∧ ∀ a h, hts a h j = 0) := by
  fin_cases j
  · exact .inr (.inr ⟨inner_of (by show |(-(1 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos]), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨inner_of (by show |(-(3 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos]), fun _ _ => rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨inner_of (by show |(3 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos]), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨inner_of (by show |(1 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos]), fun _ _ => rfl⟩)

theorem inner_0 : Inner 6 (foldX (2 / 5) 0 0) :=
  inner_of (by show |(-(1 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos])

/-- Who leads. -/
theorem lead_cases {b : ℝ} {j : Fin 6} (hb : Base 6 b) (hw : Wide (foldX (2 / 5) 0 j) b) :
    (j = 2 ∧ b = -(5 / 2)) ∨ (j = 3 ∧ b = 5 / 2) := by
  rcases robot_cases j with rfl | rfl | ⟨h, -⟩
  · exact .inl ⟨rfl, wide_unique (by norm_num) hb base_l hw wide_2⟩
  · exact .inr ⟨rfl, wide_unique (by norm_num) hb base_r hw (wide_3 (2 / 5))⟩
  · exact absurd hw (h b hb)

theorem inner_cases {a h : ℝ} {j : Fin 6} (hf : Inner 6 (foldX (2 / 5) 0 j)) : hts a h j = 0 := by
  rcases robot_cases j with rfl | rfl | ⟨-, h⟩
  · exact absurd wide_2 (hf _ base_l)
  · exact absurd (wide_3 (2 / 5)) (hf _ base_r)
  · exact h a _

/-! ## The two destinations -/

/-- The places in the view of robot `i`, heights from `i`. -/
theorem mem_view {a h : ℝ} {i : Fin 6} {Q : GridView 2}
    (hQ : Sight (lower (hts a h i) (fld (2 / 5) a h)) col6 i Q) {p : ℝ × ℝ} :
    p ∈ pts Q (foldX (2 / 5) 0 i) ↔ ∃ j, p = (foldX (2 / 5) 0 j, hts a h j - hts a h i) := by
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

/-- **From the grid rules to the plane**: the destination of robot `i`. -/
theorem dest_of (a h : ℝ) (i : Fin 6) {z : ℝ × ℝ}
    (H : ∀ Q t, Sight (lower (hts a h i) (fld (2 / 5) a h)) col6 i Q →
      GridStep 1 6 (palette col6) Q (foldX (2 / 5) 0 i) t → t = z) :
    worldDest 1 (plc (2 / 5) a h i) (othersOf (fun j => (plc (2 / 5) a h j, col6 j)) i) =
      pt (spotX (2 / 5) 0 i + (z.1 - foldX (2 / 5) 0 i)) (z.2 + hts a h i) := by
  have hc := cell_pos ok_out in_zero.ok (hts a h)
  have hF : Framed 1 0 (plc (2 / 5) a h) (plc (2 / 5) a h) := ⟨one_pos, cellOf, fun j => ⟨hc j, hc j⟩⟩
  have hv := Two.viewOf (plc_inj a h) (c := col6) (by decide) i
  have hD := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (w := team) team_wf (plc_inj a h) i)
  obtain ⟨Q, t, hQ, hg, eD, hcD⟩ := step_units (w := tw) (α := 1) (c := 0) (p := plc (2 / 5) a h) (e := cellOf)
    (by show 5 ≤ 6; norm_num) (by show ∃ i j, col6 i ≠ col6 j; decide) hF hc hv (.inl rfl) hD
  have es : shape tw.1.n 1 0 (plc (2 / 5) a h) = fld (2 / 5) a h := shape_out a h
  rw [es] at hQ hg
  have hz := H Q t hQ hg
  rw [hz] at eD
  change worldDest 1 (plc (2 / 5) a h i) (othersOf (fun j => (plc (2 / 5) a h j, col6 j)) i) = _
  change spot 6 1 0 (plc (2 / 5) a h i 1)
    (worldDest 1 (plc (2 / 5) a h i) (othersOf (fun j => (plc (2 / 5) a h j, col6 j)) i)) = z at eD
  change FCol 6 (cellOf i) (fold 6
    ((worldDest 1 (plc (2 / 5) a h i) (othersOf (fun j => (plc (2 / 5) a h j, col6 j)) i) 0 - 0) / 1)) at hcD
  generalize worldDest 1 (plc (2 / 5) a h i) (othersOf (fun j => (plc (2 / 5) a h j, col6 j)) i) = D at eD hcD ⊢
  have a1 : fold 6 ((D 0 - 0) / 1) = z.1 := congrArg Prod.fst eD
  have a2 : (D 1 - plc (2 / 5) a h i 1) / 1 = z.2 := congrArg Prod.snd eD
  have a3 := Service.fold_sub (n := 6) (by norm_num) (cellOf i).isLt (hc i) hcD
  have a4 : fold 6 ((plc (2 / 5) a h i 0 - 0) / 1) = foldX (2 / 5) 0 i :=
    congrArg Prod.fst (congrFun (shape_out a h) i)
  have a5 : plc (2 / 5) a h i 0 = spotX (2 / 5) 0 i := pt_zero _ _
  have a6 : plc (2 / 5) a h i 1 = hts a h i := pt_one _ _
  rw [a1, a4, a5] at a3
  rw [a6] at a2
  exact eq_pt (by linarith) (by linarith)

/-- **The first *Look***: leader `3`, `1/2` above all followers on its base column, breaks straight down to `-6`. -/
theorem dest_3 : worldDest 1 (plc (2 / 5) (1 / 10) (1 / 2) 3)
    (othersOf (fun j => (plc (2 / 5) (1 / 10) (1 / 2) j, col6 j)) 3) = pt (spotX (2 / 5) 0 3) (-6) := by
  rw [dest_of (1 / 10) (1 / 2) 3 (z := (5 / 2, -(13 / 2))) fun Q t hQ hg => ?_]
  · rw [fx3]
    show pt (spotX (2 / 5) 0 3 + (5 / 2 - 5 / 2)) (-(13 / 2) + 1 / 2) = _
    norm_num
  have m := fun j => (mem_view hQ (p := (foldX (2 / 5) 0 j, hts (1 / 10) (1 / 2) j - hts (1 / 10) (1 / 2) 3))).2 ⟨j, rfl⟩
  rcases hg with ⟨-, H, hH, -⟩ | ⟨-, ⟨-, H, hH, -⟩ | ⟨-, ⟨hi, -⟩ | ⟨-, b, hb, hw, hg⟩⟩⟩
  · exfalso
    have h1 := hH.1 _ (m 0) inner_0
    have h2 := (hH.2.1 _ (m 3) _ base_r (wide_3 (2 / 5))).2
    change (0 : ℝ) - 1 / 2 = H at h1
    change (1 / 2 : ℝ) - 1 / 2 = H + offs (5 / 2) (foldX (2 / 5) 0 3) / 4 at h2
    rw [fx3, offs_r] at h2
    linarith
  · exfalso
    have h2 := (hH.1 _ (m 3) _ base_r (wide_3 (2 / 5))).1
    change offs (5 / 2) (foldX (2 / 5) 0 3) = _ at h2
    rw [fx3, offs_r] at h2
    norm_num at h2
  · exact absurd (wide_3 (2 / 5)) (hi _ base_r)
  obtain rfl := wide_unique (by norm_num) hb base_r hw (wide_3 (2 / 5))
  rcases hg with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hf, hw1⟩, -⟩, hB⟩
  · exfalso
    have h1 := (hS.1 _ base_l _ (Finset.mem_insert_of_mem (hQ.mem (j := 2) (by decide))) wide_2).1
    change |foldX (2 / 5) 0 2 - -(5 / 2)| < 1 / 3 at h1
    rw [fx2] at h1
    have := (abs_lt.1 h1).1
    norm_num at this
  · obtain ⟨h1, h2⟩ := tidy_inner (by norm_num) hq hf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    have e : w = -(1 / 2) := by
      rw [← hw1]
      show hts (1 / 10) (1 / 2) j - 1 / 2 = _
      rw [inner_cases h2]; norm_num
    subst e
    unfold BreakAt at hB
    rw [card_pal, fx3, offs_r] at hB
    push_cast at hB
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
    · norm_num at h
    · norm_num at h
    · have := h.2; norm_num at this
    · rw [h]; norm_num

/-- **The second *Look***: leader `3` is just passing the height of the followers, so leader `2` takes the places for a
homecoming and goes to its base. -/
theorem dest_2 : worldDest 1 (plc (2 / 5) (1 / 10) 0 2)
    (othersOf (fun j => (plc (2 / 5) (1 / 10) 0 j, col6 j)) 2) = pt (spotX 0 0 2) 0 := by
  rw [dest_of (1 / 10) 0 2 (z := (-(5 / 2), -(1 / 10))) fun Q t hQ hg => ?_]
  · rw [fx2]
    show pt (-(1 / 2) - 2 / 5 + (-(5 / 2) - (-(5 / 2) - 2 / 5))) (-(1 / 10) + 1 / 10) = pt (-(1 / 2) - 0) 0
    norm_num
  have m := fun j => (mem_view hQ (p := (foldX (2 / 5) 0 j, hts (1 / 10) 0 j - hts (1 / 10) 0 2))).2 ⟨j, rfl⟩
  have home : HomeAt 6 (pts Q (foldX (2 / 5) 0 2)) (-(1 / 10)) := by
    refine ⟨fun p hp hf => ?_, fun p hp b hb hw => ?_, _, m 2, _, base_l, wide_2, ?_⟩
    · obtain ⟨j, rfl⟩ := (mem_view hQ).1 hp
      show hts (1 / 10) 0 j - 1 / 10 = _
      rw [inner_cases hf]; norm_num
    · obtain ⟨j, rfl⟩ := (mem_view hQ).1 hp
      rcases lead_cases hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show (0 ≤ offs (-(5 / 2)) (foldX (2 / 5) 0 2) ∧ offs (-(5 / 2)) (foldX (2 / 5) 0 2) ≤ 2 / 5) ∧
          (1 / 10 - 1 / 10 : ℝ) = -(1 / 10) + offs (-(5 / 2)) (foldX (2 / 5) 0 2) / 4
        rw [fx2, offs_l]; norm_num
      · show (0 ≤ offs (5 / 2) (foldX (2 / 5) 0 3) ∧ offs (5 / 2) (foldX (2 / 5) 0 3) ≤ 2 / 5) ∧
          (0 - 1 / 10 : ℝ) = -(1 / 10) + offs (5 / 2) (foldX (2 / 5) 0 3) / 4
        rw [fx3, offs_r]; norm_num
    · show foldX (2 / 5) 0 2 ≠ _
      rw [fx2]; norm_num
  rcases hg with ⟨-, H, hH, h⟩ | ⟨h, -⟩
  swap
  · exact absurd ⟨_, home⟩ h
  have h1 := hH.1 _ (m 0) inner_0
  change (0 : ℝ) - 1 / 10 = H at h1
  rcases h with ⟨hi, -⟩ | ⟨-, b, hb, hw, h⟩
  · exact absurd wide_2 (hi _ base_l)
  obtain rfl := wide_unique (by norm_num) hb base_l hw wide_2
  rw [h, ← h1]; norm_num

/-! ## The events -/

/-- The event runs on this world, for the least move `1`. -/
abbrev TRun := SepERun (axesAt 1) program tw.1 tw.junk

/-- The states of these runs. -/
abbrev TState := EState (colouredSystem (axesAt 1) 6 2) (Fin 2)

/-- One event, with compass frames and no stop. -/
def go (s : TState) (e : Ev 6 P) : TState :=
  s.run (progAlg (axesAt 1) program 6 2 tw.junk) (colouredPaths (axesAt 1) 6 2) (stopAdv 1) e

/-- The robots are at the places `p`. -/
def At (s : TState) (p : Fin 6 → P) : Prop := ∀ j, s.conf j = ((p j, col6 j), col6 j)

/-- The places and the targets of a state. -/
def Shows (s : TState) (p g : Fin 6 → P) : Prop := (fun i => (s.conf i).1.1) = p ∧ Two.aimBy program s = g

theorem At.shows {s : TState} {p g : Fin 6 → P} (h : At s p) (hg : ∀ j, Two.aimBy program s j = g j) : Shows s p g :=
  ⟨funext fun j => congrArg (fun c => c.1.1) (h j), funext hg⟩

theorem At.aim_idle {s : TState} {p : Fin 6 → P} (h : At s p) {j : Fin 6} (hj : s.phase j = .idle) :
    Two.aimBy program s j = p j := by
  unfold Two.aimBy; rw [hj]; exact congrArg (fun c => c.1.1) (h j)

theorem aim_moving {s : TState} {j : Fin 6} {y : P} (hj : s.phase j = .moving y) : Two.aimBy program s j = y := by
  unfold Two.aimBy; rw [hj]

/-- ***Look*** of robot `i`, whose move will not be stopped. -/
theorem At.look {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} (hi : s.phase i = .idle) {D : P}
    (hD : worldDest 1 (p i) (othersOf (fun j => (p j, col6 j)) i) = D) :
    At (go s (.look i)) p ∧ (∀ j, j ≠ i → (go s (.look i)).phase j = s.phase j) ∧
      Two.aimBy program (go s (.look i)) i = D ∧ At (go (go s (.look i)) (.compute i)) p ∧
      (∀ j, j ≠ i → (go (go s (.look i)) (.compute i)).phase j = s.phase j) ∧
      (go (go s (.look i)) (.compute i)).phase i = .moving D := by
  have hl := program_look 1 (stopAdv 1) (fun j => (p j, col6 j)) i (stopAdv_ok 1 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hl := hl.trans hD
  have hstop : Two.stopBy program 1 (stopAdv 1) (fun j => (p j, col6 j)) i = D := by
    rw [← stop_eq (δ := 1) (τ := 1) (p := p i) (D := D) (q := D) (.inl ⟨rfl, rfl⟩), ← hl]
    rfl
  have hseen : s.seen = fun j => (p j, col6 j) := funext fun j => congrArg Prod.fst (h j)
  have e1 : go s (.look i) = { s with phase := Function.update s.phase i (.looked (stopAdv 1) s.seen) } :=
    run_look s (stopAdv 1) i hi
  rw [hseen] at e1
  have hc1 : At (go s (.look i)) p := fun j => by rw [e1]; exact h j
  have hph : (go s (.look i)).phase i = .looked (stopAdv 1) (fun j => (p j, col6 j)) := by
    rw [e1]; exact Function.update_self ..
  have hph' : ∀ j, j ≠ i → (go s (.look i)).phase j = s.phase j := fun j hj => by
    rw [e1]; exact Function.update_of_ne hj _ _
  have ha : Two.aimBy program (go s (.look i)) i = D := by unfold Two.aimBy; rw [hph]; exact hstop
  refine ⟨hc1, hph', ha, ?_⟩
  generalize go s (.look i) = s₁ at *
  have e2 : go s₁ (.compute i) =
      { conf := Function.update s₁.conf i (((s₁.conf i).1.1, (s₁.conf i).2), (s₁.conf i).2),
        phase := Function.update s₁.phase i (.moving (Two.stopBy program 1 (stopAdv 1) (fun j => (p j, col6 j)) i)) } :=
    run_compute s₁ (stopAdv 1) (stopAdv 1) (fun j => (p j, col6 j)) i hph
  refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [e2]
    show Function.update s₁.conf i _ j = _
    by_cases hj : j = i
    · subst hj; exact (Function.update_self ..).trans (by rw [hc1 j]; rfl)
    · exact (Function.update_of_ne hj _ _).trans (hc1 j)
  · rw [e2]; exact (Function.update_of_ne hj _ _).trans (hph' j hj)
  · rw [e2]
    exact (Function.update_self ..).trans (congrArg Phase.moving hstop)

/-- A moving robot goes on to the point `q` of its way. -/
theorem At.progress {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} {y q : P} (hi : s.phase i = .moving y)
    (hq : q ∈ segment ℝ (p i) y) : At (go s (.progress i q)) (Function.update p i q) ∧
      ∀ j, (go s (.progress i q)).phase j = s.phase j := by
  have hq' : (colouredPaths (axesAt 1) 6 2).on (s.conf i).1.1 y q := by rw [h i]; exact hq
  have e : go s (.progress i q) =
      { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } :=
    run_progress s (stopAdv 1) i y q hi hq'
  refine ⟨fun j => ?_, fun j => by rw [e]⟩
  rw [e]
  show Function.update s.conf i _ j = _
  by_cases hj : j = i
  · subst hj; rw [Function.update_self (f := p)]
    exact (Function.update_self ..).trans (by rw [h j]; rfl)
  · rw [Function.update_of_ne (f := p) hj]; exact (Function.update_of_ne hj _ _).trans (h j)

/-! ## The run -/

/-- The four events. -/
def evs : ℕ → Ev 6 P
  | 0 => .look 3
  | 1 => .compute 3
  | 2 => .progress 3 (pt (spotX (2 / 5) 0 3) 0)
  | 3 => .look 2
  | _ => .idle

theorem plc_ne (s s' a a' h h' : ℝ) {j : Fin 6} (h2 : j ≠ 2) (h3 : j ≠ 3) : plc s a h j = plc s' a' h' j := by
  fin_cases j <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h3

/-- **The run**: admitted, with these places and targets at the times `0, …, 4`. -/
theorem exists_run : ∃ r : TRun, EAdmitted (axesAt 1) tw.1 r ∧
    Shows (r.state 0) (plc (2 / 5) (1 / 10) (1 / 2)) (plc (2 / 5) (1 / 10) (1 / 2)) ∧
    Shows (r.state 1) (plc (2 / 5) (1 / 10) (1 / 2)) (plc (2 / 5) (1 / 10) (-6)) ∧
    Shows (r.state 2) (plc (2 / 5) (1 / 10) (1 / 2)) (plc (2 / 5) (1 / 10) (-6)) ∧
    Shows (r.state 3) (plc (2 / 5) (1 / 10) 0) (plc (2 / 5) (1 / 10) (-6)) ∧
    Shows (r.state 4) (plc (2 / 5) (1 / 10) 0) (plc 0 0 (-6)) := by
  let r₀ : TRun := ⟨startConf (axesAt 1) team, evs, fun _ => stopAdv 1⟩
  have h0 : At (r₀.state 0) (plc (2 / 5) (1 / 10) (1 / 2)) := fun _ => rfl
  have i0 : ∀ j : Fin 6, (r₀.state 0).phase j = .idle := fun _ => rfl
  obtain ⟨h1, i1, a1, h2, i2, m2⟩ := h0.look (i0 3) dest_3
  have hq : pt (spotX (2 / 5) 0 3) 0 ∈ segment ℝ (plc (2 / 5) (1 / 10) (1 / 2) 3) (pt (spotX (2 / 5) 0 3) (-6)) := by
    refine ⟨12 / 13, 1 / 13, by norm_num, by norm_num, by norm_num, eq_pt ?_ ?_⟩
    · show 12 / 13 * (pt (spotX (2 / 5) 0 3) (1 / 2)) 0 + 1 / 13 * (pt (spotX (2 / 5) 0 3) (-6)) 0 = _
      rw [pt_zero, pt_zero]; ring
    · show 12 / 13 * (pt (spotX (2 / 5) 0 3) (1 / 2)) 1 + 1 / 13 * (pt (spotX (2 / 5) 0 3) (-6)) 1 = _
      rw [pt_one, pt_one]; norm_num
  obtain ⟨h3, i3⟩ := h2.progress m2 hq
  have e3 : Function.update (plc (2 / 5) (1 / 10) (1 / 2)) 3 (pt (spotX (2 / 5) 0 3) 0) = plc (2 / 5) (1 / 10) 0 :=
    (update_ext (f := plc (2 / 5) (1 / 10) 0) (g := plc (2 / 5) (1 / 10) (1 / 2)) rfl
      fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj).symm
  rw [e3] at h3
  obtain ⟨h4, i4, a4, -⟩ := h3.look ((i3 2).trans ((i2 2 (by decide)).trans (i0 2))) dest_2
  have s0 : Shows (r₀.state 0) (plc (2 / 5) (1 / 10) (1 / 2)) (plc (2 / 5) (1 / 10) (1 / 2)) :=
    h0.shows fun j => h0.aim_idle (i0 j)
  have rest : ∀ {h : ℝ} {j : Fin 6}, j ≠ 3 → plc (2 / 5) (1 / 10) h j = plc (2 / 5) (1 / 10) (-6) j := by
    intro h j hj; fin_cases j <;> first | rfl | exact absurd rfl hj
  have s1 := h1.shows (g := plc (2 / 5) (1 / 10) (-6)) fun j => by
    by_cases hj : j = 3
    · subst hj; exact a1
    · exact (h1.aim_idle ((i1 j hj).trans (i0 j))).trans (rest hj)
  have s2 := h2.shows (g := plc (2 / 5) (1 / 10) (-6)) fun j => by
    by_cases hj : j = 3
    · subst hj; exact aim_moving m2
    · exact (h2.aim_idle ((i2 j hj).trans (i0 j))).trans (rest hj)
  have s3 := h3.shows (g := plc (2 / 5) (1 / 10) (-6)) fun j => by
    by_cases hj : j = 3
    · subst hj; exact aim_moving ((i3 3).trans m2)
    · exact (h3.aim_idle ((i3 j).trans ((i2 j hj).trans (i0 j)))).trans (rest hj)
  have s4 := h4.shows (g := plc 0 0 (-6)) fun j => by
    by_cases hj : j = 2
    · subst hj; exact a4
    by_cases hj' : j = 3
    · subst hj'; exact aim_moving ((i4 3 (by decide)).trans ((i3 3).trans m2))
    · exact (h4.aim_idle ((i4 j hj).trans ((i3 j).trans ((i2 j hj').trans (i0 j))))).trans (plc_ne _ _ _ _ _ _ hj hj')
  have hs := glue_state r₀ 4 tailEv (fun _ => stopAdv 1)
  refine ⟨glue r₀ 4 tailEv (fun _ => stopAdv 1), ⟨rfl, glue_fair r₀ 4 _,
    glue_adv r₀ 4 _ _ _ (fun _ => stopAdv_ok 1 1) fun _ => stopAdv_ok 1 1⟩, ?_⟩
  have sh : ∀ k ≤ 4, ∀ {p g : Fin 6 → P}, Shows (r₀.state k) p g →
      Shows ((glue r₀ 4 tailEv (fun _ => stopAdv 1)).state k) p g := fun k hk _ _ h =>
    (congrArg (fun s => Shows s _ _) (hs k hk)).mpr h
  exact ⟨sh 0 (by norm_num) s0, sh 1 (by norm_num) s1, sh 2 (by norm_num) s2, sh 3 (by norm_num) s3, sh 4 le_rfl s4⟩

/-! ## The start is not over -/

theorem leads_2 (a h : ℝ) : Leads (fld (2 / 5) a h) (-(5 / 2)) 2 := ⟨base_l, wide_2⟩
theorem leads_3 (a h : ℝ) : Leads (fld (2 / 5) a h) (5 / 2) 3 := ⟨base_r, wide_3 (2 / 5)⟩

/-- **The start is not over** while leader `2` is `2/5` outside, leader `3` is on its base column, and the place or the
target of leader `3` is off the row of the followers. -/
theorem not_over {r : TRun} {t : ℕ} {h h' : ℝ} {g : Fin 6 → P}
    (hs : Shows (r.state t) (plc (2 / 5) (1 / 10) h) g) (hg : shape 6 1 0 g 3 = (5 / 2, h')) (hh : h ≠ 0 ∨ h' ≠ 0) :
    ¬ Over r 1 0 t := by
  have hp : r.posAt t = plc (2 / 5) (1 / 10) h := hs.1
  have hg' : aimAt r t = g := hs.2
  unfold Over
  rw [hp, hg']
  have e : shape tw.1.n 1 0 (plc (2 / 5) (1 / 10) h) = fld (2 / 5) (1 / 10) h := shape_out _ _
  rintro (hc | hc | ⟨H, h1, -, h3⟩)
  · have h1 := hc.1.2.1 (-(5 / 2)) (2 : Fin 6) (by rw [e]; exact leads_2 _ _)
    rw [e] at h1
    change |foldX (2 / 5) 0 2 - -(5 / 2)| < 1 / 3 at h1
    rw [fx2] at h1
    have := (abs_lt.1 h1).1
    norm_num at this
  · rw [e] at hc
    have h1 := (hc (5 / 2) (3 : Fin 6) (leads_3 _ _)).1.1
    change offs (5 / 2) (foldX (2 / 5) 0 3) = _ at h1
    rw [fx3, offs_r] at h1
    norm_num at h1
  · rw [e] at h1 h3
    have k0 := h1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 6))) inner_0
    change (0 : ℝ) = H at k0
    have k3 := (h1.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 6))) _ base_r (wide_3 (2 / 5))).2
    change h = H + offs (5 / 2) (foldX (2 / 5) 0 3) / 4 at k3
    rw [fx3, offs_r] at k3
    have k4 := (h3 (5 / 2) (3 : Fin 6) (leads_3 _ _)).2
    change (shape 6 1 0 g 3).2 = H + offs (5 / 2) (shape 6 1 0 g 3).1 / 4 at k4
    rw [hg, offs_r] at k4
    change h' = H + (5 / 2 - 5 / 2) / 4 at k4
    rcases hh with hh | hh
    · exact hh (by linarith)
    · exact hh (by linarith)

/-! ## The potential -/

theorem bases_six : bases 6 = {5 / 2, -(5 / 2)} := by unfold bases; rw [ite_eq_right not_odd_six, half_six]

/-- The potential, written out for the two bases. -/
theorem phi_eq (κ : ℕ) (x y : Fin 6 → ℝ × ℝ) : phi κ x y =
    (Finset.univ.filter fun l => Leads x (5 / 2) l).sup (stage κ x y (5 / 2)) +
      (Finset.univ.filter fun l => Leads x (-(5 / 2)) l).sup (stage κ x y (-(5 / 2))) := by
  unfold phi
  rw [bases_six, Finset.sum_pair (by norm_num)]

/-- **Before the second *Look*** leader `2` waits: the potential is at most `2`. -/
theorem phi_before (κ : ℕ) : phi κ (fld (2 / 5) (1 / 10) 0) (fld (2 / 5) (1 / 10) (-6)) ≤ 2 := by
  have h3 : (Finset.univ.filter fun l => Leads (fld (2 / 5) (1 / 10) 0) (5 / 2) l).sup
      (stage κ (fld (2 / 5) (1 / 10) 0) (fld (2 / 5) (1 / 10) (-6)) (5 / 2)) ≤ 2 :=
    Finset.sup_le fun l _ => by unfold stage; split_ifs <;> omega
  have h2 : (Finset.univ.filter fun l => Leads (fld (2 / 5) (1 / 10) 0) (-(5 / 2)) l).sup
      (stage κ (fld (2 / 5) (1 / 10) 0) (fld (2 / 5) (1 / 10) (-6)) (-(5 / 2))) ≤ 0 := by
    refine Finset.sup_le fun l hl => ?_
    obtain ⟨hb, hw⟩ := (Finset.mem_filter.1 hl).2
    rcases lead_cases hb hw with ⟨rfl, -⟩ | ⟨-, h⟩
    swap
    · norm_num at h
    have hW : Waits (fld (2 / 5) (1 / 10) 0) (fld (2 / 5) (1 / 10) (-6)) (-(5 / 2)) 2 := by
      have ho : offs (-(5 / 2)) (foldX (2 / 5) 0 2) = 2 / 5 := by rw [fx2, offs_l]; ring
      refine ⟨⟨ho, ho⟩, fun f hf => ?_⟩
      show (1 / 10 - 1 / 10 : ℝ) ≤ hts (1 / 10) 0 f ∧ (1 / 10 - 1 / 10 : ℝ) ≤ hts (1 / 10) (-6) f
      rw [inner_cases hf, inner_cases hf]; norm_num
    unfold stage
    rw [ite_eq_left hW]
  rw [phi_eq]; omega

/-- **After it** no leader waits, is on the lane or is deep: the potential is `4`. -/
theorem phi_after (κ : ℕ) : 4 ≤ phi κ (fld (2 / 5) (1 / 10) 0) (fld 0 0 (-6)) := by
  have key : ∀ (b : ℝ) (l : Fin 6), Leads (fld (2 / 5) (1 / 10) 0) b l → ¬ (offs b (fld (2 / 5) (1 / 10) 0 l).1 = 2 / 5 ∧
      offs b (fld 0 0 (-6) l).1 = 2 / 5) → ¬ (2 / 5 < offs b (fld (2 / 5) (1 / 10) 0 l).1) →
      0 ≤ (fld (2 / 5) (1 / 10) 0 l).2 →
      2 ≤ (Finset.univ.filter fun l => Leads (fld (2 / 5) (1 / 10) 0) b l).sup
        (stage κ (fld (2 / 5) (1 / 10) 0) (fld 0 0 (-6)) b) := by
    intro b l hl h1 h2 h0
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := stage κ (fld (2 / 5) (1 / 10) 0) (fld 0 0 (-6)) b)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩))
    unfold stage
    rw [ite_eq_right fun h => h1 h.1, ite_eq_right]
    rintro (⟨h, -⟩ | h)
    · exact h2 h
    · have h3 := (h 0 inner_0).1.1
      change _ ≤ (0 : ℝ) at h3
      have : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      linarith
  have a3 := key _ _ (leads_3 (1 / 10) 0)
    (fun h => by
      have h := h.1
      change offs (5 / 2) (foldX (2 / 5) 0 3) = _ at h
      rw [fx3, offs_r] at h; norm_num at h)
    (fun h => by
      change _ < offs (5 / 2) (foldX (2 / 5) 0 3) at h
      rw [fx3, offs_r] at h; norm_num at h) (le_refl (0 : ℝ))
  have a2 := key _ _ (leads_2 (1 / 10) 0)
    (fun h => by
      have h := h.2
      change offs (-(5 / 2)) (foldX 0 0 2) = _ at h
      rw [fx2, offs_l] at h; norm_num at h)
    (fun h => by
      change _ < offs (-(5 / 2)) (foldX (2 / 5) 0 2) at h
      rw [fx2, offs_l] at h; norm_num at h) (by show (0 : ℝ) ≤ 1 / 10; norm_num)
  rw [phi_eq]; omega

/-! ## The refutation -/

theorem start_frame : IsFrame tw.1.n 1 0 (Finset.univ.image tw.1.start) := frame_at ok_out in_zero.ok _

/-- **One admitted run from an idle start that is a frame**: the start is not over at the times `0, …, 4`, and the *Look*
at time `3` raises the potential from at most `2` to `4`. -/
theorem bad_run : ∃ r : TRun, EAdmitted (axesAt 1) tw.1 r ∧ (∀ s ≤ 4, ¬ Over r 1 0 s) ∧
    Phi r 1 0 3 ≤ 2 ∧ Phi r 1 0 4 = 4 := by
  obtain ⟨r, hr, h0, h1, h2, h3, h4⟩ := exists_run
  have out : ∀ h : ℝ, shape 6 1 0 (plc (2 / 5) (1 / 10) h) 3 = (5 / 2, h) := fun h => by
    rw [shape_out]; exact Prod.ext (fx3 (2 / 5)) rfl
  have inn : shape 6 1 0 (plc 0 0 (-6)) 3 = (5 / 2, -6) := by
    rw [shape_in]; exact Prod.ext (fx3 0) rfl
  refine ⟨r, hr, fun s hs => ?_, ?_, ?_⟩
  · interval_cases s
    · exact not_over h0 (out _) (.inl (by norm_num))
    · exact not_over h1 (out _) (.inl (by norm_num))
    · exact not_over h2 (out _) (.inl (by norm_num))
    · exact not_over h3 (out _) (.inr (by norm_num))
    · exact not_over h4 inn (.inr (by norm_num))
  · have hp : r.posAt 3 = _ := h3.1
    have hg : aimAt r 3 = _ := h3.2
    unfold Phi
    rw [hp, hg]
    show phi _ (shape 6 1 0 _) (shape 6 1 0 _) ≤ 2
    rw [shape_out, shape_out]
    exact phi_before _
  · have hp : r.posAt 4 = _ := h4.1
    have hg : aimAt r 4 = _ := h4.2
    unfold Phi
    refine le_antisymm (phi_le _ _ _) ?_
    rw [hp, hg]
    show 4 ≤ phi _ (shape 6 1 0 _) (shape 6 1 0 _)
    rw [shape_out, shape_in]
    exact phi_after _

end SevenPhi

/-- **`PhiDrops` is false**: six robots, two colours, an idle start that is a frame, no old target at the start. -/
theorem not_phiDrops : ¬ PhiDrops := by
  intro h
  obtain ⟨r, hr, hO, h3, h4⟩ := SevenPhi.bad_run
  have h5 : Phi r 1 0 4 ≤ Phi r 1 0 3 := h 1 one_pos SevenPhi.tw (by show 5 ≤ 6; norm_num)
    (by show ∃ i j, col6 i ≠ col6 j; decide) r hr 1 0 SevenPhi.start_frame 3 hO
  omega

/-- **`StartLength` as it is stated is true for an empty reason**: its first hypothesis is `PhiDrops`, which is false.  It
gives no time bound for the start. -/
theorem SevenPhi.startLength_vacuous : StartLength := fun h => absurd h not_phiDrops

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
