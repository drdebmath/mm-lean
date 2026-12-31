module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadLoose
public import MobilityMatters.Survey.Separation.Async.SevenLastReachStep

@[expose] public section

/-!
# Eight robots, two colours: a run in which `LeadHues` and `Parted` hold together at the first last step

Hub task 7955, item (2) of task 7934, after `SevenLastLeadHues.lean` and `SevenLastLeadLoose.lean`.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **The answer to item (2) is yes for `n = 8`: an admitted run from
rest comes to a `Stop` at which both leaders are home, a leader steps, and `LeadHues` and `Parted` hold.  So the case that `SevenLastLeadHues.Parted.ends` closes is not empty.**

## The run

Eight robots with the colours `partHue`: the followers `1` and `6`, each next to a leader, and the right leader `7` have the second colour (rank `2`), the left leader `0` and the followers `2` to `5` the first.  Every least move
`0 < δ ≤ 1/4`.  At the start (`first`) all robots are idle, all followers are at `0`, and both leaders are strictly inside, `1/2` above.  Both halves do the same.

1. Both leaders look, see no sound places and dive; each is stopped at `-2/5` (as target).
2. On the way each is on the true signal point of the nearest follower of its half for the height `0` (`ready`).  The followers `1` and `6` look there and get the target `-5/2`.
3. The leaders arrive at `-2/5`; the followers `1` and `6` are on their way at `-5/4` (`deep`).
4. Both leaders look, see no sound places, go level outwards and are stopped on their base columns.
5. The left leader looks.  Under the height `3/2` the followers `2` to `5` are on their rows, and `1` and `6` are exactly `1/4` below theirs.  If the leader takes the second colour for its own, this is a final phase, though `1` and
   `6` are still moving.  Its new target is the row `-1`.  This is the first last step `t`.

At `t` the followers `1` and `6` have targets `3/2` below their rows: the second colour is `Parted`.  One colour is left outside `offRows`, so `LeadHues` holds by its second alternative.

## Status

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| item (2) of task 7934, `n = 8`; revision of pp. 186-189 | **`leadParted_reached`** | `0 < δ ≤ 1/4` (`δ` the least move); eight robots, the colours `partHue`, the start `first` | PROVED here: a run is given, with `Reached`, `Stop`, home, `LeadStep`, `TwoPending`, `Present`, `LeadHues`, a final view of the level `3/2`, `Parted`, and `Over` at a later time |
| the same | `reached`, `to_ready`, `to_deep`, `to_late` | `0 < δ`; `δ ≤ 1/4` for the first and the last leg; `Comes` (the state before is reached) for all but `to_ready` | PROVED here |
| the same | `Reached.stop`, `.home`, `.leadStep`, `.two`, `.present`, `.viewed`, `.parted`, `.leadHues`, `.not_loose`, `.low` | `Reached` | PROVED here, for this run |
| bound of `SevenLastLeadHues.over_or_leadLoose` | `Reached.ends` | `Reached`; `Low`, the two bounds on `N` and `J`, `twoEpochs J N` epochs after `t` | PROVED here, from that theorem |
| the same | `Reached.over_later` | `Reached`, `0 < δ` | PROVED here; the time is not bounded in the statement |
| the invariant of the run | `now_open`, `no_last`, `now_order`, `now_home`, `half_fit` | a state of `Now` (`no_last`: also the next one); `half_fit`: a half in one of its `Stage`s | PROVED here |
| the looks of the run, pp. 187-188 | `look_start`, `look_called`, `look_out`, `look_last`, `look_break`, `blind_in`, `blind_late`, `late_final`, `late_snd` | the places in the statements | PROVED here, one view each |
| | `partHue`, `Stage`, `Now`, `first`, `ready`, `deep`, `late`, `aims`, `seen`, `Dest`, `Comes`, `Reached` | | DEFINED |

`lead_abs`, `blind_late`, `not_clean`, `mix_one`, `one_unit`, `dest_ex`, `look_break` and the `Comes` lemmas are those of `SevenLastReach.lean` for the colours `partHue`; that file fixes its own colours, so they are proved again.

## What stays open

* `LeadLoose` for `n = 8`, that is `SevenLastLeadLoose.LeadEight`: this run is not in it (`Reached.not_loose`).  Whether a run reaches `LeadEight` is not known.
* `Parted` for a colour of rank `1` together with `LeadHues`, and the joint state for even `n ≥ 10`: no run is given and none is excluded.
* One leader home with its target off its column (`SevenLastJoined.Astray`), three or more colours, starts that are not `RestRooted`, teams of `4` and `6` robots, odd teams, `δ > 1/4` for this run.
* The correctness of the whole program and the headline row.

No search was made for this file; the run was found by hand.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastLeadPartedReach

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col on_col shows_lead)
open SevenRowsNear (foll_of shown)
open SevenPoor (In view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half below far sigD)
open SevenLooseCut (inA sig_num)
open SevenLooseInner (LastStep LooseOrder Indoors)
open SevenLooseHalves (Nearest nearest_ex FitAt folls mem_folls Under)
open SevenLoosePending (HalfKept AllSink)
open SevenLooseReturn (Loose)
open SevenLooseBreak (Low Opn)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 half8 base8 baseL baseR s₁ c₁ nums cell_l cell_r fol8 r1 r2 Ends)
open SevenLastManyRoot (Side sideL sideR offs_pt c₃ s₃ q₀ more sg₁ sg₂ st upd st_ends st_foll cells_st lead_or pt_L pt_R endL endR cell_1 cell_6 part_zero way_f full full' frac wv
  wv' wh' in_c Post post_mk served_1 near_L near_R in_of at_f no_fol0 dists)
open SevenLastPending (Present TwoHues)
open SevenLastTwoOld (offRows mem_off)
open SevenLastJoined (Stop TwoPending LeadStep stop_of_first)
open SevenLastStepLeft (Mono)
open SevenLastLeadThin (LeadFew)
open SevenLastLeadOne (LeadHues)
open SevenLastLeadFew (twoEpochs)
open SevenLastLeadHues (Parted LeadLoose over_or_leadLoose)
open SevenLastLeadLoose (Viewed)

/-! ## 1. The colours -/

section colours

/-- The colours, from the left base to the right one: follower `1`, follower `6` and the right leader `7` have colour `1`, the left leader `0` and the four inner followers colour `0`. -/
def partHue : Fin 8 → Fin 2 := ![0, 1, 0, 0, 0, 0, 1, 1]

theorem partHue_two : ∃ i j : Fin 8, partHue i ≠ partHue j := by decide
theorem partHue_twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ partHue j = partHue i := by decide
theorem partHue_pal : palette partHue = Finset.univ := by unfold palette; decide
theorem partHue_card : (palette partHue).card = 2 := by rw [partHue_pal]; rfl
theorem partHue_rk0 : rk (palette partHue) 0 = 1 := by rw [partHue_pal]; unfold rk; decide
theorem partHue_rk1 : rk (palette partHue) 1 = 2 := by rw [partHue_pal]; unfold rk; decide
theorem partHue_mem (a : Fin 2) : a ∈ palette partHue := by rw [partHue_pal]; exact Finset.mem_univ a

theorem partHue_row (X : ℝ) (j : Fin 8) : (partHue j = 0 → rowOf partHue X j = X - 3 / 2) ∧ (partHue j = 1 → rowOf partHue X j = X - 5 / 2) := by
  constructor <;> intro h
  · show row X (rk (palette partHue) (partHue j)) = _; rw [h, partHue_rk0, r1]
  · show row X (rk (palette partHue) (partHue j)) = _; rw [h, partHue_rk1, r2]

theorem partHue_foll : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → (j = 1 ∨ j = 6) ∧ partHue j = 1 ∨ (j ≠ 1 ∧ j ≠ 6) ∧ partHue j = 0 := by decide

variable {b : ℝ} {l f₁ f₂ f₃ : Fin 8}

theorem six8 : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
theorem four8 : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j ≠ 1 ∧ j ≠ 6 → j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide

/-- In both halves the follower next to the leader has colour `1` and the two others colour `0`. -/
theorem partHue_side (S : Side b l f₁ f₂ f₃) : partHue f₁ = 1 ∧ partHue f₂ = 0 ∧ partHue f₃ = 0 := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;> decide

end colours

section eight

variable {b v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-! ## 2. The places that are not sound -/

/-- **A leader at the distance `c₁`, at the height `1/2` or `-2/5`, with the second follower of its half at `0`**: not sound. -/
theorem blind_in (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (h : x l = SevenLastManyRoot.pt b c₁ y) (hy : y = 1 / 2 ∨ y = -(2 / 5)) (h2 : (x f₂).2 = 0) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {W : GridView 2} (hV : Shows partHue x j v W) : ¬ Sound 8 (palette partHue) W := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, ⟨m4, -⟩, -⟩ := more
  have hl := S.leads hc
  have i2 : In (Equiv.refl (Fin 8)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have mm := shown five8 hc hV i2.1 (by rintro rfl; exact no_fol0 hj i2.1)
  have k2 := (partHue_side S).2.1
  rintro ⟨-, Y, hX⟩
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  obtain ⟨h1, h3⟩ := view_half S.sign.1 hl neg hV hX
  have yy : (x l).2 = y := by rw [h]; rfl
  rw [yy, abs_le] at h1
  rcases h3 _ mm (foll_of five8 hc i2.1) with (h4 | h4) | h4
  · have h4 : (x f₂).2 - v = Y := h4
    rw [h2] at h4
    rcases hy with rfl | rfl <;> linarith [h1.1, h1.2]
  · have h4 : (x f₂).2 - v = row Y (rk (palette partHue) (partHue f₂)) := h4
    rw [k2, partHue_rk0, r1, h2] at h4
    rcases hy with rfl | rfl <;> linarith [h1.1, h1.2]
  · have h5 := desc_sig five8 hc hl i2 hV rfl h4
    have h5 : ((x l).1, (x l).2 - v) = sig 8 (palette partHue).card b Y (colOf (Equiv.refl _) f₂) (rk (palette partHue) (partHue f₂)) := h5
    rw [k2, partHue_rk0, partHue_card, (sg₂ S).1] at h5
    have h6 := congrArg Prod.fst h5
    have h6 : (x l).1 = (SevenLastManyRoot.pt b c₃ (Y - s₃)).1 := h6
    have h7 := offs_pt (u := c₃) (v := Y - s₃) S
    rw [← h6, h, offs_pt S] at h7
    linarith

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_abs {Y : ℝ} {j : Fin 8} {S : GridView 2} (hl : Leads x b l) (hV : Shows partHue x j v S) (hX : InService 8 (palette partHue) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 8 (palette partHue) b Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette partHue) b Y q).2 - Y = -(Real.sin (ang 8 (palette partHue).card b q.1.1 (rk (palette partHue) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette partHue).card b q.1.1 (rk (palette partHue) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette partHue).card b q.1.1 (rk (palette partHue) q.2)))
    nlinarith

/-- **The left leader at the height `-2/5`, follower `1` at its target `-5/2` and follower `2` at `0`**: not sound. -/
theorem blind_late (hc : Cells x (Equiv.refl _)) (h : (x 0).2 = -(2 / 5)) (h1 : (x 1).2 = -(5 / 2)) (h2 : (x 2).2 = 0) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {S : GridView 2} (hV : Shows partHue x j v S) : ¬ Sound 8 (palette partHue) S := by
  have hl := sideL.leads hc
  have i1 : In (Equiv.refl (Fin 8)) (-(7 / 2)) 1 := sideL.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) (-(7 / 2)) 2 := sideL.mem.2 (.inr (.inl rfl))
  have m1 := shown five8 hc hV i1.1 (by rcases hj with rfl | rfl <;> decide)
  have m2 := shown five8 hc hV i2.1 (by rcases hj with rfl | rfl <;> decide)
  have e1 : rk (palette partHue) (partHue 1) = 2 := by rw [show partHue 1 = 1 by decide, partHue_rk1]
  have e2 : rk (palette partHue) (partHue 2) = 1 := by rw [show partHue 2 = 0 by decide, partHue_rk0]
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_abs hl hV hX)
    rw [h] at h3
    rcases hX.2.1 _ m2 (foll_of five8 hc i2.1) with (h4 | h4) | ⟨-, -, -, ⟨-, h4⟩, -⟩
    · have h4 : (x 2).2 - v = Y := h4; rw [h2] at h4; linarith [h3.1, h3.2]
    · have h4 : (x 2).2 - v = row Y (rk (palette partHue) (partHue 2)) := h4
      rw [e2, r1, h2] at h4; linarith [h3.1, h3.2]
    · have h4 : (x 2).2 - v < Y := h4
      rw [h2] at h4; linarith [h3.1, h3.2]
  · have h3 : |(x 1).2 - v - row Y (rk (palette partHue) (partHue 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc i1.1)).1
    have h4 : |(x 2).2 - v - row Y (rk (palette partHue) (partHue 2))| ≤ 1 / 4 := (hX.1 _ m2 (foll_of five8 hc i2.1)).1
    rw [e1, r2, h1, abs_le] at h3
    rw [e2, r1, h2, abs_le] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]

/-! ## 3. The states of the run -/

/-- **The stages of one half**: the leader at the distance `u` inside and at the height `v`, its target at `u'`, `v'`; `h` and `h'` are the height and the target of the nearest follower.  The two other followers rest at `0`. -/
inductive Stage : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | idle : Stage c₁ (1 / 2) c₁ (1 / 2) 0 0
  | dive : Stage c₁ (1 / 2) c₁ (-(2 / 5)) 0 0
  | sign : Stage c₁ (-s₁) c₁ (-(2 / 5)) 0 0
  | call : Stage c₁ (-s₁) c₁ (-(2 / 5)) 0 (-(5 / 2))
  | low : Stage c₁ (-(2 / 5)) c₁ (-(2 / 5)) 0 (-(5 / 2))
  | deep : Stage c₁ (-(2 / 5)) c₁ (-(2 / 5)) (-(5 / 4)) (-(5 / 2))
  | out : Stage c₁ (-(2 / 5)) 0 (-(2 / 5)) (-(5 / 4)) (-(5 / 2))
  | home : Stage 0 (-(2 / 5)) 0 (-(2 / 5)) (-(5 / 4)) (-(5 / 2))

variable {u u' v' h h' p w p' w' k k' : ℝ}

theorem Stage.range (H : Stage u v u' v' h h') : (0 ≤ u ∧ u < 1 / 3) ∧ (0 ≤ u' ∧ u' < 1 / 3) ∧ h' ≤ h := by
  obtain ⟨-, c0, c1⟩ := nums
  cases H <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Inside, the place or the target is one of the blind points; or it is the last stage. -/
theorem Stage.kind (H : Stage u v u' v' h h') : (u = c₁ ∧ ((v = 1 / 2 ∨ v = -(2 / 5)) ∨ u' = c₁ ∧ v' = -(2 / 5))) ∨
    (u = 0 ∧ v = -(2 / 5) ∧ u' = 0 ∧ v' = -(2 / 5) ∧ h = -(5 / 4) ∧ h' = -(5 / 2)) := by
  cases H
  · exact .inl ⟨rfl, .inl (.inl rfl)⟩
  · exact .inl ⟨rfl, .inl (.inl rfl)⟩
  · exact .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · exact .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · exact .inl ⟨rfl, .inl (.inr rfl)⟩
  · exact .inl ⟨rfl, .inl (.inr rfl)⟩
  · exact .inl ⟨rfl, .inl (.inr rfl)⟩
  · exact .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The numbers that `SevenLooseHalves.Fit` asks for; `τ` is the slope of the ray of the nearest follower. -/
theorem Stage.nums {τ a : ℝ} (H : Stage u v u' v' h h') (t0 : 0 ≤ τ) (t1 : c₁ * τ ≤ s₁) (a0 : 0 < a) (a1 : a ≤ c₁) :
    (v' ≤ v ∧ v' + u' * τ ≤ v + u * τ ∧ (u' < u → v' = v ∧ h + 3 / 4 < v)) ∧ (u < a → ¬ h + 5 / 2 ≤ v + 1 / 3) ∧ v ≤ 1 / 2 ∧
      (h' < h → h ≤ 0 ∧ v ≤ 0 ∧ v + u * τ ≤ 0 ∧ (u < a → v' = v ∧ v + u * τ < 0 ∧ u' < a ∧ h + 3 / 4 < v)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := SevenLastHomeOld.nums
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ c₁) t0
  cases H <;> refine ⟨⟨by linarith, by linarith, fun h1 => ⟨by linarith, by linarith⟩⟩, fun h1 h2 => by linarith, by linarith,
    fun h1 => ⟨by linarith, by linarith, by linarith, fun h2 => ⟨by linarith, by linarith, by linarith, by linarith⟩⟩⟩

/-- **The states up to the last step**: each half is in one of its stages. -/
def Now (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop :=
  ∃ u v u' v' h h' p w p' w' k k', q = (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h 0 0 0 0 k, st (SevenLastManyRoot.pt (-(7 / 2)) u' v') (SevenLastManyRoot.pt (7 / 2) p' w') h' 0 0 0 0 k') ∧
    Stage u v u' v' h h' ∧ Stage p w p' w' k k'

theorem Now.mk (H : Stage u v u' v' h h') (K : Stage p w p' w' k k') :
    Now (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h 0 0 0 0 k, st (SevenLastManyRoot.pt (-(7 / 2)) u' v') (SevenLastManyRoot.pt (7 / 2) p' w') h' 0 0 0 0 k') := ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, H, K⟩

theorem cells_in {h₁ h₂ h₃ h₄ h₅ h₆ : ℝ} (hu : 0 ≤ u ∧ u < 1 / 3) (hp : 0 ≤ p ∧ p < 1 / 3) : Cells (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆) (Equiv.refl _) :=
  cells_st ⟨endL ⟨by linarith [hu.1], hu.2⟩, endR ⟨by linarith [hp.1], hp.2⟩⟩

/-- **The places of the last step**: both leaders on their base columns at `-2/5`, followers `1` and `6` at `-5/4`, the four others at `0`. -/
abbrev late : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) 0 (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) 0 (-(2 / 5))) (-(5 / 4)) 0 0 0 0 (-(5 / 4))
/-- **The targets before the last step**: `-5/2` for the followers `1` and `6`; all others rest. -/
abbrev aims : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) 0 (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) 0 (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2))

theorem late_cells : Cells late (Equiv.refl _) := cells_in ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩

theorem near_in {h₁ h₂ h₃ h₄ h₅ h₆ : ℝ} (hu : 0 ≤ u ∧ u < 1 / 3) (hp : 0 ≤ p ∧ p < 1 / 3) :
    ∀ β j, Leads (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆) β j → Near (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆ j).1 β := fun β j hl => by
  rcases lead_or (cells_in hu hp) hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [near_R hp, near_L hu]

theorem team_in {h₁ h₂ h₃ h₄ h₅ h₆ : ℝ} (hu : 0 ≤ u ∧ u < 1 / 3) (hp : 0 ≤ p ∧ p < 1 / 3) : Team (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆) partHue (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, partHue_two, partHue_twice⟩
  rcases cells_in (v := v) (w := w) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) hu hp j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, near_in hu hp _ j ⟨hb, hw⟩⟩
  · exact .inr h

/-! ### One half keeps its order -/

/-- **Only the nearest follower of a half is ever called, and its stages `Fit`.** -/
theorem half_fit {x y : Fin 8 → ℝ × ℝ} (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (tm : Team x partHue (Equiv.refl _)) (lx : x l = SevenLastManyRoot.pt b u v) (ly : y l = SevenLastManyRoot.pt b u' v')
    (e1 : (x f₁).2 = h) (e1' : (y f₁).2 = h') (e2 : (x f₂).2 = 0) (e3 : (x f₃).2 = 0) (q2 : y f₂ = x f₂) (q3 : y f₃ = x f₃) (H : Stage u v u' v' h h') :
    ∃ ν a, Nearest x partHue b ν a ∧ SevenLooseHalves.Fit (halfOf x b) (folls x) (below partHue) (fun g => (x g).2) ν (sigD partHue x b ν / inA partHue x b ν) a
      (-offs b (x l).1) (x l).2 (-offs b (y l).1) (y l).2 (y ν).2 ∧ ∀ g ∈ halfOf x b, g ≠ ν → y g = x g := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := SevenLastHomeOld.nums
  obtain ⟨-, -, ⟨-, -, m8, -⟩, -⟩ := more
  have hl := S.leads hc
  have i1 : In (Equiv.refl (Fin 8)) b f₁ := S.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have of : ∀ {g}, g ∈ halfOf x b → g = f₁ ∨ g = f₂ ∨ g = f₃ := fun hg => S.mem.1 (in_of S hc hl (tm.lead_near hl) (mem_half.1 hg).1 (mem_half.1 hg).2)
  have m1 : f₁ ∈ halfOf x b := mem_half.2 (at_f hc i1)
  have m2 : f₂ ∈ halfOf x b := mem_half.2 (at_f hc i2)
  obtain ⟨ν, a, V, -⟩ := nearest_ex tm hc (by norm_num) odd8 S.base
  obtain rfl : ν = f₁ := by
    by_contra ne
    have h1 := V.min f₁ m1 (Ne.symm ne)
    unfold SevenSeenService.far at h1
    obtain ⟨d1, d2, d3⟩ := dists S
    have i3 : In (Equiv.refl (Fin 8)) b f₃ := S.mem.2 (.inr (.inr rfl))
    rcases of V.mem with h2 | rfl | rfl
    · exact ne h2
    · rw [at_col five8 hc i1.1, at_col five8 hc i2.1, d1, d2] at h1; norm_num at h1
    · rw [at_col five8 hc i1.1, at_col five8 hc i3.1, d1, d3] at h1; norm_num at h1
  have a1 : a ≤ c₁ ∧ c₁ * (sigD partHue x b ν / inA partHue x b ν) ≤ s₁ := by
    obtain ⟨o1, -, -, o4⟩ := V.own 2 0 (by norm_num) (by rw [partHue_card])
    rw [partHue_card, at_col five8 hc i1.1, (sg₁ S).2, offs_pt S, neg_neg] at o1 o4
    refine ⟨o1, ?_⟩
    rcases o4 with o4 | o4
    · rw [(partHue_side S).1, partHue_rk1] at o4; exact absurd o4 (lt_irrefl _)
    · have o4 : (0 : ℝ) - s₁ + c₁ * (sigD partHue x b ν / inA partHue x b ν) ≤ 0 := o4
      linarith
  have a0 : 0 < a := by
    have o := V.oth f₂ m2 S.ne.1.1.symm 2 0 (by norm_num) (by rw [partHue_card])
    rw [partHue_card, at_col five8 hc i2.1, (sg₂ S).2, offs_pt S, neg_neg] at o
    linarith
  obtain ⟨⟨n1, n2, -⟩, -⟩ := sig_num tm odd8 S.base S.sign.1 m1
  have t0 := (div_pos n2 n1).le
  obtain ⟨⟨N1, N2, N3⟩, N4, N5, N6⟩ := H.nums t0 a1.2 a0 a1.1
  have bl : below partHue ν = 5 / 2 := by unfold below; rw [(partHue_side S).1, partHue_rk1]; norm_num
  have un : ∀ {z : ℝ}, h + 3 / 4 < z → Under (folls x) (fun g => (x g).2) z := fun hz => ⟨ν, mem_folls.2 ((fol_iff five8 hc).1 i1.1), by simp only [e1]; exact hz⟩
  have oth : ∀ g ∈ halfOf x b, g ≠ ν → (x g).2 = 0 ∧ y g = x g := fun g hg hne => by
    rcases of hg with h2 | rfl | rfl
    exacts [absurd h2 hne, ⟨e2, q2⟩, ⟨e3, q3⟩]
  have ev : (SevenLastManyRoot.pt b u v).2 = v := rfl
  have ev' : (SevenLastManyRoot.pt b u' v').2 = v' := rfl
  refine ⟨ν, a, V, ?_, fun g hg hne => (oth g hg hne).2⟩
  rw [lx, ly, offs_pt S, offs_pt S, neg_neg, neg_neg, ev, ev', e1']
  refine ⟨.inr ⟨N1, N2, fun h1 => ⟨(N3 h1).1, un (N3 h1).2⟩⟩, fun h1 h2 => ?_, fun g hg hne h1 => ?_, fun h1 => .inr ⟨0, fun g hg hne => .inl (oth g hg hne).1, ?_, ?_, .inr ⟨?_, fun h2 => ?_⟩⟩⟩
  · simp only [e1, bl] at h2; exact absurd h2 (N4 h1)
  · simp only [(oth g hg hne).1] at h1; linarith
  all_goals simp only [e1] at h1
  · simp only [e1]; exact (N6 h1).1
  · exact (N6 h1).2.1
  · exact (N6 h1).2.2.1
  · obtain ⟨z1, z2, z3, z4⟩ := (N6 h1).2.2.2 h2
    exact ⟨z1, z2, z3, un z4⟩

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 partHue_twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_clean {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 2), Shows partHue z 0 0 S → ¬ Sound 8 (palette partHue) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) partHue := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨partHue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- One robot at its target, the others at their places. -/
theorem mix_one {x y : Fin 8 → ℝ × ℝ} (k i : Fin 8) : partWay (x i) (y i) (if i = k then 1 else 0) = Function.update x k (y k) i := by
  by_cases h : i = k
  · subst h; rw [ite_eq_left rfl, Function.update_self, part_one]
  · rw [ite_eq_right h, Function.update_of_ne h, part_zero]

theorem one_unit (k i : Fin 8) : (0 : ℝ) ≤ (if i = k then 1 else 0) ∧ (if i = k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num

/-- **No state of the run is over.** -/
theorem now_open (H : Now (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨u, v, u', v', h, h', p, w, p', w', k, k', e, HL, HR⟩ := H
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  dsimp only at ex ey
  obtain ⟨ru, ru', -⟩ := HL.range
  obtain ⟨rp, rp', -⟩ := HR.range
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by rw [ex]; exact cells_in ru rp
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 = -u := by rw [ex]; exact offs_pt sideL
  have o7 : offs (7 / 2) (plc r 1 0 t 7).1 = -p := by rw [ex]; exact offs_pt sideR
  have l0 := sideL.leads hc
  have l7 := sideR.leads hc
  rintro (hC | hS | hH)
  · rcases HL.kind with ⟨rfl, hv | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _) (fun S hV => blind_in sideL (cells_in ru rp) rfl hv rfl (.inl rfl) hV) hC
    · refine not_clean ex ey (fun i => if i = 0 then 1 else 0) (one_unit 0) (mix_one 0) (fun S hV => ?_) hC
      rw [st_ends.1, (upd _ 0).1.1] at hV
      exact blind_in sideL (cells_in ru' rp) rfl (.inr rfl) rfl (.inl rfl) hV
    · rcases HR.kind with ⟨rfl, hv | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _) (fun S hV => blind_in sideR (cells_in ru rp) rfl hv rfl (.inl rfl) hV) hC
      · refine not_clean ex ey (fun i => if i = 7 then 1 else 0) (one_unit 7) (mix_one 7) (fun S hV => ?_) hC
        rw [st_ends.2, (upd _ 0).1.2] at hV
        exact blind_in sideR (cells_in ru rp') rfl (.inr rfl) rfl (.inl rfl) hV
      · refine not_clean ex ey (fun i => if i = 1 then 1 else 0) (one_unit 1) (mix_one 1) (fun S hV => ?_) hC
        rw [st_foll.1.1, (upd (0, 0) _).2.1.1] at hV
        exact blind_late (cells_in ru rp) rfl rfl rfl (.inl rfl) hV
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith [ru.1]
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    have g0 : 0 ≤ offs (-(7 / 2)) (plc r 1 0 t 0).1 := (hA.2.1 _ _ l0).1.1
    have g7 : 0 ≤ offs (7 / 2) (plc r 1 0 t 7).1 := (hA.2.1 _ _ l7).1.1
    obtain rfl : u = 0 := by linarith [ru.1]
    obtain rfl : p = 0 := by linarith [rp.1]
    obtain ⟨β, j, hl, hne⟩ := hA.2.2
    rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne
    · exact hne (by rw [st_ends.2, pt_R, sub_zero])
    · exact hne (by rw [st_ends.1, pt_L, add_zero])

/-- With both leaders on their base columns, the state is the last one. -/
theorem now_home {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (H : Now q) :
    ((q.1 0).1 = -(7 / 2) → q.1 0 = SevenLastManyRoot.pt (-(7 / 2)) 0 (-(2 / 5)) ∧ q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.1 7 = SevenLastManyRoot.pt (7 / 2) 0 (-(2 / 5)) ∧ q.2 7 = q.1 7) ∧
      ((q.1 0).1 = -(7 / 2) → (q.1 7).1 = 7 / 2 → q = (late, aims)) := by
  obtain ⟨-, c0, -⟩ := nums
  obtain ⟨u, v, u', v', h, h', p, w, p', w', k, k', rfl, HL, HR⟩ := H
  have zu : (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h 0 0 0 0 k 0).1 = -(7 / 2) → u = 0 := fun h1 => by rw [st_ends.1, pt_L] at h1; simp only at h1; linarith
  have zp : (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h 0 0 0 0 k 7).1 = 7 / 2 → p = 0 := fun h1 => by rw [st_ends.2, pt_R] at h1; simp only at h1; linarith
  dsimp only
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · rcases HL.kind with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · linarith [zu h1]
    · exact ⟨st_ends.1, st_ends.1.trans st_ends.1.symm⟩
  · rcases HR.kind with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · linarith [zp h1]
    · exact ⟨st_ends.2, st_ends.2.trans st_ends.2.symm⟩
  · rcases HL.kind with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · linarith [zu h1]
    rcases HR.kind with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · linarith [zp h2]
    · rfl

/-- **There is no last step in these states.** -/
theorem no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (H : Now (plc r 1 0 t, tgt r 1 0 t))
    (H' : Now (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by
    obtain ⟨u, v, u', v', h, h', p, w, p', w', k, k', e, HL, HR⟩ := H
    rw [show plc r 1 0 t = _ from congrArg Prod.fst e]; exact cells_in HL.range.1 HR.range.1
  obtain ⟨-, -, n3⟩ := now_home H
  obtain ⟨m1, m2, m3⟩ := now_home H'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, -⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    have h7 : (plc r 1 0 t 7).1 = 7 / 2 := hall _ _ (sideR.leads hc)
    have e1 : tgt r 1 0 t = aims := congrArg Prod.snd (n3 h0 h7)
    have e2 : tgt r 1 0 (t + 1) = aims := congrArg Prod.snd (m3 (by simp only; rw [a1]; exact h0) (by simp only; rw [a1]; exact h7))
    exact hne (by rw [e2, ← e1]; exact a2)
  · obtain ⟨a1, -⟩ := hr p hl
    simp only [a1] at m1 m2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (m2 hb).2
    · exact hne (m1 hb).2

/-- **No leader is outside, and the order is kept**, in every state of the run. -/
theorem now_order (H : Now (plc r 1 0 t, tgt r 1 0 t)) : Indoors r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ LooseOrder r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨u, v, u', v', h, h', p, w, p', w', k, k', e, HL, HR⟩ := H
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  dsimp only at ex ey
  obtain ⟨ru, ru', rh⟩ := HL.range
  obtain ⟨rp, rp', rk⟩ := HR.range
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 ∧ offs (-(7 / 2)) (tgt r 1 0 t 0).1 ≤ 0 := by
    rw [ex, ey]; exact ⟨(offs_pt sideL).trans_le (by linarith), (offs_pt sideL).trans_le (by linarith)⟩
  have o7 : offs (7 / 2) (plc r 1 0 t 7).1 ≤ 0 ∧ offs (7 / 2) (tgt r 1 0 t 7).1 ≤ 0 := by
    rw [ex, ey]; exact ⟨(offs_pt sideR).trans_le (by linarith), (offs_pt sideR).trans_le (by linarith)⟩
  have hc := cells_in (v := v) (w := w) (h₁ := h) (h₂ := 0) (h₃ := 0) (h₄ := 0) (h₅ := 0) (h₆ := k) ru rp
  have tm := team_in (v := v) (w := w) (h₁ := h) (h₂ := 0) (h₃ := 0) (h₄ := 0) (h₅ := 0) (h₆ := k) ru rp
  refine ⟨⟨o0, o7⟩, ⟨fun g hg => ?_, .inl ⟨o0.1, fun h1 => absurd h1 (not_lt.2 o0.2)⟩, .inl ⟨o7.1, fun h1 => absurd h1 (not_lt.2 o7.2)⟩⟩, ?_, ?_⟩
  · have g0 : (g : Fin 8) ≠ 0 ∧ (g : Fin 8) ≠ 7 := by rw [ex] at hg; exact fol8.1 ((fol_iff five8 hc).2 hg)
    rw [ex, ey]
    have key : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → (st (SevenLastManyRoot.pt (-(7 / 2)) u' v') (SevenLastManyRoot.pt (7 / 2) p' w') h' 0 0 0 0 k' j).2 ≤ (st (SevenLastManyRoot.pt (-(7 / 2)) u v) (SevenLastManyRoot.pt (7 / 2) p w) h 0 0 0 0 k j).2 := fun j hj => by
      rcases six8 hj with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rh, le_refl (0 : ℝ), le_refl (0 : ℝ), le_refl (0 : ℝ), le_refl (0 : ℝ), rk]
    exact key g g0
  · obtain ⟨ν, a, V, F, R⟩ := half_fit (y := st (SevenLastManyRoot.pt (-(7 / 2)) u' v') (SevenLastManyRoot.pt (7 / 2) p' w') h' 0 0 0 0 k') sideL hc tm rfl rfl rfl rfl rfl rfl (st_foll.1.2.1.trans st_foll.1.2.1.symm) (st_foll.1.2.2.trans st_foll.1.2.2.symm) HL
    refine ⟨ν, a, by rw [ex]; exact V, .inl ⟨?_, by rw [ex, ey]; exact R⟩⟩
    unfold FitAt; rw [ex, ey]; exact F
  · obtain ⟨ν, a, V, F, R⟩ := half_fit (y := st (SevenLastManyRoot.pt (-(7 / 2)) u' v') (SevenLastManyRoot.pt (7 / 2) p' w') h' 0 0 0 0 k') sideR hc tm rfl rfl rfl rfl rfl rfl (st_foll.2.2.1.trans st_foll.2.2.1.symm) (st_foll.2.1.trans st_foll.2.1.symm) HR
    refine ⟨ν, a, by rw [ex]; exact V, .inl ⟨?_, by rw [ex, ey]; exact R⟩⟩
    unfold FitAt; rw [ex, ey]; exact F

end run

/-! ## 4. The looks of the run -/

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Dest (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) partHue i Q → GridStep 1 8 (palette partHue) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- There is a unique destination, in the cell of the robot. -/
theorem dest_ex (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Dest x i d ∧ FCol 8 (i : ℕ) d.1 ∧ Turn partHue x i 1 d := by
  have hQ : Sight (lower (x i).2 x) partHue i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, partHue j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol 8 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **A leader whose view is not sound breaks**, while the left leader is strictly inside: down if all followers are at `0`, level outwards if one is more than `3/4` below. -/
theorem look_break (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (inside : offs (-(7 / 2)) (x 0).1 < 0)
    (on : offs b (x l).1 ≤ 0) (blind : ∀ (v : ℝ) (W : GridView 2), Shows partHue x l v W → ¬ Sound 8 (palette partHue) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < (x l).2 ∧ (x l).2 ≤ 3 / 4 → Dest x l ((x l).1, -6)) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 + 3 / 4 < (x l).2) → Dest x l (SevenLastManyRoot.pt b (-(1 / 2)) (x l).2)) := by
  have hl := S.leads hc
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette partHue).card : ℕ) : ℝ) = 2 := by rw [partHue_card]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) partHue l Q → GridStep 1 8 (palette partHue) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - (x l).2) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - (x l).2) ∧ BreakAt 1 8 (palette partHue).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd (((homeAt_iff hv).1 h).2.1 _ _ (sideL.leads hc)).1.1 (not_le.2 inside)
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      linarith
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k))
    have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact near b' j ⟨hb', hw⟩
    rw [hT] at hq hw
    refine ⟨w, ?_, fun j hj => ?_, hB⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      exact ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩)), hqw.symm⟩
    · exact hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five8 hc hj)
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · refine Prod.ext rfl ?_
      show w - 2 * 2 - 2 + (x l).2 = -6
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    unfold BreakAt at hB
    rw [κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

/-- The start: all robots idle, both leaders strictly inside, `1/2` above the followers. -/
abbrev first : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (1 / 2)) (SevenLastManyRoot.pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0
/-- Each leader is on the signal point of the nearest follower of its half for the true colour; all followers at `0`. -/
abbrev ready : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-s₁)) (SevenLastManyRoot.pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0
/-- Followers `1` and `6` are on their way, and the leaders are inside, at `-2/5`. -/
abbrev deep : Fin 8 → ℝ × ℝ := st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) (-(5 / 4)) 0 0 0 0 (-(5 / 4))

theorem rc : 0 ≤ c₁ ∧ c₁ < 1 / 3 := by obtain ⟨-, c0, c1⟩ := nums; exact ⟨by linarith, c1⟩
theorem r0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 3 := by norm_num

theorem first_cells : Cells first (Equiv.refl _) := cells_in rc rc
theorem ready_cells : Cells ready (Equiv.refl _) := cells_in rc rc

/-- **Each leader breaks at the start**: it goes down. -/
theorem look_start (S : Side b l f₁ f₂ f₃) : Dest first l (SevenLastManyRoot.pt b c₁ (-6)) := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc := first_cells
  have hx : first l = SevenLastManyRoot.pt b c₁ (1 / 2) ∧ (first f₂).2 = 0 := by rcases S with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have h := (look_break S hc (near_in rc rc) (by show offs _ (SevenLastManyRoot.pt (-(7 / 2)) _ _).1 < 0; rw [offs_pt sideL]; linarith) (by rw [hx.1, offs_pt S]; linarith) fun v W hV => blind_in S hc hx.1 (.inl rfl) hx.2 S.ne.2 hV).1 (fun j hj => ?_)
    (by rw [hx.1]; show (-1 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 3 / 4; norm_num)
  · rw [hx.1] at h; exact h
  · rcases six8 (fol8.1 hj) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`ready` gives the places of a service** under `0`, for the true colours. -/
theorem ready_post : Post (Equiv.refl _) partHue partHue 0 ready := by
  have T : Post (Equiv.refl _) SevenLastManyRoot.hue partHue 0 ready :=
    post_mk ready_cells ⟨1, 2, by decide, by decide, by decide⟩ (served_1 sideL (by decide) rfl rfl rfl rfl) (served_1 sideR (by decide) rfl rfl rfl rfl)
  have e : palette SevenLastManyRoot.hue = palette partHue := by rw [partHue_pal, SevenLastManyRoot.pal]
  obtain ⟨a1, a2, a3, a4⟩ := T
  rw [e] at a2 a4
  exact ⟨a1, a2, a3, a4⟩

/-- **The nearest follower of each half obeys**: it goes to its true row `-5/2`. -/
theorem look_called (S : Side b l f₁ f₂ f₃) : Dest ready f₁ ((ready f₁).1, -(5 / 2)) := fun Q s hQ hG => by
  have hc := ready_cells
  have T := ready_post
  have hx : ready l = SevenLastManyRoot.pt b c₁ (-s₁) ∧ (ready f₁).2 = 0 := by rcases S with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have H : SevenPoor.Called (Equiv.refl _) partHue ready b f₁ 0 2 := by
    refine ⟨S.base, S.mem.2 (.inl rfl), by norm_num, by rw [partHue_card], ⟨l, S.leads hc, ?_⟩, fun g _ hb => ?_⟩
    · rw [partHue_card, (sg₁ S).2, zero_sub]; exact hx.1
    · obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead _ S.base
      exact h5 g hb
  rw [called_step five8 odd8 hc H (by rw [r2, hx.2]; norm_num) (by rw [hx.2]) hQ (T.gate five8 odd8 (fun _ _ => rfl) hQ) hG, r2, hx.2]
  exact Prod.ext rfl (by show (0 : ℝ) - 5 / 2 - 0 + 0 = _; norm_num)

/-- **Each leader goes level outwards**, while the nearest followers are on their way. -/
theorem look_out (S : Side b l f₁ f₂ f₃) : Dest deep l (SevenLastManyRoot.pt b (-(1 / 2)) (-(2 / 5))) := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc : Cells deep (Equiv.refl _) := cells_in rc rc
  have hx : deep l = SevenLastManyRoot.pt b c₁ (-(2 / 5)) ∧ (deep f₂).2 = 0 := by rcases S with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have h := (look_break S hc (near_in rc rc) (by show offs _ (SevenLastManyRoot.pt (-(7 / 2)) _ _).1 < 0; rw [offs_pt sideL]; linarith) (by rw [hx.1, offs_pt S]; linarith) fun v W hV => blind_in S hc hx.1 (.inr rfl) hx.2 S.ne.2 hV).2
    ⟨1, fol8.2 (by decide), by rw [hx.1]; show (-(5 / 4) : ℝ) + 3 / 4 < -(2 / 5); norm_num⟩
  rw [hx.1] at h; exact h

/-! ## 5. The state of the last step -/

theorem late_team : Team late partHue (Equiv.refl _) := team_in r0 r0
theorem late_near : ∀ b j, Leads late b j → Near (late j).1 b := near_in r0 r0
theorem late_foll {j : Fin 8} (h : Foll 8 (late j).1) : j ≠ 0 ∧ j ≠ 7 := fol8.1 fun hb => late_team.not_foll ((Settle.lead_iff five8 late_cells).2 ⟨hb, rfl⟩) h
theorem late_inner {j : Fin 8} : Inner 8 (late j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 late_cells).symm.trans fol8

theorem late_home {β : ℝ} {p : Fin 8} (hp : Leads late β p) : (late p).1 = β ∧ aims p = late p := by
  rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by show (SevenLastManyRoot.pt (7 / 2) _ _).1 = _; rw [pt_R, sub_zero], st_ends.2.trans st_ends.2.symm⟩
  · exact ⟨by show (SevenLastManyRoot.pt (-(7 / 2)) _ _).1 = _; rw [pt_L, add_zero], st_ends.1.trans st_ends.1.symm⟩

/-- **The followers at the last step**, under the height `3/2`: `1` and `6` are `1/4` below their rows and their targets `3/2` below; the others have colour `0` and rest on their rows. -/
theorem late_gaps {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : ((j = 1 ∨ j = 6) ∧ partHue j = 1 ∧ gap partHue late (3 / 2) j = -(1 / 4) ∧ (aims j).2 - rowOf partHue (3 / 2) j = -(3 / 2)) ∨
    ((j ≠ 1 ∧ j ≠ 6) ∧ partHue j = 0 ∧ gap partHue late (3 / 2) j = 0 ∧ (aims j).2 - rowOf partHue (3 / 2) j = 0) := by
  rcases partHue_foll hj with ⟨h, hc⟩ | ⟨h, hc⟩
  · have e := (partHue_row (3 / 2) j).2 hc
    have e1 : (late j).2 = -(5 / 4) ∧ (aims j).2 = -(5 / 2) := by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
    refine .inl ⟨h, hc, ?_, ?_⟩
    · unfold gap; rw [e, e1.1]; norm_num
    · rw [e, e1.2]; norm_num
  · have e := (partHue_row (3 / 2) j).1 hc
    have e1 : (late j).2 = 0 ∧ (aims j).2 = 0 := by
      rcases four8 hj h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    refine .inr ⟨h, hc, ?_, ?_⟩
    · unfold gap; rw [e, e1.1]; norm_num
    · rw [e, e1.2]; norm_num

/-- The colours that the left leader sees if it takes colour `1` for its own. -/
def seen : Fin 8 → Fin 2 := ![1, 1, 0, 0, 0, 0, 1, 1]

theorem seen_foll : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → seen j = partHue j := by decide
theorem seen_lead : seen 0 = 1 ∧ seen 7 = 1 := by decide
theorem seen_at : ∀ j : Fin 8, (if j = 0 then (1 : Fin 2) else partHue j) = seen j := by decide

/-- **The height `3/2` is read at the last step** in the final phase: the followers `1` and `6` each call the leader of their half, which is above its row. -/
theorem late_final : InFinal 8 (palette partHue) (seenBy partHue late 0 1) (3 / 2) := by
  have hB : ∀ q ∈ seenBy partHue late 0 1, ∃ j, q = (late j, seen j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, Prod.ext rfl (seen_at j)⟩
  have hA : ∀ j, (late j, seen j) ∈ seenBy partHue late 0 1 := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext rfl (seen_at j)⟩
  have ho : ∀ {j}, j ≠ 0 ∧ j ≠ 7 → off (palette partHue) (3 / 2) (late j, seen j) = gap partHue late (3 / 2) j := fun hj => by rw [seen_foll hj]; rfl
  have fo : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → Foll 8 (late j).1 := fun hj => foll_of five8 late_cells (fol8.2 hj)
  have n1 : ∀ {b l f₁ f₂ f₃}, Side b l f₁ f₂ f₃ → (f₁ ≠ 0 ∧ f₁ ≠ 7) ∧ (f₁ = 1 ∨ f₁ = 6) ∧ seen l = 1 ∧ seen f₁ = 1 ∧ late l = SevenLastManyRoot.pt b 0 (-(2 / 5)) := fun S => by
    rcases S with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide, rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide, rfl⟩
  have g1 : ∀ {j}, j = 1 ∨ j = 6 → gap partHue late (3 / 2) j = -(1 / 4) := fun {j} hj => by
    rcases late_gaps (j := j) (by rcases hj with rfl | rfl <;> decide) with h | h
    · exact h.2.2.1
    · exact absurd hj (not_or.2 h.1)
  have call : ∀ {b l f₁ f₂ f₃}, Side b l f₁ f₂ f₃ → Calls 8 (palette partHue) (seenBy partHue late 0 1) (3 / 2) (late f₁, seen f₁) b := fun {b l f₁ f₂ f₃} S => by
    obtain ⟨a1, a2, -, a4, -⟩ := n1 S
    refine ⟨S.base, fun q hq hf hcol => ?_, .inl ⟨by rw [ho a1, g1 a2]; norm_num, (at_f late_cells (S.mem.2 (.inl rfl))).2⟩⟩
    obtain ⟨j, rfl⟩ := hB q hq
    have hcol : seen j = seen f₁ := hcol
    have hj := late_foll hf
    rw [a4, seen_foll hj] at hcol
    have h6 : j = 1 ∨ j = 6 := by
      rcases partHue_foll hj with h | h
      · exact h.1
      · rw [h.2] at hcol; exact absurd hcol (by decide)
    have x1 : (late 1).1 = -(5 / 2) := rfl
    have x6 : (late 6).1 = 5 / 2 := rfl
    rcases S with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rcases h6 with rfl | rfl <;> simp only [x1, x6] <;> norm_num
  have lead : ∀ {b j}, Base 8 b → Wide (late j).1 b → ∃ f₁ f₂ f₃, Side b j f₁ f₂ f₃ := fun hb hw => by
    rcases lead_or late_cells ⟨hb, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨_, _, _, sideR⟩, ⟨_, _, _, sideL⟩]
  refine ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩
  · obtain ⟨j, rfl⟩ := hB q hq
    have hj := late_foll hf
    rw [ho hj]
    rcases late_gaps hj with ⟨h1, hc, h, -⟩ | h
    · refine ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨fun q' hq' hf' hne => ?_, ?_, fun b hb l hl hw => ?_⟩⟩
      · obtain ⟨k, rfl⟩ := hB q' hq'
        have hk := late_foll hf'
        rw [ho hk] at hne
        rcases late_gaps hk with h' | h'
        · show seen k = seen j
          rw [seen_foll hk, seen_foll hj, h'.2.1, hc]
        · exact absurd h'.2.2.1 hne
      · rcases h1 with rfl | rfl
        · exact ⟨_, _, hA 0, (sideL.leads late_cells).2, by decide, call sideL⟩
        · exact ⟨_, _, hA 7, (sideR.leads late_cells).2, by decide, call sideR⟩
      · obtain ⟨k, rfl⟩ := hB l hl
        obtain ⟨f₁, f₂, f₃, S⟩ := lead hb hw
        have k1 : seen k = 1 := (n1 S).2.2.1
        have j1 : seen j = 1 := (seen_foll hj).trans hc
        exact ⟨fun h' => by rw [ho hj, h] at h'; norm_num at h', fun h' => absurd h' (by show ¬ seen k < seen j; rw [k1, j1]; decide),
          fun h' => absurd h' (by show ¬ seen j < seen k; rw [k1, j1]; decide)⟩
    · rw [h.2.2.1, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
  · obtain ⟨k, rfl⟩ := hB l hl
    obtain ⟨f₁, f₂, f₃, S⟩ := lead hb hw
    obtain ⟨a1, a2, a3, a4, a5⟩ := n1 S
    refine .inr (.inr (.inl ⟨(late_home ⟨hb, hw⟩).1, ?_, ?_, _, hA f₁, fo a1, by show seen f₁ = seen k; rw [a3, a4], call S, by rw [ho a1, g1 a2, abs_neg, abs_of_pos (by norm_num)]⟩))
    · show row (3 / 2) (rk (palette partHue) (seen k)) ≤ (late k).2
      rw [a3, a5, partHue_rk1, r2]; show (3 / 2 : ℝ) - 5 / 2 ≤ -(2 / 5); norm_num
    · show (late k).2 ≤ 3 / 2
      rw [a5]; show (-(2 / 5) : ℝ) ≤ 3 / 2; norm_num

theorem late_in (b : ℝ) (j : Fin 8) (hj : Leads late b j) : ¬ Outside b (late j).1 := by
  rw [(late_home hj).1]; unfold Outside; rw [ite_eq_right (ne_zero five8 odd8 hj.1), sub_self, mul_zero]; exact lt_irrefl _

/-- The left leader has a sound view at the last step. -/
theorem late_snd : Snd partHue late 0 := by
  refine ⟨1, partHue_mem 1, fun b hb q hq hw => ?_, 3 / 2, .inr late_final⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨late_near b j ⟨hb, hw⟩, late_in b j ⟨hb, hw⟩⟩

theorem corner_1 : (late 0).1 = -(7 / 2) := (late_home (sideL.leads late_cells)).1

/-- **The look of the last step**: the left leader goes down to the row `-1` of follower `1`. -/
theorem look_last : Dest late 0 (-(7 / 2), -1) := by
  have hc := late_cells
  have hl := sideL.leads hc
  obtain ⟨d, h1, -, hT⟩ := dest_ex hc 0
  have hW : ¬ ∃ H, WaitX late H := fun ⟨H, h⟩ => by
    have := (h.1 _ _ hl).1
    rw [corner_1, offs_base (by norm_num)] at this; norm_num at this
  have hH : ¬ ∃ H, HomeX late H := fun ⟨H, h⟩ => by obtain ⟨b, j, hj, hne⟩ := h.2.2; exact hne (late_home hj).1
  have f1 : Foll 8 (late 1).1 := foll_of five8 hc (fol8.2 (by decide))
  have f2 : Foll 8 (late 2).1 := foll_of five8 hc (fol8.2 (by decide))
  have full1 : SevenSeenOver.Full partHue late (-(7 / 2)) (3 / 2) 1 := .inl ⟨(at_f hc (sideL.mem.2 (.inl rfl))).2, by
    rcases late_gaps (j := 1) (by decide) with h | h
    exacts [h.2.2.1, absurd rfl h.1.1]⟩
  have g2 : gap partHue late (3 / 2) 2 = 0 := by
    rcases late_gaps (j := 2) (by decide) with h | h
    exacts [absurd h.1 (by decide), h.2.2.1]
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go late_team odd8 hl hT hH hW late_in (partHue_mem 1) late_final ⟨2, f2, g2⟩
  have e : zt = (-(7 / 2), -1) := by
    rcases hzt with ⟨h | ⟨b', l', hl', hb', h⟩, -⟩ | ⟨-, h1, ⟨f, hf, hF, h⟩ | ⟨h, -⟩⟩
    · exact absurd corner_1 h
    · rcases lead_or hc hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by decide : partHue 1 = partHue 7) (h 1 f1)
      · exact absurd rfl hb'
    · have c1 : partHue f = 1 := by
        rcases late_gaps (late_foll hf) with h' | h'
        · exact h'.2.1
        · rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h'.2.2.1] at h2 <;> norm_num at h2
      refine Prod.ext h1 ?_
      rw [h, (partHue_row (3 / 2) f).2 c1]; norm_num
    · exact absurd ⟨1, f1, full1⟩ h
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    rw [ez, e] at h'
    have e0 : late 0 = (-(7 / 2), -(2 / 5)) := Prod.ext corner_1 rfl
    rw [e0] at h'
    unfold Service.sqDist partWay at h'
    simp only at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    nlinarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

end eight

section eight

variable {δ : ℝ} {x x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-! ## 6. The run -/

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Now`. -/
def Comes (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 partHue_twice δ first first_cells) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Now (vis (r.state s))) ∧ Norm partHue (r.state N) x y

theorem Comes.move {p g : ℝ × ℝ} (a : Comes δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Now (x', y)) : Comes δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Now (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', X, m'⟩ := move_ext (O := Now) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [X.old s h]; exact ok s h) fun h => X.ok s h hs, m'⟩

theorem Comes.look {p : ℝ × ℝ} (a : Comes δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Dest x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Now (x, y')) : Comes δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Now (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', X, m', -⟩ := look_ext (O := Now) odd8 partHue_two g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [X.old s h]; exact ok s h) fun h => X.ok s h hs, m'⟩

theorem Comes.zero (δ : ℝ) : Comes δ first first := by
  obtain ⟨r, g, m⟩ := init five8 partHue_twice δ first first_cells
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .mk .idle .idle, m⟩

/-- **Both leaders dive** and come to the signal points of the followers `1` and `6`. -/
theorem to_ready (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : Comes δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) 0 0 0 0 0 0) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have a1 : Comes δ first (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) :=
    (Comes.zero δ).look 0 st_ends.1 st_ends.1 (look_start sideL) (cell_l (endL in_c.1)) (wv' hδ (by norm_num) (by linarith) (by norm_num)) (upd _ 0).1.1 (cells_in rc rc) (.mk .dive .idle)
  have a2 : Comes δ first (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) 0 0 0 0 0 0) :=
    a1.look 7 st_ends.2 st_ends.2 (look_start sideR) (cell_r (endR in_c.1)) (wv' hδ (by norm_num) (by linarith) (by norm_num)) (upd _ 0).1.2 (cells_in rc rc) (.mk .dive .dive)
  have a3 : Comes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-s₁)) (SevenLastManyRoot.pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) 0 0 0 0 0 0) :=
    a2.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_in rc rc) (.mk .sign .dive)
  exact a3.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 ready_cells (.mk .sign .sign)

theorem halfway (a : ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (a, 0) (a, -(5 / 2)) β = (a, -(5 / 4)) := by
  obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -(5 / 4)) (w := -(5 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, b0, b1, by rw [way_f, e]⟩

/-- **The followers `1` and `6` are called**, and all four robots go on. -/
theorem to_deep (a : Comes δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) 0 0 0 0 0 0)) :
    Comes δ deep (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2))) := by
  have a1 : Comes δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) (-(5 / 2)) 0 0 0 0 0) :=
    a.look 1 st_foll.1.1 st_foll.1.1 (look_called sideL) (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_in rc rc) (.mk .call .sign)
  have a2 : Comes δ ready (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2))) :=
    a1.look 6 st_foll.2.2.2 st_foll.2.2.2 (look_called sideR) (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_in rc rc) (.mk .call .call)
  have a3 := a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_in rc rc) (.mk .low .call)
  have a4 := a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_in rc rc) (.mk .low .low)
  have a5 := a4.move 1 st_foll.1.1 st_foll.1.1 (halfway _) (upd (0, 0) _).2.1.1 (cells_in rc rc) (.mk .deep .low)
  exact a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (halfway _) (upd (0, 0) _).2.2.2.2 (cells_in rc rc) (.mk .deep .deep)

/-- **Both leaders go level to their base columns.** -/
theorem to_late (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (a : Comes δ deep (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2)))) : Comes δ late aims := by
  obtain ⟨-, c0, c1⟩ := nums
  have a1 : Comes δ deep (st (SevenLastManyRoot.pt (-(7 / 2)) 0 (-(2 / 5))) (SevenLastManyRoot.pt (7 / 2) c₁ (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2))) :=
    a.look 0 st_ends.1 st_ends.1 (look_out sideL) (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by norm_num) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_in r0 rc) (.mk .out .deep)
  have a2 : Comes δ deep aims :=
    a1.look 7 st_ends.2 st_ends.2 (look_out sideR) (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by norm_num) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_in r0 r0) (.mk .out .out)
  have a3 := a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_in r0 rc) (.mk .home .out)
  exact a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 late_cells (.mk .home .home)

/-- **The first last step** `t` of a run from rest, in the state `late` with the targets `aims`; the left leader looks and gets the target `-1`. -/
structure Reached (r : Run five8 partHue_twice δ first first_cells) (t : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 partHue partHue_twice first first_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7
  frame : IsFrame 8 1 0 (Finset.univ.image (points first))
  start : plc r 1 0 0 = first ∧ tgt r 1 0 0 = first
  root : SevenLastOutsideOld.RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0
  states : ∀ s ≤ t, Now (plc r 1 0 s, tgt r 1 0 s)
  opn : ∀ s ≤ t, ¬ Over r 1 0 s
  none : ∀ s < t, ¬ LastStep r 1 0 s
  last : LastStep r 1 0 t
  places : plc r 1 0 t = late
  targets : tgt r 1 0 t = aims
  looks : r.Looks t 0
  next : plc r 1 0 (t + 1) = late ∧ tgt r 1 0 (t + 1) = st (-(7 / 2), -1) (SevenLastManyRoot.pt (7 / 2) 0 (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2))

theorem next_ne : ((-(7 / 2), -1) : ℝ × ℝ) ≠ late 0 := fun h => by
  have h : (-1 : ℝ) = -(2 / 5) := congrArg Prod.snd h
  norm_num at h

theorem reached (hδ : 0 < δ) (a : Comes δ late aims) : ∃ (r : Run five8 partHue_twice δ first first_cells) (t : ℕ), Reached r t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := a
  obtain ⟨r₀, N, g, X, -, t, t1, htN, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 0) (d := (-(7 / 2), -1)) odd8 partHue_two g₁ m (st_ends.1.trans st_ends.1.symm) look_last
    (cell_l ⟨by norm_num, by norm_num⟩) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1.1 (cells_st ⟨⟨by norm_num, by norm_num⟩, endR ⟨by norm_num, by norm_num⟩⟩) trivial trivial
  have hO : ∀ s ≤ t, Now (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [X.old s h]; exact ok s h
    · rw [hall s h hs]; exact .mk .home .home
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 partHue_two hδ hr
  have hF := (framed_points five8 first_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 0 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Now (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = late := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = aims := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have xt' : plc r 1 0 (t + 1) = late := (congrArg Prod.fst (V (t + 1) htN)).trans (congrArg Prod.fst vt')
  have yt' : tgt r 1 0 (t + 1) = st (-(7 / 2), -1) (SevenLastManyRoot.pt (7 / 2) 0 (-(2 / 5))) (-(5 / 2)) 0 0 0 0 (-(5 / 2)) := (congrArg Prod.snd (V (t + 1) htN)).trans (congrArg Prod.snd vt')
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads late_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or late_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_open (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W := (now_order (nw 0 (Nat.zero_le t))).1
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) ⟨W.1.1, W.2.1⟩
  refine ⟨r, t, hr, D, hF, ⟨e0, f0⟩, K, nw, no, nl, .inr ⟨-(7 / 2), 0, by rw [xt]; exact sideL.leads late_cells, by rw [xt]; exact corner_1, L, by rw [xt]; exact late_snd, ?_, by rw [yt']; rfl⟩, xt, yt, L, xt', yt'⟩
  rw [yt', xt]; exact next_ne

section state

variable {r : Run five8 partHue_twice δ first first_cells} {t : ℕ}

/-! ## 7. The hypotheses of the reduction, and the joint state -/

/-- **The last step is a `Stop`** with the root `0`. -/
theorem Reached.stop (H : Reached r t) : Stop r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 0 t := by
  have O : Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t := ⟨H.duo, H.frame, H.opn⟩
  exact stop_of_first O le_rfl (Nat.zero_le t) le_rfl (H.start.2.trans H.start.1.symm) (now_order (H.states 0 (Nat.zero_le t))).2 H.last (fun v _ h => H.none v h)
    (now_order (H.states t le_rfl)).2.loose fun _ v _ h => now_order (H.states v h)

/-- Both leaders and their targets are on the base columns. -/
theorem Reached.home (H : Reached r t) : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
  rw [H.places] at hp ⊢
  rw [H.targets, (late_home hp).2]
  exact ⟨(late_home hp).1, (late_home hp).1⟩

theorem Reached.leadStep (H : Reached r t) : LeadStep r 1 0 t := by
  refine ⟨-(7 / 2), (0 : Fin 8), (1 : Fin 2), 3 / 2, by rw [H.places]; exact sideL.leads late_cells, by rw [H.places]; exact corner_1, H.looks, by rw [H.places, H.targets]; exact st_ends.1.trans st_ends.1.symm, partHue_mem 1,
    by rw [H.places]; exact late_final, ?_, by rw [H.next.2]; rfl⟩
  rw [H.next.2, H.places]; exact next_ne

theorem Reached.inner (H : Reached r t) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : Inner 8 (plc r 1 0 t j).1 := by rw [H.places]; exact late_inner.2 hj

theorem Reached.two (H : Reached r t) : TwoPending r 1 0 t := by
  have ne : ∀ {v w a : ℝ}, v ≠ w → ((a, v) : ℝ × ℝ) ≠ (a, w) := fun h h' => h (congrArg Prod.snd h')
  exact ⟨(1 : Fin 8), (6 : Fin 8), by decide, H.inner (by decide), H.inner (by decide), by rw [H.places, H.targets]; exact ne (by norm_num), by rw [H.places, H.targets]; exact ne (by norm_num)⟩

theorem Reached.first_inner (H : Reached r t) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : Inner 8 (plc r 1 0 0 j).1 := by
  rw [H.start.1]; exact (fol_iff five8 first_cells).1 (fol8.2 hj)

theorem Reached.present (H : Reached r t) : Present r 1 0 0 7 := fun p hp => by
  rcases hp with rfl | rfl
  exacts [⟨(2 : Fin 8), H.first_inner (by decide), (by decide : partHue 2 = partHue 0)⟩, ⟨(1 : Fin 8), H.first_inner (by decide), (by decide : partHue 1 = partHue 7)⟩]

/-- The left leader has a final view of the level `3/2`. -/
theorem Reached.viewed (H : Reached r t) : Viewed r 1 0 (3 / 2) t :=
  ⟨-(7 / 2), (0 : Fin 8), (1 : Fin 2), by rw [H.places]; exact sideL.leads late_cells, partHue_mem 1, by rw [H.places]; exact late_final⟩

/-- The followers with targets off their rows under `3/2` are `1` and `6`. -/
theorem Reached.off_iff (H : Reached r t) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : j ∈ offRows r 1 0 (3 / 2) t ↔ partHue j = 1 := by
  refine mem_off.trans ?_
  rw [H.targets]
  show Inner 8 (plc r 1 0 t j).1 ∧ 1 / 4 < |(aims j).2 - rowOf partHue (3 / 2) j| ↔ _
  rcases late_gaps hj with ⟨-, h1, -, h3⟩ | ⟨-, h1, -, h3⟩ <;> rw [h3, h1]
  · exact iff_of_true ⟨H.inner hj, by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num⟩ rfl
  · exact iff_of_false (fun h => by have := h.2; rw [abs_zero] at this; norm_num at this) (by decide)

/-- **`Parted` holds** for the colour `1` of the right leader, which has rank `2`: the followers of colour `0` are on their rows, and `1` and `6` have targets `3/2` below theirs. -/
theorem Reached.parted (H : Reached r t) : Parted r 1 0 (3 / 2) (1 : Fin 2) t := by
  have fo : ∀ {i : Fin 8}, Inner 8 (plc r 1 0 t i).1 → i ≠ 0 ∧ i ≠ 7 := fun hi => by rw [H.places] at hi; exact late_inner.1 hi
  refine ⟨fun i hi hc => ?_, fun i hi hc => (H.off_iff (fo hi)).2 hc⟩
  rw [H.places]
  rcases late_gaps (fo hi) with h | h
  exacts [absurd h.2.1 hc, h.2.2.1]

/-- **`LeadHues` holds**, by its second alternative. -/
theorem Reached.leadHues (H : Reached r t) : LeadHues r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  have fo : ∀ {i : Fin 8}, Inner 8 (plc r 1 0 t i).1 → i ≠ 0 ∧ i ≠ 7 := fun hi => by rw [H.places] at hi; exact late_inner.1 hi
  have low : (tgt r 1 0 t (1 : Fin 8)).2 - rowOf partHue (3 / 2) 1 = -(3 / 2) := by
    rw [H.targets]
    rcases late_gaps (j := 1) (by decide) with h | h
    exacts [h.2.2.2, absurd rfl h.1.1]
  have ne : partHue 0 ≠ partHue 7 := by decide
  have half : ∀ {b l f₁ f₂ f₃}, Side b l f₁ f₂ f₃ → ∃ k ∈ halfOf (plc r 1 0 t) b, k ∉ offRows r 1 0 (3 / 2) t := fun {b l f₁ f₂ f₃} S => by
    have i2 := S.mem.2 (.inr (.inl rfl) : f₂ = f₁ ∨ f₂ = f₂ ∨ f₂ = f₃)
    exact ⟨f₂, mem_half.2 (by rw [H.places]; exact at_f late_cells i2), fun h => by
      have := (H.off_iff (fol8.1 i2.1)).1 h
      rw [(partHue_side S).2.1] at this; exact absurd this (by decide)⟩
  refine ⟨⟨?_, 3 / 2, H.viewed, ⟨(1 : Fin 8), H.inner (by decide), fun h => ?_⟩, half sideL, half sideR, .inr ⟨?_, (1 : Fin 8), H.inner (by decide), ?_⟩, fun h => ne h.1, fun h => absurd h ne⟩, ne⟩
  · rintro ⟨a, ha, -, -⟩
    have h1 : partHue 1 = a := ha (1 : Fin 8) (H.first_inner (by decide))
    have h2 : partHue 2 = a := ha (2 : Fin 8) (H.first_inner (by decide))
    exact absurd (h1.trans h2.symm) (by decide)
  · have h := h.1
    change |(tgt r 1 0 t (1 : Fin 8)).2 - rowOf partHue (3 / 2) 1| ≤ 1 / 4 at h
    rw [low, abs_neg, abs_of_pos (by norm_num)] at h; norm_num at h
  · rintro ⟨i, j, ⟨hi, hi'⟩, ⟨hj, hj'⟩, hne⟩
    have zero : ∀ {i : Fin 8}, i ∉ offRows r 1 0 (3 / 2) t → Inner 8 (plc r 1 0 t i).1 → partHue i = 0 := fun {i} h h' => by
      rcases partHue_foll (fo h') with h1 | h1
      exacts [absurd ((H.off_iff (fo h')).2 h1.2) h, h1.2]
    exact hne ((zero hi hi').trans (zero hj hj').symm)
  · change (tgt r 1 0 t (1 : Fin 8)).2 - rowOf partHue (3 / 2) 1 ≤ -(3 / 4)
    rw [low]; norm_num

/-- So `LeadLoose` fails at this step: it asks that no colour is `Parted` under the level of a final view. -/
theorem Reached.not_loose (H : Reached r t) : ¬ LeadLoose r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := fun h => h.2 _ H.viewed _ (partHue_mem 1) H.parted

/-- **All hypotheses of `SevenLastLeadHues.over_or_leadLoose` on the state hold here**, so it closes this start in time: within `twoEpochs J N` epochs after `t` the start is over. -/
theorem Reached.ends (H : Reached r t) {T N J : ℕ} {L : ℝ} (hL : Low r 1 0 L 0 7) (hN : L + 6 * (palette partHue).card + 9 + 2 * (δ / 1) ≤ N * (δ / 1))
    (hJ : L + 8 * (palette partHue).card + 10 ≤ J * (δ / 1)) (hE : r.EpochsBetween (twoEpochs J N) t T) : ∃ x ≤ T, Over r 1 0 x :=
  (over_or_leadLoose H.duo (by show 8 ≤ 8; exact le_rfl) H.frame hL hN hJ partHue_card H.stop H.two H.home H.leadStep H.leadHues H.present hE).resolve_right H.not_loose

/-- At the start no leader is more than `1/2` above a robot. -/
theorem Reached.low (H : Reached r t) : Low r 1 0 (1 / 2) 0 7 := by
  have h : ∀ g : Fin 8, (1 / 2 : ℝ) ≤ (first g).2 + 1 / 2 := fun g => by
    by_cases h : g ≠ 0 ∧ g ≠ 7
    · have : (first g).2 = 0 := by rcases six8 h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [this]; norm_num
    · have : (first g).2 = 1 / 2 := by
        rcases not_and_or.1 h with h | h <;> obtain rfl := not_not.1 h <;> rfl
      rw [this]; norm_num
  refine ⟨by norm_num, fun g => ?_⟩
  rw [H.start.1]; exact ⟨h g, h g⟩

/-- **The start of this run is over at some later time**: the bound of `SevenLastLeadHues.over_or_leadLoose`, with all its hypotheses proved for this run. -/
theorem Reached.over_later (H : Reached r t) (hδ : 0 < δ) : ∃ T, t < T ∧ Over r 1 0 T := by
  have key : ∀ C : ℝ, ∃ N : ℕ, C ≤ N * (δ / 1) := fun C => by
    obtain ⟨N, hN⟩ := exists_nat_ge (C / δ)
    exact ⟨N, by rw [div_one]; exact (div_le_iff₀ hδ).1 hN⟩
  obtain ⟨N, hN⟩ := key (1 / 2 + 6 * (palette partHue).card + 9 + 2 * (δ / 1))
  obtain ⟨J, hJ⟩ := key (1 / 2 + 8 * (palette partHue).card + 10)
  obtain ⟨T, hT⟩ := epochs_exist H.adm.2.1 (twoEpochs J N) t
  obtain ⟨x, -, hx⟩ := H.ends H.low hN hJ hT
  exact ⟨x, not_le.1 fun h => H.opn x h hx, hx⟩

end state

/-- **`LeadHues` and `Parted` hold together at an admitted `Stop`**: eight robots, two colours, every least move `0 < δ ≤ 1/4`.  There are an admitted run from idle robots in a frame and a time `t`: the start is not over up
to `t`, `t` is the first last step and a `Stop` with the root `0`; both leaders and their targets are home, the left leader steps, two followers have old targets, and the colour of each leader occurs among the followers.  At `t`
`LeadHues` holds, and under the level `3/2` of a final view of the left leader the colour `1` is `Parted`; so `LeadLoose` fails.  The start of the run
is over at some later time. -/
theorem leadParted_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 partHue_twice δ first first_cells) (t : ℕ), Reached r t ∧
    (Stop r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 0 t ∧ (∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β) ∧ LeadStep r 1 0 t ∧ TwoPending r 1 0 t ∧ Present r 1 0 0 7) ∧
    (LeadHues r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ Viewed r 1 0 (3 / 2) t ∧ Parted r 1 0 (3 / 2) (1 : Fin 2) t) ∧ ¬ LeadLoose r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ ∃ T, t < T ∧ Over r 1 0 T := by
  obtain ⟨r, t, H⟩ := reached hδ (to_late hδ hδ' (to_deep (to_ready hδ hδ')))
  exact ⟨r, t, H, ⟨H.stop, H.home, H.leadStep, H.two, H.present⟩, ⟨H.leadHues, H.viewed, H.parted⟩, H.not_loose, H.over_later hδ⟩

end eight

end SevenLastLeadPartedReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
