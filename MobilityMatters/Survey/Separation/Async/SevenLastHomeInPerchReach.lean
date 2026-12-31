module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInAllOld
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightWearers

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns: the state `Perch` occurs at a first last step (eight robots, three colours)

Hub task 7956, after 7849, 7856 and 7935.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **The question of the task is answered: `Perch` can occur.**  One run is given, and it is proved.

**The question.**  At the first last step `t` after a rest both leaders are on their base columns, the target of `l'` is strictly inside, and no foreign colour is read.  For `n = 8` only the state `Perch` (`SevenLastHomeInTop.Perch`) was left there: one
follower `j` of the half of `l'`, the farthest one, is above its row by at most `1/4`; its companions are on their rows, or one is just below; the half of `l` is on its rows and has no follower of the colour of `j`.  Does it occur in a run?

* **Two colours: no, as far as the start stays open.**  `SevenLastHomeInPerch.no_perch_two` (task 7856) excludes `Perch` for two colours and every even `n ≥ 8`, under `Opn` up to `T` and `outEpochs N` epochs from `t` to `T`.  It is cited, not proved again.  This is
  no global claim: it does not say that no run with two colours ever has `Perch`; a run with it is over within these epochs.
* **Three colours: yes** (`perch_reached`).  Everything is proved for the run itself: it is admitted, it starts from idle robots in a frame, `RestRooted` holds at time `0`, it is not over up to `t`, there is no last step before `t`, and there is one at `t`.
* **The run is no counterexample to the start** (`perch_over_laterₚ`).  Its `Perch` is not `Shallow`, so by `SevenLastHomeInAllOld.over_or_perchShallow` (task 7935) the start is over within the epochs of that theorem.

## The run

Colours `1 0 0 2 | 1 0 0 2` from the left base to the right one (robots `0` to `7`), so ranks `2 1 1 3 | 2 1 1 3`.  The left leader `0` has the colour of follower `4`, and `4` is `j`; `l = 0` and `l' = 7`.  All followers start at height `0`, the leaders strictly inside.

1. The left leader calls `1` and `2` for rank `3` on its way, which is wrong for both (a dive, stopped at `-√2/6`, then level outwards), then `3` for rank `3`, which is right.  The scheduler stops `3` on the level `Xₚ = -√3/9`.
2. The right leader does the same with `6` and `5`, then it calls `4` for rank `2`, which is right.  It is now at the signal point `(1/6, -√3/6)` of `4` for the level `0`.  This point is on the ray of `5` for the level `Xₚ`; that is why `Xₚ` was chosen.
3. All followers sink: `1`, `2`, `5`, `6` to their rows for `Xₚ`, and `3`, `4` to `Xₚ`.  The left leader sees no sound places and goes level outwards; it stops on the ray of `3` for `Xₚ`.
4. The right leader sees a service for `Xₚ` and goes home to `(7/2, Xₚ)`; the left one calls `3` again and goes home.  Before that, the right leader looks at home and takes the signal point of `4` for `Xₚ` as its target, strictly inside.
5. Follower `4` ends its old move at `-5/2`, which is `√3/9 < 1/4` above its row for `Xₚ`.  Then the left leader arrives.  This is `Perch`.  Now `4` looks, reads its own colour and `Xₚ`, and takes `1/4` above its row as its target: the first last step.

## Status

*Small* is `0 < δ ≤ 1/50` (`δ` is the least distance of a move; the unit is the distance of the columns).  *Side* is `S : Side`, one half of the leader `l` with its followers `f₁`, `f₂`, `f₃` from the base inwards.  *Cells* is `hc` (each robot in its cell).
*Post* is `T : Post`, places of a service for the level `X`.  *Late* is `ex`, `ey` (the places and targets at `t` are `lateₚ`, `lateₚ'`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`perch_reached`** | Small | PROVED here: one run and one time `t`, `n = 8`, three colours |
| **`perch_over_laterₚ`** | Late, `D : Duo`, `hF : IsFrame`, `hH : Low` with `H = 1`, `hN : 28 + 2δ ≤ Nδ`, `hJ : 35 ≤ Jδ`, `K : RestRooted` at `0`, `first` (no last step before `t`), `hE` and `hE'` (enough epochs from `t` to `T`) | PROVED here, over time: over at some time up to `T` |
| `SevenLastHomeInPerch.no_perch_two` | see there: `Opn` up to `T`, epochs from `t` to `T`, two colours | PROVED elsewhere (task 7856), only cited |
| `late_perchₚ`, `not_shallowₚ` | Late | PROVED here, one state |
| `to_lastₚ`, `to_stateₚ` | Small | PROVED here, a finite run |
| `leg1ₚ` to `leg8ₚ` | Small, `a0 : Comesₚ` (the state before is reached) | PROVED here, a few events each |
| `Comesₚ.zero`, `Comesₚ.move`, `Comesₚ.look` | the state before is reached, the places or the target after the event, and the states are `Nowₚ` | PROVED here, one event |
| `look1ₚ` to `look18ₚ`, `look_lastₚ`, `late_stepₚ` | none; `late_stepₚ` has `hQ` (the view of `4`) | PROVED here, one look each |
| `now_openₚ`, `no_lastₚ` | `h : Nowₚ` (a state of the run); `no_lastₚ` also `h' : Nowₚ` at `t + 1` and `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one state |
| `serve_homeₚ`, `serve_offₚ`, `unit_ofₚ` | any even team, `Team`, `Serve` (for `unit_ofₚ`: `Post`, `n ≥ 5`, a leader strictly inside); the leader on its base point, or off its base column and on no ray of an open follower | PROVED here, one look |
| `look_callₚ`, `look_rayₚ`, `look_returnₚ`, `look_homeₚ`, `look_breakₚ` | Side, Post (for `look_breakₚ`: Cells and a view that is not sound), and the places of the half | PROVED here, one look |
| `blind_farₚ`, `blind_dropₚ`, `blind_lowₚ` | Cells and the places that are named | PROVED here: not sound |
| `Nowₚ`, `Comesₚ`, `Servedₚ`, `Destₚ`, `Thirdₚ`, `tintₚ`, `Xₚ`, `o₆`, `o₇`, `lateₚ` | - | DEFINED |

The other lemmas are numbers, signal points and steps inside these proofs.

## What stays OPEN

* **`Perch` that is `Shallow` and `Stalled`** (`SevenLastHomeInAllOld.PerchShallow`): whether it occurs at a first last step of a start that is never over.  The `Perch` of this run is not of this kind.
* Whether a run with two colours has `Perch` at all, without the epochs of `no_perch_two`.
* The other two parts of the residual of case B: a foreign colour is read (`Foreign`), or the target of `l'` is outside (`OutRest`).
* `δ > 1/50`, other colours and other starts of eight robots; four colours; the correctness of the whole program and the headline row.

The run was found by hand from the runs of tasks 7867 and 7909 and replayed in floating point (tolerance `1e-9`).  That replay is no part of a proof; all statements here are proofs.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastHomeInPerchReach

/-! ## 1. Two more looks of a leader in a service, any even team -/

section general

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {X : ℝ} {i : Fin n} {Q : GridView m}

open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenLastManyRoot (Post)

/-- **A leader exactly on its base point `(b, Ξ)`** in a service: if `f` is the only follower of its half off its row, it goes to the signal point of `f`.  (`SevenLastManyRoot.serve_go` has the leader off its base column.) -/
theorem serve_homeₚ {b Ξ : ℝ} {t : ℝ × ℝ} (h : Team x col e) (hS : Serve col x x Ξ) (hl : Leads x b i) (hx : x i = (b, Ξ)) (hu : Service.UnitDest col x i t) {f : Fin n}
    (hf : Service.OffRow col x Ξ f) (ho : Own b (x f).1) (only : ∀ g, Service.OffRow col x Ξ g → Own b (x g).1 → g = f) : t = signalFor col x b Ξ f := by
  obtain ⟨Q, σ, s', hσ, hQ, hs, rfl⟩ := hu
  have hT := Service.team_shift h (x i).2
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hl' : Leads (lower (x i).2 x) b i := hl
  rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hin b hl.1)
  obtain rfl := h.lead_base (b := b') ⟨hb', hw'⟩ hl
  have back : ∀ {z : ℝ × ℝ}, s' = (z.1, z.2 - (x i).2) → ((s'.1, s'.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  rcases Service.leader_go hT (serve_shift (x i).2 hS) hQ h0 ⟨f, (Service.offRow_shift _ f).2 hf⟩ hl' hs with ⟨e1, g, hg⟩ | hs
  · have hg := (Service.obeys_shift _).1 hg
    obtain rfl := only g ⟨hg.1, hg.2.2.1.ne'⟩ hg.2.1
    exact (back e1).trans hg.2.2.2.2
  · rcases hs with ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨hno, -⟩⟩ | ⟨h1, -⟩
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      have og : Service.OffRow col x Ξ g := (Service.offRow_shift _ g).1 ⟨hqt.1, hqt.2.2⟩
      obtain rfl := only g og hqt.2.1
      exact back (Service.signal_shift _ g)
    · exact absurd ⟨_, hQ.mem (fne hf.1), hf.1, ho, ((Service.offRow_shift _ f).2 hf).2⟩ hno
    · refine absurd ⟨congrArg Prod.fst hx, ?_⟩ h1
      rw [hx]; exact (sub_self _).symm

/-- **A leader off its base column and on no ray of a follower of its half that is off its row** goes home, while the service is not done. -/
theorem serve_offₚ {b Ξ : ℝ} {t : ℝ × ℝ} (h : Team x col e) (hS : Serve col x x Ξ) (todo : ∃ f, Service.OffRow col x Ξ f) (hl : Leads x b i) (hne : (x i).1 ≠ b) (hu : Service.UnitDest col x i t)
    (no : ∀ g s, Service.OffRow col x Ξ g → Own b (x g).1 → 0 < s → x i ≠ onWay b Ξ (signalFor col x b Ξ g) s) : t = (b, Ξ) := by
  obtain ⟨Q, σ, s', hσ, hQ, hs, rfl⟩ := hu
  have hT := Service.team_shift h (x i).2
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hl' : Leads (lower (x i).2 x) b i := hl
  rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hin b hl.1)
  obtain rfl := h.lead_base (b := b') ⟨hb', hw'⟩ hl
  rcases Service.leader_go hT (serve_shift (x i).2 hS) hQ h0 (todo.imp fun f hf => (Service.offRow_shift _ f).2 hf) hl' hs with ⟨-, g, hg⟩ | hs
  · have hg := (Service.obeys_shift _).1 hg
    refine absurd ?_ (no g 1 ⟨hg.1, hg.2.2.1.ne'⟩ hg.2.1 zero_lt_one)
    rw [hg.2.2.2.2]; unfold onWay; exact Prod.ext (by simp) (by simp)
  · rcases hs with ⟨h1, -⟩ | ⟨-, ⟨-, q, hq, hqt, ⟨s, s0, e1, e2⟩, -⟩ | ⟨-, rfl⟩⟩
    · exact absurd h1.1 hne
    · exfalso
      obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      have og : Service.OffRow col x Ξ g := (Service.offRow_shift _ g).1 ⟨hqt.1, hqt.2.2⟩
      refine no g s og hqt.2.1 s0 ?_
      have e1 : (x i).1 - b' = s * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) g).1 - b') := e1
      have e2 : 0 - (Ξ - (x i).2) = s * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) g).2 - (Ξ - (x i).2)) := e2
      rw [Service.signal_shift] at e1 e2
      simp only at e1 e2
      unfold onWay
      exact Prod.ext (by simp only; linear_combination e1) (by simp only; linear_combination e2)
    · exact Prod.ext rfl (by simp)

/-- The rule of the seventh revision for a leader in a service is the one of the third, if some leader is strictly inside (`SevenLastManyRoot.Post.unit` asks this of the leader that looks). -/
theorem unit_ofₚ (hn : 5 ≤ n) (hodd : ¬ Odd n) (T : Post e col col X x) {b b' : ℝ} {k : Fin n} (hl : Leads x b i) (hk : Leads x b' k) (neg : offs b' (x k).1 < 0)
    (hQ : Sight (lower (x i).2 x) col i Q) {s : ℝ × ℝ} (hs : GridStep 1 n (palette col) Q (x i).1 s) : Service.UnitDest col x i (s.1, s.2 + (x i).2) := by
  have hv := view_pts hQ
  refine ⟨Q, 1, s, .inl rfl, hQ, ?_, rfl⟩
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have := (((homeAt_iff hv).1 h).2.1 _ _ hk).1.1; linarith
  · have := (((waitAt_iff hv).1 h).1 _ _ hk).1; linarith
  · exact absurd h' hu
  · rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
    · exact .inr ⟨hu, b₁, hb₁, hw₁, ht⟩
    · exact absurd ⟨col i, mem_palette col i, T.lead_sound hn hodd hl hQ _⟩ hno

end general

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col shows_lead sig_point)
open SevenRowsNear (foll_of shown)
open SevenPoor (In view_half desc_sig called_step)
open SevenNotRich (points framed_points)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Norm vis init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 base8 baseR baseL s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half far)
open SevenLastManyRoot (Post serve_go Side sideR sideL offs_pt cols q₀ in_of near_pt st upd st_ends st_foll cells_st lead_or InL InR ends_of pt_R pt_L inL_pt inR_pt part_zero dists no_fol0 at_f
  way_f endL endR cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 near_st o₁ stops wv wh wv' wh' full full' near_L near_R more)
open SevenLastManyEightWearers (c₂ s₂ c₆ more₃ sig_at₃ sg₁₃ sg₂₃ sg₃₃ pt_inj row_3 way_at way_down way_down' dep₂ dep₂_lt from0 low0)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeInTop (Perch)
open SevenLooseBreak (Low)

export SevenLastManyRoot (pt)

theorem pt_zeroₚ {b v : ℝ} : pt b 0 v = (b, v) := SevenLastManyEightWearers.pt_zero

/-! ## 2. The colours, the numbers and the signal points -/

/-- The colours, from the left base to the right one: `1 0 0 2 | 1 0 0 2`.  So the ranks are `2 | 1 1 3` on the left and `2 1 1 | 3` on the right. -/
def tintₚ : Fin 8 → Fin 3 := ![1, 0, 0, 2, 1, 0, 0, 2]

theorem tints_threeₚ : ∃ i j : Fin 8, tintₚ i ≠ tintₚ j := by decide
theorem each_twiceₚ : ∀ i : Fin 8, ∃ j, j ≠ i ∧ tintₚ j = tintₚ i := by decide
theorem palₚ : palette tintₚ = Finset.univ := by unfold palette; decide
theorem cardₚ : (palette tintₚ).card = 3 := by rw [palₚ]; rfl
theorem rank0ₚ : rk (palette tintₚ) 0 = 1 := by rw [palₚ]; unfold rk; decide
theorem rank1ₚ : rk (palette tintₚ) 1 = 2 := by rw [palₚ]; unfold rk; decide
theorem rank2ₚ : rk (palette tintₚ) 2 = 3 := by rw [palₚ]; unfold rk; decide
theorem memₚ (a : Fin 3) : a ∈ palette tintₚ := by rw [palₚ]; exact Finset.mem_univ a

variable {b X Y u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

theorem side_tintsₚ (S : Side b l f₁ f₂ f₃) : tintₚ f₁ = 0 ∧ tintₚ f₂ = 0 ∧ (tintₚ f₃ = 2 ∨ tintₚ f₃ = 1) := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;> decide

/-- The level `-√3/9` that the robots have in the end: `c₆ = √3/6`.  At this level the signal point of follower `4` for the level `0` is on the ray of follower `5`. -/
def Xₚ : ℝ := -(2 / 3 * c₆)

/-- Where the right leader waits on the ray of follower `4`, at the height `-q₀`. -/
def o₆ : ℝ := q₀ / c₆ * (1 / 6)

/-- Where the left leader waits at the height `-c₁`, on the ray of follower `3` for the level `Xₚ`. -/
def o₇ : ℝ := (c₁ + Xₚ) / c₁ * s₁

theorem sizesₚ : ((3077 / 10000 < c₁ ∧ c₁ < 3081 / 10000) ∧ 127 / 1000 < s₁ ∧ s₁ < 1281 / 10000) ∧ (235 / 1000 < q₀ ∧ q₀ < 236 / 1000) ∧ (288 / 1000 < c₆ ∧ c₆ < 289 / 1000 ∧ c₆ ^ 2 = 1 / 12) ∧
    (0 < dep₂ ∧ dep₂ < s₁) ∧ (0 < o₁ ∧ o₁ < s₁) ∧ (0 < o₆ ∧ o₆ < 1 / 6) ∧ (0 < o₇ ∧ o₇ + 1 / 50 ≤ s₁) ∧ -(1927 / 10000) < Xₚ ∧ Xₚ < -(192 / 1000) := by
  obtain ⟨⟨s0, -⟩, c0, -⟩ := nums
  obtain ⟨-, -, -, -, n1, -⟩ := more
  obtain ⟨-, ⟨m5, -⟩, -, -, n6⟩ := more₃
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have q1 : 14142 / 10000 < √2 := by nlinarith
  have q2 : √2 < 14143 / 10000 := by nlinarith
  have a1 : 2357 / 10000 < q₀ ∧ q₀ < 23572 / 100000 := by unfold q₀; constructor <;> linarith
  have e1 : c₁ ^ 2 = 1 / 18 + q₀ / 6 := by
    have e := Real.cos_sq (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at e
    unfold c₁ q₀; rw [div_pow, e]; ring
  have a2 : 3077 / 10000 < c₁ := by nlinarith
  have a3 : c₁ < 3081 / 10000 := by nlinarith
  have a4 : 127 / 1000 < s₁ := by nlinarith
  have a5 : s₁ < 1281 / 10000 := by nlinarith
  have e6 : c₆ ^ 2 = 1 / 12 := by linarith
  have a6 : 2886 / 10000 < c₆ := by nlinarith
  have a7 : c₆ < 28868 / 100000 := by nlinarith
  have x1 : -(1927 / 10000) < Xₚ := by unfold Xₚ; linarith
  have x2 : Xₚ < -(192 / 1000) := by unfold Xₚ; linarith
  have p6 : 0 < c₆ := by linarith
  have p1 : 0 < c₁ := by linarith
  refine ⟨⟨⟨a2, a3⟩, a4, a5⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, e6⟩, dep₂_lt, stops.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, x1, x2⟩
  · unfold o₆; exact mul_pos (div_pos (by linarith) p6) (by norm_num)
  · have : q₀ / c₆ < 1 := (div_lt_one p6).2 (by linarith)
    unfold o₆; linarith
  · unfold o₇; exact mul_pos (div_pos (by linarith) p1) (by linarith)
  · have : (c₁ + Xₚ) / c₁ < 2 / 5 := (div_lt_iff₀ p1).2 (by linarith)
    unfold o₇; nlinarith

/-- The true signal point of the third follower on the right. -/
theorem sg₃₂ₚ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₃) 2 = pt b (1 / 6) (X - c₆) := by
  have h2 := sig_at₃ (X := X) S 2 2
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by push_cast; ring,
    show (3 * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 24) = Real.pi / 2 - Real.pi / 6 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_pi_div_six,
    show (1 / 2 / 3 : ℝ) = 1 / 6 by norm_num] at h2
  rw [(cols S).2.2]
  exact h2

/-- `(C, D)` are the coordinates of the true signal point of the third follower. -/
def Thirdₚ (f₃ : Fin 8) (C D : ℝ) : Prop := (tintₚ f₃ = 2 ∧ C = s₁ ∧ D = c₁) ∨ (tintₚ f₃ = 1 ∧ C = 1 / 6 ∧ D = c₆)

theorem thirdₚ (S : Side b l f₁ f₂ f₃) : ∃ C D, Thirdₚ f₃ C D := by
  rcases (side_tintsₚ S).2.2 with h | h
  exacts [⟨_, _, .inl ⟨h, rfl, rfl⟩⟩, ⟨_, _, .inr ⟨h, rfl, rfl⟩⟩]

theorem Thirdₚ.sig {C D : ℝ} (S : Side b l f₁ f₂ f₃) (h : Thirdₚ f₃ C D) (X : ℝ) : sig 8 3 b X (colOf (Equiv.refl _) f₃) (rk (palette tintₚ) (tintₚ f₃)) = pt b C (X - D) := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · rw [h, rank2ₚ, sg₃₃ S]
  · rw [h, rank1ₚ, sg₃₂ₚ S]

theorem Thirdₚ.pos {C D : ℝ} (h : Thirdₚ f₃ C D) : 0 < C ∧ 0 < D ∧ C ^ 2 + D ^ 2 = 1 / 9 ∧ C < c₁ := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, -, ⟨p6, -, n6⟩, -⟩ := sizesₚ
  obtain ⟨-, -, -, -, n1, -⟩ := more
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by norm_num, by linarith, by rw [n6]; norm_num, by linarith⟩

theorem row_le₃ₚ (S : Side b l f₁ f₂ f₃) (Y : ℝ) : row Y (rk (palette tintₚ) (tintₚ f₃)) ≤ Y - 5 / 2 := by
  rcases (side_tintsₚ S).2.2 with h | h
  · rw [h, rank2ₚ, row_3]; linarith
  · rw [h, rank1ₚ, r2]

/-! ## 3. The places that are not sound -/

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_thirdₚ {Y : ℝ} {j : Fin 8} {S : GridView 3} (hl : Leads x b l) (hV : Shows tintₚ x j v S) (hX : InService 8 (palette tintₚ) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 8 (palette tintₚ) b Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette tintₚ) b Y q).2 - Y = -(Real.sin (ang 8 (palette tintₚ).card b q.1.1 (rk (palette tintₚ) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette tintₚ).card b q.1.1 (rk (palette tintₚ) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette tintₚ).card b q.1.1 (rk (palette tintₚ) q.2)))
    nlinarith

/-- **On a ray, not at the base**: in a service a leader strictly inside at `(u, y)` is a point of the segment to the signal point of a follower of its half. -/
theorem ray_pointₚ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u y) (u0 : 0 < u) (u1 : u < 1 / 3)
    {j : Fin 8} (nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j) {W : GridView 3} (hV : Shows tintₚ x j v W) (hR : Reach 8 (palette tintₚ) W b Y ((x l).1, (x l).2 - v)) :
    ∃ C D t : ℝ, ((C = c₂ ∧ D = s₂) ∨ (C = c₆ ∧ D = 1 / 6) ∨ Thirdₚ f₃ C D) ∧ 0 ≤ t ∧ t ≤ 1 ∧ u = t * C ∧ Y + v - y = t * D := by
  obtain ⟨u2, u3, -⟩ := side_tintsₚ S
  have ab : (x l).1 = b - Real.sign b * u := by rw [h]; rfl
  have yy : (x l).2 = y := by rw [h]; rfl
  rcases hR with h4 | ⟨p, hp, hf, ho, ⟨t, t0, t1, h4, h5⟩, -⟩
  · have h4 : (x l).1 = b := congrArg Prod.fst h4
    rw [ab] at h4
    have : Real.sign b * u = 0 := by linarith
    have : u = 0 := by linear_combination Real.sign b * this - u * S.sign.2
    linarith
  obtain ⟨k, hk, hkc⟩ := hV.back p hp
  have hpi : p.1.1 = (x k).1 := by rw [hk]
  rw [hpi] at hf ho
  have hkf := in_of S hc hl (by rw [h]; exact near_pt S u0.le u1) hf ho
  have hp2 : p.2 = tintₚ k := hkc ((fol_iff five8 hc).1 hkf.1) (nj k hkf)
  have h4 : (x l).1 - b = t * ((sigOf 8 (palette tintₚ) b Y p).1 - b) := h4
  have h5 : (x l).2 - v - Y = t * ((sigOf 8 (palette tintₚ) b Y p).2 - Y) := h5
  have so : sigOf 8 (palette tintₚ) b Y p = sig 8 3 b Y (colOf (Equiv.refl _) k) (rk (palette tintₚ) (tintₚ k)) := by
    unfold sigOf; rw [hpi, hp2, at_col five8 hc hkf.1, cardₚ]
  have key : ∀ C D : ℝ, sigOf 8 (palette tintₚ) b Y p = pt b C (Y - D) → u = t * C ∧ Y + v - y = t * D := fun C D e => by
    rw [e] at h4 h5
    have h4 : (x l).1 - b = t * (b - Real.sign b * C - b) := h4
    have h5 : (x l).2 - v - Y = t * (Y - D - Y) := h5
    rw [ab] at h4; rw [yy] at h5
    exact ⟨by linear_combination (-Real.sign b) * h4 - (u - t * C) * S.sign.2, by linear_combination -h5⟩
  rcases S.mem.1 hkf with rfl | rfl | rfl
  · rw [u2, rank0ₚ, (sg₁₃ S).1] at so; exact ⟨_, _, t, .inl ⟨rfl, rfl⟩, t0, t1, key _ _ so⟩
  · rw [u3, rank0ₚ, (sg₂₃ S).1] at so; exact ⟨_, _, t, .inr (.inl ⟨rfl, rfl⟩), t0, t1, key _ _ so⟩
  · obtain ⟨C, D, hT⟩ := thirdₚ S
    rw [hT.sig S] at so; exact ⟨C, D, t, .inr (.inr hT), t0, t1, key _ _ so⟩

/-- What a sound view says of a follower `f` of the half of a leader strictly inside: it is at the level, or on its row, or the leader is at its signal point; or, in the final phase, it is on its row. -/
theorem seen_ofₚ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u y) (u0 : 0 < u) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {W : GridView 3} (hV : Shows tintₚ x j v W) (hX : InService 8 (palette tintₚ) W Y ∨ InFinal 8 (palette tintₚ) W Y) :
    |y - v - Y| ≤ 1 / 3 ∧ ∀ f, In (Equiv.refl (Fin 8)) b f → ((x f).2 - v = Y ∨ (x f).2 - v = row Y (rk (palette tintₚ) (tintₚ f)) ∨
      pt b u (y - v) = sig 8 3 b Y (colOf (Equiv.refl _) f) (rk (palette tintₚ) (tintₚ f))) ∧
      (InFinal 8 (palette tintₚ) W Y → (x f).2 - v = row Y (rk (palette tintₚ) (tintₚ f))) := by
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  obtain ⟨h1, h2⟩ := view_half S.sign.1 hl neg hV hX
  have yy : (x l).2 = y := by rw [h]; rfl
  rw [yy] at h1
  refine ⟨h1, fun f hf => ⟨?_, fun hF => ?_⟩⟩
  · have mm := shown five8 hc hV hf.1 (nj _ hf)
    rcases h2 _ mm (foll_of five8 hc hf.1) with (h4 | h4) | h4
    · exact .inl h4
    · exact .inr (.inl h4)
    · have h5 := desc_sig five8 hc hl hf hV rfl h4
      rw [cardₚ, h] at h5
      exact .inr (.inr h5)
  · exact SevenRowsNear.sig_right S.sign.1 hV hF hl neg _ (shown five8 hc hV hf.1 (nj _ hf)) (foll_of five8 hc hf.1)

/-- **A leader inside at the distance `c₁`**, on no ray, while the third follower of its half is at height `0`: not sound for the true colours. -/
theorem blind_farₚ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b c₁ y) (hy : y = 1 / 2 ∨ y = -s₁ ∨ y = -q₀) (h3 : (x f₃).2 = 0)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows tintₚ x j v W) : ¬ Sound 8 (palette tintₚ) W := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q1, q2⟩, -⟩ := sizesₚ
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6⟩, p7, n2, n6⟩ := more₃
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have by1 : -(1 / 3) < y ∧ y ≤ 1 / 2 := by rcases hy with rfl | rfl | rfl <;> constructor <;> linarith
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := seen_ofₚ S hc hl h (by linarith) hj hV hX
  obtain ⟨h2, h2'⟩ := h2 f₃ (S.mem.2 (.inr (.inr rfl)))
  have hr := row_le₃ₚ S Y
  rw [abs_le] at h1
  rw [h3] at h2 h2'
  have eY : 0 - v = Y := by
    rcases h2 with h4 | h4 | h4
    · exact h4
    · linarith [h1.1, h1.2]
    · obtain ⟨C, D, hT⟩ := thirdₚ S
      rw [hT.sig S] at h4
      linarith [(pt_inj S h4).1, hT.pos.2.2.2]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all l
    obtain ⟨C, D, t, hCD, t0, t1, e1, e2⟩ := ray_pointₚ S hc hl h (by linarith) (by linarith) nj hV (hX.2.2 b hl.1 _ hcS hl.2)
    have hD : 0 < D ∧ C ^ 2 + D ^ 2 = 1 / 9 ∧ C ≠ c₁ := by
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hT
      · exact ⟨p3, n2, p1.ne'⟩
      · exact ⟨by norm_num, n6, p6.ne⟩
      · exact ⟨hT.pos.2.1, hT.pos.2.2.1, hT.pos.2.2.2.ne⟩
    exact SevenLastManyRoot.no_ray t0 t1 hD.1 hD.2.1 hD.2.2 e1 (by linear_combination e2 + eY) hy
  · linarith [h2' hX]

/-- **The left leader at the last signal point for the level `0`**, when its followers have dropped to the level `Xₚ` and to its rows: not sound. -/
theorem blind_dropₚ (hc : Cells x (Equiv.refl _)) (h : x 0 = pt (-(7 / 2)) s₁ (-c₁)) (h1 : (x 1).2 = Xₚ - 3 / 2) (h3 : (x 3).2 = Xₚ)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows tintₚ x j v W) : ¬ Sound 8 (palette tintₚ) W := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, -, ⟨a1, a2, -⟩, -, -, -, -, x1, x2⟩ := sizesₚ
  obtain ⟨⟨p1, p2, p3, p4⟩, -⟩ := more₃
  have S := sideL
  have hl := S.leads hc
  have nj : ∀ f, In (Equiv.refl (Fin 8)) (-(7 / 2)) f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  rintro ⟨-, Y, hX⟩
  obtain ⟨g1, g2⟩ := seen_ofₚ S hc hl h (by linarith) hj hV hX
  obtain ⟨f1, -⟩ := g2 1 (S.mem.2 (.inl rfl))
  obtain ⟨f3, f3'⟩ := g2 3 (S.mem.2 (.inr (.inr rfl)))
  rw [abs_le] at g1
  rw [show tintₚ 1 = 0 by decide, rank0ₚ, r1, (sg₁₃ S).1, h1] at f1
  rw [show tintₚ 3 = 2 by decide, rank2ₚ, row_3, h3] at f3 f3'
  have eY : Y + v = Xₚ := by
    rcases f1 with h4 | h4 | h4
    · linarith [g1.1, g1.2]
    · linarith
    · linarith [(pt_inj S h4).1]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all 0
    obtain ⟨C, D, t, hCD, t0, t1, e1, e2⟩ := ray_pointₚ S hc hl h (by linarith) (by linarith) nj hV (hX.2.2 _ hl.1 _ hcS hl.2)
    have e3 : (c₁ + Xₚ) * C = s₁ * D := by
      have : c₁ + Xₚ = t * D := by linear_combination e2 - eY
      rw [this, e1]; ring
    rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · exact absurd h (by decide)
  · linarith [f3' hX]

/-- **Follower `1` at `-3`** with follower `4` at `-5/2` or higher and the left leader at `-2/3` or higher: not sound. -/
theorem blind_lowₚ (hc : Cells x (Equiv.refl _)) (h1 : (x 1).2 = -3) (h4 : -(5 / 2) ≤ (x 4).2) (h : -(2 / 3) ≤ (x 0).2)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows tintₚ x j v W) : ¬ Sound 8 (palette tintₚ) W := by
  have i1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have i2 : Fol (Equiv.refl (Fin 8)) 4 := fol8.2 (by decide)
  have m1 := shown five8 hc hV i1 (by rcases hj with rfl | rfl <;> decide)
  have m2 := shown five8 hc hV i2 (by rcases hj with rfl | rfl <;> decide)
  have t1 : tintₚ 1 = 0 := by decide
  have t4 : tintₚ 4 = 1 := by decide
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_thirdₚ (sideL.leads hc) hV hX)
    rcases hX.2.1 _ m1 (foll_of five8 hc i1) with (h4 | h4) | ⟨-, -, -, ⟨h4, -⟩, -⟩
    · have h4 : (x 1).2 - v = Y := h4; rw [h1] at h4; linarith [h3.1, h3.2]
    · have h4 : (x 1).2 - v = row Y (rk (palette tintₚ) (tintₚ 1)) := h4
      rw [t1, rank0ₚ, r1, h1] at h4; linarith [h3.1, h3.2]
    · have h4 : row Y (rk (palette tintₚ) (tintₚ 1)) < (x 1).2 - v := h4
      rw [t1, rank0ₚ, r1, h1] at h4; linarith [h3.1, h3.2]
  · have h3 : |(x 1).2 - v - row Y (rk (palette tintₚ) (tintₚ 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc i1)).1
    have h5 : |(x 4).2 - v - row Y (rk (palette tintₚ) (tintₚ 4))| ≤ 1 / 4 := (hX.1 _ m2 (foll_of five8 hc i2)).1
    rw [t1, rank0ₚ, r1, h1, abs_le] at h3
    rw [t4, rank1ₚ, r2, abs_le] at h5
    linarith [h3.1, h3.2, h5.1, h5.2]

/-! ## 4. The states of the run -/

variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-- The start: all robots idle, the followers at height `0`, the left leader at the signal point of follower `1` for the rank `3`, the right one on the ray of follower `6`. -/
abbrev firstₚ : Fin 8 → ℝ × ℝ := st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0

/-- **The places of the last step**, and the targets before it: both leaders are on their base points for the level `Xₚ`, all followers but `4` are on their rows, `4` is `-Xₚ = √3/9` above its row, and the target of the right leader is the
signal point of `4`. -/
abbrev lateₚ : Fin 8 → ℝ × ℝ := st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) (-(5 / 2)) (Xₚ - 3 / 2) (Xₚ - 3 / 2)
@[inherit_doc lateₚ] abbrev lateₚ' : Fin 8 → ℝ × ℝ := st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) (1 / 6) (Xₚ - c₆)) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))

/-- **The states up to the last step**: (one) the start; (two) follower `1` has the target `-7/2` and the left leader is strictly inside; (last) the state of the last step. -/
inductive Nowₚ : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one : Nowₚ (firstₚ, firstₚ)
  | two {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₂' h₃' h₄' h₅' h₆' : ℝ} (hL : InL L) (hR : InR R) (hb : R.1 = 7 / 2 → R' = R ∨ R'.1 ≠ 7 / 2) (hr : -(2 / 3) ≤ L.2) (h1 : -2 ≤ h₁) (h4 : -(5 / 2) ≤ h₄) :
      Nowₚ (st L R h₁ h₂ h₃ h₄ h₅ h₆, st L' R' (-(7 / 2)) h₂' h₃' h₄' h₅' h₆')
  | last : Nowₚ (lateₚ, lateₚ')

theorem cells_ptₚ {u v u' v' : ℝ} (h : -(1 / 2) ≤ u ∧ u < 1 / 3) (h' : -(1 / 2) ≤ u' ∧ u' < 1 / 3) :
    Cells (st (pt (-(7 / 2)) u v) (pt (7 / 2) u' v') h₁ h₂ h₃ h₄ h₅ h₆) (Equiv.refl _) := cells_st ⟨endL h, endR h'⟩

theorem first_cellsₚ : Cells firstₚ (Equiv.refl _) := by
  obtain ⟨⟨⟨c0, c1⟩, -⟩, -⟩ := sizesₚ
  exact cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

theorem late_cellsₚ : Cells lateₚ (Equiv.refl _) := cells_ptₚ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

theorem now_sideₚ {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Nowₚ q) : Cells q.1 (Equiv.refl _) ∧ ((offs (-(7 / 2)) (q.1 0).1 < 0 ∧ offs (7 / 2) (q.1 7).1 ≤ 0) ∨ (q = (lateₚ, lateₚ'))) := by
  obtain ⟨⟨⟨c0, c1⟩, -⟩, -⟩ := sizesₚ
  rcases h with _ | ⟨hL, hR, -, -, -, -⟩ | _
  · refine ⟨first_cellsₚ, .inl ⟨?_, ?_⟩⟩
    · show offs _ (pt _ _ _).1 < 0; rw [offs_pt sideL]; linarith
    · show offs _ (pt _ _ _).1 ≤ 0; rw [offs_pt sideR]; linarith
  · refine ⟨cells_st (ends_of hL hR), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · rw [offs_r]; exact sub_nonpos.2 hR.2
  · exact ⟨late_cellsₚ, .inr rfl⟩

/-- What a last step says of a state. -/
theorem now_quietₚ {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Nowₚ q) : ((q.1 0).1 = -(7 / 2) → q = (lateₚ, lateₚ')) ∧
    ((q.1 0).1 = -(7 / 2) → q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.2 7 = q.1 7 ∨ (q.2 7).1 ≠ 7 / 2) := by
  obtain ⟨⟨⟨c0, c1⟩, -⟩, -⟩ := sizesₚ
  rcases h with _ | ⟨hL, hR, hb', -, -, -⟩ | _
  · have h0 : (pt (-(7 / 2)) c₁ (-s₁)).1 ≠ -(7 / 2) := by rw [pt_L]; show -(7 / 2) + c₁ ≠ _; intro h; linarith
    exact ⟨fun h => absurd h h0, fun h => absurd h h0, fun _ => .inl rfl⟩
  · exact ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => hb' h⟩
  · refine ⟨fun _ => rfl, fun _ => (st_ends.1.trans st_ends.1.symm : lateₚ' 0 = lateₚ 0), fun _ => .inr ?_⟩
    show (pt (7 / 2) (1 / 6) (Xₚ - c₆)).1 ≠ 7 / 2
    rw [pt_R]; norm_num

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₚ δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_cleanₚ {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 3), Shows tintₚ z 0 0 S → ¬ Sound 8 (palette tintₚ) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) tintₚ := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨tintₚ j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- With follower `1` on its way to `-7/2` the state is not clean. -/
theorem low_cleanₚ (hE : Ends L R) (hr : -(2 / 3) ≤ L.2) (h1 : -2 ≤ h₁) (h4 : -(5 / 2) ≤ h₄)
    (ex : plc r 1 0 t = st L R h₁ h₂ h₃ h₄ h₅ h₆) (ey : tgt r 1 0 t = st L' R' (-(7 / 2)) h₂' h₃' h₄' h₅' h₆') : ¬ Clean 1 0 (r.posAt t) (aimAt r t) tintₚ := by
  have hc : Cells (st L R (-3) h₂ h₃ h₄ h₅ h₆) (Equiv.refl _) := cells_st hE
  have p : 0 < h₁ + 7 / 2 := by linarith
  refine not_cleanₚ (z := st L R (-3) h₂ h₃ h₄ h₅ h₆) ex ey (fun i => if i = 1 then (h₁ + 3) / (h₁ + 7 / 2) else 0) (fun i => ?_) (fun i => ?_)
    (fun S hV => blind_lowₚ hc rfl h4 hr (.inl rfl) hV)
  · split_ifs
    · exact ⟨div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  by_cases hi : i = 1
  · subst hi
    rw [ite_eq_left rfl]
    show partWay (-(5 / 2), h₁) (-(5 / 2), -(7 / 2)) _ = (-(5 / 2), -3)
    rw [way_f]
    refine Prod.ext rfl ?_
    show h₁ + (h₁ + 3) / (h₁ + 7 / 2) * (-(7 / 2) - h₁) = -3
    have := div_mul_cancel₀ (h₁ + 3) p.ne'
    linear_combination -this
  · rw [ite_eq_right hi, part_zero, ← (upd (L := L) (R := R) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) (0, 0) (-3)).2.1.1, Function.update_of_ne hi]

theorem now_openₚ (h : Nowₚ (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, -, -, -, -, -, -, x1, x2⟩ := sizesₚ
  obtain ⟨hc, hs⟩ := now_sideₚ h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  have l0 := sideL.leads hc
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 := by
    rcases hs with h | h
    · exact h.1.le
    · have : plc r 1 0 t = lateₚ := congrArg Prod.fst h
      rw [this]; show offs _ (pt _ _ _).1 ≤ 0; rw [offs_pt sideL, neg_zero]
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | ⟨hL, hR, hb, hr, h1, h4⟩ | _
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rw [show plc r 1 0 t = _ from ex] at hc l0
      exact not_cleanₚ ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_farₚ sideL hc l0 rfl (.inr (.inl rfl)) rfl (.inl rfl) hV) hC
    · exact low_cleanₚ (ends_of hL hR) hr h1 h4 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
    · exact low_cleanₚ ⟨endL ⟨by norm_num, by norm_num⟩, endR ⟨by norm_num, by norm_num⟩⟩ (by show -(2 / 3) ≤ Xₚ; linarith) (by linarith) le_rfl (congrArg Prod.fst e) (congrArg Prod.snd e) hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hs with ⟨h1, -⟩ | h
    · exact absurd (hA.2.1 _ _ l0).1.1 (not_le.2 h1)
    · have ex : plc r 1 0 t = lateₚ := congrArg Prod.fst h
      obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne <;> exact hne (congrArg Prod.fst pt_zeroₚ)

/-- **There is no last step in these states.** -/
theorem no_lastₚ (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : Nowₚ (plc r 1 0 t, tgt r 1 0 t))
    (h' : Nowₚ (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (now_sideₚ h).1
  have k := now_quietₚ h
  have k' := now_quietₚ h'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    have e1 : tgt r 1 0 t = lateₚ' := congrArg Prod.snd (k.1 h0)
    have e2 : tgt r 1 0 (t + 1) = lateₚ' := congrArg Prod.snd (k'.1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    exact hne (by rw [e2, ← e1]; exact a2)
  · obtain ⟨a1, -⟩ := hr p hl
    have k2 := k'.2
    simp only at k2
    rw [a1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (k2.2 hb).elim hne fun h => h ht
    · exact hne (k2.1 hb)

end run

/-! ## 5. The looks of the run -/

/-- **One half of a service** under `X` for the colours `κ`: its leader is on the ray of `u`. -/
def Servedₚ (κ : Fin 8 → Fin 3) (X : ℝ) (x : Fin 8 → ℝ × ℝ) (b : ℝ) (l f₁ f₂ f₃ : Fin 8) : Prop :=
  ∃ u s, 0 ≤ s ∧ s ≤ 1 ∧ (u = f₁ ∨ u = f₂ ∨ u = f₃) ∧ x l = onWay b X (sig 8 3 b X (colOf (Equiv.refl _) u) (rk (palette tintₚ) (κ u))) s ∧
    (u ≠ f₁ → (x f₁).2 = row X (rk (palette tintₚ) (κ f₁))) ∧ (u = f₃ → (x f₂).2 = row X (rk (palette tintₚ) (κ f₂))) ∧
    ((x f₁).2 = X ∨ (x f₁).2 = row X (rk (palette tintₚ) (κ f₁))) ∧ ((x f₂).2 = X ∨ (x f₂).2 = row X (rk (palette tintₚ) (κ f₂))) ∧
    ((x f₃).2 = X ∨ (x f₃).2 = row X (rk (palette tintₚ) (κ f₃)))

theorem Servedₚ.lead {κ : Fin 8 → Fin 3} (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (H : Servedₚ κ X x b l f₁ f₂ f₃) : ∃ l u s, Leads x b l ∧ In (Equiv.refl _) b u ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x l = onWay b X (sig 8 (palette tintₚ).card b X (colOf (Equiv.refl _) u) (rk (palette tintₚ) (κ u))) s ∧
    (∀ f, In (Equiv.refl _) b f → |colOf (Equiv.refl _) f - b| < |colOf (Equiv.refl _) u - b| → (x f).2 = row X (rk (palette tintₚ) (κ f))) ∧
    ∀ f, In (Equiv.refl _) b f → (x f).2 = X ∨ (x f).2 = row X (rk (palette tintₚ) (κ f)) := by
  obtain ⟨u, s, s0, s1, hu, h, n1, n2, g1, g2, g3⟩ := H
  obtain ⟨d1, d2, d3⟩ := dists S
  obtain ⟨⟨e1, e2, e3⟩, -⟩ := S.ne
  refine ⟨l, u, s, S.leads hc, S.mem.2 hu, s0, s1, by rw [cardₚ]; exact h, fun f hf hlt => ?_, fun f hf => ?_⟩
  · rcases S.mem.1 hf with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> simp only [d1, d2, d3] at hlt <;>
      first
        | exact n1 e1.symm
        | exact n1 e2.symm
        | exact n2 rfl
        | exact absurd hlt (by norm_num)
  · rcases S.mem.1 hf with rfl | rfl | rfl
    exacts [g1, g2, g3]

theorem post_mkₚ {κ : Fin 8 → Fin 3} (hc : Cells x (Equiv.refl _)) (two : ∃ f g : Fin 8, (f ≠ 0 ∧ f ≠ 7) ∧ (g ≠ 0 ∧ g ≠ 7) ∧ κ f ≠ κ g)
    (HL : Servedₚ κ X x (-(7 / 2)) 0 1 2 3) (HR : Servedₚ κ X x (7 / 2) 7 6 5 4) : Post (Equiv.refl _) tintₚ κ X x := by
  refine ⟨hc, fun j => memₚ _, ?_, fun b hb => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := two
    exact ⟨f, g, fol8.2 hf, fol8.2 hg, h⟩
  · rcases (base8 b).1 hb with rfl | rfl
    exacts [HR.lead sideR hc, HL.lead sideL hc]

section served

variable {κ : Fin 8 → Fin 3} (S : Side b l f₁ f₂ f₃)
include S

/-- The leader waits on the ray of its nearest follower. -/
theorem fit_rayₚ (k1 : κ f₁ = 0) (h : x l = pt b c₁ (X - dep₂)) (h1 : (x f₁).2 = X) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Servedₚ κ X x b l f₁ f₂ f₃ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3, -⟩, -⟩ := more₃
  have p : 0 < c₂ := by linarith
  refine ⟨f₁, c₁ / c₂, by positivity, (div_le_one p).2 m1.le, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rank0ₚ, (sg₁₃ S).1, way_at, h, div_mul_cancel₀ _ p.ne']; rfl

/-- The leader shows rank `3` to its nearest follower. -/
theorem fit_1ₚ (k1 : κ f₁ = 2) (h : x l = pt b c₁ (X - s₁)) (h1 : (x f₁).2 = X) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Servedₚ κ X x b l f₁ f₂ f₃ := by
  refine ⟨f₁, 1, zero_le_one, le_rfl, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rank2ₚ, (sg₁₃ S).2, way_at, h, one_mul, one_mul]

/-- The leader shows rank `3` to the second follower. -/
theorem fit_2ₚ (k1 : κ f₁ = 0) (k2 : κ f₂ = 2) (h : x l = pt b q₀ (X - q₀)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Servedₚ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette tintₚ) (κ f₁)) := by rw [k1, rank0ₚ, r1, h1]
  refine ⟨f₂, 1, zero_le_one, le_rfl, .inr (.inl rfl), ?_, fun _ => e1, fun h => absurd h S.ne.1.2.2, .inr e1, .inl h2, .inl h3⟩
  rw [k2, rank2ₚ, (sg₂₃ S).2, way_at, h, one_mul]

/-- The leader is on the true ray of the third follower. -/
theorem fit_thirdₚ {C D s : ℝ} (hT : Thirdₚ f₃ C D) (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = tintₚ f₃) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = pt b (s * C) (X - s * D)) (h1 : (x f₁).2 = X - 3 / 2)
    (h2 : (x f₂).2 = X - 3 / 2) (h3 : (x f₃).2 = X ∨ (x f₃).2 = row X (rk (palette tintₚ) (tintₚ f₃))) : Servedₚ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette tintₚ) (κ f₁)) := by rw [k1, rank0ₚ, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette tintₚ) (κ f₂)) := by rw [k2, rank0ₚ, r1, h2]
  refine ⟨f₃, s, s0, s1, .inr (.inr rfl), ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, by rw [k3]; exact h3⟩
  rw [k3, hT.sig S, way_at, h]

/-- The leader is on the true ray of the second follower. -/
theorem fit_secondₚ {s : ℝ} (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = pt b (s * c₆) (X - s * (1 / 6))) (h1 : (x f₁).2 = X - 3 / 2)
    (h2 : (x f₂).2 = X - 3 / 2) (h3 : (x f₃).2 = X) : Servedₚ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette tintₚ) (κ f₁)) := by rw [k1, rank0ₚ, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette tintₚ) (κ f₂)) := by rw [k2, rank0ₚ, r1, h2]
  refine ⟨f₂, s, s0, s1, .inr (.inl rfl), ?_, fun _ => e1, fun h => absurd h S.ne.1.2.2, .inr e1, .inr e2, .inl h3⟩
  rw [k2, rank0ₚ, (sg₂₃ S).1, way_at, h]

omit S in
/-- The leader is on its base point. -/
theorem fit_homeₚ (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (h : x l = pt b 0 X) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2) (h3 : (x f₃).2 = X) : Servedₚ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette tintₚ) (κ f₁)) := by rw [k1, rank0ₚ, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette tintₚ) (κ f₂)) := by rw [k2, rank0ₚ, r1, h2]
  refine ⟨f₁, 0, le_rfl, zero_le_one, .inl rfl, ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, .inl h3⟩
  rw [h, pt_zeroₚ]; unfold onWay; exact Prod.ext (by simp) (by simp)

end served

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Destₚ (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) tintₚ i Q → GridStep 1 8 (palette tintₚ) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A follower to whom the rank `k` is shown obeys**, whatever its own colour is: `i` takes the colour `κ i` for its own. -/
theorem look_callₚ (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 3} (T : Post (Equiv.refl _) tintₚ κ X x) {i : Fin 8} {k : ℕ} (k1 : 1 ≤ k) (k3 : k ≤ 3) (hκ : ∀ j, j ≠ i → κ j = tintₚ j)
    (hi : In (Equiv.refl _) b i) (hs : x l = sig 8 3 b X (colOf (Equiv.refl _) i) k) (h0 : (x i).2 = X) : Destₚ x i ((x i).1, row X k) := fun Q s hQ hG => by
  have hc := T.cells
  have hr : row X k < X := by unfold row; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have H : SevenPoor.Called (Equiv.refl _) tintₚ x b i X k := by
    refine ⟨S.base, hi, k1, by rw [cardₚ]; exact k3, ⟨l, S.leads hc, by rw [cardₚ]; exact hs⟩, fun g hg hb => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead b S.base
    have := h5 g hb
    rw [hκ g hg] at this
    exact this
  rw [called_step five8 odd8 hc H (by rw [h0]; exact hr.le) h0.le hQ (T.gate five8 odd8 hκ hQ) hG]
  exact Prod.ext rfl (by simp only; ring)

/-- A follower off its row in the half of `b`. -/
theorem off_inₚ (T : Post (Equiv.refl _) tintₚ tintₚ X x) (S : Side b l f₁ f₂ f₃) {g : Fin 8} (hg : Service.OffRow tintₚ x X g) (ho : Own b (x g).1) : g = f₁ ∨ g = f₂ ∨ g = f₃ :=
  S.mem.1 (in_of S T.cells (S.leads T.cells) (T.near five8 odd8 (S.leads T.cells)).1 hg.1 ho)

theorem sig_ofₚ {C D : ℝ} (S : Side b l f₁ f₂ f₃) (hT : Thirdₚ f₃ C D) (hc : Cells x (Equiv.refl _)) : signalFor tintₚ x b X f₃ = pt b C (X - D) := by
  unfold signalFor
  rw [at_col five8 hc (S.mem.2 (.inr (.inr rfl))).1, cardₚ, hT.sig S]

theorem rowsₚ (S : Side b l f₁ f₂ f₃) : rowOf tintₚ X f₁ = X - 3 / 2 ∧ rowOf tintₚ X f₂ = X - 3 / 2 ∧ rowOf tintₚ X f₃ ≤ X - 5 / 2 := by
  obtain ⟨u2, u3, -⟩ := side_tintsₚ S
  refine ⟨?_, ?_, row_le₃ₚ S X⟩
  · show row X (rk (palette tintₚ) (tintₚ f₁)) = _; rw [u2, rank0ₚ, r1]
  · show row X (rk (palette tintₚ) (tintₚ f₂)) = _; rw [u3, rank0ₚ, r1]

/-- If the two nearer followers are on their rows, only the third one of the half can be off its row. -/
theorem only_thirdₚ (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) tintₚ tintₚ X x) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2) {g : Fin 8} (hg : Service.OffRow tintₚ x X g)
    (ho : Own b (x g).1) : g = f₃ := by
  obtain ⟨a1, a2, -⟩ := rowsₚ (X := X) S
  rcases off_inₚ T S hg ho with rfl | rfl | rfl
  · exact absurd (h1.trans a1.symm) hg.2
  · exact absurd (h2.trans a2.symm) hg.2
  · rfl

theorem off_thirdₚ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (h3 : (x f₃).2 = X) : Service.OffRow tintₚ x X f₃ :=
  ⟨(at_f hc (S.mem.2 (.inr (.inr rfl)))).1, by have := (rowsₚ (X := X) S).2.2; rw [h3]; intro h; linarith⟩

/-- **The leader on the ray of the third follower goes to its signal point**, if the two others of its half are on their rows. -/
theorem look_rayₚ {C D : ℝ} (S : Side b l f₁ f₂ f₃) (hT : Thirdₚ f₃ C D) (T : Post (Equiv.refl _) tintₚ tintₚ X x) {s : ℝ} (s0 : 0 < s) (h : x l = pt b (s * C) (X - s * D)) (h1 : (x f₁).2 = X - 3 / 2)
    (h2 : (x f₂).2 = X - 3 / 2) (h3 : (x f₃).2 = X) : Destₚ x l (pt b C (X - D)) := fun Q s' hQ hG => by
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 tints_threeₚ each_twiceₚ
  have i3 := S.mem.2 (.inr (.inr rfl) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃)
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith [mul_pos s0 hT.pos.1]
  have o3 := off_thirdₚ S hc h3
  refine ((serve_go tm (T.serve five8 odd8 tm) ⟨f₃, o3⟩ hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).2 f₃ s o3 (at_f hc i3).2 s0 ?_ fun g hg ho => only_thirdₚ S T h1 h2 hg ho).trans (sig_ofₚ S hT hc)
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rw [sig_ofₚ S hT hc, way_at, h]

/-- **The leader goes home** when its half is on its rows and the other one is not, or when it is on no ray of a follower off its row. -/
theorem look_returnₚ {C D : ℝ} (S : Side b l f₁ f₂ f₃) (hT : Thirdₚ f₃ C D) (T : Post (Equiv.refl _) tintₚ tintₚ X x) (u0 : 0 < u) (h : x l = pt b u y) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = rowOf tintₚ X f₃ ∨ (X - y) * C ≠ u * D) (todo : ∃ f, Service.OffRow tintₚ x X f) : Destₚ x l (pt b 0 X) := fun Q s' hQ hG => by
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 tints_threeₚ each_twiceₚ
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  rw [pt_zeroₚ]
  refine serve_offₚ tm (T.serve five8 odd8 tm) todo hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG) fun g s hg ho s0 hs => ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · obtain rfl := only_thirdₚ S T h1 h2 hg ho
    rcases h3 with h3 | h3
    · exact hg.2 h3
    · rw [sig_ofₚ S hT hc, way_at, h] at hs
      obtain ⟨e1, e2⟩ := pt_inj S hs
      exact h3 (by rw [e1, e2]; ring)

/-- **The leader on its base point goes to the signal point of the third follower**, if the two others of its half are on their rows and the other leader is strictly inside. -/
theorem look_homeₚ {C D b' : ℝ} {k : Fin 8} (S : Side b l f₁ f₂ f₃) (hT : Thirdₚ f₃ C D) (T : Post (Equiv.refl _) tintₚ tintₚ X x) (h : x l = pt b 0 X) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 3 / 2)
    (h3 : (x f₃).2 = X) (hk : Leads x b' k) (neg : offs b' (x k).1 < 0) : Destₚ x l (pt b C (X - D)) := fun Q s' hQ hG => by
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 tints_threeₚ each_twiceₚ
  have i3 := S.mem.2 (.inr (.inr rfl) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃)
  exact (serve_homeₚ tm (T.serve five8 odd8 tm) hl (h.trans pt_zeroₚ) (unit_ofₚ five8 odd8 T hl hk neg hQ hG) (off_thirdₚ S hc h3) (at_f hc i3).2 fun g hg ho => only_thirdₚ S T h1 h2 hg ho).trans (sig_ofₚ S hT hc)

/-- **A leader strictly inside whose view is not sound breaks**: straight down if all followers are at `0`, level outwards if one is more than `3/4` lower. -/
theorem look_breakₚ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (u0 : 0 < u) (h : x l = pt b u y)
    (blind : ∀ (v : ℝ) (W : GridView 3), Shows tintₚ x l v W → ¬ Sound 8 (palette tintₚ) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < y ∧ y ≤ 3 / 4 → Destₚ x l (pt b u (-8))) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 + 3 / 4 < y) → Destₚ x l (pt b (-(1 / 2)) y)) := by
  have hl := S.leads hc
  have on : offs b (x l).1 = -u := by rw [h, offs_pt S]
  have yy : (x l).2 = y := by rw [h]; rfl
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette tintₚ).card : ℕ) : ℝ) = 3 := by rw [cardₚ]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) tintₚ l Q → GridStep 1 8 (palette tintₚ) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - y) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - y) ∧ BreakAt 1 8 (palette tintₚ).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1
      rw [on] at this; linarith
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      rw [on] at this; linarith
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
      refine ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩)), by rw [← hqw, yy]⟩
    · have := hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five8 hc hj)
      have this : w ≤ (x j).2 - (x l).2 := this
      rwa [yy] at this
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · rw [yy, h]
      refine Prod.ext rfl ?_
      show w - 2 * 3 - 2 + y = -8
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1, yy]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

/-- There is a unique destination, and the robot can turn to it. -/
theorem dest_turnₚ (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Destₚ x i d ∧ Turn tintₚ x i 1 d := by
  have hQ : Sight (lower (x i).2 x) tintₚ i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, tintₚ j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-! ## 6. The look of the last step -/

/-- **The heights at the last step**: a follower is on its row under `Xₚ`, or it is `4`, and `-Xₚ` above its row. -/
theorem late_gapₚ {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (j ≠ 4 ∧ (lateₚ j).2 = row Xₚ (rk (palette tintₚ) (tintₚ j))) ∨ (j = 4 ∧ (lateₚ j).2 = row Xₚ (rk (palette tintₚ) (tintₚ j)) - Xₚ) := by
  have a0 : row Xₚ (rk (palette tintₚ) 0) = Xₚ - 3 / 2 := by rw [rank0ₚ, r1]
  have a1 : row Xₚ (rk (palette tintₚ) 1) = Xₚ - 5 / 2 := by rw [rank1ₚ, r2]
  have a2 : row Xₚ (rk (palette tintₚ) 2) = Xₚ - 7 / 2 := by rw [rank2ₚ, row_3]
  fin_cases j
  · exact absurd rfl hj.1
  · exact .inl ⟨by decide, a0.symm⟩
  · exact .inl ⟨by decide, a0.symm⟩
  · exact .inl ⟨by decide, a2.symm⟩
  · exact .inr ⟨rfl, by show (-(5 / 2) : ℝ) = row Xₚ (rk (palette tintₚ) 1) - Xₚ; rw [a1]; ring⟩
  · exact .inl ⟨by decide, a0.symm⟩
  · exact .inl ⟨by decide, a0.symm⟩
  · exact absurd rfl hj.2

theorem late_leadₚ {β : ℝ} {p : Fin 8} (hp : Leads lateₚ β p) : lateₚ p = (β, Xₚ) ∧ ((β = 7 / 2 ∧ p = 7) ∨ (β = -(7 / 2) ∧ p = 0)) := by
  have h := lead_or late_cellsₚ hp
  refine ⟨?_, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact pt_zeroₚ

theorem late_teamₚ : Team lateₚ tintₚ (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, tints_threeₚ, each_twiceₚ⟩
  rcases late_cellsₚ j with ⟨hb, hw⟩ | h
  · refine .inl ⟨hb, ?_⟩
    have h := (late_leadₚ (show Leads lateₚ _ j from ⟨hb, hw⟩)).1
    rw [h]; unfold Near; rw [sub_self, abs_zero]; norm_num
  · exact .inr h

theorem late_follₚ {j : Fin 8} : Foll 8 (lateₚ j).1 → j ≠ 0 ∧ j ≠ 7 := fun hf =>
  fol8.1 fun hb => late_teamₚ.not_foll ((Settle.lead_iff five8 late_cellsₚ).2 ⟨hb, rfl⟩) hf

theorem late_innerₚ {j : Fin 8} : Inner 8 (lateₚ j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 late_cellsₚ).symm.trans fol8

theorem only_fourₚ : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → tintₚ j = 1 → j = 4 := by decide

theorem own_halfₚ : ¬ Own (-(7 / 2)) (1 / 2 : ℝ) := by unfold Own; norm_num

/-- **What follower `4` reads at the last step**: its own colour and the level `Xₚ`. -/
theorem late_viewsₚ : Views tintₚ lateₚ 4 1 Xₚ := by
  obtain ⟨-, -, -, -, -, -, -, x1, x2⟩ := sizesₚ
  have g : ∀ f, f ≠ 4 → Foll 8 (lateₚ f).1 → gap tintₚ lateₚ Xₚ f = 0 := fun f h3 hf => by
    rcases late_gapₚ (late_follₚ hf) with ⟨-, h⟩ | ⟨h, -⟩
    · unfold gap rowOf; rw [h, sub_self]
    · exact absurd h h3
  have o : (lateₚ 4).2 - row Xₚ (rk (palette tintₚ) 1) = -Xₚ := by
    rw [rank1ₚ, r2]; show (-(5 / 2) : ℝ) - _ = _; ring
  refine ⟨memₚ 1, fun f h3 hf => ?_, ?_⟩
  · rw [g f h3 hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o]
    refine ⟨by rw [abs_of_pos (by linarith)]; linarith, fun _ => ⟨-(7 / 2), 0, sideL.leads late_cellsₚ, by decide, .inr ⟨by linarith, own_halfₚ⟩, fun k k4 hf hc => absurd (only_fourₚ (late_follₚ hf) hc) k4⟩⟩

/-- **The last signal of follower `4`**: to `1/4` above its row, by the rules. -/
theorem late_stepₚ {Q : GridView 3} (hQ : Sight (lower (lateₚ 4).2 lateₚ) tintₚ 4 Q) : GridStep 1 8 (palette tintₚ) Q (lateₚ 4).1 ((lateₚ 4).1, Xₚ + 1 / 4) := by
  obtain ⟨-, -, -, -, -, -, -, x1, x2⟩ := sizesₚ
  have hc := late_cellsₚ
  have tm := late_teamₚ
  have h3 : (lateₚ 4).2 = -(5 / 2) := rfl
  have F3 : Fol (Equiv.refl (Fin 8)) 4 := fol8.2 (by decide)
  have hf3 : Foll 8 (lateₚ 4).1 := foll_of five8 hc F3
  have hv := view_pts hQ
  have o0 : ∀ {b j}, Leads lateₚ b j → offs b (lateₚ j).1 = 0 := fun hl => by rw [(late_leadₚ hl).1, offs_base (ne_zero five8 odd8 hl.1)]
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (lateₚ 4).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (by rw [(late_leadₚ hl).1])
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (lateₚ 4).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [o0 (sideR.leads hc)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact tm.lead_near (show Leads lateₚ b' j from ⟨hb', hw⟩)
  -- the whole view, with the level `Ξ`
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = Xₚ + 5 / 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((lateₚ 4).1, (0 : ℝ)), (1 : Fin 3)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have own : (((lateₚ 4).1, (0 : ℝ)), (1 : Fin 3)) = (((lateₚ 4).1, (lateₚ 4).2 - (-(5 / 2))), tintₚ 4) := Prod.ext (Prod.ext rfl (by rw [h3, sub_self])) (show tintₚ 4 = 1 by decide).symm
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨4, own⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 4
      · subst hj; exact .inl own.symm
      · exact .inr ⟨j, hj, rfl⟩
  have m : ∀ j, (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have ho : ∀ j, j ≠ 0 ∧ j ≠ 7 → (j ≠ 4 ∧ off (palette tintₚ) Ξ (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) = 0) ∨
      (j = 4 ∧ off (palette tintₚ) Ξ (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) = -Xₚ) := fun j hj => by
    have h := late_gapₚ hj
    unfold row at h
    unfold off row
    simp only
    rcases h with ⟨h4, h⟩ | ⟨h4, h⟩
    · exact .inl ⟨h4, by rw [h, hΞ]; ring⟩
    · exact .inr ⟨h4, by rw [h, hΞ]; ring⟩
  have off4 : ∀ {j}, Foll 8 (lateₚ j).1 → off (palette tintₚ) Ξ (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) ≠ 0 → j = 4 := fun {j} hf h =>
    ((ho j (late_follₚ hf)).resolve_left fun h' => h h'.2).1
  have o4 : off (palette tintₚ) Ξ (((lateₚ 4).1, (lateₚ 4).2 - (-(5 / 2))), tintₚ 4) = -Xₚ := ((ho 4 (by decide)).resolve_left fun h => h.1 rfl).2
  have leads : ∀ {b l}, Base 8 b → l ∈ W → Wide l.1.1 b → l.1 = (b, Ξ) ∧ ((b = 7 / 2 ∧ l.2 = 2) ∨ (b = -(7 / 2) ∧ l.2 = 1)) := by
    intro b l hb hl hw
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    obtain ⟨h1, h2⟩ := late_leadₚ (show Leads lateₚ b j from ⟨hb, hw⟩)
    refine ⟨by rw [h1, hΞ]; exact Prod.ext rfl (by show Xₚ - -(5 / 2) = Xₚ + 5 / 2; ring), ?_⟩
    rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [.inl ⟨h, by decide⟩, .inr ⟨h, by decide⟩]
  have calls : Calls 8 (palette tintₚ) W Ξ (((lateₚ 4).1, (lateₚ 4).2 - (-(5 / 2))), tintₚ 4) (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf hcol => ?_, .inr ⟨by rw [o4]; linarith, own_halfₚ⟩⟩
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    obtain rfl := only_fourₚ (late_follₚ hf) (hcol.trans (by decide))
    exact le_rfl
  have only_calls : ∀ {j b}, Foll 8 (lateₚ j).1 → Calls 8 (palette tintₚ) W Ξ (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) b → j = 4 ∧ b = -(7 / 2) := by
    intro j b hf hcl
    obtain rfl := off4 hf (SevenTrueBreaks.calls_off hcl)
    refine ⟨rfl, ?_⟩
    rcases hcl.2.2 with ⟨h, -⟩ | ⟨-, h⟩
    · rw [o4] at h; linarith
    · rcases (base8 b).1 hcl.1 with rfl | rfl
      · exact absurd (by show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num) h
      · rfl
  have small : ∀ q ∈ W, Foll 8 q.1.1 → |off (palette tintₚ) Ξ q| ≤ 1 / 4 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    rcases ho j (late_follₚ hf) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · rw [abs_zero]; norm_num
    · rw [abs_of_pos (by linarith)]; linarith
  -- the gate is open
  have final : InFinal 8 (palette tintₚ) W Ξ := by
    refine ⟨fun q hq hf => ⟨small q hq hf, fun hne => ?_⟩, fun b hb l hl hw => .inr (.inl (leads hb hl hw).1)⟩
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    obtain rfl := off4 hf hne
    refine ⟨fun q' hq' hf' hne' => ?_, ⟨-(7 / 2), _, m 0, (sideL.leads hc).2, by decide, calls⟩, fun b hb l hl hw => ?_⟩
    · obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain rfl := off4 hf' hne'
      rfl
    · obtain ⟨h1, h2⟩ := leads hb hl hw
      have t4 : tintₚ 4 = 1 := by decide
      refine ⟨fun _ hown hcol _ => ?_, fun hlt => ?_, fun _ => .inr h1⟩
      · rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, -⟩
        · rw [h2] at hcol; exact absurd hcol (by decide)
        · exact absurd hown own_halfₚ
      · exfalso
        rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] at hlt <;> exact absurd hlt (by decide)
  have sound : Sound 8 (palette tintₚ) W := by
    refine ⟨fun b hb l hl hw => ?_, Ξ, .inr final⟩
    rw [(leads hb hl hw).1]
    refine ⟨by unfold Near; rw [sub_self, abs_zero]; norm_num, ?_⟩
    unfold Outside
    rw [ite_eq_right (ne_zero five8 odd8 hb), sub_self, mul_zero]
    exact lt_irrefl _
  have gate : Gate 8 (palette tintₚ) Q (lateₚ 4).1 := by
    obtain ⟨f, hf, e⟩ := paint_self (n := 8) (S := W) (K := palette tintₚ) (fun q hq q' hq' h => by
      obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      have h : (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))) : ℝ × ℝ) = ((lateₚ j').1, (lateₚ j').2 - (-(5 / 2))) := h
      have h := (Prod.mk.inj h).1
      have hj : j = j' := by
        have e0 : (lateₚ 0).1 = -(7 / 2) := congrArg Prod.fst pt_zeroₚ
        have e7 : (lateₚ 7).1 = 7 / 2 := congrArg Prod.fst pt_zeroₚ
        have key : ∀ j : Fin 8, (lateₚ j).1 = ((j : ℕ) : ℝ) - 7 / 2 := fun j => by
          fin_cases j
          · rw [show (⟨0, by norm_num⟩ : Fin 8) = 0 from rfl, e0]; norm_num
          · show (-(5 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 7 / 2; norm_num
          · show (-(3 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 7 / 2; norm_num
          · show (-(1 / 2) : ℝ) = ((3 : ℕ) : ℝ) - 7 / 2; norm_num
          · show (1 / 2 : ℝ) = ((4 : ℕ) : ℝ) - 7 / 2; norm_num
          · show (3 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 7 / 2; norm_num
          · show (5 / 2 : ℝ) = ((6 : ℕ) : ℝ) - 7 / 2; norm_num
          · show (lateₚ 7).1 = ((7 : ℕ) : ℝ) - 7 / 2; rw [e7]; norm_num
        rw [key j, key j'] at h
        exact Fin.ext (by exact_mod_cast (sub_left_inj.1 h))
      rw [hj]) (fun q hq => by obtain ⟨j, rfl⟩ := (hI q).1 hq; exact mem_palette tintₚ j) (memₚ 1)
    exact ⟨1, memₚ 1, f, hf, by rw [← hW, e]; exact sound⟩
  -- the reading
  have legit : Legit 8 (palette tintₚ) W Ξ := fun q hq hf b hcl l hl hn => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    obtain ⟨rfl, rfl⟩ := only_calls hf hcl
    rcases (leads baseL hl (wide_of_near hn)).2 with ⟨h, -⟩ | ⟨-, h⟩
    · norm_num at h
    · rw [h]; decide
  have R : Reading 8 (palette tintₚ) W Ξ := by
    refine ⟨⟨⟨⟨_, m 1, foll_of five8 hc (fol8.2 (by decide)), sub_eq_zero.1 ((ho 1 (by decide)).resolve_right fun h => absurd h.1 (by decide)).2⟩, fun q hq hf => ⟨small q hq hf, fun h => ?_⟩,
      fun q hq q' hq' hf hf' b h h' => ?_⟩, fun q hq q' hq' hf hf' h h' => ?_⟩, .inl legit, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain rfl := off4 hf h
      exact ⟨_, calls⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain ⟨rfl, -⟩ := only_calls hf h
      obtain ⟨rfl, -⟩ := only_calls hf' h'
      rfl
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain rfl := off4 hf h
      obtain rfl := off4 hf' h'
      rfl
    · -- under a higher level the followers `1` and `3`, of two colours, are both off their rows
      rintro Ξ' ⟨-, lone⟩ -
      by_contra hlt
      have hlt := not_le.1 hlt
      have up : ∀ j, (j ≠ 0 ∧ j ≠ 7) ∧ j ≠ 4 → off (palette tintₚ) Ξ' (((lateₚ j).1, (lateₚ j).2 - (-(5 / 2))), tintₚ j) ≠ 0 := fun j hj h => by
        have h' := ((ho j hj.1).resolve_right fun h => hj.2 h.1).2
        unfold off row at h h'
        linarith
      have := lone _ (m 1) _ (m 3) (foll_of five8 hc (fol8.2 (by decide))) (foll_of five8 hc (fol8.2 (by decide))) (up 1 (by decide)) (up 3 (by decide))
      exact absurd this (by decide)
  have need : Needs 8 (palette tintₚ) W Ξ (lateₚ 4).1 1 (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf hcol => ?_, _, m 0, congrArg Prod.fst pt_zeroₚ, by decide, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain rfl := only_fourₚ (late_follₚ hf) hcol
      exact le_rfl
    · rw [(leads baseL (m 0) (sideL.leads hc).2).1, rank1ₚ, r2]
      show Ξ ≠ Ξ - 5 / 2
      intro h; linarith
  have rep : Reply 8 (palette tintₚ) W (lateₚ 4).1 1 Ξ ((lateₚ 4).1, Xₚ + 1 / 4) := by
    refine .inr ⟨fun h => h.2 legit, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf hcol => ?_⟩, .inr ⟨?_, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rcases (leads hb hl (wide_of_near hn)).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hlt <;> exact absurd hlt (by decide)
    · rw [(leads hb hl (wide_of_near hn)).1]; exact ⟨rfl, .inl rfl⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      refine sub_eq_zero.1 ((ho j (late_follₚ hf)).resolve_right fun h => hcol ?_).2
      rw [h.1]; decide
    · rintro ⟨b, ⟨hb, -, l, hl, h1, h2, -⟩, hown⟩
      rcases (leads hb hl (wide_of_near (by rw [h1]; unfold Near; rw [sub_self, abs_zero]; norm_num))).2 with ⟨-, h⟩ | ⟨rfl, -⟩
      · rw [h] at h2; exact absurd h2 (by decide)
      · exact own_halfₚ hown
    · rw [rank1ₚ, r2, hΞ]; exact Prod.ext rfl (by simp only; ring)
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F3, .inl ⟨gate, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ', k, ⟨hs, k1, k2, ho, -⟩, -⟩
    rw [(leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hl) (wide_of_near hn)).1] at hs
    have h1 := (sig_point (Ξ := Ξ') five8 odd8 hb (tm.onCol hf3) ho hf3 k1 k2).1
    have h2 : b = (sig 8 (palette tintₚ).card b Ξ' (lateₚ 4).1 k).1 := congrArg Prod.fst hs
    rw [← h2, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (congrArg Prod.fst (late_leadₚ (show Leads lateₚ b j from ⟨hb, hw⟩)).1)
  · rw [hT]; exact ⟨1, memₚ 1, _, hW ▸ R⟩
  · rw [hT]; exact ⟨1, memₚ 1, Ξ, hW ▸ R, hW ▸ rep⟩

/-- **The look of the last step**: follower `4` gives a last signal to the left leader. -/
theorem look_lastₚ : Destₚ lateₚ 4 (1 / 2, Xₚ - 9 / 4) := by
  obtain ⟨d, h1, ⟨Q, -, -, -, -, hQ, -⟩⟩ := dest_turnₚ late_cellsₚ 4
  have h2 := h1 Q _ hQ (late_stepₚ hQ)
  have h3 : ((lateₚ 4).1, Xₚ + 1 / 4 + (lateₚ 4).2) = ((1 / 2 : ℝ), Xₚ - 9 / 4) := Prod.ext rfl (by show Xₚ + 1 / 4 + (-(5 / 2) : ℝ) = _; ring)
  rw [← h2, h3] at h1
  exact h1

/-! ## 7. The looks of the run, one by one -/

theorem r2ₚ (X : ℝ) : row X 2 = X - 5 / 2 := r2 X

theorem row3Lₚ : rowOf tintₚ Xₚ 3 = Xₚ - 7 / 2 := by show row Xₚ (rk (palette tintₚ) (tintₚ 3)) = _; rw [show tintₚ 3 = 2 by decide, rank2ₚ, row_3]

theorem look1ₚ : Destₚ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0) 1 (-(5 / 2), -(7 / 2)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := Function.update tintₚ 1 2) hc ⟨3, 5, by decide, by decide, by decide⟩
    (fit_1ₚ sideL (by decide) from0 rfl rfl rfl)
    (fit_rayₚ sideR (by decide) from0 rfl rfl rfl)
  have h := look_callₚ sideL T (k := 3) (by norm_num) (by norm_num) (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) (from0.trans (sg₁₃ sideL).2.symm) rfl
  rw [row_3, zero_sub] at h
  exact h

theorem look2ₚ : Destₚ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0) 0 (pt (-(7 / 2)) c₁ (-8)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  exact (look_breakₚ sideL hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) (by linarith) rfl fun v W hV => blind_farₚ sideL hc (sideL.leads hc) rfl (.inr (.inl rfl)) rfl (.inl rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith, by linarith⟩

theorem look3ₚ : Destₚ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0) 7 (pt (7 / 2) c₁ (-8)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  exact (look_breakₚ sideR hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) (by linarith) rfl fun v W hV => blind_farₚ sideL hc (sideL.leads hc) rfl (.inr (.inl rfl)) rfl (.inr rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith, by linarith⟩

theorem look4ₚ : Destₚ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0) 0 (pt (-(7 / 2)) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  exact (look_breakₚ sideL hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) (by linarith) rfl fun v W hV => blind_farₚ sideL hc (sideL.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem look5ₚ : Destₚ (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0) 2 (-(3 / 2), -(7 / 2)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := Function.update tintₚ 2 2) hc ⟨3, 5, by decide, by decide, by decide⟩
    (fit_2ₚ sideL (by decide) (by decide) from0 low0 rfl rfl)
    (fit_rayₚ sideR (by decide) from0 rfl rfl rfl)
  have h := look_callₚ sideL T (k := 3) (by norm_num) (by norm_num) (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) (from0.trans (sg₂₃ sideL).2.symm) rfl
  rw [row_3, zero_sub] at h
  exact h

theorem look6ₚ : Destₚ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0) 0 (pt (-(7 / 2)) s₁ (-c₁)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := q₀ / c₁) (by decide) (by decide) (by decide) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₁)), zero_sub]; rfl) low0 low0 (.inl rfl))
    (fit_rayₚ sideR (by decide) from0 rfl rfl rfl)
  have h := look_rayₚ sideL (.inl ⟨by decide, rfl, rfl⟩) T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₁)), zero_sub]; rfl) low0 low0 rfl
  rw [zero_sub] at h
  exact h

theorem look7ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0) 3 (-(1 / 2), -(7 / 2)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul, zero_sub]; rfl) low0 low0 (.inl rfl))
    (fit_rayₚ sideR (by decide) from0 rfl rfl rfl)
  have h := look_callₚ sideL T (k := 3) (by norm_num) (by norm_num) (fun _ _ => rfl) (sideL.mem.2 (by decide)) (from0.trans (sg₃₃ sideL).symm) rfl
  rw [row_3, zero_sub] at h
  exact h

theorem look8ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-s₁)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0) 6 (5 / 2, -(7 / 2)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-s₁)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := Function.update tintₚ 6 2) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul, zero_sub]; rfl) low0 low0 (.inl rfl))
    (fit_1ₚ sideR (by decide) from0 rfl rfl rfl)
  have h := look_callₚ sideR T (k := 3) (by norm_num) (by norm_num) (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₁₃ sideR).2.symm) rfl
  rw [row_3, zero_sub] at h
  exact h

theorem look9ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2))) 7 (pt (7 / 2) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2))) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  exact (look_breakₚ sideR hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) (by linarith) rfl fun v W hV => blind_farₚ sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inr rfl) hV).2 ⟨6, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem look10ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) q₀ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2))) 5 (3 / 2, -(7 / 2)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) q₀ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2))) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := Function.update tintₚ 5 2) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul, zero_sub]; rfl) low0 low0 (.inl rfl))
    (fit_2ₚ sideR (by decide) (by decide) from0 low0 rfl rfl)
  have h := look_callₚ sideR T (k := 3) (by norm_num) (by norm_num) (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₂₃ sideR).2.symm) rfl
  rw [row_3, zero_sub] at h
  exact h

theorem look11ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) 7 (pt (7 / 2) (1 / 6) (-c₆)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul, zero_sub]; rfl) low0 low0 (.inl rfl))
    (fit_thirdₚ sideR (.inr ⟨by decide, rfl, rfl⟩) (s := q₀ / c₆) (by decide) (by decide) (by decide) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₆)), zero_sub]; rfl) low0 low0 (.inl rfl))
  have h := look_rayₚ sideR (.inr ⟨by decide, rfl, rfl⟩) T (s := q₀ / c₆) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₆)), zero_sub]; rfl) low0 low0 rfl
  rw [zero_sub] at h
  exact h

theorem look12ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) 4 (1 / 2, -(5 / 2)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul, zero_sub]; rfl) low0 low0 (.inl rfl))
    (fit_thirdₚ sideR (.inr ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul, zero_sub]; rfl) low0 low0 (.inl rfl))
  have h := look_callₚ sideR T (k := 2) (by norm_num) (by norm_num) (fun _ _ => rfl) (sideR.mem.2 (by decide)) (from0.trans (sg₃₂ₚ sideR).symm) rfl
  rw [r2ₚ, zero_sub] at h
  exact h

theorem look13ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) 0 (pt (-(7 / 2)) (-(1 / 2)) (-c₁)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  exact (look_breakₚ sideL hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) (by linarith) rfl fun v W hV => blind_dropₚ hc rfl rfl rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), by show Xₚ - 3 / 2 + 3 / 4 < -c₁; linarith⟩

theorem look14ₚ : Destₚ (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) 7 (pt (7 / 2) 0 Xₚ) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have e6 : pt (7 / 2) (1 / 6) (-c₆) = pt (7 / 2) (2 * c₆ * c₆) (Xₚ - 2 * c₆ * (1 / 6)) := by
    rw [show 2 * c₆ * c₆ = 1 / 6 by linear_combination 2 * r2, show Xₚ - 2 * c₆ * (1 / 6) = -c₆ by unfold Xₚ; ring]
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := (c₁ + Xₚ) / c₁) (by decide) (by decide) (by decide) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₁)), show Xₚ - (c₁ + Xₚ) = -c₁ by ring]; rfl) rfl rfl (.inl rfl))
    (fit_secondₚ sideR (s := 2 * c₆) (by decide) (by decide) (by linarith) (by linarith) e6 rfl rfl rfl)
  exact look_returnₚ sideR (.inr ⟨by decide, rfl, rfl⟩) T (by norm_num) rfl rfl rfl (.inr fun h => by linarith) ⟨4, off_thirdₚ sideR hc rfl⟩

theorem look15ₚ : Destₚ (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) 0 (pt (-(7 / 2)) s₁ (Xₚ - c₁)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := (c₁ + Xₚ) / c₁) (by decide) (by decide) (by decide) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₁)), show Xₚ - (c₁ + Xₚ) = -c₁ by ring]; rfl) rfl rfl (.inl rfl))
    (fit_homeₚ (by decide) (by decide) rfl rfl rfl rfl)
  exact look_rayₚ sideL (.inl ⟨by decide, rfl, rfl⟩) T (s := (c₁ + Xₚ) / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < c₁)), show Xₚ - (c₁ + Xₚ) = -c₁ by ring]; rfl) rfl rfl rfl

theorem look16ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) 3 (-(1 / 2), Xₚ - 7 / 2) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul]; rfl) rfl rfl (.inl rfl))
    (fit_homeₚ (by decide) (by decide) rfl rfl rfl rfl)
  have h := look_callₚ sideL T (k := 3) (by norm_num) (by norm_num) (fun _ _ => rfl) (sideL.mem.2 (by decide)) ((sg₃₃ sideL).symm) rfl
  rw [row_3] at h
  exact h

theorem look17ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) 0 (pt (-(7 / 2)) 0 Xₚ) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul]; rfl) rfl rfl (.inr row3Lₚ.symm))
    (fit_homeₚ (by decide) (by decide) rfl rfl rfl rfl)
  exact look_returnₚ sideL (.inl ⟨by decide, rfl, rfl⟩) T (by linarith) rfl rfl rfl (.inl row3Lₚ.symm) ⟨4, off_thirdₚ sideR hc rfl⟩

theorem look18ₚ : Destₚ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) 7 (pt (7 / 2) (1 / 6) (Xₚ - c₆)) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have hc : Cells (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2)) (Equiv.refl _) := (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have T := post_mkₚ (κ := tintₚ) hc ⟨1, 3, by decide, by decide, by decide⟩
    (fit_thirdₚ sideL (.inl ⟨by decide, rfl, rfl⟩) (s := 1) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [one_mul, one_mul]; rfl) rfl rfl (.inr row3Lₚ.symm))
    (fit_homeₚ (by decide) (by decide) rfl rfl rfl rfl)
  exact look_homeₚ sideR (.inr ⟨by decide, rfl, rfl⟩) T rfl rfl rfl rfl (sideL.leads hc) (by show offs _ (pt _ _ _).1 < 0; rw [offs_pt sideL]; linarith)

/-! ## 8. The run -/

section run

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Nowₚ`. -/
def Comesₚ (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 each_twiceₚ δ firstₚ first_cellsₚ) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Nowₚ (vis (r.state s))) ∧ Norm tintₚ (r.state N) x y

theorem Comesₚ.move {y : Fin 8 → ℝ × ℝ} {p g : ℝ × ℝ} (a : Comesₚ δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Nowₚ (x', y)) : Comesₚ δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Nowₚ (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Nowₚ) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comesₚ.look {y y' : Fin 8 → ℝ × ℝ} {p : ℝ × ℝ} (a : Comesₚ δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Destₚ x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Nowₚ (x, y')) : Comesₚ δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Nowₚ (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Nowₚ) odd8 tints_threeₚ g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comesₚ.zero (δ : ℝ) : Comesₚ δ firstₚ firstₚ := by
  obtain ⟨r, g, m⟩ := init five8 each_twiceₚ δ firstₚ first_cellsₚ
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .one, m⟩

theorem now_inₚ {u' v' : ℝ} (hu : 0 < u ∧ u < 1 / 3) (hv : -(2 / 3) ≤ v) (hu' : 0 < u' ∧ u' < 1 / 3) (h1 : -2 ≤ h₁) (h4 : -(5 / 2) ≤ h₄) :
    Nowₚ (st (pt (-(7 / 2)) u v) (pt (7 / 2) u' v') h₁ h₂ h₃ h₄ h₅ h₆, st L' R' (-(7 / 2)) h₂' h₃' h₄' h₅' h₆') :=
  .two (inL_pt hu.1 hu.2) (inR_pt hu'.1.le hu'.2) (fun h => by rw [pt_R] at h; simp only at h; linarith [hu'.1]) hv h1 h4

theorem now_homeₚ {v' : ℝ} (hu : 0 < u ∧ u < 1 / 3) (hv : -(2 / 3) ≤ v) (h1 : -2 ≤ h₁) (h4 : -(5 / 2) ≤ h₄) :
    Nowₚ (st (pt (-(7 / 2)) u v) (pt (7 / 2) 0 v') h₁ h₂ h₃ h₄ h₅ h₆, st L' (pt (7 / 2) 0 v') (-(7 / 2)) h₂' h₃' h₄' h₅' h₆') :=
  .two (inL_pt hu.1 hu.2) (inR_pt le_rfl (by norm_num)) (fun _ => .inl rfl) hv h1 h4

theorem now_awayₚ {u' v' w' : ℝ} (hu : 0 < u ∧ u < 1 / 3) (hv : -(2 / 3) ≤ v) (hu' : 0 < u') (h1 : -2 ≤ h₁) (h4 : -(5 / 2) ≤ h₄) :
    Nowₚ (st (pt (-(7 / 2)) u v) (pt (7 / 2) 0 v') h₁ h₂ h₃ h₄ h₅ h₆, st L' (pt (7 / 2) u' w') (-(7 / 2)) h₂' h₃' h₄' h₅' h₆') :=
  .two (inL_pt hu.1 hu.2) (inR_pt le_rfl (by norm_num)) (fun _ => .inr (by rw [pt_R]; show 7 / 2 - u' ≠ 7 / 2; intro h; linarith)) hv h1 h4

/-- Follower `1` is called wrongly for rank `3`; both leaders dive and the left one stops `1` on its row. -/
theorem leg1ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ firstₚ firstₚ) :
    Comesₚ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) (-(7 / 2)) 0 0 0 0 0) :=
    a0.look 1 st_foll.1.1 st_foll.1.1 look1ₚ (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(7 / 2)) 0 0 0 0 0) :=
    a1.look 0 st_ends.1 st_ends.1 look2ₚ (cell_l (endL ⟨by linarith, by linarith⟩)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-s₁)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0) :=
    a2.look 7 st_ends.2 st_ends.2 look3ₚ (cell_r (endR ⟨by linarith, by linarith⟩)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0) :=
    a3.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0) :=
    a4.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  exact a5

/-- Follower `2` is called wrongly for rank `3` and stops on its row. -/
theorem leg2ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0)) :
    Comesₚ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0) :=
    a0.look 0 st_ends.1 st_ends.1 look4ₚ (cell_l (endL ⟨by linarith, by linarith⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) 0 0 0 0 0) :=
    a1.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) q₀ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0) :=
    a2.look 2 st_foll.1.2.1 st_foll.1.2.1 look5ₚ (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) 0 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0) :=
    a3.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0) :=
    a4.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  exact a5

/-- Follower `3` is called truly; its move stops at the level `Xₚ`. -/
theorem leg3ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0)) :
    Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-s₁)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 0) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) o₁ (-q₀)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0) :=
    a0.look 0 st_ends.1 st_ends.1 look6ₚ (cell_l (endL ⟨by linarith, by linarith⟩)) (full' δ _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) 0 0 0 0) :=
    a1.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-dep₂)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 0) :=
    a2.look 3 st_foll.1.2.2 st_foll.1.2.2 look7ₚ (cell_3 _) (way_down' _ hδ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-s₁)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 0) :=
    a3.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  exact a4

/-- The right leader calls `6` wrongly for rank `3`; `6` stops on its row. -/
theorem leg4ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-s₁)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 0)) :
    Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) q₀ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-s₁)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 (-(7 / 2))) :=
    a0.look 6 st_foll.2.2.2 st_foll.2.2.2 look8ₚ (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 0)
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 (-(7 / 2))) :=
    a1.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 (-(7 / 2))) :=
    a2.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) c₁ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 (-(7 / 2))) :=
    a3.look 7 st_ends.2 st_ends.2 look9ₚ (cell_r (endR ⟨by linarith, by linarith⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) q₀ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 0 (-(7 / 2))) :=
    a4.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a6 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) q₀ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2))) :=
    a5.look 5 st_foll.2.2.1 st_foll.2.2.1 look10ₚ (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  exact a6

/-- The right leader calls `5` wrongly for rank `3` and goes to the signal point of `4`. -/
theorem leg5ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) q₀ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2)))) :
    Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2))) :=
    a0.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2))) :=
    a1.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) o₆ (-q₀)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2))) :=
    a2.look 7 st_ends.2 st_ends.2 look11ₚ (cell_r (endR ⟨by linarith, by linarith⟩)) (full' δ _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ 0 (-(7 / 2)) (-(7 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(3 / 2)) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 4 st_foll.2.1 st_foll.2.1 look12ₚ (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a6 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  exact a6

/-- Follower `4` is called truly for rank `2`; the followers sink to the level `Xₚ` and to its rows. -/
theorem leg6ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (-(3 / 2)) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2)))) :
    Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) 0 0 (-(3 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) 0 0 (Xₚ - 3 / 2) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) 0 0 (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ 0 (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.move 4 st_foll.2.1 st_foll.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a6 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.look 0 st_ends.1 st_ends.1 look13ₚ (cell_l (endL ⟨by linarith, by linarith⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  exact a6

/-- The left leader goes level outwards onto the ray of `3` for the level `Xₚ`, the right one goes home, the left one goes to the signal point of `3`. -/
theorem leg7ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2)))) :
    Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) (1 / 6) (-c₆)) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 7 st_ends.2 st_ends.2 look14ₚ (cell_r (endR ⟨by linarith, by linarith⟩)) (full' δ _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_inₚ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_homeₚ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) o₇ (-c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.look 0 st_ends.1 st_ends.1 look15ₚ (cell_l (endL ⟨by linarith, by linarith⟩)) (full' δ _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_homeₚ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) Xₚ (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_homeₚ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.look 3 st_foll.1.2.2 st_foll.1.2.2 look16ₚ (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_homeₚ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  exact a6

/-- Follower `3` is called again, the left leader goes home, the right one goes for `4` again, and `4` ends its move. -/
theorem leg8ₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (a0 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) Xₚ Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)))) :
    Comesₚ δ (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) (-(5 / 2)) (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) (1 / 6) (Xₚ - c₆)) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, ⟨q0, q1⟩, ⟨r0, r1, r2⟩, ⟨d0, d1⟩, ⟨o0, o1⟩, ⟨w0, w1⟩, ⟨z0, z1⟩, x1, x2⟩ := sizesₚ
  have a1 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_homeₚ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a2 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) 0 Xₚ) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 0 st_ends.1 st_ends.1 look17ₚ (cell_l (endL ⟨by linarith, by linarith⟩)) (full' δ _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_homeₚ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a3 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) Xₚ (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) (1 / 6) (Xₚ - c₆)) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.look 7 st_ends.2 st_ends.2 look18ₚ (cell_r (endR ⟨by linarith, by linarith⟩)) (full' δ _ _) (upd _ 0).1.2 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_awayₚ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by linarith) (by linarith))
  have a4 : Comesₚ δ (st (pt (-(7 / 2)) s₁ (Xₚ - c₁)) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) (-(5 / 2)) (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) (1 / 6) (Xₚ - c₆)) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (now_awayₚ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by linarith) (by linarith))
  have a5 : Comesₚ δ (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) 0 Xₚ) (Xₚ - 3 / 2) (Xₚ - 3 / 2) (Xₚ - 7 / 2) (-(5 / 2)) (Xₚ - 3 / 2) (Xₚ - 3 / 2))
      (st (pt (-(7 / 2)) 0 Xₚ) (pt (7 / 2) (1 / 6) (Xₚ - c₆)) (-(7 / 2)) (-(7 / 2)) (Xₚ - 7 / 2) (-(5 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_ptₚ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) .last
  exact a5

/-- **The run up to the last step.** -/
theorem to_stateₚ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comesₚ δ lateₚ lateₚ' :=
  leg8ₚ hδ hδ' (leg7ₚ hδ hδ' (leg6ₚ hδ hδ' (leg5ₚ hδ hδ' (leg4ₚ hδ hδ' (leg3ₚ hδ hδ' (leg2ₚ hδ hδ' (leg1ₚ hδ hδ' (Comesₚ.zero δ))))))))

end run

/-! ## 9. The state of the last step is `Perch` -/

theorem halfLₚ {j : Fin 8} (h : j ∈ halfOf lateₚ (-(7 / 2))) : j = 1 ∨ j = 2 ∨ j = 3 := by
  obtain ⟨h1, h2⟩ := mem_half.1 h
  exact sideL.mem.1 (in_of sideL late_cellsₚ (sideL.leads late_cellsₚ) (near_L ⟨le_rfl, by norm_num⟩) h1 h2)

theorem halfRₚ {j : Fin 8} (h : j ∈ halfOf lateₚ (7 / 2)) : j = 6 ∨ j = 5 ∨ j = 4 := by
  obtain ⟨h1, h2⟩ := mem_half.1 h
  exact sideR.mem.1 (in_of sideR late_cellsₚ (sideR.leads late_cellsₚ) (near_R ⟨le_rfl, by norm_num⟩) h1 h2)

theorem gap_lateₚ {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (j ≠ 4 ∧ gap tintₚ lateₚ Xₚ j = 0) ∨ (j = 4 ∧ gap tintₚ lateₚ Xₚ j = -Xₚ) := by
  rcases late_gapₚ hj with ⟨h4, h⟩ | ⟨h4, h⟩
  · exact .inl ⟨h4, by unfold gap rowOf; rw [h, sub_self]⟩
  · exact .inr ⟨h4, by unfold gap rowOf; rw [h]; ring⟩

section reached

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₚ δ x₀ h₀} {t : ℕ}

/-- **The state is `Perch`**, for the left leader `0` (which is `l`), the right leader `7` (which is `l'`), the follower `4` and the level `Xₚ`. -/
theorem late_perchₚ (ex : plc r 1 0 t = lateₚ) (ey : tgt r 1 0 t = lateₚ') : Perch r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) (4 : Fin 8) Xₚ t := by
  obtain ⟨-, -, -, -, -, -, -, x1, x2⟩ := sizesₚ
  have g4 : gap tintₚ lateₚ Xₚ 4 = -Xₚ := ((gap_lateₚ (j := 4) (by decide)).resolve_left fun h => h.1 rfl).2
  have g4' : gap tintₚ lateₚ' Xₚ 4 = -Xₚ := by
    have h : lateₚ' 4 = lateₚ 4 := st_foll.2.1.trans st_foll.2.1.symm
    unfold gap at g4 ⊢; rw [h]; exact g4
  have rest : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j ≠ 4 → gap tintₚ lateₚ Xₚ j = 0 := fun hj h4 => ((gap_lateₚ hj).resolve_right fun h => h4 h.1).2
  refine ⟨?_, ?_, ?_, fun f hf f4 => ?_, fun f hf f4 => .inl ?_, fun k hk => ?_, .inl (by show tintₚ 0 = tintₚ 4; decide), .inl ?_, ?_, fun _ => .inl (by show tintₚ 4 < tintₚ 7; decide)⟩
  · rw [ex]; exact mem_half.2 (at_f late_cellsₚ (sideR.mem.2 (.inr (.inr rfl))))
  · rw [ex]; rfl
  · rw [ex, ey]
    show 0 < gap tintₚ lateₚ' Xₚ 4 ∧ gap tintₚ lateₚ' Xₚ 4 ≤ gap tintₚ lateₚ Xₚ 4 ∧ gap tintₚ lateₚ Xₚ 4 ≤ 1 / 4
    rw [g4, g4']
    exact ⟨by linarith, le_rfl, by linarith⟩
  · rw [ex] at hf ⊢
    rcases halfRₚ hf with rfl | rfl | rfl
    · show |(5 / 2 : ℝ) - 7 / 2| < |(1 / 2 : ℝ) - 7 / 2|
      rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
    · show |(3 / 2 : ℝ) - 7 / 2| < |(1 / 2 : ℝ) - 7 / 2|
      rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
    · exact absurd rfl f4
  · rw [ex] at hf ⊢
    exact rest (by rcases halfRₚ hf with rfl | rfl | rfl <;> decide) f4
  · rw [ex] at hk ⊢
    rcases halfLₚ hk with rfl | rfl | rfl
    · exact ⟨rest (by decide) (by decide), by show tintₚ 1 ≠ tintₚ 4; decide⟩
    · exact ⟨rest (by decide) (by decide), by show tintₚ 2 ≠ tintₚ 4; decide⟩
    · exact ⟨rest (by decide) (by decide), by show tintₚ 3 ≠ tintₚ 4; decide⟩
  · rw [ex]; rfl
  · rw [ey]; show 0 ≤ offs _ (pt _ _ _).1; rw [offs_pt sideL, neg_zero]

/-- **The companions `5` and `6` of `4` have their targets more than `7/12` below their rows**: this `Perch` is not `Shallow`. -/
theorem not_shallowₚ (ex : plc r 1 0 t = lateₚ) (ey : tgt r 1 0 t = lateₚ') : ¬ SevenLastHomeInPerchThree.Shallow r 1 0 (7 / 2) (4 : Fin 8) Xₚ t := by
  obtain ⟨-, -, -, -, -, -, -, x1, x2⟩ := sizesₚ
  rintro ⟨f, hf, f4, h⟩
  rw [ex] at hf
  have h : rowOf tintₚ Xₚ f - 7 / 12 ≤ (tgt r 1 0 t f).2 := h
  obtain ⟨a1, a2, -⟩ := rowsₚ (X := Xₚ) sideR
  rw [ey] at h
  rcases halfRₚ hf with rfl | rfl | rfl
  · rw [a1] at h
    have h : Xₚ - 3 / 2 - 7 / 12 ≤ -(7 / 2) := h
    linarith
  · rw [a2] at h
    have h : Xₚ - 3 / 2 - 7 / 12 ≤ -(7 / 2) := h
    linarith
  · exact f4 rfl

/-! ## 10. The state is reached from rest -/

/-- The run up to the last look. -/
theorem to_lastₚ {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₚ δ firstₚ first_cellsₚ) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, Nowₚ (vis (r.state s))) ∧
    r.Looks t 4 ∧ vis (r.state t) = (lateₚ, lateₚ') ∧ (vis (r.state (t + 1))).2 4 = (1 / 2, Xₚ - 9 / 4) := by
  obtain ⟨r, N, g, ok, m⟩ := to_stateₚ hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 4) (d := (1 / 2, Xₚ - 9 / 4)) odd8 tints_threeₚ g m (st_foll.2.1.trans st_foll.2.1.symm) look_lastₚ
    (cell_4 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.2.1 (cells_ptₚ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by
    rw [vt']
    exact (st_foll (L := pt (-(7 / 2)) 0 Xₚ) (R := pt (7 / 2) (1 / 6) (Xₚ - c₆)) (h₁ := -(7 / 2)) (h₂ := -(7 / 2)) (h₃ := Xₚ - 7 / 2) (h₄ := Xₚ - 9 / 4) (h₅ := -(7 / 2)) (h₆ := -(7 / 2))).2.1⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact .last

/-- **`Perch` occurs at a first last step after a rest**: eight robots, the three colours `1 0 0 2 | 1 0 0 2`, every least move `0 < δ ≤ 1/50`.  There are an admitted run from idle robots in a frame, `RestRooted` at time `0`, and a time `t` with:
the start is not over up to `t`, so `Opn` holds up to `t`; there is no last step before `t` and there is one at `t`; at `t` both leaders are on their base columns, the target of the right one is strictly inside; `Xₚ = -√3/9` is read, and no
foreign colour; and `Perch` holds.  The heights of the leaders are `Low` with `H = 1`.  Nothing here says that the start is never over. -/
theorem perch_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₚ δ firstₚ first_cellsₚ) (t : ℕ),
    (EAdmitted (axesAt δ) (SevenNotRich.team five8 tintₚ each_twiceₚ firstₚ first_cellsₚ).1 r ∧ Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 ∧ IsFrame 8 1 0 (Finset.univ.image (points firstₚ)) ∧
      (plc r 1 0 0 = firstₚ ∧ tgt r 1 0 0 = firstₚ) ∧ SevenLastOutsideOld.RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 ∧ Low r 1 0 1 0 7) ∧
    ((∀ s ≤ t, ¬ Over r 1 0 s) ∧ SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t) ∧
    (palette tintₚ).card = 3 ∧ (plc r 1 0 t = lateₚ ∧ tgt r 1 0 t = lateₚ') ∧
    ((plc r 1 0 t 0).1 = -(7 / 2) ∧ (plc r 1 0 t 7).1 = 7 / 2 ∧ offs (7 / 2) (tgt r 1 0 t 7).1 < 0) ∧
    (SevenLooseCut.Called r 1 0 t 4 ∧ tgt r 1 0 (t + 1) 4 = (1 / 2, Xₚ - 9 / 4)) ∧ Reads r 1 0 t Xₚ ∧ ¬ Foreign r 1 0 Xₚ t ∧ Perch r 1 0 (-(7 / 2)) (7 / 2) 0 7 (4 : Fin 8) Xₚ t := by
  obtain ⟨⟨⟨c0, c1⟩, s0, s1⟩, -, -, ⟨d0, d1⟩, -, -, -, x1, x2⟩ := sizesₚ
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := to_lastₚ hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 tints_threeₚ hδ hr
  have hF := (framed_points five8 first_cellsₚ).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 4 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Nowₚ (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = lateₚ := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = lateₚ' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 4 = (1 / 2, Xₚ - 9 / 4) := (congrArg (fun q => q.2 4) (V (t + 1) htN)).trans vt'
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads late_cellsₚ)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or late_cellsₚ h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_openₚ (nw s h)
  have e0 : plc r 1 0 0 = firstₚ := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t := ⟨D, hF, no⟩
  have f0 : tgt r 1 0 0 = firstₚ := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => no_lastₚ (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 ∧ offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show firstₚ 0 = _ from st_ends.1, offs_pt sideL]; linarith, by rw [show firstₚ 7 = _ from st_ends.2, offs_pt sideR]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  have low : Low r 1 0 1 0 7 := by
    refine ⟨zero_le_one, fun g => ?_⟩
    rw [e0]
    have hg : -s₁ ≤ (firstₚ g).2 := by
      by_cases h0 : g = 0
      · subst h0; exact le_rfl
      by_cases h7 : g = 7
      · subst h7; show -s₁ ≤ -dep₂; linarith
      · have : (firstₚ g).2 = 0 := by fin_cases g <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h7
        rw [this]; linarith
    constructor
    · show -s₁ ≤ _; linarith
    · show -dep₂ ≤ _; linarith
  have home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β := fun β p hp => by
    rw [xt] at hp ⊢
    rw [(late_leadₚ hp).1]
  have hm := home _ _ (D.lead t)
  have hm' := home _ _ (D.lead' t)
  have inw : offs (7 / 2) (tgt r 1 0 t 7).1 < 0 := by
    rw [yt]; show offs _ (pt _ _ _).1 < 0; rw [offs_pt sideR]; norm_num
  have C : SevenLooseCut.Called r 1 0 t 4 := by
    refine ⟨by rw [xt]; exact late_innerₚ.2 (by decide), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : Xₚ - 9 / 4 = -(5 / 2) := congrArg Prod.snd h
    linarith
  have R : Reads r 1 0 t Xₚ := .inl ⟨4, (1 : Fin 3), C, by rw [xt]; exact late_viewsₚ⟩
  have own : ¬ Foreign r 1 0 Xₚ t := by
    rintro ⟨i, a, ⟨hi, -⟩, -, -, h⟩
    rw [xt] at hi h
    have h : 1 / 2 < |gap tintₚ lateₚ Xₚ i| := h
    rcases gap_lateₚ (late_innerₚ.1 hi) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
    · rw [abs_zero] at h; norm_num at h
    · rw [abs_of_pos (by linarith)] at h; linarith
  exact ⟨r, t, ⟨hr, D, hF, ⟨e0, f0⟩, K, low⟩, ⟨no, O, nl, .inl ⟨4, C, home⟩⟩, cardₚ, ⟨xt, yt⟩, ⟨hm, hm', inw⟩, ⟨C, zt⟩, R, own, late_perchₚ xt yt⟩

/-- **`Perch` in this state is no counterexample to the start**: every run of this team from this start that has this state at a first last step is over in time, if there are enough epochs after `t`.  From
`SevenLastHomeInAllOld.over_or_perchShallow`, for `Perch` is not `Shallow` here.  The epochs are those of that theorem, with `H = 1`. -/
theorem perch_over_laterₚ {N J T : ℕ} (D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7) (hF : IsFrame 8 1 0 (Finset.univ.image (points x₀))) (hH : Low r 1 0 1 0 7) (hN : 28 + 2 * δ ≤ N * δ) (hJ : 35 ≤ J * δ)
    (K : SevenLastOutsideOld.RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0) (first : ∀ v < t, ¬ LastStep r 1 0 v) (ex : plc r 1 0 t = lateₚ) (ey : tgt r 1 0 t = lateₚ')
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + SevenLastManyEightRest.restEpochs J N) t T) : ∃ v ≤ T, Over r 1 0 v := by
  have card : ((palette (SevenNotRich.team five8 tintₚ each_twiceₚ x₀ h₀).1.col).card : ℝ) = 3 := by
    show ((palette tintₚ).card : ℝ) = 3; rw [cardₚ]; norm_num
  have home : (plc r 1 0 t 0).1 = -(7 / 2) := by rw [ex]; exact congrArg Prod.fst pt_zeroₚ
  have home' : (plc r 1 0 t 7).1 = 7 / 2 := by rw [ex]; exact congrArg Prod.fst pt_zeroₚ
  have inw : offs (7 / 2) (tgt r 1 0 t 7).1 < 0 := by
    rw [ey]; show offs _ (pt _ _ _).1 < 0; rw [offs_pt sideR]; norm_num
  refine (SevenLastHomeInAllOld.over_or_perchShallow D le_rfl hF hH (N := N) (J := J) (by rw [card, div_one]; linarith) (by rw [card, div_one]; linarith) K (Nat.zero_le t) (fun v _ h => first v h) hE hE' home home' inw
    (late_perchₚ ex ey)).resolve_right fun h => not_shallowₚ ex ey h.1

end reached

end SevenLastHomeInPerchReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
