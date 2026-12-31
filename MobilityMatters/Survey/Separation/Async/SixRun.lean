module

public import MobilityMatters.Survey.Separation.Async.RevisedSix
public import MobilityMatters.Survey.Separation.Async.ThreeKeep
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Sixth revision for `separation/async`: the start in stretches, and `StartLength` from two statements

Hub task 7102.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised (sixth) program**
(`Async/RevisedSix.lean`, task 7047), never the algorithm as printed: nothing here says anything about the printed one.
No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| ours, on p. 187: the frame stays | `p2_frame : P2_frame`; `cell_run`, `leads_run` | PROVED, no further hypothesis |
| ours: `Sound` does not depend on the level from which heights are counted | `sound_down` | PROVED |
| ours: one *Look* in a frame, in folded units | `look_dest`, `look_cases`, `step_units` | PROVED |
| ours: the target of a break is `κ + 1` below all followers | `break_low`, `quiet_grid` | PROVED |
| ours: a *Look* in an unsound view never raises the leader, and it costs height | `quiet_look` | PROVED (admitted run from a frame, `5 ≤ n`, two colours) |
| ours: rule C on a level row that is not equidistant, and rule E, keep the height of a leader | `home_level` | PROVED (same) |
| ours: a stretch without a sound *Look* of one leader is short | `QuietEnds` | REFUTED: `not_quietEnds` in `Async/SixQuiet.lean` (task 7111) |
| ours: a stretch without an unsound *Look* of any leader is short | `SoundEnds` | STATED ONLY, tested, not decided (task 7112 was cancelled) |
| ours: the start is over in time, `StartLength` | `start_length_of` | PROVED (CONDITIONAL: `QuietEnds`, `SoundEnds`); of no use, since `QuietEnds` and `StartLength` are false (`not_startLength` in `Async/SixLength.lean`) |

## The gap: homecomings by rule C

**This was the plan, and it fails**: `QuietEnds` is false.  `Returns` does not count a leader that rule C leads home on a
level row and that then breaks again.  The plan was to give these homecomings no count of their own.  Cut the start into stretches of `C (⌈h/δ⌉ + ⌈w/δ⌉)` epochs, `24 n + 84` of them.  If the start is not over,
then in every stretch some leader looks in an unsound view (`SoundEnds`), and every leader looks in a sound one
(`QuietEnds`).  One base has half of the stretches with an unsound *Look*, and in every second one of them its leader begins a
break and later finds its view sound: `6 n + 21` *returns*, one more than `StartLength` allows.  This is `start_length_of`.

So all homecomings between two sound *Looks* are inside one stretch, and `QuietEnds` speaks about it.  Why a stretch was
expected to be short although `l` may come home there many times: a break goes down, and rule C does not lift.  By `quiet_look` every
unsound *Look* of `l` that is not already `κ + 1` below all followers costs at least `δ / (2 α)` units of height, and by
`home_level` a homecoming gives nothing back.  **Where it
breaks down**: there is no bound for how far the followers go down in the meantime.  When both leaders stand at `1/2` on one
height for a moment, a follower takes rule E and goes down to them, and the leaders break again below it.  This repeats for
ever, with no homecoming and no sound *Look* (`Endless.endless_run` in `Async/SixLength.lean`).

## Tests: they did not find the counterexample

**The searches below missed the run that refutes `QuietEnds` and `StartLength`**; they are kept as a record.

C++ programs with the rule transcribed from the Lean text, **doubles, tolerance `10⁻⁷`, not exact arithmetic, random and not
complete**.  Populations of 48 or 64 states; survivors are copied after every epoch, so an epoch is a real one.  A move ends
after at least `δ` (also exactly at `δ`), at heights, rows, rays and abscissae of signal points, and is seen anywhere on
its way.  Old targets are made by up to 60 events of a run before a stretch begins.

* **Control**: the cycle of task 7043 for `n = 5` was replayed on the fifth rule, step by step: the same state after every
  round, never over.  It was replayed, not found again by the random search.
* **Whole starts**, `n = 5, …, 8`, two to four colours, about `1.4·10⁵`: over after at most 18 epochs.
* **`QuietEnds`**, `n = 5, …, 10`, two to five colours, `δ` from `0.04` to `100` spacings, about `4·10⁵` stretches: over after
  at most 17 epochs, with at most 4 homecomings of the leader.
* **`SoundEnds`**, the same sizes, about `4·10⁵` stretches: over after at most 7 epochs.
* **No stuck state**: `2.1·10⁷` idle states; in each of the `670809` in which nobody moves the start is over.
* In all these runs no follower was more than `κ + 1/2` below the lowest place or target at the beginning.  This is not
  so in general (`Endless.endless_run`).
* **Cut off** at 398 epochs for a stretch, never met.  Not tested: `n > 10`.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Length

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## Heights may be counted from any level -/

section shift

variable {m n : ℕ} {K : Finset (Fin m)} {S : GridView m} {b Ξ : ℝ}

/-- The same places, heights counted from `v`. -/
def down (v : ℝ) (S : GridView m) : GridView m := S.image fun q => ((q.1.1, q.1.2 - v), q.2)

theorem all_down (v : ℝ) {p : (ℝ × ℝ) × Fin m → Prop} :
    (∀ q ∈ down v S, p q) ↔ ∀ q ∈ S, p ((q.1.1, q.1.2 - v), q.2) := by
  simp only [down, Finset.forall_mem_image]

theorem ex_down (v : ℝ) {p : (ℝ × ℝ) × Fin m → Prop} :
    (∃ q ∈ down v S, p q) ↔ ∃ q ∈ S, p ((q.1.1, q.1.2 - v), q.2) := by
  simp only [down, Finset.exists_mem_image]

theorem row_down (v : ℝ) (k : ℕ) : row (Ξ - v) k = row Ξ k - v := by unfold row; ring

theorem off_down (v x y : ℝ) (c : Fin m) : off K (Ξ - v) ((x, y - v), c) = off K Ξ ((x, y), c) := by
  unfold off; rw [row_down]; ring

theorem right_down (v x y : ℝ) (c : Fin m) : Right K (Ξ - v) ((x, y - v), c) ↔ Right K Ξ ((x, y), c) := by
  unfold Right; rw [row_down]; exact sub_left_inj

theorem good_down (v x y : ℝ) (c : Fin m) : Good K (Ξ - v) ((x, y - v), c) ↔ Good K Ξ ((x, y), c) := by
  unfold Good; rw [right_down]; exact or_congr sub_left_inj Iff.rfl

theorem sigOf_fst (v x y : ℝ) (c : Fin m) :
    (sigOf n K b (Ξ - v) ((x, y - v), c)).1 = (sigOf n K b Ξ ((x, y), c)).1 := rfl

theorem sigOf_snd (v x y : ℝ) (c : Fin m) :
    (sigOf n K b (Ξ - v) ((x, y - v), c)).2 = (sigOf n K b Ξ ((x, y), c)).2 - v := by unfold sigOf sig; ring

theorem reach_down (v x y : ℝ) : Reach n K (down v S) b (Ξ - v) (x, y - v) ↔ Reach n K S b Ξ (x, y) := by
  unfold Reach
  simp only [ex_down, all_down, right_down, sigOf_fst, sigOf_snd, sub_sub_sub_cancel_right, Prod.mk.injEq, sub_left_inj]

theorem descends_down (v x y : ℝ) (c : Fin m) :
    Descends n K (down v S) (Ξ - v) ((x, y - v), c) ↔ Descends n K S Ξ ((x, y), c) := by
  unfold Descends
  simp only [ex_down, row_down, sub_lt_sub_iff_right, Prod.ext_iff, sigOf_fst, sigOf_snd, sub_left_inj]

theorem placed_down (v x y : ℝ) (c : Fin m) :
    Placed n K (down v S) b (Ξ - v) ((x, y - v), c) ↔ Placed n K S b Ξ ((x, y), c) := by
  unfold Placed
  simp only [ex_down, right_down]

theorem closest_down (v x y : ℝ) (c : Fin m) :
    Closest n (down v S) ((x, y - v), c) b ↔ Closest n S ((x, y), c) b := by
  unfold Closest
  simp only [all_down]

theorem calls_down (v x y : ℝ) (c : Fin m) :
    Calls n K (down v S) (Ξ - v) ((x, y - v), c) b ↔ Calls n K S Ξ ((x, y), c) b := by
  unfold Calls
  simp only [closest_down, off_down]

theorem callsOwn_down (v x y : ℝ) (c : Fin m) :
    CallsOwn n K (down v S) (Ξ - v) ((x, y - v), c) ↔ CallsOwn n K S Ξ ((x, y), c) := by
  unfold CallsOwn
  simp only [ex_down, calls_down]

theorem inTurn_down (v x y : ℝ) (c : Fin m) :
    InTurn n K (down v S) (Ξ - v) ((x, y - v), c) ↔ InTurn n K S Ξ ((x, y), c) := by
  unfold InTurn
  simp only [all_down, off_down, closest_down, placed_down, sub_left_inj, Prod.ext_iff]

theorem leadPlace_down (v x y : ℝ) (c : Fin m) :
    LeadPlace n K (down v S) b (Ξ - v) ((x, y - v), c) ↔ LeadPlace n K S b Ξ ((x, y), c) := by
  unfold LeadPlace
  simp only [all_down, ex_down, off_down, right_down, calls_down, placed_down, reach_down, row_down, Prod.mk.injEq,
    sub_left_inj, sub_le_sub_iff_right]

/-- **Sound places stay sound if the heights are counted from another level.** -/
theorem sound_down (v : ℝ) (h : Sound n K S) : Sound n K (down v S) := by
  obtain ⟨h1, Ξ, h⟩ := h
  refine ⟨fun b hb => (all_down v).2 fun l hl hw => h1 b hb l hl hw, Ξ - v, h.imp ?_ ?_⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨?_, (all_down v).2 fun q hq hf => ?_, fun b hb => (all_down v).2 fun l hl hw => ?_⟩
    · obtain ⟨q, hq, q', hq', h5⟩ := h2
      exact (ex_down v).2 ⟨q, hq, (ex_down v).2 ⟨q', hq', h5⟩⟩
    · exact (h3 q hq hf).imp (good_down ..).2 (descends_down ..).2
    · exact (reach_down ..).2 (h4 b hb l hl hw)
  · rintro ⟨h2, h3⟩
    refine ⟨(all_down v).2 fun q hq hf => ?_, fun b hb => (all_down v).2 fun l hl hw => ?_⟩
    · rw [off_down]
      obtain ⟨h4, h5⟩ := h2 q hq hf
      refine ⟨h4, fun h => ?_⟩
      obtain ⟨h6, h7, h8⟩ := h5 h
      exact ⟨(all_down v).2 fun q' hq' hf' h9 => h6 q' hq' hf' (by rwa [off_down] at h9), (callsOwn_down ..).2 h7,
        (inTurn_down ..).2 h8⟩
    · exact (leadPlace_down ..).2 (h3 b hb l hl hw)

end shift

/-! ## The break rule: every break aims at least `κ + 1` below all followers -/

section rules

variable {n m : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b σ : ℝ} {t : ℝ × ℝ}
variable {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {i : Fin n}

/-- **The target of a break** for a leader at height `0`: never above it, at least `κ + 1` below every follower, and if the
abscissa changes, then the target has the height of the leader or it is at least `2` lower. -/
theorem break_low (h : BreakMove σ n K.card Q b u t) :
    t.2 ≤ 0 ∧ (∀ q ∈ tidy n Q, Foll n q.1.1 → t.2 + K.card + 1 ≤ q.1.2) ∧ (t.1 = u ∨ t.2 = 0 ∨ t.2 ≤ -2) := by
  have h0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨w, ⟨-, hw⟩, ⟨-, l, -, ⟨_, -, -, -, -, h3, h4⟩, rfl⟩ | ⟨-, ⟨h1, h⟩ | ⟨h1, h⟩⟩⟩ := h
  · exact ⟨h3.le, fun q hq hf => by have := hw q hq hf; show l.1.2 + K.card + 1 ≤ _; linarith, .inl rfl⟩
  · have e : t.2 = 0 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    rw [e]
    exact ⟨le_rfl, fun q hq hf => by have := hw q hq hf; linarith, .inr (.inl rfl)⟩
  · have e : t.2 = w - 2 * K.card - 3 - n := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    rw [e]
    rw [not_le] at h1
    exact ⟨by linarith, fun q hq hf => by have := hw q hq hf; linarith, .inr (.inr (by linarith))⟩

theorem grid_leader (hn : 5 ≤ n) (hl : Leads x b i) (hs : GridStep σ n K Q (x i).1 t) :
    LeaderStep σ n K Q b (x i).1 t := by
  rcases hs with ⟨h, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl.2 (h b hl.1)
  · rwa [wide_unique hn hl.1 hb' hl.2 hw']

/-- The places of all robots, seen from the robot `i` that takes `a` for its own colour. -/
theorem sight_insert (v : ℝ) (hQ : Sight (lower v x) col i Q) (h0 : (x i).2 = v) (a : Fin m) :
    insert (((x i).1, 0), a) Q = down v (Finset.univ.image fun j => (x j, if j = i then a else col j)) := by
  ext q
  unfold down
  rw [Finset.mem_insert, hQ, Finset.image_image, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      simp only [Function.comp, ite_true, h0, sub_self]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simp only [Function.comp, hj, ite_false]; rfl
  · rintro ⟨j, -, rfl⟩
    by_cases hj : j = i
    · subst hj; left; simp only [Function.comp, ite_true, h0, sub_self]
    · right; refine ⟨j, hj, ?_⟩; simp only [Function.comp, hj, ite_false]; rfl

/-- **A leader whose view is sound for no own colour**: its target is that of a break. -/
theorem quiet_grid (hn : 5 ≤ n) {v : ℝ} (hQ : Sight (lower v x) col i Q) (h0 : (x i).2 = v) (hl : Leads x b i)
    (hs : GridStep σ n (palette col) Q (x i).1 t)
    (hno : ¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))) :
    t.2 ≤ 0 ∧ (∀ f, Inner n (x f).1 → t.2 + v + (palette col).card + 1 ≤ (x f).2) ∧
      (t.1 = (x i).1 ∨ t.2 = 0 ∨ t.2 ≤ -2) := by
  rcases grid_leader hn hl hs with ⟨⟨a, ha, hS⟩, -⟩ | ⟨-, ht⟩
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [sight_insert v hQ h0] at hS
    have h := sound_down (-v) hS
    have e : ∀ S : GridView m, down (-v) (down v S) = S := fun S => by
      unfold down
      rw [Finset.image_image]
      refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
      show (((q.1.1, q.1.2 - v - -v), q.2) : (ℝ × ℝ) × Fin m) = q
      rw [sub_neg_eq_add, sub_add_cancel]
    rwa [e] at h
  · obtain ⟨h1, h2, h3⟩ := break_low ht
    refine ⟨h1, fun f hf => ?_, h3⟩
    have hfi : f ≠ i := fun h => hf b hl.1 (by rw [h]; exact hl.2)
    have := h2 _ (inner_tidy (hQ.mem hfi) hf) hf.foll
    change t.2 + _ + 1 ≤ (x f).2 - v at this
    linarith

end rules

/-! ## One event of a run of the sixth revision -/

theorem rule_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Two.Uneven n p ∧ Line (p i) O D) ∨ (¬ Two.Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧
          Sel (∃ α c, IsFrame n α c (Finset.univ.image p)) (Sink (p i) O D) (Rise (p i) O D))) := by
  have hK : ¬ (pal O).card ≤ 1 := by
    rw [hv.pal_iff]; obtain ⟨a, b, hab⟩ := h2; exact fun h => hab (h a b)
  have hs : ¬ Shared (p i) O := by
    rw [hv.shared]; rintro ⟨a, b, hab, e⟩; exact hab (hx e)
  have h3 : ¬ O.card = 3 := by have := hv.card; omega
  have hu : (AllRow (p i) O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos (p i) O)) ↔ Two.Uneven n p := by
    rw [hv.row, hv.card, hv.pos_eq]; rfl
  unfold Step at h
  rw [hu, hv.card, hv.pos_eq] at h
  simpa only [Sel, hK, hs, h3, false_and, not_false_eq_true, true_and, false_or] using h

section plane

variable {w : SepWorld} {α c : ℝ} {p g : Fin w.1.n → P} {e : Fin w.1.n ≃ Fin w.1.n}

/-- **The grid rules in folded units, heights from the robot that looks**: any frame, no complete break. -/
theorem step_units (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hα : 0 < α)
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p) (hB : ¬ Broken w.1.n α c (Finset.univ.image p))
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  have hFr : Framed α c p p := ⟨hα, e, fun i => ⟨he i, he i⟩⟩
  have hF := hFr.isFrame
  have hin : InFrame w.1.n α c (Finset.univ.image p) := ⟨hF, hB⟩
  have hx := hFr.inj hn
  have hinj : Function.Injective p := fun a b e => hx (congrArg (fun q : P => q 0) e)
  have hO : O = othersOf (fun j => (p j, w.1.col j)) i := by
    ext q
    rw [hv.mem, (Two.viewOf hinj w.2.2.2 i).mem]
  have hsc : Scene (p i) (w.1.col i) O := by rw [hO]; exact scene_of_world w.2 hinj i
  rcases rule_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, -⟩⟩
  · exact absurd hu hun
  swap
  · exact absurd ⟨α, c, hin⟩ hno
  obtain ⟨α', c', hin', s, hs, hu⟩ := hG
  rw [hv.card, hv.pos_eq] at hin'
  obtain ⟨rfl, rfl⟩ := frame_same hn hF hin'.1
  rw [hv.card] at hs hu
  have hK : pal O = palette w.1.col := by
    ext k
    constructor
    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
      exact mem_palette _ j
    · intro hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      by_cases hj : j = i
      · obtain ⟨j', hj', hc⟩ := w.2.2.2 j
        exact Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨j', hj ▸ hj', rfl⟩, hc⟩
      · exact Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨j, hj, rfl⟩, rfl⟩
  rw [hK] at hs
  have low : ∀ j, lower (shape w.1.n α' c' p i).2 (shape w.1.n α' c' p) j = spot w.1.n α' c' (p i 1) (p j) := by
    intro j
    unfold lower shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  have hcell : FCol w.1.n (e i) s.1 := by
    have hfa := facts hsc (by rw [hv.card]; exact hn) (α := α') (c := c')
      (by rw [hv.card, hv.pos_eq]; exact hF)
    rw [hv.card, hK] at hfa
    exact gridStep_cell hσ hfa (he i) hs
  have eD : spot w.1.n α' c' (p i 1) D = s := by
    have h0 : (D 0 - c') / α' = unfold w.1.n s.1 := congrArg Prod.fst hu
    have h1 : (D 1 - p i 1) / α' = s.2 := congrArg Prod.snd hu
    unfold spot
    rw [h0, h1, fold_unfold hn (e i).isLt hcell]
  refine ⟨view w.1.n α' c' (p i 1) O, s, fun q => ?_, hs, eD, ?_⟩
  · unfold view
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q').1 hq'
      exact ⟨j, hj, Prod.ext (low j).symm rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, (hv.mem _).2 ⟨j, hj, rfl⟩, Prod.ext (low j).symm rfl⟩
  · have : fold w.1.n ((D 0 - c') / α') = s.1 := congrArg Prod.fst eD
    rw [this]; exact hcell

/-- **The three kinds of a *Look* in a frame**: rule C on a level row, the grid rules, or a complete break. -/
theorem look_cases (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hα : 0 < α)
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α))) {i : Fin w.1.n} {σ : ℝ}
    {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O) (hσ : σ = 1 ∨ σ = -1) (hD : Step σ (p i) O D) :
    FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) ∧
    ((Two.Uneven w.1.n p ∧ D 1 = p i 1) ∨ (¬ Two.Uneven w.1.n p ∧ ¬ Broken w.1.n α c (Finset.univ.image p)) ∨
      (Broken w.1.n α c (Finset.univ.image p) ∧ D 0 = p i 0 ∧ (∃ j, D 1 = p j 1) ∧ ∀ j, D 1 ≤ p j 1)) := by
  have hFr : Framed α c p p := ⟨hα, e, fun i => ⟨he i, he i⟩⟩
  have hx := hFr.inj hn
  by_cases hun : Two.Uneven w.1.n p
  · rcases rule_cases hn hv h2 hx hD with ⟨-, hL⟩ | ⟨hu, -⟩
    · obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hun.1
      obtain ⟨hD1, a, ha, b, hb, hab, s, hs, hD0⟩ := hL
      rw [hv.pos_eq] at ha hb hab hs
      obtain rfl := hk.spot hn hab ha hb hs
      refine ⟨?_, .inl ⟨hun, hD1⟩⟩
      rcases hD0 with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e']
      · exact he i
      · exact row_places hn hα he hk i
    · exact absurd hun hu
  by_cases hB : Broken w.1.n α c (Finset.univ.image p)
  · rcases rule_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨⟨α', c', hF', hB'⟩, -⟩ | ⟨-, ⟨-, hR⟩ | ⟨hno, -⟩⟩⟩
    · exact absurd hu hun
    · obtain ⟨rfl, rfl⟩ := frame_same hn hFr.isFrame hF'
      exact absurd hB hB'
    · obtain ⟨h1, ⟨q, hq, hq1⟩, h3⟩ := hR
      rw [hv.pos_eq] at hq h3
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨by rw [h1]; exact he i, .inr (.inr ⟨hB, h1, ⟨j, hq1⟩,
        fun j => h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)⟩
    · exact absurd ⟨α, c, hFr.isFrame⟩ hno
  · obtain ⟨-, -, -, -, -, h⟩ := step_units hn h2 hα he hv hσ hun hB hD
    exact ⟨h, .inr (.inl ⟨hun, hB⟩)⟩

end plane

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **What a robot aims at after a *Look***: with the minimum move, a point of its way to the destination of the rules. -/
theorem stop_dest {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), (σ = 1 ∨ σ = -1) ∧
      NonRigidMove δ (p i) D (Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i) ∧
      Two.ViewOf p w.1.col i O ∧ Step σ (p i) O D := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (Two.stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  exact ⟨_, _, _, hσ, hmv, Two.viewOf hp w.2.2.2 i, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

/-- **A *Look* of robot `i`**: its new target, with the minimum move. -/
theorem look_dest (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} {i : Fin w.1.n}
    (hp : Function.Injective (r.posAt t)) (hl : r.Looks t i) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), (σ = 1 ∨ σ = -1) ∧
      NonRigidMove δ (r.posAt t i) D (aimAt r (t + 1) i) ∧ Two.ViewOf (r.posAt t) w.1.col i O ∧
      Step σ (r.posAt t i) O D := by
  have e : aimAt r (t + 1) i = Two.stopBy program δ (r.adv t) (r.state t).seen i := by
    show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hl.1]
    simp [EState.run, hl.2, Two.aimBy]
  rw [show (r.state t).seen = fun j => (r.posAt t j, w.1.col j) from
    funext fun j => Prod.ext rfl (coloured_at hr t j).1] at e
  rw [e]
  exact stop_dest (hr.2.2.left t) hp i

/-- **The cells of a frame with the numbering `e`**: places and targets of all robots. -/
def Cell (e : Fin w.1.n ≃ Fin w.1.n) (α c : ℝ) (p g : Fin w.1.n → P) : Prop :=
  ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)) ∧ FCol w.1.n (e i) (fold w.1.n ((g i 0 - c) / α))

/-- **One event keeps every robot, with its target, in its cell.** -/
theorem cell_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hα : 0 < α) {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (he : Cell e α c (r.posAt t) (aimAt r t)) :
    Cell e α c (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  have hp : Function.Injective (r.posAt t) := fun a b e' =>
    cells_inj hn (fun j => (he j).1) (congrArg (fun q : P => q 0) e')
  have hc := coloured_at hr t
  have hcase := (Two.run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t) (r.state (t + 1)) rfl).2
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  rcases hcase with ⟨h, h'⟩ | ⟨i, q, hq, h, h'⟩ | ⟨i, -, h, h'⟩ <;> rw [h, h']
  · exact he
  · intro j
    refine ⟨?_, (he j).2⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hq
      rw [Function.update_self, eq 0]
      exact plane_between hn hα (he j).1 (he j).2 (on_way h0 h1)
    · rw [Function.update_of_ne hj]; exact (he j).1
  · intro j
    refine ⟨(he j).1, ?_⟩
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj]; exact (he j).2
    subst hj
    rw [Function.update_self, show (r.state t).seen = fun j => (r.posAt t j, w.1.col j) from
      funext fun j => Prod.ext rfl (hc j).1]
    obtain ⟨σ, D, O, hσ, hmv, hv, hD⟩ := stop_dest (hr.2.2.left t) hp j
    obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hmv.1
    rw [eq 0]
    exact plane_between hn hα (he j).1 (look_cases hn h2 hα (fun i => (he i).1) hv hσ hD).1 (on_way h0 h1)

theorem cell_from (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hα : 0 < α) {e : Fin w.1.n ≃ Fin w.1.n} {s : ℕ} (he : Cell e α c (r.posAt s) (aimAt r s)) :
    ∀ t ≥ s, Cell e α c (r.posAt t) (aimAt r t) := fun t ht => by
  induction t, ht using Nat.le_induction with
  | base => exact he
  | succ t _ ih => exact cell_succ hr hn h2 hα ih

/-- **P2-b for the sixth revision, PROVED**: the frame stays. -/
theorem p2_frame : P2_frame := by
  intro δ _ w r hr hn h2 α c s ⟨hα, e, he⟩ t ht
  exact ⟨hα, e, cell_from hr hn h2 hα he t ht⟩

/-- **In a run from a frame every robot keeps one cell for ever.** -/
theorem cell_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    0 < α ∧ ∃ e, ∀ t, Cell e α c (r.posAt t) (aimAt r t) := by
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  obtain ⟨hα, e, he⟩ : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  exact ⟨hα, e, fun t => cell_from hr hn h2 hα he t (Nat.zero_le t)⟩

/-- The base of a leader is the column of its cell. -/
private theorem lead_column {n : ℕ} (hn : 5 ≤ n) {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} (hc : ∀ j, FCol n (e j) (x j).1)
    {b : ℝ} {l : Fin n} (h : Leads x b l) : b = ((e l : ℕ) : ℝ) - half n := by
  obtain ⟨k, -, rfl, hk⟩ := fcol_of_wide hn h.1 h.2
  rw [(hc l).index hn hk]

/-- **In a run from a frame the leaders are the same robots for ever.** -/
theorem leads_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b : ℝ} {l : Fin w.1.n} {t : ℕ}
    (hl : Leads (shape w.1.n α c (r.posAt t)) b l) (t' : ℕ) : Leads (shape w.1.n α c (r.posAt t')) b l := by
  obtain ⟨-, e, he⟩ := cell_run hr hn h2 hF
  have hb := lead_column (e := e) hn (fun j => (he t j).1) hl
  rcases (he t' l).1 with ⟨-, hw⟩ | ⟨h, -⟩
  · exact ⟨hl.1, by rw [hb]; exact hw⟩
  · exact absurd (hb ▸ hl.1) h

/-- Two abscissae of one cell differ by at most `1`. -/
theorem cell_width {n i : ℕ} (hn : 5 ≤ n) (hi : i < n) {u v : ℝ} (hu : FCol n i (fold n u))
    (hv : FCol n i (fold n v)) : |v - u| ≤ 1 := by
  by_cases ho : Odd n
  · rw [fold_odd ho] at hu hv
    rcases hu with ⟨hb, hu⟩ | ⟨hb, hu⟩ <;> rcases hv with ⟨hb', hv⟩ | ⟨hb', hv⟩
    · have h1 := abs_le.1 hu.abs
      have h2 := abs_le.1 hv.abs
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact absurd hb hb'
    · exact absurd hb' hb
    · rw [hu, hv, sub_self, abs_zero]; exact zero_le_one
  · rcases fcol_even hn ho hi hu with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
      rcases fcol_even hn ho hi hv with ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ <;>
      first
        | omega
        | exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A stopped move that goes down by at least twice its width, or vertically, loses at least half of its length in
height. -/
theorem fall_of_stop {p D q : P} {β A : ℝ} (h0 : 0 ≤ β) (hA : 0 < A) (hq : ∀ k, q k = p k + β * (D k - p k))
    (hd : δ ≤ dist p q) (h1 : D 1 ≤ p 1) (h : D 0 = p 0 ∨ (|D 0 - p 0| ≤ A ∧ D 1 ≤ p 1 - 2 * A)) :
    q 1 ≤ p 1 - δ / 2 := by
  have hs : |D 0 - p 0| ≤ p 1 - D 1 := by
    rcases h with h | ⟨h, h'⟩
    · rw [h, sub_self, abs_zero]; linarith
    · linarith
  have hd2 : dist p q ≤ 2 * (β * (p 1 - D 1)) := by
    have hw : 0 ≤ β * (p 1 - D 1) := mul_nonneg h0 (by linarith)
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, hq 0, hq 1]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h2 : (β * (D 0 - p 0)) ^ 2 ≤ (β * (p 1 - D 1)) ^ 2 := by
      rw [← sq_abs (β * (D 0 - p 0)), abs_mul, abs_of_nonneg h0]
      exact pow_le_pow_left₀ (mul_nonneg h0 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hs h0) 2
    nlinarith [sq_nonneg (β * (p 1 - D 1))]
  rw [hq 1]
  linarith

/-- **An unsound *Look* sends the leader down**, whatever happened before.  Heights in folded grid units: the new target
is not above the leader, and it is `κ + 1` below the places of all followers, or at least `δ / (2 α)` below the leader. -/
theorem quiet_look (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} {l : Fin w.1.n} (hl : LeadLooks r α c t l)
    (hno : ¬ Sees r α c t l) :
    (shape w.1.n α c (aimAt r (t + 1)) l).2 ≤ (shape w.1.n α c (r.posAt t) l).2 ∧
      ((∀ f, Inner w.1.n (shape w.1.n α c (r.posAt t) f).1 →
          (shape w.1.n α c (aimAt r (t + 1)) l).2 + (palette w.1.col).card + 1 ≤ (shape w.1.n α c (r.posAt t) f).2) ∨
        (shape w.1.n α c (aimAt r (t + 1)) l).2 ≤ (shape w.1.n α c (r.posAt t) l).2 - δ / (2 * α)) := by
  obtain ⟨hα, e, he⟩ := cell_run hr hn h2 hF
  have he := he t
  obtain ⟨hlook, ⟨b, hb⟩, hrow, hB⟩ := hl
  have hp : Function.Injective (r.posAt t) := fun a b e' =>
    cells_inj hn (fun j => (he j).1) (congrArg (fun q : P => q 0) e')
  obtain ⟨σ, D, O, hσ, ⟨hseg, hstop⟩, hv, hD⟩ := look_dest hr hp hlook
  have hun : ¬ Two.Uneven w.1.n (r.posAt t) := fun h => by
    obtain ⟨i, j, hij⟩ := hrow
    exact hij (h.1 i j)
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hα (fun i => (he i).1) hv hσ hun hB hD
  obtain ⟨h1, h3, h4⟩ := quiet_grid hn hQ rfl hb hs hno
  have e1 : s.1 = fold w.1.n ((D 0 - c) / α) := (congrArg Prod.fst eD).symm
  have e2 : s.2 = (D 1 - r.posAt t l 1) / α := (congrArg Prod.snd eD).symm
  obtain ⟨β, b0, b1, hq⟩ := Two.Pre.seg hseg
  have hD1 : D 1 ≤ r.posAt t l 1 := by
    rw [e2, div_nonpos_iff] at h1
    rcases h1 with h | h <;> linarith [h.1, h.2]
  have hq1 : aimAt r (t + 1) l 1 ≤ r.posAt t l 1 := by
    rw [hq 1]; nlinarith
  have hle : (aimAt r (t + 1) l 1 - 0) / α ≤ (r.posAt t l 1 - 0) / α :=
    div_le_div_of_nonneg_right (by linarith) hα.le
  refine ⟨hle, ?_⟩
  have eY : s.2 + (shape w.1.n α c (r.posAt t) l).2 = (D 1 - 0) / α := by
    rw [e2]; show _ + (r.posAt t l 1 - 0) / α = _; rw [← add_div]; congr 1; ring
  rw [eY] at h3
  rcases hstop with h | hstop
  · left
    intro f hf
    show (aimAt r (t + 1) l 1 - 0) / α + _ + 1 ≤ _
    rw [h]
    exact h3 f hf
  rcases h4 with h4 | h4 | h4
  · right
    have h5 : D 0 = r.posAt t l 0 := by
      have h6 : fold w.1.n ((D 0 - c) / α) = fold w.1.n ((r.posAt t l 0 - c) / α) := e1.symm.trans h4
      have h7 : (D 0 - c) / α = (r.posAt t l 0 - c) / α := by
        rw [← unfold_fold hn (e l).isLt hcD, h6, unfold_fold hn (e l).isLt (he l).1]
      rw [div_left_inj' hα.ne'] at h7
      linarith
    have h8 := fall_of_stop b0 hα hq hstop hD1 (.inl h5)
    show (aimAt r (t + 1) l 1 - 0) / α ≤ (r.posAt t l 1 - 0) / α - δ / (2 * α)
    rw [show δ / (2 * α) = δ / 2 / α by rw [div_div], ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hα.le
  · left
    have h5 : D 1 = r.posAt t l 1 := by
      rw [e2, div_eq_zero_iff] at h4
      rcases h4 with h | h
      · linarith
      · exact absurd h hα.ne'
    intro f hf
    refine le_trans ?_ (h3 f hf)
    rw [h5]
    show (aimAt r (t + 1) l 1 - 0) / α + _ + 1 ≤ _
    linarith
  · right
    have h5 : |D 0 - r.posAt t l 0| ≤ α := by
      have h6 := cell_width hn (e l).isLt (he l).1 hcD
      rw [← sub_div, abs_div, abs_of_pos hα, div_le_one hα] at h6
      rwa [sub_sub_sub_cancel_right] at h6
    have h6 : D 1 ≤ r.posAt t l 1 - 2 * α := by
      rw [e2, div_le_iff₀ hα] at h4
      linarith
    have h8 := fall_of_stop b0 hα hq hstop hD1 (.inr ⟨h5, h6⟩)
    show (aimAt r (t + 1) l 1 - 0) / α ≤ (r.posAt t l 1 - 0) / α - δ / (2 * α)
    rw [show δ / (2 * α) = δ / 2 / α by rw [div_div], ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hα.le

/-- **A homecoming by rule C, and a complete break, do not raise a leader**: on a level row that is not equidistant, and in
a complete break, the target of a leader has the height of the leader. -/
theorem home_level (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} {b : ℝ} {l : Fin w.1.n}
    (hb : Leads (shape w.1.n α c (r.posAt t)) b l) (hl : r.Looks t l)
    (h : Two.Uneven w.1.n (r.posAt t) ∨ Broken w.1.n α c (Finset.univ.image (r.posAt t))) :
    aimAt r (t + 1) l 1 = r.posAt t l 1 := by
  obtain ⟨hα, e, he⟩ := cell_run hr hn h2 hF
  have he := he t
  have hp : Function.Injective (r.posAt t) := fun a b e' =>
    cells_inj hn (fun j => (he j).1) (congrArg (fun q : P => q 0) e')
  obtain ⟨σ, D, O, hσ, ⟨hseg, -⟩, hv, hD⟩ := look_dest hr hp hl
  obtain ⟨β, b0, b1, hq⟩ := Two.Pre.seg hseg
  have hD1 : D 1 = r.posAt t l 1 := by
    rcases (look_cases hn h2 hα (fun i => (he i).1) hv hσ hD).2 with ⟨-, h1⟩ | ⟨h1, h3⟩ | ⟨h1, -, ⟨j, hj⟩, h4⟩
    · exact h1
    · exact (h.elim h1 h3).elim
    · refine le_antisymm (h4 l) ?_
      rw [hj]
      exact (h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hb.1 hb.2).2 _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [hq 1, hD1, sub_self, mul_zero, add_zero]

/-! ## The two halves of `StartLength` -/

/-- The bound of Theorem 2 without the factor `n`: `⌈height / δ⌉ + ⌈width / δ⌉`. -/
def pace (δ : ℝ) (w : ColouredWorld) : ℕ := ⌈height w / δ⌉₊ + ⌈width w / δ⌉₊

/-- **A stretch without a sound *Look* of one leader is short**, REFUTED (`not_quietEnds`).  Let a run start on a frame, and let the
leader `l` have no *Look* under the grid rules with a sound view during `C (⌈h/δ⌉ + ⌈w/δ⌉)` epochs.  Then the start is over
by the end of them.  Everything else is allowed in the stretch: homecomings of `l` by rule C, new breaks of `l`, and any
*Look* of the others. -/
def QuietEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ l, (∃ b, Leads (shape w.1.n α c w.1.start) b l) → ∀ s T, r.EpochsBetween (C * pace δ w.1) s T →
  (∀ t, s ≤ t → t < T → LeadLooks r α c t l → ¬ Sees r α c t l) → ∃ u ≤ T, Over r α c u

/-- **A stretch without an unsound *Look* of any leader is short**, STATED ONLY, not decided.  Let a run start on a frame, and let every
*Look* of a leader under the grid rules have a sound view during `C (⌈h/δ⌉ + ⌈w/δ⌉)` epochs.  Then the start is over by the
end of them. -/
def SoundEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ s T, r.EpochsBetween (C * pace δ w.1) s T →
  (∀ t, s ≤ t → t < T → ∀ l, LeadLooks r α c t l → Sees r α c t l) → ∃ u ≤ T, Over r α c u

/-- `M a` epochs are `M` stretches of `a` epochs. -/
theorem stretches (a : ℕ) {T : ℕ} : ∀ (M : ℕ) {s : ℕ}, r.EpochsBetween (M * a) s T →
    ∃ τ : ℕ → ℕ, τ 0 = s ∧ τ M ≤ T ∧ ∀ i < M, r.EpochsBetween a (τ i) (τ (i + 1))
  | 0, s, h => ⟨fun _ => s, rfl, by rw [zero_mul] at h; exact h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | M + 1, s, h => by
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨u, h1, h2⟩ := epochs_add a h
    obtain ⟨τ, t0, tM, ht⟩ := stretches a M h2
    refine ⟨fun i => Nat.casesOn i s τ, rfl, tM, fun i hi => ?_⟩
    cases i with
    | zero => show r.EpochsBetween a s (τ 0); rw [t0]; exact h1
    | succ i => exact ht i (by omega)

theorem mem_bases {n : ℕ} {b : ℝ} (h : Base n b) : b ∈ bases n := by
  unfold bases
  by_cases ho : Odd n
  · rw [ite_eq_left ho, Finset.mem_singleton]; exact (base_odd ho).1 h
  · rw [ite_eq_right ho, Finset.mem_insert, Finset.mem_singleton]; exact (base_even ho).1 h

theorem card_bases (n : ℕ) : (bases n).card ≤ 2 := by
  unfold bases
  split_ifs
  · rw [Finset.card_singleton]; omega
  · exact Finset.card_le_two

/-- **The assembly**: `StartLength` from the two statements about one stretch.  In every stretch some leader looks in an
unsound view and every leader looks in a sound one, so one leader has a *return* in every second one of its stretches.
The first hypothesis is false (`not_quietEnds`), and so is the conclusion (`not_startLength`). -/
theorem start_length_of (hq : QuietEnds) (hs : SoundEnds) : StartLength := by
  obtain ⟨C₁, hq⟩ := hq
  obtain ⟨C₂, hs⟩ := hs
  refine ⟨44 * (C₁ + C₂), fun δ hδ w hn h2 r hr α c hF hret T hT => ?_⟩
  by_contra hno
  have hno : ∀ u ≤ T, ¬ Over r α c u := fun u hu h => hno ⟨u, hu, h⟩
  obtain ⟨-, e, he⟩ := cell_run hr hn h2 hF
  set N := 6 * w.1.n + 21 with hN
  set a := (C₁ + C₂) * pace δ w.1 with ha
  have hT' : r.EpochsBetween (2 * (2 * N) * a) 0 T := by
    refine epochs_fewer hT ?_
    have e1 : 44 * (C₁ + C₂) * epochs δ w.1 = (44 * w.1.n) * a := by
      rw [ha, show epochs δ w.1 = w.1.n * pace δ w.1 from rfl]; ring
    rw [e1]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨τ, -, tM, ht⟩ := stretches a _ hT'
  have mono : ∀ j ≤ 2 * (2 * N), ∀ i ≤ j, τ i ≤ τ j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact (ih (by omega) i (by omega)).trans (epochs_le (ht j (by omega)))
      · rw [le_antisymm hi h]
  have top : ∀ i < 2 * (2 * N), τ (i + 1) ≤ T := fun i hi => (mono _ le_rfl _ (by omega)).trans tM
  -- the unsound look of a stretch
  have bad : ∀ i, ∃ t l b, i < 2 * (2 * N) → τ i ≤ t ∧ t < τ (i + 1) ∧ LeadLooks r α c t l ∧ ¬ Sees r α c t l ∧
      Leads (shape w.1.n α c (r.posAt 0)) b l := by
    intro i
    by_cases hi : i < 2 * (2 * N)
    swap
    · exact ⟨0, ⟨0, by omega⟩, 0, fun h => absurd h hi⟩
    by_contra hc
    obtain ⟨u, hu, h⟩ := hs δ hδ w hn h2 r hr α c hF (τ i) (τ (i + 1))
      (epochs_fewer (ht i hi) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (fun t h1 h3 l hl => by
        by_contra hS
        obtain ⟨b, hb⟩ := hl.2.1
        exact hc ⟨t, l, b, fun _ => ⟨h1, h3, hl, hS, leads_run hr hn h2 hF hb 0⟩⟩)
    exact hno u (hu.trans (top i hi)) h
  choose tb lb bb hbad using bad
  -- one base has half of the stretches
  obtain ⟨b, -, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Finset.range (2 * (2 * N)))
    (t := bases w.1.n) (f := bb) (n := 2 * N)
    (fun i hi => mem_bases (hbad i (Finset.mem_range.1 hi)).2.2.2.2.1)
    (by obtain ⟨b, hb⟩ := Team.base_ex w.1.n; exact ⟨b, mem_bases hb⟩)
    (by rw [Finset.card_range]; exact Nat.mul_le_mul_right _ (card_bases _))
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hcard
  have hJm : ∀ i ∈ J, i < 2 * (2 * N) ∧ bb i = b := fun i hi => by
    have := Finset.mem_filter.1 (hJ hi)
    exact ⟨Finset.mem_range.1 this.1, this.2⟩
  let g := J.orderEmbOfFin hJc
  have hg : ∀ j, g j ∈ J := fun j => Finset.orderEmbOfFin_mem J hJc j
  have h0 : 0 < 2 * N := by omega
  let G : ℕ → ℕ := fun j => if h : j < 2 * N then g ⟨j, h⟩ else 0
  have hG : ∀ j, j < 2 * N → G j ∈ J := fun j hj => by
    show (if h : j < 2 * N then g ⟨j, h⟩ else 0) ∈ J
    rw [dite_eq_left hj]; exact hg _
  have hGlt : ∀ j, j + 1 < 2 * N → G j < G (j + 1) := fun j hj => by
    show (if h : j < 2 * N then g ⟨j, h⟩ else 0) < (if h : j + 1 < 2 * N then g ⟨j + 1, h⟩ else 0)
    rw [dite_eq_left hj, dite_eq_left (show j < 2 * N by omega)]
    exact g.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
  -- its leader
  set l := lb (G 0) with hl
  have hlead : ∀ i ∈ J, Leads (shape w.1.n α c (r.posAt 0)) b (lb i) := fun i hi => by
    obtain ⟨h1, h3⟩ := hJm i hi
    rw [← h3]; exact (hbad i h1).2.2.2.2
  have hone : ∀ i ∈ J, lb i = l := fun i hi => by
    have a1 := lead_column (e := e) hn (fun j => (he 0 j).1) (hlead i hi)
    have a2 := lead_column (e := e) hn (fun j => (he 0 j).1) (hlead _ (hG 0 h0))
    have a3 : ((e (lb i) : ℕ) : ℝ) = (e l : ℕ) := by linarith
    exact e.injective (Fin.ext (by exact_mod_cast a3))
  -- the sound look of a stretch
  have good : ∀ i, ∃ t, i < 2 * (2 * N) → τ i ≤ t ∧ t < τ (i + 1) ∧ LeadLooks r α c t l ∧ Sees r α c t l := by
    intro i
    by_cases hi : i < 2 * (2 * N)
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    by_contra hc
    obtain ⟨u, hu, h⟩ := hq δ hδ w hn h2 r hr α c hF l
      ⟨b, by rw [← start_at hr]; exact hlead _ (hG 0 h0)⟩ (τ i) (τ (i + 1))
      (epochs_fewer (ht i hi) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (fun t h1 h3 hl hS => hc ⟨t, fun _ => ⟨h1, h3, hl, hS⟩⟩)
    exact hno u (hu.trans (top i hi)) h
  choose tg hgood using good
  have hR : Returns r α c l N (fun j => tb (G (2 * j))) (fun j => tg (G (2 * j) + 1)) := by
    have step : ∀ j < N, G (2 * j) + 1 < 2 * (2 * N) := fun j hj => by
      have h1 := hGlt (2 * j) (by omega)
      have h3 := (hJm _ (hG (2 * j + 1) (by omega))).1
      omega
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hm := hG (2 * j) (by omega)
      obtain ⟨a1, a2, a3, a4, -⟩ := hbad _ (hJm _ hm).1
      obtain ⟨b1, b2, b3, b4⟩ := hgood _ (step j hj)
      rw [hone _ hm] at a3 a4
      exact ⟨a2.trans_le b1, ⟨a3, a4⟩, b3, b4, fun s hs => hno s ((hs.trans b2.le).trans (top _ (step j hj)))⟩
    · obtain ⟨-, b2, -, -⟩ := hgood _ (step j (by omega))
      have hm := hG (2 * (j + 1)) (by omega)
      obtain ⟨a1, -⟩ := hbad _ (hJm _ hm).1
      refine (b2.le.trans (mono _ (hJm _ hm).1.le _ ?_)).trans a1
      have h1 := hGlt (2 * j) (by omega)
      have h3 := hGlt (2 * j + 1) (by omega)
      have : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      rw [this]
      omega
  have := hret l N _ _ hR
  omega

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Length

