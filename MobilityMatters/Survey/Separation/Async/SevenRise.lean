module

public import MobilityMatters.Survey.Separation.Async.SevenLowLooks
public import MobilityMatters.Survey.Separation.Async.SevenLateLooks

@[expose] public section

/-!
# Seventh revision for `separation/async`: the common level rises without a dive, and how far

Hub task 7218, items 3 and 5 of the list of task 7206 (`Async/SevenLowWide.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The
program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

`κ` is the number of colours; heights are in grid units.  A *dive* is a new target of a leader below its place.

| source | Lean | status |
|---|---|---|
| item 5 of task 7206: a run from a frame, **all robots idle at the start**, in which the common `Ξ` rises without a dive and a follower obeys the wrong rank | `SevenRise.rise_run` | PROVED, no hypothesis: one admitted (so fair) run, `n = 6`, two colours, `δ = 1/100`, `Ξ` from `0` to `(sin 60° - sin 15°)/3 ≈ 0.202` (proved: `> 9/50`) |
| the four *Looks* of the run | `SevenRise.dest_2`, `dest_3`, `dest_4`, `dest_5` | PROVED |
| item 3, a leader that gets no target above its place: every `Ξ` under which it shows a signal is at most `1/3` above the start of the stretch | `SevenRise.rise_leader`, `SevenRise.rise_third` | PROVED; premises: `Framed` at time 0, `n ≥ 5`, two colours, place and target of the leader not above `Ξ₀` at the first time, and the stated premise on its new targets |
| item 3, with homecomings and with dives: a follower does not rise, and a signal that is live for it has `Ξ < Ξ₀ + κ + 1/2` | `SevenRise.rise_follower`, `SevenRise.rise_total` | PROVED; premises: as above for the follower, and at every time of the stretch some leader is neither on its base column nor at `2/5` outside |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

## The run

Folded units, spacing `1`.  The team is that of `SevenLowLooks`: leaders `2` and `3` with the bases `-5/2` and `5/2`,
near followers `1` and `4` of rank `1`, far followers `0` of rank `2` and `5` of rank `1`.  Write `dip = sin 15°/3`,
`wid = cos 15°/3` and `lift = (sin 60° - sin 15°)/3`.  **Only the leaders move, and only sideways**: the heights are all the time
`-dip` for the leaders, `lift - 3/2` for `1` and `4`, and `0` for `0` and `5`.

1. (`0`-`3`)  Leader `3` stands on the signal point (`15°`) that calls follower `4` to its row under `Ξ = 0`.  Leader `2` is
   `33/100` inside, too far for every signal point.  So the view is not sound; both leaders look, see a follower more than `3/4`
   below, and go **out** at their height.
2. (`4`-`6`)  Leader `2` passes its signal point (`15°`) for follower `1`.  Now all places are sound under `Ξ = 0`: `0` and
   `5` are on `Ξ`, `1` and `4` on their way down.  Follower `4` looks and is sent to `-3/2`, its **true** row under `Ξ = 0`.
3. (`7`-`10`)  Both leaders go on to the abscissa of the points at `60°`.  These are the signal points under `Ξ = lift`, and `1`
   and `4` are on their rows under it.  Follower `5` looks and is sent to `lift - 5/2`, the row of the **wrong** rank `2`.

From time `4` to time `10` the targets of the leaders are those of step 1, at the height `-dip` (last clause of `rise_run`).

## What this says, and what it does not

* **(a)** Such a state is reached from a frame, with no old target planted.  The premise `Ξ ≤ Ξ₀` of `SevenLowWide.true_rank`
  is needed: a leader that only goes out can show a wrong rank under a higher `Ξ`, and a follower obeys.  This is said in words;
  the clause `Kept` of that file is not proved for this run.  The colours are those of `SevenLowLooks`, not those of the example of task
  7206 (near followers of rank `2` and `1`, rise `0.122`): whether **that** state is reached is not decided.
* **(b)** `rise_third` allows dives and sideways moves but no homecoming.  The run above has the rise `lift ≈ 0.20`; whether every
  value below `1/3` occurs is not examined.  `rise_total` allows homecomings and dives, but some leader has to be off its base column all the
  time.  When all leaders are on their base columns, `SevenFirstTargets.follower_look` allows a follower to rise by up to `1/2`, and
  nothing is proved here.
* The program itself does not fall with this run.  Only a step "without a dive `Ξ` does not rise" does.

## Search

None was run: the run was found by hand, and every *Look* of it is proved here in exact arithmetic.  The search and the control on
task 7160 that the task suggests were not done.

## What is left (a flat list)

1. A bound on the total rise over a stretch in which all leaders are on their base columns at some *Look* of a follower.
2. The state of task 7206 with its own colours.
3. `LowWide` for some constants, even `n`: not touched.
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

namespace SevenRise

/-! ## The bounds -/

section bounds

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **A leader that gets no target above its place** stays, with its target, below every bound of the start.  (True for every
robot.) -/
theorem rise_leader (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {Ξ₀ : ℝ} {l : Fin w.1.n} {s : ℕ} (h1 : (SevenSpan.plc r α c s l).2 ≤ Ξ₀)
    (h3 : (SevenSpan.tgt r α c s l).2 ≤ Ξ₀) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → SevenSpan.tgt r α c (u + 1) l = SevenSpan.tgt r α c u l ∨
        (SevenSpan.tgt r α c (u + 1) l).2 ≤ (SevenSpan.plc r α c u l).2) →
      (SevenSpan.plc r α c t l).2 ≤ Ξ₀ ∧ (SevenSpan.tgt r α c t l).2 ≤ Ξ₀ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨h1, h3⟩
  | succ t ht ih =>
    intro hu
    obtain ⟨i1, i2⟩ := ih fun u h1 h2 => hu u h1 (h2.trans t.lt_succ_self)
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hL⟩
    · rw [hx, hy]; exact ⟨i1, i2⟩
    · rw [hy]
      refine ⟨?_, i2⟩
      by_cases h : i = l
      · subst h
        rw [hi]
        show (SevenSpan.plc r α c t i).2 + β * ((SevenSpan.tgt r α c t i).2 - (SevenSpan.plc r α c t i).2) ≤ Ξ₀
        nlinarith [mul_nonneg β0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 i1)]
      · rw [hj l (Ne.symm h)]; exact i1
    · rw [hx]
      refine ⟨i1, ?_⟩
      rcases hu t ht t.lt_succ_self with h | h
      · rw [h]; exact i2
      · exact h.trans i1

/-- **The rise without a homecoming is at most `1/3`.**  If a leader gets no target above its place since a time at which its
place and its target were not above `Ξ₀`, then every signal that it shows is under some `Ξ ≤ Ξ₀ + 1/3`. -/
theorem rise_third (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {Ξ₀ : ℝ} {l : Fin w.1.n} {s t : ℕ} (h1 : (SevenSpan.plc r α c s l).2 ≤ Ξ₀)
    (h3 : (SevenSpan.tgt r α c s l).2 ≤ Ξ₀) (ht : s ≤ t)
    (hu : ∀ u, s ≤ u → u < t → SevenSpan.tgt r α c (u + 1) l = SevenSpan.tgt r α c u l ∨
        (SevenSpan.tgt r α c (u + 1) l).2 ≤ (SevenSpan.plc r α c u l).2)
    {b v Ξ : ℝ} {k : ℕ} (hp : SevenSpan.plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ v k) : Ξ ≤ Ξ₀ + 1 / 3 := by
  have a := (rise_leader hδ hr hn h2 hF h1 h3 t ht hu).1
  rw [hp] at a
  unfold sig at a
  simp only at a
  linarith [Real.sin_le_one (ang w.1.n (palette w.1.col).card b v k)]

/-- **A follower does not rise** while, at every time, some leader is neither on its base column nor at the waiting place. -/
theorem rise_follower (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {Ξ₀ : ℝ} {f : Fin w.1.n} {s : ℕ} (hf : Inner w.1.n (SevenSpan.plc r α c s f).1)
    (h1 : (SevenSpan.plc r α c s f).2 ≤ Ξ₀) (h3 : (SevenSpan.tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    (hu : ∀ u, s ≤ u → u < t → ∃ b l, Leads (SevenSpan.plc r α c u) b l ∧ (SevenSpan.plc r α c u l).1 ≠ b ∧
      offs b (SevenSpan.plc r α c u l).1 ≠ 2 / 5) :
    (SevenSpan.plc r α c t f).2 ≤ Ξ₀ ∧ (SevenSpan.tgt r α c t f).2 ≤ Ξ₀ := by
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF
  refine rise_leader hδ hr hn h2 hF h1 h3 t ht fun u u1 u2 => ?_
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  obtain ⟨b, l, hl, n1, n2⟩ := hu u u1 u2
  rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le) with
    ⟨hx, hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hL⟩
  · rw [hy]; exact .inl rfl
  · rw [hy]; exact .inl rfl
  · by_cases h : i = f
    · subst h
      right
      have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (SevenSpan.plc r α c u)) h := fun ⟨h, hW, _⟩ =>
        n2 (hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hl.1 hl.2).1
      rcases SevenFirstTargets.follower_look hn (he u) hf' hL hW with hz | ⟨-, -, -, -, -, -, -, -, hz⟩ | ⟨hz, -⟩
      · rw [hz]
      · exact hz
      · exact absurd (hz b l hl) n1
    · left; exact hj f (Ne.symm h)

/-- **The total rise is less than `κ + 1/2`**, dives and homecomings included: on such a stretch every `Ξ` with a row strictly
below the follower, as a live signal has it, is less than `κ + 1/2` above the start. -/
theorem rise_total (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {Ξ₀ : ℝ} {f : Fin w.1.n} {s : ℕ} (hf : Inner w.1.n (SevenSpan.plc r α c s f).1)
    (h1 : (SevenSpan.plc r α c s f).2 ≤ Ξ₀) (h3 : (SevenSpan.tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    (hu : ∀ u, s ≤ u → u < t → ∃ b l, Leads (SevenSpan.plc r α c u) b l ∧ (SevenSpan.plc r α c u l).1 ≠ b ∧
      offs b (SevenSpan.plc r α c u l).1 ≠ 2 / 5)
    {Ξ : ℝ} {k : ℕ} (hk : k ≤ (palette w.1.col).card) (hlive : row Ξ k < (SevenSpan.plc r α c t f).2) :
    Ξ < Ξ₀ + (palette w.1.col).card + 1 / 2 := by
  have a := (rise_follower hδ hr hn h2 hF hf h1 h3 ht hu).1
  have : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast hk
  unfold row at hlive
  linarith

end bounds

/-! ## The run: numbers -/

open Dodge (spotX foldX base_six cellOf inner_of spotX_mono cell_pos frame_at shape_at IsFoll)
open SevenLowLooks (hue dep dep_sq dep_pos dep_gt dep_lt cos_six sin_three c12_pos s12_pos card_pal mem_pal rho rk_pal hue_two
  Rg rg6 base_l base_r offs_l offs_r scn Is fx2 fx3 inner_j near_2 near_3 foll_j lead_j own_l own_r own_0 own_1 own_4 own_5
  f0 f1 f4 f5 an an_11 an_02 an_41 an_52 sig_l sig_r Ray good_iff reach_l off_scn r0 r1 Eye plc_inj hts all_foll hue_foll
  out_l out_r dl TState At go Stops stop_at seg_h seg_h' ph)

/-- The depth of the signal points at `15` degrees. -/
def dip : ℝ := Real.sin (Real.pi / 12) / 3
/-- How far these points are inside. -/
def wid : ℝ := Real.cos (Real.pi / 12) / 3
/-- **The rise**: `(sin 60° - sin 15°)/3`. -/
def lift : ℝ := dep - dip
/-- The start of leader `2`, inside its base and off every signal point. -/
def ini : ℝ := -(33 / 100)

theorem dip_pos : 0 < dip := div_pos s12_pos (by norm_num)
theorem dip_lt : dip < 19 / 200 := by
  have h := Real.cos_sq (Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
  have d : √3 = 6 * dep := by unfold dep; ring
  have g := dep_gt
  have q := Real.sin_sq_add_cos_sq (Real.pi / 12)
  have p : Real.sin (Real.pi / 12) < 57 / 200 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  unfold dip; linarith
theorem lift_gt : 9 / 50 < lift := by unfold lift; linarith [dip_lt, dep_gt]
theorem lift_lt : lift < 29 / 100 := by unfold lift; linarith [dip_pos, dep_lt]

theorem cos_15 : Real.cos (Real.pi / 12) ≤ 97 / 100 := by
  have h := Real.cos_sq (Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
  have d : √3 = 6 * dep := by unfold dep; ring
  have := dep_lt
  by_contra hc
  rw [not_le] at hc
  nlinarith

theorem wid_lt : wid < 33 / 100 := by unfold wid; linarith [cos_15]
theorem wid_gt : 7 / 25 < wid := by
  have : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 12) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold wid; linarith [cos_six, dep_gt]

theorem rgw : Rg (-wid) := ⟨by linarith [wid_lt], by linarith [wid_gt]⟩
theorem rgi : Rg ini := ⟨by unfold ini; norm_num, by unfold ini; norm_num⟩

/-- The heights, the same all the time. -/
abbrev H : Fin 6 → ℝ := hts 0 (lift - 3 / 2) (-dip) (-dip) (lift - 3 / 2) 0

/-! ## Sound places with followers on their way down -/

section scenes

variable {s s' v : ℝ} {h : Fin 6 → ℝ} {d : Fin 6 → Fin 2} {S Q : GridView 2} {i j : Fin 6}

/-- A leader `-s` inside at the height `y` is on the signal point at the angle `φ` under `X`. -/
def Hit (s y X φ : ℝ) : Prop := -s = Real.cos φ / 3 ∧ X - y = Real.sin φ / 3

theorem Hit.ray {y X φ : ℝ} (h : Hit s y X φ) : Ray s y X φ :=
  ⟨1, zero_le_one, le_rfl, by rw [h.1, one_mul], by rw [h.2, one_mul]⟩

theorem hit_15 : Hit (-wid) (-dip) 0 (Real.pi / 12) := ⟨by unfold wid; ring, by unfold dip; ring⟩
theorem hit_60 : Hit (-(1 / 6)) (-dip) lift (Real.pi / 3) :=
  ⟨by rw [Real.cos_pi_div_three]; norm_num, by rw [sin_three]; unfold lift; ring⟩

/-- **Sound places** of a service under `X`: each follower is on `X`, on its row, or on its way down with its leader on its
signal point. -/
theorem sound_way (hs : Rg s) (hs' : Rg s') (hS : Is S (fun _ => True) s s' v h d) {X : ℝ}
    (hd : ∃ i j, IsFoll i ∧ IsFoll j ∧ d i ≠ d j)
    (hg : ∀ j, IsFoll j → h j = X ∨ h j = X - ((rho (d j) : ℝ) + 1 / 2) ∨
      ((X - ((rho (d j) : ℝ) + 1 / 2) < h j ∧ h j < X) ∧ (((j = 0 ∨ j = 1) ∧ Hit s (h 2) X (an j (rho (d j)))) ∨
        ((j = 5 ∨ j = 4) ∧ Hit s' (h 3) X (an j (rho (d j)))))))
    (hl : Ray s (h 2) X (an 1 (rho (d 1))) ∨
      (h 1 = X - ((rho (d 1) : ℝ) + 1 / 2) ∧ Ray s (h 2) X (an 0 (rho (d 0)))))
    (hr : Ray s' (h 3) X (an 4 (rho (d 4))) ∨
      (h 4 = X - ((rho (d 4) : ℝ) + 1 / 2) ∧ Ray s' (h 3) X (an 5 (rho (d 5))))) : Sound 6 (palette hue) S := by
  have m : ∀ j, scn s s' v h d j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  refine ⟨fun b hb l hl' hw => ?_, X - v, .inl ⟨?_, fun q hq hf => ?_, fun b hb l hl' hw => ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hS l).1 hl'
    rcases lead_j hs hs' hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨near_2 (s' := s') hs, fun ho => ?_⟩
      change Outside _ (foldX s s' 2) at ho
      unfold Outside at ho
      rw [fx2, ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at ho
      linarith [hs.2]
    · refine ⟨near_3 (s := s) hs', fun ho => ?_⟩
      change Outside _ (foldX s s' 3) at ho
      unfold Outside at ho
      rw [fx3, ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)] at ho
      linarith [hs'.2]
  · obtain ⟨i, j, hi, hj, hij⟩ := hd
    exact ⟨_, m i, _, m j, (inner_j (s := s) (s' := s') hi).foll, (inner_j (s := s) (s' := s') hj).foll, hij⟩
  · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
    rcases hg j (foll_j hs hs' hf) with e | e | ⟨⟨a1, a2⟩, ⟨hj, e⟩ | ⟨hj, e⟩⟩
    · exact .inl (good_iff.2 (.inl (by rw [e])))
    · exact .inl (good_iff.2 (.inr (by rw [e]; ring)))
    · refine .inr ⟨-(5 / 2), base_l, ?_, ⟨?_, ?_⟩, _, m 2, wide_of_near (near_2 (s' := s') hs), ?_⟩
      · rcases hj with rfl | rfl
        · exact own_0 (s := s) (s' := s')
        · exact own_1 (s := s) (s' := s')
      · show row (X - v) (rk (palette hue) (d j)) < h j - v
        rw [rk_pal]; unfold row; linarith
      · show h j - v < X - v; linarith
      · have e' : sigOf 6 (palette hue) (-(5 / 2)) (X - v) (scn s s' v h d j) = _ :=
          sig_l (s := s) (s' := s') hj (X - v) (rk (palette hue) (d j))
        rw [e', rk_pal]
        refine Prod.ext ?_ ?_
        · show -(5 / 2) - s = -(5 / 2) + Real.cos (an j (rho (d j))) / 3; linarith [e.1]
        · show h 2 - v = X - v - Real.sin (an j (rho (d j))) / 3; linarith [e.2]
    · refine .inr ⟨5 / 2, base_r, ?_, ⟨?_, ?_⟩, _, m 3, wide_of_near (near_3 (s := s) hs'), ?_⟩
      · rcases hj with rfl | rfl
        · exact own_5 (s := s) (s' := s')
        · exact own_4 (s := s) (s' := s')
      · show row (X - v) (rk (palette hue) (d j)) < h j - v
        rw [rk_pal]; unfold row; linarith
      · show h j - v < X - v; linarith
      · have e' : sigOf 6 (palette hue) (5 / 2) (X - v) (scn s s' v h d j) = _ :=
          sig_r (s := s) (s' := s') hj (X - v) (rk (palette hue) (d j))
        rw [e', rk_pal]
        refine Prod.ext ?_ ?_
        · show 5 / 2 + s' = 5 / 2 - Real.cos (an j (rho (d j))) / 3; linarith [e.1]
        · show h 3 - v = X - v - Real.sin (an j (rho (d j))) / 3; linarith [e.2]
  · obtain ⟨j, -, rfl⟩ := (hS l).1 hl'
    rcases lead_j hs hs' hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have mk : ∀ {i : Fin 6}, (i = 0 ∨ i = 1) → IsFoll i → Own (-(5 / 2)) (foldX s s' i) → Ray s (h 2) X (an i (rho (d i))) →
          (∀ j, IsFoll j → Own (-(5 / 2)) (foldX s s' j) → |foldX s s' j - -(5 / 2)| < |foldX s s' i - -(5 / 2)| →
            h j = X - ((rho (d j) : ℝ) + 1 / 2)) → Reach 6 (palette hue) S (-(5 / 2)) (X - v) (scn s s' v h d 2).1 := by
        intro i hi hfi hoi hR hn
        obtain ⟨t, t0, t1, a, b⟩ := hR
        have e : sigOf 6 (palette hue) (-(5 / 2)) (X - v) (scn s s' v h d i) = _ :=
          sig_l (s := s) (s' := s') hi (X - v) (rk (palette hue) (d i))
        rw [rk_pal] at e
        refine .inr ⟨_, m i, (inner_j (s := s) (s' := s') hfi).foll, hoi, ⟨t, t0, t1, ?_, ?_⟩, fun q hq hf ho hlt => ?_⟩
        · rw [e]; show -(5 / 2) - s - -(5 / 2) = _; simp only; linarith
        · rw [e]; show h 2 - v - (X - v) = _; simp only; linarith
        · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
          have := hn j (foll_j hs hs' hf) ho hlt
          show h j - v = row _ (rk (palette hue) (d j))
          rw [rk_pal, this]; unfold row; ring
      rcases hl with hR | ⟨e, hR⟩
      · refine mk (.inr rfl) f1 own_1 hR fun j hj ho hlt => absurd hlt ?_
        rcases own_l hj ho with rfl | rfl
        · show ¬ |-(1 / 2 : ℝ) - -(5 / 2)| < |-(3 / 2 : ℝ) - -(5 / 2)|; norm_num [abs_of_pos]
        · exact lt_irrefl _
      · refine mk (.inl rfl) f0 own_0 hR fun j hj ho hlt => ?_
        rcases own_l hj ho with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact e
    · have mk : ∀ {i : Fin 6}, (i = 5 ∨ i = 4) → IsFoll i → Own (5 / 2) (foldX s s' i) → Ray s' (h 3) X (an i (rho (d i))) →
          (∀ j, IsFoll j → Own (5 / 2) (foldX s s' j) → |foldX s s' j - 5 / 2| < |foldX s s' i - 5 / 2| →
            h j = X - ((rho (d j) : ℝ) + 1 / 2)) → Reach 6 (palette hue) S (5 / 2) (X - v) (scn s s' v h d 3).1 := by
        intro i hi hfi hoi hR hn
        obtain ⟨t, t0, t1, a, b⟩ := hR
        have e : sigOf 6 (palette hue) (5 / 2) (X - v) (scn s s' v h d i) = _ :=
          sig_r (s := s) (s' := s') hi (X - v) (rk (palette hue) (d i))
        rw [rk_pal] at e
        refine .inr ⟨_, m i, (inner_j (s := s) (s' := s') hfi).foll, hoi, ⟨t, t0, t1, ?_, ?_⟩, fun q hq hf ho hlt => ?_⟩
        · rw [e]; show 5 / 2 + s' - 5 / 2 = _; simp only; linarith
        · rw [e]; show h 3 - v - (X - v) = _; simp only; linarith
        · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
          have := hn j (foll_j hs hs' hf) ho hlt
          show h j - v = row _ (rk (palette hue) (d j))
          rw [rk_pal, this]; unfold row; ring
      rcases hr with hR | ⟨e, hR⟩
      · refine mk (.inr rfl) f4 own_4 hR fun j hj ho hlt => absurd hlt ?_
        rcases own_r hj ho with rfl | rfl
        · show ¬ |(1 / 2 : ℝ) - 5 / 2| < |(3 / 2 : ℝ) - 5 / 2|; norm_num [abs_of_neg]
        · exact lt_irrefl _
      · refine mk (.inl rfl) f5 own_5 hR fun j hj ho hlt => ?_
        rcases own_r hj ho with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact e

/-- **Unsound places**: leader `2` is `33/100` inside, further than every signal point. -/
theorem unsound_far (hs' : Rg s') (hS : Is S (fun _ => True) ini s' v H d) (hd : ∀ j, IsFoll j → d j = hue j) :
    ¬ Sound 6 (palette hue) S := by
  have m : ∀ j, scn ini s' v H d j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  rintro ⟨-, Ξ, ⟨-, -, hl⟩ | ⟨hg, -⟩⟩
  · have a := reach_l rgi hs' hS (hl _ base_l _ (m 2) (wide_of_near (near_2 (s' := s') rgi)))
    have key : ∀ {y φ : ℝ}, Real.cos φ ≤ 97 / 100 → ¬ Ray ini y Ξ φ := by
      rintro y φ h1 ⟨t, t0, t1, e1, -⟩
      unfold ini at e1
      nlinarith [mul_nonneg t0 (sub_nonneg.2 h1)]
    rw [hd 1 f1, hd 0 f0, show rho (hue 1) = 1 from rfl, show rho (hue 0) = 2 from rfl, an_11, an_02] at a
    rcases a with ⟨a, -⟩ | a | a
    · unfold ini at a; norm_num at a
    · exact key cos_15 a
    · exact key (by rw [Real.cos_pi_div_three]; norm_num) a
  · have g0 := (abs_le.1 (hg _ (m 0) (inner_j (s := ini) (s' := s') f0).foll).1).2
    have g1 := (abs_le.1 (hg _ (m 1) (inner_j (s := ini) (s' := s') f1).foll).1).1
    rw [off_scn, hd 0 f0, show hue 0 = 1 from rfl, r1] at g0
    rw [off_scn, hd 1 f1, show hue 1 = 0 from rfl, r0] at g1
    change (0 : ℝ) - v - (Ξ - (2 + 1 / 2)) ≤ 1 / 4 at g0
    change -(1 / 4) ≤ lift - 3 / 2 - v - (Ξ - (1 + 1 / 2)) at g1
    linarith [lift_lt]

/-- The gate is open if the places are sound for the own colour `a`. -/
theorem gate_of (hQ : Eye s s' h i Q) (hi : IsFoll i) (a : Fin 2)
    (hS : ∀ S, Is S (fun _ => True) s s' (h i) h (Function.update hue i a) → Sound 6 (palette hue) S) :
    Gate 6 (palette hue) Q (foldX s s' i) := by
  refine ⟨a, mem_pal a, fun _ => 1, fun _ => mem_pal 1, hS _ fun q => ?_⟩
  have key : ∀ j, ((scn s s' (h i) h (Function.update hue i a) j).1,
      if Inner 6 (scn s s' (h i) h (Function.update hue i a) j).1.1 then (scn s s' (h i) h (Function.update hue i a) j).2
        else (1 : Fin 2)) = scn s s' (h i) h (Function.update hue i a) j := by
    intro j
    by_cases hj : IsFoll j
    · rw [ite_eq_left (show Inner 6 (scn s s' (h i) h (Function.update hue i a) j).1.1 from inner_j hj)]
    · have e : Function.update hue i a j = 1 := by
        rcases Dodge.lead_cases hj with rfl | rfl
        · rw [Function.update_of_ne hi.1.symm]; rfl
        · rw [Function.update_of_ne hi.2.symm]; rfl
      refine Prod.ext rfl ?_
      show (if _ then Function.update hue i a j else (1 : Fin 2)) = Function.update hue i a j
      rw [e, ite_self]
  unfold Paint
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, -, rfl⟩ := (hQ.ins a p).1 hp
    exact ⟨j, trivial, key j⟩
  · rintro ⟨j, -, rfl⟩
    exact ⟨_, (hQ.ins a _).2 ⟨j, trivial, rfl⟩, key j⟩

/-- **A follower obeys a signal** for the rank `k` under `X`, from every place above that row and not above `X`. -/
theorem obeys_way (hQ : Eye s s' h i Q) (hi : IsFoll i) (a : Fin 2) (hs : Rg s) (hs' : Rg s') (hh : s < 0 ∨ h 0 ≠ h 1)
    {l : Fin 6} {b X : ℝ} {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (hb : Base 6 b) (hl : l ≠ i) (hn : Near (foldX s s' l) b) (ho : Own b (foldX s s' i)) (hX : h i ≤ X)
    (hr : X - ((k : ℝ) + 1 / 2) < h i)
    (he : (foldX s s' l, h l - h i) = sig 6 (palette hue).card b (X - h i) (foldX s s' i) k)
    (hg : ∀ j, j ≠ i → IsFoll j → Own b (foldX s s' j) → h j = X ∨ h j = X - ((rho (hue j) : ℝ) + 1 / 2))
    (hS : ∀ S, Is S (fun _ => True) s s' (h i) h (Function.update hue i a) → Sound 6 (palette hue) S) :
    GridStep 1 6 (palette hue) Q (foldX s s' i) (foldX s s' i, row (X - h i) k) := by
  obtain ⟨c1, c2⟩ := hQ.calm hs hh
  have sg : Signals 6 (palette hue) Q b (scn s s' (h i) h hue l).1 (X - h i) (foldX s s' i, 0) k := by
    refine ⟨he, k1, by rw [card_pal]; exact k2, ho, (inner_j hi).foll, fun q hq hf ho' _ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    refine good_iff.2 ?_
    rcases hg j hj (foll_j hs hs' hf) ho' with e | e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e]; ring)
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨inner_j hi, .inl ⟨gate_of hQ hi a hS, .inl ?_⟩⟩⟩⟩
  rw [hQ.neat hs hs']
  have hd : Two.Heed 6 (palette hue) Q (foldX s s' i) (foldX s s' i, row (X - h i) k) :=
    ⟨b, hb, _, hQ.mem hl, hn, X - h i, k, sg, by unfold row; linarith, by linarith, rfl⟩
  exact ⟨⟨_, b, hb, _, hQ.mem hl, hn, X - h i, k, sg, rfl⟩, .inl ⟨⟨_, hd⟩, hd⟩⟩

end scenes

/-! ## The four *Looks* -/

/-- The places in the plane, with the fixed heights. -/
abbrev spots (s s' : ℝ) : Fin 6 → P := SevenLowLooks.plc s s' H

theorem low_all : ∀ j, IsFoll j → lift - 3 / 2 ≤ H j := by
  have := lift_lt
  exact all_foll (by show lift - 3 / 2 ≤ 0; linarith) le_rfl le_rfl (by show lift - 3 / 2 ≤ 0; linarith)

/-- Leader `2` goes out. -/
theorem dest_2 : worldDest 1 (spots ini (-wid) 2) (othersOf (fun j => (spots ini (-wid) j, hue j)) 2) = pt (-1) (-dip) := by
  have q1 := lift_lt
  have q2 := dip_lt
  have q3 : ini < 0 := by unfold ini; norm_num
  refine SevenLowLooks.dest_of rgi.ok rgw.ok H 2 (z := (-3, 0)) (fun Q hQ => ?_)
    (by show -(1 / 2) - ini + (-3 - (-(5 / 2) - ini)) = _; ring) (by show (0 : ℝ) + -dip = _; ring)
  refine hQ.breaks rgi rgw (.inl q3) base_l (wide_of_near (near_2 rgi)) (offs_l _)
    (by rw [fx2]; linarith) (m := lift - 3 / 2) ⟨1, by decide, f1, rfl⟩ low_all
    (by show lift - 3 / 2 < -dip + 6; linarith) (fun c S hS => ?_) (.inl ⟨?_, ?_⟩)
  · exact unsound_far rgw hS (hue_foll (fun k => k.1 rfl) c)
  · show lift - 3 / 2 - -dip + 3 / 4 < 0; linarith
  · rw [out_l]; norm_num

/-- Leader `3` goes out. -/
theorem dest_3 : worldDest 1 (spots ini (-wid) 3) (othersOf (fun j => (spots ini (-wid) j, hue j)) 3) = pt 1 (-dip) := by
  have q1 := lift_lt
  have q2 := dip_lt
  have q3 : ini < 0 := by unfold ini; norm_num
  have q4 := wid_gt
  refine SevenLowLooks.dest_of rgi.ok rgw.ok H 3 (z := (3, 0)) (fun Q hQ => ?_)
    (by show 1 / 2 + -wid + (3 - (5 / 2 + -wid)) = _; ring) (by show (0 : ℝ) + -dip = _; ring)
  refine hQ.breaks rgi rgw (.inl q3) base_r (wide_of_near (near_3 rgw)) (offs_r _)
    (by rw [fx3]; linarith) (m := lift - 3 / 2) ⟨1, by decide, f1, rfl⟩ low_all
    (by show lift - 3 / 2 < -dip + 6; linarith) (fun c S hS => ?_) (.inl ⟨?_, ?_⟩)
  · exact unsound_far rgw hS (hue_foll (fun k => k.2 rfl) c)
  · show lift - 3 / 2 - -dip + 3 / 4 < 0; linarith
  · rw [out_r]; norm_num

/-- **Follower `4` is sent to its true row under `Ξ = 0`.** -/
theorem dest_4 : worldDest 1 (spots (-wid) (-wid) 4) (othersOf (fun j => (spots (-wid) (-wid) j, hue j)) 4) =
    pt (3 / 2) (-(3 / 2)) := by
  have q1 := lift_lt
  have q2 := lift_gt
  have q4 := wid_gt
  refine SevenLowLooks.dest_of rgw.ok rgw.ok H 4 (z := (foldX (-wid) (-wid) 4, row (0 - H 4) 1)) (fun Q hQ => ?_)
    (by show 3 / 2 + (_ - _) = _; ring)
    (by show row (0 - (lift - 3 / 2)) 1 + (lift - 3 / 2) = _; unfold row; push_cast; ring)
  refine obeys_way hQ f4 0 rgw rgw (.inl (by linarith)) le_rfl (by norm_num) base_r (l := 3) (X := 0) (by decide)
    (near_3 rgw) own_4 (by show lift - 3 / 2 ≤ 0; linarith) (by show 0 - (((1 : ℕ) : ℝ) + 1 / 2) < lift - 3 / 2; push_cast; linarith)
    ?_ (fun j hj hf ho => ?_) fun S hS => ?_
  · rw [sig_r (.inr rfl), an_41]
    refine Prod.ext ?_ ?_
    · show 5 / 2 + -wid = 5 / 2 - Real.cos (Real.pi / 12) / 3; unfold wid; ring
    · show -dip - (lift - 3 / 2) = 0 - (lift - 3 / 2) - Real.sin (Real.pi / 12) / 3; unfold dip; ring
  · rcases own_r hf ho with rfl | rfl
    · exact .inl rfl
    · exact absurd rfl hj
  rw [show Function.update hue 4 0 = hue from Function.update_eq_self 4 hue] at hS
  have a1 : Hit (-wid) (H 2) 0 (an 1 (rho (hue 1))) := by show Hit (-wid) (-dip) 0 (an 1 1); rw [an_11]; exact hit_15
  have a4 : Hit (-wid) (H 3) 0 (an 4 (rho (hue 4))) := by show Hit (-wid) (-dip) 0 (an 4 1); rw [an_41]; exact hit_15
  have b : (0 : ℝ) - ((rho 0 : ℝ) + 1 / 2) < lift - 3 / 2 ∧ lift - 3 / 2 < 0 := by rw [r0]; constructor <;> linarith
  exact sound_way rgw rgw hS (X := 0) ⟨0, 4, f0, f4, by decide⟩
    (all_foll (.inl rfl) (.inr (.inr ⟨b, .inl ⟨.inr rfl, a1⟩⟩)) (.inr (.inr ⟨b, .inr ⟨.inr rfl, a4⟩⟩)) (.inl rfl))
    (.inl a1.ray) (.inl a4.ray)

/-- **Follower `5` is sent to the row of the wrong rank `2` under the risen `Ξ = lift`.** -/
theorem dest_5 : worldDest 1 (spots (-(1 / 6)) (-(1 / 6)) 5)
    (othersOf (fun j => (spots (-(1 / 6)) (-(1 / 6)) j, hue j)) 5) = pt (5 / 2) (lift - 5 / 2) := by
  have q1 := lift_lt
  have q2 := lift_gt
  have g : lift - 3 / 2 = lift - ((rho 0 : ℝ) + 1 / 2) := by rw [r0]; norm_num
  refine SevenLowLooks.dest_of rg6.ok rg6.ok H 5 (z := (foldX (-(1 / 6)) (-(1 / 6)) 5, row (lift - H 5) 2)) (fun Q hQ => ?_)
    (by show 5 / 2 + (_ - _) = _; ring)
    (by show row (lift - 0) 2 + 0 = _; unfold row; push_cast; ring)
  refine obeys_way hQ f5 1 rg6 rg6 (.inl (by norm_num)) (by norm_num) le_rfl base_r (l := 3) (X := lift) (by decide)
    (near_3 rg6) own_5 (by show (0 : ℝ) ≤ lift; linarith) (by show lift - (((2 : ℕ) : ℝ) + 1 / 2) < 0; push_cast; linarith)
    ?_ (fun j hj hf ho => ?_) fun S hS => ?_
  · rw [sig_r (.inl rfl), an_52, sin_three, Real.cos_pi_div_three]
    refine Prod.ext ?_ ?_
    · show 5 / 2 + -(1 / 6) = 5 / 2 - 1 / 2 / 3; norm_num
    · show -dip - 0 = lift - 0 - dep; unfold lift; ring
  · rcases own_r hf ho with rfl | rfl
    · exact absurd rfl hj
    · exact .inr g
  have a0 : Hit (-(1 / 6)) (H 2) lift (an 0 (rho (Function.update hue 5 1 0))) := by
    show Hit (-(1 / 6)) (-dip) lift (an 0 2); rw [an_02]; exact hit_60
  have a5 : Hit (-(1 / 6)) (H 3) lift (an 5 (rho (Function.update hue 5 1 5))) := by
    show Hit (-(1 / 6)) (-dip) lift (an 5 2); rw [an_52]; exact hit_60
  have b : lift - ((rho 1 : ℝ) + 1 / 2) < 0 ∧ 0 < lift := by rw [r1]; constructor <;> linarith
  exact sound_way rg6 rg6 hS (X := lift) ⟨0, 4, f0, f4, by decide⟩
    (all_foll (.inr (.inr ⟨b, .inl ⟨.inl rfl, a0⟩⟩)) (.inr (.inl g)) (.inr (.inl g)) (.inr (.inr ⟨b, .inr ⟨.inl rfl, a5⟩⟩)))
    (.inr ⟨g, a0.ray⟩) (.inr ⟨g, a5.ray⟩)

/-! ## The run -/

/-- The world: the team of `SevenLowLooks` with another start. -/
def team : ColouredWorld := ⟨6, 2, hue, spots ini (-wid)⟩

theorem team_wf : team.WellFormed := ⟨by show 0 < 6; norm_num, plc_inj rgi.ok rgw.ok _, hue_two⟩

/-- The world, with its conditions. -/
abbrev rw₀ : SepWorld := ⟨team, team_wf⟩

/-- The event runs on this world. -/
abbrev RRun := SepERun (axesAt dl) program rw₀.1 rw₀.junk

/-- The events. -/
def evs : ℕ → Ev 6 P
  | 0 => .look 2
  | 1 => .compute 2
  | 2 => .look 3
  | 3 => .compute 3
  | 4 => .progress 2 (pt (-(1 / 2) - -wid) (-dip))
  | 5 => .look 4
  | 6 => .compute 4
  | 7 => .progress 2 (pt (-(1 / 2) - -(1 / 6)) (-dip))
  | 8 => .progress 3 (pt (1 / 2 + -(1 / 6)) (-dip))
  | 9 => .look 5
  | 10 => .compute 5
  | _ => .idle

/-- The run, before it is made fair.  Every move is to its end. -/
def run₀ : RRun := ⟨startConf (axesAt dl) team, evs, fun _ => stopAdv 1⟩

/-- The spare colour of this world is that of `SevenLowLooks`. -/
theorem junk_same : (rw₀.junk : Fin 2) = SevenLowLooks.tw.junk := by
  have h1 : (rw₀.junk : Fin 2) = hue 0 := rfl
  have h2 : (SevenLowLooks.tw.junk : Fin 2) = hue 0 := rfl
  exact h1.trans h2.symm

/-- One event of the run. -/
theorem step_go (t : ℕ) : run₀.state (t + 1) = go 1 (run₀.state t) (evs t) :=
  congrArg (fun k : Fin 2 => (run₀.state t : TState).run (progAlg (axesAt dl) program 6 2 k) (colouredPaths (axesAt dl) 6 2)
    (stopAdv 1) (evs t)) junk_same

/-- The targets of the leaders: `1/2` outside, at their height. -/
def Out (s : TState) : Prop := s.phase 2 = .moving (pt (-1) (-dip)) ∧ s.phase 3 = .moving (pt 1 (-dip))

/-- The places are those of the fixed heights; from time `4` on both leaders are on their way out. -/
def Flat (u : ℕ) (s : TState) : Prop := (∃ a b, Rg a ∧ Rg b ∧ At s (spots a b)) ∧ (4 ≤ u → Out s)

/-- **The state at time `t`**: places and pending targets; every earlier state was `Flat`. -/
structure Tk (t : ℕ) (a b : ℝ) (g : Fin 6 → Option P) : Prop where
  ha : Rg a
  hb : Rg b
  at_ : At (run₀.state t) (spots a b)
  phase : ∀ j : Fin 6, (run₀.state t).phase j = ph (g j)
  out : 4 ≤ t → g 2 = some (pt (-1) (-dip)) ∧ g 3 = some (pt 1 (-dip))
  old : ∀ u < t, Flat u (run₀.state u)

theorem Tk.fine {t : ℕ} {a b : ℝ} {g : Fin 6 → Option P} (K : Tk t a b g) : ∀ u ≤ t, Flat u (run₀.state u) := by
  intro u hu
  rcases hu.lt_or_eq with h' | rfl
  · exact K.old u h'
  · refine ⟨⟨a, b, K.ha, K.hb, K.at_⟩, fun h4 => ⟨?_, ?_⟩⟩
    · rw [K.phase, (K.out h4).1]; rfl
    · rw [K.phase, (K.out h4).2]; rfl

/-- A *Look* leaves the phases of the others. -/
theorem look_phase {s : TState} {i : Fin 6} (hi : s.phase i = .idle) {j : Fin 6} (hj : j ≠ i) :
    (go 1 s (.look i)).phase j = s.phase j := by
  have e1 : go 1 s (.look i) = { s with phase := Function.update s.phase i (.looked (stopAdv 1) s.seen) } :=
    run_look s (stopAdv 1) i hi
  rw [e1]; exact Function.update_of_ne hj _ _

theorem Tk.look {t : ℕ} {a b : ℝ} {g g' : Fin 6 → Option P} (K : Tk t a b g) (i : Fin 6)
    (e1 : evs t = .look i) (e2 : evs (t + 1) = .compute i) (hi : g i = none) {D : P}
    (hD : worldDest 1 (spots a b i) (othersOf (fun j => (spots a b j, hue j)) i) = D)
    (hg : g' = Function.update g i (some D)) (ht : t ≠ 3) (hF : 4 ≤ t → 2 ≠ i ∧ 3 ≠ i)
    (ho : 4 ≤ t + 2 → g' 2 = some (pt (-1) (-dip)) ∧ g' 3 = some (pt 1 (-dip))) : Tk (t + 2) a b g' := by
  subst hg
  have hp : (run₀.state t).phase i = .idle := by rw [K.phase, hi]; rfl
  obtain ⟨a1, -, a2, a3, a4⟩ := K.at_.look hp 1 1 (stop_at hD (.inl ⟨rfl, rfl⟩))
  have s1 : run₀.state (t + 1) = go 1 (run₀.state t) (.look i) := by rw [← e1]; exact step_go t
  have s2 : run₀.state (t + 2) = go 1 (go 1 (run₀.state t) (.look i)) (.compute i) := by
    rw [← s1, ← e2]; exact step_go (t + 1)
  refine ⟨K.ha, K.hb, by rw [s2]; exact a2, fun j => ?_, ho, fun u hu => ?_⟩
  · rw [s2]
    by_cases hj : j = i
    · subst hj; rw [a4, Function.update_self]; rfl
    · rw [a3 j hj, Function.update_of_ne hj]; exact K.phase j
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h' | rfl
    · exact K.fine u (by omega)
    · refine ⟨⟨a, b, K.ha, K.hb, by rw [s1]; exact a1⟩, fun h4 => ?_⟩
      have h4' : 4 ≤ t := by omega
      have o := (K.fine t le_rfl).2 h4'
      rw [s1]
      exact ⟨(look_phase hp (hF h4').1).trans o.1, (look_phase hp (hF h4').2).trans o.2⟩

theorem Tk.go {t : ℕ} {a b a' b' : ℝ} {g : Fin 6 → Option P} (K : Tk t a b g) (i : Fin 6) {q y : P}
    (e1 : evs t = .progress i q) (hi : g i = some y) (ha' : Rg a') (hb' : Rg b') (hq : spots a' b' i = q)
    (hp : ∀ j, j ≠ i → spots a' b' j = spots a b j) (hs : q ∈ segment ℝ (spots a b i) y) (ht : 4 ≤ t) : Tk (t + 1) a' b' g := by
  have hph : (run₀.state t).phase i = .moving y := by rw [K.phase, hi]; rfl
  obtain ⟨a1, a2⟩ := K.at_.progress hph 1 hs
  have s1 : run₀.state (t + 1) = SevenLowLooks.go 1 (run₀.state t) (.progress i q) := by rw [← e1]; exact step_go t
  refine ⟨ha', hb', ?_, fun j => ?_, fun _ => K.out ht, fun u hu => K.fine u (by omega)⟩
  · rw [s1, update_ext (f := spots a' b') (g := spots a b) hq hp]; exact a1
  · rw [s1, a2]; exact K.phase j

/-- The target of a robot on its way. -/
abbrev way (x y : ℝ) : Option P := some (pt x y)

theorem t0 : Tk 0 ini (-wid) ![none, none, none, none, none, none] :=
  ⟨rgi, rgw, fun _ => rfl, fun j => by fin_cases j <;> rfl, fun h => absurd h (by norm_num), fun u hu => absurd hu (Nat.not_lt_zero u)⟩

theorem t2 : Tk 2 ini (-wid) ![none, none, way (-1) (-dip), none, none, none] :=
  t0.look 2 rfl rfl rfl dest_2 (by funext j; fin_cases j <;> rfl) (by norm_num) (fun h => absurd h (by norm_num))
    (fun h => absurd h (by norm_num))

theorem t4 : Tk 4 ini (-wid) ![none, none, way (-1) (-dip), way 1 (-dip), none, none] :=
  t2.look 3 rfl rfl rfl dest_3 (by funext j; fin_cases j <;> rfl) (by norm_num) (fun h => absurd h (by norm_num))
    (fun _ => ⟨rfl, rfl⟩)

theorem t5 : Tk 5 (-wid) (-wid) ![none, none, way (-1) (-dip), way 1 (-dip), none, none] := by
  have p1 := wid_lt
  have p2 := wid_gt
  refine t4.go 2 rfl rfl rgw rgw rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_ le_rfl
  exact seg_h' (x := -dip) (a := -(1 / 2) - ini) (by unfold ini; linarith) (by linarith) (by unfold ini; norm_num)

theorem t7 : Tk 7 (-wid) (-wid) ![none, none, way (-1) (-dip), way 1 (-dip), way (3 / 2) (-(3 / 2)), none] :=
  t5.look 4 rfl rfl rfl dest_4 (by funext j; fin_cases j <;> rfl) (by norm_num) (fun _ => ⟨by decide, by decide⟩)
    (fun _ => ⟨rfl, rfl⟩)

theorem t8 : Tk 8 (-(1 / 6)) (-wid) ![none, none, way (-1) (-dip), way 1 (-dip), way (3 / 2) (-(3 / 2)), none] := by
  have p1 := wid_lt
  have p2 := wid_gt
  refine t7.go 2 rfl rfl rg6 rgw rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_ (by norm_num)
  exact seg_h' (x := -dip) (a := -(1 / 2) - -wid) (by linarith) (by norm_num) (by linarith)

theorem t9 : Tk 9 (-(1 / 6)) (-(1 / 6)) ![none, none, way (-1) (-dip), way 1 (-dip), way (3 / 2) (-(3 / 2)), none] := by
  have p1 := wid_lt
  have p2 := wid_gt
  refine t8.go 3 rfl rfl rg6 rg6 rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_ (by norm_num)
  exact seg_h (x := -dip) (a := 1 / 2 + -wid) (by linarith) (by norm_num) (by linarith)

theorem t11 : Tk 11 (-(1 / 6)) (-(1 / 6))
    ![none, none, way (-1) (-dip), way 1 (-dip), way (3 / 2) (-(3 / 2)), way (5 / 2) (lift - 5 / 2)] :=
  t9.look 5 rfl rfl rfl dest_5 (by funext j; fin_cases j <;> rfl) (by norm_num) (fun _ => ⟨by decide, by decide⟩)
    (fun _ => ⟨rfl, rfl⟩)

/-- Leader `3` at time `5` is on the signal point for the **true** rank of follower `4` under `Ξ = 0`. -/
theorem shows_true : (foldX (-wid) (-wid) 3, -dip) =
    sig 6 (palette hue).card (5 / 2) 0 (foldX (-wid) (-wid) 4) (rk (palette hue) (hue 4)) := by
  rw [sig_r (.inr rfl), rk_pal, show rho (hue 4) = 1 from rfl, an_41]
  refine Prod.ext ?_ ?_
  · show 5 / 2 + -wid = 5 / 2 - Real.cos (Real.pi / 12) / 3; unfold wid; ring
  · show -dip = 0 - Real.sin (Real.pi / 12) / 3; unfold dip; ring

/-- Leader `3` at time `9` is on the signal point for the rank `2` of follower `5` under `Ξ = lift`. -/
theorem shows_wrong : (foldX (-(1 / 6)) (-(1 / 6)) 3, -dip) =
    sig 6 (palette hue).card (5 / 2) lift (foldX (-(1 / 6)) (-(1 / 6)) 5) 2 := by
  rw [sig_r (.inl rfl), an_52, sin_three, Real.cos_pi_div_three]
  refine Prod.ext ?_ ?_
  · show 5 / 2 + -(1 / 6) = 5 / 2 - 1 / 2 / 3; norm_num
  · show -dip = lift - dep; unfold lift; ring

/-- **The common `Ξ` rises without a dive, in an admitted run from an idle start that is a frame.**  Up to time `11` all heights
are those of the start, so no robot goes down.  At time `5` leader `3` calls follower `4` to its row under `Ξ = 0`; at time `9`,
still on the same way out, it calls follower `5`, of rank `1`, to the row of the rank `2` under `Ξ = lift > 0`, and both obey. -/
theorem rise_run : ∃ r : RRun, EAdmitted (axesAt dl) rw₀.1 r ∧
    IsFrame rw₀.1.n 1 0 (Finset.univ.image rw₀.1.start) ∧ (∀ i : Fin 6, aimAt r 0 i = r.posAt 0 i) ∧
    (∀ u ≤ 11, ∃ a b, Rg a ∧ Rg b ∧ r.posAt u = spots a b) ∧
    (r.posAt 5 = spots (-wid) (-wid) ∧ aimAt r 6 (4 : Fin 6) = pt (3 / 2) (row 0 (rk (palette hue) (hue 4)))) ∧
    (r.posAt 9 = spots (-(1 / 6)) (-(1 / 6)) ∧ aimAt r 10 (5 : Fin 6) = pt (5 / 2) (row lift 2) ∧
      rk (palette hue) (hue 5) = 1 ∧ 9 / 50 < lift) ∧
    ∀ u, 4 ≤ u → u ≤ 11 → aimAt r u (2 : Fin 6) = pt (-1) (-dip) ∧ aimAt r u (3 : Fin 6) = pt 1 (-dip) := by
  have hs := glue_state run₀ 11 tailEv (fun _ => stopAdv 1)
  have hadm : EAdmitted (axesAt dl) rw₀.1 (glue run₀ 11 tailEv (fun _ => stopAdv 1)) := ⟨rfl, glue_fair run₀ 11 _,
    glue_adv run₀ 11 _ _ _ (fun _ => stopAdv_ok dl _) fun _ => stopAdv_ok dl 1⟩
  obtain ⟨r, hr⟩ : ∃ r : RRun, r = glue run₀ 11 tailEv (fun _ => stopAdv 1) := ⟨_, rfl⟩
  rw [← hr] at hs hadm
  have pos : ∀ t ≤ 11, ∀ p, At (run₀.state t) p → r.posAt t = p := fun t ht p hA => by
    funext i
    exact (congrArg (fun s : TState => (s.conf i).1.1) (hs t ht)).trans (congrArg (fun c => c.1.1) (hA i))
  have aim : ∀ t ≤ 11, ∀ i : Fin 6, aimAt r t i = Two.aimBy program (run₀.state t) i := fun t ht i =>
    congrArg (fun s : TState => Two.aimBy program s i) (hs t ht)
  have i4 : (run₀.state 5).phase (4 : Fin 6) = .idle := t5.phase 4
  have i5 : (run₀.state 9).phase (5 : Fin 6) = .idle := t9.phase 5
  have L := t5.at_.look i4 1 1 (stop_at (τ := 1) dest_4 (.inl ⟨rfl, rfl⟩))
  have L' := t9.at_.look i5 1 1 (stop_at (τ := 1) dest_5 (.inl ⟨rfl, rfl⟩))
  refine ⟨r, hadm, frame_at rgi.ok rgw.ok _, fun i => ?_, fun u hu => ?_, ⟨pos 5 (by norm_num) _ t5.at_, ?_⟩,
    ⟨pos 9 (by norm_num) _ t9.at_, ?_, rk_pal _, lift_gt⟩, fun u h4 hu => ?_⟩
  · have key : ∀ i : Fin 6, ph ((![none, none, none, none, none, none] : Fin 6 → Option P) i) = .idle := fun i => by
      fin_cases i <;> rfl
    have i0 : (run₀.state 0).phase i = .idle := (t0.phase i).trans (key i)
    refine Eq.trans ?_ (congrFun (pos 0 (by norm_num) _ t0.at_) i).symm
    refine (aim 0 (by norm_num) i).trans ?_
    unfold Two.aimBy; rw [i0]
    exact congrArg (fun c => c.1.1) (t0.at_ i)
  · obtain ⟨⟨a, b, ha, hb, hA⟩, -⟩ := t11.fine u hu
    exact ⟨a, b, ha, hb, pos u hu _ hA⟩
  · refine ((aim 6 (by norm_num) 4).trans ((congrArg (fun s : TState => Two.aimBy program s 4) (step_go 5)).trans L.2.1)).trans ?_
    rw [rk_pal, show rho (hue 4) = 1 from rfl]; congr 1; unfold row; norm_num
  · refine ((aim 10 (by norm_num) 5).trans ((congrArg (fun s : TState => Two.aimBy program s 5) (step_go 9)).trans L'.2.1)).trans ?_
    congr 1; unfold row; norm_num
  · obtain ⟨-, o⟩ := t11.fine u hu
    obtain ⟨o2, o3⟩ := o h4
    refine ⟨(aim u hu 2).trans ?_, (aim u hu 3).trans ?_⟩
    · unfold Two.aimBy; rw [o2]
    · unfold Two.aimBy; rw [o3]

end SevenRise

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
