module

public import MobilityMatters.Survey.Separation.Async.RevisedSix
public import MobilityMatters.Survey.Separation.Async.FourStart

@[expose] public section

/-!
# Sixth revision for `separation/async`: `StartPotential` is false

Hub task 7101.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own sixth revision** (`Async/RevisedSix.lean`, task
7047), never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-189: for some height `Ξ` the potential never rises before the start is over, and it drops at every return | `not_startPotential : ¬ StartPotential` | REFUTED: the negation is PROVED, no hypothesis |
| one admitted run from a frame in which every `Ξ` fails `PhiDrops` | `Caller.bad_run` | PROVED, `n = 6`, three colours, `δ = 1` |
| the two *Looks* of the run | `Caller.dest_0`, `Caller.dest_4` | PROVED |
| the start is not over at the times `0, …, 6` | `Caller.not_over`, `Caller.not_clean` | PROVED, for the states of the run |
| one cycle of a robot, event by event | `Caller.cycle` | PROVED, for a robot that is not stopped on its way |
| `NoReturn` alone | | NOT STATED: the run has no return |
| `StartCommits6`, `StartLength` | | NOT STATED: this file does not refute them |

**What follows for `Async/RevisedSix.lean`.**  `start_of`, `main_of_parts` and `theorem2_of_parts` have a hypothesis that
is false (`StartPotential`), so they prove nothing until the potential is changed.  The program itself is not refuted.

## The run

Folded units, spacing `1`; the robots `2` and `3` lead and stand on their base columns.  `Ξ = 7/2` has the rows `2`, `1`,
`0` for the colours `0`, `1`, `2`.

| robot | 0 | 1 | 2 (leads) | 3 (leads) | 4 | 5 |
|---|---|---|---|---|---|---|
| colour | 2 | 1 | 0 | 2 | 0 | 1 |
| height | 1/4 | 1 | 1 | 0 | 2 | 1 |

All robots are idle.  Every robot is on the row of its colour, except that follower `0` is `1/4` above it and leader `2` is
on the row of the colour `1`.  So the places are not sound.  A follower cannot see its own colour, and the gate (rule F)
allows any colours of the leaders, so the gate is open for the followers.

1. Follower `0` looks: its call is over, since leader `3` is on its row.  Its target is its row, the height `0`; it goes
   there.
2. Follower `4` looks.  Leader `2` has its colour and is not on its row, so follower `4` calls it: up by `1/4`, to `9/4`.
   It goes there.

**Every `Ξ` other than `7/2` fails at the first *Look*.**  The kind of the start is `0`.  Leader `3` was strictly below all
places and targets of followers, with rank `1`; the new target `0` is at its height, so its rank is `2`.

**`Ξ = 7/2` fails when follower `4` arrives.**  Before, all followers are at their rows: `ServeKind` asks for one that is
not, so the kind is `1`, a final phase.  Now follower `4` is `1/4` above its row, and it is the only one that is off.  This
is still `FinalKind`, but **a caller above its row also has the shape of `ServeKind`**: one follower of a half between its row
and `Ξ`, all others on their rows.  `kind` tests `ServeKind` first, so the kind rises from `1` to `2`.

## Tests: evidence, not a proof

A new C++ program with the rule, `kind`, `rank` and the ends of the start written from the Lean text; doubles, tolerance
`10⁻⁷`, not exact arithmetic.  Random walks (at most 70 events) from idle frames; moves stop at the heights of other robots,
on rows, on rays and at the abscissae of signal points.  Every candidate `Ξ` is tested against the whole walk.  Walks are
random, so nothing here is a complete search, and it does not contain the control for the fifth revision.

* **The definitions of `RevisedSix`**: about `3.2·10⁸` steps, `n = 5, …, 8`, two and three colours; one walk in which every
  `Ξ` fails, `n = 6` with three colours.  The run above is a shorter form of this walk, without its breaks.
* **With `FinalKind` tested before `ServeKind`** (not a definition of the library): about `2.7·10⁸` steps, `n = 5, …, 8`, no
  walk in which every `Ξ` fails.  This is a hint for a next design, not a claim.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace Caller

open Dodge (spotX foldX base_six cellOf inner_of In in_zero spotX_mono fold_l cell_at cell_pos frame_at shape_at
  not_odd_six half_six)

/-! ## The team -/

/-- The colours of the six robots.  The robots `2` and `3` lead. -/
def colW : Fin 6 → Fin 3 := ![2, 1, 0, 2, 0, 1]

/-- The heights: only the followers `0` and `4` move, at the heights `a` and `b`. -/
def hts (a b : ℝ) : Fin 6 → ℝ := ![a, 1, 1, 0, b, 1]

/-- The places in the plane; both leaders are on their base columns. -/
abbrev plc (a b : ℝ) : Fin 6 → P := cexPos (spotX 0 0) (hts a b)

/-- The same places in folded grid units. -/
def fld (a b : ℝ) (j : Fin 6) : ℝ × ℝ := (foldX 0 0 j, hts a b j)

theorem plc_inj (a b : ℝ) : Function.Injective (plc a b) := cexPos_inj (spotX_mono in_zero.ok in_zero.ok)

/-- The world: robot `0` starts `1/4` above its row. -/
def team : ColouredWorld := ⟨6, 3, colW, plc (1 / 4) 2⟩

theorem team_wf : team.WellFormed :=
  ⟨by show 0 < 6; norm_num, plc_inj _ _, by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ colW j = colW i
    decide⟩

/-- The world, with its conditions. -/
abbrev tw : SepWorld := ⟨team, team_wf⟩

theorem shape_plc (a b : ℝ) : shape 6 1 0 (plc a b) = fld a b := funext fun j => shape_at in_zero.ok in_zero.ok _ j

theorem fx2 : foldX 0 0 2 = -(5 / 2) := by show -(5 / 2 : ℝ) - 0 = _; norm_num
theorem fx3 : foldX 0 0 3 = 5 / 2 := by show (5 / 2 : ℝ) + 0 = _; norm_num

theorem rk_0 : rk (Finset.univ : Finset (Fin 3)) 0 = 1 := by unfold rk; decide
theorem rk_1 : rk (Finset.univ : Finset (Fin 3)) 1 = 2 := by unfold rk; decide
theorem rk_2 : rk (Finset.univ : Finset (Fin 3)) 2 = 3 := by unfold rk; decide
theorem card_three : (Finset.univ : Finset (Fin 3)).card = 3 := by simp

theorem pal_univ : palette colW = Finset.univ := by
  ext c
  refine ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_image.2 ?_⟩
  fin_cases c
  · exact ⟨2, Finset.mem_univ _, rfl⟩
  · exact ⟨1, Finset.mem_univ _, rfl⟩
  · exact ⟨0, Finset.mem_univ _, rfl⟩

theorem ne01 : ¬ (0 : Fin 3) = 1 := by decide
theorem ne02 : ¬ (0 : Fin 3) = 2 := by decide
theorem ne12 : ¬ (1 : Fin 3) = 2 := by decide

theorem base_l : Base 6 (-(5 / 2)) := (base_six _).2 (.inr rfl)
theorem base_r : Base 6 (5 / 2) := (base_six _).2 (.inl rfl)

theorem wide_at_l : Wide (-(5 / 2)) (-(5 / 2)) := by rw [wide_neg_half (by norm_num)]; constructor <;> norm_num
theorem wide_at_r : Wide (5 / 2) (5 / 2) := by rw [wide_half (by norm_num)]; constructor <;> norm_num

theorem inner_0 : Inner 6 (-(1 / 2)) := inner_of (by norm_num [abs_of_pos])
theorem inner_1 : Inner 6 (-(3 / 2)) := inner_of (by norm_num [abs_of_pos])
theorem inner_4 : Inner 6 (3 / 2) := inner_of (by norm_num [abs_of_pos])
theorem inner_5 : Inner 6 (1 / 2) := inner_of (by norm_num [abs_of_pos])

/-! ## What a robot sees -/

/-- **A signal point is at least `1/6` off the base column**, for six robots and three colours. -/
theorem signal_far {Q : GridView 3} {b Ξ : ℝ} {l T : ℝ × ℝ} {k : ℕ} (hb : Base 6 b)
    (hT : OnCol 6 T.1) (h : Signals 6 Finset.univ Q b l Ξ T k) : 1 / 6 ≤ |l.1 - b| := by
  obtain ⟨e, h1, h3, ho, hf, -⟩ := h
  rw [card_three] at e h3
  obtain ⟨i, σ, hi, hin, hσ, eT⟩ := col_offset hb hT ho hf
  rw [eT, sig_eval 6 3 b Ξ k hi hσ] at e
  have hc : 1 / 2 ≤ Real.cos (theta 6 3 i k) := by
    rw [← Real.cos_pi_div_three]
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hi2 : (i : ℝ) ≤ 2 := by exact_mod_cast (by omega : i ≤ 2)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have hk2 : (k : ℝ) ≤ 3 := by exact_mod_cast h3
    have e1 : theta 6 3 i k = (((i : ℝ) - 1) * 3 + k) * (Real.pi / 18) := by
      unfold theta; push_cast; norm_num
    have hp : 0 < Real.pi / 18 := by positivity
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ (by linarith [Real.pi_pos]) ?_
    · rw [e1]; exact mul_nonneg (by linarith) hp.le
    · rw [e1]
      calc _ ≤ 6 * (Real.pi / 18) := mul_le_mul_of_nonneg_right (by linarith) hp.le
        _ = Real.pi / 3 := by ring
  have e2 : l.1 - b = σ * (Real.cos (theta 6 3 i k) / 3) := by rw [e]; ring
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [e2, abs_mul, hσ1, one_mul, abs_of_nonneg (by linarith)]; linarith

/-- All six robots, heights from `v`: the follower `0` is at the height `a`, the leader `2` has the colour `d`. -/
def All (a v : ℝ) (d : Fin 3) (S : GridView 3) : Prop :=
  ∀ q, q ∈ S ↔ q = ((-(1 / 2), a - v), 2) ∨ q = ((-(3 / 2), 1 - v), 1) ∨ q = ((-(5 / 2), 1 - v), d) ∨
    q = ((5 / 2, 0 - v), 2) ∨ q = ((3 / 2, 2 - v), 0) ∨ q = ((1 / 2, 1 - v), 1)

section view

variable {a v : ℝ} {d : Fin 3} {S : GridView 3}

theorem off_2 (x h v : ℝ) : off Finset.univ (7 / 2 - v) (((x, h - v), 2) : (ℝ × ℝ) × Fin 3) = h := by
  unfold off row; rw [rk_2]; push_cast; ring

theorem off_1 (x h v : ℝ) : off Finset.univ (7 / 2 - v) (((x, h - v), 1) : (ℝ × ℝ) × Fin 3) = h - 1 := by
  unfold off row; rw [rk_1]; push_cast; ring

theorem off_0 (x h v : ℝ) : off Finset.univ (7 / 2 - v) (((x, h - v), 0) : (ℝ × ℝ) × Fin 3) = h - 2 := by
  unfold off row; rw [rk_0]; push_cast; ring

theorem All.foll (h : All a v d S) {q : (ℝ × ℝ) × Fin 3} (hq : q ∈ S) (hf : Foll 6 q.1.1) :
    q = ((-(1 / 2), a - v), 2) ∨ q = ((-(3 / 2), 1 - v), 1) ∨ q = ((3 / 2, 2 - v), 0) ∨ q = ((1 / 2, 1 - v), 1) := by
  rcases (h q).1 hq with e | e | rfl | rfl | e | e
  · exact .inl e
  · exact .inr (.inl e)
  · exact absurd (by show |_| < _; norm_num) (hf _ base_l)
  · exact absurd (by show |_| < _; norm_num) (hf _ base_r)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))

theorem All.lead (h : All a v d S) {q : (ℝ × ℝ) × Fin 3} (hq : q ∈ S) {b : ℝ} (hb : Base 6 b) (hw : Wide q.1.1 b) :
    (b = -(5 / 2) ∧ q = ((-(5 / 2), 1 - v), d)) ∨ (b = 5 / 2 ∧ q = ((5 / 2, 0 - v), 2)) := by
  rcases (h q).1 hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hw (inner_0 b hb)
  · exact absurd hw (inner_1 b hb)
  · exact .inl ⟨wide_unique (by norm_num) hb base_l hw wide_at_l, rfl⟩
  · exact .inr ⟨wide_unique (by norm_num) hb base_r hw wide_at_r, rfl⟩
  · exact absurd hw (inner_4 b hb)
  · exact absurd hw (inner_5 b hb)

/-- Only the follower `0` can be off its row. -/
theorem All.off_ne (h : All a v d S) {q : (ℝ × ℝ) × Fin 3} (hq : q ∈ S) (hf : Foll 6 q.1.1)
    (ho : off Finset.univ (7 / 2 - v) q ≠ 0) : q = ((-(1 / 2), a - v), 2) := by
  rcases h.foll hq hf with e | rfl | rfl | rfl
  · exact e
  · exact absurd ((off_1 ..).trans (by norm_num)) ho
  · exact absurd ((off_0 ..).trans (by norm_num)) ho
  · exact absurd ((off_1 ..).trans (by norm_num)) ho

theorem All.mem0 (h : All a v d S) : ((-(1 / 2), a - v), 2) ∈ S := (h _).2 (.inl rfl)
theorem All.mem1 (h : All a v d S) : ((-(3 / 2), 1 - v), 1) ∈ S := (h _).2 (.inr (.inl rfl))
theorem All.mem2 (h : All a v d S) : ((-(5 / 2), 1 - v), d) ∈ S := (h _).2 (.inr (.inr (.inl rfl)))
theorem All.mem3 (h : All a v d S) : ((5 / 2, 0 - v), 2) ∈ S := (h _).2 (.inr (.inr (.inr (.inl rfl))))
theorem All.mem4 (h : All a v d S) : ((3 / 2, 2 - v), 0) ∈ S := (h _).2 (.inr (.inr (.inr (.inr (.inl rfl)))))
theorem All.mem5 (h : All a v d S) : ((1 / 2, 1 - v), 1) ∈ S := (h _).2 (.inr (.inr (.inr (.inr (.inr rfl)))))

/-- The follower `0` above its row calls the leader of the other half. -/
theorem All.calls (h : All a v d S) (ha : 0 < a) :
    Calls 6 Finset.univ S (7 / 2 - v) ((-(1 / 2), a - v), 2) (5 / 2) := by
  refine ⟨base_r, fun q hq hf hc => ?_, .inr ⟨by rw [off_2]; exact ha, ?_⟩⟩
  · rcases h.foll hq hf with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact absurd hc ne12
    · exact absurd hc ne02
    · exact absurd hc ne12
  · show ¬ (0 : ℝ) ≤ -(1 / 2) * (5 / 2); norm_num

/-- If leader `2` had the colour `1`, the places would be sound. -/
theorem All.sound (h : All a v 1 S) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) : Sound 6 Finset.univ S := by
  have placed : ∀ b, Base 6 b → ∀ l ∈ S, Wide l.1.1 b → Placed 6 Finset.univ S b (7 / 2 - v) l := by
    intro b hb l hl hw
    rcases h.lead hl hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨_, h.mem1, inner_1.foll, rfl⟩, rfl, ?_⟩
      unfold Right row; rw [rk_1]; push_cast; ring
    · refine ⟨⟨_, h.mem0, inner_0.foll, rfl⟩, rfl, ?_⟩
      unfold Right row; rw [rk_2]; push_cast; ring
  refine ⟨fun b hb l hl hw => ?_, 7 / 2 - v, .inr ⟨fun q hq hf => ?_, fun b hb l hl hw => .inl (placed b hb l hl hw)⟩⟩
  · rcases h.lead hl hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by show |_| < _; norm_num, ?_⟩
      unfold Outside; rw [ite_eq_right (by norm_num)]; simp
    · refine ⟨by show |_| < _; norm_num, ?_⟩
      unfold Outside; rw [ite_eq_right (by norm_num)]; simp
  · by_cases ho : off Finset.univ (7 / 2 - v) q = 0
    · exact ⟨by rw [ho, abs_zero]; norm_num, fun hc => absurd ho hc⟩
    · obtain rfl := h.off_ne hq hf ho
      rw [off_2] at ho ⊢
      have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm ho)
      refine ⟨by rwa [abs_of_nonneg ha], fun _ => ⟨fun q' hq' hf' ho' => ?_, ?_, ?_⟩⟩
      · rw [h.off_ne hq' hf' ho']
      · exact ⟨5 / 2, _, h.mem3, wide_at_r, rfl, h.calls ha0⟩
      · exact fun b hb l hl hw => ⟨fun _ _ _ _ => placed b hb l hl hw, fun _ => placed b hb l hl hw,
          fun _ => .inl (placed b hb l hl hw)⟩

/-- The painting of the leaders: `1` for leader `2`, and the true colour `2` for leader `3`. -/
def tint (p : ℝ × ℝ) : Fin 3 := if p.1 = 5 / 2 then 2 else 1

/-- The painting changes only leader `2`. -/
theorem All.paint (h : All a v d S) : All a v 1 (Paint 6 tint S) := by
  have i2 : ¬ Inner 6 (-(5 / 2)) := fun h => h _ base_l wide_at_l
  have i3 : ¬ Inner 6 (5 / 2) := fun h => h _ base_r wide_at_r
  have pin : ∀ {x y : ℝ} {c : Fin 3}, Inner 6 x →
      (((x, y), if Inner 6 x then c else tint (x, y)) : (ℝ × ℝ) × Fin 3) = ((x, y), c) := fun h => by rw [ite_eq_left h]
  have p2 : ∀ {y : ℝ} {c : Fin 3}, (((-(5 / 2), y), if Inner 6 (-(5 / 2)) then c else tint (-(5 / 2), y)) :
      (ℝ × ℝ) × Fin 3) = ((-(5 / 2), y), 1) := by
    intro y c; rw [ite_eq_right i2]; unfold tint; rw [ite_eq_right (by norm_num)]
  have p3 : ∀ {y : ℝ} {c : Fin 3}, (((5 / 2, y), if Inner 6 (5 / 2) then c else tint (5 / 2, y)) :
      (ℝ × ℝ) × Fin 3) = ((5 / 2, y), 2) := by
    intro y c; rw [ite_eq_right i3]; unfold tint; rw [ite_eq_left rfl]
  have key : ∀ q, q ∈ Paint 6 tint S ↔ ∃ q' ∈ S, (q'.1, if Inner 6 q'.1.1 then q'.2 else tint q'.1) = q := fun q => by
    unfold Paint; exact Finset.mem_image
  intro q
  rw [key]
  constructor
  · rintro ⟨q', hq', rfl⟩
    rcases (h q').1 hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (pin inner_0)
    · exact .inr (.inl (pin inner_1))
    · exact .inr (.inr (.inl p2))
    · exact .inr (.inr (.inr (.inl p3)))
    · exact .inr (.inr (.inr (.inr (.inl (pin inner_4)))))
    · exact .inr (.inr (.inr (.inr (.inr (pin inner_5)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, h.mem0, pin inner_0⟩
    · exact ⟨_, h.mem1, pin inner_1⟩
    · exact ⟨_, h.mem2, p2⟩
    · exact ⟨_, h.mem3, p3⟩
    · exact ⟨_, h.mem4, pin inner_4⟩
    · exact ⟨_, h.mem5, pin inner_5⟩

/-- **Two followers of different colours on their rows fix the reading.** -/
theorem reading_at {Ξ Ξ' : ℝ} {q q' : (ℝ × ℝ) × Fin 3} (hq : q ∈ S) (hq' : q' ∈ S) (hf : Foll 6 q.1.1)
    (hf' : Foll 6 q'.1.1) (hc : q.2 ≠ q'.2) (h0 : off Finset.univ Ξ q = 0) (h0' : off Finset.univ Ξ q' = 0)
    (h : OnePattern 6 Finset.univ S Ξ') : Ξ' = Ξ := by
  by_contra hne
  unfold off row at h0 h0'
  refine absurd (h.2 _ hq _ hq' hf hf' (fun e => hne ?_) fun e => hne ?_) hc
  · unfold off row at e; linarith
  · unfold off row at e; linarith

theorem calls_off {q : (ℝ × ℝ) × Fin 3} {b Ξ : ℝ} (hc : Calls 6 Finset.univ S Ξ q b) : off Finset.univ Ξ q ≠ 0 := by
  rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ne
  · exact h.ne'

theorem All.legit (h : All a v 0 S) (ha : 0 ≤ a) : Legit 6 Finset.univ S (7 / 2 - v) := by
  intro q hq hf b hc l hl hn
  obtain rfl := h.off_ne hq hf (calls_off hc)
  rcases h.lead hl hc.1 (wide_of_near hn) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    rcases hc.2.2 with ⟨h, -⟩ | ⟨-, h⟩
    · rw [off_2] at h; linarith
    · exact h (by show (0 : ℝ) ≤ -(1 / 2) * -(5 / 2); norm_num)
  · rfl

/-- The followers can read the final phase. -/
theorem All.reading (h : All a v 0 S) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) : Reading 6 Finset.univ S (7 / 2 - v) := by
  have o1 : off Finset.univ (7 / 2 - v) (((-(3 / 2), 1 - v), 1) : (ℝ × ℝ) × Fin 3) = 0 := by rw [off_1]; norm_num
  have o4 : off Finset.univ (7 / 2 - v) (((3 / 2, 2 - v), 0) : (ℝ × ℝ) × Fin 3) = 0 := by rw [off_0]; norm_num
  refine ⟨⟨⟨⟨_, h.mem1, inner_1.foll, sub_eq_zero.1 o1⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hc hc' => ?_⟩,
    fun q hq q' hq' hf hf' ho ho' => ?_⟩, .inl (h.legit ha), fun Ξ' hP _ =>
      (reading_at h.mem1 h.mem4 inner_1.foll inner_4.foll (fun e => ne01 e.symm) o1 o4 hP).le⟩
  · by_cases ho : off Finset.univ (7 / 2 - v) q = 0
    · exact ⟨by rw [ho, abs_zero]; norm_num, fun hc => absurd ho hc⟩
    · obtain rfl := h.off_ne hq hf ho
      rw [off_2] at ho ⊢
      exact ⟨by rwa [abs_of_nonneg ha], fun _ => ⟨_, h.calls (lt_of_le_of_ne ha (Ne.symm ho))⟩⟩
  · rw [h.off_ne hq hf (calls_off hc), h.off_ne hq' hf' (calls_off hc')]
  · rw [h.off_ne hq hf ho, h.off_ne hq' hf' ho']

/-- A robot on the abscissa of a base is the leader of this base. -/
theorem All.at_base (h : All a v d S) {q : (ℝ × ℝ) × Fin 3} (hq : q ∈ S) {b : ℝ} (hb : Base 6 b) (e : q.1.1 = b) :
    (b = -(5 / 2) ∧ q = ((-(5 / 2), 1 - v), d)) ∨ (b = 5 / 2 ∧ q = ((5 / 2, 0 - v), 2)) := by
  refine h.lead hq hb ?_
  rw [e]
  rcases (base_six b).1 hb with rfl | rfl
  · exact wide_at_r
  · exact wide_at_l

/-- **The grid step of a follower `(u, 0)` of the colour `c`** comes down to its reply for the reading `7/2 - v`;
`q₁` and `q₂` are two other followers that rest on their rows. -/
theorem reply_of {Q : GridView 3} {u : ℝ} {c : Fin 3} {t : ℝ × ℝ} (hu : Inner 6 u) (hc : OnCol 6 u)
    (h : All a v 0 (insert ((u, 0), c) Q)) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4)
    {q₁ q₂ : (ℝ × ℝ) × Fin 3} (h1 : q₁ ∈ Q) (h2 : q₂ ∈ Q) (f1 : Foll 6 q₁.1.1) (f2 : Foll 6 q₂.1.1) (h12 : q₁.2 ≠ q₂.2)
    (o1 : off Finset.univ (7 / 2 - v) q₁ = 0) (o2 : off Finset.univ (7 / 2 - v) q₂ = 0)
    (hcol : ∀ c', |off Finset.univ (7 / 2 - v) (((u, 0), c') : (ℝ × ℝ) × Fin 3)| ≤ 1 / 4 → c' = c)
    (hg : GridStep 1 6 Finset.univ Q u t) :
    Reply 6 Finset.univ (insert ((u, 0), c) Q) u c (7 / 2 - v) t := by
  have near : ∀ q ∈ Q, ∀ b, Base 6 b → Wide q.1.1 b → q.1.1 = b := by
    intro q hq b hb hw
    rcases h.lead (Finset.mem_insert_of_mem hq) hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hT : tidy 6 Q = Q := tidy_eq fun q hq b hb hw => by
    rw [near q hq b hb hw]; show |_| < _; rw [sub_self, abs_zero]; norm_num
  have gate : Gate 6 Finset.univ Q u :=
    ⟨c, Finset.mem_univ _, tint, fun _ => Finset.mem_univ _, h.paint.sound ha ha'⟩
  rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd hu h
  rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd gate h
  unfold Three.FollowerStep at hg
  rw [hT] at hg
  rcases hg with ⟨⟨t', b, hb, l, hl, hn, Ξ, k, hS, -⟩, -⟩ | ⟨-, ⟨⟨b, hb, l, hl, hw, hne⟩, -⟩ | ⟨-, hg⟩⟩
  · have h1 := signal_far hb hc hS
    rw [near l hl b hb (wide_of_near hn), sub_self, abs_zero] at h1
    norm_num at h1
  · exact absurd (near l hl b hb hw) hne
  · rcases hg with ⟨-, c', -, Ξ, hR, hg⟩ | ⟨hno, -⟩
    swap
    · exact absurd ⟨c, Finset.mem_univ _, _, h.reading ha ha'⟩ hno
    obtain rfl := reading_at (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) f1 f2 h12 o1 o2 hR.1
    obtain rfl := hcol c' (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
    exact hg

end view

/-! ## The two destinations -/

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

/-- **One *Look* in a frame**, for robot `i` of the team: if every grid step of its view stays on its column and goes to
the height `h`, this is its destination. -/
theorem dest_of (a b : ℝ) (i : Fin 6) {h : ℝ}
    (H : ∀ Q t, Sight (fun j => (foldX 0 0 j, hts a b j - hts a b i)) colW i Q →
      GridStep 1 6 Finset.univ Q (foldX 0 0 i) t → t = (foldX 0 0 i, h - hts a b i)) :
    worldDest 1 (plc a b i) (othersOf (fun j => (plc a b j, colW j)) i) = pt (spotX 0 0 i) h := by
  have hv : Two.ViewOf (plc a b) colW i (othersOf (fun j => (plc a b j, colW j)) i) :=
    Two.viewOf (plc_inj a b) team_wf.2.2 i
  have hD : Step 1 (plc a b i) (othersOf (fun j => (plc a b j, colW j)) i)
      (worldDest 1 (plc a b i) (othersOf (fun j => (plc a b j, colW j)) i)) :=
    worldDest_spec (.inl rfl) (scene_of_world team_wf (plc_inj a b) i)
  generalize worldDest 1 (plc a b i) (othersOf (fun j => (plc a b j, colW j)) i) = D at hD
  have hF := frame_at in_zero.ok in_zero.ok (hts a b)
  have hun : ¬ Two.Uneven 6 (plc a b) := fun hu => by
    have h := hu.1 1 3
    change pt _ _ 1 = pt _ _ 1 at h
    rw [pt_one, pt_one] at h
    change (1 : ℝ) = 0 at h
    norm_num at h
  have e2 : fold 6 ((plc a b 2 0 - 0) / 1) = -(5 / 2) := by
    rw [sub_zero, div_one]
    show fold 6 (pt (-(1 / 2) - 0) _ 0) = _
    rw [pt_zero, fold_l in_zero.ok]; norm_num
  have hbr : ¬ Broken 6 1 0 (Finset.univ.image (plc a b)) := by
    intro hB
    have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2)) (-(5 / 2)) base_l (by
      rw [e2]; exact wide_at_l)).1
    rw [e2, sub_self, abs_zero] at h1
    norm_num at h1
  have hbr3 : ¬ Three.Broken 6 1 0 (Finset.univ.image (plc a b)) := by
    intro hB
    have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2)) (-(5 / 2)) base_l (by
      rw [e2]; exact wide_at_l)).1
    rw [e2, sub_self, abs_zero] at h1
    norm_num at h1
  have hx : Function.Injective fun j => plc a b j 0 := fun j j' e => (spotX_mono in_zero.ok in_zero.ok).injective (by
    simpa [cexPos] using e)
  obtain ⟨α', c', hin, z, hz, hu⟩ : OnFrame 1 (plc a b i) (othersOf (fun j => (plc a b j, colW j)) i) D := by
    rcases rule_cases (by norm_num) hv ⟨0, 2, by decide⟩ hx hD with ⟨hu, -⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, -⟩⟩
    · exact absurd hu hun
    · exact hG
    · exact absurd ⟨1, 0, hF, hbr⟩ hno
  have hin3 : Three.InFrame ((othersOf (fun j => (plc a b j, colW j)) i).card + 1) α' c'
      (pos (plc a b i) (othersOf (fun j => (plc a b j, colW j)) i)) := by
    refine ⟨hin.1, ?_⟩
    have h1 := hin.1
    rw [hv.card, hv.pos_eq] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := frame_same (by norm_num) hF h1
    exact hbr3
  obtain ⟨Q, t, hQ, hg, e, -⟩ := step_units_of (w := tw)
    (fun σ own O D => ∃ α' c', Three.InFrame (O.card + 1) α' c' (pos own O) ∧ ∃ z,
      (GridStep σ (O.card + 1) (pal O) (view (O.card + 1) α' c' (own 1) O)
        (spot (O.card + 1) α' c' (own 1) own).1 z ∧ unit α' c' (own 1) D = (unfold (O.card + 1) z.1, z.2)))
    GridStep (by intro p col i O _ _ _ σ D h; exact .inr (.inl h)) gridStep_cell
    (α := 1) (c := 0) (e := cellOf) (i := i) (by show 5 ≤ 6; norm_num) ⟨(0 : Fin 6), (2 : Fin 6), by decide⟩
    (framed_of_vert (by show 5 ≤ 6; norm_num) hF fun _ => rfl) (cell_pos in_zero.ok in_zero.ok (hts a b)) hv (.inl rfl) hun hbr3
    ⟨α', c', hin3, z, hz, hu⟩
  have ex : shape 6 1 0 (plc a b) = fld a b := shape_plc a b
  have hQ' : Sight (fun j => (foldX 0 0 j, hts a b j - hts a b i)) colW i Q := by
    have : lower (shape 6 1 0 (plc a b) i).2 (shape 6 1 0 (plc a b)) =
        fun j => (foldX 0 0 j, hts a b j - hts a b i) := by rw [ex]; rfl
    rw [← this]; exact hQ
  have hg' : GridStep 1 6 Finset.univ Q (foldX 0 0 i) t := by
    have hg : GridStep (m := 3) 1 6 (palette colW) Q (shape 6 1 0 (plc a b) i).1 t := hg
    rw [pal_univ, ex] at hg; exact hg
  rw [H Q t hQ' hg'] at e
  have hcell : FCol 6 (cellOf i) (foldX 0 0 i) := cell_at in_zero.ok in_zero.ok i
  have e0 : fold 6 ((D 0 - 0) / 1) = foldX 0 0 i := congrArg Prod.fst e
  have e1 : (D 1 - pt (spotX 0 0 i) (hts a b i) 1) / 1 = h - hts a b i := congrArg Prod.snd e
  rw [sub_zero, div_one] at e0
  rw [pt_one, div_one] at e1
  have u1 : unfold 6 (fold 6 (D 0)) = D 0 :=
    unfold_fold (by norm_num) (cellOf i).isLt (by rw [e0]; exact hcell)
  have u2 : unfold 6 (fold 6 (spotX 0 0 i)) = spotX 0 0 i :=
    unfold_fold (by norm_num) (cellOf i).isLt (by rw [Dodge.fold_at in_zero.ok in_zero.ok i]; exact hcell)
  refine eq_pt ?_ (by linarith)
  rw [← u1, e0, ← Dodge.fold_at in_zero.ok in_zero.ok i, u2]

/-- The view of a follower, with the follower itself. -/
theorem all_of (a : ℝ) (i : Fin 6) {Q : GridView 3}
    (hQ : Sight (fun j => (foldX 0 0 j, hts a 2 j - hts a 2 i)) colW i Q) :
    All a (hts a 2 i) 0 (insert ((foldX 0 0 i, 0), colW i) Q) := by
  intro q
  rw [hQ.all (sub_self _) q]
  have e2 : (((foldX 0 0 2, hts a 2 2 - hts a 2 i), colW 2) : (ℝ × ℝ) × Fin 3) = ((-(5 / 2), 1 - hts a 2 i), 0) := by
    rw [fx2]; rfl
  have e3 : (((foldX 0 0 3, hts a 2 3 - hts a 2 i), colW 3) : (ℝ × ℝ) × Fin 3) = ((5 / 2, 0 - hts a 2 i), 2) := by
    rw [fx3]; rfl
  constructor
  · rintro ⟨j, e⟩
    fin_cases j
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl (e.trans e2)))
    · exact .inr (.inr (.inr (.inl (e.trans e3))))
    · exact .inr (.inr (.inr (.inr (.inl e))))
    · exact .inr (.inr (.inr (.inr (.inr e))))
  · rintro (e | e | e | e | e | e)
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e.trans e2.symm⟩
    · exact ⟨3, e.trans e3.symm⟩
    · exact ⟨4, e⟩
    · exact ⟨5, e⟩

/-- **The follower `0` ends its call**: it goes back to its row, to the height `0` of leader `3`. -/
theorem dest_0 : worldDest 1 (plc (1 / 4) 2 0) (othersOf (fun j => (plc (1 / 4) 2 j, colW j)) 0) =
    pt (spotX 0 0 0) 0 := by
  refine dest_of _ _ 0 fun Q t hQ hg => ?_
  have hA := all_of (1 / 4) 0 hQ
  change All (1 / 4) (1 / 4) 0 (insert ((-(1 / 2), 0), 2) Q) at hA
  have h := reply_of inner_0 ⟨2, by norm_num, by rw [half_six]; norm_num⟩ hA (by norm_num) le_rfl
    (hQ.mem (j := 1) (by decide)) (hQ.mem (j := 4) (by decide)) inner_1.foll inner_4.foll (by decide)
    ((off_1 (-(3 / 2)) 1 (1 / 4)).trans (by norm_num)) ((off_0 (3 / 2) 2 (1 / 4)).trans (by norm_num)) (fun c' hc => by
      have hc := (abs_le.1 hc).1
      unfold off row at hc
      fin_cases c'
      · change _ ≤ (0 : ℝ) - (_ - ((rk _ 0 : ℕ) + 1 / 2)) at hc
        rw [rk_0] at hc; push_cast at hc; norm_num at hc
      · change _ ≤ (0 : ℝ) - (_ - ((rk _ 1 : ℕ) + 1 / 2)) at hc
        rw [rk_1] at hc; push_cast at hc; norm_num at hc
      · rfl) hg
  have no : ∀ b, ¬ Needs 6 Finset.univ (insert ((-(1 / 2), 0), 2) Q) (7 / 2 - 1 / 4) (-(1 / 2)) 2 b := by
    rintro b ⟨hb, -, l, hl, e, hc, hr⟩
    rcases hA.at_base hl hb e with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hc ne02
    · refine hr ?_
      unfold row; rw [rk_2]; push_cast; norm_num
  rcases h with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd (hA.legit (by norm_num)) h.2
  · exact absurd h.1.choose_spec (no _)
  · rw [h]
    refine Prod.ext rfl ?_
    show row _ (rk _ 2) = 0 - 1 / 4
    unfold row; rw [rk_2]; push_cast; norm_num

/-- **The follower `4` begins a call** for leader `2`, which waits on a wrong row: up by `1/4`. -/
theorem dest_4 : worldDest 1 (plc 0 2 4) (othersOf (fun j => (plc 0 2 j, colW j)) 4) =
    pt (spotX 0 0 4) (9 / 4) := by
  refine dest_of _ _ 4 fun Q t hQ hg => ?_
  have hA := all_of 0 4 hQ
  change All 0 2 0 (insert ((3 / 2, 0), 0) Q) at hA
  have h := reply_of inner_4 ⟨4, by norm_num, by rw [half_six]; norm_num⟩ hA le_rfl (by norm_num)
    (hQ.mem (j := 1) (by decide)) (hQ.mem (j := 0) (by decide)) inner_1.foll inner_0.foll (by decide)
    ((off_1 (-(3 / 2)) 1 2).trans (by norm_num)) (off_2 (-(1 / 2)) 0 2) (fun c' hc => by
      have hc := (abs_le.1 hc).2
      unfold off row at hc
      fin_cases c'
      · rfl
      · change (0 : ℝ) - (_ - ((rk _ 1 : ℕ) + 1 / 2)) ≤ _ at hc
        rw [rk_1] at hc; push_cast at hc; norm_num at hc
      · change (0 : ℝ) - (_ - ((rk _ 2 : ℕ) + 1 / 2)) ≤ _ at hc
        rw [rk_2] at hc; push_cast at hc; norm_num at hc) hg
  have yes : Needs 6 Finset.univ (insert ((3 / 2, 0), 0) Q) (7 / 2 - 2) (3 / 2) 0 (-(5 / 2)) := by
    refine ⟨base_l, fun q hq hf hc => ?_, _, hA.mem2, rfl, rfl, ?_⟩
    · rcases hA.foll hq hf with rfl | rfl | rfl | rfl
      · exact absurd hc.symm ne02
      · exact absurd hc.symm ne01
      · exact le_rfl
      · exact absurd hc.symm ne01
    · unfold row; rw [rk_0]; push_cast; norm_num
  have notLow : ¬ LowerOff 6 Finset.univ (insert ((3 / 2, 0), 0) Q) (7 / 2 - 2) 0 := by
    rintro ⟨b, -, l, -, -, hlt, -⟩
    exact absurd hlt (Fin.not_lt_zero _)
  have r2 : (1 - 2 : ℝ) = row (7 / 2 - 2) 2 := by unfold row; push_cast; norm_num
  have r3 : (0 - 2 : ℝ) = row (7 / 2 - 2) 3 := by unfold row; push_cast; norm_num
  have settled : Settled 6 Finset.univ (insert ((3 / 2, 0), 0) Q) (7 / 2 - 2) 0 := by
    refine ⟨fun b hb l hl hn => ?_, fun q hq hf hc => ?_⟩
    · rcases hA.lead hl hb (wide_of_near hn) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, .inr ⟨2, by norm_num, by rw [card_three]; norm_num, r2⟩⟩
      · exact ⟨rfl, .inr ⟨3, by norm_num, by rw [card_three], r3⟩⟩
    · rcases hA.foll hq hf with rfl | rfl | rfl | rfl
      · unfold Right; rw [rk_2]; exact r3
      · unfold Right; rw [rk_1]; exact r2
      · exact absurd rfl hc
      · unfold Right; rw [rk_1]; exact r2
  have noOwn : ¬ ∃ b, Needs 6 Finset.univ (insert ((3 / 2, 0), 0) Q) (7 / 2 - 2) (3 / 2) 0 b ∧ Own b (3 / 2) := by
    rintro ⟨b, ⟨hb, -, l, hl, e, hc, -⟩, ho⟩
    rcases hA.at_base hl hb e with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · unfold Own at ho; norm_num at ho
    · exact absurd hc.symm ne02
  rcases h with ⟨h, -⟩ | ⟨-, ⟨-, ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩⟩
  · exact absurd (hA.legit le_rfl) h.2
  · exact absurd h noOwn
  · rw [h]
    refine Prod.ext rfl ?_
    show row _ (rk _ 0) + 1 / 4 = 9 / 4 - 2
    unfold row; rw [rk_0]; push_cast; norm_num
  · exact absurd settled h
  · exact absurd ⟨⟨_, yes⟩, notLow⟩ h

/-! ## One cycle of a robot, event by event -/

/-- The event runs on this world, for the least move `1`. -/
abbrev TRun := SepERun (axesAt 1) program tw.1 tw.junk

/-- The states of these runs. -/
abbrev TState := EState (colouredSystem (axesAt 1) 6 3) (Fin 3)

/-- One event, with compass frames and no stop. -/
def go (s : TState) (e : Ev 6 P) : TState :=
  s.run (progAlg (axesAt 1) program 6 3 tw.junk) (colouredPaths (axesAt 1) 6 3) (stopAdv 1) e

/-- The places and the targets of a state. -/
def Shows (s : TState) (p g : Fin 6 → P) : Prop := (fun i => (s.conf i).1.1) = p ∧ Two.aimBy program s = g

/-- All robots wait at the places `p`. -/
def Waits (s : TState) (p : Fin 6 → P) : Prop := (∀ j, s.conf j = ((p j, colW j), colW j)) ∧ ∀ i, s.phase i = .idle

theorem Waits.shows {s : TState} {p : Fin 6 → P} (h : Waits s p) : Shows s p p := by
  have e : (fun i => (s.conf i).1.1) = p := funext fun i => congrArg (fun c => c.1.1) (h.1 i)
  refine ⟨e, funext fun i => ?_⟩
  unfold Two.aimBy
  rw [h.2 i]
  exact congrFun e i

/-- **One cycle**: *Look*, *Compute* and the end of the *Move*. -/
theorem cycle {s : TState} {p : Fin 6 → P} (h : Waits s p) (i : Fin 6) {D : P}
    (hD : worldDest 1 (p i) (othersOf (fun j => (p j, colW j)) i) = D) :
    Shows (go s (.look i)) p (Function.update p i D) ∧
    Shows (go (go s (.look i)) (.compute i)) p (Function.update p i D) ∧
    Waits (go (go (go s (.look i)) (.compute i)) (.arrive i)) (Function.update p i D) := by
  have hl := program_look 1 (stopAdv 1) (fun j => (p j, colW j)) i (stopAdv_ok 1 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hl := hl.trans hD
  have hstop : Two.stopBy program 1 (stopAdv 1) (fun j => (p j, colW j)) i = D := by
    rw [← stop_eq (δ := 1) (τ := 1) (p := p i) (D := D) (q := D) (.inl ⟨rfl, rfl⟩), ← hl]
    rfl
  have hp : ∀ j, (s.conf j).1 = (p j, colW j) := fun j => congrArg Prod.fst (h.1 j)
  have hseen : s.seen = fun j => (p j, colW j) := funext hp
  have e1 : go s (.look i) = { s with phase := Function.update s.phase i (.looked (stopAdv 1) s.seen) } :=
    run_look s (stopAdv 1) i (h.2 i)
  rw [hseen] at e1
  have aim : ∀ (s' : TState), (∀ j, (s'.conf j).1 = (p j, colW j)) → (∀ j, j ≠ i → s'.phase j = .idle) →
      Two.aimBy program s' i = D → Two.aimBy program s' = Function.update p i D := by
    intro s' h1 h2 h3
    refine update_ext h3 fun j hj => ?_
    unfold Two.aimBy; rw [h2 j hj]; exact congrArg Prod.fst (h1 j)
  have s1 : Shows (go s (.look i)) p (Function.update p i D) := by
    rw [e1]
    refine ⟨funext fun j => congrArg Prod.fst (hp j), aim _ hp (fun j hj => ?_) ?_⟩
    · exact (Function.update_of_ne hj _ _).trans (h.2 j)
    · unfold Two.aimBy; simp only [Function.update_self]; exact hstop
  have hph : (go s (.look i)).phase i = .looked (stopAdv 1) (fun j => (p j, colW j)) := by
    rw [e1]; exact Function.update_self ..
  have hph' : ∀ j, j ≠ i → (go s (.look i)).phase j = .idle := fun j hj => by
    rw [e1]; exact (Function.update_of_ne hj _ _).trans (h.2 j)
  have hc1 : ∀ j, (go s (.look i)).conf j = ((p j, colW j), colW j) := fun j => by rw [e1]; exact h.1 j
  generalize go s (.look i) = s₁ at *
  have e2 : go s₁ (.compute i) =
      { conf := Function.update s₁.conf i (((s₁.conf i).1.1, (s₁.conf i).2), (s₁.conf i).2),
        phase := Function.update s₁.phase i (.moving (Two.stopBy program 1 (stopAdv 1) (fun j => (p j, colW j)) i)) } :=
    run_compute s₁ (stopAdv 1) (stopAdv 1) (fun j => (p j, colW j)) i hph
  have hc2 : ∀ j, (go s₁ (.compute i)).conf j = ((p j, colW j), colW j) := fun j => by
    rw [e2]
    show Function.update s₁.conf i _ j = _
    by_cases hj : j = i
    · subst hj; exact (Function.update_self ..).trans (by rw [hc1 j]; rfl)
    · exact (Function.update_of_ne hj _ _).trans (hc1 j)
  have hm : (go s₁ (.compute i)).phase i = .moving D := by
    rw [e2]
    refine (Function.update_self ..).trans (congrArg Phase.moving ?_)
    exact hstop
  have hm' : ∀ j, j ≠ i → (go s₁ (.compute i)).phase j = .idle := fun j hj => by
    rw [e2]; exact (Function.update_of_ne hj _ _).trans (hph' j hj)
  generalize go s₁ (.compute i) = s₂ at *
  have e3 : go s₂ (.arrive i) = { conf := Function.update s₂.conf i ((D, (s₂.conf i).1.2), (s₂.conf i).2),
                                   phase := Function.update s₂.phase i .idle } := run_arrive s₂ (stopAdv 1) i D hm
  refine ⟨s1, ⟨funext fun j => congrArg (fun c => c.1.1) (hc2 j),
    aim _ (fun j => congrArg Prod.fst (hc2 j)) hm' ?_⟩, fun j => ?_, fun j => ?_⟩
  · unfold Two.aimBy; rw [hm]
  · rw [e3]
    show Function.update s₂.conf i _ j = _
    by_cases hj : j = i
    · subst hj; rw [Function.update_self (f := p)]
      exact (Function.update_self ..).trans (by rw [hc2 j]; rfl)
    · rw [Function.update_of_ne (f := p) hj]; exact (Function.update_of_ne hj _ _).trans (hc2 j)
  · rw [e3]
    show Function.update s₂.phase i _ j = _
    by_cases hj : j = i
    · subst hj; exact Function.update_self ..
    · exact (Function.update_of_ne hj _ _).trans (hm' j hj)

/-! ## The run -/

/-- The six events: a cycle of robot `0`, then one of robot `4`. -/
def evs : ℕ → Ev 6 P
  | 0 => .look 0
  | 1 => .compute 0
  | 2 => .arrive 0
  | 3 => .look 4
  | 4 => .compute 4
  | 5 => .arrive 4
  | _ => .idle

theorem upd_0 : Function.update (plc (1 / 4) 2) 0 (pt (spotX 0 0 0) 0) = plc 0 2 :=
  (update_ext (f := plc 0 2) (g := plc (1 / 4) 2) rfl
    fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj).symm

theorem upd_4 : Function.update (plc 0 2) 4 (pt (spotX 0 0 4) (9 / 4)) = plc 0 (9 / 4) :=
  (update_ext (f := plc 0 (9 / 4)) (g := plc 0 2) rfl
    fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj).symm

/-- **The run**: admitted, with these places and targets at the times `0, …, 6`. -/
theorem exists_run : ∃ r : TRun, EAdmitted (axesAt 1) tw.1 r ∧
    Shows (r.state 0) (plc (1 / 4) 2) (plc (1 / 4) 2) ∧ Shows (r.state 1) (plc (1 / 4) 2) (plc 0 2) ∧
    Shows (r.state 2) (plc (1 / 4) 2) (plc 0 2) ∧ Shows (r.state 3) (plc 0 2) (plc 0 2) ∧
    Shows (r.state 4) (plc 0 2) (plc 0 (9 / 4)) ∧ Shows (r.state 5) (plc 0 2) (plc 0 (9 / 4)) ∧
    Shows (r.state 6) (plc 0 (9 / 4)) (plc 0 (9 / 4)) := by
  let r₀ : TRun := ⟨startConf (axesAt 1) team, evs, fun _ => stopAdv 1⟩
  have h0 : Waits (r₀.state 0) (plc (1 / 4) 2) := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := cycle h0 0 dest_0
  rw [upd_0] at h1 h2 h3
  obtain ⟨h4, h5, h6⟩ := cycle h3 4 dest_4
  rw [upd_4] at h4 h5 h6
  have hs := glue_state r₀ 6 tailEv (fun _ => stopAdv 1)
  refine ⟨glue r₀ 6 tailEv (fun _ => stopAdv 1), ⟨rfl, glue_fair r₀ 6 _,
    glue_adv r₀ 6 _ _ _ (fun _ => stopAdv_ok 1 1) fun _ => stopAdv_ok 1 1⟩, ?_⟩
  have sh : ∀ k ≤ 6, ∀ {p g : Fin 6 → P}, Shows (r₀.state k) p g →
      Shows ((glue r₀ 6 tailEv (fun _ => stopAdv 1)).state k) p g := fun k hk _ _ h =>
    (congrArg (fun s => Shows s _ _) (hs k hk)).mpr h
  exact ⟨sh 0 (by norm_num) h0.shows, sh 1 (by norm_num) h1, sh 2 (by norm_num) h2, sh 3 (by norm_num) h3.shows,
    sh 4 (by norm_num) h4, sh 5 (by norm_num) h5, sh 6 le_rfl h6.shows⟩

/-! ## The start is not over -/

theorem leads_2 (a b : ℝ) : Leads (fld a b) (-(5 / 2)) 2 := ⟨base_l, by
  show Wide (foldX 0 0 2) _; rw [fx2]; exact wide_at_l⟩

theorem leads_3 (a b : ℝ) : Leads (fld a b) (5 / 2) 3 := ⟨base_r, by
  show Wide (foldX 0 0 3) _; rw [fx3]; exact wide_at_r⟩

theorem row_col0 (Ξ : ℝ) {i : Fin 6} (h : colW i = 0) : rowOf colW Ξ i = Ξ - 3 / 2 := by
  unfold rowOf row; rw [pal_univ, h, rk_0]; push_cast; ring

theorem row_col1 (Ξ : ℝ) {i : Fin 6} (h : colW i = 1) : rowOf colW Ξ i = Ξ - 5 / 2 := by
  unfold rowOf row; rw [pal_univ, h, rk_1]; push_cast; ring

theorem row_col2 (Ξ : ℝ) {i : Fin 6} (h : colW i = 2) : rowOf colW Ξ i = Ξ - 7 / 2 := by
  unfold rowOf row; rw [pal_univ, h, rk_2]; push_cast; ring

/-- A leader on a ray from `(β, Ξ)` is at most `1/3` below `Ξ`. -/
theorem onWay_ge (a b β Ξ : ℝ) (f : Fin 6) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Ξ - 1 / 3 ≤ (onWay β Ξ (signalFor colW (fld a b) β Ξ f) s).2 := by
  unfold onWay signalFor sig
  show Ξ - 1 / 3 ≤ Ξ + s * (Ξ - Real.sin _ / 3 - Ξ)
  have h := Real.sin_le_one (ang 6 (palette colW).card β (fld a b f).1 (rk (palette colW) (colW f)))
  nlinarith

/-- **Leader `2`, on the row of another colour, is never clean.** -/
theorem not_clean (a b a' b' : ℝ) (hb : 2 ≤ b) : ¬ Clean 1 0 (plc a b) (plc a' b') colW := by
  rintro ⟨⟨-, -, Ξ, h⟩, -⟩
  rw [shape_plc, shape_plc] at h
  have i4 : Foll 6 (fld a b 4).1 := inner_4.foll
  have i1 : Foll 6 (fld a b 1).1 := inner_1.foll
  rcases h with h | h
  · obtain ⟨f, -, -, s, -, h0, h1, -, -, e, -⟩ := h.lead _ _ (leads_2 a b)
    have h2 := onWay_ge a b (-(5 / 2)) Ξ f h0 h1
    rw [← e] at h2
    change Ξ - 1 / 3 ≤ 1 at h2
    have h3 : b ≤ Ξ := by
      rcases (h.foll 4 i4).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
      · exact h.le
      · rw [row_col0 Ξ rfl] at h; change b = _ at h; linarith
      · exact h
    linarith
  · have h4 := (h.foll 1 i1).2.1
    unfold gap at h4
    rw [row_col1 Ξ rfl] at h4
    change |(1 : ℝ) - _| ≤ _ at h4
    have h5 := abs_le.1 h4
    have hrow : rowOf colW Ξ 2 = Ξ - 3 / 2 := row_col0 Ξ rfl
    rcases h.lead _ _ (leads_2 a b) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, h6, h7, -⟩ | ⟨-, h⟩
    · have := congrArg Prod.snd h
      change (1 : ℝ) = rowOf colW Ξ 2 at this
      rw [hrow] at this; linarith [h5.1, h5.2]
    · have := congrArg Prod.snd h
      change (1 : ℝ) = Ξ at this
      linarith [h5.1, h5.2]
    · have := h6.trans h7
      change rowOf colW Ξ 2 ≤ (1 : ℝ) at this
      rw [hrow] at this; linarith [h5.1, h5.2]
    · rcases h with ⟨f, -, -, s, s', h0, h1, h2, e, -⟩ | ⟨h, -⟩
      · have h2 := onWay_ge a b (-(5 / 2)) Ξ f (h0.trans h1) h2
        rw [← e] at h2
        change Ξ - 1 / 3 ≤ 1 at h2
        linarith [h5.1, h5.2]
      · exact h 4 i4 rfl

/-- Who leads. -/
theorem leads_cases {a b β : ℝ} {l : Fin 6} (h : Leads (fld a b) β l) :
    (l = 2 ∧ β = -(5 / 2)) ∨ (l = 3 ∧ β = 5 / 2) := by
  have hw := h.2
  fin_cases l
  · exact absurd hw (inner_0 β h.1)
  · exact absurd hw (inner_1 β h.1)
  · exact .inl ⟨rfl, wide_unique (by norm_num) h.1 base_l hw (leads_2 a b).2⟩
  · exact .inr ⟨rfl, wide_unique (by norm_num) h.1 base_r hw (leads_3 a b).2⟩
  · exact absurd hw (inner_4 β h.1)
  · exact absurd hw (inner_5 β h.1)

theorem not_over {r : TRun} {t : ℕ} {a b a' b' : ℝ} (h : Shows (r.state t) (plc a b) (plc a' b')) (hb : 2 ≤ b) :
    ¬ Over r 1 0 t := by
  have hp : r.posAt t = plc a b := h.1
  have hg : aimAt r t = plc a' b' := h.2
  unfold Over
  rw [hp, hg]
  rintro ((h | ⟨L, R, k, h⟩) | ⟨β, l, hl, h⟩ | ⟨v, h, -⟩)
  · exact not_clean _ _ _ _ hb h
  · have h := h.row (1 : Fin 6) (3 : Fin 6)
    change pt _ _ 1 = pt _ _ 1 at h
    rw [pt_one, pt_one] at h
    change (1 : ℝ) = 0 at h
    norm_num at h
  · change Leads (shape 6 1 0 (plc a b)) β l at hl
    have h1 : (shape 6 1 0 (plc a b) l).2 + ((palette colW).card : ℝ) + 1 ≤ (shape 6 1 0 (plc a b) 1).2 :=
      (h (1 : Fin 6) (by change Inner 6 (shape 6 1 0 (plc a b) 1).1; rw [shape_plc]; exact inner_1)).1.1
    rw [shape_plc] at hl h1
    rw [pal_univ, card_three] at h1
    change _ ≤ (1 : ℝ) at h1
    push_cast at h1
    rcases leads_cases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · change (1 : ℝ) + _ + 1 ≤ 1 at h1; norm_num at h1
    · change (0 : ℝ) + _ + 1 ≤ 1 at h1; norm_num at h1
  · have h1 := (h (-(5 / 2)) (2 : Fin 6) (by
      change Leads (shape 6 1 0 (plc a b)) _ 2
      rw [shape_plc]; exact leads_2 a b)).1
    change |(shape 6 1 0 (plc a b) 2).1 - _| = _ at h1
    rw [shape_plc] at h1
    change |foldX 0 0 2 - _| = _ at h1
    rw [fx2, sub_self, abs_zero] at h1
    norm_num at h1

/-! ## The potential -/

theorem phi_ge (x y : Fin 6 → ℝ × ℝ) (Ξ : ℝ) : kind colW x y Ξ * 19 ≤ phi colW x y Ξ := by
  unfold phi; omega

/-- With a kind of at most `1` the potential is less than `38`. -/
theorem phi_lt (x y : Fin 6 → ℝ × ℝ) (Ξ : ℝ) (h : kind colW x y Ξ ≤ 1) : phi colW x y Ξ < 38 := by
  have hb : (bases 6).card ≤ 2 := by
    unfold bases; rw [ite_eq_right not_odd_six]; exact Finset.card_le_two
  have hs := Finset.sum_le_card_nsmul (bases 6)
    (fun b => (Finset.univ.filter fun l => Leads x b l).sup (rank colW x y Ξ (kind colW x y Ξ) b)) (6 + 3)
    fun b _ => Finset.sup_le fun l _ => rank_le ..
  rw [smul_eq_mul] at hs
  unfold phi
  omega

theorem bases_six : bases 6 = {5 / 2, -(5 / 2)} := by unfold bases; rw [ite_eq_right not_odd_six, half_six]

/-- The potential, written out for the two bases. -/
theorem phi_eq (x y : Fin 6 → ℝ × ℝ) (Ξ : ℝ) : phi colW x y Ξ = kind colW x y Ξ * 19 +
    ((Finset.univ.filter fun l => Leads x (5 / 2) l).sup (rank colW x y Ξ (kind colW x y Ξ) (5 / 2)) +
      (Finset.univ.filter fun l => Leads x (-(5 / 2)) l).sup (rank colW x y Ξ (kind colW x y Ξ) (-(5 / 2)))) := by
  unfold phi
  rw [bases_six, Finset.sum_pair (by norm_num)]

/-- **At the start only `Ξ = 7/2` gives a kind.** -/
theorem kind_start {Ξ : ℝ} (hΞ : Ξ ≠ 7 / 2) : kind colW (fld (1 / 4) 2) (fld (1 / 4) 2) Ξ = 0 := by
  have r0 := row_col2 Ξ (i := 0) rfl
  have r1 := row_col1 Ξ (i := 1) rfl
  have r4 := row_col0 Ξ (i := 4) rfl
  have r5 := row_col1 Ξ (i := 5) rfl
  have n1 : ¬ Rests (fld (1 / 4) 2) (fld (1 / 4) 2) 1 (rowOf colW Ξ 1) := by
    rintro ⟨h, -⟩; change (1 : ℝ) = _ at h; rw [r1] at h; exact hΞ (by linarith)
  have n4 : ¬ Rests (fld (1 / 4) 2) (fld (1 / 4) 2) 4 (rowOf colW Ξ 4) := by
    rintro ⟨h, -⟩; change (2 : ℝ) = _ at h; rw [r4] at h; exact hΞ (by linarith)
  have n5 : ¬ Rests (fld (1 / 4) 2) (fld (1 / 4) 2) 5 (rowOf colW Ξ 5) := by
    rintro ⟨h, -⟩; change (1 : ℝ) = _ at h; rw [r5] at h; exact hΞ (by linarith)
  have h1 : ¬ ServeKind colW (fld (1 / 4) 2) (fld (1 / 4) 2) Ξ := by
    rintro ⟨-, -, h3, h⟩
    have hge : (2 : ℝ) ≤ Ξ := by
      rcases h3 4 inner_4 with h | h | ⟨⟨-, h⟩, -⟩
      · exact h.1.le
      · exact absurd h n4
      · exact h
    have a0 : Ξ = 15 / 4 := by
      by_contra hne
      refine absurd (h 0 1 inner_0 inner_1 ?_ ?_ ⟨-(5 / 2), base_l, ?_, ?_⟩) (by decide)
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · change (1 / 4 : ℝ) = Ξ at h; linarith
        · change (1 / 4 : ℝ) = _ at h; rw [r0] at h; exact hne (by linarith)
      · rintro (⟨h, -⟩ | h)
        · change (1 : ℝ) = Ξ at h; linarith
        · exact n1 h
      · show (0 : ℝ) ≤ -(1 / 2) * -(5 / 2); norm_num
      · show (0 : ℝ) ≤ -(3 / 2) * -(5 / 2); norm_num
    refine absurd (h 4 5 inner_4 inner_5 ?_ ?_ ⟨5 / 2, base_r, ?_, ?_⟩) (by decide)
    · rintro (⟨h, -⟩ | h)
      · change (2 : ℝ) = Ξ at h; linarith
      · exact n4 h
    · rintro (⟨h, -⟩ | h)
      · change (1 : ℝ) = Ξ at h; linarith
      · exact n5 h
    · show (0 : ℝ) ≤ 3 / 2 * (5 / 2); norm_num
    · show (0 : ℝ) ≤ 1 / 2 * (5 / 2); norm_num
  have h2 : ¬ FinalKind colW (fld (1 / 4) 2) (fld (1 / 4) 2) Ξ := by
    rintro ⟨-, -, h⟩
    exact absurd (h 1 4 inner_1 inner_4 n1 n4) (by decide)
  unfold kind
  rw [ite_eq_right h1, ite_eq_right h2]

/-- **First rise**: for every `Ξ ≠ 7/2` the *Look* of follower `0` raises the potential, since its target is not above
leader `3` any more. -/
theorem rise_0 {Ξ : ℝ} (hΞ : Ξ ≠ 7 / 2) :
    phi colW (fld (1 / 4) 2) (fld (1 / 4) 2) Ξ < phi colW (fld (1 / 4) 2) (fld 0 2) Ξ := by
  have hk := kind_start hΞ
  have before : (Finset.univ.filter fun l => Leads (fld (1 / 4) 2) (5 / 2) l).sup
      (rank colW (fld (1 / 4) 2) (fld (1 / 4) 2) Ξ 0 (5 / 2)) ≤ 1 := by
    refine Finset.sup_le fun l hl => ?_
    rcases leads_cases (Finset.mem_filter.1 hl).2 with ⟨-, h⟩ | ⟨rfl, -⟩
    · norm_num at h
    have low : ∀ f, Inner 6 (fld (1 / 4) 2 f).1 →
        (fld (1 / 4) 2 3).2 < (fld (1 / 4) 2 f).2 ∧ (fld (1 / 4) 2 3).2 < (fld (1 / 4) 2 f).2 := by
      intro f hf
      rw [and_self]
      fin_cases f
      · show (0 : ℝ) < 1 / 4; norm_num
      · show (0 : ℝ) < 1; norm_num
      · exact absurd (leads_2 (1 / 4) 2).2 (hf _ base_l)
      · exact absurd (leads_3 (1 / 4) 2).2 (hf _ base_r)
      · show (0 : ℝ) < 2; norm_num
      · show (0 : ℝ) < 1; norm_num
    unfold rank
    rw [ite_eq_left rfl, ite_eq_left low]
    split_ifs <;> omega
  have before' : (Finset.univ.filter fun l => Leads (fld (1 / 4) 2) (-(5 / 2)) l).sup
      (rank colW (fld (1 / 4) 2) (fld (1 / 4) 2) Ξ 0 (-(5 / 2))) ≤ 2 := by
    refine Finset.sup_le fun l _ => ?_
    unfold rank
    rw [ite_eq_left rfl]
    split_ifs <;> omega
  rw [phi_eq, hk]
  by_cases hk' : kind colW (fld (1 / 4) 2) (fld 0 2) Ξ = 0
  · have after : ∀ (β : ℝ) (l : Fin 6), Leads (fld (1 / 4) 2) β l → 0 ≤ (fld (1 / 4) 2 l).2 →
        2 ≤ (Finset.univ.filter fun l => Leads (fld (1 / 4) 2) β l).sup (rank colW (fld (1 / 4) 2) (fld 0 2) Ξ 0 β) := by
      intro β l hl h0
      refine le_trans (le_of_eq ?_) (Finset.le_sup (f := rank colW (fld (1 / 4) 2) (fld 0 2) Ξ 0 β)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩))
      unfold rank
      rw [ite_eq_left rfl, ite_eq_right fun h => ?_]
      have h1 := (h 0 inner_0).2
      change _ < (0 : ℝ) at h1
      linarith
    have a1 := after _ _ (leads_3 (1 / 4) 2) le_rfl
    have a2 := after _ _ (leads_2 (1 / 4) 2) zero_le_one
    rw [phi_eq, hk']
    omega
  · have := phi_ge (fld (1 / 4) 2) (fld 0 2) Ξ
    have : 1 ≤ kind colW (fld (1 / 4) 2) (fld 0 2) Ξ := Nat.one_le_iff_ne_zero.2 hk'
    omega

/-- **Second rise**: for `Ξ = 7/2` the followers stand on their rows, a final phase; when follower `4` arrives `1/4`
above its row, the state has also the shape of a service. -/
theorem rise_5 : phi colW (fld 0 2) (fld 0 (9 / 4)) (7 / 2) < phi colW (fld 0 (9 / 4)) (fld 0 (9 / 4)) (7 / 2) := by
  have r0 : rowOf colW (7 / 2) 0 = 0 := by rw [row_col2 _ rfl]; norm_num
  have r1 : rowOf colW (7 / 2) 1 = 1 := by rw [row_col1 _ rfl]; norm_num
  have r4 : rowOf colW (7 / 2) 4 = 2 := by rw [row_col0 _ rfl]; norm_num
  have r5 : rowOf colW (7 / 2) 5 = 1 := by rw [row_col1 _ rfl]; norm_num
  have lead : ∀ {a b : ℝ} {f : Fin 6}, Inner 6 (fld a b f).1 → f ≠ 2 ∧ f ≠ 3 := by
    intro a b f hf
    constructor
    · rintro rfl; exact hf _ base_l (leads_2 a b).2
    · rintro rfl; exact hf _ base_r (leads_3 a b).2
  have h1 : ¬ ServeKind colW (fld 0 2) (fld 0 (9 / 4)) (7 / 2) := by
    rintro ⟨-, ⟨f, hf, h⟩, -⟩
    obtain ⟨n2, n3⟩ := lead hf
    refine h ?_
    fin_cases f
    · exact r0.symm
    · exact r1.symm
    · exact absurd rfl n2
    · exact absurd rfl n3
    · exact r4.symm
    · exact r5.symm
  have hk : kind colW (fld 0 2) (fld 0 (9 / 4)) (7 / 2) ≤ 1 := by
    unfold kind; rw [ite_eq_right h1]; split_ifs <;> omega
  have rest : ∀ f, Inner 6 (fld 0 (9 / 4) f).1 → f ≠ 4 →
      Rests (fld 0 (9 / 4)) (fld 0 (9 / 4)) f (rowOf colW (7 / 2) f) := by
    intro f hf hne
    obtain ⟨n2, n3⟩ := lead hf
    unfold Rests
    rw [and_self]
    fin_cases f
    · exact r0.symm
    · exact r1.symm
    · exact absurd rfl n2
    · exact absurd rfl n3
    · exact absurd rfl hne
    · exact r5.symm
  have h2 : ServeKind colW (fld 0 (9 / 4)) (fld 0 (9 / 4)) (7 / 2) := by
    refine ⟨⟨1, 4, inner_1, inner_4, by decide⟩, ⟨4, inner_4, ?_⟩, fun f hf => ?_, fun f f' hf hf' h h' _ => ?_⟩
    · rw [r4]; show (9 / 4 : ℝ) ≠ 2; norm_num
    · by_cases hne : f = 4
      · subst hne
        rw [r4]
        have a : (2 : ℝ) ≤ 9 / 4 := by norm_num
        have b : (9 / 4 : ℝ) ≤ 7 / 2 := by norm_num
        exact .inr (.inr ⟨⟨a, b⟩, a, b⟩)
      · exact .inr (.inl (rest f hf hne))
    · have e : f = 4 := by by_contra hne; exact h (.inr (rest f hf hne))
      have e' : f' = 4 := by by_contra hne; exact h' (.inr (rest f' hf' hne))
      rw [e, e']
  have hk2 : kind colW (fld 0 (9 / 4)) (fld 0 (9 / 4)) (7 / 2) = 2 := by unfold kind; rw [ite_eq_left h2]
  have := phi_lt _ _ _ hk
  have := phi_ge (fld 0 (9 / 4)) (fld 0 (9 / 4)) (7 / 2)
  omega

/-! ## The refutation -/

theorem phi_at {r : TRun} {t : ℕ} {a b a' b' : ℝ} (h : Shows (r.state t) (plc a b) (plc a' b')) (Ξ : ℝ) :
    Phi r 1 0 Ξ t = phi colW (fld a b) (fld a' b') Ξ := by
  have hp : r.posAt t = plc a b := h.1
  have hg : aimAt r t = plc a' b' := h.2
  unfold Phi
  rw [hp, hg]
  show phi colW (shape 6 1 0 _) (shape 6 1 0 _) Ξ = _
  rw [shape_plc, shape_plc]

theorem start_frame : IsFrame tw.1.n 1 0 (Finset.univ.image tw.1.start) := frame_at in_zero.ok in_zero.ok _

/-- **One admitted run, from a frame with all robots idle, in which every height `Ξ` fails**: the start is not over at
the times `0, …, 6`, and the potential rises at time `0` or at time `5`. -/
theorem bad_run : ∃ r : TRun, EAdmitted (axesAt 1) tw.1 r ∧ (∀ s ≤ 6, ¬ Over r 1 0 s) ∧
    (∀ Ξ, Ξ ≠ 7 / 2 → Phi r 1 0 Ξ 0 < Phi r 1 0 Ξ 1) ∧ Phi r 1 0 (7 / 2) 5 < Phi r 1 0 (7 / 2) 6 := by
  obtain ⟨r, hr, h0, h1, h2, h3, h4, h5, h6⟩ := exists_run
  refine ⟨r, hr, fun s hs => ?_, fun Ξ hΞ => ?_, ?_⟩
  · interval_cases s
    · exact not_over h0 le_rfl
    · exact not_over h1 le_rfl
    · exact not_over h2 le_rfl
    · exact not_over h3 le_rfl
    · exact not_over h4 le_rfl
    · exact not_over h5 le_rfl
    · exact not_over h6 (by norm_num)
  · rw [phi_at h0, phi_at h1]; exact rise_0 hΞ
  · rw [phi_at h5, phi_at h6]; exact rise_5

end Caller

/-- **`StartPotential` is false**, already for `PhiDrops` alone: six robots, three colours, no robot ever stopped. -/
theorem not_startPotential : ¬ StartPotential := by
  intro h
  obtain ⟨r, hr, hO, h0, h5⟩ := Caller.bad_run
  obtain ⟨Ξ, hd, -⟩ := h 1 one_pos Caller.tw (by show 5 ≤ 6; norm_num) ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ r hr 1 0 Caller.start_frame
  by_cases hΞ : Ξ = 7 / 2
  · subst hΞ
    exact absurd (hd 5 hO) (not_le.2 h5)
  · exact absurd (hd 0 fun s hs => hO s (hs.trans (by norm_num))) (not_le.2 (h0 Ξ hΞ))

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six
