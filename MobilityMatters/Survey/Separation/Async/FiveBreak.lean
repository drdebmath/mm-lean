module

public import MobilityMatters.Survey.Separation.Async.FiveKeep

@[expose] public section

/-!
# Fifth revision for `separation/async`: a commitment is never taken back

Hub task 7044.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own fifth revision** (`Async/RevisedFive.lean`), never
the printed one: nothing here says anything about the printed program.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, safety half of `CommitEnds`: until the level row a committed state stays committed or is lifted | `commit_held` | PROVED (CONDITIONAL: admitted run, `5 ≤ n`, two colours, the start is a frame) |
| ours: then a leader is outside its base all the time | `commit_outside` | PROVED (same conditions) |
| ours: targets of leaders in a run that starts on a frame | `tame_run` | PROVED (same conditions) |
| ours: for even `n` a follower does not answer a reading that is not legitimate | `even_stays` | PROVED (CONDITIONAL: no signal is obeyed) |
| ours, the whole statement with the time bound | `CommitEnds` | OPEN: neither proved nor refuted here |

## The idea

`Steady` alone is not inductive.  Two things are missing.

1. A leader of the middle base may have a target on the other side of the base, and a leader that is not outside may have
   a target that is outside and lower.  `Tame` excludes both.  It holds in every run that starts on a frame (`tame_run`),
   because a leader leaves its base only at its own height, and a signal is on the side of the leader.
2. When the break is complete, rule B sends the followers up to the height of the leaders, so the followers are no longer
   strictly below them.  From then on the invariant is `Lifting`: the leaders wait at `1/2` on one height `h`, nobody is
   above `h`, and a follower that is at `h` stays there.

A state in `Lifting` with all robots on one height has no pending move, so it is a `RowPhase`.

**What is missing for `CommitEnds`** is only the time: how many epochs pass before the break is complete and the last
follower is at `h`.  This needs a bound on the spread of the heights at the moment of the commitment.

No search was run for this task.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Settle

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## Points between two abscissae of one base -/

section reals

variable {a b c r u v β σ : ℝ}

theorem lt_mix (h0 : 0 ≤ β) (h1 : β ≤ 1) (ha : r < a) (hc : r < c) : r < a + β * (c - a) := by
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [mul_pos h0 (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha).le]

theorem mix_lt (h0 : 0 ≤ β) (h1 : β ≤ 1) (ha : a < r) (hc : c < r) : a + β * (c - a) < r := by
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [mul_pos h0 (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha).le]

theorem le_mix (h0 : 0 ≤ β) (h1 : β ≤ 1) (ha : r ≤ a) (hc : r ≤ c) : r ≤ a + β * (c - a) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)]

theorem mix_le (h0 : 0 ≤ β) (h1 : β ≤ 1) (ha : a ≤ r) (hc : c ≤ r) : a + β * (c - a) ≤ r := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)]

theorem mid_le (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : |u - b| ≤ r) (hv : |v - b| ≤ r) :
    |u + β * (v - u) - b| ≤ r := by
  rw [abs_le] at hu hv ⊢
  have a1 := le_mix (r := b - r) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
  have a2 := mix_le (r := b + r) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
  constructor <;> linarith

theorem mid_lt (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : |u - b| < r) (hv : |v - b| < r) :
    |u + β * (v - u) - b| < r := by
  rw [abs_lt] at hu hv ⊢
  have a1 := lt_mix (r := b - r) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
  have a2 := mix_lt (r := b + r) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
  constructor <;> linarith

theorem mid_half (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : |u - b| ≤ 1 / 2) (hv : |v - b| ≤ 1 / 2)
    (h : |u + β * (v - u) - b| = 1 / 2) : |u - b| = 1 / 2 ∨ |v - b| = 1 / 2 := by
  by_contra hc
  rw [not_or] at hc
  exact (mid_lt h0 h1 (lt_of_le_of_ne hu hc.1) (lt_of_le_of_ne hv hc.2)).ne h

theorem mid_one (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : |u - b| < 1 / 2) (hv : |v - b| ≤ 1 / 2)
    (h : |u + β * (v - u) - b| = 1 / 2) : β = 1 := by
  by_contra hc
  have hβ : 0 < 1 - β := sub_pos.2 (lt_of_le_of_ne h1 hc)
  refine absurd h (ne_of_lt ?_)
  rw [abs_lt] at hu ⊢
  rw [abs_le] at hv
  constructor
  · nlinarith [mul_pos hβ (by linarith [hu.1] : 0 < u - b + 1 / 2), mul_nonneg h0 (by linarith [hv.1] : 0 ≤ v - b + 1 / 2)]
  · nlinarith [mul_pos hβ (by linarith [hu.2] : 0 < 1 / 2 - (u - b)), mul_nonneg h0 (by linarith [hv.2] : 0 ≤ 1 / 2 - (v - b))]

theorem out_zero : Outside 0 u ↔ 1 / 3 ≤ |u| := by unfold Outside; rw [ite_eq_left rfl]

theorem out_side (hb : b ≠ 0) : Outside b u ↔ 0 < Real.sign b * (u - b) := by
  unfold Outside; rw [ite_eq_right hb]

theorem not_out_self (b : ℝ) : ¬ Outside b b := by
  by_cases hb : b = 0
  · subst hb; rw [out_zero, abs_zero]; norm_num
  · rw [out_side hb, sub_self, mul_zero]; exact lt_irrefl _

theorem mid_out (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : Outside b u) (hv : Outside b v) (hs : b = 0 → 0 ≤ u * v) :
    Outside b (u + β * (v - u)) := by
  by_cases hb : b = 0
  · subst hb
    have hs := hs rfl
    rw [out_zero] at hu hv ⊢
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hu
      have h' : 0 ≤ v := by by_contra hc; nlinarith [not_le.1 hc]
      rw [abs_of_nonneg h'] at hv
      exact (le_mix h0 h1 hu hv).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hu
      have h' : v ≤ 0 := by by_contra hc; nlinarith [not_le.1 hc]
      rw [abs_of_nonpos h'] at hv
      have := mix_le (r := -(1 / 3)) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
      exact le_abs.2 (.inr (by linarith))
  · rw [out_side hb] at hu hv ⊢
    rcases sign_cases hb with e | e <;> rw [e] at hu hv ⊢
    · have := lt_mix (r := b) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
      linarith
    · have := mix_lt (r := b) (a := u) (c := v) h0 h1 (by linarith) (by linarith)
      linarith

theorem mid_grow (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : Outside b u) (hv : Outside b v) (hs : b = 0 → 0 ≤ u * v)
    (h : |u - b| ≤ |v - b|) : |u - b| ≤ |u + β * (v - u) - b| := by
  by_cases hb : b = 0
  · subst hb
    have hs := hs rfl
    rw [out_zero] at hu hv
    simp only [sub_zero] at h ⊢
    rcases le_total 0 u with h2 | h2
    · rw [abs_of_nonneg h2] at hu h ⊢
      have h' : 0 ≤ v := by by_contra hc; nlinarith [not_le.1 hc]
      rw [abs_of_nonneg h'] at h
      exact (le_mix h0 h1 le_rfl h).trans (le_abs_self _)
    · rw [abs_of_nonpos h2] at hu h ⊢
      have h' : v ≤ 0 := by by_contra hc; nlinarith [not_le.1 hc]
      rw [abs_of_nonpos h'] at h
      have := mix_le (r := u) (a := u) (c := v) h0 h1 le_rfl (by linarith)
      exact le_abs.2 (.inr (by linarith))
  · rw [out_side hb] at hu hv
    rcases sign_cases hb with e | e <;> rw [e] at hu hv
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h
      rw [abs_of_pos (by linarith : 0 < u - b)]
      have := le_mix (r := u) (a := u) (c := v) h0 h1 le_rfl (by linarith)
      exact le_abs.2 (.inl (by linarith))
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h
      rw [abs_of_neg (by linarith : u - b < 0)]
      have := mix_le (r := u) (a := u) (c := v) h0 h1 le_rfl (by linarith)
      exact le_abs.2 (.inr (by linarith))

/-- Who comes out on the way is outside at the end, and farther. -/
theorem mid_in (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : ¬ Outside b u) (hz : Outside b (u + β * (v - u))) :
    Outside b v ∧ |u + β * (v - u) - b| ≤ |v - b| := by
  by_cases hb : b = 0
  · subst hb
    rw [out_zero] at hu hz ⊢
    have key : |u + β * (v - u) - 0| ≤ |v - 0| := by
      by_contra hc
      have := mid_lt (b := 0) (u := u) (v := v) h0 h1 (by rw [sub_zero, sub_zero]; exact (not_le.1 hu).trans_le hz)
        (not_le.1 hc)
      exact lt_irrefl _ this
    refine ⟨hz.trans ?_, key⟩
    simpa only [sub_zero] using key
  · rw [out_side hb] at hu hz ⊢
    rcases sign_cases hb with e | e <;> rw [e] at hu hz ⊢
    · have key : u + β * (v - u) ≤ v := by
        by_contra hc
        exact lt_irrefl _ (mix_lt (a := u) (c := v) h0 h1 (by linarith) (not_le.1 hc))
      exact ⟨by linarith, by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith⟩
    · have key : v ≤ u + β * (v - u) := by
        by_contra hc
        exact lt_irrefl _ (lt_mix (a := u) (c := v) h0 h1 (by linarith) (not_le.1 hc))
      exact ⟨by linarith, by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith⟩

theorem half_out (hw : Wide u b) (h : |u - b| = 1 / 2) : Outside b u := by
  by_cases hb : b = 0
  · subst hb; rw [out_zero]; rw [sub_zero] at h; rw [h]; norm_num
  · rw [out_side hb]
    unfold Wide at hw
    rw [ite_eq_right hb] at hw
    rcases sign_cases hb with e | e <;> rw [e] at hw ⊢ <;>
      rcases (abs_eq (by norm_num)).1 h with h | h <;> linarith [hw.1]

theorem not_out_lt (hw : Wide u b) (ho : ¬ Outside b u) : |u - b| < 1 / 2 :=
  lt_of_le_of_ne hw.abs fun h => ho (half_out hw h)

/-- On each side of the middle base, and outside an end base, there is one place at distance `1/2`. -/
theorem half_eq (hw : Wide u b) (hw' : Wide v b) (h : |u - b| = 1 / 2) (h' : |v - b| = 1 / 2)
    (hs : b = 0 → 0 ≤ u * v) : u = v := by
  by_cases hb : b = 0
  · subst hb
    have hs := hs rfl
    rw [sub_zero] at h h'
    rcases (abs_eq (by norm_num)).1 h with rfl | rfl <;> rcases (abs_eq (by norm_num)).1 h' with rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hs)
  · have a1 := half_out hw h
    have a2 := half_out hw' h'
    rw [out_side hb] at a1 a2
    rcases sign_cases hb with e | e <;> rw [e] at a1 a2 <;>
      rcases (abs_eq (by norm_num)).1 h with h | h <;> rcases (abs_eq (by norm_num)).1 h' with h' | h' <;> linarith

theorem outward_side {x : ℝ} (hx : 0 ≤ x) (hb : b = 0) : 0 ≤ u * (b + outward σ b u * x) := by
  subst hb
  unfold outward
  rw [ite_eq_left rfl, zero_add]
  by_cases hu : u = 0
  · rw [hu, zero_mul]
  · rw [ite_eq_right hu]
    rcases lt_or_gt_of_ne hu with h | h
    · rw [Real.sign_of_neg h]; nlinarith
    · rw [Real.sign_of_pos h, one_mul]; exact mul_nonneg h.le hx

theorem outward_abs (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 0 ≤ x) : |b + outward σ b u * x - b| = x := by
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hx]
  have : |outward σ b u| = 1 := by
    unfold outward
    split_ifs with hb hu
    · rcases hσ with rfl | rfl <;> norm_num
    · rcases sign_cases hu with e | e <;> rw [e] <;> norm_num
    · rcases sign_cases hb with e | e <;> rw [e] <;> norm_num
  rw [this, one_mul]

end reals

/-! ## Robots in their cells -/

section cells

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {b : ℝ} {i l l' f : Fin n}

/-- Every robot is in its cell. -/
def Cells (x : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) : Prop := ∀ j, FCol n (e j) (x j).1

theorem lead_iff (hn : 5 ≤ n) (hc : Cells x e) : Leads x b l ↔ Base n b ∧ b = ((e l : ℕ) : ℝ) - half n := by
  constructor
  · rintro ⟨hb, hw⟩
    obtain ⟨k, -, rfl, hk⟩ := fcol_of_wide hn hb hw
    exact ⟨hb, by rw [(hc l).index hn hk]⟩
  · rintro ⟨hb, rfl⟩
    rcases hc l with ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨hb, h⟩
    · exact absurd hb h

theorem same_lead (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Leads x b l) : Leads x' b l :=
  (lead_iff hn hc').2 ((lead_iff hn hc).1 h)

theorem inner_iff (hn : 5 ≤ n) (hc : Cells x e) : Inner n (x f).1 ↔ ¬ Base n (((e f : ℕ) : ℝ) - half n) :=
  ⟨fun h hb => h _ hb ((lead_iff hn hc).2 ⟨hb, rfl⟩).2, fun h _ hb hw => h (((lead_iff hn hc).1 ⟨hb, hw⟩).2 ▸ hb)⟩

theorem same_inner (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Inner n (x f).1) : Inner n (x' f).1 :=
  (inner_iff hn hc').2 ((inner_iff hn hc).1 h)

theorem inner_at (hn : 5 ≤ n) (hc : Cells x e) (h : Inner n (x f).1) : (x f).1 = ((e f : ℕ) : ℝ) - half n := by
  rcases hc f with ⟨hb, -⟩ | ⟨-, h'⟩
  · exact absurd hb ((inner_iff hn hc).1 h)
  · exact h'

theorem inner_or (hn : 5 ≤ n) (hc : Cells x e) (j : Fin n) : Inner n (x j).1 ∨ ∃ b, Leads x b j := by
  by_cases hb : Base n (((e j : ℕ) : ℝ) - half n)
  · exact .inr ⟨_, (lead_iff hn hc).2 ⟨hb, rfl⟩⟩
  · exact .inl ((inner_iff hn hc).2 hb)

theorem lead_one (hn : 5 ≤ n) (hc : Cells x e) (h : Leads x b l) (h' : Leads x b l') : l = l' := by
  have a := ((lead_iff hn hc).1 h).2
  have a' := ((lead_iff hn hc).1 h').2
  have : ((e l : ℕ) : ℝ) = (e l' : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

theorem lead_ex (hn : 5 ≤ n) (hc : Cells x e) : ∃ b l, Leads x b l := by
  obtain ⟨b, hb⟩ := Team.base_ex n
  obtain ⟨j, hj, rfl⟩ := base_index (by omega) hb
  exact ⟨_, e.symm ⟨j, hj⟩, (lead_iff hn hc).2 ⟨hb, by rw [Equiv.apply_symm_apply]⟩⟩

theorem inner_ex (hn : 5 ≤ n) (hc : Cells x e) : ∃ f, Inner n (x f).1 := by
  obtain ⟨b, hb⟩ := Team.base_ex n
  obtain ⟨j, hj, -, -, ⟨h, -⟩, -⟩ := two_dist hn hb
  exact ⟨e.symm ⟨j, hj⟩, (inner_iff hn hc).2 (by rw [Equiv.apply_symm_apply]; exact h)⟩

/-! ## The invariants and the moves -/

/-- **Targets of leaders are tame**: never on the other side of the middle base, and who will come out of its base
does it at its own height. -/
structure Tame (x y : Fin n → ℝ × ℝ) : Prop where
  side : ∀ b l, Leads x b l → b = 0 → 0 ≤ (x l).1 * (y l).1
  flat : ∀ b l, Leads x b l → ¬ Outside b (x l).1 → Outside b (y l).1 → (y l).2 = (x l).2

/-- **The break is complete and the followers rise to `h`.** -/
structure Lifting (x y : Fin n → ℝ × ℝ) (h : ℝ) : Prop where
  lead : ∀ b l, Leads x b l → |(x l).1 - b| = 1 / 2 ∧ (x l).2 = h ∧ y l = x l
  foll : ∀ f, Inner n (x f).1 → (x f).2 ≤ h ∧ (y f).2 ≤ h ∧ ((x f).2 = h → (y f).2 = h)

variable {β : ℝ}

theorem tame_move (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) (hT : Tame x y) : Tame x' y := by
  have e1 : (x' i).1 = (x i).1 + β * ((y i).1 - (x i).1) := by rw [hi]; rfl
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hi]; rfl
  refine ⟨fun b l hl' hb => ?_, fun b l hl' ho' hy => ?_⟩ <;> have hl := same_lead hn hc' hc hl' <;> by_cases hli : l = i
  · subst hli
    rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (hT.side b l hl hb), mul_nonneg h0 (mul_self_nonneg (y l).1)]
  · rw [hne l hli]; exact hT.side b l hl hb
  · subst hli
    by_cases ho : Outside b (x l).1
    · exact absurd (by rw [e1]; exact mid_out h0 h1 ho hy (hT.side b l hl)) ho'
    · rw [e2, hT.flat b l hl ho hy, sub_self, mul_zero, add_zero]
  · rw [hne l hli] at ho' ⊢; exact hT.flat b l hl ho' hy

/-- **A move along the segment to the target keeps a committed state committed.** -/
theorem steady_move (hn : 5 ≤ n) (hc : Cells x e) (hcy : Cells y e) (hc' : Cells x' e) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) (hT : Tame x y) (hS : Steady x y) :
    Steady x' y := by
  have e1 : (x' i).1 = (x i).1 + β * ((y i).1 - (x i).1) := by rw [hi]; rfl
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hi]; rfl
  have L : ∀ {b l}, Leads x' b l → Leads x b l := fun h => same_lead hn hc' hc h
  have wy : ∀ {b l}, Leads x b l → Wide (y l).1 b := fun h => (same_lead hn hc hcy h).2
  have F : ∀ f, Inner n (x' f).1 → Inner n (x f).1 := fun f h => same_inner hn hc' hc h
  have fle : ∀ {f r}, (x f).2 ≤ r → (y f).2 ≤ r → (x' f).2 ≤ r := by
    intro f r a1 a2
    by_cases h : f = i
    · subst h; rw [e2]; exact mix_le h0 h1 a1 a2
    · rwa [hne f h]
  have flt : ∀ {f r}, (x f).2 < r → (y f).2 < r → (x' f).2 < r := by
    intro f r a1 a2
    by_cases h : f = i
    · subst h; rw [e2]; exact mix_lt h0 h1 a1 a2
    · rwa [hne f h]
  have up : ∀ {l}, (x l).2 ≤ (y l).2 → (x l).2 ≤ (x' l).2 ∧ (x' l).2 ≤ (y l).2 := by
    intro l a
    by_cases h : l = i
    · subst h; rw [e2]; exact ⟨le_mix h0 h1 le_rfl a, mix_le h0 h1 a le_rfl⟩
    · rw [hne l h]; exact ⟨le_rfl, a⟩
  have out : ∀ {b l}, Leads x b l → Outside b (x l).1 → Outside b (x' l).1 := by
    intro b l hl ho
    by_cases h : l = i
    · subst h; rw [e1]; exact mid_out h0 h1 ho (hS.keep _ _ hl ho).1 (hT.side _ _ hl)
    · rwa [hne l h]
  have upH : ∀ {b l}, Leads x b l → (|(x l).1 - b| = 1 / 2 ∨ |(y l).1 - b| = 1 / 2) → (x l).2 ≤ (y l).2 := by
    intro b l hl h
    by_cases ho : Outside b (x l).1
    · exact (hS.keep _ _ hl ho).2.2
    · have hy := h.resolve_left fun h => ho (half_out hl.2 h)
      exact (hT.flat _ _ hl ho (half_out (wy hl) hy)).ge
  have halfs : ∀ {b l}, Leads x b l → |(x' l).1 - b| = 1 / 2 → |(x l).1 - b| = 1 / 2 ∨ |(y l).1 - b| = 1 / 2 := by
    intro b l hl h
    by_cases hli : l = i
    · subst hli; rw [e1] at h; exact mid_half h0 h1 hl.2.abs (wy hl).abs h
    · rw [hne l hli] at h; exact .inl h
  refine ⟨?_, fun b l hl' ho' => ?_, fun b l hl' h f hf => ?_, fun b l hl' h hlt => ?_⟩
  · obtain ⟨b, l, hl, ho, hf⟩ := hS.above
    have hu := (up (hS.keep b l hl ho).2.2).1
    refine ⟨b, l, same_lead hn hc hc' hl, out hl ho, fun f hf' => ?_⟩
    obtain ⟨a1, a2⟩ := hf f (F f hf')
    exact ⟨(flt a1 a2).trans_le hu, a2.trans_le hu⟩
  · have hl := L hl'
    by_cases ho : Outside b (x l).1
    · obtain ⟨k1, k2, k3⟩ := hS.keep b l hl ho
      refine ⟨k1, ?_, (up k3).2⟩
      by_cases hli : l = i
      · subst hli; rw [e1]; exact mid_le h0 h1 k2 le_rfl
      · rw [hne l hli]; exact k2
    · by_cases hli : l = i
      · subst hli
        rw [e1] at ho'
        obtain ⟨a1, a2⟩ := mid_in h0 h1 ho ho'
        refine ⟨a1, by rw [e1]; exact a2, ?_⟩
        rw [e2, hT.flat b l hl ho a1, sub_self, mul_zero, add_zero]
      · rw [hne l hli] at ho'; exact absurd ho' ho
  · have hl := L hl'
    have h' := h.elim (halfs hl) .inr
    obtain ⟨a1, a2⟩ := hS.half b l hl h' f (F f hf)
    have hu := (up (upH hl h')).1
    exact ⟨(fle a1 a2).trans hu, a2.trans hu⟩
  · have hl := L hl'
    by_cases hx : |(x l).1 - b| = 1 / 2
    · obtain ⟨b', l', hne', hl2, ho2, hle⟩ := hS.rise b l hl hx ((up (upH hl (.inl hx))).1.trans_lt hlt)
      exact ⟨b', l', hne', same_lead hn hc hc' hl2, out hl2 ho2, hle.trans (up (hS.keep _ _ hl2 ho2).2.2).1⟩
    · exfalso
      by_cases hli : l = i
      · subst hli
        rw [e1] at h
        have hβ := mid_one h0 h1 (lt_of_le_of_ne hl.2.abs hx) (wy hl).abs h
        rw [e2, hβ] at hlt
        linarith
      · rw [hne l hli] at h; exact hx h

theorem lifting_move {h : ℝ} (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) (hL : Lifting x y h) : Lifting x' y h := by
  have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hi]; rfl
  refine ⟨fun b l hl' => ?_, fun f hf' => ?_⟩
  · have hl := hL.lead b l (same_lead hn hc' hc hl')
    have : x' l = x l := by
      by_cases hli : l = i
      · subst hli; rw [hi, hl.2.2, mix_self]
      · exact hne l hli
    rw [this]; exact hl
  · obtain ⟨a1, a2, a3⟩ := hL.foll f (same_inner hn hc' hc hf')
    by_cases hfi : f = i
    · subst hfi
      rw [e2]
      refine ⟨mix_le h0 h1 a1 a2, a2, fun he => ?_⟩
      by_contra hy
      have hx : (x f).2 ≠ h := fun hx => hy (a3 hx)
      exact (mix_lt h0 h1 (lt_of_le_of_ne a1 hx) (lt_of_le_of_ne a2 hy)).ne he
    · rw [hne f hfi]; exact ⟨a1, a2, a3⟩

/-- **When the break is complete, the leaders wait on one height.** -/
theorem lifting_of_broken (hn : 5 ≤ n) (hc : Cells x e) (hcy : Cells y e) (hT : Tame x y) (hS : Steady x y)
    (hB : ∀ b l, Leads x b l → |(x l).1 - b| = 1 / 2 ∧ ∀ j, (x j).2 ≤ (x l).2) : ∃ h, Lifting x y h := by
  obtain ⟨b₀, l₀, hl₀, ho₀, hf₀⟩ := hS.above
  refine ⟨(x l₀).2, fun b l hl => ?_, fun f hf => ?_⟩
  · obtain ⟨h1, h2⟩ := hB b l hl
    have hh : (x l).2 = (x l₀).2 := le_antisymm ((hB b₀ l₀ hl₀).2 l) (h2 l₀)
    refine ⟨h1, hh, ?_⟩
    obtain ⟨-, k2, k3⟩ := hS.keep b l hl (half_out hl.2 h1)
    have wy := (same_lead hn hc hcy hl).2
    have hy : |(y l).1 - b| = 1 / 2 := le_antisymm wy.abs (h1 ▸ k2)
    refine Prod.ext (half_eq hl.2 wy h1 hy (hT.side b l hl)).symm (le_antisymm ?_ k3)
    by_contra hlt
    obtain ⟨_, l', _, _, _, hle⟩ := hS.rise b l hl h1 (not_le.1 hlt)
    exact hlt (hle.trans (h2 l'))
  · obtain ⟨a1, a2⟩ := hf₀ f hf
    exact ⟨a1.le, a2.le, fun h => absurd h a1.ne⟩

/-! ## A look -/

/-- What the committed state needs of a destination `s` of the robot `i`. -/
structure Goes (x y : Fin n → ℝ × ℝ) (i : Fin n) (s : ℝ × ℝ) : Prop where
  inner : Inner n (x i).1 → s.2 ≤ (x i).2
  cell : ∀ b, Leads x b i → |s.1 - b| ≤ 1 / 2
  side : ∀ b, Leads x b i → b = 0 → 0 ≤ (x i).1 * s.1
  keep : ∀ b, Leads x b i → Outside b (x i).1 → Outside b s.1 ∧ |(x i).1 - b| ≤ |s.1 - b| ∧ (x i).2 ≤ s.2
  near : ∀ b, Leads x b i → ¬ Outside b (x i).1 → |s.1 - b| < 1 / 2
  half : ∀ b, Leads x b i → Outside b (x i).1 → |(x i).1 - b| = 1 / 2 ∨ |s.1 - b| = 1 / 2 →
    ∀ f, Inner n (x f).1 → (x f).2 ≤ (x i).2 ∧ (y f).2 ≤ (x i).2
  rise : ∀ b, Leads x b i → |(x i).1 - b| = 1 / 2 → (x i).2 < s.2 →
    ∃ b' l', l' ≠ i ∧ Leads x b' l' ∧ Outside b' (x l').1 ∧ s.2 ≤ (x l').2

variable {s : ℝ × ℝ}

theorem tame_look (h0 : 0 ≤ β) (h1 : β ≤ 1) (hi : y' i = partWay (x i) s β) (hne : ∀ j, j ≠ i → y' j = y j)
    (hs : ∀ b, Leads x b i → (b = 0 → 0 ≤ (x i).1 * s.1) ∧ (¬ Outside b (x i).1 → Outside b s.1 → s.2 = (x i).2))
    (hT : Tame x y) : Tame x y' := by
  have e1 : (y' i).1 = (x i).1 + β * (s.1 - (x i).1) := by rw [hi]; rfl
  have e2 : (y' i).2 = (x i).2 + β * (s.2 - (x i).2) := by rw [hi]; rfl
  refine ⟨fun b l hl hb => ?_, fun b l hl ho hy => ?_⟩ <;> by_cases hli : l = i
  · subst hli
    rw [e1]
    nlinarith [mul_nonneg h0 ((hs b hl).1 hb), mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg (x l).1)]
  · rw [hne l hli]; exact hT.side b l hl hb
  · subst hli
    rw [e1] at hy
    rw [e2, (hs b hl).2 ho (mid_in h0 h1 ho hy).1, sub_self, mul_zero, add_zero]
  · rw [hne l hli] at hy ⊢; exact hT.flat b l hl ho hy

/-- **A look with such a destination keeps a committed state committed.** -/
theorem steady_look (h0 : 0 ≤ β) (h1 : β ≤ 1) (hi : y' i = partWay (x i) s β) (hne : ∀ j, j ≠ i → y' j = y j)
    (hG : Goes x y i s) (hS : Steady x y) : Steady x y' := by
  have e1 : (y' i).1 = (x i).1 + β * (s.1 - (x i).1) := by rw [hi]; rfl
  have e2 : (y' i).2 = (x i).2 + β * (s.2 - (x i).2) := by rw [hi]; rfl
  have low : ∀ {r f}, Inner n (x f).1 → (x f).2 ≤ r → (y f).2 ≤ r → (y' f).2 ≤ r := by
    intro r f hf a1 a2
    by_cases h : f = i
    · subst h; rw [e2]; exact (mix_le h0 h1 le_rfl (hG.inner hf)).trans a1
    · rwa [hne f h]
  refine ⟨?_, fun b l hl ho => ?_, fun b l hl h f hf => ?_, fun b l hl h hlt => ?_⟩
  · obtain ⟨b, l, hl, ho, hf⟩ := hS.above
    refine ⟨b, l, hl, ho, fun f hf' => ⟨(hf f hf').1, ?_⟩⟩
    by_cases h : f = i
    · subst h; rw [e2]; exact (mix_le h0 h1 le_rfl (hG.inner hf')).trans_lt (hf f hf').1
    · rw [hne f h]; exact (hf f hf').2
  · by_cases hli : l = i
    · subst hli
      obtain ⟨c1, c2, c3⟩ := hG.keep b hl ho
      rw [e1, e2]
      exact ⟨mid_out h0 h1 ho c1 (hG.side b hl), mid_grow h0 h1 ho c1 (hG.side b hl) c2, le_mix h0 h1 le_rfl c3⟩
    · rw [hne l hli]; exact hS.keep b l hl ho
  · by_cases hli : l = i
    · subst hli
      rw [e1] at h
      have ho : Outside b (x l).1 := by
        by_contra ho
        have a1 := not_out_lt hl.2 ho
        exact h.elim a1.ne (mid_lt h0 h1 a1 (hG.near b hl ho)).ne
      obtain ⟨a1, a2⟩ := hG.half b hl ho (h.elim .inl fun h => mid_half h0 h1 hl.2.abs (hG.cell b hl) h) f hf
      exact ⟨a1, low hf a1 a2⟩
    · rw [hne l hli] at h
      obtain ⟨a1, a2⟩ := hS.half b l hl h f hf
      exact ⟨a1, low hf a1 a2⟩
  · by_cases hli : l = i
    · subst hli
      rw [e2] at hlt ⊢
      have hs : (x l).2 < s.2 := by
        by_contra hc
        exact absurd (mix_le h0 h1 le_rfl (not_lt.1 hc)) (not_le.2 hlt)
      obtain ⟨b', l', a1, a2, a3, a4⟩ := hG.rise b hl h hs
      exact ⟨b', l', a1, a2, a3, (mix_le h0 h1 hs.le le_rfl).trans a4⟩
    · rw [hne l hli] at hlt ⊢; exact hS.rise b l hl h hlt

theorem lifting_look {h : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : y' i = partWay (x i) s β) (hne : ∀ j, j ≠ i → y' j = y j) (hs : s = ((x i).1, h)) (hL : Lifting x y h) :
    Lifting x y' h := by
  subst hs
  refine ⟨fun b l hl => ?_, fun f hf => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hL.lead b l hl
    refine ⟨a1, a2, ?_⟩
    by_cases hli : l = i
    · subst hli
      rw [hi, show (((x l).1, h) : ℝ × ℝ) = x l from Prod.ext rfl a2.symm, mix_self]
    · rw [hne l hli]; exact a3
  · obtain ⟨a1, a2, a3⟩ := hL.foll f hf
    by_cases hfi : f = i
    · subst hfi
      have e2 : (y' f).2 = (x f).2 + β * (h - (x f).2) := by rw [hi]; rfl
      rw [e2]
      exact ⟨a1, mix_le h0 h1 a1 le_rfl, fun hx => by rw [hx]; ring⟩
    · rw [hne f hfi]; exact ⟨a1, a2, a3⟩

/-! ## Heights from another origin -/

theorem steady_shift (v : ℝ) (h : Steady x y) : Steady (lower v x) (lower v y) := by
  refine ⟨?_, fun b l hl ho => ?_, fun b l hl h' f hf => ?_, fun b l hl h' hlt => ?_⟩
  · obtain ⟨b, l, hl, ho, hf⟩ := h.above
    exact ⟨b, l, hl, ho, fun f hf' => ⟨sub_lt_sub_right (hf f hf').1 v, sub_lt_sub_right (hf f hf').2 v⟩⟩
  · obtain ⟨a1, a2, a3⟩ := h.keep b l hl ho
    exact ⟨a1, a2, sub_le_sub_right a3 v⟩
  · obtain ⟨a1, a2⟩ := h.half b l hl h' f hf
    exact ⟨sub_le_sub_right a1 v, sub_le_sub_right a2 v⟩
  · obtain ⟨b', l', a1, a2, a3, a4⟩ := h.rise b l hl h' ((sub_lt_sub_iff_right v).1 hlt)
    exact ⟨b', l', a1, a2, a3, sub_le_sub_right a4 v⟩

end cells

/-! ## The destinations of the grid rules -/

section rules

variable {n m : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b Ξ σ : ℝ} {t : ℝ × ℝ}

/-- **For even `n` a follower does not answer a reading that is not legitimate.**  So the calls that a run needs to
drive the followers of an even team upwards together do not exist in this revision unless the reading is legitimate or
a signal is obeyed (`hno` excludes the second case). -/
theorem even_stays (ho : ¬ Odd n) (hno : ¬ ∃ t', Obey n K (tidy n Q) u t')
    (hL : ∀ c ∈ K, ∀ Ξ, Reading n K (insert ((u, 0), c) (tidy n Q)) Ξ → ¬ Legit n K (insert ((u, 0), c) (tidy n Q)) Ξ)
    (ht : FollowerStep n K Q u t) : t = (u, 0) := by
  rcases ht with ⟨h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hc, Ξ, hR, ht⟩ | ⟨-, h⟩⟩⟩
  · exact absurd h hno
  · exact h
  · rcases ht with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd ⟨ho, hL c hc Ξ hR⟩ h
  · exact h

/-- The destination `t` of a leader at `(u, 0)` is on its side of the middle base, and outside only at its height. -/
def TameTo (b u : ℝ) (t : ℝ × ℝ) : Prop := (b = 0 → 0 ≤ u * t.1) ∧ (¬ Outside b u → Outside b t.1 → t.2 = 0)

theorem tame_stay (z : ℝ) : TameTo b u (u, z) := ⟨fun _ => mul_self_nonneg u, fun h h' => absurd h' h⟩

theorem tame_base (z : ℝ) : TameTo b u (b, z) :=
  ⟨fun h => by show 0 ≤ u * b; rw [h, mul_zero], fun _ h => absurd h (not_out_self b)⟩

theorem tame_go {z : ℝ} (hz : 0 ≤ z) : TameTo b u (b + outward σ b u * z, 0) :=
  ⟨fun h => outward_side hz h, fun _ _ => rfl⟩

/-- A signal point is not outside. -/
theorem signal_inside (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ tidy n Q)
    (hd : Todo n K b Ξ q) : ¬ Outside b (sigOf n K b Ξ q).1 := by
  obtain ⟨i, hi, hc⟩ := (h.gridLead hb hw).col q hq
  obtain ⟨s, a, d, hs, ha, hd', had, hside, hform⟩ :=
    sig_form hb ⟨i, hi, (hc.foll hd.1).1⟩ hd.2.1 hd.1 (rk_pos (h.tidy_colour hq)) (rk_le K q.2)
  have e1 : (sigOf n K b Ξ q).1 = b + s * a := by unfold sigOf; rw [hform Ξ]
  rw [e1]
  by_cases h0 : b = 0
  · subst h0
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [out_zero, zero_add, abs_mul, hs', one_mul, abs_of_pos ha, not_le]
    nlinarith
  · rw [out_side h0, hside h0, add_sub_cancel_left]
    rcases hs with rfl | rfl <;> linarith

theorem tame_signal (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    (ht : SignalStep σ n K (tidy n Q) b u Ξ t) : TameTo b u t := by
  rcases ht with ⟨⟨hub, -⟩, ⟨-, q, hq, hd, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, hq, hd, ⟨s, hs, h1, -⟩, rfl⟩ | ⟨-, rfl⟩⟩
  · exact ⟨fun h0 => by rw [hub, h0, zero_mul], fun _ h' => absurd h' (signal_inside h hb hw hq hd)⟩
  · exact tame_stay _
  · refine ⟨fun h0 => ?_, fun _ h' => absurd h' (signal_inside h hb hw hq hd)⟩
    rw [h0, sub_zero, sub_zero] at h1
    rw [h0, h1, mul_assoc]
    exact mul_nonneg hs.le (mul_self_nonneg _)
  · exact tame_base _

theorem tame_three (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    (ht : Three.LeaderStep σ n K Q b u t) : TameTo b u t := by
  have brk : ∀ {t : ℝ × ℝ}, Three.BreakMove σ n Q b u t → TameTo b u t := by
    rintro t ⟨v, -, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩⟩
    · rw [div_eq_mul_inv]; exact tame_go (by norm_num)
    · exact tame_go (by norm_num)
    all_goals exact tame_stay _
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, Ξ, -, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, Ξ, -, ht⟩ |
    ⟨-, ⟨-, Ξ, -, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ht⟩⟩⟩⟩⟩
  · exact tame_stay _
  · exact brk ht
  · exact tame_signal h hb hw ht
  · exact tame_stay _
  · rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · exact tame_base _
    · exact tame_base _
    · exact tame_base _
    · exact tame_stay _
  · exact tame_signal h hb hw ht
  · exact tame_base _
  · exact brk ht

/-- **Every destination of a leader of the fifth revision is tame.** -/
theorem tame_leader (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    (ht : LeaderStep σ n K Q b u t) : TameTo b u t := by
  rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, w, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, v, -, ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
    ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩⟩⟩
  · exact tame_three h hb hw ht
  · exact tame_stay _
  · exact tame_go (by norm_num)
  · exact tame_stay _
  · exact tame_go (by norm_num)
  · exact tame_stay _
  · exact tame_stay _
  · rw [div_eq_mul_inv]; exact tame_go (by norm_num)
  · exact tame_stay _

variable {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {i : Fin n}

theorem facts_of (hn : 5 ≤ n) (hc : Cells x e) (hQ : Sight x col i Q) : Facts n (palette col) Q (x i).1 := by
  refine ⟨hn, fun q hq => ?_, ⟨e i, (e i).isLt, hc i⟩, fun q hq q' hq' k h h' => ?_, fun k hk => ?_, fun q hq => ?_⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact ⟨e j, (e j).isLt, hc j⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨j', -, rfl⟩ := (hQ q').1 hq'
    have : (e j : ℕ) = e j' := ((hc j).index hn h).trans ((hc j').index hn h').symm
    rw [e.injective (Fin.ext this)]
  · have := hc (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at this
    by_cases h : e.symm ⟨k, hk⟩ = i
    · rw [h] at this; exact .inl this
    · exact .inr ⟨_, hQ.mem h, this⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact mem_palette col j

theorem grid_leader (hn : 5 ≤ n) (hl : Leads x b i) (hs : GridStep σ n K Q (x i).1 t) :
    LeaderStep σ n K Q b (x i).1 t := by
  rcases hs with ⟨h, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl.2 (h b hl.1)
  · rwa [wide_unique hn hl.1 hb' hl.2 hw']

/-- The top that a leader sees is the top of the followers. -/
theorem top_facts (hn : 5 ≤ n) (hc : Cells x e) (hQ : Sight x col i Q) (hl : Leads x b i) {v : ℝ}
    (hv : Top n (tidy n Q) v) :
    (∀ f, Inner n (x f).1 → (x f).2 ≤ v) ∧ ∃ f, Inner n (x f).1 ∧ (x f).2 = v := by
  constructor
  · intro f hf
    have hfi : f ≠ i := fun h => hf b hl.1 (by rw [h]; exact hl.2)
    have e1 : snap n (x f) = x f := by
      unfold snap
      exact ite_eq_right fun h => hf _ (home_base h.2) h.1
    have : ((x f, col f) : (ℝ × ℝ) × Fin m) ∈ tidy n Q :=
      Finset.mem_image.2 ⟨_, hQ.mem hfi, Prod.ext e1 rfl⟩
    exact hv.2 _ this hf.foll
  · obtain ⟨⟨q, hq, hf, hqv⟩, -⟩ := hv
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, -, rfl⟩ := (hQ q₀).1 hq₀
    have e2 : (snap n (x j)).2 = (x j).2 := by unfold snap; split_ifs <;> rfl
    refine ⟨j, ?_, e2.symm.trans hqv⟩
    rcases snap_col hn (hc j) with ⟨hb, hN⟩ | ⟨hb, -⟩
    · exact absurd hN (hf _ hb)
    · exact (inner_iff hn hc).2 hb

/-- **In a committed state every destination of the grid rules is as the commitment needs it.** -/
theorem grid_goes (hσ : σ = 1 ∨ σ = -1) (hn : 5 ≤ n) (hc : Cells x e) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hS : Steady x y) (hs : GridStep σ n (palette col) Q (x i).1 t) : Goes x y i t := by
  obtain ⟨b₀, l₀, hl₀, ho₀, hf₀⟩ := hS.above
  have hF := facts_of hn hc hQ
  -- the places are not sound, so a leader breaks
  have brk : ∀ {b}, Leads x b i → BreakMove σ n (palette col).card Q b (x i).1 t := by
    intro b hl
    rcases grid_leader hn hl hs with ⟨⟨c, -, hD⟩, -⟩ | ⟨-, ht⟩
    · exfalso
      by_cases h : l₀ = i
      · subst h
        exact (hD.1 b₀ hl₀.1 _ (Finset.mem_insert_self _ _) hl₀.2).2 ho₀
      · exact (hD.1 b₀ hl₀.1 _ (Finset.mem_insert_of_mem (hQ.mem h)) hl₀.2).2 ho₀
    · exact ht
  have key : ∀ b, Leads x b i → Outside b (x i).1 →
      (|(x i).1 - b| = 1 / 2 ∨ |t.1 - b| = 1 / 2 → ∀ f, Inner n (x f).1 → (x f).2 ≤ (x i).2 ∧ (y f).2 ≤ (x i).2) ∧
      (|(x i).1 - b| = 1 / 2 → (x i).2 < t.2 →
        ∃ b' l', l' ≠ i ∧ Leads x b' l' ∧ Outside b' (x l').1 ∧ t.2 ≤ (x l').2) := by
    intro b hl ho
    have hh : |(x i).1 - b| = 1 / 2 ∨ |(x i).1 - b| = 1 / 2 →
        ∀ f, Inner n (x f).1 → (x f).2 ≤ (x i).2 ∧ (y f).2 ≤ (x i).2 := fun h => hS.half b i hl (.inl (h.elim id id))
    rcases brk hl with ⟨hno, -⟩ | ⟨-, v, hv, ⟨hno, -⟩ | ⟨-, ⟨-, l, hlQ, hlO, rfl⟩ | ⟨-, ⟨hnd, rfl⟩ | ⟨hnd, ⟨⟨hne, hall⟩, rfl⟩ |
      ⟨-, rfl⟩⟩⟩⟩⟩
    · exact absurd ho hno
    · exact absurd ho hno
    · refine ⟨hh, fun _ _ => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hQ l).1 hlQ
      obtain ⟨b', hb', -, hw', ho'⟩ := hlO.1
      exact ⟨b', j, hj, ⟨hb', hw'⟩, ho', le_rfl⟩
    · refine ⟨hh, fun h _ => ?_⟩
      exfalso
      obtain ⟨-, f, hf, rfl⟩ := top_facts hn hc hQ hl hv
      have := (hh (.inl h) f hf).1
      rw [h0] at this
      unfold Four.need at hnd
      rw [ite_eq_left ⟨h, this⟩] at hnd
      exact lt_irrefl _ hnd
    · refine ⟨fun _ f hf => ?_, fun h => absurd h hne⟩
      have htop := (top_facts hn hc hQ hl hv).1 f hf
      unfold Four.need at hnd
      rw [ite_eq_right fun h => hne h.1] at hnd
      have h2 : (x l₀).2 = 0 := by
        by_cases h : l₀ = i
        · rw [h, h0]
        · refine (hall _ (hQ.mem h) ⟨b₀, hl₀.1, fun hb => h ?_, hl₀.2⟩).2
          subst hb
          exact lead_one hn hc hl₀ hl
      have h3 := (hf₀ f hf).2
      rw [h0]
      exact ⟨by linarith, by linarith⟩
    · exact ⟨hh, fun _ h => absurd h (by rw [h0]; exact lt_irrefl _)⟩
  refine ⟨fun hi => ?_, fun b hl => ?_, fun b hl => ?_, fun b hl ho => ?_, fun b hl ho => ?_, fun b hl ho => (key b hl ho).1,
    fun b hl h => (key b hl (half_out hl.2 h)).2 h⟩
  · -- a follower
    rw [h0]
    rcases hs with ⟨-, ht⟩ | ⟨h, -⟩
    swap
    · exact absurd hi h
    rcases ht with ⟨-, ⟨-, b, -, l, -, -, Ξ, k, -, hr, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨ha, -⟩⟩
    · exact hr
    · exact le_rfl
    · exact le_rfl
    · exfalso
      have h : l₀ ≠ i := fun h => hi b₀ hl₀.1 (by rw [← h]; exact hl₀.2)
      exact ha ⟨b₀, hl₀.1, _, hQ.mem h, hl₀.2, fun hb => not_out_self b₀ (by
        have hb : (x l₀).1 = b₀ := hb
        rwa [hb] at ho₀)⟩
  · exact (leaderStep_cell hσ hF hl.1 hl.2 (grid_leader hn hl hs)).abs
  · exact (tame_leader hF hl.1 hl.2 (grid_leader hn hl hs)).1
  · rw [h0]
    exact leaderStep_commits hl.1 hl.2 ho (grid_leader hn hl hs)
  · rcases breakMove_start ho (brk hl) with ⟨h1, -⟩ | ⟨rfl, -⟩
    · rw [h1]; exact not_out_lt hl.2 ho
    · show |b + outward σ b (x i).1 * (2 / 5) - b| < 1 / 2
      rw [outward_abs hσ (by norm_num)]; norm_num

end rules

/-! ## From the plane to folded units -/

section plane

variable {n m : ℕ} {α c : ℝ} {p g : Fin n → P} {e : Fin n ≃ Fin n} {i : Fin n}

theorem broken_iff (hα : 0 < α) : Broken n α c (Finset.univ.image p) ↔ ∀ b l, Leads (shape n α c p) b l →
    |(shape n α c p l).1 - b| = 1 / 2 ∧ ∀ j, (shape n α c p j).2 ≤ (shape n α c p l).2 := by
  constructor
  · intro h b l hl
    obtain ⟨h1, h2⟩ := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hl.1 hl.2
    exact ⟨h1, fun j => div_le_div_of_nonneg_right
      (sub_le_sub_right (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) 0) hα.le⟩
  · intro h q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2⟩ := h b l ⟨hb, hw⟩
    refine ⟨h1, fun q' hq' => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq'
    have : (p j 1 - 0) / α ≤ (p l 1 - 0) / α := h2 j
    have := (div_le_div_iff_of_pos_right hα).1 this
    linarith

/-- A point of a cell is known from its folded units. -/
theorem spot_inj (hn : 5 ≤ n) (hα : 0 < α) {j : Fin n} {a d : P} (ha : FCol n j (fold n ((a 0 - c) / α)))
    (hd : FCol n j (fold n ((d 0 - c) / α))) (h : spot n α c 0 a = spot n α c 0 d) : a = d := by
  have h1 : fold n ((a 0 - c) / α) = fold n ((d 0 - c) / α) := congrArg Prod.fst h
  have h2 : (a 1 - 0) / α = (d 1 - 0) / α := congrArg Prod.snd h
  have h3 : (a 0 - c) / α = (d 0 - c) / α := by
    rw [← unfold_fold hn j.isLt ha, ← unfold_fold hn j.isLt hd, h1]
  rw [div_left_inj' hα.ne'] at h2 h3
  ext k
  fin_cases k
  · show a 0 = d 0
    linarith
  · show a 1 = d 1
    linarith

theorem move_units (hn : 5 ≤ n) (hα : 0 < α)
    (he : ∀ j, FCol n (e j) (fold n ((p j 0 - c) / α)) ∧ FCol n (e j) (fold n ((g j 0 - c) / α)))
    {q : P} (hq : q ∈ segment ℝ (p i) (g i)) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ shape n α c (Function.update p i q) i = partWay (shape n α c p i) (shape n α c g i) β ∧
      (∀ j, j ≠ i → shape n α c (Function.update p i q) j = shape n α c p j) ∧
      Cells (shape n α c (Function.update p i q)) e := by
  obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
  refine ⟨β, b0, b1, ?_, fun j hj => ?_, fun j => ?_⟩
  · unfold shape
    rw [Function.update_self]
    exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
  · unfold shape; rw [Function.update_of_ne hj]
  · show FCol n (e j) (fold n ((Function.update p i q j 0 - c) / α))
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, eq 0]
      exact plane_between hn hα (he j).1 (he j).2 (on_way b0 b1)
    · rw [Function.update_of_ne hj]; exact (he j).1

theorem look_units (hn : 5 ≤ n) (he : FCol n (e i) (fold n ((p i 0 - c) / α))) {z D : P} {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hD : FCol n (e i) (fold n ((D 0 - c) / α))) (hz : ∀ k, z k = p i k + β * (D k - p i k)) :
    shape n α c (Function.update g i z) i = partWay (shape n α c p i) (spot n α c 0 D) β ∧
      ∀ j, j ≠ i → shape n α c (Function.update g i z) j = shape n α c g j := by
  refine ⟨?_, fun j hj => ?_⟩
  · unfold shape
    rw [Function.update_self]
    exact shape_mix hn (e i).isLt he hD h0 h1 hz
  · unfold shape; rw [Function.update_of_ne hj]

/-- **On a row that is a frame of an odd team, the equidistant place of the middle robot is the middle.** -/
theorem row_middle (hn : 5 ≤ n) (hα : 0 < α) (ho : Odd n) (he : ∀ j, FCol n (e j) (fold n ((p j 0 - c) / α)))
    {L R : ℝ} {k : Fin n ≃ Fin n} (h : Two.OnRow p g L R k) (hb : Base n (((e i : ℕ) : ℝ) - half n)) :
    (Two.place n L R (k i) - c) / α = 0 := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hf : ∀ j, FCol n (e j) ((p j 0 - c) / α) := fun j => by have := he j; rwa [fold_odd ho] at this
  have lt : ∀ a b, e a < e b → p a 0 < p b 0 := fun a b hab => by
    have := (div_lt_div_iff_of_pos_right hα).1 ((hf a).lt hn (hf b) hab)
    linarith
  have mono : ∀ a b, k a < k b → e a < e b := by
    intro a b hab
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h' | h'
    · exact lt_asymm (lt b a h') (h.ord a b hab).1
    · rw [e.injective h'] at hab; exact lt_irrefl _ hab
  let f : Fin n → Fin n := fun m => e (k.symm m)
  have hm : StrictMono f := fun a b hab => mono _ _ (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hid : f = id := by
    refine (hm.range_inj_of_wellFoundedLT strictMono_id).1 ?_
    rw [Set.range_id, Set.range_eq_univ]
    exact Finite.surjective_of_injective hm.injective
  have hek : ∀ a, e a = k a := fun a => by
    have := congrFun hid (k a)
    simpa [f] using this
  have ends : ∀ a, ((k a : ℕ) : ℝ) - half n ≠ 0 → p a 0 = c + α * (((k a : ℕ) : ℝ) - half n) := by
    intro a ha
    rcases hf a with ⟨hb, -⟩ | ⟨-, e1⟩
    · rw [hek a] at hb; exact absurd ((base_odd ho).1 hb) ha
    · rw [hek a, div_eq_iff hα.ne'] at e1; linarith
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨n - 1, by omega⟩) : Fin n) : ℕ) = n - 1 := by rw [Equiv.apply_symm_apply]
  have c1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have eL := ends _ (by rw [h0, hh]; push_cast; intro h; linarith)
  have eR := ends _ (by rw [h1, c1, hh]; intro h; linarith)
  rw [h.left _ h0, h0] at eL
  rw [h.right _ h1, h1, c1] at eR
  have hb' := (base_odd ho).1 hb
  rw [hek i] at hb'
  have hpl : (Two.place n L R (k i) - c) / α = ((k i : ℕ) : ℝ) - half n := by
    rw [div_eq_iff hα.ne', eL, eR, hh]
    unfold Two.place
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rw [hpl, hb']

/-- **When the lift is complete, the row begins**: all robots are on one height and no move is pending. -/
theorem row_of_level (hn : 5 ≤ n) (hF : Framed α c p g) (hl : ∀ a b, p a 1 = p b 1) {h : ℝ}
    (hL : Lifting (shape n α c p) (shape n α c g) h) : RowPhase p g := by
  have hx := hF.inj hn
  obtain ⟨hα, e, he⟩ := hF
  have hc : Cells (shape n α c p) e := fun j => (he j).1
  have hcy : Cells (shape n α c g) e := fun j => (he j).2
  obtain ⟨b, l, hbl⟩ := lead_ex hn hc
  have hh : ∀ j, (shape n α c p j).2 = h := fun j => by
    rw [← (hL.lead b l hbl).2.1]
    show (p j 1 - 0) / α = (p l 1 - 0) / α
    rw [hl j l]
  have hgp : g = p := by
    funext j
    refine spot_inj hn hα (he j).2 (he j).1 ?_
    show shape n α c g j = shape n α c p j
    rcases inner_or hn hc j with hf | ⟨b, hj⟩
    · refine Prod.ext ?_ (((hL.foll j hf).2.2 (hh j)).trans (hh j).symm)
      rw [inner_at hn hc hf, inner_at hn hcy (same_inner hn hc hcy hf)]
    · exact (hL.lead b j hj).2.2
  obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hl
  rw [hgp]
  exact ⟨L, R, k, hk⟩

end plane

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The three kinds of a look in a frame.** -/
theorem look_cases (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {p g : Fin w.1.n → P} (hFr : Framed α c p g)
    {e : Fin w.1.n ≃ Fin w.1.n} (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α))) {i : Fin w.1.n} {σ : ℝ}
    {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O) (hD : Step σ (p i) O D) :
    (Two.Uneven w.1.n p ∧ D 1 = p i 1 ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) ∧
      (Odd w.1.n → Base w.1.n (((e i : ℕ) : ℝ) - half w.1.n) → D 0 = p i 0 ∨ (D 0 - c) / α = 0)) ∨
    (¬ Two.Uneven w.1.n p ∧ ¬ Broken w.1.n α c (Finset.univ.image p)) ∨
    (Broken w.1.n α c (Finset.univ.image p) ∧ D 0 = p i 0 ∧ (∃ j, D 1 = p j 1) ∧ ∀ j, p j 1 ≤ D 1) := by
  have hx := hFr.inj hn
  have hα := hFr.1
  rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨hu, hG⟩
  · left
    obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hu.1
    obtain ⟨hD1, a, ha, b, hb, hab, s, hs, hD0⟩ := hL
    rw [hv.pos_eq] at ha hb hab hs
    obtain rfl := hk.spot hn hab ha hb hs
    refine ⟨hu, hD1, ?_, fun ho hb => ?_⟩ <;> rcases hD0 with ⟨-, e'⟩ | ⟨-, e'⟩
    · rw [e']; exact he i
    · rw [e']; exact row_places hn hα he hk i
    · exact .inl e'
    · rw [e']; exact .inr (row_middle hn hα ho he hk hb)
  · right
    by_cases hB : Broken w.1.n α c (Finset.univ.image p)
    · right
      rcases hG with ⟨⟨α', c', hF', hB'⟩, -⟩ | ⟨-, hR⟩
      · obtain ⟨rfl, rfl⟩ := frame_same hn hFr.isFrame hF'
        exact absurd hB hB'
      · obtain ⟨h1, ⟨q, hq, hq1⟩, h3⟩ := hR
        rw [hv.pos_eq] at hq h3
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        exact ⟨hB, h1, ⟨j, hq1⟩, fun j => h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    · exact .inl ⟨hu, hB⟩

/-- One event keeps the targets of the leaders tame. -/
theorem tame_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t))
    (hT : Tame (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))) :
    Tame (shape w.1.n α c (r.posAt (t + 1))) (shape w.1.n α c (aimAt r (t + 1))) := by
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (shape w.1.n α c (r.posAt t)) e := fun j => (he j).1
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact hT
  · obtain ⟨β, b0, b1, hm, hne, hc'⟩ := move_units hn hα he hq
    rw [hp, hg]
    exact tame_move hn hc hc' b0 b1 hm hne hT
  · rw [hp, hg]
    rcases look_cases hn h2 hFr (fun i => (he i).1) hv hD with
      ⟨-, hD1, hcD, hmid⟩ | ⟨hun, hB⟩ | ⟨-, hD0, -, -⟩
    · obtain ⟨hm, hne⟩ := look_units (g := aimAt r t) hn (he i).1 b0 b1 hcD hz
      refine tame_look b0 b1 hm hne (fun b hl => ⟨fun hb => ?_, fun _ _ => ?_⟩) hT
      · have hbase := (lead_iff hn hc).1 hl
        have ho : Odd w.1.n := by
          by_contra ho
          have hr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
          have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
          rcases (base_even ho).1 hl.1 with h | h <;> rw [hb, hh] at h <;> linarith
        show 0 ≤ fold w.1.n ((r.posAt t i 0 - c) / α) * fold w.1.n ((D 0 - c) / α)
        rcases hmid ho (hbase.2 ▸ hbase.1) with h | h
        · rw [h]; exact mul_self_nonneg _
        · rw [h, fold_odd ho, fold_odd ho, mul_zero]
      · show (D 1 - 0) / α = (r.posAt t i 1 - 0) / α
        rw [hD1]
    · obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hun hB hD
      obtain ⟨hm, hne⟩ := look_units (g := aimAt r t) hn (he i).1 b0 b1 hcD hz
      refine tame_look b0 b1 hm hne (fun b hl => ?_) hT
      have hcl : Cells (lower (shape w.1.n α c (r.posAt t) i).2 (shape w.1.n α c (r.posAt t))) e := hc
      have hl' : Leads (lower (shape w.1.n α c (r.posAt t) i).2 (shape w.1.n α c (r.posAt t))) b i := hl
      have h := tame_leader (facts_of hn hcl hQ) hl.1 hl.2 (grid_leader hn hl' hs)
      rw [← eD] at h
      refine ⟨h.1, fun h3 h4 => ?_⟩
      have h5 : (D 1 - r.posAt t i 1) / α = 0 := h.2 h3 h4
      have h6 : D 1 = r.posAt t i 1 := by
        rcases div_eq_zero_iff.1 h5 with h | h
        · linarith
        · exact absurd h hα.ne'
      show (D 1 - 0) / α = (r.posAt t i 1 - 0) / α
      rw [h6]
    · obtain ⟨hm, hne⟩ := look_units (g := aimAt r t) hn (he i).1 b0 b1 (by rw [hD0]; exact (he i).1) hz
      have h1 : (spot w.1.n α c 0 D).1 = (shape w.1.n α c (r.posAt t) i).1 := by
        show fold w.1.n ((D 0 - c) / α) = fold w.1.n ((r.posAt t i 0 - c) / α)
        rw [hD0]
      refine tame_look b0 b1 hm hne (fun b hl => ⟨fun _ => ?_, fun h3 h4 => ?_⟩) hT
      · rw [h1]; exact mul_self_nonneg _
      · rw [h1] at h4; exact absurd h4 h3

/-- **In a run that starts on a frame the targets of the leaders are tame at every moment.** -/
theorem tame_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (t : ℕ) :
    Framed α c (r.posAt t) (aimAt r t) ∧ Tame (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) := by
  induction t with
  | zero =>
    have hp := start_at hr
    have hg : aimAt r 0 = w.1.start := by rw [← hp]; rfl
    rw [hp, hg]
    exact ⟨framed_of_vert hn hF fun _ => rfl, fun _ _ _ _ => mul_self_nonneg _, fun _ _ _ h h' => absurd h' h⟩
  | succ t ih => exact ⟨framed_succ hr hn h2 ih.1, tame_succ hr hn h2 ih.1 ih.2⟩

/-- **What stays true after a commitment until the level row**: the state is committed, or the break is complete and
the followers rise to the height of the leaders. -/
def Held {n : ℕ} (α c : ℝ) (p g : Fin n → P) : Prop :=
  Committed α c p g ∨ ∃ h, Lifting (shape n α c p) (shape n α c g) h

theorem lifting_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {h : ℝ}
    (hL : Lifting (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) h) :
    RowPhase (r.posAt t) (aimAt r t) ∨
      Lifting (shape w.1.n α c (r.posAt (t + 1))) (shape w.1.n α c (aimAt r (t + 1))) h := by
  by_cases hlev : ∀ a b, r.posAt t a 1 = r.posAt t b 1
  · exact .inl (row_of_level hn hFr hlev hL)
  right
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (shape w.1.n α c (r.posAt t)) e := fun j => (he j).1
  have top : ∀ j, (shape w.1.n α c (r.posAt t) j).2 ≤ h := fun j => by
    rcases inner_or hn hc j with hf | ⟨b, hj⟩
    · exact (hL.foll j hf).1
    · exact (hL.lead b j hj).2.1.le
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact hL
  · obtain ⟨β, b0, b1, hm, hne, hc'⟩ := move_units hn hα he hq
    rw [hp, hg]
    exact lifting_move hn hc hc' b0 b1 hm hne hL
  · rw [hp, hg]
    rcases look_cases hn h2 hFr (fun i => (he i).1) hv hD with ⟨hu, -⟩ | ⟨-, hB⟩ | ⟨-, hD0, ⟨j, hj⟩, hmax⟩
    · exact absurd hu.1 hlev
    · refine absurd ((broken_iff hα).2 fun b l hl => ⟨(hL.lead b l hl).1, fun j => ?_⟩) hB
      rw [(hL.lead b l hl).2.1]; exact top j
    · obtain ⟨hm, hne⟩ := look_units (g := aimAt r t) hn (he i).1 b0 b1 (by rw [hD0]; exact (he i).1) hz
      refine lifting_look b0 b1 hm hne (Prod.ext ?_ (le_antisymm ?_ ?_)) hL
      · show fold w.1.n ((D 0 - c) / α) = fold w.1.n ((r.posAt t i 0 - c) / α)
        rw [hD0]
      · show (D 1 - 0) / α ≤ h
        rw [hj]; exact top j
      · obtain ⟨b, l, hl⟩ := lead_ex hn hc
        rw [← (hL.lead b l hl).2.1]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (hmax l) 0) hα.le

/-- **One event keeps what a commitment has reached**, unless the level row has begun. -/
theorem held_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t))
    (hT : Tame (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)))
    (hH : Held α c (r.posAt t) (aimAt r t)) :
    RowPhase (r.posAt t) (aimAt r t) ∨ Held α c (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  rcases hH with hS | ⟨h, hL⟩
  swap
  · exact (lifting_succ hr hn h2 hFr hL).imp_right fun h' => .inr ⟨h, h'⟩
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (shape w.1.n α c (r.posAt t)) e := fun j => (he j).1
  have hcy : Cells (shape w.1.n α c (aimAt r t)) e := fun j => (he j).2
  unfold Committed at hS
  by_cases hB : Broken w.1.n α c (Finset.univ.image (r.posAt t))
  · obtain ⟨h, hL⟩ := lifting_of_broken hn hc hcy hT hS ((broken_iff hα).1 hB)
    exact (lifting_succ hr hn h2 hFr hL).imp_right fun h' => .inr ⟨h, h'⟩
  right; left
  unfold Committed
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact hS
  · obtain ⟨β, b0, b1, hm, hne, hc'⟩ := move_units hn hα he hq
    rw [hp, hg]
    exact steady_move hn hc hcy hc' b0 b1 hm hne hT hS
  · -- a leader is above a follower, so the robots are not on one row
    have hun : ¬ Two.Uneven w.1.n (r.posAt t) := by
      rintro ⟨hlev, -⟩
      obtain ⟨b, l, -, -, hf⟩ := hS.above
      obtain ⟨f, hf'⟩ := inner_ex hn hc
      have h1 : (r.posAt t f 1 - 0) / α < (r.posAt t l 1 - 0) / α := (hf f hf').1
      rw [hlev f l] at h1
      exact lt_irrefl _ h1
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hun hB hD
    -- heights from the robot that looks
    obtain ⟨v, hvdef⟩ : ∃ v, v = (shape w.1.n α c (r.posAt t) i).2 := ⟨_, rfl⟩
    rw [← hvdef] at hQ
    have low : ∀ (p : Fin w.1.n → P) j, lower v (shape w.1.n α c p) j = spot w.1.n α c (r.posAt t i 1) (p j) := by
      intro p j
      rw [hvdef]
      unfold lower shape spot
      refine Prod.ext rfl ?_
      simp only; ring
    have hcl : Cells (lower v (shape w.1.n α c (r.posAt t))) e := hc
    have hSl := steady_shift v hS
    have hG := grid_goes hσ hn hcl hQ (by show (shape w.1.n α c (r.posAt t) i).2 - v = 0; rw [hvdef]; ring) hSl hs
    have hlook := steady_look (y' := lower v (shape w.1.n α c (aimAt r (t + 1)))) b0 b1
      (by
        rw [low, low, hg, Function.update_self, ← eD]
        exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz)
      (fun j hj => by rw [low, low, hg, Function.update_of_ne hj]) hG hSl
    have := steady_shift (-v) hlook
    rw [lower_lower, lower_lower] at this
    rw [hp]
    exact this

/-- **A commitment is never taken back.**  In an admitted run that starts on a frame, let the state be committed at
time `s`.  Then at every later time the level row has begun, or the state is still committed, or the break is complete and
the followers rise to the leaders.  This is the safety half of `CommitEnds`; the bound on the time is open. -/
theorem commit_held (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s : ℕ} (hC : Committed α c (r.posAt s) (aimAt r s))
    {t : ℕ} (ht : s ≤ t) :
    (∃ u, s ≤ u ∧ u ≤ t ∧ RowPhase (r.posAt u) (aimAt r u)) ∨ Held α c (r.posAt t) (aimAt r t) := by
  induction t, ht using Nat.le_induction with
  | base => exact .inr (.inl hC)
  | succ t hst ih =>
    rcases ih with ⟨u, h1, h3, h⟩ | h
    · exact .inl ⟨u, h1, by omega, h⟩
    · obtain ⟨hFr, hT⟩ := tame_run hr hn h2 hF t
      rcases held_succ hr hn h2 hFr hT h with h | h
      · exact .inl ⟨t, hst, by omega, h⟩
      · exact .inr h

/-- **From a commitment to the level row some leader is outside its base.** -/
theorem commit_outside (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s : ℕ} (hC : Committed α c (r.posAt s) (aimAt r s))
    {t : ℕ} (ht : s ≤ t) (hno : ∀ u, s ≤ u → u ≤ t → ¬ RowPhase (r.posAt u) (aimAt r u)) :
    ∃ b l, Leads (shape w.1.n α c (r.posAt t)) b l ∧ Outside b (shape w.1.n α c (r.posAt t) l).1 := by
  rcases commit_held hr hn h2 hF hC ht with ⟨u, h1, h3, h⟩ | hS | ⟨h, hL⟩
  · exact absurd h (hno u h1 h3)
  · obtain ⟨b, l, hl, ho, -⟩ := hS.above
    exact ⟨b, l, hl, ho⟩
  · obtain ⟨-, e, he⟩ := (tame_run hr hn h2 hF t).1
    obtain ⟨b, l, hl⟩ := lead_ex (x := shape w.1.n α c (r.posAt t)) (e := e) hn fun j => (he j).1
    exact ⟨b, l, hl, half_out hl.2 (hL.lead b l hl).1⟩

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Settle
