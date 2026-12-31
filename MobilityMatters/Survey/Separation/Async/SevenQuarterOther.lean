module

public import MobilityMatters.Survey.Separation.Async.SevenAfterFinal
public import MobilityMatters.Survey.Separation.Async.SevenLossRun

@[expose] public section

/-!
# Seventh revision for `separation/async`: the two cases left out by `Fit` are reached from a dropped row (`n = 7`)

Hub task 7275, continues tasks 7265 and 7266.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenAfterFinal.last_view_ends` needs `Fit` at a last view of the resting leader.  `Fit` leaves out a nearest follower `a` of another colour
than the leader's (A) that rests exactly `1/4` below its row, or (B) that is on its row and has an old target.

**The answer.**  Both cases are reached by literal events from a state in the form of `SevenRowRest.Dropped`, with no complete break, with no
new target by a last view (what `SevenHeightFinal.Quiet` asks), and after a call of a follower at distance `3`.  So `Fit` does not follow from
these hypotheses at the level of events: neither case can be excluded in this way.  From case (B) a follower in column `3` can get a target
`2` below its right row.

**It is a chain of events in the compass frame, not an admitted run** `SepERun`: that a run from idle robots reaches the first state
is by hand only (the list of `SevenLossRun`), so nothing is refuted for runs.

| source | Lean | status |
|---|---|---|
| ours: with one follower on `Ξ` and one on its row the leader has no last view | `SevenQuarterOther.not_last` | PROVED for odd `n ≥ 5` |
| ours: the leader on `(0, Ξ)` has a last view if all followers are on their rows, but for a closest one `1/4` below | `SevenQuarterOther.last_view_of` | PROVED for odd `n ≥ 5` |
| ours: the wrong call and the service of task 7266, now with no new target by a last view | `SevenQuarterOther.hush_call`, `hush_round`, `hush_serves` | PROVED for odd `n ≥ 5` (hypotheses of `SevenLossRun.call_phase`, `Held`) |
| ours: both cases at a last view of the resting leader, and the loss of `2` after (B) | `SevenQuarterOther.seven_cases` | PROVED (`n = 7`, three colours, least move `q ≤ 1/100`) |
| ours: an admitted run from idle robots contains the chain | none | NOT in Lean, open |
| ours: whether the start always ends after (A) or (B), and in how many epochs | none | NOT STATED, open |

## The proof

The chain is that of `SevenLossRun.to_service`; the statement there does not say who looks at what, so its events are gone through again.
While the leader is off the middle column nobody has a last view.  The only looks with the leader on it are its own at `(0, Ξ)` in a round of
the service; then one follower is still on `Ξ` and `a` is on its row, and no height fits both within `1/4`.  At the end `a` is on its
row with a target `1/4` below: case (B); its move gives case (A).  The leader does not know its colour; with that of `a` the places are
those of the final phase.  The loss is `SevenHeightLoss.loss_fails`.

## The search that came first

The exact program of task 7265, `n = 7`, **two** colours (the field for three is too large for it), 25 CPU-seconds for each run, all
starts planted, so it says nothing about what a run reaches.  Case (B), first last view by the leader while `a` is on its row: 746 of
1258 ended clean, 512 in a complete break.  Case (A): 2659 of 2665 clean, 6 in a break.  At most 4 epochs.  Control: the homecoming
of task 7160 (`n = 6`) was found 650 times from its planted start and not at all in the other mode.  The theorems do not use it.

## What is left (a flat list)

1. An admitted run from idle robots to the first state (`SevenLossRun.begun`, `olds`), so that the two cases are reached by a run.
2. What follows from the two cases in every run: an end in order or a complete break, within a stated number of epochs.
3. `last_view_ends` without `Fit`: it cannot be had by an exclusion from its other hypotheses for events; whether it is false is not decided.
4. Two colours: the chain here has three.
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

namespace SevenQuarterOther

open Settle (Cells lead_one)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead)
open SevenColumnFirst (sight_ex cells_move obeys_any)
open SevenHeightFinal (LastView home_of)
open SevenHeightLoss (Unbroken hue)
open SevenAfterFinal (Fit)
open Six.Service (InOrder)
open SevenLossRun

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g a : Fin n} {col : Fin n → Fin m} {Ξ q : ℝ}

/-! ## Who has a last view -/

/-- Nobody has a last view while the leader is off the middle column. -/
theorem off_axis (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0) : ¬ LastView col x i := fun h => h0 (h.1 0 l hl)

/-- **With one follower on `Ξ` and one on its row the leader has no last view.** -/
theorem not_last (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hf : f ≠ l) (hg : g ≠ l) (ef : (x f).2 = Ξ)
    (eg : (x g).2 = rowOf col Ξ g) : ¬ LastView col x l := by
  rintro ⟨-, ⟨-, v, S, Ξ', hV, hF⟩ | ⟨hi, -⟩⟩
  · have key : ∀ j, j ≠ l → |(x j).2 - v - row Ξ' (rk (palette col) (col j))| ≤ 1 / 4 := fun j hj => by
      have hin := (inner_ne ho hn hc hl).2 hj
      obtain ⟨c, h1, h2⟩ := hV.all j
      rw [← h2 hin hj]
      exact (hF.1 _ h1 (foll_of hin)).1
    have a1 := abs_le.1 (key f hf)
    have a2 := abs_le.1 (key g hg)
    have k : (1 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := by exact_mod_cast rk_pos (mem_palette col f)
    have r1 : row Ξ' (rk (palette col) (col f)) = Ξ' - ((rk (palette col) (col f) : ℕ) + 1 / 2) := rfl
    have r2 : row Ξ' (rk (palette col) (col g)) = Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2) := rfl
    have r3 : rowOf col Ξ g = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := rfl
    rw [ef, r1] at a1
    rw [eg, r2, r3] at a2
    linarith [a1.2, a2.1]
  · exact hi 0 hl.1 hl.2

/-- **The leader on `(0, Ξ)` has a last view** if all followers are on their rows, but perhaps for a closest one of its colour, exactly
`1/4` below its row.  The leader takes the colour of `a` for its own. -/
theorem last_view_of (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ))
    (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f ∨ f = a ∧ (x f).2 = rowOf col Ξ f - 1 / 4)
    (hnear : ∀ g, g ≠ l → col g = col a → |(x a).1| ≤ |(x g).1|) : LastView col x l := by
  have x0 : (x l).1 = 0 := by rw [hx]
  have hb : Base n 0 := (base_odd ho).2 rfl
  have fol : ∀ {j}, Foll n (x j).1 → j ≠ l := fun {j} hf e' => hf 0 hb (by rw [e', x0]; unfold Near; norm_num)
  have offv : ∀ j, j ≠ l → off (palette col) Ξ (x j, if j = l then col a else col j) = (x j).2 - rowOf col Ξ j := fun j hj => by
    rw [ite_eq_right hj]; rfl
  have offa : ∀ j, j ≠ l → off (palette col) Ξ (x j, if j = l then col a else col j) ≠ 0 → j = a ∧ (x j).2 = rowOf col Ξ j - 1 / 4 :=
    fun j hj h0 => (hr j hj).elim (fun h => absurd (by rw [offv j hj, h, sub_self]) h0) id
  have ml : (x l, if l = l then col a else col l) ∈ Finset.univ.image fun j => (x j, if j = l then col a else col j) :=
    Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
  refine ⟨home_of ho hn hc hl x0, .inl ⟨fun h => h 0 hb hl.2, 0, _, Ξ, view_lead x l (mem_palette col a), ?_⟩⟩
  refine ⟨fun q hq hf => ?_, fun b hb' q hq hw => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj : j ≠ l := fol hf
    refine ⟨?_, fun h0 => ?_⟩
    · show |off (palette col) Ξ (x j, if j = l then col a else col j)| ≤ 1 / 4
      rw [offv j hj]
      rcases hr j hj with h | ⟨-, h⟩
      · rw [h, sub_self, abs_zero]; norm_num
      · rw [h, show rowOf col Ξ j - 1 / 4 - rowOf col Ξ j = -(1 / 4) by ring, abs_neg, abs_of_pos (by norm_num)]
    · obtain ⟨hja, hlo⟩ := offa j hj h0
      have cj : (if j = l then col a else col j) = col a := by rw [ite_eq_right hj, hja]
      refine ⟨fun q' hq' hf' h0' => ?_, ⟨0, _, ml, hl.2, ?_, hb, fun q' hq' hf' hcq => ?_, .inl ⟨?_, own_zero _⟩⟩, fun b hb' q' hq' hw => ?_⟩
      · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
        have hj' : j' ≠ l := fol hf'
        show (if j' = l then col a else col j') = (if j = l then col a else col j)
        rw [cj, ite_eq_right hj', (offa j' hj' h0').1]
      · show (if l = l then col a else col l) = (if j = l then col a else col j)
        rw [cj, ite_eq_left rfl]
      · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
        have hj' : j' ≠ l := fol hf'
        have hcq : (if j' = l then col a else col j') = (if j = l then col a else col j) := hcq
        rw [cj, ite_eq_right hj'] at hcq
        show |(x j).1 - 0| ≤ |(x j').1 - 0|
        rw [sub_zero, sub_zero, hja]
        exact hnear j' hj' hcq
      · show off (palette col) Ξ (x j, if j = l then col a else col j) < 0
        rw [offv j hj, hlo]; linarith
      · obtain rfl := (base_odd ho).1 hb'
        obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
        have e' : j' = l := lead_one hn hc ⟨hb, hw⟩ hl
        have cl : (if j' = l then col a else col j') = col a := ite_eq_left e'
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exfalso
          have h : 0 < off (palette col) Ξ (x j, if j = l then col a else col j) := h
          rw [offv j hj, hlo] at h
          linarith
        · have h : (if j' = l then col a else col j') < (if j = l then col a else col j) := h
          rw [cl, cj] at h
          exact absurd h (lt_irrefl _)
        · have h : (if j = l then col a else col j) < (if j' = l then col a else col j') := h
          rw [cl, cj] at h
          exact absurd h (lt_irrefl _)
  · obtain rfl := (base_odd ho).1 hb'
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq
    have e' : j' = l := lead_one hn hc ⟨hb, hw⟩ hl
    refine .inr (.inl ?_)
    show x j' = (0, Ξ)
    rw [e']; exact hx

/-! ## Quiet events -/

/-- **One literal event, no complete break, and no new target by a last view**: what `SevenHeightFinal.Quiet` asks of each event of a run. -/
def Hush (col : Fin n → Fin m) (q : ℝ) (l : Fin n) (p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop :=
  SevenLossRun.Step col q l p p' ∧ ∀ i, p'.2 i ≠ p.2 i → ¬ LastView col p.1 i

theorem hush_move (h : SevenLossRun.Step col q l (x, y) (x', y)) : Hush col q l (x, y) (x', y) := ⟨h, fun _ h => absurd rfl h⟩

theorem hush_look (h : SevenLossRun.Step col q l (x, y) (x', y')) (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0) : Hush col q l (x, y) (x', y') :=
  ⟨h, fun _ _ => off_axis hl h0⟩

theorem unbroken_hush (ho : Odd n) {p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)} (h : Relation.ReflTransGen (Hush col q l) p p') :
    Relation.ReflTransGen (Unbroken col q) p p' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.1.unbroken ho)

/-- The signal points are beside the middle column. -/
theorem sig_beside (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hf : f ≠ l) (Ξ : ℝ) : (signalFor col x 0 Ξ f).1 ≠ 0 := by
  have hin := (inner_ne ho hn hc hl).2 hf
  exact (SevenRow.sig_circle ho (onCol_of hn hc hin) (foll_of hin) (rk_pos (mem_palette col f)) (rk_le _ _) Ξ).2.2

/-- **One round of the service**, as `SevenLossRun.Held.round`, with quiet events. -/
theorem hush_round {z : ℝ × ℝ} {u : Fin n → ℝ} (h : Held col e l a Ξ z u x y g) (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hmix : ∀ f, f ≠ l → ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ rk (palette col) (col f))
    (todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f) (q : ℝ) :
    ∃ x' y' g', Relation.ReflTransGen (Hush col q l) (x, y) (x', y') ∧ Held col e l a Ξ z u x' y' g' ∧
      (left col l Ξ x').card < (left col l Ξ x).card := by
  have two : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f' := by
    obtain ⟨g', h1, -, h2⟩ := hmix a hal
    exact ⟨g', a, h1, hal, fun e' => h2 (by rw [e'])⟩
  obtain ⟨n0, hN, hT, hS, hO⟩ := h.start ho hn htw two
  have hc := h.cells
  have hl := h.wide
  have hla : l ≠ a := hal.symm
  have b0 : (x l).1 ≠ 0 := by rw [h.lead]; exact sig_beside ho hn hc hl h.ne Ξ
  -- home
  obtain ⟨Q, s, hQ, hs⟩ := look_ex hn hc l col
  have es := goes_home ho hT hc hl hN h.ne h.lead h.done hS todo (dest_unit (.inl rfl) hT hO hQ hs)
  let y₁ := Function.update y l (0, Ξ)
  let x₁ := Function.update x l (0, Ξ)
  have E1 : Act col q (x, y) (x, y₁) := by
    have := look_full (q := q) (h.rest l hla) hQ hs
    rwa [es] at this
  have E2 : Act col q (x, y₁) (x₁, y₁) := move_full x y₁ l (Function.update_self ..)
  have x1l : x₁ l = (0, Ξ) := Function.update_self ..
  have y1l : y₁ l = (0, Ξ) := Function.update_self ..
  have x1 : ∀ j, j ≠ l → x₁ j = x j := fun j hj => Function.update_of_ne hj ..
  have hc1 : Cells x₁ e := cells_move hn hc (.inr ⟨hl, by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num⟩)
  have n1 : |(x₁ l).1| < 1 / 3 := by rw [x1l]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have hl1 : Leads x₁ 0 l := leads_of ho (by linarith)
  have hN1 : Near (x₁ l).1 0 := by unfold Near; rw [sub_zero]; exact n1
  have hT1 : Team x₁ col e := team_near hn ho hc1 hT.two htw hl1 hN1
  have good1 : ∀ f, f ≠ l → (x₁ f).2 = Ξ ∨ (x₁ f).2 = rowOf col Ξ f := fun f hf => by rw [x1 f hf]; exact h.good f hf
  obtain ⟨hS1, hO1⟩ := serve_order (g := a) ho hT1 hc1 hl1 hN1 hal le_rfl zero_le_one
    (by rw [x1l]; unfold onWay; exact Prod.ext (by simp) (by simp)) good1 (fun h => absurd h (lt_irrefl _)) two
  have todo1 : ∃ f, f ≠ l ∧ (x₁ f).2 ≠ rowOf col Ξ f := by
    obtain ⟨f, h1, h2⟩ := todo
    exact ⟨f, h1, by rw [x1 f h1]; exact h2⟩
  -- out
  obtain ⟨Q', s', hQ', hs'⟩ := look_ex hn hc1 l col
  obtain ⟨f, hf, et, hoff, hnear⟩ := goes_out ho hT1 hc1 hl1 x1l hS1 todo1 (dest_unit (.inl rfl) hT1 hO1 hQ' hs')
  have p0 := sig_beside (col := col) ho hn hc1 hl1 hf Ξ
  set p := signalFor col x₁ 0 Ξ f with hp
  have pn : |p.1| < 1 / 3 := SevenLossRun.sig_near ho hn hc1 hl1 hf (rk_pos (mem_palette col f)) (rk_le _ _) Ξ
  have hfa : f ≠ a := by rintro rfl; exact hoff (by rw [x1 f hf]; exact h.onRow)
  let y₂ := Function.update y₁ l p
  let x₂ := Function.update x₁ l p
  have E3 : Act col q (x₁, y₁) (x₁, y₂) := by
    have := look_full (q := q) (y := y₁) (y1l.trans x1l.symm) hQ' hs'
    rwa [et] at this
  have E4 : Act col q (x₁, y₂) (x₂, y₂) := move_full x₁ y₂ l (Function.update_self ..)
  have x2l : x₂ l = p := Function.update_self ..
  have x2 : ∀ j, j ≠ l → x₂ j = x j := fun j hj => (Function.update_of_ne hj ..).trans (x1 j hj)
  have hc2 : Cells x₂ e := cells_move hn hc1 (.inr ⟨hl1, by linarith⟩)
  have hl2 : Leads x₂ 0 l := leads_of ho (by rw [x2l]; linarith)
  rw [x1 f hf] at hoff
  have fΞ : (x f).2 = Ξ := (h.good f hf).resolve_right hoff
  have k0 : (0 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := Nat.cast_nonneg _
  -- the follower obeys
  obtain ⟨Q₂, hQ₂⟩ := sight_ex x₂ col f (x₂ f).2
  have ob := obeys_any (σ := 1) (Ξ := Ξ) (k := rk (palette col) (col f)) ho hn hc2 hl2 hf ⟨rk_pos (mem_palette col f), rk_le _ _⟩
    (by rw [x2l, hp]; unfold signalFor; rw [x1 f hf, x2 f hf]) (by rw [x2 f hf, fΞ]; unfold row; constructor <;> linarith)
    (fun j hj _ => by
      rw [x2 j hj, x2 f hf]
      by_cases hr : (x j).2 = rowOf col Ξ j
      · exact .inl hr
      · refine .inr ⟨(h.good j hj).resolve_right hr, not_lt.2 ?_⟩
        have := hnear j hj (by rw [x1 j hj]; exact hr)
        rwa [x1 j hj, x1 f hf] at this) (hmix f hf) hQ₂
  let r : ℝ × ℝ := ((x f).1, rowOf col Ξ f)
  let y₃ := Function.update y₂ f r
  let x₃ := Function.update x₂ f r
  have y2 : ∀ j, j ≠ l → y₂ j = y j := fun j hj => (Function.update_of_ne hj ..).trans (Function.update_of_ne hj ..)
  have E5 : Act col q (x₂, y₂) (x₂, y₃) := by
    have := look_full (q := q) (y := y₂) (by rw [y2 f hf, x2 f hf]; exact h.rest f hfa) hQ₂ ob
    have er : (((x₂ f).1, row Ξ (rk (palette col) (col f)) - (x₂ f).2 + (x₂ f).2) : ℝ × ℝ) = r := by
      rw [sub_add_cancel, x2 f hf]; rfl
    rwa [er] at this
  have E6 : Act col q (x₂, y₃) (x₃, y₃) := move_full x₂ y₃ f (Function.update_self ..)
  have x3f : x₃ f = r := Function.update_self ..
  have x3l : x₃ l = p := (Function.update_of_ne hf.symm ..).trans x2l
  have x3 : ∀ j, j ≠ l → j ≠ f → x₃ j = x j := fun j h1 h2 => (Function.update_of_ne h2 ..).trans (x2 j h1)
  have x31 : ∀ j, j ≠ l → (x₃ j).1 = (x j).1 := fun j hj => by
    by_cases hjf : j = f
    · rw [hjf, x3f]
    · rw [x3 j hj hjf]
  have n2 : |(x₂ l).1| < 1 / 3 := by rw [x2l]; exact pn
  have n3 : |(x₃ l).1| < 1 / 3 := by rw [x3l]; exact pn
  refine ⟨x₃, y₃, f, ?_, ⟨cells_move hn hc2 (.inl (by rw [x2 f hf])), leads_of ho (by linarith), hf, ?_, by rw [x3f], fun j hj hlt => ?_, fun j hj => ?_,
    fun j hj => ?_, ?_, ?_, fun j hj => by rw [x31 j hj]; exact h.abs j hj⟩, Finset.card_lt_card ?_⟩
  · have S1 : Hush col q l (x, y) (x, y₁) := hush_look ⟨E1, by show |(x l).1| < _; linarith, by show |(x l).1| < _; linarith⟩ hl b0
    have S2 : Hush col q l (x, y₁) (x₁, y₁) := hush_move ⟨E2, by show |(x l).1| < _; linarith, by show |(x₁ l).1| < _; linarith⟩
    have S3 : Hush col q l (x₁, y₁) (x₁, y₂) := by
      refine ⟨⟨E3, by show |(x₁ l).1| < _; linarith, by show |(x₁ l).1| < _; linarith⟩, fun i hi => ?_⟩
      have hil : i = l := by_contra fun h => hi (Function.update_of_ne h ..)
      rw [hil]
      have e1 : (x₁ f).2 = Ξ := by rw [x1 f hf]; exact fΞ
      have e2 : (x₁ a).2 = rowOf col Ξ a := by rw [x1 a hal]; exact h.onRow
      exact not_last ho hn hc1 hl1 hf hal e1 e2
    have S4 : Hush col q l (x₁, y₂) (x₂, y₂) := hush_move ⟨E4, by show |(x₁ l).1| < _; linarith, by show |(x₂ l).1| < _; linarith⟩
    have S5 : Hush col q l (x₂, y₂) (x₂, y₃) :=
      hush_look ⟨E5, by show |(x₂ l).1| < _; linarith, by show |(x₂ l).1| < _; linarith⟩ hl2 (by rw [x2l]; exact p0)
    have S6 : Hush col q l (x₂, y₃) (x₃, y₃) := hush_move ⟨E6, by show |(x₂ l).1| < _; linarith, by show |(x₃ l).1| < _; linarith⟩
    exact (((((Relation.ReflTransGen.single S1).tail S2).tail S3).tail S4).tail S5).tail S6
  · rw [x3l, hp]; unfold signalFor; rw [x1 f hf, x3f]
  · have hjf : j ≠ f := by rintro rfl; exact lt_irrefl _ hlt
    rw [x31 j hj, x31 f hf] at hlt
    rw [x3 j hj hjf]
    by_contra hr
    have := hnear j hj (by rw [x1 j hj]; exact hr)
    rw [x1 j hj, x1 f hf] at this
    exact absurd hlt (not_lt.2 this)
  · by_cases hjf : j = f
    · rw [hjf, x3f]; exact .inr rfl
    · rw [x3 j hj hjf]; exact h.good j hj
  · by_cases hjf : j = f
    · rw [hjf, x3f]; exact Function.update_self ..
    · have e1 : y₃ j = y₂ j := Function.update_of_ne hjf ..
      rw [e1]
      by_cases hjl : j = l
      · rw [hjl, x3l]; exact Function.update_self ..
      · rw [y2 j hjl, x3 j hjl hjf]; exact h.rest j hj
  · have e1 : y₃ a = y₂ a := Function.update_of_ne hfa.symm ..
    rw [e1, y2 a hal]; exact h.old
  · rw [x3 a hal hfa.symm]; exact h.onRow
  · refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun e' => ?_⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩
      by_cases hjf : j = f
      · rw [hjf]; exact hoff
      · rwa [x3 j h1 hjf] at h2
    · have : f ∈ left col l Ξ x₃ := by rw [e']; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, hoff⟩
      exact (Finset.mem_filter.1 this).2.2 (by rw [x3f])

/-- **The whole service** with quiet events: at the end the leader rests on `(0, Ξ)` and all followers are on their rows, `a` with its old
target. -/
theorem hush_serves {z : ℝ × ℝ} {u : Fin n → ℝ} (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hmix : ∀ f, f ≠ l → ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ rk (palette col) (col f))
    (q : ℝ) : ∀ (N : ℕ) (x y : Fin n → ℝ × ℝ) (g : Fin n), Held col e l a Ξ z u x y g → (left col l Ξ x).card ≤ N →
    ∃ x' y', Relation.ReflTransGen (Hush col q l) (x, y) (x', y') ∧ Cells x' e ∧ x' l = (0, Ξ) ∧
      (∀ f, f ≠ l → x' f = (u f, rowOf col Ξ f)) ∧ y' a = z ∧ ∀ f, f ≠ a → y' f = x' f := by
  intro N
  induction N with
  | zero =>
    intro x y g h hN
    by_cases todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f
    · obtain ⟨x', y', g', -, -, h3⟩ := hush_round h ho hn hal htw hmix todo q
      exact absurd (h3.trans_le hN) (Nat.not_lt_zero _)
    have two : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f' := by
      obtain ⟨g', h1, -, h2⟩ := hmix a hal
      exact ⟨g', a, h1, hal, fun e' => h2 (by rw [e'])⟩
    obtain ⟨n0, hN, hT, hS, hO⟩ := h.start ho hn htw two
    have hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f := fun f hf => by
      by_contra hne; exact todo ⟨f, hf, hne⟩
    obtain ⟨Q, s, hQ, hs⟩ := look_ex hn h.cells l col
    have es := goes_last (.inl rfl) ho hT h.cells h.wide hN h.ne h.lead hr hO hQ hs
    have hla : l ≠ a := hal.symm
    have E1 : Act col q (x, y) (x, Function.update y l (0, Ξ)) := by
      have := look_full (q := q) (h.rest l hla) hQ hs
      rw [es] at this
      have e2 : (((0 : ℝ), Ξ - (x l).2 + (x l).2) : ℝ × ℝ) = (0, Ξ) := by rw [sub_add_cancel]
      rwa [e2] at this
    have E2 := move_full (col := col) (q := q) x (Function.update y l (0, Ξ)) l (Function.update_self ..)
    have x1 : ∀ j, j ≠ l → Function.update x l (0, Ξ) j = x j := fun j hj => Function.update_of_ne hj ..
    have T1 : Hush col q l (x, y) (x, Function.update y l (0, Ξ)) :=
      hush_look ⟨E1, by show |(x l).1| < _; linarith, by show |(x l).1| < _; linarith⟩ h.wide
        (by rw [h.lead]; exact sig_beside ho hn h.cells h.wide h.ne Ξ)
    have T2 : Hush col q l (x, Function.update y l (0, Ξ)) (Function.update x l (0, Ξ), Function.update y l (0, Ξ)) :=
      hush_move ⟨E2, by show |(x l).1| < _; linarith, by
        show |(Function.update x l (0, Ξ) l).1| < _
        rw [Function.update_self]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num⟩
    refine ⟨Function.update x l (0, Ξ), _, (Relation.ReflTransGen.single T1).tail T2,
      cells_move hn h.cells (.inr ⟨h.wide, by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num⟩),
      Function.update_self .., fun f hf => ?_, ?_, fun f hf => ?_⟩
    · rw [x1 f hf]; exact Prod.ext (h.abs f hf) (hr f hf)
    · rw [Function.update_of_ne hal]; exact h.old
    · by_cases hfl : f = l
      · rw [hfl, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hfl, Function.update_of_ne hfl]; exact h.rest f hf
  | succ N ih =>
    intro x y g h hN
    by_cases todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f
    · obtain ⟨x', y', g', h1, h2, h3⟩ := hush_round h ho hn hal htw hmix todo q
      obtain ⟨x'', y'', h4, h5⟩ := ih x' y' g' h2 (by omega)
      exact ⟨x'', y'', h1.trans h4, h5⟩
    · refine ih x y g h (le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f _ hf => todo ⟨f, hf⟩)) (Nat.zero_le N))

/-! ## The call for the wrong rank -/

variable {u : Fin n → ℝ} {Z : ℝ} {L L' A A' : ℝ × ℝ} {T : Finset (Fin n)}

theorem hush_pos (ho : Odd n) {p p' : Fin n → ℝ × ℝ} (h : Act col q (SevenLossRun.pos u l a Z L A T, p) (SevenLossRun.pos u l a Z L' A' T, p')) (h1 : |L.1| < 2 / 5)
    (h2 : |L'.1| < 2 / 5) (h0 : L.1 ≠ 0) : Relation.ReflTransGen (Hush col q l) (SevenLossRun.pos u l a Z L A T, p) (SevenLossRun.pos u l a Z L' A' T, p') :=
  .single (hush_look ⟨h, by show |(SevenLossRun.pos u l a Z L A T l).1| < _; rw [pos_l]; exact h1, by show |(SevenLossRun.pos u l a Z L' A' T l).1| < _; rw [pos_l]; exact h2⟩
    (leads_of ho (by rw [pos_l]; linarith)) (by rw [pos_l]; exact h0))

/-- Any set of followers ends its old moves to `Z`. -/
theorem hush_all (hL : |L.1| < 2 / 5) (T S : Finset (Fin n)) :
    Relation.ReflTransGen (Hush col q l) (SevenLossRun.pos u l a Z L A T, SevenLossRun.pos u l a Z L' A' Finset.univ)
      (SevenLossRun.pos u l a Z L A (T ∪ S), SevenLossRun.pos u l a Z L' A' Finset.univ) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert i S _ ih =>
    rw [Finset.union_insert]
    by_cases h : i = l ∨ i = a
    · rw [pos_skip h]; exact ih
    · have h1 := fun k => h (.inl k)
      have h2 := fun k => h (.inr k)
      refine ih.tail (hush_move ?_)
      have := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z L A (T ∪ S)) (SevenLossRun.pos u l a Z L' A' Finset.univ) i (pos_in h1 h2 (Finset.mem_univ i))
      rw [upd_o h1 h2] at this
      exact ⟨this, by show |(SevenLossRun.pos u l a Z L A _ l).1| < _; rw [pos_l]; exact hL, by show |(SevenLossRun.pos u l a Z L A _ l).1| < _; rw [pos_l]; exact hL⟩

/-- **From the row after rule W to the first signal under `Z`**, as `SevenLossRun.call_phase`, with quiet events: the leader is never on the
middle column. -/
theorem hush_call (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l) {s d₁ d d₁' d' : ℝ} {r : ℕ} (hs : s = 1 ∨ s = -1) (a0 : 0 < d₁') (a1 : d₁' < d₁)
    (a2 : d₁ < 1 / 3) (b0 : 0 < d) (b1 : d < d') (b2 : d' < 1 / 3) (hZ : Z = d - d') (hZ1 : -(1 / 10) ≤ Z)
    (hsig : sig n (palette col).card 0 0 (u a) r = (s * d₁', 0 - d')) (hkr : rk (palette col) (col a) < r) (hr : r ≤ (palette col).card)
    (hc : Cells (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) e) (hnear : ∀ g, g ≠ l → g ≠ a → |u a| ≤ |u g|)
    (hot : ∃ g, g ≠ l ∧ g ≠ a ∧ rk (palette col) (col g) ≠ r) {f f' g g' : Fin n} (hf : f ≠ l ∧ f ≠ a) (hf' : f' ≠ l ∧ f' ≠ a)
    (hg : g ≠ l ∧ g ≠ a) (hg' : g' ≠ l ∧ g' ≠ a) (hff : f ≠ f') (hgg : g ≠ g') (hgf : (g ≠ f ∧ g ≠ f') ∧ g' ≠ f ∧ g' ≠ f')
    (hq : 0 ≤ q ∧ q ≤ d' ∧ q ≤ d₁ - d₁' ∧ q ≤ 1) :
    Relation.ReflTransGen (Hush col q l) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁, -d') (u a, rowOf col Z a) Finset.univ, SevenLossRun.pos u l a Z (s * d₁, -d') (u a, rowOf col Z a - 1 / 4) Finset.univ) := by
  obtain ⟨q0, q1, q2, q3⟩ := hq
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sabs : ∀ z : ℝ, 0 ≤ z → |s * z| = z := fun z hz => by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg hz]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hz]
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have w1 : |s * d₁'| < 2 / 5 := by rw [sabs _ a0.le]; linarith
  have w2 : |s * d₁| < 2 / 5 := by rw [sabs _ (by linarith)]; linarith
  have w0 : s * d₁' ≠ 0 := mul_ne_zero s0 a0.ne'
  have hl : Leads (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; linarith)
  have hcc : ∀ (L A : ℝ × ℝ) (T : Finset (Fin n)), |L.1| ≤ 1 / 2 → A.1 = u a → Cells (SevenLossRun.pos u l a Z L A T) e := fun L A T h1 h2 =>
    cells_pos hn hal hc hl h1 h2 T
  have hK : (1 : ℝ) ≤ (rk (palette col) (col a) : ℕ) := by exact_mod_cast rk_pos (mem_palette col a)
  have hkr' : ((rk (palette col) (col a) : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hkr
  have eR : rowOf col Z a = Z - ((rk (palette col) (col a) : ℕ) + 1 / 2) := rfl
  have card0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  set R := rowOf col Z a with hRdef
  -- 1, 2: the leader goes down
  have E1 : Act col q (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) := by
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) col l (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅ l).2
    have lev : ∀ j, j ≠ l → (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅ j).2 = (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅ l).2 := fun j hj => by
      rw [pos_l]
      by_cases hja : j = a
      · rw [hja, pos_a hal]
      · rw [pos_out hj hja (Finset.notMem_empty _)]
    have h := goes_down (σ := 1) ho hn hc hl (by rw [pos_l]; exact w1) (by rw [pos_l]; exact w0) hf.1 hf'.1 hff lev hQ
    have := Act.look (q := q) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ) l (s * d₁', -d') Q _
      (by rw [pos_l, pos_l]) hQ h (by
        rw [pos_l]
        have := toward_down (p := (s * d₁', (0 : ℝ))) (D := 0 - 2 * ((palette col).card : ℝ) - 2) (w := -d') (by linarith) (by linarith) (by linarith) q0
          (by linarith)
        rwa [show ((s * d₁', (0 : ℝ)).1, (s * d₁', (0 : ℝ)).2 + -d') = (s * d₁', -d') from by rw [zero_add]] at this)
    rwa [upd_l] at this
  have E2 := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) l pos_l
  rw [upd_l] at E2
  -- 3, 4: the wrong call
  have E3 : Act col q (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) := by
    have hc2 := hcc (s * d₁', -d') (u a, 0) ∅ (by show |s * d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) col a (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅ a).2
    have h := obeys_any (σ := 1) (Ξ := 0) (k := r) ho hn hc2 hl2 hal ⟨by omega, hr⟩ (by rw [pos_l, pos_a hal, hsig, zero_sub])
      (by rw [pos_a hal]; unfold row; constructor <;> linarith)
      (fun j hj hja => .inr (by
        rw [pos_out hj hja (Finset.notMem_empty _), pos_a hal]
        exact ⟨rfl, not_lt.2 (hnear j hj hja)⟩)) hot hQ
    have := Act.look (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) a (u a, R - 1 / 4) Q _
      (by rw [pos_a hal, pos_a hal]) hQ h (by
        rw [pos_a hal]
        have := toward_down (p := (u a, (0 : ℝ))) (D := row 0 r - 0) (w := R - 1 / 4) (by unfold row; linarith) (by unfold row; linarith)
          (by linarith) q0 (by linarith)
        rwa [show ((u a, (0 : ℝ)).1, (u a, (0 : ℝ)).2 + (R - 1 / 4)) = (u a, R - 1 / 4) from by rw [zero_add]] at this)
    rwa [upd_a hal] at this
  have E4 : Act col q (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) := by
    have hD : R - 1 / 4 < 0 := by linarith
    have := Act.move (col := col) (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) a
      (R / (R - 1 / 4)) (div_nonneg_of_nonpos (by linarith) hD.le) ((div_le_one_of_neg hD).2 (by linarith))
    have e1 : partWay (u a, (0 : ℝ)) (u a, R - 1 / 4) (R / (R - 1 / 4)) = (u a, R) := by
      have := div_mul_cancel₀ R hD.ne
      unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination this
    rwa [pos_a hal, pos_a hal, e1, upd_a hal] at this
  -- 5: two old moves end; 6: the leader breaks outwards
  have M1 := hush_all (col := col) (q := q) (u := u) (l := l) (a := a) (Z := Z) (L := (s * d₁', -d')) (A := (u a, R)) (L' := (s * d₁', -d'))
    (A' := (u a, R - 1 / 4)) w1 ∅ {f, f'}
  rw [Finset.empty_union] at M1
  have E6 : Act col q (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}, SevenLossRun.pos u l a Z (s * d₁, -d') (u a, R - 1 / 4) Finset.univ) := by
    have hc2 := hcc (s * d₁', -d') (u a, R) {f, f'} (by show |s * d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) col l (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'} l).2
    have n1 : g ∉ ({f, f'} : Finset (Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hgf.1.1 hgf.1.2
    have n2 : g' ∉ ({f, f'} : Finset (Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hgf.2.1 hgf.2.2
    have m1 : f ∈ ({f, f'} : Finset (Fin n)) := Finset.mem_insert_self _ _
    have m2 : f' ∈ ({f, f'} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have l0 : (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'} l).1 ≠ 0 := by rw [pos_l]; exact w0
    have h := goes_wide (σ := 1) ho hn hc2 hl2 (by rw [pos_l]; exact w1) l0 hal
      (by rw [pos_l, pos_a hal]; show R + 3 / 4 < -d'; linarith)
      (by
        rintro ⟨H, h1, -⟩
        have e1 := h1 f ((inner_ne ho hn hc2 hl2).2 hf.1)
        have e2 := h1 g ((inner_ne ho hn hc2 hl2).2 hg.1)
        rw [pos_in hf.1 hf.2 m1] at e1
        rw [pos_out hg.1 hg.2 n1] at e2
        have e1 : Z = H := e1
        have e2 : (0 : ℝ) = H := e2
        linarith)
      (fun S hV => split_unsound ho hn hc2 hl2 l0 hf.1 hf'.1 hff hg.1 hg'.1 hgg (H := Z) (H' := 0) (by rw [pos_in hf.1 hf.2 m1])
        (by rw [pos_in hf'.1 hf'.2 m2]) (by rw [pos_out hg.1 hg.2 n1]) (by rw [pos_out hg'.1 hg'.2 n2])
        (by rw [pos_l]; show -d' ≤ Z; linarith) (by rw [pos_l]; show -d' ≤ 0; linarith) (by linarith) hV) hQ
    have sg : Real.sign (s * d₁') = s := by
      rcases hs with rfl | rfl
      · rw [one_mul]; exact Real.sign_of_pos a0
      · exact Real.sign_of_neg (by linarith)
    rw [pos_l] at hQ h
    have den : 0 < 1 / 2 - d₁' := by linarith
    have := Act.look (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) l (s * d₁, -d') Q _
      (by rw [pos_l, pos_l]) (by rw [pos_l]; exact hQ) (by rw [pos_l]; exact h) (by
        rw [pos_l]
        refine ⟨(d₁ - d₁') / (1 / 2 - d₁'), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
        · have := div_mul_cancel₀ (d₁ - d₁') den.ne'
          show _ = partWay (s * d₁', -d') (Real.sign (s * d₁') / 2, 0 + -d') _
          rw [sg]; unfold partWay
          refine Prod.ext ?_ (by simp)
          simp only
          linear_combination (-s) * this
        · unfold Six.Service.sqDist; simp only
          have : (s * d₁' - s * d₁) ^ 2 = (d₁ - d₁') ^ 2 := by linear_combination (d₁ - d₁') ^ 2 * s2
          nlinarith)
    rwa [upd_l] at this
  -- 7: the other old moves end; 8: the leader comes to the signal point
  have M2 := hush_all (col := col) (q := q) (u := u) (l := l) (a := a) (Z := Z) (L := (s * d₁', -d')) (A := (u a, R)) (L' := (s * d₁, -d'))
    (A' := (u a, R - 1 / 4)) w1 {f, f'} Finset.univ
  rw [Finset.union_eq_right.2 (Finset.subset_univ _)] at M2
  have E8 := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) Finset.univ) (SevenLossRun.pos u l a Z (s * d₁, -d') (u a, R - 1 / 4) Finset.univ) l pos_l
  rw [upd_l] at E8
  exact (hush_pos ho E1 w1 w1 w0).trans ((hush_pos ho E2 w1 w1 w0).trans ((hush_pos ho E3 w1 w1 w0).trans ((hush_pos ho E4 w1 w1 w0).trans
    (M1.trans ((hush_pos ho E6 w1 w1 w0).trans (M2.trans (hush_pos ho E8 w1 w2 w0)))))))

/-- **A last view of the resting leader on `(0, Z)` that `Fit` leaves out.** -/
structure Unfit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Z : ℝ) (l : Fin n) : Prop where
  wide : Leads x 0 l
  lead : x l = (0, Z)
  rest : y l = x l
  view : LastView col x l
  unfit : ¬ Fit col x y Z l

/-- A nearest follower of another colour with a target exactly `1/4` below its row does not fit, on its row or there. -/
theorem unfit_of (ha : a ≠ l) (h1 : |(x a).1| = 1) (hcol : col a ≠ col l) (hy : (y a).2 = rowOf col Ξ a - 1 / 4)
    (hx : (x a).2 = rowOf col Ξ a ∨ (x a).2 = rowOf col Ξ a - 1 / 4) : ¬ Fit col x y Ξ l := by
  have move : (x a).2 = rowOf col Ξ a → y a ≠ x a := fun h h' => by rw [h', h] at hy; linarith
  rintro (h | h | h)
  · obtain ⟨h2, h3⟩ := h a ha h1
    rcases hx with hx | hx
    · exact move hx h2
    · exact hcol (h3 hx)
  · rcases h a ha h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact move h2 h3
    · exact hcol h2
  · rcases h a ha h1 with ⟨h2, h3⟩ | ⟨-, -, h2⟩
    · exact move h2 h3
    · rw [hy] at h2; exact lt_irrefl _ h2

end grid

/-! ## Seven robots -/

/-- The end of the service of `SevenLossRun.reach_service`, reached by quiet events. -/
theorem reach_old {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    ∃ x' y', Relation.ReflTransGen (Hush hue q 3) (begun, olds) (x', y') ∧ Cells x' (Equiv.refl _) ∧ x' 3 = (0, low) ∧
      (∀ f, f ≠ 3 → x' f = (seat f, rowOf hue low f)) ∧ y' 4 = (seat 4, rowOf hue low 4 - 1 / 4) ∧ ∀ f, f ≠ 4 → y' f = x' f := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := numbers
  have ho : Odd 7 := by decide
  have hn : 5 ≤ 7 := by norm_num
  have pK : (palette hue).card = 3 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  have hP := hush_call (u := seat) (l := 3) (a := 4) (Z := low) (col := hue) (e := Equiv.refl _) (q := q) (r := 3)
    (f := 0) (f' := 1) (g := 2) (g' := 5) ho hn (by decide) (.inl rfl) n1 (by linarith) n3 n4 n5 n6 rfl n7
    (by rw [sig_one]; norm_num) (by rw [r4]; norm_num) (by rw [pK]) begun_cells
    (fun g h _ => by rw [seat_four, abs_one]; exact seat_far g h) ⟨6, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨hq.1, by linarith, by linarith, by linarith⟩
  have w2 : |1 * (Real.cos (2 * tau) / 3)| ≤ 1 / 2 := by rw [one_mul, abs_of_pos (by linarith)]; linarith
  have hl : Leads begun 0 3 := leads_of ho (by
    show |(SevenLossRun.pos seat 3 4 low (1 * (Real.cos (3 * tau) / 3), 0) (seat 4, 0) ∅ 3).1| ≤ _
    rw [pos_l]; show |1 * (Real.cos (3 * tau) / 3)| ≤ _
    rw [one_mul, abs_of_pos n1]; linarith)
  set x₀ : Fin 7 → ℝ × ℝ := SevenLossRun.pos seat 3 4 low (1 * (Real.cos (2 * tau) / 3), -(Real.sin (3 * tau) / 3)) (seat 4, rowOf hue low 4) Finset.univ with hx₀
  have xl : x₀ 3 = (1 * (Real.cos (2 * tau) / 3), -(Real.sin (3 * tau) / 3)) := pos_l
  have xa : x₀ 4 = (seat 4, rowOf hue low 4) := pos_a (by decide)
  have xo : ∀ j, j ≠ 3 → j ≠ 4 → x₀ j = (seat j, low) := fun j h1 h2 => pos_in h1 h2 (Finset.mem_univ _)
  have xu : ∀ j, j ≠ 3 → (x₀ j).1 = seat j := fun j h1 => by
    by_cases h2 : j = 4
    · rw [h2, xa]
    · rw [xo j h1 h2]
  have hH : Held hue (Equiv.refl _) 3 4 low (seat 4, rowOf hue low 4 - 1 / 4) seat x₀
      (SevenLossRun.pos seat 3 4 low (1 * (Real.cos (2 * tau) / 3), -(Real.sin (3 * tau) / 3)) (seat 4, rowOf hue low 4 - 1 / 4) Finset.univ) 4 := by
    refine ⟨cells_pos (L' := (1 * (Real.cos (2 * tau) / 3), -(Real.sin (3 * tau) / 3))) (A' := (seat 4, rowOf hue low 4)) hn (by decide) begun_cells hl
      w2 rfl Finset.univ, leads_of ho (by rw [xl]; exact w2), by decide, ?_, by rw [xa], fun j hj hlt => ?_, fun j hj => ?_,
      fun j hj => ?_, pos_a (by decide), by rw [xa], xu⟩
    · unfold signalFor
      rw [xl, xa, r4, sig_one]
      refine Prod.ext (by norm_num) ?_
      show -(Real.sin (3 * tau) / 3) = low - Real.sin (((2 : ℕ) : ℝ) * tau) / 3
      unfold low; push_cast; ring
    · by_cases hja : j = 4
      · rw [hja, xa]
      · rw [xu j hj, xu 4 (by decide), seat_four, abs_one] at hlt
        exact absurd hlt (not_lt.2 (seat_far j hj))
    · by_cases hja : j = 4
      · rw [hja, xa]; exact .inr rfl
      · rw [xo j hj hja]; exact .inl rfl
    · by_cases hjl : j = 3
      · rw [hjl, xl]; exact pos_l
      · rw [xo j hjl hj]; exact pos_in hjl hj (Finset.mem_univ _)
  obtain ⟨x', y', h1, h2⟩ := hush_serves ho hn (by decide) (by decide) (by decide) q _ _ _ _ hH le_rfl
  exact ⟨x', y', hP.trans h1, h2⟩

/-- **Both cases that `Fit` leaves out are reached at a last view of the resting leader**: seven robots, three colours, from the state
`begun`, `olds`, which has the form of `Dropped` (`SevenLossRun.begun_drop`), by literal events with no complete break and no new target
by a last view.  On the way the follower in column `3` is called: its target falls by at least `3/2`.
(B) All followers are on their rows, and the one in column `1`, of another colour than the leader's, has an old target `1/4` below.
(A) One more event, and it rests exactly `1/4` below its row, all others on their rows.
From (B) other events lead to a target `2` below its right row for the follower in column `3`, again with no complete break. -/
theorem seven_cases {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    (SevenRowRest.Drop begun olds 0 ∧ olds 3 = begun 3 ∧ |(begun 3).1| < 2 / 5) ∧ hue 4 ≠ hue 3 ∧ seat 4 = 1 ∧ seat 6 = 3 ∧
    ∃ x y x', Relation.ReflTransGen (Hush hue q 3) (begun, olds) (x, y) ∧ (y 6).2 ≤ (olds 6).2 - 3 / 2 ∧
      (Unfit hue x y low 3 ∧ (∀ f, f ≠ 3 → x f = (seat f, rowOf hue low f)) ∧ y 4 = (seat 4, rowOf hue low 4 - 1 / 4)) ∧
      (Hush hue q 3 (x, y) (x', y) ∧ Unfit hue x' y low 3 ∧ y = x' ∧ x' 4 = (seat 4, rowOf hue low 4 - 1 / 4) ∧ ∀ f, f ≠ 4 → x' f = x f) ∧
      ∃ x'' y'', Relation.ReflTransGen (Unbroken hue q) (x, y) (x'', y'') ∧ (∀ f, f ≠ 3 → x'' f = x f) ∧ y'' 6 = (3, rowOf hue low 6 - 2) := by
  have ho : Odd 7 := by decide
  have hn : 5 ≤ 7 := by norm_num
  have s6 : seat 6 = 3 := by unfold seat; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  have hcol : hue 4 ≠ hue 3 := by decide
  obtain ⟨x, y, h1, hc, hx, hr, ha, hy⟩ := reach_old hq
  have pK : (palette hue).card = 3 := by decide
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  have x4 : (x 4).1 = seat 4 := by rw [hr 4 (by decide)]
  have near : ∀ g, g ≠ 3 → |(x 4).1| ≤ |(x g).1| := fun g hg => by rw [x4, hr g hg, seat_four, abs_one]; exact seat_far g hg
  have hl : Leads x 0 3 := leads_of ho (by rw [hx]; norm_num)
  have ab : |(x 3).1| < 2 / 5 := by rw [hx]; norm_num
  refine ⟨begun_drop, hcol, seat_four, s6, x, y, Function.update x 4 (y 4), h1, ?_, ⟨⟨hl, hx, hy 3 (by decide), ?_, ?_⟩, hr, ha⟩, ?_, ?_⟩
  · have o6 : olds 6 = (seat 6, low) := pos_in (by decide) (by decide) (Finset.mem_univ _)
    rw [hy 6 (by decide), hr 6 (by decide), o6]
    show rowOf hue low 6 ≤ low - 3 / 2
    unfold rowOf row; rw [r6]; push_cast; linarith
  · exact last_view_of (a := 4) ho hn hc hl hx (fun f hf => .inl (by rw [hr f hf])) fun g hg _ => near g hg
  · exact unfit_of (a := 4) (by decide) (by rw [x4, seat_four, abs_one]) hcol (by rw [ha]) (.inl (by rw [hr 4 (by decide)]))
  · have z4 : Function.update x 4 (y 4) 4 = y 4 := Function.update_self ..
    have zo : ∀ f, f ≠ 4 → Function.update x 4 (y 4) f = x f := fun f hf => Function.update_of_ne hf ..
    have z3 := zo 3 (by decide)
    have hc' : Cells (Function.update x 4 (y 4)) (Equiv.refl _) := cells_move hn hc (.inl (by rw [ha, x4]))
    have hl' : Leads (Function.update x 4 (y 4)) 0 3 := leads_of ho (by rw [z3, hx]; norm_num)
    refine ⟨hush_move ⟨move_full x y 4 rfl, ab, by show |(Function.update x 4 (y 4) 3).1| < _; rw [z3]; exact ab⟩,
      ⟨hl', z3.trans hx, (hy 3 (by decide)).trans z3.symm, ?_, ?_⟩, funext fun f => ?_, z4.trans ha, zo⟩
    · refine last_view_of (a := 4) ho hn hc' hl' (z3.trans hx) (fun f hf => ?_) fun g hg _ => ?_
      · by_cases h4 : f = 4
        · exact .inr ⟨h4, by rw [h4, z4, ha]⟩
        · exact .inl (by rw [zo f h4, hr f hf])
      · by_cases h4 : g = 4
        · rw [h4]
        · rw [z4, zo g h4, ha, ← x4]; exact near g hg
    · exact unfit_of (a := 4) (by decide) (by rw [z4, ha]; show |seat 4| = 1; rw [seat_four, abs_one]) hcol (by rw [ha]) (.inr (by rw [z4, ha]))
    · by_cases h4 : f = 4
      · rw [h4, z4]
      · rw [zo f h4]; exact hy f h4
  · have hle : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) = half 7 := by rw [half_seven]; norm_num
    have x6 : (x 6).1 = 3 := by rw [hr 6 (by decide)]; exact s6
    have hsig : q ≤ low - (sig 7 (palette hue).card 0 low (x 6).1 3).2 := by
      rw [pK, x6]
      have e1 : ang 7 3 0 3 3 = Real.pi / 2 - Real.pi / 14 := by
        unfold ang; rw [sub_zero, abs_of_pos (by norm_num)]; push_cast; ring
      show q ≤ low - (low - Real.sin (ang 7 3 0 3 3) / 3)
      rw [e1, Real.sin_pi_div_two_sub]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 14)
      have h2 := Real.pi_lt_d2
      have h3 := Real.pi_pos
      have h4 : (Real.pi / 14) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith [hq.2]
    obtain ⟨x', y', a1, -, a3, a4, -⟩ := SevenHeightLoss.loss_fails (y := y) (q := q) (a := 4) (f := 6) (k := 3) ho le_rfl hle hc hl (by decide) hx
      (fun g hg => by rw [hr g hg]) (by decide) (by decide) (fun g hg _ => near g hg) ⟨0, 6, by decide⟩ (by rw [x4]; exact ha) hy (by decide)
      ⟨by rw [r6]; norm_num, by rw [pK]⟩ ⟨4, by decide, by decide, by rw [r4]; norm_num⟩ ⟨hq.1, hsig⟩
    refine ⟨x', y', a1, a3, ?_⟩
    rw [a4, x6]
    unfold rowOf row; rw [r6]
    exact Prod.ext rfl (by push_cast; ring)

end SevenQuarterOther

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
