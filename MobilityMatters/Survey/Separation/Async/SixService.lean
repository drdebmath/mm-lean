module

public import MobilityMatters.Survey.Separation.Async.RevisedSix
public import MobilityMatters.Survey.Separation.Async.FiveKeep

@[expose] public section

/-!
# Sixth revision for `separation/async`: the service phase, from a clean state to separated colours

Hub task 7104.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own sixth revision** (`Async/RevisedSix.lean`, task 7047),
never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The statement of the task, `P7_service`, is FALSE.**  The negation is proved in `Async/SixServiceRefuted.lean`
(`not_P7_service`).  This file holds what is true about the service phase, and it needs no open statement.

## Status

Every run is admitted, with `δ > 0`, at least five robots and two colours, unless the table says otherwise.

| source | Lean | status |
|---|---|---|
| ours, P7-b: on a grid that stays the colours are separated in time | `P7_service` | REFUTED in `Async/SixServiceRefuted.lean` |
| p. 188, the service and the final phase end: from a clean state the goal holds after `96` times `epochs` epochs | `clean_serves` | PROVED (CONDITIONAL: `2 (α half n) ≤ width + 2 height`; `spacing` gives it for the first frame of a run, `p2_frame` keeps `α`) |
| ours: if the start is no frame, the goal holds within `99` times `epochs` epochs after a time with a frame | `later_frame_serves` | PROVED (CONDITIONAL: the start is no frame, and there is a frame at the time `s`) |
| ours, P5-b4: every event keeps a clean state clean | `clean_keeps : CleanKeeps` | PROVED, no hypothesis |
| ours: a clean state is a state in order | `clean_iff` | PROVED (CONDITIONAL: `5 ≤ n`, two colours, every colour twice) |
| ours, P2-b: the frame stays | `p2_frame : P2_frame` | PROVED, no hypothesis |
| ours, P2-c: a frame is entered with all targets in their cells | `p2_enter : P2_enter` | PROVED, no hypothesis |
| ours, P5-b1: a frame that is new is a level row | `enterRow : EnterRow` | PROVED, no hypothesis |
| ours, P5-b2: the spacing of the first frame | `spacing : Spacing` | PROVED, no hypothesis |
| ours, P5-b3: from a level row in a frame to a clean state | `rowClean : RowClean` | PROVED, no hypothesis |
| ours: up to the first frame the third and the sixth revision run alike | `threeRun_state`, `threeRun_same` | PROVED |
| the potential of the service and of the final phase | `servePot`, `finishPot` | DEFINED |
| an event drops the potential, or it gives no new target and ends no move | `serve_event_move`, `serve_event_look`, `finish_event_move`, `finish_event_look` | PROVED (CONDITIONAL: `Team`, and `Serve` with a follower off its row, or `Finish`) |
| no deadlock | `serve_moves`, `finish_moves` | PROVED (CONDITIONAL: as in the last row; every robot looks and stays) |

## The potential

`need q d` is the number of moves of length `q` for a way of length `d`; `q` is the minimum move in grid units.

* **Service** (`servePot`).  A follower off its row counts a constant and twice the need of the way from its *target* to
  its row.  A leader counts twice the need of the way from its target to the signal point if this target is on the ray of
  a follower off its row, and else the way back to the base and a whole way out.  Every pending move counts one.
* **Final phase** (`finishPot`).  A leader that is not on its row counts a constant that pays for all followers, and its
  ways to `(b, Ξ)` and down to its row.  A follower counts twice the need of the way from its target to the call that it
  has to give now (`call`).  Every pending move counts one.

**No bookkeeping of who has to move is needed.**  An event leaves the state alone, or lets a pending move go on without
ending it, or drops the potential.  So in an epoch without a drop nothing changes at all (`quiet_epoch`): a robot with a
pending move would have to end it before it can look.  Then every robot looks at one and the same state and stays, and
this is impossible before the end (`serve_moves`, `finish_moves`).

`κ`, the number of colours, does not appear in the bound, since every colour is there twice (`two_colours_le`).

## Tests: evidence, not a proof

Two C++ programs with the literal rule, double precision, tolerance `10⁻⁷`: random walks that stay on the grid, `n = 5, …, 8`,
two to four colours, with old targets made by the run (all that stayed ended separated), and a state search inside the grid.
**They did not find the run that refutes `P7_service`**: it comes back `3/2` lower in every round, and the state search
compared heights absolutely, so it could not see a drift; many state spaces for `n = 6` and `n = 8` were cut off.

## Names

The namespace is `Service`, inside that of the sixth revision, since other files of this revision use some of the names.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Service

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

section grid

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ β σ : ℝ}

/-! ## Clean states of the sixth revision -/

/-- **The new clause of `Sound`**: a leader on its base column, whose colour no follower has, is not below the lowest
row. -/
def NotLow (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  ∀ b l, Leads x b l → (∀ f, Foll n (x f).1 → col f ≠ col l) → (x l).1 = b → row Ξ (palette col).card ≤ (x l).2

/-- **An orderly state of the sixth revision.** -/
def InOrder (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop := Orderly col x y Ξ ∧ NotLow col x Ξ

theorem row_card_le (Ξ : ℝ) (k : ℕ) : row Ξ k ≤ Ξ := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold row; linarith

theorem row_card_le_rowOf (col : Fin n → Fin m) (Ξ : ℝ) (f : Fin n) : row Ξ (palette col).card ≤ rowOf col Ξ f := by
  have : (rk (palette col) (col f) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  unfold rowOf row; linarith

/-- The places of an orderly state are sound for the sixth revision. -/
theorem inOrder_sound (h : Team x col e) (hC : InOrder col x y Ξ) :
    Sound n (palette col) (Finset.univ.image fun j => (x j, col j)) := by
  refine ⟨(orderly_sound h hC.1).1, Ξ, ?_⟩
  rcases hC with ⟨⟨hS, hO⟩ | hF, hL⟩
  · exact .inl (orderly_inService hS hO)
  · obtain ⟨h1, h2⟩ := orderly_inFinal hF
    refine .inr ⟨h1, fun b hb q hq hw => ?_⟩
    rcases h2 b hb q hq hw with a | a | a | ⟨a, a' | ⟨c1, c2, c3⟩⟩
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr ⟨a, .inl a'⟩))
    · refine .inr (.inr (.inr ⟨a, .inr ⟨c1, c2, ?_, c3⟩⟩))
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
      exact hL b l ⟨hb, hw⟩ (fun f hf => c1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)) hf) c2

/-- On its base column a leader of a ray is at `(b, Ξ)`. -/
theorem onWay_col (h : Team x col e) (hb : Base n b) {f : Fin n} (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : (onWay b Ξ (signalFor col x b Ξ f) s).1 = b) :
    onWay b Ξ (signalFor col x b Ξ f) s = (b, Ξ) := by
  obtain ⟨-, -, -, -, -, a, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hf ho h0 h1
  rw [a hx, onWay_zero]

theorem notLow_move {i : Fin n} (h : Team x col e) (h' : Team x' col e) (hC : Orderly col x y Ξ)
    (hL : NotLow col x Ξ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β)
    (hne : ∀ j, j ≠ i → x' j = x j) : NotLow col x' Ξ := by
  intro b l hl' hab hx
  have hl := (h.same_lead h').1 hl'
  have hab' : ∀ f, Foll n (x f).1 → col f ≠ col l := fun f hf => hab f ((h.same_foll h').2 hf)
  by_cases hli : l = i
  swap
  · rw [hne l hli] at hx ⊢; exact hL b l hl hab' hx
  subst hli
  have ray : ∀ f, Foll n (x f).1 → Own b (x f).1 → ∀ s s' : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 →
      x l = onWay b Ξ (signalFor col x b Ξ f) s → y l = onWay b Ξ (signalFor col x b Ξ f) s' →
      row Ξ (palette col).card ≤ (x' l).2 := by
    intro f hf ho s s' s0 s1 s0' s1' ex ey
    have e1 : x' l = onWay b Ξ (signalFor col x b Ξ f) (s + β * (s' - s)) := by rw [hi, ← mix_onWay, ← ex, ← ey]
    rw [e1] at hx ⊢
    rw [onWay_col h hl.1 hf ho (by nlinarith) (by nlinarith) hx]
    exact row_card_le _ _
  rcases hC with ⟨hS, -⟩ | hF
  · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead b l hl
    exact ray f hf ho s s' s0 s1 s0' s1' ex ey
  · rcases hF.lead b l hl with ⟨⟨f, hf, hc⟩, -⟩ | ⟨e1, e2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ |
      ⟨-, ⟨f, hf, ho, s, s', a0, a1, a2, ex, ey⟩ | ⟨-, e1, -, c1, c2⟩⟩
    · exact absurd hc (hab' f hf)
    · rw [hi, e2, mix_self, e1]; exact row_card_le _ _
    · exact absurd hc.2.1 (hab' f hc.1)
    · exact ray f hf ho s s' (a0.trans a1) a2 a0 (a1.trans a2) ex ey
    · have := hL b l hl hab' e1
      rw [hi]; unfold partWay; simp only; nlinarith

/-- **A move along the segment keeps the order.** -/
theorem inOrder_move {i : Fin n} (h : Team x col e) (hC : InOrder col x y Ξ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Team x' col e ∧ InOrder col x' y Ξ := by
  obtain ⟨a, b⟩ := orderly_move h hC.1 h0 h1 hi hne
  exact ⟨a, b, notLow_move h a hC.1 hC.2 h0 h1 hi hne⟩

/-- **Wherever the pending moves are stopped, the state is in order.** -/
theorem inOrder_stop (h : Team x col e) (hC : InOrder col x y Ξ) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    Team (fun j => partWay (x j) (y j) (s j)) col e ∧ InOrder col (fun j => partWay (x j) (y j) (s j)) y Ξ := by
  have key : ∀ T : Finset (Fin n), Team (fun j => if j ∈ T then partWay (x j) (y j) (s j) else x j) col e ∧
      InOrder col (fun j => if j ∈ T then partWay (x j) (y j) (s j) else x j) y Ξ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e1 : (fun j => if j ∈ (∅ : Finset (Fin n)) then partWay (x j) (y j) (s j) else x j) = x := by
        funext j; simp
      rw [e1]; exact ⟨h, hC⟩
    | insert i T hi ih =>
      exact inOrder_move (i := i) ih.1 ih.2 (hs i).1 (hs i).2 (by simp [hi]) (fun j hj => by simp [hj])
  have e1 : (fun j => if j ∈ (Finset.univ : Finset (Fin n)) then partWay (x j) (y j) (s j) else x j) =
      fun j => partWay (x j) (y j) (s j) := by
    funext j; simp
  have := key Finset.univ
  rwa [e1] at this

theorem inOrder_shift (v : ℝ) (hC : InOrder col x y Ξ) : InOrder col (lower v x) (lower v y) (Ξ - v) := by
  refine ⟨orderly_shift v hC.1, fun b l hl hab hx => ?_⟩
  have := hC.2 b l hl hab hx
  show row (Ξ - v) _ ≤ (x l).2 - v
  unfold row at this ⊢; linarith

/-- **A sound orderly state has no leader below the rows.** -/
theorem notLow_of_sound (h : Team x col e) (hC : Orderly col x y Ξ)
    (hs : Sound n (palette col) (Finset.univ.image fun j => (x j, col j))) : NotLow col x Ξ := by
  intro b l hl hab hx
  have mem : ∀ j, (x j, col j) ∈ Finset.univ.image fun j => (x j, col j) := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  -- the case in which the state says nothing about the height
  have key : (x l = (b, Ξ)) ∨ ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f := by
    rcases hC with ⟨hS, -⟩ | hF
    · obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl
      left; rw [ex] at hx ⊢; exact onWay_col h hl.1 hf ho s0 s1 hx
    · rcases hF.lead b l hl with ⟨⟨f, hf, hc⟩, -⟩ | ⟨e1, -⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨rest, -⟩
      · exact absurd hc (hab f hf)
      · exact .inl e1
      · exact absurd hc.2.1 (hab f hc.1)
      · exact .inr fun f hf => (rest f hf).1
  rcases key with e1 | rest
  · rw [e1]; exact row_card_le _ _
  have reach : ∀ Ξ', Reach n (palette col) (Finset.univ.image fun j => (x j, col j)) b Ξ' (x l) →
      Ξ' - 1 / 3 ≤ (x l).2 := by
    rintro Ξ' (e1 | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩)
    · rw [e1]; linarith
    · have h1 : (sigOf n (palette col) b Ξ' q).2 = Ξ' - Real.sin (ang n (palette col).card b q.1.1 (rk (palette col) q.2)) / 3 :=
        rfl
      have h2 := Real.sin_le_one (ang n (palette col).card b q.1.1 (rk (palette col) q.2))
      rw [h1] at e2
      nlinarith
  obtain ⟨-, Ξ', ⟨⟨q, hq, q', hq', hqf, hqf', hc⟩, hfo, hle⟩ | ⟨hfo, hle⟩⟩ := hs
  · have hr := reach Ξ' (hle b hl.1 _ (mem l) hl.2)
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq'
    have top : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ' := by
      intro f hf
      rcases hfo _ (mem f) hf with (a | a) | ⟨-, -, -, ⟨-, a⟩, -⟩
      · exact a.le
      · have a : (x f).2 = row Ξ' _ := a
        rw [a]; exact row_card_le _ _
      · exact a.le
    have a1 := top f hqf
    have a2 := top g hqf'
    rw [rest f hqf] at a1
    rw [rest g hqf'] at a2
    have b1 := row_card_le_rowOf col Ξ f
    have b2 := row_card_le_rowOf col Ξ g
    have hc : col f ≠ col g := hc
    rcases lt_or_gt_of_ne hc with c | c
    · have := rk_lt (mem_palette col g) c
      have : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast this
      unfold rowOf row at a1 a2 b1 b2; unfold row; linarith
    · have := rk_lt (mem_palette col f) c
      have : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast this
      unfold rowOf row at a1 a2 b1 b2; unfold row; linarith
  · obtain ⟨f, hf, -⟩ := h.served_ne hl.1 l
    have e1 : off (palette col) Ξ' (x f, col f) = 0 := by
      by_contra ho
      obtain ⟨-, ⟨b', q, hq, hw, hc, hcal⟩, -⟩ := (hfo _ (mem f) hf).2 ho
      obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨g, hg, hgc⟩ := present h (l₀ := l') ⟨hcal.1, hw⟩ hf hc.symm hl
      exact hab g hg hgc
    have e2 : (x f).2 = row Ξ' (rk (palette col) (col f)) := sub_eq_zero.1 e1
    rw [rest f hf] at e2
    obtain rfl : Ξ = Ξ' := by unfold rowOf row at e2; linarith
    rcases hle b hl.1 _ (mem l) hl.2 with ⟨⟨q, hq, hqf, hqc⟩, -⟩ | e1 | ⟨-, -, -, q, hq, hqf, hqc, -⟩ | ⟨-, e1 | ⟨-, -, e1, -⟩⟩
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq
      exact absurd hqc (hab g hqf)
    · have e1 : x l = (b, Ξ) := e1
      rw [e1]; exact row_card_le _ _
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq
      exact absurd hqc (hab g hqf)
    · have a := reach Ξ e1
      have b1 := row_card_le_rowOf col Ξ f
      have := rowOf_le col Ξ f
      linarith
    · exact e1

/-- **A clean state of the sixth revision** is a state in order in a frame with every leader near its base. -/
theorem clean_iff {α c : ℝ} {p g : Fin n → P} (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j)
    (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : Clean α c p g col ↔
      Framed α c p g ∧ (∀ b l, Leads (shape n α c p) b l → Near (shape n α c p l).1 b) ∧
        ∃ Ξ, InOrder col (shape n α c p) (shape n α c g) Ξ := by
  constructor
  · rintro ⟨h3, hs⟩
    obtain ⟨hF, hN, Ξ, hC⟩ := (Five.clean_iff hn h2 hc).1 ⟨h3, fun s hs' => (hs s hs').five⟩
    obtain ⟨hα, e, he⟩ := id hF
    have hT := team_of (col := col) hn h2 hc (fun i => (he i).1) hN
    refine ⟨hF, hN, Ξ, hC, notLow_of_sound hT hC ?_⟩
    have := hs (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
    simpa using this
  · rintro ⟨hF, hN, Ξ, hC⟩
    obtain ⟨hα, e, he⟩ := id hF
    have hT := team_of (col := col) hn h2 hc (fun i => (he i).1) hN
    refine ⟨((Five.clean_iff hn h2 hc).2 ⟨hF, hN, Ξ, hC.1⟩).1, fun s hs => ?_⟩
    obtain ⟨h1, h2⟩ := inOrder_stop hT hC hs
    exact inOrder_sound h1 h2

/-- **In a state in order the third and the sixth revision have the same grid step.** -/
theorem look_same {i : Fin n} {Q : GridView m} {t : ℝ × ℝ} (h : Team x col e) (hC : InOrder col x y Ξ)
    (hQ : Sight x col i Q) (h0 : (x i).2 = 0) :
    GridStep σ n (palette col) Q (x i).1 t ↔ Three.GridStep σ n (palette col) Q (x i).1 t := by
  have inj : ∀ a b : Fin n, x a = x b → a = b := by
    intro a b e'
    have c := h.cell a
    rw [e'] at c
    exact e.injective (Fin.ext (c.index (h.cell b).near))
  refine gridStep_same (mem_palette col i) (fun q hq => ?_) (fun q hq q' hq' e1 => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq; exact mem_palette col j
  · obtain ⟨a, rfl⟩ := (hQ.all h0 q).1 hq
    obtain ⟨b, rfl⟩ := (hQ.all h0 q').1 hq'
    rw [inj a b e1]
  have e1 : insert ((((x i).1, 0) : ℝ × ℝ), col i) Q = Finset.univ.image fun j => (x j, col j) := by
    ext q
    rw [hQ.all h0, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, rfl⟩
    · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  rw [e1]
  exact inOrder_sound h hC

/-- **One *Look* under the grid rules of the sixth revision keeps the order.** -/
theorem inOrder_look {i : Fin n} {Q : GridView m} {t : ℝ × ℝ} (h : Team x col e) (hC : InOrder col x y Ξ)
    (hQ : Sight x col i Q) (h0 : (x i).2 = 0) (ht : GridStep σ n (palette col) Q (x i).1 t) (hy : y i = x i)
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) :
    InOrder col x y' Ξ :=
  ⟨Five.orderly_look h hC.1 hQ h0 ((Five.look_same h hC.1 hQ h0).2 ((look_same h hC hQ h0).1 ht)) hy b0 b1 hi hne, hC.2⟩

end grid

/-! ## One event of a run of the sixth revision -/

/-- With distinct abscissae, two colours and at least five robots, one of three rules applies: rule C, the grid rules, or a
vertical move. -/
theorem rule_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Two.Uneven n p ∧ Line (p i) O D) ∨ (¬ Two.Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧ D 0 = p i 0)) := by
  have hK : ¬ (pal O).card ≤ 1 := by
    rw [hv.pal_iff]; obtain ⟨a, b, hab⟩ := h2; exact fun h => hab (h a b)
  have hs : ¬ Shared (p i) O := by
    rw [hv.shared]; rintro ⟨a, b, hab, e⟩; exact hab (hx e)
  have h3 : ¬ O.card = 3 := by have := hv.card; omega
  have hu : (AllRow (p i) O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos (p i) O)) ↔ Two.Uneven n p := by
    rw [hv.row, hv.card, hv.pos_eq]; rfl
  unfold Step at h
  rw [hu, hv.card, hv.pos_eq] at h
  rcases h with ⟨⟨a, -⟩, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, ⟨a, b⟩ | ⟨a, ⟨b, c⟩ | ⟨b, ⟨-, c⟩ | ⟨-, c⟩⟩⟩⟩⟩⟩⟩
  · exact absurd a hK
  · exact absurd a hs
  · exact absurd a hK
  · exact absurd a h3
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨a, .inl ⟨b, c⟩⟩
  · exact .inr ⟨a, .inr ⟨b, c.1⟩⟩
  · exact .inr ⟨a, .inr ⟨b, c.1⟩⟩

/-- **The grid rules in folded units, heights from `0`**, for the sixth revision. -/
theorem step_units {w : SepWorld}
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {p g : Fin w.1.n → P}
    (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p) (hB : ¬ Broken w.1.n α c (Finset.univ.image p))
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  -- the shared lemma is about a complete break of the third revision; both frames are the same here
  have hG : OnFrame σ (p i) O D := by
    rcases rule_cases hn hv h2 (hFr.inj hn) hD with ⟨a, -⟩ | ⟨-, ⟨-, a⟩ | ⟨a, -⟩⟩
    · exact absurd a hun
    · exact a
    · exact absurd ⟨α, c, hFr.isFrame, hB⟩ a
  have hF := hFr.isFrame
  have hinj : Function.Injective p := fun a b e => hFr.inj hn (congrArg (fun q : P => q 0) e)
  have hO : O = othersOf (fun j => (p j, w.1.col j)) i := by
    ext q
    rw [hv.mem, (Two.viewOf hinj w.2.2.2 i).mem]
  have hsc : Scene (p i) (w.1.col i) O := by rw [hO]; exact scene_of_world w.2 hinj i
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

/-- Inside a cell the folded abscissa is a translation. -/
theorem fold_sub {n : ℕ} (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {u v : ℝ} (hu : FCol n i (fold n u))
    (hv : FCol n i (fold n v)) : fold n v - fold n u = v - u := by
  by_cases ho : Odd n
  · rw [fold_odd ho, fold_odd ho]
  have neg : ∀ {w : ℝ}, -1 ≤ w → w < -(1 / 6) → fold n w = w - (n / 2 - 1) := by
    intro w h1 h2
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨h1, by linarith⟩), Real.sign_of_neg (by linarith)]; ring
  have pos : ∀ {w : ℝ}, 1 / 6 < w → w ≤ 1 → fold n w = w + (n / 2 - 1) := by
    intro w h1 h2
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨by linarith, h2⟩), Real.sign_of_pos (by linarith)]; ring
  have same : u = v → fold n v - fold n u = v - u := by
    rintro rfl; simp
  rcases fcol_even hn ho hi hu with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
    rcases fcol_even hn ho hi hv with ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ <;>
    first
      | (exfalso; omega)
      | exact same (by rw [a2, c2])
      | skip
  · rw [neg a1 a2, neg c1 c2]; ring
  · rw [pos a1 a2, pos c1 c2]; ring

/-- The square of the distance of two points in folded units. -/
def sqDist (a b : ℝ × ℝ) : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

theorem sqDist_spot {n : ℕ} (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {α c h δ : ℝ} (hδ : 0 ≤ δ) {p z : P}
    (hp : FCol n i (fold n ((p 0 - c) / α))) (hz : FCol n i (fold n ((z 0 - c) / α))) (hd : δ ≤ dist p z) :
    (δ / α) ^ 2 ≤ sqDist (spot n α c h p) (spot n α c h z) := by
  have e1 : (spot n α c h z).1 - (spot n α c h p).1 = (z 0 - p 0) / α := by
    show fold n _ - fold n _ = _
    rw [fold_sub hn hi hp hz]; ring
  have e2 : (spot n α c h z).2 - (spot n α c h p).2 = (z 1 - p 1) / α := by
    show (z 1 - h) / α - (p 1 - h) / α = _
    ring
  have e3 : dist p z ^ 2 = (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    ring
  unfold sqDist
  rw [e1, e2, div_pow, div_pow, div_pow, ← add_div, ← e3]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ hd 2) (sq_nonneg α)

section events

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **What a robot aims at after a *Look***: a point between its place and the destination `D` of the rules, either `D`
or at least the minimum move away. -/
theorem stop_dest {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (β : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (∀ k, Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i k = p i k + β * (D k - p i k)) ∧
      (β = 1 ∨ δ ≤ dist (p i) (Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i)) ∧
      Step σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) D := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (Two.stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  rcases hmv.2 with e | hd
  · exact ⟨_, _, 1, hσ, zero_le_one, le_rfl, fun k => by rw [e]; ring, .inl rfl,
      worldDest_spec hσ (scene_of_world w.2 hp i)⟩
  · obtain ⟨β, h0, h1, hb⟩ := Two.Pre.seg hmv.1
    exact ⟨_, _, β, hσ, h0, h1, hb, .inr hd, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

/-- Robot `i` looks: it was at its target, and its new target is `z`. -/
def LookAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) (z : P) : Prop :=
  ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m), aimAt r t i = r.posAt t i ∧
    r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
    Two.ViewOf (r.posAt t) w.1.col i O ∧ Scene (r.posAt t i) (w.1.col i) O ∧ (σ = 1 ∨ σ = -1) ∧
    0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
    (β = 1 ∨ δ ≤ dist (r.posAt t i) z) ∧ Step σ (r.posAt t i) O D

/-- **One event of an admitted run**: nothing changes, one robot advances towards its target, or a waiting
robot looks. -/
theorem run_event (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t)) :
    ((r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, LookAt r t i z) ∧ ∀ i, r.Looks t i → ∃ z, LookAt r t i z := by
  have hc := coloured_at hr t
  obtain ⟨-, hcase⟩ := Two.run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (hc j).1
  have look : ∀ i, (r.state t).phase i = .idle → r.posAt (t + 1) = r.posAt t →
      aimAt r (t + 1) = Function.update (aimAt r t) i (Two.stopBy program δ (r.adv t) (r.state t).seen i) →
      ∃ z, LookAt r t i z := by
    intro i hph hpos hg
    have hidle : aimAt r t i = r.posAt t i := by
      show Two.aimBy program (r.state t) i = _
      unfold Two.aimBy; rw [hph]; rfl
    rw [e] at hg
    obtain ⟨σ, D, β, hσ, h0, h1, hz, hd, hD⟩ := stop_dest (hr.2.2.left t) hp i
    exact ⟨_, σ, D, β, _, hidle, hpos, hg, Two.viewOf hp w.2.2.2 i, scene_of_world w.2 hp i, hσ, h0, h1, hz, hd, hD⟩
  constructor
  · rcases hcase with h | h | ⟨i, hph, hpos, hg⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨i, look i hph hpos hg⟩)
  · intro i hl
    refine look i hl.2 ?_ ?_
    · funext j
      show (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hl.1]; simp [EState.run, hl.2]
    · funext j
      show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
      rw [hl.1]
      by_cases hj : j = i
      · subst hj
        simp [EState.run, hl.2, Two.aimBy]
      · rw [Function.update_of_ne hj]
        simp [EState.run, hl.2, Two.aimBy, aimAt, Function.update_of_ne hj]

/-- **One event keeps the frame invariant**, with the same `α` and `c`. -/
theorem framed_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {t : ℕ} {α c : ℝ} (h : Framed α c (r.posAt t) (aimAt r t)) :
    Framed α c (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  have hF := h.isFrame
  have hx := h.inj hn
  obtain ⟨hα, e, he⟩ := h
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, -, hD⟩
  · rw [hp, hg]; exact ⟨hα, e, he⟩
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨?_, (he j).2⟩⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hq
      rw [Function.update_self, eq 0]
      exact plane_between hn hα (he j).1 (he j).2 (on_way h0 h1)
    · rw [Function.update_of_ne hj]; exact (he j).1
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨(he j).1, ?_⟩⟩
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj]; exact (he j).2
    subst hj
    rw [Function.update_self, hz 0]
    refine plane_between hn hα (he j).1 ?_ (on_way h0 h1)
    rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨-, ⟨-, hG⟩ | ⟨-, hR⟩⟩
    · obtain ⟨L, R, k, hk⟩ := Two.OnRow.start hn hx hu.1
      obtain ⟨-, a, ha, b, hb, hab, s, hs, hD0⟩ := hL
      rw [hv.pos_eq] at ha hb hab hs
      obtain rfl := hk.spot hn hab ha hb hs
      rcases hD0 with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e']
      · exact (he j).1
      · exact row_places hn hα (fun i => (he i).1) hk j
    · have hw : worldDest σ (r.posAt t j) O = D := step_unique hσ hsc (worldDest_spec hσ hsc) hD
      have := worldDest_cell hσ hsc (by rw [hv.card]; exact hn) (α := α) (c := c)
        (by rw [hv.card, hv.pos_eq]; exact hF) (by rw [hw]; exact hG) (i := e j)
        (by rw [hv.card]; exact (e j).isLt) (by rw [hv.card]; exact (he j).1)
      rwa [hv.card, hw] at this
    · rw [hR]; exact (he j).1

/-- What a clean state means for the points in folded units: the robots of a grid in cells `e`, and the order for `Ξ`. -/
structure Now (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop where
  framed : Framed α c (r.posAt t) (aimAt r t)
  near : ∀ b l, Leads (shape w.1.n α c (r.posAt t)) b l → Near (shape w.1.n α c (r.posAt t) l).1 b
  order : InOrder w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ

/-- **A *Look* in folded units**: robot `i` is at its target, the grid rules send it to `s` (heights from its own), and its
new target is `s` or at least the minimum move `q` away. -/
def UnitLook {n m : ℕ} (col : Fin n → Fin m) (q : ℝ) (x y y' : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  ∃ (Q : GridView m) (σ β : ℝ) (s : ℝ × ℝ), y i = x i ∧ (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
    Sight (lower (x i).2 x) col i Q ∧ Three.GridStep σ n (palette col) Q (x i).1 s ∧
    y' i = partWay (x i) (s.1, s.2 + (x i).2) β ∧ (∀ j, j ≠ i → y' j = y j) ∧
    (β = 1 ∨ q ^ 2 ≤ sqDist (x i) (y' i))

/-- **One event from a clean state, in folded units**, and the state after it. -/
theorem now_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t) :
    Now r α c Ξ (t + 1) ∧
    ((shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        shape w.1.n α c (aimAt r (t + 1)) = shape w.1.n α c (aimAt r t)) ∨
      (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ shape w.1.n α c (r.posAt (t + 1)) i =
          partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β ∧
        (∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j) ∧
        shape w.1.n α c (aimAt r (t + 1)) = shape w.1.n α c (aimAt r t)) ∨
      ∃ i, shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        UnitLook w.1.col (δ / α) (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))
          (shape w.1.n α c (aimAt r (t + 1))) i) ∧
    ∀ i, r.Looks t i → shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        UnitLook w.1.col (δ / α) (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))
          (shape w.1.n α c (aimAt r (t + 1))) i := by
  obtain ⟨hFr, hN, hC⟩ := hC
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hT := team_of (col := w.1.col) hn h2 w.2.2.2 (fun i => (he i).1) hN
  have hFr' := framed_succ hr hn h2 hFr
  -- a *Look*
  have look : ∀ i, (∃ z, LookAt r t i z) → Now r α c Ξ (t + 1) ∧
      shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        UnitLook w.1.col (δ / α) (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))
          (shape w.1.n α c (aimAt r (t + 1))) i := by
    rintro i ⟨z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hd, hD⟩
    have hC3 := hC.1.imp And.left id
    have hun : ¬ Two.Uneven w.1.n (r.posAt t) := by
      rintro ⟨hlev, hno⟩
      refine hno ⟨α, c, equi_of_cells hα hn (fun i => (he i).1) fun j => ?_⟩
      have hlev' : ∀ a b, (shape w.1.n α c (r.posAt t) a).2 = (shape w.1.n α c (r.posAt t) b).2 := fun a b => by
        unfold shape spot; simp only; rw [hlev a b]
      rcases hT.foll_or j with hf | ⟨b, hl⟩
      · exact hT.abs_foll hf
      · exact (level_home hT hC3 hlev' hl).trans (hT.lead_iff.1 hl).2
    have hB : ¬ Broken w.1.n α c (Finset.univ.image (r.posAt t)) := by
      intro hB
      obtain ⟨b, hb⟩ := Team.base_ex w.1.n
      obtain ⟨l, hl⟩ := hT.lead_ex hb
      have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hb hl.2).1
      have h3 := hT.lead_near hl
      unfold Near at h3
      have h1 : |(shape w.1.n α c (r.posAt t) l).1 - b| = 1 / 2 := h1
      rw [h1] at h3; norm_num at h3
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hun hB hD
    obtain ⟨v, hvdef⟩ : ∃ v, v = (shape w.1.n α c (r.posAt t) i).2 := ⟨_, rfl⟩
    have low : ∀ (p : Fin w.1.n → P) j, lower v (shape w.1.n α c p) j = spot w.1.n α c (r.posAt t i 1) (p j) := by
      intro p j
      rw [hvdef]
      unfold lower shape spot
      refine Prod.ext rfl ?_
      simp only; ring
    have hTl : Team (lower v (shape w.1.n α c (r.posAt t))) w.1.col e := ⟨hn, hT.cell, h2, w.2.2.2⟩
    have hyz : lower v (shape w.1.n α c (aimAt r (t + 1))) i =
        partWay (lower v (shape w.1.n α c (r.posAt t)) i) s β := by
      rw [low, low, hg, Function.update_self, ← eD]
      exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
    have hne : ∀ j, j ≠ i → shape w.1.n α c (aimAt r (t + 1)) j = shape w.1.n α c (aimAt r t) j := fun j hj => by
      unfold shape; rw [hg, Function.update_of_ne hj]
    have hv0 : (lower v (shape w.1.n α c (r.posAt t)) i).2 = 0 := by
      show (shape w.1.n α c (r.posAt t) i).2 - v = 0; rw [hvdef]; ring
    rw [← hvdef] at hQ
    have hlook := inOrder_look (y' := lower v (shape w.1.n α c (aimAt r (t + 1)))) (σ := σ) (t := s) (β := β) hTl
      (inOrder_shift v hC) hQ hv0 hs (by rw [low, low, hi]) b0 b1 hyz
      (fun j hj => by unfold lower; rw [hne j hj])
    have hnow : InOrder w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r (t + 1))) Ξ := by
      have := inOrder_shift (-v) hlook
      rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this
    have hsp : shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) := by rw [hp]
    refine ⟨⟨hFr', by rw [hp]; exact hN, by rw [hsp]; exact hnow⟩, hsp, Q, σ, β, s, ?_, hσ, b0, b1, ?_, ?_, ?_, hne, ?_⟩
    · unfold shape; rw [hi]
    · rw [← hvdef]; exact hQ
    · exact (look_same hTl (inOrder_shift v hC) hQ hv0).1 hs
    · have h1 := congrArg Prod.fst hyz
      have h2 := congrArg Prod.snd hyz
      unfold lower partWay at h1 h2
      simp only at h1 h2
      unfold partWay
      refine Prod.ext h1 ?_
      simp only
      rw [← hvdef] at h2 ⊢
      linear_combination h2
    · refine hd.imp id fun hd => ?_
      have hz' : aimAt r (t + 1) i = z := by rw [hg, Function.update_self]
      have := (hFr'.2.choose_spec i).2
      have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
        rw [hz 0]; exact plane_between hn hα (he i).1 hcD (on_way b0 b1)
      have := sqDist_spot (h := 0) hn (e i).isLt hδ.le (he i).1 cz hd
      unfold shape; rw [hz']; exact this
  have hev := run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))
  refine ⟨?_, ?_, fun i hi => (look i (hev.2 i hi)).2⟩
  · rcases hev.1 with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hl⟩
    · exact ⟨hFr', by rw [hp]; exact hN, by rw [hp, hg]; exact hC⟩
    · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
      have hmix : shape w.1.n α c (r.posAt (t + 1)) i =
          partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β := by
        unfold shape
        rw [hp, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
      have hne : ∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j := fun j hj => by
        unfold shape; rw [hp, Function.update_of_ne hj]
      obtain ⟨hT', hC'⟩ := inOrder_move hT hC b0 b1 hmix hne
      exact ⟨hFr', fun b l hl => hT'.lead_near hl, by rw [hg]; exact hC'⟩
    · exact (look i hl).1
  · rcases hev.1 with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hl⟩
    · exact .inl ⟨by rw [hp], by rw [hg]⟩
    · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
      refine .inr (.inl ⟨i, β, b0, b1, ?_, fun j hj => ?_, by rw [hg]⟩)
      · unfold shape
        rw [hp, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
      · unfold shape; rw [hp, Function.update_of_ne hj]
    · exact .inr (.inr ⟨i, (look i hl).2⟩)

end events

/-- **P2-b for the sixth revision**: the frame stays. -/
theorem p2_frame : P2_frame := by
  intro δ _ w r hr hn h2 α c s h t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact framed_succ hr hn h2 ih

/-- **Every event keeps a clean state clean**, for the sixth revision. -/
theorem clean_keeps : CleanKeeps := by
  intro δ hδ w r hr hn h2 α c t hC
  obtain ⟨hFr, hN, Ξ, hC⟩ := (clean_iff hn h2 w.2.2.2).1 hC
  obtain ⟨⟨a, b, d⟩, -⟩ := now_event hδ hr hn h2 ⟨hFr, hN, hC⟩
  exact (clean_iff hn h2 w.2.2.2).2 ⟨a, b, Ξ, d⟩

/-! ## The potential: how many moves a way still needs -/

/-- The number of moves of length `q` for a way of length `d`. -/
def need (q d : ℝ) : ℕ := ⌈d / q⌉₊

theorem need_mono {q d d' : ℝ} (hq : 0 < q) (h : d ≤ d') : need q d ≤ need q d' :=
  Nat.ceil_mono (div_le_div_of_nonneg_right h hq.le)

theorem need_zero {q d : ℝ} (hq : 0 < q) (h : d ≤ 0) : need q d = 0 :=
  Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg h hq.le)

/-- A move to the end of the way, or of length `q` at least, saves one. -/
theorem need_drop {q d d' : ℝ} (hq : 0 < q) (hd : 0 < d) (h : d' ≤ 0 ∨ d' ≤ d - q) : need q d' + 1 ≤ need q d := by
  have h1 : 1 ≤ need q d := Nat.one_le_ceil_iff.2 (div_pos hd hq)
  rcases h with h | h
  · rw [need_zero hq h]; exact h1
  · have e : d' / q ≤ d / q - 1 := by
      rw [div_le_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne', one_mul]; exact h
    have h2 : need q d' ≤ need q d - 1 := by
      refine Nat.ceil_le.2 (e.trans ?_)
      rw [Nat.cast_sub h1, Nat.cast_one]
      exact sub_le_sub_right (Nat.le_ceil _) 1
    omega

section potential

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ β σ q : ℝ}

/-- `1` for a pending move, else `0`. -/
def pend (x y : Fin n → ℝ × ℝ) (i : Fin n) : ℕ := if x i = y i then 0 else 1

/-- The distance of `z` from `(b, Ξ)`. -/
def away (b Ξ : ℝ) (z : ℝ × ℝ) : ℝ := Real.sqrt ((z.1 - b) ^ 2 + (z.2 - Ξ) ^ 2)

theorem away_self (b Ξ : ℝ) : away b Ξ (b, Ξ) = 0 := by unfold away; simp

theorem away_way (h : Team x col e) (hb : Base n b) {f : Fin n} (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : away b Ξ (onWay b Ξ (signalFor col x b Ξ f) s) = s / 3 := by
  obtain ⟨-, -, -, -, c, -, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hf ho h0 h1
  unfold away
  rw [← sq_abs (_ - b), c, show s ^ 2 / 9 = (s / 3) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- The distance of two points of one ray. -/
theorem sqDist_way (h : Team x col e) (hb : Base n b) {f : Fin n} (hf : Foll n (x f).1) (ho : Own b (x f).1)
    (s s' : ℝ) : sqDist (onWay b Ξ (signalFor col x b Ξ f) s) (onWay b Ξ (signalFor col x b Ξ f) s') =
      ((s' - s) / 3) ^ 2 := by
  obtain ⟨σ, a, d, hσ, -, -, hc, -, e'⟩ := h.signal_form (col := col) hb hf ho
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [e' Ξ]
  unfold sqDist onWay
  simp only
  linear_combination (s' - s) ^ 2 * a ^ 2 * hσ2 + (s' - s) ^ 2 * hc

/-- There are at most two leaders. -/
theorem bases_mem {b : ℝ} : b ∈ bases n ↔ Base n b := by
  unfold bases
  by_cases ho : Odd n
  · rw [ite_eq_left ho, base_odd ho, Finset.mem_singleton]
  · rw [ite_eq_right ho, base_even ho, Finset.mem_insert, Finset.mem_singleton]

theorem bases_card : (bases n).card ≤ 2 := by
  unfold bases
  split_ifs
  · simp
  · exact Finset.card_le_two

/-- The sum of a term over the leaders. -/
def overLeads (x : Fin n → ℝ × ℝ) (F : ℝ → Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ b ∈ bases n, if Leads x b i then F b i else 0

theorem overLeads_eq (h : Team x col e) {F : ℝ → Fin n → ℕ} {i : Fin n} (hl : Leads x b i) :
    overLeads x F i = F b i := by
  unfold overLeads
  rw [Finset.sum_eq_single b, ite_eq_left hl]
  · intro b' _ hne; rw [ite_eq_right fun hl' => hne (h.lead_base hl' hl)]
  · intro hb; exact absurd (bases_mem.2 hl.1) hb

theorem overLeads_foll (h : Team x col e) {F : ℝ → Fin n → ℕ} {i : Fin n} (hf : Foll n (x i).1) :
    overLeads x F i = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right fun hl => h.not_foll hl hf

theorem overLeads_sum (h : Team x col e) {F : ℝ → Fin n → ℕ} {B : ℕ} (hB : ∀ b i, Leads x b i → F b i ≤ B) :
    ∑ i, overLeads x F i ≤ 2 * B := by
  unfold overLeads
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ B fun b hb => ?_).trans ?_
  · obtain ⟨l, hl⟩ := h.lead_ex (bases_mem.1 hb)
    rw [Finset.sum_eq_single l, ite_eq_left hl]
    · exact hB b l hl
    · intro j _ hj; exact ite_eq_right fun hl' => hj (h.lead_one hl' hl)
    · intro hx; exact absurd (Finset.mem_univ l) hx
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right B bases_card

/-! ### The service -/

/-- The follower `f` is not on its row. -/
def OffRow (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (f : Fin n) : Prop :=
  Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f

/-- The leader `l` is on the way out: its target is on the ray for a follower that is not on its row. -/
def GoesOut (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  ∃ f, OffRow col x Ξ f ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ y l = onWay b Ξ (signalFor col x b Ξ f) s

/-- What a leader counts in the service. -/
def leadServe (q : ℝ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : ℕ :=
  if GoesOut col x y Ξ b l then 2 * need q (1 / 3 - away b Ξ (y l))
  else 2 * need q (1 / 3) + 2 + 2 * need q (away b Ξ (y l))

/-- What a follower counts in the service. -/
def follServe (q : ℝ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (f : Fin n) : ℕ :=
  if OffRow col x Ξ f then 8 * need q (1 / 3) + 4 + 2 * need q ((y f).2 - rowOf col Ξ f) else 0

/-- **The potential of the service.** -/
def servePot (q : ℝ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : ℕ :=
  ∑ i, (follServe q col x y Ξ i + overLeads x (leadServe q col x y Ξ) i + pend x y i)

theorem aim_way (hS : Serve col x y Ξ) {l : Fin n} (hl : Leads x b l) : ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y l = onWay b Ξ (signalFor col x b Ξ f) s := by
  obtain ⟨f, hf, ho, s, s', -, -, h0, h1, -, ey, -⟩ := hS.lead b l hl
  exact ⟨f, hf, ho, s', h0, h1, ey⟩

theorem away_aim (h : Team x col e) (hS : Serve col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    0 ≤ away b Ξ (y l) ∧ away b Ξ (y l) ≤ 1 / 3 := by
  obtain ⟨f, hf, ho, s, h0, h1, ey⟩ := aim_way hS hl
  rw [ey, away_way h hl.1 hf ho h0 h1]
  constructor <;> linarith

theorem leadServe_le (hq : 0 < q) (h : Team x col e) (hS : Serve col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    leadServe q col x y Ξ b l ≤ 4 * need q (1 / 3) + 2 := by
  obtain ⟨a0, a1⟩ := away_aim h hS hl
  unfold leadServe
  split_ifs
  · have := need_mono hq (show 1 / 3 - away b Ξ (y l) ≤ 1 / 3 by linarith); omega
  · have := need_mono hq a1; omega

/-- The rows on which the followers are decide what the leaders count. -/
theorem leadServe_congr (h : Team x col e) (h' : Team x' col e)
    (hr : ∀ f, Foll n (x f).1 → ((x' f).2 = rowOf col Ξ f ↔ (x f).2 = rowOf col Ξ f)) (l : Fin n) :
    leadServe q col x' y Ξ b l = leadServe q col x y Ξ b l := by
  have key : GoesOut col x' y Ξ b l ↔ GoesOut col x y Ξ b l := by
    unfold GoesOut OffRow
    refine exists_congr fun f => ?_
    rw [h.same_foll h']
    constructor
    · rintro ⟨⟨a, a'⟩, b', c⟩
      rw [h.same_abs h' a] at b'
      rw [h.same_signal h' a] at c
      exact ⟨⟨a, fun hx => a' ((hr f a).2 hx)⟩, b', c⟩
    · rintro ⟨⟨a, a'⟩, b', c⟩
      refine ⟨⟨a, fun hx => a' ((hr f a).1 hx)⟩, ?_, ?_⟩
      · rw [h.same_abs h' a]; exact b'
      · rw [h.same_signal h' a]; exact c
  unfold leadServe
  simp only [key]

theorem overLeads_congr (h : Team x col e) (h' : Team x' col e) {F G : ℝ → Fin n → ℕ} {i : Fin n}
    (hFG : ∀ b, Leads x b i → F b i = G b i) : overLeads x' F i = overLeads x G i := by
  unfold overLeads
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hl : Leads x b i
  · rw [ite_eq_left hl, ite_eq_left ((h.same_lead h').2 hl), hFG b hl]
  · rw [ite_eq_right hl, ite_eq_right fun hl' => hl ((h.same_lead h').1 hl')]

/-- **The service, a move**: the state stays, or the move is not at its end and the potential stays, or it drops. -/
theorem serve_event_move {i : Fin n} (hq : 0 < q) (h : Team x col e) (h' : Team x' col e) (hS : Serve col x y Ξ)
    (hS' : Serve col x' y Ξ) (h1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β)
    (hne : ∀ j, j ≠ i → x' j = x j) :
    x' = x ∨ ((x i ≠ y i ∧ x' i ≠ y i) ∧ servePot q col x' y Ξ = servePot q col x y Ξ) ∨ servePot q col x' y Ξ < servePot q col x y Ξ := by
  by_cases hxy : x i = y i
  · left; funext j
    by_cases hj : j = i
    · rw [hj, hi, ← hxy, mix_self]
    · exact hne j hj
  right
  have pj : ∀ j, j ≠ i → pend x' y j = pend x y j := fun j hj => by unfold pend; rw [hne j hj]
  have pi_ : pend x y i = 1 := ite_eq_right hxy
  have pi' : pend x' y i ≤ 1 := by unfold pend; split_ifs <;> omega
  -- the followers off their rows are the same
  have same : (∀ f, Foll n (x f).1 → ((x' f).2 = rowOf col Ξ f ↔ (x f).2 = rowOf col Ξ f)) →
      ((x i ≠ y i ∧ x' i ≠ y i) ∧ servePot q col x' y Ξ = servePot q col x y Ξ) ∨ servePot q col x' y Ξ < servePot q col x y Ξ := by
    intro hr
    have key : ∀ j, follServe q col x' y Ξ j + overLeads x' (leadServe q col x' y Ξ) j =
        follServe q col x y Ξ j + overLeads x (leadServe q col x y Ξ) j := by
      intro j
      have a : follServe q col x' y Ξ j = follServe q col x y Ξ j := by
        have : OffRow col x' Ξ j ↔ OffRow col x Ξ j := by
          unfold OffRow
          rw [h.same_foll h']
          exact and_congr_right fun hf => not_congr (hr j hf)
        unfold follServe; simp only [this]
      have a' := overLeads_congr h h' (i := j) (F := leadServe q col x' y Ξ) (G := leadServe q col x y Ξ)
        fun b _ => leadServe_congr h h' hr j
      rw [a, a']
    by_cases hend : x' i = y i
    · right
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · rw [key]
        by_cases hj : j = i
        · subst hj; omega
        · rw [pj j hj]
      · rw [key, pi_]; unfold pend; rw [ite_eq_left hend]; omega
    · refine .inl ⟨⟨hxy, hend⟩, Finset.sum_congr rfl fun j _ => ?_⟩
      rw [key]
      by_cases hj : j = i
      · subst hj; rw [pi_]; unfold pend; rw [ite_eq_right hend]
      · rw [pj j hj]
  rcases h.foll_or i with hf | ⟨b, hl⟩
  swap
  · have hr : ∀ f, Foll n (x f).1 → ((x' f).2 = rowOf col Ξ f ↔ (x f).2 = rowOf col Ξ f) := fun f hf => by
      rw [hne f fun e' => h.not_foll hl (e' ▸ hf)]
    exact same hr
  obtain ⟨a, hc⟩ := hS.foll i hf
  obtain ⟨c1, c2, c3, -⟩ := hc.resolve_left fun hc => hxy hc.1.symm
  have hlt : (y i).2 < (x i).2 := lt_of_le_of_ne c2 fun e' => hxy (Prod.ext a.symm e'.symm)
  by_cases hrow : (x' i).2 = rowOf col Ξ i
  swap
  · refine same fun f hf' => ?_
    by_cases hfi : f = i
    · subst hfi
      exact ⟨fun hx => absurd hx hrow, fun hx => by linarith⟩
    · rw [hne f hfi]
  -- the follower reaches its row
  right
  have o1 : OffRow col x Ξ i := ⟨hf, fun hx => by linarith⟩
  have o2 : ¬ OffRow col x' Ξ i := fun hx => hx.2 hrow
  have L1 := overLeads_sum h' (F := leadServe q col x' y Ξ) (B := 4 * need q (1 / 3) + 2)
    fun b l hl => leadServe_le hq h' hS' hl
  have F1 : ∑ j, follServe q col x' y Ξ j + (8 * need q (1 / 3) + 4) ≤ ∑ j, follServe q col x y Ξ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (follServe q col x y Ξ) (Finset.mem_univ i)]
    have a1 : follServe q col x' y Ξ i = 0 := ite_eq_right o2
    have a2 : 8 * need q (1 / 3) + 4 ≤ follServe q col x y Ξ i := by unfold follServe; rw [ite_eq_left o1]; omega
    have a3 : ∑ j ∈ Finset.univ.erase i, follServe q col x' y Ξ j = ∑ j ∈ Finset.univ.erase i, follServe q col x y Ξ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold follServe OffRow
      rw [hne j (Finset.ne_of_mem_erase hj)]
    omega
  have P1 : ∑ j, pend x' y j < ∑ j, pend x y j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj; omega
      · rw [pj j hj]
    · rw [pi_]
      have : x' i = y i := by
        have e1 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hi]; rfl
        have : β = 1 := by
          by_contra hβ
          have : β < 1 := lt_of_le_of_ne h1 hβ
          nlinarith
        rw [hi, this]; unfold partWay; simp
      unfold pend; rw [ite_eq_left this]; exact zero_lt_one
  unfold servePot
  simp only [Finset.sum_add_distrib]
  omega

theorem le_of_sq {q d : ℝ} (hd : 0 ≤ d) (h : q ^ 2 ≤ d ^ 2) : q ≤ d := le_of_sq_le_sq h hd

/-- The follower `g` is on its way down and the leader `l` with base `b` holds its signal. -/
def Obeys (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l g : Fin n) : Prop :=
  Foll n (x g).1 ∧ Own b (x g).1 ∧ rowOf col Ξ g < (x g).2 ∧ (x g).2 ≤ Ξ ∧ x l = signalFor col x b Ξ g

/-- **The leader stays because its signal is still obeyed, or it follows the rule SIGNAL** under the `Ξ` of the service. -/
theorem leader_go {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, OffRow col x Ξ f) (hl : Leads x b i)
    (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) :
    (t = x i ∧ ∃ g, Obeys col x Ξ b i g) ∨ SignalStep σ n (palette col) Q b (x i).1 Ξ t := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hv := serving h hS hR todo
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hin : ∀ q ∈ Q, q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q := fun q hq => Finset.mem_insert_of_mem hq
  have hb := hl.1
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hd : ∀ {b l}, Leads x b l → (x l).2 ≤ Ξ ∧ |(x l).1 - b| ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧
      ((x l).1 = b → (x l).2 = Ξ) := fun {b l} hl => hv.disc _ ((hR _).2 ⟨l, rfl⟩) b hl.1 (h.lead_near hl)
  -- a live signal is for `Ξ`
  have live : ∀ {b l Ξ'}, Leads x b l → Two.Live n (palette col) Q b (x l) Ξ' →
      Ξ' = Ξ ∧ ∃ g, Obeys col x Ξ b l g := by
    rintro b l Ξ' hl' ⟨q, hq, k, hs, c1, c2⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    have hg : Foll n (x g).1 := hs.2.2.2.2.1
    have hs' : Signals n (palette col) (insert ((((x i).1, 0) : ℝ × ℝ), col i) Q) b (x l) Ξ' (x g) k := by
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun q hq hqf hqo hne => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd hqf (h.not_foll hl)
      · exact hs.2.2.2.2.2 q hq hqf hqo hne
    obtain rfl : Ξ' = Ξ := hv.signal_height hl'.1 ((hR _).2 ⟨l, rfl⟩) (h.lead_near hl') (T := x g) (h.onCol hg)
      (fun q hq _ => hq) hs'
    obtain ⟨hs1, k1, k2, hog, -, -⟩ := hs
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl'
    obtain ⟨-, rfl, rfl⟩ := h.way_decode hl'.1 hf ho hg hog s0 s1 k1 k2 (ex.symm.trans hs1)
    exact ⟨rfl, f, hg, hog, c1, c2, hs1⟩
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨Ξ', hL⟩, rfl⟩ | ⟨hl0, ⟨⟨-, hB⟩, -⟩ | ⟨-, ht⟩⟩
  · rw [e0] at hL ⊢
    exact .inl ⟨rfl, (live hl hL).2⟩
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact serve_inside h hS hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact serve_inside h hS ⟨hb', hw⟩ hB
  have idle : ∀ {b l}, Leads x b l → (¬ ∃ Ξ, Two.Live n (palette col) Q b (x l) Ξ) → ∀ f, Foll n (x f).1 →
      Own b (x f).1 → Good (palette col) Ξ (x f, col f) := by
    intro b l hl hno f hf ho
    by_contra hg
    obtain ⟨b', hb', ho', q, hq, hqn, hs, -⟩ := hv.transit ((hR _).2 ⟨f, rfl⟩) hf hg
    obtain rfl := own_unique hl.1 hb' (h.onCol hf) ho ho'
    obtain ⟨l', rfl⟩ := (hR q).1 hq
    obtain rfl := h.lead_one hl (j' := l') ⟨hb', wide_of_near hqn⟩
    obtain ⟨g1, g2, -⟩ := (hv.place _ ((hR _).2 ⟨f, rfl⟩) hf).resolve_left hg
    exact hno ⟨Ξ, _, hQ.mem (fne hf), _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩, g1, g2.le⟩
  have hl0' : ¬ ∃ Ξ, Two.Live n (palette col) Q b (x i) Ξ := by rw [← e0]; exact hl0
  have good0 := idle hl hl0'
  have side0 : SideOK n (palette col) Q b ((x i).1, 0) Ξ := by
    refine ⟨fun q hq hqf hqo => ?_, ?_⟩
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      exact good0 g hqf hqo
    · rw [e0]; exact hd hl
  rcases ht with ⟨⟨Ξ₀, hOL⟩, ⟨-, Ξ₁, hJ, ht⟩ | ⟨hno, -⟩⟩ | ⟨hno, ht⟩
  · obtain ⟨r, hr, hro, -⟩ := h.served_ne hb i
    obtain rfl : Ξ = Ξ₁ := sideOK_unique (hQ.mem (fne hr)) (mem_palette col r) hr hro side0 hJ.2
    exact .inr ht
  · -- the other leader is live, and this one can join it
    obtain ⟨b', hb', hbb, q, hq, hn, hL⟩ := id hOL
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, -⟩ := live ⟨hb', wide_of_near hn⟩ hL
    exact absurd ⟨_, hOL, side0⟩ hno
  have goodL : ∀ {b' l}, Leads x b' l → ∀ f, Foll n (x f).1 → Own b' (x f).1 →
      Good (palette col) Ξ (x f, col f) := by
    intro b' l hl'
    by_cases hbb : b' = b
    · subst hbb; exact good0
    · refine idle hl' fun ⟨Ξ', hL⟩ => hno ⟨Ξ', b', hl'.1, hbb, _, hQ.mem fun e' => ?_, h.lead_near hl', hL⟩
      subst e'
      exact hbb (h.lead_base hl' hl)
  have good : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := by
    intro q hq hqf
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    by_contra hg
    obtain ⟨b', hb', ho', -⟩ := hv.transit ((hR _).2 ⟨f, rfl⟩) hqf hg
    obtain ⟨l, hl'⟩ := h.lead_ex hb'
    exact hg (goodL hl' f hqf ho')
  have hsv : Servable n (palette col) Q Ξ := by
    obtain ⟨f, hf, hr⟩ := todo
    exact ⟨good, _, hQ.mem (fne hf), hf, hr⟩
  have flat : ∀ Ξ', ¬ OnePattern n (palette col) Q Ξ' := by
    intro Ξ' hP
    rcases pattern_of_good good hP.1 with ⟨-, hall⟩ | ⟨r, -, hr⟩
    · obtain ⟨q, hq, hqf, hq'⟩ := hsv.2
      exact hq' (hall q hq hqf)
    · obtain ⟨f, f', hf, hf', hc⟩ := hS.two
      exact hc (rk_inj (mem_palette col f) (mem_palette col f')
        ((hr _ (hQ.mem (fne hf)) hf).2.trans (hr _ (hQ.mem (fne hf')) hf').2.symm))
  rcases ht with ⟨⟨Ξ', hR', -⟩, -⟩ | ⟨-, ⟨-, Ξ₂, hs₂, ht⟩ | ⟨hn, -⟩⟩
  · exact absurd hR'.1 (flat Ξ')
  · obtain rfl := servable_unique hsv hs₂
    rcases ht with ⟨-, ht⟩ | ⟨hnr, -⟩
    · exact .inr ht
    · refine absurd ?_ hnr
      unfold Ready
      rw [hT]
      refine ⟨side0, fun b' hb' _ q hq hw => ?_⟩
      obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact ⟨fun q hq hqf _ => good q hq hqf, hd ⟨hb', hw⟩⟩
  · exact absurd ⟨fun ⟨Ξ', hR'⟩ => flat Ξ' hR'.1, Ξ, hsv⟩ hn

/-- **The *Look* of a leader in the service**: it stays while its signal is obeyed; or it goes to the signal point of a
follower that is not on its row; or it goes home from the ray of a follower on its row; or it waits at `(b, Ξ)` and has
nobody left to serve. -/
theorem leader_look {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, OffRow col x Ξ f) (hl : Leads x b i)
    (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) :
    (t = x i ∧ ((∃ g, Obeys col x Ξ b i g) ∨ ∀ f, OffRow col x Ξ f → ¬ Own b (x f).1)) ∨
    ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x i = onWay b Ξ (signalFor col x b Ξ f) s ∧
      ((t = signalFor col x b Ξ f ∧ OffRow col x Ξ f ∧
          (s = 0 → ∀ f', OffRow col x Ξ f' → Own b (x f').1 → |(x f).1 - b| ≤ |(x f').1 - b|)) ∨
        (t = (b, Ξ) ∧ 0 < s ∧ (x f).2 = rowOf col Ξ f)) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b i hl
  rcases leader_go h hS hQ h0 todo hl ht with ⟨e1, hg⟩ | ⟨⟨u0, v0⟩, ⟨-, q, hq, hqt, hfirst, rfl⟩ | ⟨hno, rfl⟩⟩ |
    ⟨hnb, ⟨-, q, hq, hqt, ⟨s', s0', r1, r2⟩, rfl⟩ | ⟨hno, rfl⟩⟩
  · exact .inl ⟨e1, .inl hg⟩
  · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    refine .inr ⟨g, hqt.1, hqt.2.1, 0, le_rfl, zero_le_one, ?_, .inl ⟨rfl, ⟨hqt.1, hqt.2.2⟩, fun _ f' hf' ho' => ?_⟩⟩
    · rw [onWay_zero]; exact Prod.ext u0 (h0.trans v0)
    · rcases hfirst _ (hQ.mem (fne hf'.1)) ⟨hf'.1, ho', hf'.2⟩ with k | ⟨k, -⟩
      · exact k.le
      · exact k.le
  · refine .inl ⟨e0, .inr fun g hg hog => hno ⟨_, hQ.mem (fne hg.1), hg.1, hog, hg.2⟩⟩
  · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    have ex' : x i = onWay b Ξ (signalFor col x b Ξ g) s' := by
      refine Prod.ext ?_ ?_
      · show (x i).1 = b + s' * _
        have : (x i).1 - b = s' * ((signalFor col x b Ξ g).1 - b) := r1
        linarith
      · show (x i).2 = Ξ + s' * _
        have : 0 - Ξ = s' * ((signalFor col x b Ξ g).2 - Ξ) := r2
        linarith
    have hs1 : s' ≤ 1 := by
      have a1 := sqDist_way (col := col) (Ξ := Ξ) h hl.1 hqt.1 hqt.2.1 0 s'
      have a2 := sqDist_way (col := col) (Ξ := Ξ) h hl.1 hf ho 0 s
      rw [onWay_zero, ← ex'] at a1
      rw [onWay_zero, ← ex] at a2
      have : s' ^ 2 = s ^ 2 := by
        have := a1.symm.trans a2
        linear_combination 9 * this
      nlinarith
    exact .inr ⟨g, hqt.1, hqt.2.1, s', s0'.le, hs1, ex', .inl ⟨rfl, ⟨hqt.1, hqt.2.2⟩, fun e1 => absurd e1 s0'.ne'⟩⟩
  · have hs : 0 < s := lt_of_le_of_ne s0 fun e1 => hnb (by
      rw [← e1, onWay_zero] at ex
      exact ⟨congrArg Prod.fst ex, h0.symm.trans (congrArg Prod.snd ex)⟩)
    refine .inr ⟨f, hf, ho, s, s0, s1, ex, .inr ⟨rfl, hs, ?_⟩⟩
    by_contra hr
    refine hno ⟨_, hQ.mem (fne hf), ⟨hf, ho, hr⟩, s, hs, ?_, ?_⟩
    · show (x i).1 - b = s * ((signalFor col x b Ξ f).1 - b)
      rw [ex]; unfold onWay; simp only; ring
    · show 0 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ)
      rw [← h0, ex]; unfold onWay; simp only; ring

/-- **A follower whose leader holds its signal goes down to its row.** -/
theorem foll_go {i l : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0) (hl : Leads x b l)
    (hg : Obeys col x Ξ b l i) (ht : Three.FollowerStep n (palette col) Q (x i).1 t) :
    t = ((x i).1, rowOf col Ξ i) := by
  obtain ⟨hf, ho, c1, c2, ex⟩ := hg
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hv := serving h hS hR ⟨i, hf, c1.ne'⟩
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hin : ∀ q ∈ Q, q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q := fun q hq => Finset.mem_insert_of_mem hq
  have hli : l ≠ i := fun e' => h.not_foll hl (e' ▸ hf)
  have hsig : Signals n (palette col) Q b (x l) Ξ ((x i).1, 0) (rk (palette col) (col i)) := by
    refine ⟨ex, rk_pos (mem_palette col i), rk_le _ _, ho, hf, fun q hq hqf hqo hne => ?_⟩
    obtain ⟨g, hgi, rfl⟩ := (hQ q).1 hq
    obtain ⟨-, ⟨-, hg'⟩ | ⟨-, -, -, b', l', hl', ho', ex', -⟩⟩ := hS.foll g hqf
    · exact hg'
    · exfalso
      obtain rfl := own_unique hl.1 hl'.1 (h.onCol hqf) hqo ho'
      obtain rfl := h.lead_one hl hl'
      rw [ex, ← onWay_one b Ξ (signalFor col x b Ξ i)] at ex'
      exact hgi (h.signal_inj hl.1 hf ho hqf hqo zero_le_one le_rfl ex').2.symm
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨hno, -⟩
  · obtain ⟨b', hb', q, hq, hn, Ξ', k, hs, -, -, rfl⟩ := ht
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have hl' : Leads x b' l' := ⟨hb', wide_of_near hn⟩
    obtain rfl : Ξ' = Ξ := hv.signal_height hb' (hin _ hq) hn (T := ((x i).1, 0)) (h.onCol hf)
      (fun q hq hne => (Finset.mem_insert.1 hq).resolve_left fun e => hne (by rw [e])) hs
    obtain ⟨hs1, k1, k2, hog, -, -⟩ := hs
    obtain ⟨g, hgf, hgo, s, -, s0, s1, -, -, ex', -⟩ := hS.lead b' l' hl'
    obtain ⟨-, rfl, rfl⟩ := h.way_decode hb' hgf hgo hf hog s0 s1 k1 k2 (ex'.symm.trans hs1)
    rfl
  · refine absurd ⟨_, b, hl.1, _, hQ.mem hli, h.lead_near hl, Ξ, _, hsig, ?_, ?_, rfl⟩ hno
    · rw [← h0]; exact c1.le
    · rw [← h0]; exact c2
  · exact absurd ⟨_, b, hl.1, _, hQ.mem hli, h.lead_near hl, Ξ, _, hsig, rfl⟩ hno

/-! ### A *Look* with heights from a fixed level -/

theorem offRow_shift (v : ℝ) (f : Fin n) : OffRow col (lower v x) (Ξ - v) f ↔ OffRow col x Ξ f := by
  unfold OffRow
  refine and_congr Iff.rfl (not_congr ?_)
  rw [rowOf_shift]
  exact sub_left_inj

theorem signal_shift (v : ℝ) (f : Fin n) : signalFor col (lower v x) b (Ξ - v) f =
    ((signalFor col x b Ξ f).1, (signalFor col x b Ξ f).2 - v) := by
  unfold signalFor sig lower
  exact Prod.ext rfl (by simp only; ring)

theorem way_lower (v s : ℝ) (f : Fin n) : onWay b (Ξ - v) (signalFor col (lower v x) b (Ξ - v) f) s =
    ((onWay b Ξ (signalFor col x b Ξ f) s).1, (onWay b Ξ (signalFor col x b Ξ f) s).2 - v) := by
  rw [signal_shift]; unfold onWay
  exact Prod.ext rfl (by simp only; ring)

theorem lower_inj {v : ℝ} {z z' : ℝ × ℝ} (h : ((z.1, z.2 - v) : ℝ × ℝ) = (z'.1, z'.2 - v)) : z = z' :=
  Prod.ext (Prod.ext_iff.1 h).1 (sub_left_inj.1 (Prod.ext_iff.1 h).2)

theorem team_shift (h : Team x col e) (v : ℝ) : Team (lower v x) col e := ⟨h.n5, h.cell, h.two, h.twice⟩

theorem obeys_shift (v : ℝ) {l g : Fin n} : Obeys col (lower v x) (Ξ - v) b l g ↔ Obeys col x Ξ b l g := by
  unfold Obeys
  rw [rowOf_shift, signal_shift]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · exact sub_lt_sub_iff_right v
  · exact sub_le_sub_iff_right v
  · exact ⟨fun h => lower_inj h, fun h => by unfold lower; rw [h]⟩

/-- The points of a *Look*, with heights from a fixed level: robot `i` goes from its place towards `t`. -/
structure Goes (q : ℝ) (x y y' : Fin n → ℝ × ℝ) (i : Fin n) (t : ℝ × ℝ) (β : ℝ) : Prop where
  rest : y i = x i
  zero : 0 ≤ β
  one : β ≤ 1
  way : y' i = partWay (x i) t β
  else_ : ∀ j, j ≠ i → y' j = y j
  far : β = 1 ∨ q ^ 2 ≤ sqDist (x i) (y' i)

theorem Goes.stay {i : Fin n} {t : ℝ × ℝ} (g : Goes q x y y' i t β) (ht : t = x i) : y' = y := by
  funext j
  by_cases hj : j = i
  · rw [hj, g.way, ht, mix_self, g.rest]
  · exact g.else_ j hj

theorem Goes.eq_of_stay {i : Fin n} {t : ℝ × ℝ} (hq : 0 < q) (g : Goes q x y y' i t β) (hy : y' = y) : t = x i := by
  have e1 : y' i = x i := by rw [hy, g.rest]
  rcases g.far with h | h
  · rw [g.way, h] at e1
    rw [← e1]; unfold partWay; simp
  · rw [e1] at h; unfold sqDist at h; nlinarith [pow_pos hq 2]

/-- The grid rules of the third revision send robot `i` from the places `x` to `t`, heights from a fixed level. -/
def UnitDest (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (t : ℝ × ℝ) : Prop :=
  ∃ (Q : GridView m) (σ : ℝ) (s : ℝ × ℝ), (σ = 1 ∨ σ = -1) ∧ Sight (lower (x i).2 x) col i Q ∧
    Three.GridStep σ n (palette col) Q (x i).1 s ∧ t = (s.1, s.2 + (x i).2)

theorem UnitLook.dest {i : Fin n} (hu : UnitLook col q x y y' i) : ∃ t β, Goes q x y y' i t β ∧ UnitDest col x i t := by
  obtain ⟨Q, σ, β, s, h1, hσ, b0, b1, hQ, hs, hw, hne, hf⟩ := hu
  exact ⟨_, β, ⟨h1, b0, b1, hw, hne, hf⟩, Q, σ, s, hσ, hQ, hs, rfl⟩

/-- The destination of a leader in the service. -/
theorem serve_dest_lead {i : Fin n} {t : ℝ × ℝ} (h : Team x col e) (hS : Serve col x y Ξ)
    (todo : ∃ f, OffRow col x Ξ f) (hl : Leads x b i) (hu : UnitDest col x i t) :
    (t = x i ∧ ((∃ g, Obeys col x Ξ b i g) ∨ ∀ f, OffRow col x Ξ f → ¬ Own b (x f).1)) ∨
    ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x i = onWay b Ξ (signalFor col x b Ξ f) s ∧
      ((t = signalFor col x b Ξ f ∧ OffRow col x Ξ f ∧
          (s = 0 → ∀ f', OffRow col x Ξ f' → Own b (x f').1 → |(x f).1 - b| ≤ |(x f').1 - b|)) ∨
        (t = (b, Ξ) ∧ 0 < s ∧ (x f).2 = rowOf col Ξ f)) := by
  obtain ⟨Q, σ, s, hσ, hQ, hs, rfl⟩ := hu
  have hT := team_shift h (x i).2
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hl' : Leads (lower (x i).2 x) b i := hl
  rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hin b hl.1)
  obtain rfl := h.lead_base (b := b') ⟨hb', hw'⟩ hl
  have back : ∀ {z : ℝ × ℝ}, s = (z.1, z.2 - (x i).2) → ((s.1, s.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  rcases leader_look hT (serve_shift (x i).2 hS) hQ h0 (todo.imp fun f hf => (offRow_shift _ f).2 hf) hl' hs with
    ⟨e1, e2⟩ | ⟨f, hf, ho, s', s0, s1, ex, ht⟩
  · refine .inl ⟨back e1, e2.imp (fun ⟨g, hg⟩ => ⟨g, (obeys_shift _).1 hg⟩) fun hx f hf => hx f ((offRow_shift _ f).2 hf)⟩
  · refine .inr ⟨f, hf, ho, s', s0, s1, lower_inj (v := (x i).2) (by rw [way_lower] at ex; exact ex), ?_⟩
    refine ht.imp (fun ⟨a, c, d⟩ => ⟨back (a.trans (signal_shift _ f)), (offRow_shift _ f).1 c,
      fun e' f' hf' ho' => d e' f' ((offRow_shift _ f').2 hf') ho'⟩) fun ⟨a, c, d⟩ => ⟨back a, c, ?_⟩
    rw [rowOf_shift] at d
    exact sub_left_inj.1 d

/-- The destination of a follower in the service. -/
theorem serve_dest_foll {i : Fin n} {t : ℝ × ℝ} (h : Team x col e) (hS : Serve col x y Ξ)
    (todo : ∃ f, OffRow col x Ξ f) (hfo : Foll n (x i).1) (hu : UnitDest col x i t) :
    (t = x i ∨ t = ((x i).1, rowOf col Ξ i)) ∧
      ∀ b l, Leads x b l → Obeys col x Ξ b l i → t = ((x i).1, rowOf col Ξ i) := by
  obtain ⟨Q, σ, s, hσ, hQ, hs, rfl⟩ := hu
  have hT := team_shift h (x i).2
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  rcases hs with ⟨-, hs⟩ | ⟨-, b', hb', hw', -⟩
  swap
  · exact absurd hfo (h.not_foll ⟨hb', hw'⟩)
  have back : ∀ {z : ℝ × ℝ}, s = (z.1, z.2 - (x i).2) → ((s.1, s.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have row_ : ∀ {s : ℝ × ℝ}, s = ((lower (x i).2 x i).1, rowOf col (Ξ - (x i).2) i) →
      s = ((x i).1, rowOf col Ξ i - (x i).2) := fun e' => by rw [e', rowOf_shift]; rfl
  constructor
  · rcases serve_foll_dest hT (serve_shift (x i).2 hS) hQ h0 (todo.imp fun f hf => (offRow_shift _ f).2 hf) hfo hs with
      e1 | ⟨e1, -⟩
    · exact .inl (back e1)
    · exact .inr (back (z := ((x i).1, rowOf col Ξ i)) (row_ e1))
  · intro b l hl hg
    exact back (z := ((x i).1, rowOf col Ξ i))
      (row_ (foll_go hT (serve_shift (x i).2 hS) hQ h0 (l := l) (b := b) hl ((obeys_shift _).2 hg) hs))

/-- The *Look* of a leader in the service. -/
theorem serve_look_lead {i : Fin n} (h : Team x col e) (hS : Serve col x y Ξ) (todo : ∃ f, OffRow col x Ξ f)
    (hl : Leads x b i) (hu : UnitLook col q x y y' i) : ∃ t β, Goes q x y y' i t β ∧
    ((t = x i ∧ ((∃ g, Obeys col x Ξ b i g) ∨ ∀ f, OffRow col x Ξ f → ¬ Own b (x f).1)) ∨
    ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x i = onWay b Ξ (signalFor col x b Ξ f) s ∧
      ((t = signalFor col x b Ξ f ∧ OffRow col x Ξ f) ∨ (t = (b, Ξ) ∧ 0 < s ∧ (x f).2 = rowOf col Ξ f))) := by
  obtain ⟨t, β, g, hd⟩ := hu.dest
  refine ⟨t, β, g, (serve_dest_lead h hS todo hl hd).imp id ?_⟩
  rintro ⟨f, hf, ho, s, s0, s1, ex, ht⟩
  exact ⟨f, hf, ho, s, s0, s1, ex, ht.imp (fun a => ⟨a.1, a.2.1⟩) id⟩

/-- The *Look* of a follower in the service. -/
theorem serve_look_foll {i : Fin n} (h : Team x col e) (hS : Serve col x y Ξ) (todo : ∃ f, OffRow col x Ξ f)
    (hfo : Foll n (x i).1) (hu : UnitLook col q x y y' i) : ∃ t β, Goes q x y y' i t β ∧
    (t = x i ∨ t = ((x i).1, rowOf col Ξ i)) ∧
      ∀ b l, Leads x b l → Obeys col x Ξ b l i → t = ((x i).1, rowOf col Ξ i) := by
  obtain ⟨t, β, g, hd⟩ := hu.dest
  exact ⟨t, β, g, serve_dest_foll h hS todo hfo hd⟩

/-- If all robots are at their targets, an unserved follower is not above `Ξ` and above its row. -/
theorem rest_height (hS : Serve col x y Ξ) {f : Fin n} (hf : OffRow col x Ξ f) :
    rowOf col Ξ f < (x f).2 ∧ (x f).2 ≤ Ξ := by
  have := rowOf_le col Ξ f
  rcases (hS.foll f hf.1).2 with ⟨-, a | a⟩ | ⟨c1, c2, c3, -⟩
  · rw [a]; constructor <;> linarith
  · exact absurd a hf.2
  · exact ⟨lt_of_le_of_ne (c1.trans c2) hf.2.symm, c3⟩

/-- A leader counts only its own target. -/
theorem leadServe_same {l : Fin n} (hl : y' l = y l) : leadServe q col x y' Ξ b l = leadServe q col x y Ξ b l := by
  have key : GoesOut col x y' Ξ b l ↔ GoesOut col x y Ξ b l := by unfold GoesOut; rw [hl]
  unfold leadServe
  simp only [key, hl]

/-- **The service, a *Look***: nobody gets a new target, or the potential drops. -/
theorem serve_event_look {i : Fin n} (hq : 0 < q) (h : Team x col e) (hS : Serve col x y Ξ)
    (todo : ∃ f, OffRow col x Ξ f) (hu : UnitLook col q x y y' i) :
    y' = y ∨ servePot q col x y' Ξ < servePot q col x y Ξ := by
  -- only the terms of robot `i` change
  have only_ : y i = x i → (∀ j, j ≠ i → y' j = y j) →
      follServe q col x y' Ξ i + overLeads x (leadServe q col x y' Ξ) i + 2 ≤
        follServe q col x y Ξ i + overLeads x (leadServe q col x y Ξ) i →
      servePot q col x y' Ξ < servePot q col x y Ξ := by
    intro hr hne hlt
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj
        have a : pend x y' j ≤ 1 := by unfold pend; split_ifs <;> omega
        omega
      · refine le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
        · unfold follServe; rw [hne j hj]
        · exact overLeads_congr h h fun b _ => leadServe_same (hne j hj)
        · unfold pend; rw [hne j hj]
    · have a : pend x y' i ≤ 1 := by unfold pend; split_ifs <;> omega
      omega
  rcases h.foll_or i with hf | ⟨b, hl⟩
  · obtain ⟨t, β, g, ht, -⟩ := serve_look_foll h hS todo hf hu
    rcases ht with ht | ht
    · exact .inl (g.stay ht)
    by_cases hr : (x i).2 = rowOf col Ξ i
    · exact .inl (g.stay (by rw [ht, ← hr]))
    right
    have ho : OffRow col x Ξ i := ⟨hf, hr⟩
    obtain ⟨c1, c2⟩ := rest_height hS ho
    refine only_ g.rest g.else_ ?_
    rw [overLeads_foll h hf, overLeads_foll h hf]
    unfold follServe
    rw [ite_eq_left ho, ite_eq_left ho, g.rest]
    have e2 : (y' i).2 = (x i).2 + β * (rowOf col Ξ i - (x i).2) := by rw [g.way, ht]; rfl
    have e1 : (y' i).1 = (x i).1 := by rw [g.way, ht]; unfold partWay; simp
    have := need_drop (q := q) (d := (x i).2 - rowOf col Ξ i) (d' := (y' i).2 - rowOf col Ξ i) hq (by linarith) (by
      rcases g.far with hβ | hd
      · left; rw [e2, hβ]; linarith
      · right
        unfold sqDist at hd
        rw [e1, sub_self, zero_pow two_ne_zero, zero_add,
          show ((y' i).2 - (x i).2) ^ 2 = ((x i).2 - (y' i).2) ^ 2 by ring] at hd
        have := le_of_sq (by rw [e2]; nlinarith [g.zero]) hd
        linarith)
    omega
  · obtain ⟨t, β, g, ht⟩ := serve_look_lead h hS todo hl hu
    rcases ht with ⟨ht, -⟩ | ⟨f, hf, ho, s, s0, s1, ex, ht⟩
    · exact .inl (g.stay ht)
    have hnf : ∀ z, follServe q col x z Ξ i = 0 := fun z => ite_eq_right fun hx => h.not_foll hl hx.1
    have b0 := g.zero
    have b1 := g.one
    rcases ht with ⟨ht, hoff⟩ | ⟨ht, hs, hrow⟩
    · -- on the way out
      have ey : y' i = onWay b Ξ (signalFor col x b Ξ f) (s + β * (1 - s)) := by
        rw [g.way, ← mix_onWay, ← ex, onWay_one, ht]
      by_cases hs1 : s = 1
      · left; refine g.stay ?_
        rw [ht, ex, hs1, onWay_one]
      have hs1 : s < 1 := lt_of_le_of_ne s1 hs1
      by_cases hs' : s + β * (1 - s) = s
      · left; funext j
        by_cases hj : j = i
        · rw [hj, ey, hs', ← ex, g.rest]
        · exact g.else_ j hj
      right
      have hβ : 0 < β := lt_of_le_of_ne b0 fun e' => hs' (by rw [← e']; ring)
      have p0 : 0 < s + β * (1 - s) := by nlinarith
      have p1 : s + β * (1 - s) ≤ 1 := by nlinarith
      refine only_ g.rest g.else_ ?_
      rw [hnf, hnf, overLeads_eq h hl, overLeads_eq h hl]
      have out' : GoesOut col x y' Ξ b i := ⟨f, hoff, ho, _, p0, p1, ey⟩
      unfold leadServe
      rw [ite_eq_left out', ey, away_way h hl.1 hf ho p0.le p1, g.rest, ex, away_way h hl.1 hf ho s0 s1]
      have dr := need_drop (q := q) (d := 1 / 3 - s / 3) (d' := 1 / 3 - (s + β * (1 - s)) / 3) hq (by linarith) (by
        rcases g.far with hβ | hd
        · left; rw [hβ]; linarith
        · right
          rw [ey, ex, sqDist_way h hl.1 hf ho] at hd
          have := le_of_sq (by nlinarith) hd
          linarith)
      split_ifs
      · omega
      · have := need_mono hq (show 1 / 3 - s / 3 ≤ 1 / 3 by linarith)
        omega
    · -- on the way home
      right
      have ey : y' i = onWay b Ξ (signalFor col x b Ξ f) (s + β * (0 - s)) := by
        rw [g.way, ← mix_onWay, ← ex, onWay_zero, ht]
      have p0 : 0 ≤ s + β * (0 - s) := by nlinarith
      have p1 : s + β * (0 - s) ≤ 1 := by nlinarith
      have no : ∀ z : Fin n → ℝ × ℝ, ∀ s' : ℝ, 0 ≤ s' → s' ≤ 1 → z i = onWay b Ξ (signalFor col x b Ξ f) s' →
          ¬ GoesOut col x z Ξ b i := by
        rintro z s' h0 h1 ez ⟨f', hf', ho', s₁, h0', h1', ez'⟩
        obtain ⟨-, rfl⟩ := ray_one h hl.1 hf'.1 ho' hf ho h0' h1' h0 h1 (ez'.symm.trans ez)
        exact hf'.2 hrow
      refine only_ g.rest g.else_ ?_
      rw [hnf, hnf, overLeads_eq h hl, overLeads_eq h hl]
      unfold leadServe
      rw [ite_eq_right (no y' _ p0 p1 ey), ite_eq_right (no y s s0 s1 (g.rest.trans ex)), ey,
        away_way h hl.1 hf ho p0 p1, g.rest, ex, away_way h hl.1 hf ho s0 s1]
      have dr := need_drop (q := q) (d := s / 3) (d' := (s + β * (0 - s)) / 3) hq (by linarith) (by
        rcases g.far with hβ | hd
        · left; rw [hβ]; linarith
        · right
          rw [ey, ex, sqDist_way h hl.1 hf ho,
            show ((s + β * (0 - s) - s) / 3) ^ 2 = ((s - (s + β * (0 - s))) / 3) ^ 2 by ring] at hd
          have := le_of_sq (by nlinarith) hd
          linarith)
      omega

/-- **No deadlock in the service**: if all robots are at their targets and a follower is not on its row, some robot gets
a new target when it looks. -/
theorem serve_moves (hq : 0 < q) (h : Team x col e) (hS : Serve col x y Ξ) (todo : ∃ f, OffRow col x Ξ f)
    (hall : ∀ i, UnitLook col q x y y i) : False := by
  obtain ⟨f, hf⟩ := id todo
  obtain ⟨b, hb⟩ := Team.base_ex n
  -- the base of `f`
  obtain ⟨b, hb, ho⟩ : ∃ b, Base n b ∧ Own b (x f).1 := by
    by_cases hno : Odd n
    · exact ⟨b, hb, Team.not_own_odd hno hb _⟩
    · have a1 := (base_even hno).2 (.inl rfl : half n = half n ∨ half n = -half n)
      have a2 := (base_even hno).2 (.inr rfl : -half n = half n ∨ -half n = -half n)
      rcases le_total 0 ((x f).1 * half n) with c | c
      · exact ⟨_, a1, c⟩
      · exact ⟨_, a2, by unfold Own; linarith⟩
  obtain ⟨l, hl⟩ := h.lead_ex hb
  have go : ∀ g, OffRow col x Ξ g → Own b (x g).1 → x l = signalFor col x b Ξ g → False := by
    intro g hg hog ex
    obtain ⟨c1, c2⟩ := rest_height hS hg
    obtain ⟨t, β, u, -, ht⟩ := serve_look_foll h hS todo hg.1 (hall g)
    have e1 := ht b l hl ⟨hg.1, hog, c1, c2, ex⟩
    rw [u.eq_of_stay hq rfl] at e1
    exact hg.2 (congrArg Prod.snd e1)
  obtain ⟨t, β, u, ht⟩ := serve_look_lead h hS todo hl (hall l)
  have et := u.eq_of_stay hq rfl
  rcases ht with ⟨-, ⟨g, hg⟩ | hno⟩ | ⟨g, hg, hog, s, s0, s1, ex, ⟨e1, hoff⟩ | ⟨e1, hs, -⟩⟩
  · exact go g ⟨hg.1, hg.2.2.1.ne'⟩ hg.2.1 hg.2.2.2.2
  · exact hno f hf ho
  · exact go g hoff hog (et.symm.trans e1)
  · obtain ⟨-, -, -, -, -, a, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hg hog s0 s1
    exact hs.ne' (a (by rw [← ex, ← et, e1]))

/-- The size of the potential of the service. -/
theorem servePot_le (hq : 0 < q) (h : Team x col e) (hS : Serve col x y Ξ) : servePot q col x y Ξ ≤
    n * (8 * need q (1 / 3) + 4 + 2 * need q ((palette col).card + 1 / 2)) + 2 * (4 * need q (1 / 3) + 2) + n := by
  unfold servePot
  simp only [Finset.sum_add_distrib]
  have a1 : ∑ i, follServe q col x y Ξ i ≤ n * (8 * need q (1 / 3) + 4 + 2 * need q ((palette col).card + 1 / 2)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    unfold follServe
    split_ifs with ho
    · have : (y i).2 - rowOf col Ξ i ≤ (palette col).card + 1 / 2 := by
        have := row_card_le_rowOf col Ξ i
        have hr := rowOf_le col Ξ i
        have hy : (y i).2 ≤ Ξ := by
          rcases (hS.foll i ho.1).2 with ⟨a, b | b⟩ | ⟨-, c2, c3, -⟩
          · rw [a, b]
          · rw [a, b]; linarith
          · exact c2.trans c3
        unfold row at this; linarith
      have := need_mono hq this
      omega
    · exact Nat.zero_le _
  have a2 := overLeads_sum h (F := leadServe q col x y Ξ) fun b i hl => leadServe_le hq h hS hl
  have a3 : ∑ i, pend x y i ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    unfold pend; split_ifs <;> omega
  omega

/-! ### The final phase: what the rules do -/

/-- **A leader in the final phase follows the rule LAST SIGNAL.** -/
theorem finish_lead_go {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hl : Leads x b i) (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) :
    CallStep n (palette col) Q b (x i).1 Ξ t := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  obtain ⟨hRd, hL⟩ := finish_reading h hF (Q := Q) (fun q hq => by obtain ⟨j, -, hj⟩ := (hQ q).1 hq; exact ⟨j, hj⟩)
    (fun f hf => hQ.mem (fne hf)) (by
      by_cases ho : Odd n
      · exact .inl ho
      right
      have hbb : -b ≠ b := by
        have hr : (5 : ℝ) ≤ n := by exact_mod_cast h.n5
        have hh : half n = ((n : ℝ) - 1) / 2 := rfl
        rcases (base_even ho).1 hl.1 with e' | e' <;> rw [e', hh] <;> intro e' <;> linarith
      have hb' : Base n (-b) := (base_neg n b).2 hl.1
      obtain ⟨l, hl'⟩ := h.lead_ex hb'
      exact ⟨-b, hb', _, hQ.mem (fun e' => hbb (h.lead_base (e' ▸ hl') hl)), h.lead_near hl'⟩)
  have nolive : ∀ {b l}, Leads x b l → ∀ Ξ', ¬ Two.Live n (palette col) Q b (x l) Ξ' := by
    rintro b l hl' Ξ' ⟨q, hq, k, hs, c1, -⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, rfl, hr⟩ := finish_signal h hF hl' hs fun r hr _ => hQ.mem (fne hr)
    exact absurd hr c1.ne'
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨Ξ', hLv⟩, -⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨⟨Ξ', b', hb', -, q, hq, hn, hLv⟩, -⟩ | ⟨-, ht⟩⟩⟩
  · rw [e0] at hLv; exact absurd hLv (nolive hl Ξ')
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact finish_inside h hF hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact finish_inside h hF ⟨hb', hw⟩ hB
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    exact absurd hLv (nolive ⟨hb', wide_of_near hn⟩ Ξ')
  rcases ht with ⟨-, Ξ', ⟨hR', -⟩, ht⟩ | ⟨hno, -⟩
  · obtain rfl := reading_unique hRd hR'
    exact ht
  · exact absurd ⟨Ξ, hRd, hL⟩ hno

/-- **A follower in the final phase, while all leaders are on their base columns, follows the rule LAST SIGNAL.** -/
theorem finish_foll_go {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hf : Foll n (x i).1) (ht : Three.FollowerStep n (palette col) Q (x i).1 t) :
    Legit n (palette col) (insert (((x i).1, 0), col i) Q) Ξ ∧
      Reply n (palette col) (insert (((x i).1, 0), col i) Q) (x i).1 (col i) Ξ t := by
  have hR := hQ.all h0
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  obtain ⟨b, hb⟩ := Team.base_ex n
  obtain ⟨l, hl⟩ := h.lead_ex hb
  obtain ⟨hRd, hL⟩ := finish_reading h hF (Q := insert (((x i).1, 0), col i) Q) (fun q hq => (hR q).1 hq)
    (fun f _ => (hR _).2 ⟨f, rfl⟩) (.inr ⟨b, hb, _, (hR _).2 ⟨l, rfl⟩, h.lead_near hl⟩)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨⟨b', hb', q, hq, hw, hne⟩, -⟩ | ⟨-, ⟨-, c', hc', Ξ', hR', hS⟩ | ⟨hno, -⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, Ξ', k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    obtain ⟨σ', a, d, hσ, ha, -, -, -, e'⟩ := sig_form hb' (h.onCol hg) hog hg k1 k2
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : x l' = _ := hs1
    rw [hs1, e' Ξ'] at h1
    have h1 : b' + σ' * a = b' := h1
    rcases hσ with rfl | rfl <;> linarith
  · obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    exact absurd (home b' l' ⟨hb', hw⟩) hne
  · have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hg : GridFacts n (palette col) Q (x i).1 := by
      refine ⟨h.n5, fun q hq => ?_, ⟨e i, (e i).isLt, h.cell i⟩, fun q hq q' hq' k hk hk' => ?_, fun k hk => ?_⟩
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        exact ⟨e j, (e j).isLt, h.cell j⟩
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        obtain ⟨j', -, rfl⟩ := (hQ q').1 hq'
        rw [e.injective (Fin.ext (((h.cell j).index hk.near).trans ((h.cell j').index hk'.near).symm))]
      · have hc := h.cell (e.symm ⟨k, hk⟩)
        rw [Equiv.apply_symm_apply] at hc
        by_cases hj : e.symm ⟨k, hk⟩ = i
        · rw [hj] at hc; exact .inl hc
        · exact .inr ⟨_, hQ.mem hj, hc⟩
    obtain ⟨rfl, rfl⟩ := reading_colour hg hu.foll hc' (mem_palette col i) hR' hRd
    exact ⟨hL, hS⟩
  · exact absurd ⟨col i, mem_palette col i, Ξ, hRd⟩ hno

/-- The leader `l` with base `b` is not done, and `f` is a follower that has to call it. -/
def Wanted (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l f : Fin n) : Prop :=
  Leads x b l ∧ Caller col x b l f ∧ ¬ LeadDone col x y Ξ b l

/-- A leader of a colour before that of `f`, which some follower has, is not done. -/
def Earlier (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (f : Fin n) : Prop :=
  ∃ b l, Leads x b l ∧ (∃ g, Foll n (x g).1 ∧ col g = col l) ∧ col l < col f ∧ ¬ LeadDone col x y Ξ b l

/-- **The call that the follower `f` has to give now**: `1/4` down for the leader of its half, `1/4` up for the other one,
nothing while a leader of an earlier colour is not done or if nobody has to be called. -/
def call (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (f : Fin n) : ℝ :=
  if Earlier col x y Ξ f then 0
  else if ∃ b l, Wanted col x y Ξ b l f ∧ Own b (x f).1 then -(1 / 4)
  else if ∃ b l, Wanted col x y Ξ b l f then 1 / 4 else 0

theorem call_abs (f : Fin n) : |call col x y Ξ f| ≤ 1 / 4 := by
  unfold call
  split_ifs
  · rw [abs_zero]; norm_num
  · rw [abs_neg, abs_of_pos (by norm_num)]
  · rw [abs_of_pos (by norm_num)]
  · rw [abs_zero]; norm_num

/-- In the final phase, if one leader has a colour that some follower has, a leader is done as soon as it is at the height
of its row. -/
theorem not_done_iff (h : Team x col e) (hF : Finish col x y Ξ) {l : Fin n} (hl : Leads x b l)
    (hp : ∃ g, Foll n (x g).1 ∧ col g = col l) : ¬ LeadDone col x y Ξ b l ↔ (x l).2 ≠ rowOf col Ξ l :=
  ⟨fun hd hr => hd (done_of_row h hF hl hr hp), fun hr hd => hr (by rw [hd.2.1])⟩

/-- **The *Look* of a follower in the final phase**, all leaders on their base columns (heights from the robot): it stays
because a leader is between the rows or a follower of another colour is off its row, or it goes to the call it has to
give. -/
theorem finish_foll_look {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hf : Foll n (x i).1) (ht : Three.FollowerStep n (palette col) Q (x i).1 t) :
    t = ((x i).1, rowOf col Ξ i + call col x y Ξ i) ∨
      (t = x i ∧ (∃ b l, Wanted col x y Ξ b l i) ∧ ¬ Earlier col x y Ξ i ∧
        ¬ ((∀ b l, Leads x b l → (x l).2 = Ξ ∨ LeadDone col x y Ξ b l) ∧
          ∀ f, Foll n (x f).1 → col f ≠ col i → (x f).2 = rowOf col Ξ f)) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  obtain ⟨hL, hS⟩ := finish_foll_go h hF hQ h0 home hf ht
  have needs : ∀ b, Needs n (palette col) (insert (((x i).1, 0), col i) Q) Ξ (x i).1 (col i) b ↔
      ∃ l, Wanted col x y Ξ b l i := by
    intro b
    constructor
    · rintro ⟨hb, hcl, q, hq, q1, q2, q3⟩
      obtain ⟨l, rfl⟩ := (hR q).1 hq
      have q2 : col l = col i := q2
      have hl : Leads x b l := ⟨hb, wide_of_near (by
        rw [show (x l).1 = b from q1]; unfold Near; rw [sub_self, abs_zero]; norm_num)⟩
      refine ⟨l, hl, ⟨hf, q2.symm, fun f' hf' hc => ?_⟩, ?_⟩
      · exact hcl _ ((hR _).2 ⟨f', rfl⟩) hf' (hc.trans q2)
      · rw [not_done_iff h hF hl ⟨i, hf, q2.symm⟩]
        unfold rowOf; rw [q2]; exact q3
    · rintro ⟨l, hl, hc, hr⟩
      rw [not_done_iff h hF hl ⟨i, hf, hc.2.1⟩] at hr
      refine ⟨hl.1, fun q hq hqf hqc => ?_, _, (hR _).2 ⟨l, rfl⟩, home b l hl, hc.2.1.symm, ?_⟩
      · obtain ⟨f', rfl⟩ := (hR q).1 hq
        exact hc.2.2 f' hqf (hqc.trans hc.2.1)
      · rw [hc.2.1]; exact hr
  have lower_ : Earlier col x y Ξ i → LowerOff n (palette col) (insert (((x i).1, 0), col i) Q) Ξ (col i) := by
    rintro ⟨b, l, hl, hp, hc, hd⟩
    exact ⟨b, hl.1, _, (hR _).2 ⟨l, rfl⟩, h.lead_near hl, hc, (not_done_iff h hF hl hp).1 hd⟩
  have lower' : (∃ b l, Wanted col x y Ξ b l i) → LowerOff n (palette col) (insert (((x i).1, 0), col i) Q) Ξ (col i) →
      Earlier col x y Ξ i := by
    rintro ⟨b, l, hl, hc, -⟩ ⟨b₁, hb₁, q, hq, hn, q2, q3⟩
    obtain ⟨l₁, rfl⟩ := (hR q).1 hq
    have hl₁ : Leads x b₁ l₁ := ⟨hb₁, wide_of_near hn⟩
    have hp := present h hl hf hc.2.1 hl₁
    exact ⟨b₁, l₁, hl₁, hp, q2, (not_done_iff h hF hl₁ hp).2 q3⟩
  rcases hS with ⟨⟨-, hx⟩, -⟩ | ⟨-, ⟨⟨⟨b₀, hN⟩, hlow⟩, hS⟩ | ⟨hno, ht⟩⟩
  · exact absurd hL hx
  · obtain ⟨l₀, hW⟩ := (needs b₀).1 hN
    have hE : ¬ Earlier col x y Ξ i := fun hE => hlow (lower_ hE)
    rcases hS with ⟨-, ⟨⟨b, hN', ho⟩, rfl⟩ | ⟨hno, rfl⟩⟩ | ⟨hns, rfl⟩
    · left
      obtain ⟨l, hW'⟩ := (needs b).1 hN'
      unfold call
      rw [ite_eq_right hE, ite_eq_left ⟨b, l, hW', ho⟩]; rfl
    · left
      unfold call
      rw [ite_eq_right hE, ite_eq_right fun ⟨b, l, hW', ho⟩ => hno ⟨b, (needs b).2 ⟨l, hW'⟩, ho⟩,
        ite_eq_left ⟨b₀, l₀, hW⟩]; rfl
    · refine .inr ⟨e0, ⟨b₀, l₀, hW⟩, hE, fun ⟨h1, h2⟩ => hns ⟨fun b hb q hq hn => ?_, fun q hq hqf hqc => ?_⟩⟩
      · obtain ⟨l, rfl⟩ := (hR q).1 hq
        have hl : Leads x b l := ⟨hb, wide_of_near hn⟩
        refine ⟨home b l hl, (h1 b l hl).imp id fun hd => ⟨rk (palette col) (col l), rk_pos (mem_palette col l),
          rk_le _ _, ?_⟩⟩
        show (x l).2 = _
        rw [hd.2.1]; rfl
      · obtain ⟨f, rfl⟩ := (hR q).1 hq
        exact h2 f hqf hqc
  · left
    have : call col x y Ξ i = 0 := by
      unfold call
      by_cases hE : Earlier col x y Ξ i
      · rw [ite_eq_left hE]
      · have hW : ¬ ∃ b l, Wanted col x y Ξ b l i := fun ⟨b, l, hW⟩ =>
          hno ⟨⟨b, (needs b).2 ⟨l, hW⟩⟩, fun hx => hE (lower' ⟨b, l, hW⟩ hx)⟩
        rw [ite_eq_right hE, ite_eq_right fun ⟨b, l, hW', _⟩ => hW ⟨b, l, hW'⟩, ite_eq_right hW]
    rw [this, add_zero]; exact ht

/-- **A complete call moves the leader** (heights from the robot). -/
theorem finish_called {i f : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hl : Leads x b i) (hx : (x i).1 = b) (hc : Caller col x b i f) (hg : |gap col x Ξ f| = 1 / 4)
    (hto : Towards x b f (gap col x Ξ f)) (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) :
    t = (b, rowOf col Ξ i) := by
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hab : ¬ Absent n Q b := by
    rintro ⟨b', hb', -, q, hq, hn, hab⟩
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨g, hg, hgc⟩ := present h hl hc.1 hc.2.1 (l := l) ⟨hb', wide_of_near hn⟩
    exact hab _ (hQ.mem (fne hg)) hg hgc
  have called : ∀ k, Called n (palette col) Q b Ξ k → k = rk (palette col) (col i) := by
    rintro k ⟨q, hq, hqf, rfl, hc'⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    have h1 : gap col x Ξ g ≠ 0 := by
      rcases hc' with ⟨-, eg⟩ | ⟨-, eg⟩
      · have eg : gap col x Ξ g = -(1 / 4) := eg
        rw [eg]; norm_num
      · have eg : gap col x Ξ g = 1 / 4 := eg
        rw [eg]; norm_num
    have h2 : gap col x Ξ f ≠ 0 := fun e' => by rw [e', abs_zero] at hg; norm_num at hg
    have : col g = col f := (hF.order f hc.1 (.inl h2)).1 g hqf (.inl h1)
    show rk (palette col) (col g) = _
    rw [this, hc.2.1]
  have hk : Called n (palette col) Q b Ξ (rk (palette col) (col i)) := by
    refine ⟨_, hQ.mem (fne hc.1), hc.1, by rw [← hc.2.1], ?_⟩
    rcases hto with ⟨p, o⟩ | ⟨p, o⟩
    · rw [abs_of_neg p] at hg
      exact .inl ⟨o, by show gap col x Ξ f = _; linarith⟩
    · rw [abs_of_pos p] at hg
      exact .inr ⟨o, hg⟩
  rcases finish_lead_go h hF hQ h0 hl ht with ⟨hc', -⟩ | ⟨-, ⟨-, k, hk', rfl⟩ | ⟨hno, -⟩⟩
  · exact (hc'.elim (fun h => h hx) hab).elim
  · rw [called k hk']; rfl
  · exact absurd ⟨_, hk, called⟩ hno

/-- **A leader off its base column, or whose colour no follower has, goes to `(b, Ξ)`** (heights from the robot). -/
theorem finish_goes_home {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0) (hl : Leads x b i)
    (hx : (x i).1 ≠ b ∨ ∀ f, Foll n (x f).1 → col f ≠ col i)
    (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) : t = (b, Ξ) := by
  rcases finish_lead_go h hF hQ h0 hl ht with ⟨-, e'⟩ | ⟨hno, -⟩
  · exact e'
  · refine absurd ?_ hno
    refine hx.imp id fun hab => ?_
    obtain ⟨j, hj, hjc⟩ := h.twice i
    rcases h.foll_or j with hf | ⟨b', hl'⟩
    · exact absurd hjc (hab j hf)
    · refine ⟨b', hl'.1, fun e' => hj (h.lead_one (e' ▸ hl') hl), _, hQ.mem hj, h.lead_near hl', fun q hq hqf => ?_⟩
      obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      show col g ≠ col j
      rw [hjc]; exact hab g hqf

/-! ### The final phase with heights from a fixed level -/

theorem leadDone_shift (v : ℝ) (l : Fin n) :
    LeadDone col (lower v x) (lower v y) (Ξ - v) b l ↔ LeadDone col x y Ξ b l := by
  unfold LeadDone
  rw [rowOf_shift]
  refine and_congr Iff.rfl (and_congr ⟨fun h => lower_inj h, fun h => by unfold lower; rw [h]⟩
    ⟨fun h => lower_inj h, fun h => by unfold lower; rw [h]⟩)

theorem wanted_shift (v : ℝ) (l f : Fin n) :
    Wanted col (lower v x) (lower v y) (Ξ - v) b l f ↔ Wanted col x y Ξ b l f := by
  unfold Wanted; rw [leadDone_shift]; exact Iff.rfl

theorem earlier_shift (v : ℝ) (f : Fin n) :
    Earlier col (lower v x) (lower v y) (Ξ - v) f ↔ Earlier col x y Ξ f := by
  unfold Earlier; simp only [leadDone_shift]; exact Iff.rfl

theorem call_shift (v : ℝ) (f : Fin n) : call col (lower v x) (lower v y) (Ξ - v) f = call col x y Ξ f := by
  have e1 : (lower v x f).1 = (x f).1 := rfl
  unfold call
  simp only [wanted_shift, earlier_shift, e1]

/-- The *Look* of a follower in the final phase. -/
theorem finish_look_foll {i : Fin n} (h : Team x col e) (hF : Finish col x y Ξ) (hfo : Foll n (x i).1)
    (hu : UnitLook col q x y y' i) : ∃ t β, Goes q x y y' i t β ∧
    (t = x i ∨ t = ((x i).1, rowOf col Ξ i + call col x y Ξ i)) ∧
    ((∀ b l, Leads x b l → (x l).1 = b) → t = ((x i).1, rowOf col Ξ i + call col x y Ξ i) ∨
      (∃ b l, Wanted col x y Ξ b l i) ∧ ¬ Earlier col x y Ξ i ∧
        ¬ ((∀ b l, Leads x b l → (x l).2 = Ξ ∨ LeadDone col x y Ξ b l) ∧
          ∀ f, Foll n (x f).1 → col f ≠ col i → (x f).2 = rowOf col Ξ f)) := by
  obtain ⟨Q, σ, β, s, h1, hσ, b0, b1, hQ, hs, hw, hne, hf⟩ := hu
  refine ⟨_, β, ⟨h1, b0, b1, hw, hne, hf⟩, ?_⟩
  have hT := team_shift h (x i).2
  have hF' := finish_shift (x i).2 hF
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  rcases hs with ⟨-, hs⟩ | ⟨-, b', hb', hw', -⟩
  swap
  · exact absurd hfo (h.not_foll ⟨hb', hw'⟩)
  have back : ∀ {z : ℝ × ℝ}, s = (z.1, z.2 - (x i).2) → ((s.1, s.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have main : (∀ b l, Leads x b l → (x l).1 = b) → _ := fun home => finish_foll_look hT hF' hQ h0 home hfo hs
  have conv : s = ((lower (x i).2 x i).1, rowOf col (Ξ - (x i).2) i +
      call col (lower (x i).2 x) (lower (x i).2 y) (Ξ - (x i).2) i) →
      ((s.1, s.2 + (x i).2) : ℝ × ℝ) = ((x i).1, rowOf col Ξ i + call col x y Ξ i) := by
    intro e'
    refine back ?_
    rw [e', rowOf_shift, call_shift]
    exact Prod.ext rfl (by simp only; ring)
  constructor
  · rcases finish_foll_dest hT hF' hQ h0 hfo hs with e1 | ⟨home, -⟩
    · exact .inl (back e1)
    · rcases main home with e1 | ⟨e1, -⟩
      · exact .inr (conv e1)
      · exact .inl (back e1)
  · intro home
    refine (main home).imp conv ?_
    rintro ⟨-, ⟨b, l, hW⟩, hE, hno⟩
    refine ⟨⟨b, l, (wanted_shift _ _ _).1 hW⟩, fun hx => hE ((earlier_shift _ _).2 hx), fun ⟨a1, a2⟩ => hno ⟨fun b l hl => ?_, fun f hf hc => ?_⟩⟩
    · refine (a1 b l hl).imp (fun e' => ?_) (leadDone_shift _ _).2
      show (x l).2 - (x i).2 = _
      rw [e']
    · rw [rowOf_shift]; show (x f).2 - (x i).2 = _
      rw [a2 f hf hc]

/-- The *Look* of a leader in the final phase. -/
theorem finish_look_lead {i : Fin n} (h : Team x col e) (hF : Finish col x y Ξ) (hl : Leads x b i)
    (hu : UnitLook col q x y y' i) : ∃ t β, Goes q x y y' i t β ∧
    ((x i).1 ≠ b ∨ (∀ f, Foll n (x f).1 → col f ≠ col i) → t = (b, Ξ)) ∧
    (∀ f, (x i).1 = b → Caller col x b i f → |gap col x Ξ f| = 1 / 4 → Towards x b f (gap col x Ξ f) →
      t = (b, rowOf col Ξ i)) ∧
    (t = x i ∨
      (t = (b, Ξ) ∧ ((∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
            x i = onWay b Ξ (signalFor col x b Ξ f) s) ∨
          ((∀ f, Foll n (x f).1 → col f ≠ col i) ∧ (x i).1 = b ∧ (x i).2 ≤ Ξ))) ∨
      (¬ LeadDone col x y Ξ b i ∧ t = (b, rowOf col Ξ i) ∧ (x i).1 = b ∧ rowOf col Ξ i ≤ (x i).2 ∧ (x i).2 ≤ Ξ ∧
        ∃ f, Foll n (x f).1 ∧ col f = col i)) := by
  obtain ⟨Q, σ, β, s, h1, hσ, b0, b1, hQ, hs, hw, hne, hf⟩ := hu
  refine ⟨_, β, ⟨h1, b0, b1, hw, hne, hf⟩, ?_⟩
  have hT := team_shift h (x i).2
  have hF' := finish_shift (x i).2 hF
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hl' : Leads (lower (x i).2 x) b i := hl
  rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hin b hl.1)
  obtain rfl := h.lead_base (b := b') ⟨hb', hw'⟩ hl
  have back : ∀ {z : ℝ × ℝ}, s = (z.1, z.2 - (x i).2) → ((s.1, s.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have row_ : s = (b', rowOf col (Ξ - (x i).2) i) → ((s.1, s.2 + (x i).2) : ℝ × ℝ) = (b', rowOf col Ξ i) := by
    intro e'; exact back (by rw [e', rowOf_shift])
  refine ⟨fun hx => back (finish_goes_home hT hF' hQ h0 hl' hx hs), fun f hx hc hg hto => row_ ?_, ?_⟩
  · refine finish_called hT hF' hQ h0 hl' hx hc ?_ ?_ hs
    · rw [gap_shift]; exact hg
    · rw [gap_shift]; exact hto
  · rcases finish_lead_dest hT hF' hQ h0 hl' hs with e1 | ⟨-, e1, hd⟩ | ⟨hd, e1, e2, c1, c2, f, hc, -⟩
    · exact .inl (back e1)
    · refine .inr (.inl ⟨back e1, hd.imp (fun ⟨f, hf, ho, s', s0, s1, ex⟩ => ⟨f, hf, ho, s', s0, s1, ?_⟩)
        fun ⟨a, c, d⟩ => ⟨a, c, ?_⟩⟩)
      · exact lower_inj (v := (x i).2) (by rw [way_lower] at ex; exact ex)
      · have d : (x i).2 - (x i).2 ≤ Ξ - (x i).2 := d
        linarith
    · refine .inr (.inr ⟨fun hx => hd ((leadDone_shift _ _).2 hx), row_ e1, e2, ?_, ?_, f, hc.1, hc.2.1⟩)
      · rw [rowOf_shift] at c1
        have c1 : rowOf col Ξ i - (x i).2 ≤ (x i).2 - (x i).2 := c1
        linarith
      · have c2 : (x i).2 - (x i).2 ≤ Ξ - (x i).2 := c2
        linarith

/-! ### The potential of the final phase -/

/-- Some follower has the colour of `l`. -/
def Shown (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) : Prop := ∃ f, Foll n (x f).1 ∧ col f = col l

/-- What a follower counts in the final phase: the way of its target to the call it has to give. -/
def follFinish (q : ℝ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (f : Fin n) : ℕ :=
  if Foll n (x f).1 then 2 * need q |gap col y Ξ f - call col x y Ξ f| else 0

/-- What a leader counts in the final phase. -/
def leadFinish (q : ℝ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : ℕ :=
  if LeadDone col x y Ξ b l then 0
  else if Shown col x l then
    if (x l).1 = b ∧ (y l).1 = b then n * (2 * need q (1 / 2)) + 2 * need q ((y l).2 - rowOf col Ξ l)
    else n * (2 * need q (1 / 2)) + (2 * need q ((palette col).card + 1 / 2) + 2) + 2 * need q (away b Ξ (y l))
  else 2 * need q (away b Ξ (y l))

/-- **The potential of the final phase.** -/
def finishPot (q : ℝ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : ℕ :=
  ∑ i, (follFinish q col x y Ξ i + overLeads x (leadFinish q col x y Ξ) i + pend x y i)

theorem follFinish_le (hq : 0 < q) (hF : Finish col x y Ξ) (f : Fin n) :
    follFinish q col x y Ξ f ≤ 2 * need q (1 / 2) := by
  unfold follFinish
  split_ifs with hf
  · have a1 := abs_le.1 (hF.foll f hf).2.2
    have a2 := abs_le.1 (call_abs (col := col) (x := x) (y := y) (Ξ := Ξ) f)
    exact Nat.mul_le_mul_left 2 (need_mono hq (abs_le.2 ⟨by linarith, by linarith⟩))
  · exact Nat.zero_le _

/-- The leaders that are done, and the cells, decide the calls. -/
theorem call_congr (h : Team x col e) (h' : Team x' col e)
    (hd : ∀ b l, Leads x b l → (LeadDone col x' y' Ξ b l ↔ LeadDone col x y Ξ b l)) {f : Fin n}
    (hf : Foll n (x f).1) : call col x' y' Ξ f = call col x y Ξ f := by
  have w : ∀ b l, Wanted col x' y' Ξ b l f ↔ Wanted col x y Ξ b l f := fun b l =>
    ⟨fun ⟨a1, a2, a3⟩ => ⟨(h.same_lead h').1 a1, h'.same_caller h a2, fun hx => a3 ((hd b l ((h.same_lead h').1 a1)).2 hx)⟩,
      fun ⟨a1, a2, a3⟩ => ⟨(h.same_lead h').2 a1, h.same_caller h' a2, fun hx => a3 ((hd b l a1).1 hx)⟩⟩
  have ea : Earlier col x' y' Ξ f ↔ Earlier col x y Ξ f := by
    unfold Earlier
    refine exists_congr fun b => exists_congr fun l => ?_
    rw [h.same_lead h']
    refine and_congr_right fun hl => and_congr (exists_congr fun g => and_congr (h.same_foll h') Iff.rfl)
      (and_congr Iff.rfl (not_congr (hd b l hl)))
  have ab := h.same_abs h' hf
  unfold call
  simp only [w, ea, ab]

theorem shown_congr (h : Team x col e) (h' : Team x' col e) (l : Fin n) : Shown col x' l ↔ Shown col x l :=
  exists_congr fun _ => and_congr (h.same_foll h') Iff.rfl

/-- **The final phase, a *Look***: nobody gets a new target, or the potential drops. -/
theorem finish_event_look {i : Fin n} (hq : 0 < q) (h : Team x col e) (hF : Finish col x y Ξ)
    (hu : UnitLook col q x y y' i) :
    y' = y ∨ finishPot q col x y' Ξ < finishPot q col x y Ξ := by
  -- only the terms of robot `i` change
  have only_ : y i = x i → (∀ j, j ≠ i → y' j = y j) →
      (∀ b, Leads x b i → (LeadDone col x y' Ξ b i ↔ LeadDone col x y Ξ b i)) →
      follFinish q col x y' Ξ i + overLeads x (leadFinish q col x y' Ξ) i + 2 ≤
        follFinish q col x y Ξ i + overLeads x (leadFinish q col x y Ξ) i →
      finishPot q col x y' Ξ < finishPot q col x y Ξ := by
    intro hr hne hdi hlt
    have hd : ∀ b l, Leads x b l → (LeadDone col x y' Ξ b l ↔ LeadDone col x y Ξ b l) := by
      intro b l hl
      by_cases hli : l = i
      · subst hli; exact hdi b hl
      · unfold LeadDone; rw [hne l hli]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj
        have a : pend x y' j ≤ 1 := by unfold pend; split_ifs <;> omega
        omega
      · refine le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
        · unfold follFinish
          by_cases hf : Foll n (x j).1
          · rw [ite_eq_left hf, ite_eq_left hf, call_congr h h hd hf]
            unfold gap; rw [hne j hj]
          · rw [ite_eq_right hf, ite_eq_right hf]
        · refine overLeads_congr h h fun b hl => ?_
          unfold leadFinish
          simp only [hd b j hl, hne j hj]
        · unfold pend; rw [hne j hj]
    · have a : pend x y' i ≤ 1 := by unfold pend; split_ifs <;> omega
      omega
  rcases h.foll_or i with hf | ⟨b, hl⟩
  · obtain ⟨t, β, g, ht, -⟩ := finish_look_foll h hF hf hu
    rcases ht with ht | ht
    · exact .inl (g.stay ht)
    have b0 := g.zero
    have b1 := g.one
    set d := gap col x Ξ i - call col x y Ξ i with hd
    by_cases hr : d = 0
    · refine .inl (g.stay (ht.trans (Prod.ext rfl ?_)))
      show rowOf col Ξ i + call col x y Ξ i = (x i).2
      have : (x i).2 - rowOf col Ξ i - call col x y Ξ i = 0 := hr
      linarith
    right
    have noL : ∀ b, ¬ Leads x b i := fun b hl => h.not_foll hl hf
    refine only_ g.rest g.else_ (fun b hl => absurd hl (noL b)) ?_
    rw [overLeads_foll h hf, overLeads_foll h hf]
    have hd' : ∀ b l, Leads x b l → (LeadDone col x y' Ξ b l ↔ LeadDone col x y Ξ b l) := by
      intro b l hl
      unfold LeadDone; rw [g.else_ l fun e' => noL b (e' ▸ hl)]
    unfold follFinish
    rw [ite_eq_left hf, ite_eq_left hf, call_congr h h hd' hf]
    have e2 : (y' i).2 = (x i).2 + β * (rowOf col Ξ i + call col x y Ξ i - (x i).2) := by rw [g.way, ht]; rfl
    have e1 : (y' i).1 = (x i).1 := by rw [g.way, ht]; unfold partWay; simp
    have g1 : gap col y Ξ i - call col x y Ξ i = d := by unfold gap; rw [g.rest]; rfl
    have g2 : gap col y' Ξ i - call col x y Ξ i = (1 - β) * d := by
      rw [hd]; unfold gap; rw [e2]; ring
    have g3 : (y' i).2 - (x i).2 = -(β * d) := by rw [hd, e2]; unfold gap; ring
    rw [g1, g2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
    have := need_drop (q := q) (d := |d|) (d' := (1 - β) * |d|) hq (abs_pos.2 hr) (by
      rcases g.far with hβ | hx
      · left; rw [hβ]; simp
      · right
        unfold sqDist at hx
        rw [e1, sub_self, zero_pow two_ne_zero, zero_add, g3,
          show (-(β * d)) ^ 2 = (β * |d|) ^ 2 by rw [mul_pow, sq_abs]; ring] at hx
        have := le_of_sq (mul_nonneg b0 (abs_nonneg d)) hx
        linarith)
    omega
  · obtain ⟨t, β, g, -, -, ht⟩ := finish_look_lead h hF hl hu
    have hnf : ∀ z, follFinish q col x z Ξ i = 0 := fun z => ite_eq_right (h.not_foll hl)
    have b0 := g.zero
    have b1 := g.one
    have one : ∀ {b'}, Leads x b' i → b' = b := fun hl' => h.lead_base hl' hl
    rcases ht with ht | ⟨ht, ⟨f, hf, ho, s, s0, s1, ex⟩ | ⟨hab, hx, hle⟩⟩ | ⟨hd, ht, hx, c1, c2, f, hf, hc⟩
    · exact .inl (g.stay ht)
    · -- home along a ray
      rcases s0.eq_or_lt with e' | hs
      · left; refine g.stay ?_
        rw [ht, ex, ← e', onWay_zero]
      right
      have hxb : (x i).1 ≠ b := by
        intro hx
        obtain ⟨-, -, -, -, -, a, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho s0 s1
        exact hs.ne' (a (by rw [← ex]; exact hx))
      have nd : ∀ z, ¬ LeadDone col x z Ξ b i := fun z hz => hxb (by rw [hz.2.1])
      have ey : y' i = onWay b Ξ (signalFor col x b Ξ f) (s + β * (0 - s)) := by
        rw [g.way, ← mix_onWay, ← ex, onWay_zero, ht]
      have p0 : 0 ≤ s + β * (0 - s) := by nlinarith
      have p1 : s + β * (0 - s) ≤ 1 := by nlinarith
      refine only_ g.rest g.else_ (fun b' hl' => by
        obtain rfl := one hl'; exact ⟨fun hz => absurd hz (nd _), fun hz => absurd hz (nd _)⟩) ?_
      rw [hnf, hnf, overLeads_eq h hl, overLeads_eq h hl]
      have dr := need_drop (q := q) (d := s / 3) (d' := (s + β * (0 - s)) / 3) hq (by linarith) (by
        rcases g.far with hβ | hd
        · left; rw [hβ]; linarith
        · right
          rw [ey, ex, sqDist_way h hl.1 hf ho,
            show ((s + β * (0 - s) - s) / 3) ^ 2 = ((s - (s + β * (0 - s))) / 3) ^ 2 by ring] at hd
          have := le_of_sq (by nlinarith) hd
          linarith)
      have a1 : away b Ξ (y' i) = (s + β * (0 - s)) / 3 := by rw [ey, away_way h hl.1 hf ho p0 p1]
      have a2 : away b Ξ (y i) = s / 3 := by rw [g.rest, ex, away_way h hl.1 hf ho s0 s1]
      unfold leadFinish
      rw [ite_eq_right (nd _), ite_eq_right (nd _), a1, a2]
      by_cases hp : Shown col x i
      · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right (fun hz => hxb hz.1), ite_eq_right (fun hz => hxb hz.1)]
        omega
      · rw [ite_eq_right hp, ite_eq_right hp]; omega
    · -- up the base column
      by_cases he : (x i).2 = Ξ
      · exact .inl (g.stay (by rw [ht]; exact Prod.ext hx.symm he.symm))
      right
      have hlt : (x i).2 < Ξ := lt_of_le_of_ne hle he
      have ns : ¬ Shown col x i := fun ⟨f, hf, hc⟩ => hab f hf hc
      have nd : ∀ z, ¬ LeadDone col x z Ξ b i := fun z hz => ns hz.1
      refine only_ g.rest g.else_ (fun b' hl' => by
        obtain rfl := one hl'; exact ⟨fun hz => absurd hz (nd _), fun hz => absurd hz (nd _)⟩) ?_
      rw [hnf, hnf, overLeads_eq h hl, overLeads_eq h hl]
      have col_ : ∀ z : ℝ × ℝ, z.1 = b → z.2 ≤ Ξ → away b Ξ z = Ξ - z.2 := by
        intro z h1 h2
        unfold away
        rw [h1, sub_self, zero_pow two_ne_zero, zero_add, show (z.2 - Ξ) ^ 2 = (Ξ - z.2) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      have e2 : (y' i).2 = (x i).2 + β * (Ξ - (x i).2) := by rw [g.way, ht]; rfl
      have e1 : (y' i).1 = b := by rw [g.way, ht]; unfold partWay; simp only; rw [hx]; ring
      have a1 := col_ (y' i) e1 (by rw [e2]; nlinarith)
      have a2 := col_ (x i) hx hle
      unfold leadFinish
      rw [ite_eq_right (nd _), ite_eq_right (nd _), ite_eq_right ns, ite_eq_right ns, g.rest, a1, a2]
      have := need_drop (q := q) (d := Ξ - (x i).2) (d' := Ξ - (y' i).2) hq (by linarith) (by
        rcases g.far with hβ | hd
        · left; rw [e2, hβ]; linarith
        · right
          unfold sqDist at hd
          rw [e1, hx, sub_self, zero_pow two_ne_zero, zero_add] at hd
          have := le_of_sq (by rw [e2]; nlinarith) hd
          linarith)
      omega
    · -- down to the row
      have hp : Shown col x i := ⟨f, hf, hc⟩
      have hne := (not_done_iff h hF hl hp).1 hd
      right
      have nd : ∀ z, ¬ LeadDone col x z Ξ b i := fun z hz => hne (by rw [hz.2.1])
      refine only_ g.rest g.else_ (fun b' hl' => by
        obtain rfl := one hl'; exact ⟨fun hz => absurd hz (nd _), fun hz => absurd hz (nd _)⟩) ?_
      rw [hnf, hnf, overLeads_eq h hl, overLeads_eq h hl]
      have e2 : (y' i).2 = (x i).2 + β * (rowOf col Ξ i - (x i).2) := by rw [g.way, ht]; rfl
      have e1 : (y' i).1 = b := by rw [g.way, ht]; unfold partWay; simp only; rw [hx]; ring
      have hlt : rowOf col Ξ i < (x i).2 := lt_of_le_of_ne c1 hne.symm
      unfold leadFinish
      rw [ite_eq_right (nd _), ite_eq_right (nd _), ite_eq_left hp, ite_eq_left hp, ite_eq_left ⟨hx, e1⟩,
        ite_eq_left ⟨hx, by rw [g.rest]; exact hx⟩, g.rest]
      have := need_drop (q := q) (d := (x i).2 - rowOf col Ξ i) (d' := (y' i).2 - rowOf col Ξ i) hq (by linarith) (by
        rcases g.far with hβ | hd
        · left; rw [e2, hβ]; linarith
        · right
          unfold sqDist at hd
          rw [e1, hx, sub_self, zero_pow two_ne_zero, zero_add,
            show ((y' i).2 - (x i).2) ^ 2 = ((x i).2 - (y' i).2) ^ 2 by ring] at hd
          have := le_of_sq (by rw [e2]; nlinarith) hd
          linarith)
      omega

/-- **The final phase, a move**: the state stays, or the move is not at its end and the potential stays, or it drops. -/
theorem finish_event_move {i : Fin n} (hq : 0 < q) (h : Team x col e) (h' : Team x' col e) (hF : Finish col x y Ξ)
    (hF' : Finish col x' y Ξ) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    x' = x ∨ ((x i ≠ y i ∧ x' i ≠ y i) ∧ finishPot q col x' y Ξ = finishPot q col x y Ξ) ∨
      finishPot q col x' y Ξ < finishPot q col x y Ξ := by
  by_cases hxy : x i = y i
  · left; funext j
    by_cases hj : j = i
    · rw [hj, hi, ← hxy, mix_self]
    · exact hne j hj
  right
  have pj : ∀ j, j ≠ i → pend x' y j = pend x y j := fun j hj => by unfold pend; rw [hne j hj]
  have pi_ : pend x y i = 1 := ite_eq_right hxy
  have pi' : pend x' y i ≤ 1 := by unfold pend; split_ifs <;> omega
  have nd : ∀ b, ¬ LeadDone col x y Ξ b i := fun b hd => hxy hd.2.2.symm
  have foll' : ∀ f, Foll n (x f).1 → (∀ b l, Leads x b l → (LeadDone col x' y Ξ b l ↔ LeadDone col x y Ξ b l)) →
      follFinish q col x' y Ξ f = follFinish q col x y Ξ f := by
    intro f hf hd
    unfold follFinish
    rw [ite_eq_left hf, ite_eq_left ((h.same_foll h').2 hf), call_congr h h' hd hf]
  have other : ∀ b l, Leads x b l → l ≠ i → (LeadDone col x' y Ξ b l ↔ LeadDone col x y Ξ b l) ∧
      leadFinish q col x' y Ξ b l = leadFinish q col x y Ξ b l := by
    intro b l hl hli
    have a : LeadDone col x' y Ξ b l ↔ LeadDone col x y Ξ b l := by
      have := shown_congr h h' l
      unfold Shown at this
      unfold LeadDone
      rw [hne l hli, this]
    refine ⟨a, ?_⟩
    unfold leadFinish
    simp only [a, shown_congr h h' l, hne l hli]
  by_cases hdone : ∃ b, Leads x b i ∧ LeadDone col x' y Ξ b i
  · -- a leader reaches its row
    obtain ⟨b, hl, hd⟩ := hdone
    right
    have hp : Shown col x i := (shown_congr h h' i).1 hd.1
    have L1 : ∑ j, overLeads x' (leadFinish q col x' y Ξ) j + n * (2 * need q (1 / 2)) ≤
        ∑ j, overLeads x (leadFinish q col x y Ξ) j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (overLeads x (leadFinish q col x y Ξ)) (Finset.mem_univ i),
        overLeads_eq h hl, overLeads_eq h' ((h.same_lead h').2 hl)]
      have a1 : leadFinish q col x' y Ξ b i = 0 := ite_eq_left hd
      have a2 : n * (2 * need q (1 / 2)) ≤ leadFinish q col x y Ξ b i := by
        unfold leadFinish
        rw [ite_eq_right (nd b), ite_eq_left hp]
        split_ifs <;> omega
      have a3 : ∑ j ∈ Finset.univ.erase i, overLeads x' (leadFinish q col x' y Ξ) j =
          ∑ j ∈ Finset.univ.erase i, overLeads x (leadFinish q col x y Ξ) j :=
        Finset.sum_congr rfl fun j hj => overLeads_congr h h' fun b' hl' => (other b' j hl' (Finset.ne_of_mem_erase hj)).2
      omega
    have F1 : ∑ j, follFinish q col x' y Ξ j ≤ n * (2 * need q (1 / 2)) :=
      (Finset.sum_le_card_nsmul _ _ _ fun j _ => follFinish_le hq hF' j).trans
        (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    have P1 : ∑ j, pend x' y j < ∑ j, pend x y j := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hj : j = i
        · subst hj; omega
        · rw [pj j hj]
      · rw [pi_]; unfold pend; rw [ite_eq_left hd.2.2.symm]; exact zero_lt_one
    unfold finishPot
    simp only [Finset.sum_add_distrib]
    omega
  -- the same leaders are done
  have hd : ∀ b l, Leads x b l → (LeadDone col x' y Ξ b l ↔ LeadDone col x y Ξ b l) := by
    intro b l hl
    by_cases hli : l = i
    · subst hli
      exact ⟨fun hd => absurd ⟨b, hl, hd⟩ hdone, fun hd => absurd hd (nd b)⟩
    · exact (other b l hl hli).1
  have ff : ∀ j, follFinish q col x' y Ξ j = follFinish q col x y Ξ j := by
    intro j
    by_cases hf : Foll n (x j).1
    · exact foll' j hf hd
    · unfold follFinish; rw [ite_eq_right hf, ite_eq_right fun hx => hf ((h.same_foll h').1 hx)]
  have ll : ∀ j, j ≠ i → overLeads x' (leadFinish q col x' y Ξ) j = overLeads x (leadFinish q col x y Ξ) j :=
    fun j hj => overLeads_congr h h' fun b hl => (other b j hl hj).2
  -- the leader itself
  have li : overLeads x' (leadFinish q col x' y Ξ) i ≤ overLeads x (leadFinish q col x y Ξ) i ∧
      (x' i ≠ y i → overLeads x' (leadFinish q col x' y Ξ) i = overLeads x (leadFinish q col x y Ξ) i) := by
    rcases h.foll_or i with hf | ⟨b, hl⟩
    · rw [overLeads_foll h hf, overLeads_foll h' ((h.same_foll h').2 hf)]; exact ⟨le_rfl, fun _ => rfl⟩
    rw [overLeads_eq h hl, overLeads_eq h' ((h.same_lead h').2 hl)]
    have n1 := nd b
    have n2 : ¬ LeadDone col x' y Ξ b i := fun hx => hdone ⟨b, hl, hx⟩
    have same : ((x' i).1 = b ∧ (y i).1 = b ↔ (x i).1 = b ∧ (y i).1 = b) →
        leadFinish q col x' y Ξ b i = leadFinish q col x y Ξ b i := by
      intro hs
      unfold leadFinish
      simp only [n1, n2, shown_congr h h' i, hs]
    have e1 : (x' i).1 = (x i).1 + β * ((y i).1 - (x i).1) := by rw [hi]; rfl
    by_cases hend : x' i = y i
    · refine ⟨?_, fun hx => absurd hend hx⟩
      by_cases hs : (x i).1 = b ∧ (y i).1 = b
      · exact (same ⟨fun _ => hs, fun _ => ⟨by rw [hend]; exact hs.2, hs.2⟩⟩).le
      by_cases hy : (y i).1 = b
      · -- the leader comes home
        have hxb : (x i).1 ≠ b := fun hx => hs ⟨hx, hy⟩
        have ey : y i = (b, Ξ) := by
          rcases hF.lead b i hl with ⟨-, a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0, s1, s2, -, a⟩ | ⟨-, a, -⟩⟩
          · exact absurd (by rw [a]) hxb
          · exact absurd (by rw [a]) hxb
          · exact absurd a hxb
          · rw [a] at hy ⊢; exact onWay_col h hl.1 hf ho s0 (s1.trans s2) hy
          · exact absurd a hxb
        unfold leadFinish
        rw [ite_eq_right n1, ite_eq_right n2]
        by_cases hp : Shown col x i
        · rw [ite_eq_left hp, ite_eq_left ((shown_congr h h' i).2 hp), ite_eq_left ⟨by rw [hend]; exact hy, hy⟩,
            ite_eq_right hs]
          have : (y i).2 - rowOf col Ξ i ≤ (palette col).card + 1 / 2 := by
            have := row_card_le_rowOf col Ξ i
            rw [ey]; unfold row at this; simp only; linarith
          have := need_mono hq this
          omega
        · rw [ite_eq_right hp, ite_eq_right fun hx => hp ((shown_congr h h' i).1 hx)]
      · exact (same ⟨fun hx => absurd hx.2 hy, fun hx => absurd hx.2 hy⟩).le
    · have key := same ⟨fun ⟨a1, a2⟩ => ⟨by
          have hβ : β ≠ 1 := fun hβ => hend (by rw [hi, hβ]; unfold partWay; simp)
          have : (1 - β) * ((x i).1 - b) = 0 := by rw [a1, a2] at e1; linear_combination -e1
          rcases mul_eq_zero.1 this with k | k
          · exact absurd (by linarith) hβ
          · linarith, a2⟩, fun ⟨a1, a2⟩ => ⟨by rw [e1, a1, a2]; ring, a2⟩⟩
      exact ⟨key.le, fun _ => key⟩
  by_cases hend : x' i = y i
  · right
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [ff]
      by_cases hj : j = i
      · subst hj; have := li.1; omega
      · rw [ll j hj, pj j hj]
    · rw [ff, pi_]
      have := li.1
      unfold pend; rw [ite_eq_left hend]; omega
  · refine .inl ⟨⟨hxy, hend⟩, Finset.sum_congr rfl fun j _ => ?_⟩
    rw [ff]
    by_cases hj : j = i
    · subst hj; rw [li.2 hend, pi_]; unfold pend; rw [ite_eq_right hend]
    · rw [ll j hj, pj j hj]

/-! ### The end -/

/-- **The end**: all robots are at their targets, every follower on its row, every leader on its row, or at `(b, Ξ)` if no
follower has its colour. -/
structure AtEnd (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop where
  rest : y = x
  foll : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f
  lead : ∀ b l, Leads x b l → LeadDone col x y Ξ b l ∨ (¬ Shown col x l ∧ x l = (b, Ξ))

theorem call_none {f : Fin n} (hW : ¬ ∃ b l, Wanted col x y Ξ b l f) : call col x y Ξ f = 0 := by
  unfold call
  by_cases hE : Earlier col x y Ξ f
  · rw [ite_eq_left hE]
  · rw [ite_eq_right hE, ite_eq_right fun ⟨b, l, w, _⟩ => hW ⟨b, l, w⟩, ite_eq_right hW]

/-- **No deadlock in the final phase**: if no robot gets a new target when it looks, the final phase is at its end. -/
theorem finish_moves (hq : 0 < q) (h : Team x col e) (hF : Finish col x y Ξ)
    (hall : ∀ i, UnitLook col q x y y i) : AtEnd col x y Ξ := by
  have rest : y = x := by
    funext i; obtain ⟨-, -, -, -, a, -⟩ := hall i; exact a
  -- all leaders are on their base columns
  have home : ∀ b l, Leads x b l → (x l).1 = b := by
    intro b l hl
    by_contra hx
    obtain ⟨t, β, u, h1, -⟩ := finish_look_lead h hF hl (hall l)
    exact hx (by rw [← u.eq_of_stay hq rfl, h1 (.inl hx)])
  -- a complete call is not left unanswered
  have noCall : ∀ b l f, Wanted col x y Ξ b l f → |gap col x Ξ f| = 1 / 4 → Towards x b f (gap col x Ξ f) → False := by
    rintro b l f ⟨hl, hc, hd⟩ hg hto
    obtain ⟨t, β, u, -, h2, -⟩ := finish_look_lead h hF hl (hall l)
    have e1 := h2 f (home b l hl) hc hg hto
    rw [u.eq_of_stay hq rfl] at e1
    exact hd ⟨⟨f, hc.1, hc.2.1⟩, e1, by rw [rest]⟩
  have absent : ∀ b l, Leads x b l → ¬ Shown col x l → x l = (b, Ξ) := by
    intro b l hl hp
    obtain ⟨t, β, u, h1, -⟩ := finish_look_lead h hF hl (hall l)
    rw [← u.eq_of_stay hq rfl]
    exact h1 (.inr fun f hf hc => hp ⟨f, hf, hc⟩)
  -- a leader that is shown and not done waits at `(b, Ξ)`
  have waits : ∀ b l, Leads x b l → Shown col x l → ¬ LeadDone col x y Ξ b l → (x l).2 = Ξ := by
    intro b l hl hp hd
    rcases hF.lead b l hl with a | ⟨a, -⟩ | ⟨-, -, -, -, -, f, hc, -, hg, hto⟩ | ⟨-, ⟨f, hf, ho, s, s', s0, s1, s2, a, -⟩ | ⟨a, -⟩⟩
    · exact absurd a hd
    · rw [a]
    · exact (noCall b l f ⟨hl, hc, hd⟩ hg hto).elim
    · have := home b l hl
      rw [a] at this ⊢
      rw [onWay_col h hl.1 hf ho (s0.trans s1) s2 this]
    · obtain ⟨f, hf, hc⟩ := hp; exact absurd hc (a f hf)
  -- every leader that is shown is done
  have done : ∀ b l, Leads x b l → Shown col x l → LeadDone col x y Ξ b l := by
    by_contra hno
    push Not at hno
    obtain ⟨b₀, l₀, hl₀, hp₀, hd₀⟩ := hno
    obtain ⟨l, hlT, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun l => ∃ b, Leads x b l ∧ Shown col x l ∧ ¬ LeadDone col x y Ξ b l) (fun l => col l)
      ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, b₀, hl₀, hp₀, hd₀⟩⟩
    obtain ⟨b, hl, hp, hd⟩ := (Finset.mem_filter.1 hlT).2
    have first : ∀ b' l', Leads x b' l' → Shown col x l' → col l' < col l → LeadDone col x y Ξ b' l' := by
      intro b' l' hl' hp' hc
      by_contra hd'
      exact absurd (hmin l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, b', hl', hp', hd'⟩)) (not_le.2 hc)
    -- the followers of other colours are on their rows
    have others : ∀ f, Foll n (x f).1 → col f ≠ col l → (x f).2 = rowOf col Ξ f := by
      intro f hf hc
      by_contra hr
      have hg : gap col x Ξ f ≠ 0 := sub_ne_zero.2 hr
      have hlt : col f < col l := by
        refine lt_of_le_of_ne (not_lt.1 fun hx => hd ?_) hc
        exact ((hF.order f hf (.inl hg)).2 b l hl).1 hx
      obtain ⟨t, β, u, -, h1⟩ := finish_look_foll h hF hf (hall f)
      have nw : ¬ ∃ b' l', Wanted col x y Ξ b' l' f := by
        rintro ⟨b', l', hl', hc', hd'⟩
        exact hd' (first b' l' hl' ⟨f, hf, hc'.2.1⟩ (hc'.2.1 ▸ hlt))
      rcases h1 home with e1 | ⟨hw, -⟩
      · have : call col x y Ξ f = 0 := call_none nw
        rw [this, add_zero, u.eq_of_stay hq rfl] at e1
        exact hr (congrArg Prod.snd e1)
      · exact nw hw
    -- the caller of `l`
    obtain ⟨g, hg, hgc⟩ := hp
    obtain ⟨f, hfT, hfm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Foll n (x f).1 ∧ col f = col l)
      (fun f => |(x f).1 - b|) ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, hgc⟩⟩
    obtain ⟨hf, hfc⟩ := (Finset.mem_filter.1 hfT).2
    have hcal : Caller col x b l f := ⟨hf, hfc, fun f' hf' hc' => hfm f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf', hc'⟩)⟩
    have hW : Wanted col x y Ξ b l f := ⟨hl, hcal, hd⟩
    have hE : ¬ Earlier col x y Ξ f := fun ⟨b', l', hl', hp', hc', hd'⟩ => hd' (first b' l' hl' hp' (hfc ▸ hc'))
    obtain ⟨t, β, u, -, h1⟩ := finish_look_foll h hF hf (hall f)
    rcases h1 home with e1 | ⟨-, -, hno⟩
    · rw [u.eq_of_stay hq rfl] at e1
      have e1 : (x f).2 = rowOf col Ξ f + call col x y Ξ f := congrArg Prod.snd e1
      have eg : gap col x Ξ f = call col x y Ξ f := by unfold gap; linarith
      unfold call at eg
      rw [ite_eq_right hE] at eg
      by_cases hO : ∃ b l, Wanted col x y Ξ b l f ∧ Own b (x f).1
      · rw [ite_eq_left hO] at eg
        obtain ⟨b', l', hW', ho⟩ := hO
        exact noCall b' l' f hW' (by rw [eg]; norm_num) (by rw [eg]; exact .inl ⟨by norm_num, ho⟩)
      · rw [ite_eq_right hO, ite_eq_left ⟨b, l, hW⟩] at eg
        exact noCall b l f hW (by rw [eg]; norm_num) (by rw [eg]; exact .inr ⟨by norm_num, fun ho => hO ⟨b, l, hW, ho⟩⟩)
    · refine hno ⟨fun b' l' hl' => ?_, fun f' hf' hc' => others f' hf' (by rw [← hfc]; exact hc')⟩
      by_cases hd' : LeadDone col x y Ξ b' l'
      · exact .inr hd'
      · by_cases hp' : Shown col x l'
        · exact .inl (waits b' l' hl' hp' hd')
        · left; rw [absent b' l' hl' hp']
  refine ⟨rest, fun f hf => ?_, fun b l hl => ?_⟩
  · obtain ⟨t, β, u, -, h1⟩ := finish_look_foll h hF hf (hall f)
    have nw : ¬ ∃ b' l', Wanted col x y Ξ b' l' f := by
      rintro ⟨b', l', hl', hc', hd'⟩
      exact hd' (done b' l' hl' ⟨f, hf, hc'.2.1⟩)
    rcases h1 home with e1 | ⟨hw, -⟩
    · have : call col x y Ξ f = 0 := call_none nw
      rw [this, add_zero, u.eq_of_stay hq rfl] at e1
      exact congrArg Prod.snd e1
    · exact absurd hw nw
  · by_cases hp : Shown col x l
    · exact .inl (done b l hl hp)
    · exact .inr ⟨hp, absent b l hl hp⟩

/-- At the end the potential is `0`. -/
theorem AtEnd.pot (hq : 0 < q) (h : Team x col e) (hE : AtEnd col x y Ξ) : finishPot q col x y Ξ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp : pend x y i = 0 := by unfold pend; rw [hE.rest]; exact ite_eq_left rfl
  rw [hp]
  rcases h.foll_or i with hf | ⟨b, hl⟩
  · rw [overLeads_foll h hf]
    have dn : ∀ b l, Leads x b l → Shown col x l → LeadDone col x y Ξ b l := fun b l hl hs =>
      (hE.lead b l hl).resolve_right fun hx => hx.1 hs
    have nw : ¬ ∃ b' l', Wanted col x y Ξ b' l' i := fun ⟨b', l', hl', hc', hd'⟩ => hd' (dn b' l' hl' ⟨i, hf, hc'.2.1⟩)
    have : call col x y Ξ i = 0 := call_none nw
    unfold follFinish
    rw [ite_eq_left hf, this]
    have : gap col y Ξ i = 0 := by unfold gap; rw [hE.rest, hE.foll i hf, sub_self]
    rw [this, sub_zero, abs_zero, need_zero hq le_rfl]; rfl
  · rw [overLeads_eq h hl]
    have hf : follFinish q col x y Ξ i = 0 := ite_eq_right (h.not_foll hl)
    rw [hf]
    unfold leadFinish
    rcases hE.lead b i hl with hd | ⟨hs, e1⟩
    · rw [ite_eq_left hd]; rfl
    · rw [ite_eq_right fun hd => hs hd.1, ite_eq_right hs, hE.rest, e1, away_self, need_zero hq le_rfl]; rfl

/-- The size of the potential of the final phase. -/
theorem finishPot_le (hq : 0 < q) (h : Team x col e) (hF : Finish col x y Ξ) (hL : NotLow col x Ξ) :
    finishPot q col x y Ξ ≤ 3 * (n * (2 * need q (1 / 2))) + 2 * (4 * need q ((palette col).card + 1 / 2) + 2) + n := by
  unfold finishPot
  simp only [Finset.sum_add_distrib]
  have a1 : ∑ i, follFinish q col x y Ξ i ≤ n * (2 * need q (1 / 2)) :=
    (Finset.sum_le_card_nsmul _ _ _ fun j _ => follFinish_le hq hF j).trans
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have card1 : (1 : ℝ) ≤ (palette col).card := by
    obtain ⟨a, -⟩ := h.two
    exact_mod_cast Finset.card_pos.2 ⟨_, mem_palette col a⟩
  have a2 := overLeads_sum h (F := leadFinish q col x y Ξ)
    (B := n * (2 * need q (1 / 2)) + 4 * need q ((palette col).card + 1 / 2) + 2) fun b l hl => by
    have base : ∀ {z : ℝ × ℝ}, z = (b, Ξ) → away b Ξ z ≤ (palette col).card + 1 / 2 := by
      rintro z rfl; rw [away_self]; linarith
    have aw : ¬ LeadDone col x y Ξ b l → ¬ (Shown col x l ∧ (x l).1 = b ∧ (y l).1 = b) →
        need q (away b Ξ (y l)) ≤ need q ((palette col).card + 1 / 2) := by
      intro c1 c2
      refine need_mono hq ?_
      rcases hF.lead b l hl with a | ⟨a, a'⟩ | ⟨a, a', -, -, -, f, hc, -⟩ |
        ⟨-, ⟨f, hf, ho, s, s', s0, s1, s2, -, a⟩ | ⟨a, a1, a2, a3, a4⟩⟩
      · exact absurd a c1
      · exact base (a'.trans a)
      · exact absurd ⟨⟨f, hc.1, hc.2.1⟩, a, a'⟩ c2
      · rw [a, away_way h hl.1 hf ho s0 (s1.trans s2)]; linarith
      · have r := hL b l hl a a1
        unfold away
        rw [a2, sub_self, zero_pow two_ne_zero, zero_add, show ((y l).2 - Ξ) ^ 2 = (Ξ - (y l).2) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
        unfold row at r; linarith
    unfold leadFinish
    split_ifs with c1 c2 c3
    · exact Nat.zero_le _
    · have : (y l).2 - rowOf col Ξ l ≤ (palette col).card + 1 / 2 := by
        have r := row_card_le_rowOf col Ξ l
        have r2 := rowOf_le col Ξ l
        have hy : (y l).2 ≤ Ξ := by
          rcases hF.lead b l hl with ⟨-, a, a'⟩ | ⟨a, a'⟩ | ⟨-, -, -, a, a', -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0, s1, s2, -, a⟩ | ⟨-, -, -, -, a⟩⟩
          · rw [a', a]; simp only; linarith
          · rw [a', a]
          · exact a.trans a'
          · rw [a]; exact (h.way_facts hl.1 hf ho s0 (s1.trans s2)).2.2.1
          · exact a
        unfold row at r; linarith
      have := need_mono hq this
      omega
    · have := aw c1 fun hx => c3 hx.2
      omega
    · have := aw c1 fun hx => c2 hx.1
      omega
  have a3 : ∑ i, pend x y i ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    unfold pend; split_ifs <;> omega
  omega

end potential

/-! ## From a potential to epochs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- If the phase `A` goes on until `G`, and a natural number `M` is smaller after every epoch of it, then `G` comes within
`M + 1` epochs. -/
theorem reach_by_drop {A G : ℕ → Prop} {M : ℕ → ℕ} (step : ∀ t, A t → ¬ G t → A (t + 1) ∨ G (t + 1))
    (drop : ∀ s u, r.Epoch s u → (∀ t, s ≤ t → t ≤ u → A t ∧ ¬ G t) → M u < M s) :
    ∀ k s T, A s → M s ≤ k → r.EpochsBetween (k + 1) s T → ∃ t, s ≤ t ∧ t ≤ T ∧ G t := by
  intro k
  induction k with
  | zero =>
    rintro s T hA hM ⟨u, he, hT⟩
    by_contra hno
    push Not at hno
    have hT : u ≤ T := hT
    have all : ∀ t, s ≤ t → t ≤ u → A t ∧ ¬ G t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; exact ⟨hA, hno s le_rfl (he.1.trans hT)⟩
      | succ t ht ih =>
        intro hu
        obtain ⟨a, b⟩ := ih (by omega)
        have g := hno (t + 1) (by omega) (by omega)
        exact ⟨(step t a b).resolve_right g, g⟩
    have := drop s u he all
    omega
  | succ k ih =>
    rintro s T hA hM ⟨u, he, hT⟩
    by_contra hno
    push Not at hno
    have huT := epochs_le hT
    have all : ∀ t, s ≤ t → t ≤ u → A t ∧ ¬ G t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; exact ⟨hA, hno s le_rfl (he.1.trans huT)⟩
      | succ t ht ih =>
        intro hu
        obtain ⟨a, b⟩ := ih (by omega)
        have g := hno (t + 1) (by omega) (by omega)
        exact ⟨(step t a b).resolve_right g, g⟩
    have h1 := drop s u he all
    obtain ⟨t, a, b, g⟩ := ih u T (all u he.1 le_rfl).1 (by omega) hT
    exact hno t (he.1.trans a) b g

/-- The places at time `t` in folded units. -/
def placesAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  shape w.1.n α c (r.posAt t)

/-- The targets at time `t` in folded units. -/
def aimsAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  shape w.1.n α c (aimAt r t)

/-- An event that gives no new target: nothing changes, or a pending move goes on and is not at its end. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (placesAt r α c (t + 1) = placesAt r α c t ∧ aimsAt r α c (t + 1) = aimsAt r α c t) ∨
    (aimsAt r α c (t + 1) = aimsAt r α c t ∧ ∃ i, placesAt r α c t i ≠ aimsAt r α c t i ∧
      placesAt r α c (t + 1) i ≠ aimsAt r α c t i ∧ ∀ j, j ≠ i → placesAt r α c (t + 1) j = placesAt r α c t j)

/-- **In an epoch of quiet events nothing changes at all**, and every robot looks at this one state and stays. -/
theorem quiet_epoch {α c q : ℝ} {s u : ℕ} (he : r.Epoch s u) (ev : ∀ t, s ≤ t → t < u → Quiet r α c t)
    (look : ∀ t, s ≤ t → t < u → ∀ i, r.Looks t i →
      UnitLook w.1.col q (placesAt r α c t) (aimsAt r α c t) (aimsAt r α c (t + 1)) i) (i : Fin w.1.n) :
    UnitLook w.1.col q (placesAt r α c s) (aimsAt r α c s) (aimsAt r α c s) i := by
  have inv : ∀ t, s ≤ t → t ≤ u → aimsAt r α c t = aimsAt r α c s ∧
      ∀ j, (placesAt r α c s j = aimsAt r α c s j → placesAt r α c t j = placesAt r α c s j) ∧
        (placesAt r α c s j ≠ aimsAt r α c s j → placesAt r α c t j ≠ aimsAt r α c s j) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, fun j => ⟨fun _ => rfl, id⟩⟩
    | succ t ht ih =>
      intro hu
      obtain ⟨a, b⟩ := ih (by omega)
      rcases ev t ht (by omega) with ⟨e1, e2⟩ | ⟨e2, k, k1, k2, k3⟩
      · rw [e1, e2]; exact ⟨a, b⟩
      · refine ⟨e2.trans a, fun j => ?_⟩
        by_cases hj : j = k
        · subst hj
          rw [a] at k1 k2
          exact ⟨fun hx => absurd (((b j).1 hx).trans hx) k1, fun _ => k2⟩
        · rw [k3 j hj]; exact b j
  have still : ∀ j, placesAt r α c s j = aimsAt r α c s j := by
    intro j
    by_contra hx
    obtain ⟨a, b, h1, h2, h3, h4, -⟩ := he.2 j
    obtain ⟨i1, i2⟩ := inv a h1 (by omega)
    obtain ⟨-, -, -, -, hr, -⟩ := look a h1 (by omega) j h4
    rw [i1] at hr
    exact (i2 j).2 hx hr.symm
  obtain ⟨a, b, h1, h2, h3, h4, -⟩ := he.2 i
  obtain ⟨i1, i2⟩ := inv a h1 (by omega)
  have hl := look a h1 (by omega) i h4
  have e1 : placesAt r α c a = placesAt r α c s := funext fun j => (i2 j).1 (still j)
  rwa [e1, i1, (inv (a + 1) (by omega) (by omega)).1] at hl

/-- **One phase of the service ends**: a potential that every event keeps or lowers, and that a quiet event keeps, is used
up within its value plus one epochs, if a state in which every robot looks and stays is no state of the phase. -/
theorem phase_ends {α c q : ℝ} {A G : ℕ → Prop} {M : ℕ → ℕ}
    (ev : ∀ t, A t → ¬ G t → (A (t + 1) ∨ G (t + 1)) ∧
      (¬ G (t + 1) → (Quiet r α c t ∧ M (t + 1) = M t) ∨ M (t + 1) < M t) ∧
      ∀ i, r.Looks t i → UnitLook w.1.col q (placesAt r α c t) (aimsAt r α c t) (aimsAt r α c (t + 1)) i)
    (moves : ∀ t, A t → ¬ G t →
      ¬ ∀ i, UnitLook w.1.col q (placesAt r α c t) (aimsAt r α c t) (aimsAt r α c t) i)
    {s T k : ℕ} (hA : A s) (hk : M s ≤ k) (hT : r.EpochsBetween (k + 1) s T) : ∃ t, s ≤ t ∧ t ≤ T ∧ G t := by
  refine reach_by_drop (fun t a b => (ev t a b).1) (fun s u he all => ?_) k s T hA hk hT
  have step : ∀ t, s ≤ t → t < u → (Quiet r α c t ∧ M (t + 1) = M t) ∨ M (t + 1) < M t := fun t h1 h2 =>
    (ev t (all t h1 h2.le).1 (all t h1 h2.le).2).2.1 (all (t + 1) (by omega) h2).2
  have mono : ∀ a b, s ≤ a → a ≤ b → b ≤ u → M b ≤ M a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih =>
      intro hu
      have := ih (by omega)
      rcases step b (by omega) (by omega) with ⟨-, h⟩ | h <;> omega
  by_contra hlt
  have quiet : ∀ t, s ≤ t → t < u → Quiet r α c t := by
    intro t h1 h2
    refine ((step t h1 h2).resolve_right fun h => hlt ?_).1
    have a := mono s t le_rfl h1 h2.le
    have b := mono (t + 1) u (by omega) h2 le_rfl
    omega
  exact moves s (all s le_rfl he.1).1 (all s le_rfl he.1).2 (quiet_epoch he quiet fun t h1 h2 =>
    (ev t (all t h1 h2.le).1 (all t h1 h2.le).2).2.2)

theorem Now.team {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∃ e, Team (placesAt r α c t) w.1.col e := by
  obtain ⟨-, e, he⟩ := id hC.framed
  exact ⟨e, team_of hn h2 w.2.2.2 (fun i => (he i).1) hC.near⟩

/-- The cells of the robots do not change. -/
theorem same_cells {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {i : Fin w.1.n} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β)
    (hne : ∀ j, j ≠ i → placesAt r α c (t + 1) j = placesAt r α c t j) :
    ∃ e, Team (placesAt r α c t) w.1.col e ∧ Team (placesAt r α c (t + 1)) w.1.col e := by
  obtain ⟨e, hT⟩ := hC.team hn h2
  exact ⟨e, hT, hT.moved (hC.order.1.imp And.left id) b0 b1 hi hne⟩

/-- **The service ends**: from a service to the final phase. -/
theorem service_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {s T k : ℕ} (hC : Now r α c Ξ s)
    (hS : Serve w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ)
    (hk : servePot (δ / α) w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ ≤ k) (hT : r.EpochsBetween (k + 1) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  have todo : ∀ t, Serve w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ →
      ¬ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ → ∃ f, OffRow w.1.col (placesAt r α c t) Ξ f := by
    intro t hS hF
    by_contra hno
    exact hF (serve_finish hS hno)
  refine phase_ends (α := α) (c := c) (q := δ / α) (r := r)
    (A := fun t => Now r α c Ξ t ∧ Serve w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (G := fun t => Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (M := fun t => servePot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (fun t ⟨hC, hS⟩ hG => ?_) (fun t ⟨hC, hS⟩ hG hall => ?_) ⟨hC, hS⟩ hk hT
  · have hF : ¬ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := fun hF => hG ⟨hC, hF⟩
    obtain ⟨hC', hev, hl⟩ := now_event hδ hr hn h2 hC
    have next : Serve w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ ∨
        Finish w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ := hC'.order.1.imp And.left id
    refine ⟨next.imp (fun a => ⟨hC', a⟩) fun a => ⟨hC', a⟩, fun hG' => ?_, fun i hi => (hl i hi).2⟩
    have hS' := next.resolve_right fun a => hG' ⟨hC', a⟩
    rcases hev with ⟨e1, e2⟩ | ⟨i, β, b0, b1, hi, hne, e2⟩ | ⟨i, e1, hu⟩
    · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
      have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
      exact .inl ⟨.inl ⟨e1, e2⟩, by simp only [e1, e2]⟩
    · have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
      obtain ⟨e, hT, hT'⟩ := same_cells hC hn h2 b0 b1 hi hne
      rw [e2] at hS'
      simp only [e2]
      rcases serve_event_move hq hT hT' hS hS' b1 hi hne with a | ⟨⟨a1, a2⟩, a3⟩ | a
      · exact .inl ⟨.inl ⟨a, e2⟩, by rw [a]⟩
      · exact .inl ⟨.inr ⟨e2, i, a1, a2, hne⟩, a3⟩
      · exact .inr a
    · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
      obtain ⟨e, hT⟩ := hC.team hn h2
      simp only [e1]
      rcases serve_event_look hq hT hS (todo t hS hF) hu with a | a
      · have a : aimsAt r α c (t + 1) = aimsAt r α c t := a
        exact .inl ⟨.inl ⟨e1, a⟩, by rw [a]⟩
      · exact .inr a
  · obtain ⟨e, hT⟩ := hC.team hn h2
    exact serve_moves hq hT hS (todo t hS fun hF => hG ⟨hC, hF⟩) hall

/-- One event of the final phase. -/
theorem finish_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t)
    (hF : Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) :
    (Now r α c Ξ (t + 1) ∧ Finish w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ) ∧
      ((Quiet r α c t ∧ finishPot (δ / α) w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ =
        finishPot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∨
        finishPot (δ / α) w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ <
          finishPot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  obtain ⟨hC', hev, -⟩ := now_event hδ hr hn h2 hC
  obtain ⟨e, hT⟩ := hC.team hn h2
  rcases hev with ⟨e1, e2⟩ | ⟨i, β, b0, b1, hi, hne, e2⟩ | ⟨i, e1, hu⟩
  · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
    have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
    rw [e1, e2]
    exact ⟨⟨hC', hF⟩, .inl ⟨.inl ⟨e1, e2⟩, rfl⟩⟩
  · have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
    have hT' := hT.moved (x' := placesAt r α c (t + 1)) (.inr hF) b0 b1 hi hne
    have hF' := finish_move (x' := placesAt r α c (t + 1)) hT hT' hF b0 b1 hi hne
    rw [e2]
    refine ⟨⟨hC', hF'⟩, ?_⟩
    rcases finish_event_move hq hT hT' hF hF' hi hne with a | ⟨⟨a1, a2⟩, a3⟩ | a
    · exact .inl ⟨.inl ⟨a, e2⟩, by rw [a]⟩
    · exact .inl ⟨.inr ⟨e2, i, a1, a2, hne⟩, a3⟩
    · exact .inr a
  · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
    have hF' : Finish w.1.col (placesAt r α c t) (aimsAt r α c (t + 1)) Ξ := by
      obtain ⟨Q, σ, β, s, h1, hσ, b0, b1, hQ, hs, hw, hne, -⟩ := hu
      have hFs := finish_shift (placesAt r α c t i).2 hF
      have hTs := team_shift hT (placesAt r α c t i).2
      have h0 : (lower (placesAt r α c t i).2 (placesAt r α c t) i).2 = 0 := sub_self _
      have hy : lower (placesAt r α c t i).2 (aimsAt r α c t) i =
          lower (placesAt r α c t i).2 (placesAt r α c t) i := by unfold lower; rw [show aimsAt r α c t i = _ from h1]; rfl
      have hz : lower (placesAt r α c t i).2 (aimsAt r α c (t + 1)) i =
          partWay (lower (placesAt r α c t i).2 (placesAt r α c t) i) s β := by
        unfold lower
        rw [show aimsAt r α c (t + 1) i = _ from hw]
        unfold partWay
        exact Prod.ext rfl (by simp only [placesAt]; ring)
      have hz' : ∀ j, j ≠ i → lower (placesAt r α c t i).2 (aimsAt r α c (t + 1)) j =
          lower (placesAt r α c t i).2 (aimsAt r α c t) j := fun j hj => by
        unfold lower; rw [show aimsAt r α c (t + 1) j = _ from hne j hj]; rfl
      have key : Finish w.1.col (lower (placesAt r α c t i).2 (placesAt r α c t))
          (lower (placesAt r α c t i).2 (aimsAt r α c (t + 1))) (Ξ - (placesAt r α c t i).2) := by
        rcases hs with ⟨hin, hs⟩ | ⟨-, b, hb, hw', hs⟩
        · exact finish_foll hTs hFs hQ h0 hin.foll hs hy b0 b1 hz hz'
        · exact finish_lead hTs hFs hQ h0 ⟨hb, hw'⟩ hs hy b0 b1 hz hz'
      have := finish_shift (-(placesAt r α c t i).2) key
      rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this
    rw [e1]
    refine ⟨⟨hC', hF'⟩, ?_⟩
    rcases finish_event_look hq hT hF hu with a | a
    · have a : aimsAt r α c (t + 1) = aimsAt r α c t := a
      exact .inl ⟨.inl ⟨e1, a⟩, by rw [a]⟩
    · exact .inr a

/-- **The final phase ends.** -/
theorem final_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {s T k : ℕ} (hC : Now r α c Ξ s)
    (hF : Finish w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ)
    (hk : finishPot (δ / α) w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ ≤ k) (hT : r.EpochsBetween (k + 1) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ (Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∧
      AtEnd w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  refine phase_ends (α := α) (c := c) (q := δ / α) (r := r)
    (A := fun t => Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (G := fun t => (Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∧
      AtEnd w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (M := fun t => finishPot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (fun t ⟨hC, hF⟩ _ => ?_) (fun t ⟨hC, hF⟩ hG hall => ?_) ⟨hC, hF⟩ hk hT
  · obtain ⟨a, a'⟩ := finish_event hδ hr hn h2 hC hF
    exact ⟨.inl a, fun _ => a', fun i hi => ((now_event hδ hr hn h2 hC).2.2 i hi).2⟩
  · obtain ⟨e, hT⟩ := hC.team hn h2
    exact hG ⟨⟨hC, hF⟩, finish_moves hq hT hF hall⟩

/-- **After the end nothing changes.** -/
theorem end_stays (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {s : ℕ} (hC : Now r α c Ξ s)
    (hF : Finish w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ)
    (hE : AtEnd w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ) : ∀ t ≥ s, Now r α c Ξ t ∧
      placesAt r α c t = placesAt r α c s ∧ aimsAt r α c t = aimsAt r α c s := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨hC, rfl, rfl⟩
  | succ t ht ih =>
    obtain ⟨hCt, e1, e2⟩ := ih
    obtain ⟨⟨a, -⟩, hev⟩ := finish_event hδ hr hn h2 hCt (by rw [e1, e2]; exact hF)
    obtain ⟨e, hT⟩ := hC.team hn h2
    refine ⟨a, ?_⟩
    rcases hev with ⟨⟨f1, f2⟩ | ⟨-, i, k1, -⟩, -⟩ | hlt
    · exact ⟨f1.trans e1, f2.trans e2⟩
    · rw [e1, e2, hE.rest] at k1; exact absurd rfl k1
    · rw [e1, e2, hE.pot hq hT] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- Equal places in folded units are equal places. -/
theorem places_inj {α c Ξ : ℝ} {t s : ℕ} (hC : Now r α c Ξ t) (hn : 5 ≤ w.1.n)
    (h : placesAt r α c t = placesAt r α c s) : r.posAt t = r.posAt s := by
  obtain ⟨hα, e, he⟩ := hC.framed
  funext i
  have h1 : shape w.1.n α c (r.posAt t) i = shape w.1.n α c (r.posAt s) i := congrFun h i
  have a := congrArg Prod.fst h1
  have b := congrArg Prod.snd h1
  have a : fold w.1.n ((r.posAt t i 0 - c) / α) = fold w.1.n ((r.posAt s i 0 - c) / α) := a
  have b : (r.posAt t i 1 - 0) / α = (r.posAt s i 1 - 0) / α := b
  have hc := (he i).1
  have := fold_sub hn (e i).isLt hc (a ▸ hc)
  have x1 : (r.posAt t i 0 - c) / α = (r.posAt s i 0 - c) / α := by linarith
  have x1 := (div_left_inj' hα.ne').1 x1
  have x2 := (div_left_inj' hα.ne').1 b
  ext k
  fin_cases k
  · show r.posAt t i 0 = r.posAt s i 0; linarith
  · show r.posAt t i 1 = r.posAt s i 1; linarith

/-- **At the end the colours are on different rows.** -/
theorem end_separated {n m : ℕ} {α c Ξ : ℝ} (hα : 0 < α) {p : Fin n → P} {y : Fin n → ℝ × ℝ} {col : Fin n → Fin m}
    {e : Fin n ≃ Fin n} (hT : Team (shape n α c p) col e) (hE : AtEnd col (shape n α c p) y Ξ) :
    Survey.Separation.SeparatedAt col (Survey.Separation.ParallelLines ![0, 1]) p := by
  set x := shape n α c p with hx
  -- the height of the row of a colour, in folded units
  obtain ⟨H, hH⟩ : ∃ H : Fin m → ℝ, H = fun k => if ∃ f, Foll n (x f).1 ∧ col f = k then row Ξ (rk (palette col) k)
      else if k ∈ palette col then Ξ else Ξ + 1 + k.val := ⟨_, rfl⟩
  have place : ∀ i, (x i).2 = H (col i) := by
    intro i
    rw [hH]; simp only
    rcases hT.foll_or i with hf | ⟨b, hl⟩
    · rw [ite_eq_left ⟨i, hf, rfl⟩]; exact hE.foll i hf
    · rcases hE.lead b i hl with ⟨hs, e1, -⟩ | ⟨hs, e1⟩
      · rw [ite_eq_left hs, e1]; rfl
      · unfold Shown at hs
        rw [ite_eq_right hs, ite_eq_left (mem_palette col i), e1]
  -- there is at most one colour that no follower has
  have one : ∀ i j, ¬ Shown col x i → ¬ Shown col x j → col i = col j := by
    intro i j hi hj
    obtain ⟨b, hl⟩ := (hT.foll_or i).resolve_left fun hf => hi ⟨i, hf, rfl⟩
    obtain ⟨b', hl'⟩ := (hT.foll_or j).resolve_left fun hf => hj ⟨j, hf, rfl⟩
    obtain ⟨k, hk, hkc⟩ := hT.twice i
    obtain ⟨b₂, hl₂⟩ := (hT.foll_or k).resolve_left fun hf => hi ⟨k, hf, hkc⟩
    by_cases h1 : b' = b
    · rw [hT.lead_one hl (h1 ▸ hl')]
    · by_cases h3 : b₂ = b
      · exact absurd (hT.lead_one (h3 ▸ hl₂) hl) hk
      · obtain rfl := base_third hl.1 hl'.1 hl₂.1 h1 h3
        rw [← hkc, hT.lead_one hl₂ hl']
  have inj : ∀ k k', H k = H k' → k = k' := by
    intro k k' hkk
    rw [hH] at hkk; simp only at hkk
    have low : ∀ {k}, k ∈ palette col → row Ξ (rk (palette col) k) < Ξ := by
      intro k hk
      have : (1 : ℝ) ≤ rk (palette col) k := by exact_mod_cast rk_pos hk
      unfold row; linarith
    have mem : ∀ {k}, (∃ f, Foll n (x f).1 ∧ col f = k) → k ∈ palette col := by
      rintro k ⟨f, -, rfl⟩; exact mem_palette col f
    have up : ∀ k : Fin m, (0 : ℝ) ≤ (k.val : ℝ) := fun k => Nat.cast_nonneg _
    by_cases h1 : ∃ f, Foll n (x f).1 ∧ col f = k <;> by_cases h2 : ∃ f, Foll n (x f).1 ∧ col f = k'
    · rw [ite_eq_left h1, ite_eq_left h2] at hkk
      refine rk_inj (mem h1) (mem h2) ?_
      have : (rk (palette col) k : ℝ) = rk (palette col) k' := by unfold row at hkk; linarith
      exact_mod_cast this
    · rw [ite_eq_left h1, ite_eq_right h2] at hkk
      have := low (mem h1); have := up k'
      split_ifs at hkk <;> linarith
    · rw [ite_eq_right h1, ite_eq_left h2] at hkk
      have := low (mem h2); have := up k
      split_ifs at hkk <;> linarith
    · rw [ite_eq_right h1, ite_eq_right h2] at hkk
      have := up k; have := up k'
      split_ifs at hkk with a1 a2 a2
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a1
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 a2
        exact one i j h1 h2
      · linarith
      · linarith
      · exact Fin.ext (by exact_mod_cast (by linarith : (k.val : ℝ) = k'.val))
  refine ⟨0, fun k => Survey.Separation.Line ![0, 1] (α * H k), fun k => ⟨_, rfl⟩, ?_, ?_⟩
  · intro k k' hne
    exact Survey.Separation.parallelLines_disjoint fun h => hne (inj k k' (mul_left_cancel₀ hα.ne' h))
  · intro i
    show (p i) ∈ Survey.Separation.Line ![0, 1] (α * H (col i))
    rw [← place]
    have : (x i).2 = (p i 1 - 0) / α := rfl
    simp only [Survey.Separation.Line, Set.mem_ofPred_eq, this, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

end runs

/-! ## From a clean state to the goal -/

section goal

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **The epochs of the service and of the final phase**, for a spacing `α` that the start allows. -/
theorem budget {n κ : ℕ} {α δ W H : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ n) (hκ : 2 * κ ≤ n)
    (hs : 2 * (α * half n) ≤ W + 2 * H) :
    (n * (8 * need (δ / α) (1 / 3) + 4 + 2 * need (δ / α) (κ + 1 / 2)) + 2 * (4 * need (δ / α) (1 / 3) + 2) + n + 1) +
      (3 * (n * (2 * need (δ / α) (1 / 2))) + 2 * (4 * need (δ / α) (κ + 1 / 2) + 2) + n + 1) ≤
      96 * (n * (⌈H / δ⌉₊ + ⌈W / δ⌉₊)) := by
  have hq : 0 < δ / α := div_pos hδ hα
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hκr : 2 * (κ : ℝ) ≤ n := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set N := need (δ / α) (κ + 1 / 2) with hN
  have a1 : need (δ / α) (1 / 3) ≤ N := need_mono hq (by linarith)
  have a2 : need (δ / α) (1 / 2) ≤ N := need_mono hq (by linarith)
  have a3 : 1 ≤ N := Nat.one_le_ceil_iff.2 (div_pos (by linarith) hq)
  have a4 : N ≤ 2 * (⌈H / δ⌉₊ + ⌈W / δ⌉₊) := by
    refine Nat.ceil_le.2 ?_
    have e1 : ((κ : ℝ) + 1 / 2) / (δ / α) = (κ + 1 / 2) * α / δ := by field_simp
    have e2 : ((κ : ℝ) + 1 / 2) * α ≤ W + 2 * H := by
      have : half n = ((n : ℝ) - 1) / 2 := rfl
      rw [this] at hs
      nlinarith
    have c1 := Nat.le_ceil (H / δ)
    have c2 := Nat.le_ceil (W / δ)
    have c3 : (0 : ℝ) ≤ ⌈W / δ⌉₊ := Nat.cast_nonneg _
    rw [e1]
    calc _ ≤ (W + 2 * H) / δ := div_le_div_of_nonneg_right e2 hδ.le
      _ = W / δ + 2 * (H / δ) := by ring
      _ ≤ _ := by push_cast; linarith
  set E := ⌈H / δ⌉₊ + ⌈W / δ⌉₊ with hE
  have b1 : n * (8 * need (δ / α) (1 / 3) + 4 + 2 * N) ≤ n * (14 * N) := Nat.mul_le_mul_left n (by omega)
  have b2 : n * (2 * need (δ / α) (1 / 2)) ≤ n * (2 * N) := Nat.mul_le_mul_left n (by omega)
  have b3 : 5 * N ≤ n * N := Nat.mul_le_mul_right N hn
  have b4 : n * 1 ≤ n * N := Nat.mul_le_mul_left n a3
  have b5 : n * N ≤ n * (2 * E) := Nat.mul_le_mul_left n a4
  have c1 : n * (14 * N) = 14 * (n * N) := by ring
  have c2 : n * (2 * N) = 2 * (n * N) := by ring
  have c3 : n * (2 * E) = 2 * (n * E) := by ring
  omega

/-- **The service phase, from a clean state**: the colours are separated and nobody moves any more after `96` times
`epochs` epochs, if the spacing of the grid is one that the start allows. -/
theorem clean_serves (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {s T : ℕ} (hC : Clean α c (r.posAt s) (aimAt r s) w.1.col)
    (hs : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (96 * epochs δ w.1) s T) :
    asyncGoal.holdsFrom w.1.col r.posAt T := by
  obtain ⟨hFr, hN, Ξ, hO⟩ := (clean_iff hn h2 w.2.2.2).1 hC
  have hC : Now r α c Ξ s := ⟨hFr, hN, hO⟩
  have hα := hFr.1
  have hq : 0 < δ / α := div_pos hδ hα
  have hb := budget (κ := (palette w.1.col).card) hδ hα hn (two_colours_le w) hs
  obtain ⟨T₁, h1, h3⟩ := epochs_add _ (epochs_fewer hT hb)
  -- the service
  obtain ⟨t₁, a1, a2, hC₁, hF₁⟩ : ∃ t, s ≤ t ∧ t ≤ T₁ ∧ Now r α c Ξ t ∧
      Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := by
    rcases hC.order.1 with ⟨hS, -⟩ | hF
    · obtain ⟨e, hTe⟩ := hC.team hn h2
      exact service_ends hδ hr hn h2 hC hS (servePot_le hq hTe hS) h1
    · exact ⟨s, le_rfl, epochs_le h1, hC, hF⟩
  -- the final phase
  obtain ⟨e, hTe⟩ := hC₁.team hn h2
  obtain ⟨t₂, b1, b2, ⟨hC₂, hF₂⟩, hE⟩ := final_ends hδ hr hn h2 hC₁ hF₁ (finishPot_le hq hTe hF₁ hC₁.order.2)
    (epochs_earlier a2 h3)
  have stay := end_stays hδ hr hn h2 hC₂ hF₂ hE
  have same : ∀ t ≥ t₂, r.posAt t = r.posAt t₂ := fun t ht => places_inj (stay t ht).1 hn (stay t ht).2.1
  obtain ⟨e₂, hTe₂⟩ := hC₂.team hn h2
  refine ⟨![0, 1], fun h => by simpa using congrFun h 1, fun t ht => (same t (b2.trans ht)).trans (same T b2).symm, ?_⟩
  rw [same T b2]
  exact end_separated hα hTe₂ hE

end goal

/-! ## Up to the first frame the third and the sixth revision run alike -/

section transfer

variable {δ : ℝ} {w : SepWorld}

/-- Without a frame the third and the sixth revision have the same rules. -/
theorem step_three {m : ℕ} {σ : ℝ} {own : P} {O : Seen m} (hno : ¬ ∃ α c, IsFrame (O.card + 1) α c (pos own O)) (t : P) :
    Step σ own O t ↔ Three.Step σ own O t := by
  have h1 : ¬ ∃ α c, InFrame (O.card + 1) α c (pos own O) := fun ⟨α, c, h, _⟩ => hno ⟨α, c, h⟩
  have h2 : ¬ ∃ α c, Three.InFrame (O.card + 1) α c (pos own O) := fun ⟨α, c, h, _⟩ => hno ⟨α, c, h⟩
  unfold Step Three.Step
  refine sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl
    (sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl ?_))))
  simp only [Sel, h1, h2, hno, false_and, not_false_eq_true, true_and, false_or]

/-- The two programs compute the same in a *Look* in which there is no frame. -/
theorem dest_three {n m : ℕ} {δ : ℝ} {adv : PlaneAdv n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {cfg : Fin n → P × Fin m} (hp : Function.Injective fun j => (cfg j).1)
    (hc : ∀ i, ∃ j, j ≠ i ∧ (cfg j).2 = (cfg i).2)
    (hs : ¬ ∃ α c, IsFrame n α c (Finset.univ.image fun j => (cfg j).1)) (i : Fin n) :
    program.dest m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) =
      Three.program.dest m
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) := by
  have h1 := program_look δ adv cfg i hF
  have h2 := Three.program_look δ adv cfg i hF
  have hv : Two.ViewOf (fun j => (cfg j).1) (fun j => (cfg j).2) i (othersOf cfg i) := Two.viewOf hp hc i
  have hsame : ∀ σ, worldDest σ (cfg i).1 (othersOf cfg i) = Three.worldDest σ (cfg i).1 (othersOf cfg i) := fun σ =>
    congrArg (only (cfg i).1) (funext fun t => propext (step_three (by
      have a := hv.card
      have b := hv.pos_eq
      rw [a, b]; exact hs) t))
  rw [hsame, ← h2] at h1
  have := congrArg (adv.frames i).toLocal h1
  rwa [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at this

/-- The run of the third revision with the same events and choices. -/
def threeRun (r : SepERun (axesAt δ) program w.1 w.junk) :
    SepERun (axesAt δ) Three.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem threeRun_kind (r : SepERun (axesAt δ) program w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((threeRun r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (threeRun_kind r t) (r.adv t) (r.ev t) i

theorem threeRun_admitted {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (threeRun r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    refine ⟨t, ht, h.1, ?_⟩
    obtain ⟨y, hy⟩ := h.2
    have := threeRun_kind r t i
    rw [hy] at this
    cases h' : ((threeRun r).state t).phase i with
    | idle => rw [h'] at this; exact this.elim
    | looked a cf => rw [h'] at this; exact this.elim
    | moving y => exact ⟨y, rfl⟩, hr.2.2⟩

/-- **Up to the first frame the two runs are in the same state.** -/
theorem threeRun_state {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∀ t, (∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
      (threeRun r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ (Function.Injective fun j => (cf j).1) ∧
          (∀ j, (cf j).2 = w.1.col j) ∧ ¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image fun j => (cf j).1)
  | 0, _ => ⟨rfl, fun i a cf h => by cases h⟩
  | t + 1, hT => by
    obtain ⟨he, hl⟩ := threeRun_state hr hn h2 t fun s hs => hT s (by omega)
    have hpos : (threeRun r).posAt t = r.posAt t := by
      funext i
      show (((threeRun r).state t).conf i).1.1 = _
      rw [he]; rfl
    have hinj : Function.Injective (r.posAt t) := by
      rw [← hpos]
      have hno : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image ((threeRun r).posAt t)) := by
        rw [hpos]; exact hT t (by omega)
      cases phase_all (threeRun_admitted hr) hn h2 t with
      | framed α' c' h => exact absurd h.isFrame (hno _ _)
      | early h _ _ => exact h.injective w.2.2.1
      | row L R k h _ => exact fun a b e => h.inj (congrArg (fun q : P => q 0) e)
    have hcol : ∀ j, ((r.state t).seen j).2 = w.1.col j := fun j => (coloured_at hr t j).1
    have hsh : ¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image fun j => ((r.state t).seen j).1) :=
      fun ⟨α, c, h⟩ => hT t (by omega) α c h
    have hinj : Function.Injective fun j => ((r.state t).seen j).1 := hinj
    have hF : FramesOk (framesValue (axesAt δ).frames) (r.adv t) := hr.2.2.left t
    show ((threeRun r).state t).run _ _ (r.adv t) (r.ev t) = (r.state t).run _ _ (r.adv t) (r.ev t) ∧
      ∀ i a cf, ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = .looked a cf → _
    rw [he]
    generalize r.state t = s at hl hinj hsh hcol
    have upd : ∀ (j : Fin w.1.n) (p : Phase (colouredSystem (axesAt δ) w.1.n w.1.m)),
        (∀ a cf, p ≠ .looked a cf) → ∀ i a cf, Function.update s.phase j p i = .looked a cf →
          s.phase i = .looked a cf := by
      intro j p hp i a cf h
      by_cases hj : i = j
      · subst hj; rw [Function.update_self] at h; exact absurd h (hp a cf)
      · rwa [Function.update_of_ne hj] at h
    cases r.ev t with
    | idle => exact ⟨rfl, hl⟩
    | look j =>
      refine ⟨rfl, fun i a cf h => ?_⟩
      cases hp : s.phase j with
      | idle =>
        simp only [EState.run, hp] at h
        by_cases hj : i = j
        · subst hj
          rw [Function.update_self] at h
          injection h with h1 h2
          subst h1 h2
          exact ⟨hF, hinj, hcol, hsh⟩
        · rw [Function.update_of_ne hj] at h; exact hl i a cf h
      | looked a' cf' => simp only [EState.run, hp] at h; exact hl i a cf h
      | moving y => simp only [EState.run, hp] at h; exact hl i a cf h
    | compute j =>
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp]; exact ⟨trivial, hl⟩
      | moving y => simp only [EState.run, hp]; exact ⟨trivial, hl⟩
      | looked a' cf' =>
        obtain ⟨h1, h2, h3, h4⟩ := hl j a' cf' hp
        have hd := dest_three h1 h2 (fun i => by
          obtain ⟨j, a, b⟩ := w.2.2.2 i; exact ⟨j, a, by rw [h3, h3, b]⟩) h4 j
        simp only [EState.run, hp]
        refine ⟨EState.ext' rfl ?_, fun i a cf h => hl i a cf (upd j _ (by simp) i a cf h)⟩
        exact congrArg (fun D => Function.update s.phase j
          (Phase.moving ((colouredSystem (axesAt δ) w.1.n w.1.m).move a' cf' j D))) hd.symm
    | progress j q =>
      refine ⟨rfl, fun i a cf h => hl i a cf ?_⟩
      cases hp : s.phase j with
      | idle => simpa only [EState.run, hp] using h
      | looked a' cf' => simpa only [EState.run, hp] using h
      | moving y =>
        simp only [EState.run, hp] at h
        split_ifs at h <;> exact h
    | arrive j =>
      refine ⟨rfl, fun i a cf h => ?_⟩
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp] at h; exact hl i a cf h
      | looked a' cf' => simp only [EState.run, hp] at h; exact hl i a cf h
      | moving y =>
        simp only [EState.run, hp] at h
        exact hl i a cf (upd j _ (by simp) i a cf h)

/-- Up to the first frame places and targets of the two runs agree. -/
theorem threeRun_same {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (h0 : ∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) :
    (threeRun r).posAt t = r.posAt t ∧ Three.aimAt (threeRun r) t = aimAt r t := by
  obtain ⟨he, hl⟩ := threeRun_state hr hn h2 t h0
  constructor
  · funext i
    show (((threeRun r).state t).conf i).1.1 = _
    rw [he]; rfl
  · funext i
    show Two.aimBy Three.program ((threeRun r).state t) i = Two.aimBy program (r.state t) i
    rw [he]
    unfold Two.aimBy
    cases hp : (r.state t).phase i with
    | idle => rfl
    | moving y => rfl
    | looked a cf =>
      obtain ⟨h1, h2, h3, h4⟩ := hl i a cf hp
      have hd := dest_three h1 h2 (fun i => by
        obtain ⟨j, a, b⟩ := w.2.2.2 i; exact ⟨j, a, by rw [h3, h3, b]⟩) h4 i
      simp only [Two.stopBy]
      rw [hd]

/-- The first frame of a run. -/
theorem first_frame {r : SepERun (axesAt δ) program w.1 w.junk} {t : ℕ}
    (h : ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) :
    ∃ s ≤ t, (∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) ∧
      ∀ u < s, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u)) := by
  have hex : ∃ s, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt s)) := ⟨t, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun u hu α c hF => Nat.find_min hex hu ⟨α, c, hF⟩⟩

/-- **P2-c for the sixth revision**: whenever the places are a frame, all targets are in the cells of their robots. -/
theorem p2_enter : P2_enter := by
  intro δ hδ w r hr hn h2 α c t hF
  obtain ⟨s, hst, ⟨α₀, c₀, h1⟩, h0⟩ := first_frame ⟨α, c, hF⟩
  obtain ⟨e1, e2⟩ := threeRun_same hr hn h2 h0
  have hFr := Three.p2_enter δ hδ w (threeRun r) (threeRun_admitted hr) hn h2 α₀ c₀ s (by rw [e1]; exact h1)
  rw [e1, e2] at hFr
  have := p2_frame δ hδ w r hr hn h2 α₀ c₀ s hFr t hst
  obtain ⟨rfl, rfl⟩ := frame_same hn hF this.isFrame
  exact this

/-- **P5-b1 for the sixth revision**: a frame that is new is a level row. -/
theorem enterRow : EnterRow := by
  intro δ _ w r hr hn h2 α c t h0 h1
  obtain ⟨e1, -⟩ := threeRun_same hr hn h2 (t := t) fun s hs => h0 s hs.le
  obtain ⟨f1, f2⟩ := threeRun_same hr hn h2 (t := t + 1) fun s hs => h0 s (by omega)
  have := enter_row (threeRun_admitted hr) hn h2 (t := t) (α := α) (c := c) (by rw [e1]; exact h0 t le_rfl)
    (by rw [f1]; exact h1)
  rwa [f1, f2] at this

/-- **P5-b2 for the sixth revision**: the spacing of the first frame is bounded by the size of the start. -/
theorem spacing : Spacing := by
  intro δ _ w r hr hn h2 α c t h0 h1
  obtain ⟨e1, -⟩ := threeRun_same hr hn h2 (t := t) h0
  exact spacing_le (threeRun_admitted hr) hn h2 (t := t) (α := α) (c := c)
    (fun s hs => by rw [(threeRun_same hr hn h2 (t := s) fun u hu => h0 u (hu.trans hs)).1]; exact h0 s hs)
    (by rw [e1]; exact h1)

/-- **The spacing of every frame of a run** is bounded by the size of the start. -/
theorem frame_spacing (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) :
    2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 := by
  obtain ⟨s, hst, ⟨α₀, c₀, h1⟩, h0⟩ := first_frame ⟨α, c, hF⟩
  have hFr := p2_frame δ hδ w r hr hn h2 α₀ c₀ s (p2_enter δ hδ w r hr hn h2 α₀ c₀ s h1) t hst
  obtain ⟨rfl, rfl⟩ := frame_same hn hF hFr.isFrame
  exact spacing δ hδ w r hr hn h2 _ _ s h0 h1

end transfer

/-! ## From a level row to a clean state

The rule on a level row is that of the third revision; the proofs are those of `Async/ThreeClean.lean`, for this run. -/

/-- An equidistant level row is a clean state of the sixth revision. -/
theorem clean_row {n m : ℕ} {α c L R : ℝ} {p g : Fin n → P} {k : Fin n ≃ Fin n} {col : Fin n → Fin m} (hn : 5 ≤ n)
    (h2 : ∃ i j, col i ≠ col j) (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : Two.OnRow p g L R k)
    (he : Equi n α c (Finset.univ.image p)) : Clean α c p g col := by
  obtain ⟨hF, hN, Ξ, hC⟩ := clean_of_row (α := α) (c := c) hn h2 hc h he
  obtain rfl := h.equi_idle hn he
  obtain ⟨hα, e, hcell⟩ := id hF
  have hT := team_of (col := col) hn h2 hc (fun i => (hcell i).1) hN
  have hlev : ∀ i j, (shape n α c g i).2 = (shape n α c g j).2 := fun i j => by
    show (g i 1 - 0) / α = (g j 1 - 0) / α
    rw [h.row i j]
  have home : ∀ b l, Leads (shape n α c g) b l → (shape n α c g l).1 = b := fun b l hl => level_home hT hC hlev hl
  have top : Serve col (shape n α c g) (shape n α c g) Ξ → ∀ b l, Leads (shape n α c g) b l →
      shape n α c g l = (b, Ξ) := by
    intro hS b l hl
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl
    have hx := home b l hl
    rw [ex] at hx ⊢
    exact onWay_col hT hl.1 hf ho s0 s1 hx
  refine (clean_iff hn h2 hc).2 ⟨hF, hN, Ξ, ?_, fun b l hl _ _ => ?_⟩
  · refine hC.imp (fun hS => ⟨hS, fun b l hl => ?_⟩) id
    rw [top hS b l hl]
    exact ⟨ordAt_base hT hl.1, ordAt_base hT hl.1⟩
  · rcases hC with hS | hF
    · rw [top hS b l hl]; exact row_card_le _ _
    · obtain ⟨f, hf, hg⟩ := finish_two_right hT hF
      rw [hlev l f, sub_eq_zero.1 hg]
      exact row_card_le_rowOf col Ξ f

section row

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}
variable (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)

include hr hn h2

omit hn h2 in
/-- The target after a *Look*, with the minimum move. -/
theorem look_aim {t : ℕ} {i : Fin w.1.n} (hp : Function.Injective (r.posAt t)) (hl : r.Looks t i) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), NonRigidMove δ (r.posAt t i) D (aimAt r (t + 1) i) ∧
      Two.ViewOf (r.posAt t) w.1.col i O ∧ Step σ (r.posAt t i) O D := by
  have hF := hr.2.2.left t
  have e : aimAt r (t + 1) i = Two.stopBy program δ (r.adv t) (r.state t).seen i := by
    show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hl.1]
    simp [EState.run, hl.2, Two.aimBy]
  rw [show (r.state t).seen = fun j => (r.posAt t j, w.1.col j) from
    funext fun j => Prod.ext rfl (coloured_at hr t j).1] at e
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (r.posAt t j, w.1.col j)
  have hmv := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl (r.adv t) cfg i
    (program.dest w.1.m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look (r.adv t) cfg i)))
  rw [program_look δ (r.adv t) cfg i hF] at hmv
  refine ⟨_, _, _, ?_, Two.viewOf hp w.2.2.2 i,
    worldDest_spec (AxisMap.ofFrame ((r.adv t).frames i) (hF i)).hε (scene_of_world w.2 hp i)⟩
  rw [e]; exact hmv

omit hr hn h2 in
/-- A robot that completes its cycle is at its target. -/
theorem completes_aim {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) : r.posAt (t + 1) i = aimAt r t i := by
  obtain ⟨y, hy, h⟩ := pos_of_completes_moving (r := r) hi
  have e : aimAt r t i = y := by
    show Two.aimBy program (r.state t) i = y
    unfold Two.aimBy; rw [hy]
  rw [e]; exact h

/-- The frame invariant holds for ever. -/
theorem framed_from {s : ℕ} {α c : ℝ} (h : Framed α c (r.posAt s) (aimAt r s)) :
    ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := fun t ht => by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact framed_succ hr hn h2 ih

/-- A row stays a row, with the same equidistant places, until it is equidistant. -/
theorem row_until {s : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (h : Two.OnRow (r.posAt s) (aimAt r s) L R k) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → Two.Uneven w.1.n (r.posAt u)) →
      Two.OnRow (r.posAt t) (aimAt r t) L R k := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hu
    have h := ih fun u h1 h3 => hu u h1 (by omega)
    rcases (run_event hr (fun a b e => h.inj (congrArg (fun q : P => q 0) e))).1 with
      ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, -, hD⟩
    · rw [hp, hg]; exact h
    · rw [hp, hg]; exact h.move hq
    · rcases rule_cases hn hv h2 h.inj hD with ⟨-, hD⟩ | ⟨hno, -⟩
      · rw [hp, hg]; exact h.look hn hv h0 h1 hD hz
      · exact absurd (hu t ht (by omega)) hno

/-- One event on a row in a frame: no target gets farther from the equidistant place of its robot, and a robot
that looks aims at this place or `δ` closer to it. -/
theorem row_step {t : ℕ} {α c L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (hF : Framed α c (r.posAt t) (aimAt r t)) (hu : Two.Uneven w.1.n (r.posAt t))
    (h : Two.OnRow (r.posAt t) (aimAt r t) L R k) (h' : Two.OnRow (r.posAt (t + 1)) (aimAt r (t + 1)) L R k)
    (i : Fin w.1.n) :
    |aimAt r (t + 1) i 0 - Two.place w.1.n L R (k i)| ≤ |aimAt r t i 0 - Two.place w.1.n L R (k i)| ∧
      (r.Looks t i → aimAt r (t + 1) i 0 = Two.place w.1.n L R (k i) ∨
        |aimAt r (t + 1) i 0 - Two.place w.1.n L R (k i)| ≤
          |aimAt r t i 0 - Two.place w.1.n L R (k i)| - δ) := by
  have hinj : Function.Injective (r.posAt t) := fun a b e => h.inj (congrArg (fun q : P => q 0) e)
  constructor
  · rcases (run_event hr hinj).1 with ⟨-, hg⟩ | ⟨-, -, -, -, hg⟩ | ⟨j, z, -, -, -, -, hj, hp, hg, -⟩
    · rw [hg]
    · rw [hg]
    · by_cases hij : i = j
      · subst hij
        have hw := h'.way i
        rw [hp, ← hj] at hw
        rcases hw with ⟨a, b⟩ | ⟨a, b⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [hg, Function.update_of_ne hij]
  · intro hl
    obtain ⟨σ, D, O, hmv, hv, hD⟩ := look_aim hr hinj hl
    have hi : aimAt r t i = r.posAt t i := by
      show Two.aimBy program (r.state t) i = _
      unfold Two.aimBy; rw [hl.2]; rfl
    rcases rule_cases hn hv h2 h.inj hD with ⟨-, d1, a, ha, b, hb, hab, z, hz, hD0⟩ | ⟨hno, -⟩
    swap
    · exact absurd hu hno
    rw [hv.pos_eq] at ha hb hab hz
    obtain rfl := h.spot hn hab ha hb hz
    have d0 : D 0 = Two.place w.1.n L R (k i) := by
      rcases hD0 with ⟨⟨q, hq, hle⟩, -⟩ | ⟨-, e⟩
      swap
      · exact e
      exfalso
      obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
      obtain ⟨hα, e, he⟩ := hF
      have hpl := row_places hn hα (fun i => (he i).1) h i
      have hc := plane_between hn hα (z := r.posAt t j 0) (he i).1 hpl (by
        simp only at hle
        rcases le_total (r.posAt t i 0) (r.posAt t j 0) with a1 | a1 <;>
          rcases le_total (r.posAt t j 0) (Two.place w.1.n L R (k i)) with a2 | a2
        · exact .inl ⟨a1, a2⟩
        · rcases a1.eq_or_lt with a1 | a1
          · exact absurd (h.inj a1.symm) hj
          · rcases a2.eq_or_lt with a2 | a2
            · exact .inl ⟨a1.le, a2.symm.le⟩
            · nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 a2)]
        · rcases a1.eq_or_lt with a1 | a1
          · exact absurd (h.inj a1) hj
          · rcases a2.eq_or_lt with a2 | a2
            · exact .inr ⟨a2.symm.le, a1.le⟩
            · nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 a2)]
        · exact .inr ⟨a2, a1⟩)
      exact hj (e.injective (Fin.ext ((he j).1.index hn hc)))
    obtain ⟨β, b0, b1, hb'⟩ := Two.Pre.seg hmv.1
    rcases hmv.2 with e | hδ
    · left; rw [e, d0]
    · right
      rw [hi]
      have e1 := hb' 1
      rw [d1, sub_self, mul_zero, add_zero] at e1
      have hd : dist (r.posAt t i) (aimAt r (t + 1) i) = |r.posAt t i 0 - aimAt r (t + 1) i 0| := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, e1, dist_self, Real.dist_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hd] at hδ
      have e0 := hb' 0
      rw [d0] at e0
      generalize aimAt r (t + 1) i 0 = A at *
      generalize r.posAt t i 0 = B at *
      generalize Two.place w.1.n L R (k i) = G at *
      have f1 : A - G = (1 - β) * (B - G) := by rw [e0]; ring
      have f2 : B - A = β * (B - G) := by rw [e0]; ring
      rw [f1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
      rw [f2, abs_mul, abs_of_nonneg b0] at hδ
      linarith

/-- **A level row in a frame becomes equidistant**: `N + 1` epochs are enough if `N δ` is at least its width. -/
theorem row_reach {s T N : ℕ} {α c L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (hF : Framed α c (r.posAt s) (aimAt r s)) (h : Two.OnRow (r.posAt s) (aimAt r s) L R k)
    (hN : R - L ≤ N * δ) (hE : r.EpochsBetween (N + 1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Two.OnRow (r.posAt u) (aimAt r u) L R k ∧ ¬ Two.Uneven w.1.n (r.posAt u) := by
  have hrn : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hsT := epochs_le hE
  by_contra hno
  -- otherwise the row is uneven up to `T`
  have all : ∀ t, s ≤ t → t ≤ T → Two.OnRow (r.posAt t) (aimAt r t) L R k ∧ Two.Uneven w.1.n (r.posAt t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro h1 h3
      have ho := row_until hr hn h2 h t h1 fun u a b => (ih u b a (by omega)).2
      refine ⟨ho, ?_⟩
      by_contra hu
      exact hno ⟨t, h1, h3, ho, hu⟩
  have hFr := framed_from hr hn h2 hF
  set π : Fin w.1.n → ℝ := fun i => Two.place w.1.n L R (k i) with hπ
  have step : ∀ t, s ≤ t → t < T → ∀ i, |aimAt r (t + 1) i 0 - π i| ≤ |aimAt r t i 0 - π i| ∧
      (r.Looks t i → aimAt r (t + 1) i 0 = π i ∨ |aimAt r (t + 1) i 0 - π i| ≤ |aimAt r t i 0 - π i| - δ) :=
    fun t a b i => row_step hr hn h2 (hFr t a) (all t a b.le).2 (all t a b.le).1 (all (t + 1) (by omega) b).1 i
  have mono : ∀ a b, s ≤ a → a ≤ b → b ≤ T → ∀ i, |aimAt r b i 0 - π i| ≤ |aimAt r a i 0 - π i| := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ => le_rfl
    | succ b hb ih => exact fun hT i => ((step b (by omega) (by omega) i).1).trans (ih (by omega) i)
  have drop : ∀ m a b (B : ℝ), s ≤ a → b ≤ T → (∀ i, |aimAt r a i 0 - π i| ≤ B) → r.EpochsBetween m a b →
      ∀ i, |aimAt r b i 0 - π i| ≤ max 0 (B - m * δ) := by
    intro m
    induction m with
    | zero =>
      intro a b B ha hb hB hE i
      refine ((mono a b ha hE hb i).trans (hB i)).trans ?_
      rw [Nat.cast_zero, zero_mul, sub_zero]; exact le_max_right _ _
    | succ m ih =>
      rintro a b B ha hb hB ⟨u, he, hE⟩ i
      have hub := epochs_le hE
      have one : ∀ i, |aimAt r u i 0 - π i| ≤ max 0 (B - δ) := by
        intro i
        obtain ⟨y, z, a1, a2, a3, a4, -⟩ := he.2 i
        refine (mono (y + 1) u (by omega) (by omega) (by omega) i).trans ?_
        have hy := (mono a y ha a1 (by omega) i).trans (hB i)
        rcases (step y (by omega) (by omega) i).2 a4 with e | e
        · rw [e, sub_self, abs_zero]; exact le_max_left _ _
        · exact (e.trans (by linarith)).trans (le_max_right _ _)
      refine (ih u b _ (ha.trans he.1) hb one hE i).trans ?_
      push_cast
      rcases le_total 0 (B - δ) with hB' | hB'
      · rw [max_eq_right hB']
        exact max_le_max le_rfl (by linarith)
      · rw [max_eq_left hB']
        by_cases hδ : 0 ≤ δ
        · refine max_le (le_max_left _ _) ((?_ : _ ≤ (0 : ℝ)).trans (le_max_left _ _))
          have : (0 : ℝ) ≤ m * δ := mul_nonneg (Nat.cast_nonneg _) hδ
          linarith
        · exfalso
          have := (abs_nonneg _).trans (hB i)
          linarith
  obtain ⟨v, hv, ⟨u, he, huT⟩⟩ := epochs_add N hE
  have huT : u ≤ T := huT
  have hsv := epochs_le hv
  have hvu := he.1
  have start : ∀ i, |aimAt r s i 0 - π i| ≤ R - L := by
    intro i
    have h1 := h.ends hn i
    have hk1 : ((k i : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (k i).isLt
    have b0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) (by linarith)
    have b1 : ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hlt := h.lt
    have p0 : L ≤ π i := by show L ≤ L + _; nlinarith
    have p1 : π i ≤ R := by show L + _ ≤ R; nlinarith
    rw [abs_le]
    rcases h.way i with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> simp only [hπ] at * <;> linarith [h1.1, h1.2]
  have zero : ∀ t, v ≤ t → t ≤ T → ∀ i, aimAt r t i 0 = π i := by
    intro t h1 h3 i
    have a := (mono v t hsv h1 h3 i).trans (drop N s v _ le_rfl (by omega) start hv i)
    rw [max_eq_left (by linarith)] at a
    exact sub_eq_zero.1 (abs_nonpos_iff.1 a)
  have there : ∀ i, r.posAt T i 0 = π i := by
    intro i
    obtain ⟨y, z, a1, a2, a3, -, a5⟩ := he.2 i
    have key : ∀ t ≥ z + 1, t ≤ T → r.posAt t i 0 = π i := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [completes_aim a5]; exact zero z (by omega) (by omega) i
      | succ t ht ih =>
        intro hT
        have ih := ih (by omega)
        have hro := (all t (by omega) (by omega)).1
        rcases (run_event hr (fun a b e => hro.inj (congrArg (fun q : P => q 0) e))).1 with
          ⟨hp, -⟩ | ⟨j, q, hq, hp, -⟩ | ⟨j, z, -, -, -, -, -, hp, -⟩
        · rw [hp]; exact ih
        · rw [hp]
          by_cases hj : i = j
          · subst hj
            obtain ⟨β, -, -, e⟩ := Two.Pre.seg hq
            rw [Function.update_self, e 0, ih, zero t (by omega) (by omega) i]; ring
          · rw [Function.update_of_ne hj]; exact ih
        · rw [hp]; exact ih
    exact key T (by omega) le_rfl
  refine (all T hsT le_rfl).2.2 ⟨(R - L) / ((w.1.n : ℝ) - 1), (L + R) / 2, ?_, fun i hi => ?_⟩
  · exact div_pos (sub_pos.2 h.lt) (by linarith)
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (k.symm ⟨i, hi⟩)), ?_⟩
    rw [there]
    simp only [hπ, Equiv.apply_symm_apply]
    have h1 : (w.1.n : ℝ) - 1 ≠ 0 := by linarith
    have h3 : R - L ≠ 0 := (sub_pos.2 h.lt).ne'
    unfold Two.place half
    field_simp
    ring

/-- **From a level row in a frame to a clean state** in `3 epochs` epochs, if the frame is not wider than the start
allows (`spacing_le`). -/
theorem row_clean (hδ : 0 < δ) {s T : ℕ} {α c : ℝ} (hF : Framed α c (r.posAt s) (aimAt r s))
    (h : RowPhase (r.posAt s) (aimAt r s)) (hα : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hE : r.EpochsBetween (3 * epochs δ w.1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  obtain ⟨L, R, k, h⟩ := h
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin w.1.n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨w.1.n - 1, by omega⟩) : Fin w.1.n) : ℕ) = w.1.n - 1 := by rw [Equiv.apply_symm_apply]
  have hsp := (frame_span hn hF.isFrame).2.2
  have eL := (hsp (k.symm ⟨0, by omega⟩)).1
  have eR := (hsp (k.symm ⟨w.1.n - 1, by omega⟩)).2
  rw [h.left _ h0] at eL
  rw [h.right _ h1] at eR
  set N := ⌈width w.1 / δ⌉₊ + 2 * ⌈height w.1 / δ⌉₊ with hN
  have hle : R - L ≤ N * δ := by
    have a1 := Nat.le_ceil (width w.1 / δ)
    have a2 := Nat.le_ceil (height w.1 / δ)
    rw [div_le_iff₀ hδ] at a1 a2
    rw [hN]; push_cast
    linarith
  have hn1 := n_le_epochs hδ w
  have hb : N + 1 ≤ 3 * epochs δ w.1 := by
    have : ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ ≤ epochs δ w.1 := by
      unfold epochs; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨u, a1, a2, a3, a4⟩ := row_reach hr hn h2 hF h hle (epochs_fewer hE hb)
  refine ⟨u, a1, a2, ?_⟩
  have he : ∃ α c, Equi w.1.n α c (Finset.univ.image (r.posAt u)) := by
    by_contra hne; exact a4 ⟨a3.row, hne⟩
  obtain ⟨α', c', he⟩ := he
  obtain ⟨rfl, rfl⟩ := frame_same hn (framed_from hr hn h2 hF u a1).isFrame (equi_frame hn he)
  exact clean_row hn h2 w.2.2.2 a3 he

end row

/-- **P5-b3 for the sixth revision**: from a level row in a frame to a clean state. -/
theorem rowClean : RowClean :=
  ⟨3, fun _ hδ w hn h2 _ hr _ _ _ hF h hα _ hE => row_clean (w := w) hr hn h2 hδ hF h hα hE⟩

/-! ## Starts that are no frame -/

/-- **If the start is no frame, every frame that comes later leads to the goal**: the first one is a level row, from it a
clean state comes, and from there the service ends.  At most `99` times `epochs` epochs after a time with a frame. -/
theorem later_frame_serves {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} (hδ : 0 < δ)
    (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (h0 : ¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) {α c : ℝ} {s T : ℕ}
    (hF : IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) (hE : r.EpochsBetween (99 * epochs δ w.1) s T) :
    asyncGoal.holdsFrom w.1.col r.posAt T := by
  obtain ⟨t₀, hts, ⟨α', c', hF₀⟩, hmin⟩ := first_frame (r := r) ⟨α, c, hF⟩
  have hfr₀ := p2_enter δ hδ w r hr hn h2 α' c' t₀ hF₀
  have hα := spacing δ hδ w r hr hn h2 α' c' t₀ hmin hF₀
  have hE := epochs_earlier hts hE
  rw [show 99 * epochs δ w.1 = 3 * epochs δ w.1 + 96 * epochs δ w.1 by ring] at hE
  obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hE
  have hp : 0 < t₀ := by
    refine Nat.pos_of_ne_zero fun h => h0 ⟨α', c', ?_⟩
    rw [← start_at hr, ← h]; exact hF₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hrow := enterRow δ hδ w r hr hn h2 α' c' d (fun u hu => hmin u (by omega)) hF₀
  obtain ⟨v, -, hv, hC⟩ := row_clean hr hn h2 hδ hfr₀ hrow hα e₁
  exact clean_serves hδ hr hn h2 hC hα (epochs_earlier hv e₂)

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Service
