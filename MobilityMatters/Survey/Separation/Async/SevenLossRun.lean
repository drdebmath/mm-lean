module

public import MobilityMatters.Survey.Separation.Async.SevenHeightLoss

@[expose] public section

/-!
# Seventh revision for `separation/async`: from a dropped row to a loss of `2`, by literal events (`n = 7`)

Hub task 7266, continues task 7252.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenHeightLoss.seven_loses` has the last eight events of an exact run in which a follower gets a target `2` below its right row
(`n = 7`, three colours) with no complete break.  Here the events before them are theorems too: the whole chain goes from a state
in the form of `SevenRowRest.Dropped` to that target.  **It is a chain of events in the compass frame, not an admitted run** `SepERun`:
that a run from an idle start reaches the first state is still by hand, so the statement `Loss` is not refuted for runs.

| source | Lean | status |
|---|---|---|
| ours: the first state has the form of `Dropped` (`SevenRowRest.Drop` on the row `0`, the leader rests less than `2/5` from the middle) | `SevenLossRun.begun_drop` | PROVED for the stated state (`n = 7`) |
| ours: the call for the wrong rank `r`, and the leader's way to the first signal under `Z` | `SevenLossRun.call_phase` | PROVED for odd `n ≥ 5`, no content at `n = 5` (four followers besides `a` are needed, so `n ≥ 7`) (CONDITIONAL on the hypotheses listed below) |
| ours: the whole service under `Z` with one old target left | `SevenLossRun.Held.round`, `Held.serves` | PROVED for odd `n ≥ 5` (`Held` at the start; each colour twice; for every follower another one of another rank) |
| ours: both together, up to the state of `loss_fails` | `SevenLossRun.to_service` | PROVED for odd `n ≥ 5`, no content at `n = 5` (four followers besides `a` are needed, so `n ≥ 7`) (hypotheses of both) |
| ours: seven robots reach the state of `loss_fails`, no complete break | `SevenLossRun.reach_service` | PROVED (`n = 7`, least move `q ≤ 1/100`) |
| ours: seven robots, the follower in column 3 gets a target exactly `2` below its right row, no complete break | `SevenLossRun.seven_run` | PROVED (`n = 7`, least move `q ≤ 1/100`) |
| ours: a level row with the leader beside the middle column, or followers in pairs at two heights, is not sound | `SevenLossRun.level_unsound`, `split_unsound` | PROVED for odd `n ≥ 5` |
| ours: an admitted run from an idle start contains the chain | none | NOT in Lean: by hand (tasks 7201, 7221) |
| ours: which weaker bound holds at all later times | none | NOT STATED, open |

Hypotheses of `call_phase`: the nearest follower `a` has no old target, all others have one at `Z`, between `-1/10` and `0`; the leader
rests at `(± d₁', 0)`, on the abscissa of the signal point of `a` for `r`, a later rank than that of `a`; `d₁`, `d` are the numbers of its
signal point for the right rank; at least four other followers; some other follower has not the rank `r`; the least move is at most
`d'`, `d₁ - d₁'` and `1`.

## The proof

* **Wrong call.**  The followers are on the row `0`, so the leader sees no sound places and goes straight down (`goes_down`).  It is stopped
  at the signal point of `a` for the wrong rank under `0`; `a` obeys (`SevenColumnFirst.obeys_any`) and is stopped `1/4` below its row under
  `Z`.  It moves only as far as this row, and so keeps an old target.
* **To the service.**  Two others end their old moves.  Now two followers are on `Z` and two on `0`: not sound.  The leader is
  more than `3/4` above `a`, so it goes out (`goes_wide`), and is stopped at the signal point of `a` under `Z`.  The other old moves end.
* **Service.**  A state between two rounds is `Held`.  A round has six events: the leader goes home, goes out to the signal point of a nearest
  follower that is off its row, and this follower obeys.  Induction on the number of followers off their rows.  The lemmas are those
  of `SixService`; `a` is on its row and is not activated.
* **End.**  `SevenHeightLoss.loss_fails`.
* **No complete break**: the leader is nearer than `2/5` to the middle column at both ends of every event (`Step`), up to the last eight
  events, where `loss_fails` says it.

## The search that came first

One directed run with the literal rules, `n = 7`, colours of ranks `1, 3, 2, 1, 2, 3, 1`: 51 events after the first state, loss exactly
`2`.  It used 128-bit arithmetic with a tolerance of `1e-26` for equality, **not** exact arithmetic (the smallest difference that is not
zero was `0.007`).  The control of task 7160 was not run with this program.  The proofs do not use the search.  The
first state is a planted one there: no run from an idle start was replayed.

## What is left (a flat list)

1. An admitted run from an idle start to `begun`, `olds`, and the chain as a part of it; the other robots activated fairly afterwards.  By
   hand: a level row with the leader outside the middle, sent to the middle by rule C and stopped at `cos 3τ / 3`; while it passes
   `2/5` the followers look and rule W acts.
2. Which weaker bound holds at all later times: whether more than `κ - 1` rows (`κ` colours) can be lost, and how often.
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

namespace SevenLossRun

open Settle (Cells lead_one)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenSideEnds (foll_of onCol_of own_zero team_near same_col sig_same)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View sound_facts)
open SevenColumnFirst (view_insert tidy_mem sight_ex cells_move obeys_any)
open SevenHeightFinal (facts_of)
open SevenHeightLoss (Unbroken look_evt move_evt hue)
open Six.Service (InOrder OffRow UnitDest serve_dest_lead)

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g a : Fin n} {col : Fin n → Fin m} {Ξ q σ : ℝ}
  {Q : GridView m} {s t : ℝ × ℝ}

/-! ## Events in the compass frame -/

/-- **One literal event with the side `σ = 1`** (the compass frame): a robot moves on towards its target, or a waiting robot looks and
gets a target on the way to the destination of the grid rules. -/
inductive Act (col : Fin n → Fin m) (q : ℝ) :
    (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop
  | move (x y : Fin n → ℝ × ℝ) (i : Fin n) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
      Act col q (x, y) (Function.update x i (partWay (x i) (y i) β), y)
  | look (x y : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Q : GridView m) (s : ℝ × ℝ) (hy : y i = x i)
      (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep 1 n (palette col) Q (x i).1 s)
      (hT : SevenOver.Toward q (x i) z s) : Act col q (x, y) (x, Function.update y i z)

/-- One event, and the leader is nearer than `2/5` to the middle column before it and after it: so no break is complete. -/
def Step (col : Fin n → Fin m) (q : ℝ) (l : Fin n) (p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop :=
  Act col q p p' ∧ |(p.1 l).1| < 2 / 5 ∧ |(p'.1 l).1| < 2 / 5

theorem leads_of (ho : Odd n) (h : |(x l).1| ≤ 1 / 2) : Leads x 0 l :=
  ⟨(base_odd ho).2 rfl, by unfold Wide; rw [ite_eq_left rfl]; exact h⟩

theorem no_wait (ho : Odd n) (h : |(x l).1| < 2 / 5) : ¬ ∃ h, WaitX x h := by
  rintro ⟨k, hw, -⟩
  have := (hw 0 l (leads_of ho (by linarith))).1
  rw [offs_mid] at this
  linarith

/-- Such an event is one of the relation `Unbroken` of task 7252. -/
theorem Step.unbroken (ho : Odd n) {p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)} (h : Step col q l p p') : Unbroken col q p p' := by
  obtain ⟨hA, h1, h2⟩ := h
  refine ⟨?_, no_wait ho h1, no_wait ho h2⟩
  cases hA with
  | move x y i β b0 b1 => exact move_evt b0 b1 rfl
  | look x y i z Q s hy hQ hs hT => exact look_evt hy hQ hs rfl hT

theorem look_full (hy : y i = x i) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep 1 n (palette col) Q (x i).1 s) :
    Act col q (x, y) (x, Function.update y i (s.1, s.2 + (x i).2)) :=
  .look x y i _ Q s hy hQ hs ⟨1, zero_le_one, le_rfl, by unfold partWay; exact Prod.ext (by simp) (by simp only; ring), .inl rfl⟩

theorem move_full (x y : Fin n → ℝ × ℝ) (i : Fin n) (hz : y i = t) : Act col q (x, y) (Function.update x i t, y) := by
  have h := Act.move (col := col) (q := q) x y i 1 zero_le_one le_rfl
  have e1 : partWay (x i) (y i) 1 = t := by rw [← hz]; unfold partWay; exact Prod.ext (by simp) (by simp)
  rwa [e1] at h

/-- A robot that stops on a vertical way down. -/
theorem toward_down {p : ℝ × ℝ} {D w : ℝ} (hD : D < 0) (h1 : D ≤ w) (h2 : w ≤ 0) (hq : 0 ≤ q) (hw : q ≤ -w) :
    SevenOver.Toward q p (p.1, p.2 + w) (p.1, D) := by
  refine ⟨w / D, div_nonneg_of_nonpos h2 hD.le, (div_le_one_of_neg hD).2 h1, ?_, .inr ?_⟩
  · have := div_mul_cancel₀ w hD.ne
    unfold partWay
    refine Prod.ext (by simp) ?_
    simp only
    linear_combination -this
  · unfold Six.Service.sqDist; simp only
    nlinarith

theorem sig_near (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hf : f ≠ l) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ (palette col).card) (Ξ : ℝ) :
    |(sig n (palette col).card 0 Ξ (x f).1 k).1| < 1 / 3 := by
  have fi := (inner_ne ho hn hc hl).2 hf
  obtain ⟨c1, c2, -⟩ := SevenRow.sig_circle ho (onCol_of hn hc fi) (foll_of fi) h1 h2 Ξ
  exact abs_lt_of_sq_lt_sq (by nlinarith [mul_pos (sub_pos.2 c2) (sub_pos.2 c2)]) (by norm_num)

/-! ## The leader breaks because the places are not sound -/

/-- What a sound view says while the leader is off the middle column, in a weak form. -/
theorem sound_weak (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {v : ℝ} {S : GridView m}
    (hV : View col x l v S) (hS : Sound n (palette col) S) : ∃ Ξ, |(x l).2 - Ξ| ≤ 1 / 3 ∧
      (∀ f, f ≠ l → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f ∨ x l = signalFor col x 0 Ξ f) ∧
      ((∀ f, f ≠ l → (x f).2 = rowOf col Ξ f) ∨ ∃ f, f ≠ l ∧ ∃ s, 0 < s ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ f) s) := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  obtain ⟨-, Ξ, hd, h⟩ := sound_facts ho hn hc hl l0 hV hS
  refine ⟨Ξ, abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x l).1]) (by norm_num), ?_⟩
  rcases h with h | ⟨h, f, hf, c, hs, s, s0, -, hx, -⟩
  · have h' : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f := fun f hf => by
      obtain ⟨c, hs, h⟩ := h f (inn f hf)
      rw [hs.2 hf] at h; exact h
    exact ⟨fun f hf => .inr (.inl (h' f hf)), .inl h'⟩
  · refine ⟨fun f hf => ?_, .inr ⟨f, (inner_ne ho hn hc hl).1 hf, s, s0, ?_⟩⟩
    · obtain ⟨c, hs, h⟩ := h f (inn f hf)
      rw [hs.2 hf] at h
      rcases h with h | h | ⟨-, -, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rw [hs.2 ((inner_ne ho hn hc hl).1 hf)] at hx; exact hx

/-- Two followers at one height, not below the leader, show the height that is read. -/
theorem pair_height (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hd : |(x l).2 - Ξ| ≤ 1 / 3)
    (h : ∀ f, f ≠ l → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f ∨ x l = signalFor col x 0 Ξ f) (hf : f ≠ l) (hg : g ≠ l) (hfg : f ≠ g)
    {H : ℝ} (h1 : (x f).2 = H) (h2 : (x g).2 = H) (hH : (x l).2 ≤ H) : H = Ξ := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have hd := (abs_le.1 hd).1
  have no : ∀ j, (x j).2 = H → (x j).2 ≠ rowOf col Ξ j := fun j hj h => by
    have k1 : (1 : ℝ) ≤ (rk (palette col) (col j) : ℕ) := by exact_mod_cast rk_pos (mem_palette col j)
    have h : (x j).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := h
    linarith
  rcases h f hf with e1 | e1 | e1
  · rw [← h1, e1]
  · exact absurd e1 (no f h1)
  rcases h g hg with e2 | e2 | e2
  · rw [← h2, e2]
  · exact absurd e2 (no g h2)
  exact absurd (same_col hn hc (inn f hf) (inn g hg) (sig_same ho (onCol_of hn hc (inn f hf)) (foll_of (inn f hf)) (onCol_of hn hc (inn g hg))
    (foll_of (inn g hg)) (rk_pos (mem_palette col f)) (rk_le _ _) (rk_pos (mem_palette col g)) (rk_le _ _) (e1.symm.trans e2)).2.1) hfg

/-- **A level row with the leader beside the middle column is not sound.** -/
theorem level_unsound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) (hf : f ≠ l) (hg : g ≠ l)
    (hfg : f ≠ g) (h : ∀ j, j ≠ l → (x j).2 = (x l).2) {v : ℝ} {S : GridView m} (hV : View col x l v S) : ¬ Sound n (palette col) S := fun hS => by
  obtain ⟨Ξ, hd, h1, h2⟩ := sound_weak ho hn hc hl l0 hV hS
  have e1 := pair_height ho hn hc hl hd h1 hf hg hfg (h f hf) (h g hg) le_rfl
  rcases h2 with h2 | ⟨j, hj, s, s0, hx⟩
  · have h2 := h2 f hf
    have k1 : (1 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := by exact_mod_cast rk_pos (mem_palette col f)
    have h2 : (x f).2 = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := h2
    rw [h f hf, e1] at h2; linarith
  · have ji := (inner_ne ho hn hc hl).2 hj
    have c2 := (SevenRow.sig_circle ho (onCol_of hn hc ji) (foll_of ji) (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.1
    have e2 : (x l).2 = Ξ + s * ((signalFor col x 0 Ξ j).2 - Ξ) := by
      have := congrArg Prod.snd hx; exact this
    have c2 : (signalFor col x 0 Ξ j).2 < Ξ := c2
    nlinarith

/-- **Two followers at one height and two at another, both not below the leader: not sound.** -/
theorem split_unsound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {f g f' g' : Fin n} (hf : f ≠ l)
    (hg : g ≠ l) (hfg : f ≠ g) (hf' : f' ≠ l) (hg' : g' ≠ l) (hfg' : f' ≠ g') {H H' : ℝ} (h1 : (x f).2 = H) (h2 : (x g).2 = H)
    (h3 : (x f').2 = H') (h4 : (x g').2 = H') (hH : (x l).2 ≤ H) (hH' : (x l).2 ≤ H') (hne : H ≠ H') {v : ℝ} {S : GridView m}
    (hV : View col x l v S) : ¬ Sound n (palette col) S := fun hS => by
  obtain ⟨Ξ, hd, h, -⟩ := sound_weak ho hn hc hl l0 hV hS
  exact hne ((pair_height ho hn hc hl hd h hf hg hfg h1 h2 hH).trans (pair_height ho hn hc hl hd h hf' hg' hfg' h3 h4 hH').symm)

/-- The lowest follower in the tidy view. -/
theorem bottom_ex (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hf : f ≠ l) (hQ : Sight (lower (x l).2 x) col l Q) :
    ∃ j, j ≠ l ∧ (x j).2 ≤ (x f).2 ∧ Bottom n (tidy n Q) ((x j).2 - (x l).2) := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => Inner n (x j).1) (fun j => (x j).2)
    ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, inn f hf⟩⟩
  have hj := (Finset.mem_filter.1 hj).2
  have hjl : j ≠ l := (inner_ne ho hn hc hl).1 hj
  refine ⟨j, hjl, hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, inn f hf⟩), ⟨_, tidy_mem ho hQ hj hjl, foll_of hj, rfl⟩, fun q hq hq' => ?_⟩
  obtain ⟨h1, h3⟩ := tidy_inner hn hq hq'
  obtain ⟨k, -, rfl⟩ := (hQ q).1 h1
  have := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
  show _ ≤ (x k).2 - (x l).2
  linarith

/-- The literal rule of a leader beside the middle column in places that are not sound. -/
theorem break_step (ho : Odd n) (hl : Leads x 0 l) (hw : |(x l).1| < 2 / 5) (hH : ¬ ∃ H, HomeX x H)
    (hS : ∀ S, View col x l (x l).2 S → ¬ Sound n (palette col) S) (hQ : Sight (lower (x l).2 x) col l Q)
    (h : BreakMove σ n (palette col).card Q 0 (x l).1 t) : GridStep σ n (palette col) Q (x l).1 t := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hv := view_pts hQ
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun h => h 0 hb hl.2, 0, hb, hl.2, .inr ⟨?_, h⟩⟩⟩⟩
  · rintro ⟨H, h⟩; exact hH ⟨_, (homeAt_iff hv).1 h⟩
  · rintro ⟨H, h⟩; exact no_wait ho hw ⟨_, (waitAt_iff hv).1 h⟩
  · rintro ⟨c, hcK, h⟩; exact hS _ (view_insert hQ hcK) h

/-- From a level row the leader goes straight down. -/
theorem goes_down (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hw : |(x l).1| < 2 / 5) (l0 : (x l).1 ≠ 0) (hf : f ≠ l)
    (hg : g ≠ l) (hfg : f ≠ g) (h : ∀ j, j ≠ l → (x j).2 = (x l).2) (hQ : Sight (lower (x l).2 x) col l Q) :
    GridStep σ n (palette col) Q (x l).1 ((x l).1, 0 - 2 * ((palette col).card : ℝ) - 2) := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  refine break_step ho hl hw ?_ (fun S hV => level_unsound ho hn hc hl l0 hf hg hfg h hV) hQ ?_
  · rintro ⟨H, h1, h2, -⟩
    have e1 := h1 f (inn f hf)
    have e2 := (h2 0 l hl).2
    rw [offs_mid, ← e1, h f hf] at e2
    have := abs_pos.2 l0
    linarith
  · obtain ⟨j, hj, -, hB⟩ := bottom_ex ho hn hc hl hf hQ
    rw [h j hj, sub_self] at hB
    have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    refine ⟨0, hB, ?_⟩
    unfold BreakAt
    rw [offs_mid]
    exact .inr ⟨by linarith, .inr ⟨by linarith, .inr ⟨fun h => by linarith [h.2], rfl⟩⟩⟩

/-- With a follower `3/4` lower it goes out. -/
theorem goes_wide (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hw : |(x l).1| < 2 / 5) (l0 : (x l).1 ≠ 0) (hf : f ≠ l)
    (hlow : (x f).2 + 3 / 4 < (x l).2) (hH : ¬ ∃ H, HomeX x H) (hS : ∀ S, View col x l (x l).2 S → ¬ Sound n (palette col) S)
    (hQ : Sight (lower (x l).2 x) col l Q) : GridStep σ n (palette col) Q (x l).1 (Real.sign (x l).1 / 2, 0) := by
  refine break_step ho hl hw hH hS hQ ?_
  obtain ⟨j, hj, hjf, hB⟩ := bottom_ex ho hn hc hl hf hQ
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  refine ⟨_, hB, ?_⟩
  unfold BreakAt
  rw [offs_mid]
  refine .inr ⟨by linarith, .inr ⟨by linarith, .inl ⟨⟨hw, by linarith⟩, ?_⟩⟩⟩
  unfold outward
  rw [ite_eq_left rfl, ite_eq_right l0, zero_add]

/-! ## The service -/

/-- In a state in order the destination is one of the third revision, whose lemmas about a service apply. -/
theorem dest_unit (hσ : σ = 1 ∨ σ = -1) (hT : Team x col e) (hO : InOrder col x x Ξ) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) : UnitDest col x i (s.1, s.2 + (x i).2) := by
  have hT' := Six.Service.team_shift hT (x i).2
  have hO' := Six.Service.inOrder_shift (x i).2 hO
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  exact ⟨Q, σ, s, hσ, hQ, (Six.Service.look_same hT' hO' hQ h0).1 ((look_six (σ := σ) hT' hO' hQ h0).1 hs), rfl⟩

/-- The places of a service with one leader: it is on the ray to the signal point of `g`; the nearer followers are on their rows. -/
theorem serve_order (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hN : Near (x l).1 0) (hg : g ≠ l) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) s)
    (good : ∀ f, f ≠ l → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)
    (hcl : 0 < s → ∀ f, f ≠ l → |(x f).1| < |(x g).1| → (x f).2 = rowOf col Ξ f)
    (two : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f') : Serve col x x Ξ ∧ InOrder col x x Ξ := by
  have hn := hT.n5
  have hb : Base n 0 := (base_odd ho).2 rfl
  have fo : ∀ f, f ≠ l → Foll n (x f).1 := fun f h => foll_of ((inner_ne ho hn hc hl).2 h)
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e']; exact hN)
  have lead : ∀ b l', Leads x b l' → b = 0 ∧ l' = l := fun b l' h => by
    obtain rfl := (base_odd ho).1 h.1
    exact ⟨rfl, lead_one hn hc h hl⟩
  have hS : Serve col x x Ξ := by
    obtain ⟨f, f', h2, h3, h4⟩ := two
    refine ⟨⟨f, f', fo f h2, fo f' h3, h4⟩, fun f hf => ⟨rfl, .inl ⟨rfl, good f (ne_l hf)⟩⟩, fun b l' hl' => ?_⟩
    obtain ⟨rfl, rfl⟩ := lead b l' hl'
    exact ⟨g, fo g hg, own_zero _, s, s, h0, h1, h0, h1, hx, hx, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  have hA : OrdAt col x 0 Ξ (x l) := by
    intro f hf hof s' s0 s1 hx'
    obtain ⟨e1, rfl⟩ := ray_one hT hb hf hof (fo g hg) (own_zero _) s0 s1 h0 h1 (hx'.symm.trans hx)
    intro f' hf' _ hlt
    rw [sub_zero, sub_zero] at hlt
    exact hcl (e1 ▸ s0) f' (ne_l hf') hlt
  refine ⟨hS, .inl ⟨hS, fun b l' hl' => ?_⟩, fun b l' hl' _ hz => ?_⟩
  · obtain ⟨rfl, rfl⟩ := lead b l' hl'
    exact ⟨hA, hA⟩
  · obtain ⟨rfl, rfl⟩ := lead b l' hl'
    have gi := (inner_ne ho hn hc hl).2 hg
    have c3 := (SevenRow.sig_circle ho (onCol_of hn hc gi) (foll_of gi) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ).2.2
    rw [hx] at hz ⊢
    have hz : 0 + s * ((signalFor col x 0 Ξ g).1 - 0) = 0 := hz
    rw [zero_add, sub_zero] at hz
    obtain rfl := (mul_eq_zero.1 hz).resolve_right c3
    show row Ξ _ ≤ Ξ + 0 * _
    rw [zero_mul, add_zero]
    exact Six.Service.row_card_le Ξ _

/-- What the leader's destination can be in such a state while a follower is off its row. -/
theorem serve_goes (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hN : Near (x l).1 0) (hS : Serve col x x Ξ)
    (todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f) (hu : UnitDest col x l t)
    (hno : ∀ g, g ≠ l → (x g).2 ≠ rowOf col Ξ g → x l ≠ signalFor col x 0 Ξ g) :
    ∃ f, f ≠ l ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ f) s ∧
      ((t = signalFor col x 0 Ξ f ∧ (x f).2 ≠ rowOf col Ξ f ∧
          (s = 0 → ∀ f', f' ≠ l → (x f').2 ≠ rowOf col Ξ f' → |(x f).1| ≤ |(x f').1|)) ∨ (t = (0, Ξ) ∧ 0 < s ∧ (x f).2 = rowOf col Ξ f)) := by
  have hn := hT.n5
  have hb : Base n 0 := (base_odd ho).2 rfl
  have fo : ∀ f, f ≠ l → Foll n (x f).1 := fun f h => foll_of ((inner_ne ho hn hc hl).2 h)
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e']; exact hN)
  obtain ⟨f₀, h1, h2⟩ := todo
  rcases serve_dest_lead hT hS ⟨f₀, fo f₀ h1, h2⟩ hl hu with ⟨-, ⟨g, hg, -, hlt, -, hx⟩ | h⟩ | ⟨f, hf, -, s, s0, s1, hx, h⟩
  · exact absurd hx (hno g (ne_l hg) hlt.ne')
  · exact absurd (own_zero _) (h f₀ ⟨fo f₀ h1, h2⟩)
  · refine ⟨f, ne_l hf, s, s0, s1, hx, h.imp (fun ⟨a, b, c⟩ => ⟨a, b.2, fun e1 f' h3 h4 => ?_⟩) id⟩
    have := c e1 f' ⟨fo f' h3, h4⟩ (own_zero _)
    rwa [sub_zero, sub_zero] at this

/-- **After an obeyed signal the leader goes home.** -/
theorem goes_home (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hN : Near (x l).1 0) (hg : g ≠ l)
    (hx : x l = signalFor col x 0 Ξ g) (hgr : (x g).2 = rowOf col Ξ g) (hS : Serve col x x Ξ)
    (todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f) (hu : UnitDest col x l t) : t = (0, Ξ) := by
  have hn := hT.n5
  have hb : Base n 0 := (base_odd ho).2 rfl
  have fo : ∀ f, f ≠ l → Foll n (x f).1 := fun f h => foll_of ((inner_ne ho hn hc hl).2 h)
  have way : ∀ S : ℝ × ℝ, onWay 0 Ξ S 1 = S := fun S => by unfold onWay; exact Prod.ext (by simp) (by simp)
  have one : ∀ f, f ≠ l → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → x l = onWay 0 Ξ (signalFor col x 0 Ξ f) s → g = f := fun f hf s s0 s1 h =>
    (ray_one hT hb (fo g hg) (own_zero _) (fo f hf) (own_zero _) zero_lt_one le_rfl s0 s1 ((way _).trans (hx.symm.trans h))).2
  obtain ⟨f, hf, s, s0, s1, h1, ⟨-, h2, -⟩ | ⟨h2, -⟩⟩ := serve_goes ho hT hc hl hN hS todo hu fun f hf h h' =>
    h (by rw [← one f hf 1 zero_le_one le_rfl (h'.trans (way _).symm)]; exact hgr)
  · exact absurd (by rw [← one f hf s s0 s1 h1]; exact hgr) h2
  · exact h2

/-- **From home it goes to the signal point of a nearest follower that is off its row.** -/
theorem goes_out (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hS : Serve col x x Ξ)
    (todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f) (hu : UnitDest col x l t) :
    ∃ f, f ≠ l ∧ t = signalFor col x 0 Ξ f ∧ (x f).2 ≠ rowOf col Ξ f ∧ ∀ f', f' ≠ l → (x f').2 ≠ rowOf col Ξ f' → |(x f).1| ≤ |(x f').1| := by
  have hn := hT.n5
  have c3 : ∀ f, f ≠ l → (signalFor col x 0 Ξ f).1 ≠ 0 := fun f h => by
    have fi := (inner_ne ho hn hc hl).2 h
    exact (SevenRow.sig_circle ho (onCol_of hn hc fi) (foll_of fi) (rk_pos (mem_palette col f)) (rk_le _ _) Ξ).2.2
  obtain ⟨f, hf, s, s0, s1, h1, h⟩ := serve_goes ho hT hc hl (by rw [hx]; unfold Near; norm_num) hS todo hu fun f hf _ h' =>
    c3 f hf (by rw [← h', hx])
  have es : s = 0 := by
    have : (0 : ℝ) = 0 + s * ((signalFor col x 0 Ξ f).1 - 0) := by
      have := congrArg Prod.fst h1; rw [hx] at this; exact this
    rw [zero_add, sub_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (c3 f hf)
  rcases h with ⟨h2, h3, h4⟩ | ⟨-, h2, -⟩
  · exact ⟨f, hf, h2, h3, h4 es⟩
  · exact absurd es h2.ne'

/-- **After the last signal it goes home too.** -/
theorem goes_last (hσ : σ = 1 ∨ σ = -1) (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hN : Near (x l).1 0) (hg : g ≠ l)
    (hx : x l = signalFor col x 0 Ξ g) (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f) (hO : InOrder col x x Ξ)
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s) : s = (0, Ξ - (x l).2) := by
  have hn := hT.n5
  have hb : Base n 0 := (base_odd ho).2 rfl
  have gi := (inner_ne ho hn hc hl).2 hg
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e']; exact hN)
  have gp : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0 := fun f hf => by unfold gap; rw [hr f (ne_l hf), sub_self]
  have way : ∀ S : ℝ × ℝ, onWay 0 Ξ S 1 = S := fun S => by unfold onWay; exact Prod.ext (by simp) (by simp)
  have hF : Finish col x x Ξ := by
    refine ⟨fun f hf => ⟨rfl, by rw [gp f hf]; norm_num, by rw [gp f hf]; norm_num⟩, fun f hf h => absurd (gp f hf) h, fun f hf h => absurd (gp f hf) h,
      fun f hf h => ?_, fun b l' hl' => ?_, fun f hf h => ?_⟩
    · rw [gp f hf] at h; exact absurd h (by simp)
    · obtain rfl := (base_odd ho).1 hl'.1
      obtain rfl := lead_one hn hc hl' hl
      exact .inr (.inr (.inr ⟨fun f hf => ⟨hr f (ne_l hf), rfl⟩, .inl ⟨g, foll_of gi, own_zero _, 1, 1, zero_le_one, le_rfl, le_rfl,
        by rw [way]; exact hx, by rw [way]; exact hx⟩⟩))
    · rw [gp f hf] at h; exact absurd h (by simp)
  have hT' := Six.Service.team_shift hT (x l).2
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  obtain ⟨Q', σ', s', hσ', hQ', hs', e'⟩ := dest_unit hσ hT hO hQ hs
  obtain rfl : s = s' := Prod.ext (by simpa using congrArg Prod.fst e') (by have := congrArg Prod.snd e'; simpa using this)
  rcases hs' with ⟨hi, -⟩ | ⟨-, b, hb', hw, hs'⟩
  · exact absurd hl.2 (hi 0 hl.1)
  obtain rfl := (base_odd ho).1 hb'
  refine Six.Service.finish_goes_home hT' (finish_shift (x l).2 hF) hQ' h0 hl (.inl ?_) hs'
  show (x l).1 ≠ 0
  rw [hx]
  exact (SevenRow.sig_circle ho (onCol_of hn hc gi) (foll_of gi) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ).2.2

theorem way_one (S : ℝ × ℝ) : onWay 0 Ξ S 1 = S := by unfold onWay; exact Prod.ext (by simp) (by simp)

theorem look_ex (hn : 5 ≤ n) (hc : Cells x e) (i : Fin n) (col : Fin n → Fin m) :
    ∃ Q s, Sight (lower (x i).2 x) col i Q ∧ GridStep 1 n (palette col) Q (x i).1 s := by
  obtain ⟨Q, hQ⟩ := sight_ex x col i (x i).2
  obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of hn hc hQ)
  exact ⟨Q, s, hQ, hs⟩

/-- **A round of the service is over**: the leader rests on the signal point of `g`, which is on its row, as are all nearer followers; the
others are on `Ξ` or on their rows; all rest but `a`, which is on its row with the old target `z`.  `u` are the columns. -/
structure Held (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (l a : Fin n) (Ξ : ℝ) (z : ℝ × ℝ) (u : Fin n → ℝ) (x y : Fin n → ℝ × ℝ) (g : Fin n) :
    Prop where
  cells : Cells x e
  wide : Leads x 0 l
  ne : g ≠ l
  lead : x l = signalFor col x 0 Ξ g
  done : (x g).2 = rowOf col Ξ g
  clear : ∀ f, f ≠ l → |(x f).1| < |(x g).1| → (x f).2 = rowOf col Ξ f
  good : ∀ f, f ≠ l → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f
  rest : ∀ f, f ≠ a → y f = x f
  old : y a = z
  onRow : (x a).2 = rowOf col Ξ a
  abs : ∀ f, f ≠ l → (x f).1 = u f

/-- The followers that are off their rows. -/
def left (col : Fin n → Fin m) (l : Fin n) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun f => f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f

/-- What a round has at its start. -/
theorem Held.start {z : ℝ × ℝ} {u : Fin n → ℝ} (h : Held col e l a Ξ z u x y g) (ho : Odd n) (hn : 5 ≤ n)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (two : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f') :
    |(x l).1| < 1 / 3 ∧ Near (x l).1 0 ∧ Team x col e ∧ Serve col x x Ξ ∧ InOrder col x x Ξ := by
  have h1 : |(x l).1| < 1 / 3 := by rw [h.lead]; exact sig_near ho hn h.cells h.wide h.ne (rk_pos (mem_palette col g)) (rk_le _ _) Ξ
  have hN : Near (x l).1 0 := by unfold Near; rw [sub_zero]; exact h1
  obtain ⟨f, f', -, -, h2⟩ := id two
  have hT : Team x col e := team_near hn ho h.cells ⟨f, f', h2⟩ htw h.wide hN
  exact ⟨h1, hN, hT, serve_order ho hT h.cells h.wide hN h.ne zero_le_one le_rfl (by rw [way_one]; exact h.lead) h.good (fun _ => h.clear) two⟩

/-- **One round of the service**, six literal events: home, out to the signal point of a nearest follower off its row, and this follower
obeys. -/
theorem Held.round {z : ℝ × ℝ} {u : Fin n → ℝ} (h : Held col e l a Ξ z u x y g) (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hmix : ∀ f, f ≠ l → ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ rk (palette col) (col f))
    (todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f) (q : ℝ) :
    ∃ x' y' g', Relation.ReflTransGen (Step col q l) (x, y) (x', y') ∧ Held col e l a Ξ z u x' y' g' ∧
      (left col l Ξ x').card < (left col l Ξ x).card := by
  have two : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f' := by
    obtain ⟨g', h1, -, h2⟩ := hmix a hal
    exact ⟨g', a, h1, hal, fun e' => h2 (by rw [e'])⟩
  obtain ⟨n0, hN, hT, hS, hO⟩ := h.start ho hn htw two
  have hc := h.cells
  have hl := h.wide
  have hla : l ≠ a := hal.symm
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
  set p := signalFor col x₁ 0 Ξ f with hp
  have pn : |p.1| < 1 / 3 := sig_near ho hn hc1 hl1 hf (rk_pos (mem_palette col f)) (rk_le _ _) Ξ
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
  · have S1 : Step col q l (x, y) (x, y₁) := ⟨E1, by show |(x l).1| < _; linarith, by show |(x l).1| < _; linarith⟩
    have S2 : Step col q l (x, y₁) (x₁, y₁) := ⟨E2, by show |(x l).1| < _; linarith, by show |(x₁ l).1| < _; linarith⟩
    have S3 : Step col q l (x₁, y₁) (x₁, y₂) := ⟨E3, by show |(x₁ l).1| < _; linarith, by show |(x₁ l).1| < _; linarith⟩
    have S4 : Step col q l (x₁, y₂) (x₂, y₂) := ⟨E4, by show |(x₁ l).1| < _; linarith, by show |(x₂ l).1| < _; linarith⟩
    have S5 : Step col q l (x₂, y₂) (x₂, y₃) := ⟨E5, by show |(x₂ l).1| < _; linarith, by show |(x₂ l).1| < _; linarith⟩
    have S6 : Step col q l (x₂, y₃) (x₃, y₃) := ⟨E6, by show |(x₂ l).1| < _; linarith, by show |(x₃ l).1| < _; linarith⟩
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

/-- **The whole service**: from the end of a round to the state in which the leader rests on `(0, Ξ)` and all followers are on their rows. -/
theorem Held.serves {z : ℝ × ℝ} {u : Fin n → ℝ} (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hmix : ∀ f, f ≠ l → ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ rk (palette col) (col f))
    (q : ℝ) : ∀ (N : ℕ) (x y : Fin n → ℝ × ℝ) (g : Fin n), Held col e l a Ξ z u x y g → (left col l Ξ x).card ≤ N →
    ∃ x' y', Relation.ReflTransGen (Step col q l) (x, y) (x', y') ∧ Cells x' e ∧ x' l = (0, Ξ) ∧
      (∀ f, f ≠ l → x' f = (u f, rowOf col Ξ f)) ∧ y' a = z ∧ ∀ f, f ≠ a → y' f = x' f := by
  intro N
  induction N with
  | zero =>
    intro x y g h hN
    by_cases todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f
    · obtain ⟨x', y', g', -, -, h3⟩ := h.round ho hn hal htw hmix todo q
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
    have T1 : Step col q l (x, y) (x, Function.update y l (0, Ξ)) :=
      ⟨E1, by show |(x l).1| < _; linarith, by show |(x l).1| < _; linarith⟩
    refine ⟨Function.update x l (0, Ξ), _, (Relation.ReflTransGen.single T1).tail
      ⟨E2, by show |(x l).1| < _; linarith, ?_⟩, cells_move hn h.cells (.inr ⟨h.wide, by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num⟩),
      Function.update_self .., fun f hf => ?_, ?_, fun f hf => ?_⟩
    · show |(Function.update x l (0, Ξ) l).1| < _
      rw [Function.update_self]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
    · rw [x1 f hf]; exact Prod.ext (h.abs f hf) (hr f hf)
    · rw [Function.update_of_ne hal]; exact h.old
    · by_cases hfl : f = l
      · rw [hfl, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hfl, Function.update_of_ne hfl]; exact h.rest f hf
  | succ N ih =>
    intro x y g h hN
    by_cases todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f
    · obtain ⟨x', y', g', h1, h2, h3⟩ := h.round ho hn hal htw hmix todo q
      obtain ⟨x'', y'', h4, h5⟩ := ih x' y' g' h2 (by omega)
      exact ⟨x'', y'', h1.trans h4, h5⟩
    · refine ih x y g h (le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f _ hf => todo ⟨f, hf⟩)) (Nat.zero_le N))

/-! ## The call for the wrong rank -/

/-- Places with columns `u`: the leader at `L`, the follower `a` at `A`, the followers in `T` at the height `Z`, the others at `0`. -/
def pos (u : Fin n → ℝ) (l a : Fin n) (Z : ℝ) (L A : ℝ × ℝ) (T : Finset (Fin n)) (j : Fin n) : ℝ × ℝ :=
  if j = l then L else if j = a then A else (u j, if j ∈ T then Z else 0)

variable {u : Fin n → ℝ} {Z : ℝ} {L L' A A' : ℝ × ℝ} {T : Finset (Fin n)} {j : Fin n}

theorem pos_l : pos u l a Z L A T l = L := ite_eq_left rfl

theorem pos_a (h : a ≠ l) : pos u l a Z L A T a = A := (ite_eq_right h).trans (ite_eq_left rfl)

theorem pos_o (h : j ≠ l) (h' : j ≠ a) : pos u l a Z L A T j = (u j, if j ∈ T then Z else 0) := (ite_eq_right h).trans (ite_eq_right h')

theorem pos_in (h : j ≠ l) (h' : j ≠ a) (hj : j ∈ T) : pos u l a Z L A T j = (u j, Z) := by rw [pos_o h h', ite_eq_left hj]

theorem pos_out (h : j ≠ l) (h' : j ≠ a) (hj : j ∉ T) : pos u l a Z L A T j = (u j, 0) := by rw [pos_o h h', ite_eq_right hj]

theorem upd_l : Function.update (pos u l a Z L A T) l L' = pos u l a Z L' A T := by
  funext j
  by_cases hj : j = l
  · rw [hj, Function.update_self, pos_l]
  · rw [Function.update_of_ne hj]; unfold pos; rw [ite_eq_right hj, ite_eq_right hj]

theorem upd_a (h : a ≠ l) : Function.update (pos u l a Z L A T) a A' = pos u l a Z L A' T := by
  funext j
  by_cases hj : j = a
  · rw [hj, Function.update_self, pos_a h]
  · rw [Function.update_of_ne hj]; unfold pos; rw [ite_eq_right hj, ite_eq_right hj]

theorem upd_o (h : i ≠ l) (h' : i ≠ a) : Function.update (pos u l a Z L A T) i (u i, Z) = pos u l a Z L A (insert i T) := by
  funext j
  by_cases hj : j = i
  · rw [hj, Function.update_self, pos_in h h' (Finset.mem_insert_self _ _)]
  · rw [Function.update_of_ne hj]; unfold pos
    have : j ∈ insert i T ↔ j ∈ T := by rw [Finset.mem_insert]; exact or_iff_right hj
    simp only [this]

theorem pos_skip (h : i = l ∨ i = a) : pos u l a Z L A (insert i T) = pos u l a Z L A T := by
  funext j
  unfold pos
  by_cases h1 : j = l
  · rw [ite_eq_left h1, ite_eq_left h1]
  by_cases h2 : j = a
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
  have : j ∈ insert i T ↔ j ∈ T := by
    rw [Finset.mem_insert]; exact or_iff_right (by rintro rfl; exact h.elim h1 h2)
  simp only [this]

theorem cells_pos (hn : 5 ≤ n) (hal : a ≠ l) (hc : Cells (pos u l a Z L A T) e) (hl : Leads (pos u l a Z L A T) 0 l) (hL : |L'.1| ≤ 1 / 2)
    (hA : A'.1 = A.1) (T' : Finset (Fin n)) : Cells (pos u l a Z L' A' T') e := by
  intro j
  by_cases hj : j = l
  · have := cells_move (z := L') hn hc (.inr ⟨hl, hL⟩) l
    rw [Function.update_self] at this
    rw [hj, pos_l]; exact this
  · have h := hc j
    have e1 : (pos u l a Z L' A' T' j).1 = (pos u l a Z L A T j).1 := by
      by_cases hja : j = a
      · rw [hja, pos_a hal, pos_a hal, hA]
      · rw [pos_o hj hja, pos_o hj hja]
    rw [e1]; exact h

theorem pos_step {p p' : Fin n → ℝ × ℝ} (h : Act col q (pos u l a Z L A T, p) (pos u l a Z L' A' T, p')) (h1 : |L.1| < 2 / 5) (h2 : |L'.1| < 2 / 5) :
    Relation.ReflTransGen (Step col q l) (pos u l a Z L A T, p) (pos u l a Z L' A' T, p') :=
  .single ⟨h, by show |(pos u l a Z L A T l).1| < _; rw [pos_l]; exact h1, by show |(pos u l a Z L' A' T l).1| < _; rw [pos_l]; exact h2⟩

/-- Any set of followers ends its old moves to `Z`. -/
theorem move_all (hL : |L.1| < 2 / 5) (T S : Finset (Fin n)) :
    Relation.ReflTransGen (Step col q l) (pos u l a Z L A T, pos u l a Z L' A' Finset.univ)
      (pos u l a Z L A (T ∪ S), pos u l a Z L' A' Finset.univ) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert i S _ ih =>
    rw [Finset.union_insert]
    by_cases h : i = l ∨ i = a
    · rw [pos_skip h]; exact ih
    · have h1 := fun k => h (.inl k)
      have h2 := fun k => h (.inr k)
      refine ih.tail ?_
      have := move_full (col := col) (q := q) (pos u l a Z L A (T ∪ S)) (pos u l a Z L' A' Finset.univ) i (pos_in h1 h2 (Finset.mem_univ i))
      rw [upd_o h1 h2] at this
      exact ⟨this, by show |(pos u l a Z L A _ l).1| < _; rw [pos_l]; exact hL, by show |(pos u l a Z L A _ l).1| < _; rw [pos_l]; exact hL⟩

/-- **From the row after rule W to the first signal under `Z`**, by literal events: the leader goes down, the nearest follower `a`, which has no
old target, obeys the signal for the wrong rank `r` under `0` and is stopped `1/4` below its right row under `Z`; it is moved to this row,
two others end their old moves, so that the followers stand at two heights: the leader breaks outwards and is stopped at the signal
point of `a` under `Z`; the other old moves end. -/
theorem call_phase (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l) {s d₁ d d₁' d' : ℝ} {r : ℕ} (hs : s = 1 ∨ s = -1) (a0 : 0 < d₁') (a1 : d₁' < d₁)
    (a2 : d₁ < 1 / 3) (b0 : 0 < d) (b1 : d < d') (b2 : d' < 1 / 3) (hZ : Z = d - d') (hZ1 : -(1 / 10) ≤ Z)
    (hsig : sig n (palette col).card 0 0 (u a) r = (s * d₁', 0 - d')) (hkr : rk (palette col) (col a) < r) (hr : r ≤ (palette col).card)
    (hc : Cells (pos u l a Z (s * d₁', 0) (u a, 0) ∅) e) (hnear : ∀ g, g ≠ l → g ≠ a → |u a| ≤ |u g|)
    (hot : ∃ g, g ≠ l ∧ g ≠ a ∧ rk (palette col) (col g) ≠ r) {f f' g g' : Fin n} (hf : f ≠ l ∧ f ≠ a) (hf' : f' ≠ l ∧ f' ≠ a)
    (hg : g ≠ l ∧ g ≠ a) (hg' : g' ≠ l ∧ g' ≠ a) (hff : f ≠ f') (hgg : g ≠ g') (hgf : (g ≠ f ∧ g ≠ f') ∧ g' ≠ f ∧ g' ≠ f')
    (hq : 0 ≤ q ∧ q ≤ d' ∧ q ≤ d₁ - d₁' ∧ q ≤ 1) :
    Relation.ReflTransGen (Step col q l) (pos u l a Z (s * d₁', 0) (u a, 0) ∅, pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ)
      (pos u l a Z (s * d₁, -d') (u a, rowOf col Z a) Finset.univ, pos u l a Z (s * d₁, -d') (u a, rowOf col Z a - 1 / 4) Finset.univ) := by
  obtain ⟨q0, q1, q2, q3⟩ := hq
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sabs : ∀ z : ℝ, 0 ≤ z → |s * z| = z := fun z hz => by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg hz]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hz]
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have w1 : |s * d₁'| < 2 / 5 := by rw [sabs _ a0.le]; linarith
  have w2 : |s * d₁| < 2 / 5 := by rw [sabs _ (by linarith)]; linarith
  have hla : l ≠ a := hal.symm
  have hl : Leads (pos u l a Z (s * d₁', 0) (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; linarith)
  have hcc : ∀ (L A : ℝ × ℝ) (T : Finset (Fin n)), |L.1| ≤ 1 / 2 → A.1 = u a → Cells (pos u l a Z L A T) e := fun L A T h1 h2 =>
    cells_pos hn hal hc hl h1 h2 T
  have hK : (1 : ℝ) ≤ (rk (palette col) (col a) : ℕ) := by exact_mod_cast rk_pos (mem_palette col a)
  have hkr' : ((rk (palette col) (col a) : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hkr
  have eR : rowOf col Z a = Z - ((rk (palette col) (col a) : ℕ) + 1 / 2) := rfl
  have card0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  set R := rowOf col Z a with hRdef
  -- 1, 2: the leader goes down
  have E1 : Act col q (pos u l a Z (s * d₁', 0) (u a, 0) ∅, pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ)
      (pos u l a Z (s * d₁', 0) (u a, 0) ∅, pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) := by
    obtain ⟨Q, hQ⟩ := sight_ex (pos u l a Z (s * d₁', 0) (u a, 0) ∅) col l (pos u l a Z (s * d₁', 0) (u a, 0) ∅ l).2
    have lev : ∀ j, j ≠ l → (pos u l a Z (s * d₁', 0) (u a, 0) ∅ j).2 = (pos u l a Z (s * d₁', 0) (u a, 0) ∅ l).2 := fun j hj => by
      rw [pos_l]
      by_cases hja : j = a
      · rw [hja, pos_a hal]
      · rw [pos_out hj hja (Finset.notMem_empty _)]
    have h := goes_down (σ := 1) ho hn hc hl (by rw [pos_l]; exact w1) (by rw [pos_l]; exact mul_ne_zero s0 a0.ne') hf.1 hf'.1 hff lev hQ
    have := Act.look (q := q) (pos u l a Z (s * d₁', 0) (u a, 0) ∅) (pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ) l (s * d₁', -d') Q _
      (by rw [pos_l, pos_l]) hQ h (by
        rw [pos_l]
        have := toward_down (p := (s * d₁', (0 : ℝ))) (D := 0 - 2 * ((palette col).card : ℝ) - 2) (w := -d') (by linarith) (by linarith) (by linarith) q0
          (by linarith)
        rwa [show ((s * d₁', (0 : ℝ)).1, (s * d₁', (0 : ℝ)).2 + -d') = (s * d₁', -d') from by rw [zero_add]] at this)
    rwa [upd_l] at this
  have E2 := move_full (col := col) (q := q) (pos u l a Z (s * d₁', 0) (u a, 0) ∅) (pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) l pos_l
  rw [upd_l] at E2
  -- 3, 4: the wrong call
  have E3 : Act col q (pos u l a Z (s * d₁', -d') (u a, 0) ∅, pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ)
      (pos u l a Z (s * d₁', -d') (u a, 0) ∅, pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) := by
    have hc2 := hcc (s * d₁', -d') (u a, 0) ∅ (by show |s * d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (pos u l a Z (s * d₁', -d') (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (pos u l a Z (s * d₁', -d') (u a, 0) ∅) col a (pos u l a Z (s * d₁', -d') (u a, 0) ∅ a).2
    have h := obeys_any (σ := 1) (Ξ := 0) (k := r) ho hn hc2 hl2 hal ⟨by omega, hr⟩ (by rw [pos_l, pos_a hal, hsig, zero_sub])
      (by rw [pos_a hal]; unfold row; constructor <;> linarith)
      (fun j hj hja => .inr (by
        rw [pos_out hj hja (Finset.notMem_empty _), pos_a hal]
        exact ⟨rfl, not_lt.2 (hnear j hj hja)⟩)) hot hQ
    have := Act.look (q := q) (pos u l a Z (s * d₁', -d') (u a, 0) ∅) (pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) a (u a, R - 1 / 4) Q _
      (by rw [pos_a hal, pos_a hal]) hQ h (by
        rw [pos_a hal]
        have := toward_down (p := (u a, (0 : ℝ))) (D := row 0 r - 0) (w := R - 1 / 4) (by unfold row; linarith) (by unfold row; linarith)
          (by linarith) q0 (by linarith)
        rwa [show ((u a, (0 : ℝ)).1, (u a, (0 : ℝ)).2 + (R - 1 / 4)) = (u a, R - 1 / 4) from by rw [zero_add]] at this)
    rwa [upd_a hal] at this
  have E4 : Act col q (pos u l a Z (s * d₁', -d') (u a, 0) ∅, pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ)
      (pos u l a Z (s * d₁', -d') (u a, R) ∅, pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) := by
    have hD : R - 1 / 4 < 0 := by linarith
    have := Act.move (col := col) (q := q) (pos u l a Z (s * d₁', -d') (u a, 0) ∅) (pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) a
      (R / (R - 1 / 4)) (div_nonneg_of_nonpos (by linarith) hD.le) ((div_le_one_of_neg hD).2 (by linarith))
    have e1 : partWay (u a, (0 : ℝ)) (u a, R - 1 / 4) (R / (R - 1 / 4)) = (u a, R) := by
      have := div_mul_cancel₀ R hD.ne
      unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination this
    rwa [pos_a hal, pos_a hal, e1, upd_a hal] at this
  -- 5: two old moves end; 6: the leader breaks outwards
  have M1 := move_all (col := col) (q := q) (u := u) (l := l) (a := a) (Z := Z) (L := (s * d₁', -d')) (A := (u a, R)) (L' := (s * d₁', -d'))
    (A' := (u a, R - 1 / 4)) w1 ∅ {f, f'}
  rw [Finset.empty_union] at M1
  have E6 : Act col q (pos u l a Z (s * d₁', -d') (u a, R) {f, f'}, pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ)
      (pos u l a Z (s * d₁', -d') (u a, R) {f, f'}, pos u l a Z (s * d₁, -d') (u a, R - 1 / 4) Finset.univ) := by
    have hc2 := hcc (s * d₁', -d') (u a, R) {f, f'} (by show |s * d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) col l (pos u l a Z (s * d₁', -d') (u a, R) {f, f'} l).2
    have n1 : g ∉ ({f, f'} : Finset (Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hgf.1.1 hgf.1.2
    have n2 : g' ∉ ({f, f'} : Finset (Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hgf.2.1 hgf.2.2
    have m1 : f ∈ ({f, f'} : Finset (Fin n)) := Finset.mem_insert_self _ _
    have m2 : f' ∈ ({f, f'} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have l0 : (pos u l a Z (s * d₁', -d') (u a, R) {f, f'} l).1 ≠ 0 := by rw [pos_l]; exact mul_ne_zero s0 a0.ne'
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
    have := Act.look (q := q) (pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) (pos u l a Z (s * d₁', -d') (u a, R - 1 / 4) Finset.univ) l (s * d₁, -d') Q _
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
  have M2 := move_all (col := col) (q := q) (u := u) (l := l) (a := a) (Z := Z) (L := (s * d₁', -d')) (A := (u a, R)) (L' := (s * d₁, -d'))
    (A' := (u a, R - 1 / 4)) w1 {f, f'} Finset.univ
  rw [Finset.union_eq_right.2 (Finset.subset_univ _)] at M2
  have E8 := move_full (col := col) (q := q) (pos u l a Z (s * d₁', -d') (u a, R) Finset.univ) (pos u l a Z (s * d₁, -d') (u a, R - 1 / 4) Finset.univ) l pos_l
  rw [upd_l] at E8
  exact (pos_step E1 w1 w1).trans ((pos_step E2 w1 w1).trans ((pos_step E3 w1 w1).trans ((pos_step E4 w1 w1).trans
    (M1.trans ((pos_step E6 w1 w1).trans (M2.trans (pos_step E8 w1 w2)))))))

/-! ## The whole chain -/

theorem unbroken_of (ho : Odd n) {p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)} (h : Relation.ReflTransGen (Step col q l) p p') :
    Relation.ReflTransGen (Unbroken col q) p p' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.unbroken ho)

/-- **From the row after rule W to the state of `loss_fails`**: the wrong call, and the whole service under `Z`.  At the end the leader rests
on `(0, Z)`, all followers are on their rows and rest, but `a` still has its old target `1/4` below its row. -/
theorem to_service (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l) {s d₁ d d₁' d' : ℝ} {r : ℕ} (hs : s = 1 ∨ s = -1) (a0 : 0 < d₁') (a1 : d₁' < d₁)
    (a2 : d₁ < 1 / 3) (b0 : 0 < d) (b1 : d < d') (b2 : d' < 1 / 3) (hZ : Z = d - d') (hZ1 : -(1 / 10) ≤ Z)
    (hsig : sig n (palette col).card 0 0 (u a) r = (s * d₁', 0 - d'))
    (hsig' : sig n (palette col).card 0 Z (u a) (rk (palette col) (col a)) = (s * d₁, Z - d))
    (hkr : rk (palette col) (col a) < r) (hr : r ≤ (palette col).card)
    (hc : Cells (pos u l a Z (s * d₁', 0) (u a, 0) ∅) e) (hnear : ∀ g, g ≠ l → g ≠ a → |u a| ≤ |u g|)
    (hot : ∃ g, g ≠ l ∧ g ≠ a ∧ rk (palette col) (col g) ≠ r) {f f' g g' : Fin n} (hf : f ≠ l ∧ f ≠ a) (hf' : f' ≠ l ∧ f' ≠ a)
    (hg : g ≠ l ∧ g ≠ a) (hg' : g' ≠ l ∧ g' ≠ a) (hff : f ≠ f') (hgg : g ≠ g') (hgf : (g ≠ f ∧ g ≠ f') ∧ g' ≠ f ∧ g' ≠ f')
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hmix : ∀ f, f ≠ l → ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ rk (palette col) (col f))
    (hq : 0 ≤ q ∧ q ≤ d' ∧ q ≤ d₁ - d₁' ∧ q ≤ 1) :
    ∃ x' y', Relation.ReflTransGen (Step col q l) (pos u l a Z (s * d₁', 0) (u a, 0) ∅, pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ) (x', y') ∧
      Cells x' e ∧ x' l = (0, Z) ∧ (∀ f, f ≠ l → x' f = (u f, rowOf col Z f)) ∧ y' a = (u a, rowOf col Z a - 1 / 4) ∧
      ∀ f, f ≠ a → y' f = x' f := by
  have hP := call_phase ho hn hal hs a0 a1 a2 b0 b1 b2 hZ hZ1 hsig hkr hr hc hnear hot hf hf' hg hg' hff hgg hgf hq
  have sabs : ∀ z : ℝ, 0 ≤ z → |s * z| = z := fun z hz => by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg hz]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hz]
  have hl : Leads (pos u l a Z (s * d₁', 0) (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; rw [sabs _ a0.le]; linarith)
  have w2 : |s * d₁| ≤ 1 / 2 := by rw [sabs _ (by linarith)]; linarith
  set x₀ := pos u l a Z (s * d₁, -d') (u a, rowOf col Z a) Finset.univ with hx₀
  have xl : x₀ l = (s * d₁, -d') := pos_l
  have xa : x₀ a = (u a, rowOf col Z a) := pos_a hal
  have xo : ∀ j, j ≠ l → j ≠ a → x₀ j = (u j, Z) := fun j h1 h2 => pos_in h1 h2 (Finset.mem_univ _)
  have xu : ∀ j, j ≠ l → (x₀ j).1 = u j := fun j h1 => by
    by_cases h2 : j = a
    · rw [h2, xa]
    · rw [xo j h1 h2]
  have hH : Held col e l a Z (u a, rowOf col Z a - 1 / 4) u x₀ (pos u l a Z (s * d₁, -d') (u a, rowOf col Z a - 1 / 4) Finset.univ) a := by
    refine ⟨cells_pos (L' := (s * d₁, -d')) (A' := (u a, rowOf col Z a)) hn hal hc hl w2 rfl Finset.univ, leads_of ho (by rw [xl]; exact w2), hal, ?_, by rw [xa], fun j hj hlt => ?_, fun j hj => ?_,
      fun j hj => ?_, pos_a hal, by rw [xa], xu⟩
    · unfold signalFor
      rw [xl, xa, hsig', hZ]
      exact Prod.ext rfl (by simp only; ring)
    · by_cases hja : j = a
      · rw [hja, xa]
      · rw [xu j hj, xu a hal] at hlt
        exact absurd hlt (not_lt.2 (hnear j hj hja))
    · by_cases hja : j = a
      · rw [hja, xa]; exact .inr rfl
      · rw [xo j hj hja]; exact .inl rfl
    · by_cases hjl : j = l
      · rw [hjl, xl]; exact pos_l
      · rw [xo j hjl hj]; exact pos_in hjl hj (Finset.mem_univ _)
  obtain ⟨x', y', h1, h2⟩ := hH.serves ho hn hal htw hmix q _ _ _ _ le_rfl
  exact ⟨x', y', hP.trans h1, h2⟩

end grid

/-! ## Seven robots -/

/-- The angle `π / 21` of the signals for seven robots and three colours. -/
def tau : ℝ := Real.pi / 21

/-- The row after rule W is lower than the row of the leader by `(sin 3τ - sin 2τ) / 3`. -/
def low : ℝ := Real.sin (2 * tau) / 3 - Real.sin (3 * tau) / 3

/-- The columns `-3, ..., 3`. -/
def seat (j : Fin 7) : ℝ := ((j : ℕ) : ℝ) - 3

/-- **The start of the chain**: all followers on the row `0`, the leader rests at `cos 3τ / 3` beside the middle column. -/
def begun : Fin 7 → ℝ × ℝ := pos seat 3 4 low (1 * (Real.cos (3 * tau) / 3), 0) (seat 4, 0) ∅

/-- Its targets: every follower but the one in column `1` has an old target of rule W at the height `low`. -/
def olds : Fin 7 → ℝ × ℝ := pos seat 3 4 low (1 * (Real.cos (3 * tau) / 3), 0) (seat 4, 0) Finset.univ

theorem tau_bds : 0.149 < tau ∧ tau < 0.15 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold tau; constructor <;> linarith

/-- The numbers of the chain. -/
theorem numbers : 0 < Real.cos (3 * tau) / 3 ∧ 1 / 100 ≤ Real.cos (2 * tau) / 3 - Real.cos (3 * tau) / 3 ∧ Real.cos (2 * tau) / 3 < 1 / 3 ∧
    0 < Real.sin (2 * tau) / 3 ∧ Real.sin (2 * tau) / 3 < Real.sin (3 * tau) / 3 ∧ Real.sin (3 * tau) / 3 < 1 / 3 ∧ -(1 / 10) ≤ low ∧
    1 / 100 ≤ Real.sin (3 * tau) / 3 := by
  obtain ⟨t1, t2⟩ := tau_bds
  have p := Real.pi_gt_d2
  have s2 := Real.sin_gt_sub_cube (x := 2 * tau) (by linarith)
  have s3 := Real.sin_gt_sub_cube (x := 3 * tau) (by linarith)
  have s3' := Real.sin_lt (x := 3 * tau) (by linarith)
  have s2' := Real.sin_lt (x := 2 * tau) (by linarith)
  have sh := Real.sin_gt_sub_cube (x := 3 * tau / 2) (by linarith)
  have c2 := Real.one_sub_sq_div_two_le_cos (x := 2 * tau)
  have c3 : Real.cos (3 * tau) = 1 - 2 * Real.sin (3 * tau / 2) ^ 2 := by
    have h1 := Real.cos_sq' (3 * tau / 2)
    have h2 := Real.cos_two_mul (3 * tau / 2)
    rw [show 2 * (3 * tau / 2) = 3 * tau from by ring] at h2
    rw [h2, h1]; ring
  have q2 : tau ^ 2 < 0.0225 := by nlinarith
  have q3 : tau ^ 3 < 0.003375 := by
    have : tau ^ 3 = tau ^ 2 * tau := by ring
    nlinarith [sq_nonneg tau]
  have e2 : (2 * tau) ^ 3 = 8 * tau ^ 3 := by ring
  have e3 : (3 * tau) ^ 3 = 27 * tau ^ 3 := by ring
  have eh : (3 * tau / 2) ^ 3 = 27 / 8 * tau ^ 3 := by ring
  have e4 : (2 * tau) ^ 2 = 4 * tau ^ 2 := by ring
  rw [e2] at s2; rw [e3] at s3; rw [eh] at sh; rw [e4] at c2
  have hh : 0.22 < Real.sin (3 * tau / 2) := by linarith
  have hh' : 0.0484 < Real.sin (3 * tau / 2) ^ 2 := by nlinarith
  have k3 := Real.cos_pos_of_mem_Ioo (x := 3 * tau) ⟨by linarith, by linarith⟩
  have k2 : Real.cos (2 * tau) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := 2 * tau) le_rfl (by linarith) (by linarith)
    rwa [Real.cos_zero] at this
  unfold low
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem seat_four : seat 4 = 1 := by unfold seat; show ((4 : ℕ) : ℝ) - 3 = 1; norm_num

/-- The signal points for the column `1`. -/
theorem sig_one (Ξ : ℝ) (k : ℕ) : sig 7 (palette hue).card 0 Ξ (seat 4) k = (1 * (Real.cos (k * tau) / 3), Ξ - Real.sin (k * tau) / 3) := by
  have pK : (palette hue).card = 3 := by decide
  have ea : ang 7 3 0 1 k = k * tau := by unfold ang tau; rw [sub_zero, abs_one]; push_cast; ring
  unfold sig
  rw [pK, seat_four, ea, sub_zero, Real.sign_one, zero_add]

theorem seat_far : ∀ g : Fin 7, g ≠ 3 → 1 ≤ |seat g| := by
  intro g hg
  unfold seat
  fin_cases g
  · show 1 ≤ |((0 : ℕ) : ℝ) - 3|; norm_num
  · show 1 ≤ |((1 : ℕ) : ℝ) - 3|; norm_num
  · show 1 ≤ |((2 : ℕ) : ℝ) - 3|; norm_num
  · exact absurd rfl hg
  · show 1 ≤ |((4 : ℕ) : ℝ) - 3|; norm_num
  · show 1 ≤ |((5 : ℕ) : ℝ) - 3|; norm_num
  · show 1 ≤ |((6 : ℕ) : ℝ) - 3|; norm_num

theorem begun_foll {j : Fin 7} (h : j ≠ 3) : begun j = (seat j, 0) := by
  unfold begun
  by_cases h4 : j = 4
  · rw [h4, pos_a (by decide)]
  · rw [pos_out h h4 (Finset.notMem_empty _)]

theorem half_seven : half 7 = 3 := by unfold half; norm_num

theorem begun_cells : Cells begun (Equiv.refl _) := fun j => by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have ho : Odd 7 := by decide
  unfold FCol
  rw [half_seven]
  by_cases hj : j = 3
  · subst hj
    have e0 : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) - 3 = 0 := by norm_num
    refine .inl ⟨(base_odd ho).2 e0, ?_⟩
    rw [e0]
    unfold begun; rw [pos_l]; unfold Wide; rw [ite_eq_left rfl]
    show |1 * (Real.cos (3 * tau) / 3)| ≤ _
    rw [one_mul, abs_of_pos n1]; linarith
  · refine .inr ⟨fun h => hj ?_, by rw [begun_foll hj]; rfl⟩
    have h := (base_odd ho).1 h
    have h : ((j : ℕ) : ℝ) = (3 : ℕ) := by push_cast; exact sub_eq_zero.1 h
    exact Fin.ext (by exact_mod_cast h)

/-- **The start is `Dropped`**, in the sense of `SevenRowRest`: the leader rests on the row less than `2/5` from the middle, the followers have
places and targets at most `1/10` below the row, no target is above its place. -/
theorem begun_drop : SevenRowRest.Drop begun olds 0 ∧ olds 3 = begun 3 ∧ |(begun 3).1| < 2 / 5 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := numbers
  have ho : Odd 7 := by decide
  have b3 : begun 3 = (1 * (Real.cos (3 * tau) / 3), 0) := pos_l
  have o3 : olds 3 = (1 * (Real.cos (3 * tau) / 3), 0) := pos_l
  have ab : |(begun 3).1| < 2 / 5 := by
    rw [b3]; show |1 * (Real.cos (3 * tau) / 3)| < _
    rw [one_mul, abs_of_pos n1]; linarith
  have hl : Leads begun 0 3 := leads_of ho (by linarith)
  have low0 : low ≤ 0 := by unfold low; linarith
  refine ⟨⟨fun l h => ?_, fun f hf => ?_⟩, o3.trans b3.symm, ab⟩
  · obtain rfl := lead_one (by norm_num) begun_cells h hl
    exact ⟨by rw [b3], by rw [o3]⟩
  · have hne : f ≠ 3 := (inner_ne ho (by norm_num) begun_cells hl).1 hf
    rw [begun_foll hne]
    unfold olds
    by_cases h4 : f = 4
    · rw [h4, pos_a (by decide)]; norm_num
    · rw [pos_in hne h4 (Finset.mem_univ _)]
      exact ⟨by show 0 - 1 / 10 ≤ low; linarith, low0, le_rfl⟩

/-- **The state of `loss_fails` is reached** from the start by literal events with no complete break. -/
theorem reach_service {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    ∃ x' y', Relation.ReflTransGen (Unbroken hue q) (begun, olds) (x', y') ∧ Cells x' (Equiv.refl _) ∧ x' 3 = (0, low) ∧
      (∀ f, f ≠ 3 → x' f = (seat f, rowOf hue low f)) ∧ y' 4 = (seat 4, rowOf hue low 4 - 1 / 4) ∧ ∀ f, f ≠ 4 → y' f = x' f := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := numbers
  have ho : Odd 7 := by decide
  have pK : (palette hue).card = 3 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  obtain ⟨x', y', h1, h2⟩ := to_service (u := seat) (l := 3) (a := 4) (Z := low) (col := hue) (e := Equiv.refl _) (q := q) (r := 3)
    (f := 0) (f' := 1) (g := 2) (g' := 5) ho (by norm_num) (by decide) (.inl rfl) n1 (by linarith) n3 n4 n5 n6 rfl n7
    (by rw [sig_one]; norm_num) (by rw [r4, sig_one]; norm_num) (by rw [r4]; norm_num) (by rw [pK]) begun_cells
    (fun g h _ => by rw [seat_four, abs_one]; exact seat_far g h) ⟨6, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨hq.1, by linarith, by linarith, by linarith⟩
  exact ⟨x', y', unbroken_of ho h1, h2⟩

/-- **The loss of `2` from a `Dropped` state**, by literal events and with no complete break: seven robots, three colours.  At the end all
followers are on their rows under `low`, and the follower in column `3` has a target exactly `2` below its right row. -/
theorem seven_run {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    ∃ x' y', Relation.ReflTransGen (Unbroken hue q) (begun, olds) (x', y') ∧ (∀ f, f ≠ 3 → x' f = (seat f, rowOf hue low f)) ∧
      seat 6 = 3 ∧ y' 6 = (3, rowOf hue low 6 - 2) ∧ ∀ Z, low - 1 / 10 ≤ Z → (y' 6).2 < rowOf hue Z 6 - 1 / 4 := by
  obtain ⟨x, y, h1, hc, hx, hr, ha, hy⟩ := reach_service hq
  have ho : Odd 7 := by decide
  have pK : (palette hue).card = 3 := by decide
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  have hle : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) = half 7 := by rw [half_seven]; norm_num
  have s6 : seat 6 = 3 := by unfold seat; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  have x6 : (x 6).1 = 3 := by rw [hr 6 (by decide)]; exact s6
  have x4 : (x 4).1 = seat 4 := by rw [hr 4 (by decide)]
  have hl : Leads x 0 3 := leads_of ho (by rw [hx]; norm_num)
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
  obtain ⟨x', y', a1, -, a3, a4, a5⟩ := SevenHeightLoss.loss_fails (y := y) (q := q) (a := 4) (f := 6) (k := 3) ho le_rfl hle hc hl (by decide) hx
    (fun g hg => by rw [hr g hg]) (by decide) (by decide) (fun g hg _ => by
      rw [x4, hr g hg, seat_four, abs_one]; exact seat_far g hg) ⟨0, 6, by decide⟩ (by rw [x4]; exact ha) hy (by decide)
    ⟨by rw [r6]; norm_num, by rw [pK]⟩ ⟨4, by decide, by decide, by rw [r4]; norm_num⟩ ⟨hq.1, hsig⟩
  refine ⟨x', y', h1.trans a1, fun f hf => (a3 f hf).trans (hr f hf), s6, ?_, a5⟩
  rw [a4, x6]
  unfold rowOf row; rw [r6]
  exact Prod.ext rfl (by push_cast; ring)

end SevenLossRun

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
