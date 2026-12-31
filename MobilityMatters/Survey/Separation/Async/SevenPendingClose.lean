module

public import MobilityMatters.Survey.Separation.Async.SevenGoodForever

@[expose] public section

/-!
# Rows reached with an old target below: the start is over (our revised program, seventh revision)

Hub task 7343, after task 7338.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  `SevenGoodForever.rests_or_pending` left a third case:
at some time all places are `Close`, but an old target of a follower is not.  Here that case ends, for all its kinds, and it goes away.

## Results (even `n`, `Full` teams, runs from a frame, `OnRows` starts)

A height of a follower is `Sunk` if it is more than `1/4` below the own row, or if the follower is far and the height is below the row at all.

* `sunk_aims`, `sunk_places`, `never_close` (item 1): as long as the start is open, a follower with a sunk target has only sunk targets for good,
  and one epoch later only sunk places, so the followers are never `Close` again.  The far follower that passes its row exactly, with a target at
  most `1/4` below it (item 2), is contained.
* `sunk_no_view`: while a place is sunk no leader has a good view.
* `over_of_sunk` (items 1, 2): the start is over within `2 N + 4` epochs after any time at which some follower has a sunk target.
* `pending_sunk`: if the places are `Close` and the targets are not, then some target is sunk.
* `over_of_pending` (item 2): so the third case ends, `Over` within `2 N + 4` epochs.
* `rests_of_close`, `over_or_rests` (item 3): over, or `Rests` for as long as the start is open; the second one within the number of epochs of
  `rests_or_pending`, counted from the frame, without a third case.
* `reads_sunk_aims`, `reads_sunk_places`, `reads_goes_run`, `reads_pending_sunk` (added for task 7390): the same for any team, if up to `T` only
  `Ξ` can be read (`SevenRowsNear.Reads`) and there is no complete break.

## Why

A follower on a sunk place is enough to make the places not `Close`.  Then a *Look* sends a follower down, or keeps it near a row that is not its
own (`SevenGoodViews.foll_side`); for a sunk one both are sunk.  In a good view before the rows are reached each follower is on `Ξ`, on its row or
between them, and in a homecoming all are on `Ξ`.  So from then on there is neither, and `SevenRowsReach.view_or_over` leaves only `Over`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | proved here |
| Even `n` and an admitted run (`Even`), `IsFrame`, `Full` teams, an `OnRows` start | hypotheses, by name; `Close` at one time gives `OnRows` |
| `hH`: at time `0` the heights differ by at most `H`; `hN`: `N` steps of `δ / α` cover the height stated there; `hE`: the epochs | hypotheses, by name |
| The start is open up to `T` (no `Over`) | hypothesis of `sunk_aims`, `sunk_places`, `never_close`, `pending_sunk` |
| `SevenRowsNear.Reads` (only `Ξ` can be read; it follows from `Fixed`), two different colours, every colour on two robots, a sunk place | hypotheses of `sunk_no_view` |
| That the case does occur | found by the search in small teams, not proved in Lean |
| `Over` alone, from `Rests` | not treated |
| Starts that are not `OnRows` for any `Ξ`; teams that are not `Full`; odd `n` | not treated |

An exact search came first, for `n = 6, 8, 10` with two colours and `n = 8` with three (these teams are not `Full`).  The case occurs from idle
starts (361 runs, two of them with a far follower exactly on its row): a leader that stands idle at the signal point of a wrong rank calls a
follower from `Ξ` past its own row.  With old targets planted by hand (not shown to be reached) there were 14175 runs.  All were over within 6
epochs, without a return to `Close`, a good view or a homecoming.  The control, the false homecomings of #7160, was found.  The theorems do not
use the search.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenPendingClose

open Settle (Cells le_mix mix_le)
open SevenOver (HomeX WaitX part_snd)
open SevenMixed (Snd)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Close fol_iff)
open SevenRowsNear (Reads OnRows foll_of reads_event row_low aims_start)
open SevenRowsReach (fixed_at)
open SevenHeightReach (row_near)
open SevenSeenInside (seenBy)
open SevenSeenService (serve_of)
open SevenGoodViews (near_mix foll_side)
open SevenGoodForever (shows_seen no_final mix_lt)

/-! ## Sunk heights -/

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ p q β : ℝ} {f l : Fin n}
  {Q : GridView m} {s : ℝ × ℝ} {k : ℕ}

/-- **A height from which the follower `f` does not come back**: more than `1/4` below its row, or below its row if `f` is far. -/
def Sunk (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (f : Fin n) (h : ℝ) : Prop :=
  h < rowOf col Ξ f - 1 / 4 ∨ (Far e col f ∧ h < rowOf col Ξ f)

theorem Sunk.lt (h : Sunk e col Ξ f p) : p < rowOf col Ξ f := by
  rcases h with h | h
  · linarith
  · exact h.2

theorem Sunk.mono (h : Sunk e col Ξ f p) (hq : q ≤ p) : Sunk e col Ξ f q :=
  h.imp (fun h => hq.trans_lt h) fun h => ⟨h.1, hq.trans_lt h.2⟩

theorem Sunk.mix (h : Sunk e col Ξ f p) (h' : Sunk e col Ξ f q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Sunk e col Ξ f (p + β * (q - p)) := by
  by_cases hF : Far e col f
  · exact .inr ⟨hF, mix_lt b0 b1 h.lt h'.lt⟩
  · exact .inl (mix_lt b0 b1 (h.resolve_right fun h => hF h.1) (h'.resolve_right fun h => hF h.1))

/-- One follower on a sunk place is enough: the rows are not reached. -/
theorem Sunk.not_close (hf : Fol e f) (h : Sunk e col Ξ f (x f).2) : ¬ Close e col Ξ x := fun hK => by
  rcases h with h | ⟨h1, h2⟩
  · have := (abs_le.1 (hK.near f hf)).1
    linarith
  · exact absurd (hK.far f h1) h2.ne

/-- Who is sunk and near a row is near a lower one. -/
theorem Sunk.near (h : Sunk e col Ξ f p) (hk : k ≠ rk (palette col) (col f)) (h1 : |p - row Ξ k| ≤ 1 / 4) (h2 : |q - row Ξ k| ≤ 1 / 4) :
    Sunk e col Ξ f q := by
  have h0 := h.lt
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  refine .inl ?_
  unfold rowOf at h0 ⊢
  unfold row at *
  rcases lt_or_gt_of_ne hk with h | h
  · have : (k : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast h
    linarith
  · have : (rk (palette col) (col f) : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith

/-- **One *Look* of a sunk follower** gives a sunk target. -/
theorem Sunk.look (hn : 5 ≤ n) (hc : Cells x e) (hA : Reads e col Ξ x) (hf : Fol e f) (hW : ¬ ∃ h, WaitX x h)
    (h : Sunk e col Ξ f (x f).2) (hQ : Sight (lower (x f).2 x) col f Q) (hs : GridStep σ n (palette col) Q (x f).1 s) :
    Sunk e col Ξ f (s.2 + (x f).2) := by
  rcases foll_side hn hc hA (h.not_close hf) hf hW hQ hs with h1 | ⟨k, k1, h1, h2⟩
  · exact h.mono h1
  · exact h.near k1 h1 h2

/-- **While a follower is below its row and the rows are not reached, no leader has a good view.** -/
theorem sunk_no_view (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hA : Reads e col Ξ x) (hf : Fol e f) (h : Sunk e col Ξ f (x f).2) (hl : Leads x b l) : ¬ Snd col x l := by
  rintro ⟨a, -, hS⟩
  have near : ∀ β q, Leads x β q → Near (x q).1 β := fun β q hq => by
    obtain ⟨c, h, -⟩ := (shows_seen (x := x) (col := col) (p := l) (a := a)).all q
    exact (hS.1 β hq.1 _ h hq.2).1
  have hTm : Team x col e := ⟨hn, fun j => by
    rcases hc j with ⟨hb, hw⟩ | h
    · exact .inl ⟨hb, near _ j ⟨hb, hw⟩⟩
    · exact .inr h, h2, h3⟩
  obtain ⟨X, hX⟩ := hS.2
  have hI := hX.resolve_right fun h' => no_final hn hc hA (h.not_close hf) hl h'
  obtain rfl : X = Ξ := by rw [hA.xi shows_seen (.inl hI), sub_zero]
  obtain ⟨S, -⟩ := serve_of hTm hl hI
  have h0 := h.lt
  have h4 := row_low (col := col) (Ξ := X) f
  rcases (S.foll f (foll_of hn hc hf)).2 with ⟨-, h5 | h5⟩ | ⟨h5, -⟩ <;> linarith

/-- **A way of a follower**: down; or beside one row, and then a far one comes to its own row only from below. -/
def Goes (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (f : Fin n) (p q : ℝ) : Prop :=
  q ≤ p ∨ ∃ k : ℕ, |p - row Ξ k| ≤ 1 / 4 ∧ |q - row Ξ k| ≤ 1 / 4 ∧ (Far e col f → k = rk (palette col) (col f) → p ≤ q ∧ q ≤ rowOf col Ξ f)

theorem Goes.move (h : Goes e col Ξ f p q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Goes e col Ξ f (p + β * (q - p)) q := by
  rcases h with h | ⟨k, h1, h2, h3⟩
  · exact .inl (le_mix b0 b1 h le_rfl)
  · exact .inr ⟨k, near_mix b0 b1 h1 h2, h2, fun hF hk => ⟨mix_le b0 b1 (h3 hF hk).1 le_rfl, (h3 hF hk).2⟩⟩

theorem goes_look {Z : ℝ} (hZ : Z = (x f).2 ∨ SevenRowsNear.Down e col Ξ x f Z ∨ SevenRowsNear.Beside e col Ξ x f Z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Goes e col Ξ f (x f).2 ((x f).2 + β * (Z - (x f).2)) := by
  rcases le_or_gt Z (x f).2 with h | h
  · exact .inl (mix_le b0 b1 le_rfl h)
  rcases hZ with hZ | ⟨_, _, _, ⟨-, -, -, -, -, -, h'⟩, -⟩ | ⟨k, -, -, h1, h2, h3⟩
  · exact absurd hZ h.ne'
  · exact absurd h' (not_le.2 h)
  · refine .inr ⟨k, h1, near_mix b0 b1 h1 h2, fun hF hk => ?_⟩
    have er : rowOf col Ξ f = Z := by rw [(h3 hF hk).resolve_right h.ne', hk]; rfl
    exact ⟨le_mix b0 b1 le_rfl h.le, mix_le b0 b1 (by rw [er]; exact h.le) er.ge⟩

/-- **A follower at its row whose target is not at its row has a sunk target.** -/
theorem Goes.sunk (h : Goes e col Ξ f p q) (h1 : |p - rowOf col Ξ f| ≤ 1 / 4) (h2 : Far e col f → p = rowOf col Ξ f)
    (h3 : ¬ (|q - rowOf col Ξ f| ≤ 1 / 4 ∧ (Far e col f → q = rowOf col Ξ f))) : Sunk e col Ξ f q := by
  by_contra hS
  obtain ⟨a1, a2⟩ := not_or.1 hS
  have a1 := not_lt.1 a1
  have a2 : Far e col f → rowOf col Ξ f ≤ q := fun hF => not_lt.1 fun h => a2 ⟨hF, h⟩
  have h1 := abs_le.1 h1
  refine h3 ?_
  rcases h with h | ⟨k, b1, b2, b3⟩
  · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hF => le_antisymm (h.trans (h2 hF).le) (a2 hF)⟩
  · have b1 := abs_le.1 b1
    have hk : k = rk (palette col) (col f) := by
      have er : rowOf col Ξ f = row Ξ (rk (palette col) (col f)) := rfl
      rw [er] at h1
      exact row_near (Ξ := Ξ) (by linarith) (by linarith)
    have er : rowOf col Ξ f = row Ξ k := by rw [hk]; rfl
    exact ⟨by rw [er]; exact b2, fun hF => le_antisymm (b3 hF hk).2 (a2 hF)⟩

end looks

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H : ℝ}
  {f : Fin w.1.n} {s t m T N : ℕ}

/-- **Item (1), the targets.**  In an open run from an `OnRows` start a follower with a sunk target has only sunk targets for good. -/
theorem reads_sunk_aims (D : Even r α c e) (hR : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t))
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f)
    (hs : Sunk e w.1.col Ξ f (aimsAt r α c s f).2) (hst : s ≤ t) : t ≤ T → Sunk e w.1.col Ξ f (aimsAt r α c t f).2 := by
  induction t, hst using Nat.le_induction with
  | base => exact fun _ => hs
  | succ t _ ih =>
    intro ht
    have h1 := ih (by omega)
    rcases D.event t f with ⟨β, -, -, -, e2⟩ | ⟨-, e2, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · rw [e2]; exact h1
    · rw [e2] at h1
      rw [hz, part_snd]
      exact h1.mix (h1.look D.n5 (D.cells t) (hR t (by omega)) hf
        (hW t (by omega)) hQ hd) b0 b1

/-- `reads_sunk_aims` from an `OnRows` start of a `Full` team. -/
theorem sunk_aims (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t) (hf : Fol e f)
    (hs : Sunk e w.1.col Ξ f (aimsAt r α c s f).2) (hst : s ≤ t) : t ≤ T → Sunk e w.1.col Ξ f (aimsAt r α c t f).2 :=
  reads_sunk_aims D (fun t ht => (fixed_at D hFr hF hOv h0 ht).reads D.n5 (D.cells t))
    (fun _ => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv) hf hs hst

/-- **Item (1), the places**: one epoch later the follower is on sunk places for good. -/
theorem reads_sunk_places (D : Even r α c e) (hR : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t))
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f)
    (hs : Sunk e w.1.col Ξ f (aimsAt r α c s f).2) (hE : r.Epoch s m) (hmt : m ≤ t) (ht : t ≤ T) :
    Sunk e w.1.col Ξ f (placesAt r α c t f).2 := by
  obtain ⟨u, u1, u2, u3⟩ := SevenSeenService.Sys.look_in hE f
  have aim := fun t (h1 : s ≤ t) (h2 : t ≤ T) => reads_sunk_aims D hR hW hf hs h1 h2
  have run : ∀ t, u ≤ t → t ≤ T → Sunk e w.1.col Ξ f (placesAt r α c t f).2 := fun t hut => by
    induction t, hut using Nat.le_induction with
    | base =>
      intro h
      have := aim u u1 h
      rwa [(SevenGoodForever.looking D u3).2.1] at this
    | succ t _ ih =>
      intro h
      have h1 := ih (by omega)
      rcases D.event t f with ⟨β, b0, b1, e1, -⟩ | hL
      · rw [e1, part_snd]; exact h1.mix (aim t (by omega) (by omega)) b0 b1
      · rw [hL.1]; exact h1
  exact run t (by omega) ht

/-- `reads_sunk_places` from an `OnRows` start of a `Full` team. -/
theorem sunk_places (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t) (hf : Fol e f)
    (hs : Sunk e w.1.col Ξ f (aimsAt r α c s f).2) (hE : r.Epoch s m) (hmt : m ≤ t) (ht : t ≤ T) :
    Sunk e w.1.col Ξ f (placesAt r α c t f).2 :=
  reads_sunk_places D (fun t ht => (fixed_at D hFr hF hOv h0 ht).reads D.n5 (D.cells t))
    (fun _ => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv) hf hs hE hmt ht

/-- **Item (1)**: from one epoch after a sunk target on the followers are never `Close`, as long as the start is open. -/
theorem never_close (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t) (hf : Fol e f)
    (hs : Sunk e w.1.col Ξ f (aimsAt r α c s f).2) (hE : r.Epoch s m) : ∀ t, m ≤ t → t ≤ T → ¬ Close e w.1.col Ξ (placesAt r α c t) :=
  fun _ h1 h2 => (sunk_places D hFr hF h0 hOv hf hs hE h1 h2).not_close hf

/-- **Items (1) and (2)**: `2 N + 4` epochs after any time at which some follower has a sunk target the start is over. -/
theorem over_of_sunk (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hf : Fol e f) (hs : Sunk e w.1.col Ξ f (aimsAt r α c s f).2) (hE : r.EpochsBetween ((N + (N + 2) + 1) + 1) s T) :
    ∃ t ≤ T, Over r α c t := by
  by_contra hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  obtain ⟨m, E₁, E₂, -⟩ := SevenSeenService.Sys.split_epoch hE
  have low := fun t (h1 : m ≤ t) (h2 : t ≤ T) => sunk_places D hFr hF h0 hOv hf hs E₁ h1 h2
  have fix := fun t (h2 : t ≤ T) => (fixed_at D hFr hF hOv h0 h2).reads D.n5 (D.cells t)
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells m)
  rcases SevenRowsReach.view_or_over D hFr hF h0 hH hN E₂ hl with h | ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, -, h3⟩
  · exact hno h
  · have h4 := (low t h1 h2).lt
    rw [h3.1 f ((fol_iff D.n5 (D.cells t)).1 hf)] at h4
    have := row_low (col := w.1.col) (Ξ := Ξ) f
    linarith
  · exact sunk_no_view D.n5 (D.cells t) D.two w.2.2.2 (fix t h2.le) hf (low t h1 h2.le) (D.lead t hl) h3

/-- The ways of the followers, as long as the start is open. -/
theorem reads_goes_run (D : Even r α c e) (hR : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t))
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f) :
    ∀ t ≤ T, Goes e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2 := by
  intro t
  induction t with
  | zero => intro _; rw [aims_start D]; exact .inl le_rfl
  | succ t ih =>
    intro ht
    rcases reads_event D (hR t (by omega)) (hW t (by omega)) hf with
      ⟨β, b0, b1, e1, e2⟩ | ⟨e1, β, Z, b0, b1, e2, hZ⟩
    · rw [e1, e2]; exact (ih (by omega)).move b0 b1
    · rw [e1, e2]; exact goes_look hZ b0 b1

/-- `reads_goes_run` from an `OnRows` start of a `Full` team. -/
theorem goes_run (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t) (hf : Fol e f) :
    ∀ t ≤ T, Goes e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2 :=
  reads_goes_run D (fun t ht => (fixed_at D hFr hF hOv h0 ht).reads D.n5 (D.cells t))
    (fun _ => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv) hf

/-- **What the third case of `rests_or_pending` is**: if the places are `Close` and the targets are not, some follower has a sunk target. -/
theorem reads_pending_sunk (D : Even r α c e) (hR : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t))
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h) (hs : s ≤ T)
    (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : ¬ Close e w.1.col Ξ (aimsAt r α c s)) :
    ∃ f, Fol e f ∧ Sunk e w.1.col Ξ f (aimsAt r α c s f).2 := by
  by_contra hno
  have key : ∀ f, Fol e f → |(aimsAt r α c s f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 ∧
      (Far e w.1.col f → (aimsAt r α c s f).2 = rowOf w.1.col Ξ f) := fun f hf => by
    by_contra h
    exact hno ⟨f, hf, (reads_goes_run D hR hW hf s hs).sunk (h1.near f hf) (h1.far f) h⟩
  exact h2 ⟨fun f hf => (key f hf).1, fun f hf => (key f hf.1).2 hf⟩

/-- `reads_pending_sunk` from an `OnRows` start of a `Full` team. -/
theorem pending_sunk (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t) (hs : s ≤ T)
    (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : ¬ Close e w.1.col Ξ (aimsAt r α c s)) :
    ∃ f, Fol e f ∧ Sunk e w.1.col Ξ f (aimsAt r α c s f).2 :=
  reads_pending_sunk D (fun t ht => (fixed_at D hFr hF hOv h0 ht).reads D.n5 (D.cells t))
    (fun _ => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv) hs h1 h2

/-- **Item (2): the third case ends.**  If at the time `s` the places are `Close` and an old target of a follower is not, then the start is over
within `2 N + 4` epochs after `s`. -/
theorem over_of_pending (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : ¬ Close e w.1.col Ξ (aimsAt r α c s))
    (hE : r.EpochsBetween ((N + (N + 2) + 1) + 1) s T) : ∃ t ≤ T, Over r α c t := by
  by_contra hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  have hsT := epochs_le hE
  have h0 := SevenRowsNear.close_start D hFr hF hOv hsT h1
  obtain ⟨f, hf, hS⟩ := pending_sunk D hFr hF h0 hOv hsT h1 h2
  exact hno (over_of_sunk D hFr hF h0 hH hN hf hS hE)

/-- **`SevenRowsNear.rests_from_frame` without a premise on the targets**: only the places have to be `Close` at `s`. -/
theorem rests_of_close (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    {T₁ : ℕ} (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (h1 : Close e w.1.col Ξ (placesAt r α c s)) (hE : r.EpochsBetween ((2 * N + 3) + ((2 * N + 3) + 1)) s T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  by_cases h2 : Close e w.1.col Ξ (aimsAt r α c s)
  · exact SevenRowsNear.rests_from_frame D hFr hF hH (by linarith) h1 h2 hE hT
  · obtain ⟨t, h3, h4⟩ := over_of_pending D hFr hF hH (by linarith) h1 h2 (epochs_fewer hE (by omega))
    exact .inl ⟨t, h3.trans hT, h4⟩

/-- **Item (3): `SevenGoodForever.rests_or_pending` without its third case.**  Even `n`, a `Full` team, an admitted run from a frame, an `OnRows`
start.  With the epochs counted **from the frame** up to `T₁`: the start is over at some time up to `T`, or `Rests` holds from `T₁` on up to `T`. -/
theorem over_or_rests (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α)) {T₁ : ℕ}
    (hE : r.EpochsBetween ((((N + (N + 2) + 1) + 1) + (2 * w.1.n - 3) * (N + (N + 2) + 1)) + ((2 * N + 3) + ((2 * N + 3) + 1))) 0 T₁)
    (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases SevenGoodForever.over_or_close D hFr hF h0 hH (by linarith) E₁ with ⟨t, h1, h2⟩ | ⟨s, h1, h2⟩
  · exact .inl ⟨t, by omega, h2⟩
  · exact rests_of_close D hFr hF hH hN h2 (epochs_earlier h1 E₂) hT

end runs
end SevenPendingClose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
