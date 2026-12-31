module

public import MobilityMatters.Survey.Separation.Async.SevenLastSixBelow

@[expose] public section

/-!
# Even teams, `n ≥ 6`: a last step with a leader off its base column, and last steps with moves pending

Hub task 7699, after 7655 (`SevenLastSixBelow.lean`) and 7661 (`SevenLastPending.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no
survey row is booked.  Items (1) and (2) of the task are proved for every even `n ≥ 6`; item (3) is the reduction to named cases, and these cases are **open**.

A **last step** (`SevenLooseInner.LastStep`) is of the first kind if a follower gets a new target while all leaders are exactly on their base columns, and of the second kind if a leader on its base
column has a good view and gets a new target on this column.

## Results

1. **A last step at rest with a leader off its base column: the start is over at this very time** (`over_of_awayStep`), so an open run has no such step.
2. **Every last step at rest ends the start in time** (`over_of_anyRestStep`), wherever the leaders are.  With both on their base columns this is `SevenLastSixBelow.over_of_restStep6`.
3. **Moves pending** (`over_or_left6`): the version of `SevenLastPending.over_or_left` for every even `n ≥ 6`.  From `LooseOrder`, in time the start is over or there is a first last step in one of
   four cases, listed below.  For one pending follower: `over_or_remains`.
4. **What a last step with a leader off its base column looks like, moves pending** (`away_view`): no leader is outside; it is the step of the other leader, on its base column; and this one sees a
   service, or all followers are exactly on their rows and the places are final under the true colours.

## Why

* **Result 1 is about one view and needs no epochs.**  With a leader `q` off its base column only the second kind is left.  The good view excludes a leader outside, so the case "outside" is empty
  and `q` is strictly inside.  A view of a service, all robots at rest, is the end of the start.  A final view allows a leader inside only while all followers are on their rows (`rows_of_away`, the
  last clause of `LeadPlace`).  The looking leader `l` may take a wrong colour for its own.  If some follower has the true colour of `l`, then every colour is present among the followers, no
  follower calls `l`, and `l` stays: it is on the row of the colour that it takes for its own, or on the level.  This is no last step.  If no follower has this colour, `l` may be anywhere from the
  lowest row to the level, so the view is final under its true colour as well (`true_of_away`).
* **There was no proof for `n ≥ 8` to carry over.**  Cases (i) and (ii) of `SevenLastCaseOne` and `SevenLastStart` are states *after* a last step at rest with both leaders on their base columns;
  `SevenLastStart.over_of_restStep` assumes this (`hb`).  So result 1 is new for `n ≥ 8` too, and `n ≥ 8` is used nowhere.
* **Where `n ≥ 8` was used with moves pending**: `SevenLastPending.crowd_eight`, three followers beside the pending follower `f` and the called one `g`.  For `n = 6` there are two.  But if `g` reads its
  true colour, `g` is near its row and only `f` has to be left out; if it reads a foreign colour and the target of `f` is allowed, only `g`.  Then three others are there (`crowd_one`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above
each follower.  *Sizes* are `hN` and `hJ`, lower bounds for `N` and `J`; `hJ` has `+ 8` in `over_of_anyRestStep` and `+ 10` in `over_or_left6` and `over_or_remains`.  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is `Over` at some time `u ≤ T`, which may be before `t`.
*Rest* is `h0 : tgt = plc` at `t`.  `Team` is one view of a team with its leaders near their bases.  `V : Views` says what `g` reads.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_awayStep`** (item (1)) | `D`, Rest, `hq`, `hoff` (some leader is off its base column), `h : LastStep` at `t`: `Over` at `t` | PROVED here, one state; **no epochs, no frame, no sizes, any even `n` of `Duo`** |
| **`over_of_anyRestStep`** (item (2)) | `D`, `6 ≤ n`, Frame, Low, Sizes (`hJ` has `+ 8`), Rest, `h : LastStep` at `t`, Epochs (`J + N + 8 + sunkEpochs`) | PROVED here, over time |
| **`over_or_left6`** (item (3)) | `D`, `6 ≤ n`, Frame, Low, Sizes (`hJ` has `+ 10`), `K : LooseOrder` at `s`, Epochs (`leftEpochs6`): over, or one of the four cases below | PROVED here, over time; the four cases are OPEN |
| `over_or_remains` | `D`, `6 ≤ n`, Frame, Low, Sizes (`hJ` has `+ 10`), `hb` (the leaders on their base columns, with their targets), `hc` (`g` is called), `hf`, `hfg` (`f` is another follower), `rest` (all followers but `f` rest), `sink` (the target of `f` is not above its place), Epochs (`oneEpochs`): over, or `Remains` | PROVED here, over time |
| `away_view` | `D`, `hq`, `hoff`, `h : LastStep`; moves may be pending | PROVED here, one state |
| `rows_of_away` | `Team`, `hl`, `hq` (two leaders), `hoff` (the second one off its base column), `hI` (a final view of the first one) | PROVED here, one view |
| `calm_of_away` | `Team`, `n` even, `hq`, `hoff`, `hin` (this leader is not outside) | PROVED here, one view |
| `true_of_away` | `Team`, `n` even, `hl`, `hlb` (`l` on its base column), `hq`, `hoff`, `hin` (no leader outside), `hT` (a look of `l`), `hz` (its target is not its place), `ha`, `hI` (its final view, under a colour `a`) | PROVED here, one view |
| `crowd_one` | `D`, `6 ≤ n`, `Team` | PROVED here, one state |
| `UnderRest`, `Remains`, `leftEpochs6` | | DEFINED |

**Not covered here.**  The four cases of `over_or_left6`; in each some robot has an old target, `Loose` holds, and `LooseOrder` holds unless a leader has its target outside.

* **A.** No follower is called with all leaders on their base columns: the last step is of the second kind only.  The other leader may be strictly inside (then `away_view` applies) or not.
* **B.** Some leader has an old target off its base column, inside or outside.
* **C.** Two or more followers have old targets.  `SevenLastPending.over_of_foreignCall`, `over_of_trueCall`, `over_of_far` and `SevenLastSixBelow.near_ends6`, `deep_ends6`, `over_of_anchor` end a
  part of this case; they hold for `n = 6`, and what they leave is not worked out here.
* **D.** One follower `f` beside the called one `g` is pending, or only targets of leaders on their own base columns are, and `Remains` holds.  Three kinds.  (D1) `g` reads its true colour, all
  followers but `f` have it, `f` has another one, the target of `f` is at least `3/4` below its row, both leaders are `Present`, no leader is under all the others, and the way of `f` comes to the row `R` of the others, up to
  `1/4`, or to the row of `f` under `R`.  (D2) `g` reads a foreign colour and the target of `f` is not allowed (`Tame`).  (D3) `g` reads a foreign colour `a`, all followers but `g` have it, the
  target of `f` is allowed, and, if the colours of the leaders are `Present`, no leader is under all followers but `g`.

Also not covered: that a run comes to `LooseOrder` from every entry to the start (see `SevenLastPending.lean`); what follows such a last step in the four cases, so a bound for the whole start; `n = 4`;
odd teams; the correctness of the whole program and the headline row for Theorem 2.  No admitted run that is never over is given, and none is excluded in the cases A to D.

No simulation and no search was run for this file; all statements are proofs.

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

namespace SevenLastSixAway

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_end)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of ne_of inside_of finish_of)
open SevenOver (HomeX WaitX)
open SevenHaltSix (Fit foll_ne base_of_offs)
open SevenLastFalls (Views look_read gap_eq)
open SevenLastPending (Tame Barred Present cross_of band_near tame_views tame_fit fit_views barred_of_under)

/-! ## One view: a leader on its base column, the other one strictly inside -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β Ξ ρ : ℝ} {l q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **In a final view with a leader off its base column all followers are on their rows.** -/
theorem rows_of_away (h : Team x col e) (hl : Leads x b l) (hq : Leads x β q) (hoff : (x q).1 ≠ β)
    (hI : InFinal n (palette col) (seenBy col x l a) Ξ) : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0 := by
  have mem : ∀ j, (x j, if j = l then a else col j) ∈ seenBy col x l a := fun j =>
    Finset.mem_image_of_mem (fun i => (x i, if i = l then a else col i)) (Finset.mem_univ j)
  intro f hf
  rcases hI.2 β hq.1 _ (mem q) hq.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 hoff
  · exact absurd (congrArg Prod.fst h1) hoff
  · exact absurd h1 hoff
  · have h2 := h1 _ (mem f) hf
    rw [ite_eq_right (ne_of h hf hl)] at h2
    exact sub_eq_zero.2 h2

/-- With a leader strictly inside there is no homecoming and no complete break. -/
theorem calm_of_away (h : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hoff : (x q).1 ≠ β) (hin : ¬ Outside β (x q).1) :
    (¬ ∃ H, HomeX x H) ∧ ¬ ∃ H, WaitX x H := by
  have hb := ne_zero h.n5 ho hq.1
  have h1 : offs β (x q).1 < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h2 => hin ?_) fun h2 => hoff (base_of_offs hb h2)
    unfold Outside
    rw [ite_eq_right hb, ← offs_end hb]; exact h2
  exact ⟨fun ⟨_, _, h2, _⟩ => absurd (h2 β q hq).1.1 (not_le.2 h1), fun ⟨_, h2, _⟩ => by linarith [(h2 β q hq).1]⟩

/-- **The one step of item (1).**  A leader `l` on its base column has a final view, the other leader `q` is strictly inside, and the look of `l` gives a target that is not its place.  Then
the view is final under the true colour of `l` too: no follower has this colour, or `l` would stay. -/
theorem true_of_away (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hlb : (x l).1 = b) (hq : Leads x β q) (hoff : (x q).1 ≠ β)
    (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1) (hT : Turn col x l ρ z) (hz : z ≠ x l) (ha : a ∈ palette col)
    (hI : InFinal n (palette col) (seenBy col x l a) Ξ) : InFinal n (palette col) (seenBy col x l (col l)) Ξ := by
  have h0 := rows_of_away h hl hq hoff hI
  have hbβ : β ≠ b := fun h1 => by subst h1; exact hoff (by rw [h.lead_one hq hl]; exact hlb)
  have only : ∀ j β', Leads x β' j → j = l ∨ j = q := fun j β' hj => by
    rcases (base_even ho).1 hj.1 with h1 | h1 <;> rcases (base_even ho).1 hl.1 with h2 | h2 <;> rcases (base_even ho).1 hq.1 with h3 | h3 <;> first
      | exact absurd (h3.trans h2.symm) hbβ
      | exact .inl (h.lead_one hj (by rw [h1, ← h2]; exact hl))
      | exact .inr (h.lead_one hj (by rw [h1, ← h3]; exact hq))
  have ql : q ≠ l := fun h1 => hbβ (h.lead_base hq (by rw [h1]; exact hl))
  have place := SevenSeenOver.home_place h (fun f hf => ne_of h hf hl) hI hl hlb
  simp only [ite_true] at place
  -- the third place needs a follower `1/4` off its row
  have no3 : ∀ f, Foll n (x f).1 → |off (palette col) Ξ (x f, if f = l then a else col f)| ≠ 1 / 4 := fun f hf h1 => by
    rw [ite_eq_right (ne_of h hf hl)] at h1
    have h2 : off (palette col) Ξ (x f, col f) = 0 := h0 f hf
    rw [h2, abs_zero] at h1; norm_num at h1
  by_cases hc : ∃ f, Foll n (x f).1 ∧ col f = col l
  · exfalso
    obtain ⟨f₀, hf₀, hc₀⟩ := hc
    have pres : ∀ j, ∃ f, Foll n (x f).1 ∧ col f = col j := fun j => by
      rcases h.foll_or j with hj | ⟨β', hj⟩
      · exact ⟨j, hj, rfl⟩
      rcases only j β' hj with rfl | rfl
      · exact ⟨f₀, hf₀, hc₀⟩
      · obtain ⟨k, hk, hkc⟩ := h.twice j
        rcases h.foll_or k with h1 | ⟨β'', h1⟩
        · exact ⟨k, h1, hkc⟩
        · rcases only k β'' h1 with rfl | h2
          · exact ⟨f₀, hf₀, hc₀.trans hkc⟩
          · exact absurd h2 hk
    obtain ⟨hH, hW⟩ := calm_of_away h ho hq hoff (hin β q hq)
    obtain ⟨zt, s, -, -, hzt, -, hcase⟩ := SevenSeenOver.lead_go h ho hl hT hH hW hin ha hI ⟨f₀, hf₀, h0 f₀ hf₀⟩
    have stay : zt = x l → False := fun h1 => hz (by rw [hzt, h1]; exact Prod.ext (by show _ + s * (_ - _) = _; ring) (by show _ + s * (_ - _) = _; ring))
    rcases hcase with ⟨h1 | ⟨b', l', -, -, hab⟩, -⟩ | ⟨-, h1, ⟨f, hf, hF, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨h2, hrow⟩⟩⟩
    · exact h1 hlb
    · obtain ⟨f, hf, hfc⟩ := pres l'
      exact hab f hf hfc
    · have g0 := h0 f hf
      rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [g0] at h2 <;> norm_num at h2
    · exact stay h2
    · rcases place with ⟨h3, -⟩ | h3 | ⟨-, -, f, hf, -, -, h3⟩ | ⟨h3, -⟩
      · exact hrow _ (rk_pos ha) (rk_le _ _) h3
      · exact stay (Prod.ext (h1.trans hlb.symm) (h2.trans h3.symm))
      · exact no3 f hf h3
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨f, hf, hfc⟩ := pres j
        exact h3 f hf (by rw [ite_eq_right (ne_of h hf hl)]; exact hfc)
  -- no follower has the colour of `l`
  have form : ∀ {c}, ∀ s ∈ seenBy col x l c, Foll n s.1.1 → ∃ k, Foll n (x k).1 ∧ s = (x k, col k) := fun s hs hf => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨k, hf, by simp only [ite_eq_right (ne_of h hf hl)]⟩
  have mem : ∀ {c} k, Foll n (x k).1 → (x k, col k) ∈ seenBy col x l c := fun {c} k hk =>
    Finset.mem_image.2 ⟨k, Finset.mem_univ k, by simp only [ite_eq_right (ne_of h hk hl)]⟩
  have right : ∀ s ∈ seenBy col x l (col l), Foll n s.1.1 → off (palette col) Ξ s = 0 := fun s hs hf => by
    obtain ⟨k, hk, rfl⟩ := form s hs hf
    exact h0 k hk
  have rows : ∀ s ∈ seenBy col x l (col l), Foll n s.1.1 → Right (palette col) Ξ s := fun s hs hf => sub_eq_zero.1 (right s hs hf)
  refine ⟨fun s hs hf => ⟨by rw [right s hs hf, abs_zero]; norm_num, fun hn => absurd (right s hs hf) hn⟩, fun β' hβ' s hs hw => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
  have hj : Leads x β' j := ⟨hβ', hw⟩
  rcases only j β' hj with rfl | rfl
  · obtain rfl := h.lead_base hj hl
    have hr : ∀ c : Fin m, row Ξ (palette col).card ≤ row Ξ (rk (palette col) c) ∧ row Ξ (rk (palette col) c) ≤ Ξ := fun c => by
      have h1 : (rk (palette col) c : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
      have h2 : (0 : ℝ) ≤ rk (palette col) c := Nat.cast_nonneg _
      unfold row; constructor <;> linarith
    have hb : row Ξ (palette col).card ≤ (x j).2 ∧ (x j).2 ≤ Ξ := by
      rcases place with ⟨h1, -⟩ | h1 | ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
      · rw [h1]; exact hr _
      · rw [h1]; exact ⟨Service.row_card_le _ _, le_rfl⟩
      · exact ⟨(hr _).1.trans h1, h2⟩
      · exact ⟨h1, h2⟩
    refine .inr (.inr (.inr ⟨rows, .inr ⟨fun s hs hf hsc => ?_, hlb, hb.1, hb.2⟩⟩))
    obtain ⟨k, hk, rfl⟩ := form s hs hf
    exact hc ⟨k, hk, by simpa using hsc⟩
  · obtain rfl := h.lead_base hj hq
    have old := hI.2 β' hq.1 _ (Finset.mem_image_of_mem (fun i => (x i, if i = l then a else col i)) (Finset.mem_univ j)) hq.2
    rcases old with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨-, (h1 | ⟨s, hs', hsf, hso, hsw, -⟩) | ⟨-, h1, -⟩⟩
    · exact absurd h1 hoff
    · exact absurd (congrArg Prod.fst h1) hoff
    · exact absurd h1 hoff
    · exact absurd (congrArg Prod.fst h1) hoff
    · obtain ⟨k, hk, rfl⟩ := form s hs' hsf
      exact .inr (.inr (.inr ⟨rows, .inl (.inr ⟨_, mem k hk, hsf, hso, hsw, fun s hs hf _ _ => rows s hs hf⟩)⟩))
    · exact absurd h1 hoff

end static

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g q : Fin w.1.n}
  {s t T N J : ℕ} {a : Fin w.1.m}

/-- **A last step with a leader off its base column, moves pending or not**: it is the step of the leader `p` on its own base column, no leader is outside, and `p` sees a service, or all
followers are exactly on their rows and the places are final under the true colours. -/
theorem away_view (D : Duo r α c e b b' l l') (hq : Leads (plc r α c t) β q) (hoff : (plc r α c t q).1 ≠ β) (h : LastStep r α c t) :
    (∀ β' j, Leads (plc r α c t) β' j → offs β' (plc r α c t j).1 ≤ 0) ∧
    ∃ β' p, Leads (plc r α c t) β' p ∧ (plc r α c t p).1 = β' ∧ r.Looks t p ∧
      ((∃ a X, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∨
        ∃ X, (∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f = 0) ∧
          InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col p)) X) := by
  rcases h with ⟨g, -, hb⟩ | ⟨β', p, hp, h1, hl, hS, hne, -⟩
  · exact absurd (hb β q hq) hoff
  have hin := inside_of D hS
  have tm := team_le D hin
  refine ⟨hin, β', p, hp, h1, hl, ?_⟩
  obtain ⟨a, ha, hS1, X, hX | hX⟩ := hS
  · exact .inl ⟨a, X, hX⟩
  have hout : ∀ β j, Leads (plc r α c t) β j → ¬ Outside β (plc r α c t j).1 := fun β j hj =>
    SevenHaltSix.not_outside (ne_zero D.n5 D.even hj.1) (hin β j hj)
  exact .inr ⟨X, rows_of_away tm hp hq hoff hX, true_of_away tm D.even hp h1 hq hoff hout (D.look hl).2.2 hne ha hX⟩

/-- **Item (1): a last step at rest with a leader off its base column: the start is over at this time.**  Every even team, `n ≥ 6` not used. -/
theorem over_of_awayStep (D : Duo r α c e b b' l l') (h0 : tgt r α c t = plc r α c t) (hq : Leads (plc r α c t) β q) (hoff : (plc r α c t q).1 ≠ β)
    (h : LastStep r α c t) : Over r α c t := by
  obtain ⟨hin, β', p, hp, h1, -, V⟩ := away_view D hq hoff h
  have tm := team_le D hin
  have clean : ∀ {X}, Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X → Over r α c t := fun {X} hO =>
    .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq => tm.lead_near hq, X, hO⟩)
  rcases V with ⟨a, X, hX⟩ | ⟨X, -, hX⟩
  · obtain ⟨S, OO⟩ := SevenSeenService.serve_of tm hp hX
    exact clean (X := X) (by rw [h0]; exact ⟨.inl ⟨S, OO⟩, SevenSeenService.serve_notLow tm S⟩)
  · have same : ∀ p : Fin w.1.n, seenBy w.1.col (plc r α c t) p (w.1.col p) = Finset.univ.image fun j => (plc r α c t j, w.1.col j) := fun p =>
      Finset.image_congr fun j _ => by
        by_cases hj : j = p
        · simp [hj]
        · simp [hj]
    have hpq : p ≠ q := fun h2 => by
      subst h2
      exact hoff (by rw [tm.lead_base hq hp]; exact h1)
    have hX' := hX
    rw [same p, ← same q] at hX'
    obtain ⟨F, L⟩ := finish_of tm (D.cells t) hp hq hpq (fun β'' j hj => by
      rcases D.third hj with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases D.third hp with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rcases D.third hq with ⟨-, h4⟩ | ⟨-, h4⟩ <;> first
        | exact absurd (h3.trans h4.symm) hpq
        | exact .inl (h2.trans h3.symm)
        | exact .inr (h2.trans h4.symm)) hX hX'
    exact clean (X := X) (by rw [h0]; exact ⟨.inr F, L⟩)

/-- **Item (2): every last step at rest ends the start in time**, every even `n ≥ 6`, wherever the leaders are. -/
theorem over_of_anyRestStep (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (h : LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_cases hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · exact SevenLastSixBelow.over_of_restStep6 D hn hF hH hN hJ h0 hb h hE
  · push Not at hb
    obtain ⟨β, q, hq, hoff⟩ := hb
    exact ⟨t, epochs_le hE, over_of_awayStep D h0 hq hoff h⟩

/-! ## Moves pending, `n ≥ 6` -/

/-- Beside one follower there are three others. -/
theorem crowd_one (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (f : Fin w.1.n) : SevenLastPending.Crowd {f} (plc r α c t) := by
  obtain ⟨p, p1, -, -, p2⟩ := foll_ne tm hn D.even f f f
  obtain ⟨q, q1, q2, -, q3⟩ := foll_ne tm hn D.even f p p
  obtain ⟨s, s1, s2, s3, s4⟩ := foll_ne tm hn D.even f p q
  exact ⟨p, q, s, ⟨by simp [p1], inner_of tm p2⟩, ⟨by simp [q1], inner_of tm q3⟩, ⟨by simp [s1], inner_of tm s4⟩, q2, s2, s3⟩

/-- Some leader is, with its target, under every follower other than `f`. -/
def UnderRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ p, (p = l ∨ p = l') ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → (plc r α c t p).2 < (plc r α c t i).2 ∧ (tgt r α c t p).2 < (plc r α c t i).2

/-- **What is left of a last step with one follower `f` pending**, `n ≥ 6`; the called follower `g` takes the colour `a` for its own and reads the level `X`.
* `g` reads its true colour: all followers beside `f` have it and `f` has not; the target of `f` is at least `3/4` below its row; both leaders are `Present`; no leader is under all the others; and the way of `f` comes to
  their row `R`, up to `1/4`, or to the row of `f` under `R`.
* `g` reads a foreign colour: the target of `f` is not allowed (`Tame`), or all followers beside `g` have the colour `a` and, if the colours of the leaders are `Present`, no leader is under all
  of them. -/
def Remains (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' f g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  (a = w.1.col g ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) ∧ w.1.col f ≠ a ∧ Present r α c l l' ∧ ¬ UnderRest r α c l l' f t ∧
      (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) ∧
      ((row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c t f).2 ∧ (tgt r α c t f).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4) ∨
        (rowOf w.1.col (row X (rk (palette w.1.col) a)) f ≤ (plc r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col (row X (rk (palette w.1.col) a)) f))) ∨
    (a ≠ w.1.col g ∧ (¬ Tame {g} w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f) ∨
      ((∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) ∧ (Present r α c l l' → ¬ UnderRest r α c l l' g t))))

/-- **A last step of a follower `g` while one other follower `f` has an old target**, every even `n ≥ 6`: the start is over in time, or `Remains` holds for what `g` reads.  All leaders are on their
base columns, with their targets, which may be old; all followers but `f` rest, and the target of `f` is not above its place. -/
theorem over_or_remains (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) (hf : Inner w.1.n (plc r α c t f).1)
    (hfg : f ≠ g) (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (hE : r.EpochsBetween (SevenLastPending.oneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ a X, Views w.1.col (plc r α c t) g a X ∧ Remains r α c l l' f g a X t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  unfold SevenLastPending.oneEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have hE₃ : r.EpochsBetween (J + N + 5) t T := epochs_fewer hE₂ (by omega)
  have hb₀ := fun β p hp => (hb β p hp).1
  have tm := team_le D fun β p hp => (by rw [hb₀ β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hS : AllSink r α c t := fun i hi => by
    by_cases h : i = f
    · rw [h]; exact sink
    · rw [rest i h hi]
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  rcases look_read tm D.even hc.1.foll (D.look hc.2.1).2.2 hb₀ with h | ⟨a, X, V, β, s, -, -, hz, -, hs⟩
  · exact hc.2.2 h
  have hx' := fun h => hx ⟨a, X, V, h⟩
  by_cases ha : a = w.1.col g
  swap
  · -- a foreign colour: only `g` is left out of account
    obtain ⟨hT, y⟩ : Tame {g} w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f) ∧
        ((∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) → Present r α c l l' ∧ UnderRest r α c l l' g t) := by
      refine ⟨by_contra fun h => hx' (.inr ⟨ha, .inl h⟩), fun h => ?_⟩
      by_contra h1
      exact hx' (.inr ⟨ha, .inr ⟨h, fun hP hU => h1 ⟨hP, hU⟩⟩⟩)
    refine hO (SevenLastPending.over_of_foreignCall (M := {g}) D hn hF hH hN (by linarith) hb hS hc.2.1 V ha (by simp)
      (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hc.1) (crowd_one D hn tm g) ?_ (fun k hk hk' => ?_) hE₃)
    · by_contra bar
      obtain ⟨i, hi, -, -, hi'⟩ := foll_ne tm hn D.even g g g
      have one : ∀ j, j ≠ g → Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col i := fun j hj hj' => by_contra fun h =>
        bar (.inl ⟨j, i, ⟨by simp [hj], hj'⟩, ⟨by simp [hi], inner_of tm hi'⟩, h⟩)
      have hai : a = w.1.col i := by
        by_contra hne
        refine bar (.inr (.inr ⟨g, by simp, fun k hk hk' => ?_⟩))
        rw [(D.look hc.2.1).1]
        exact band_near V.mem (by rw [one k (by simpa using hk) hk']; exact hne) V.own.1 V.own.1
      obtain ⟨hP, p, hp, hU⟩ := y fun j h1 h2 => (one j h1 h2).trans hai.symm
      exact bar (barred_of_under D tm (crowd_one D hn tm g) hP (fun k hk hk' => tame_views V (by simp) hk hk'.foll) ⟨p, hp, fun k hk => hU k (by simpa using hk)⟩)
    · by_cases hkf : k = f
      · rw [hkf]; exact hT
      · rw [rest k hkf hk']
        exact tame_views V (by simp) hk hk'.foll
  -- the true colour: only `f` is left out of account
  subst ha
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have fit := fun i (hi : Foll w.1.n (plc r α c t i).1) => fit_views hc.1.foll V hi
  have hfr : ∀ k, k ≠ f → Inner w.1.n (plc r α c t k).1 → Fit w.1.col (plc r α c t) k ((tgt r α c t k).2 - rowOf w.1.col X k) := fun k hk hk' => by
    rw [rest k hk hk']; exact fit k hk'.foll
  have f1 := abs_le.1 (fit f hf.foll).1
  have f2 := SevenLastPending.depth O (D.inner 0 hf) t (epochs_le hE)
  have f3 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  by_cases hP : Present r α c l l'
  swap
  · -- no leader has the colour of a follower, so `g` would stay
    have ab := SevenHaltSix.absent_both D tm hP
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := (fit g hc.1.foll).2 h1
      exact ab β p hp g hc.1.foll hq.2.1
    have s0 : s = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := hs h1
      exact ab β p hp g hc.1.foll hq.symm
    have g1 : (plc r α c t g).2 = row X (rk (palette w.1.col) (w.1.col g)) := sub_eq_zero.1 g0
    have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    refine hc.2.2 (Prod.ext ?_ (by rw [hz, s0, ← g1]; ring))
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hc.1), Settle.inner_at D.n5 (D.cells t) hc.1]
  by_cases bad : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)
  · obtain ⟨hB, hR⟩ := O.rels hH
    have hg1 := (abs_le.1 (fit g hc.1.foll).1).2
    have hg2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    rw [gap_eq] at hg1
    refine hO (SevenHaltSix.over_of_fit D hn hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2, ?_⟩)
      (fun k hk => ⟨fit k hk.foll, ?_⟩) hE₁)
    · have := hR t (epochs_le hE)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [(this.1 g hc.1).2.1]
      · linarith [(this.2 g hc.1).2.1]
    · by_cases h : k = f
      · rw [h]; exact bad
      · exact hfr k h hk
  by_cases far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  swap
  · exact hO (SevenLastPlain.over_of_anyOld (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) (by linarith) hb hf
      (fun k hk hk' => ⟨fit k hk'.foll, hfr k hk hk'⟩) ⟨by linarith [f1.1], f1.2⟩ ⟨by linarith [f1.1], by linarith [f1.2]⟩
      (fun h => absurd h far) bad hE₂)
  have C := crowd_one (t := t) D hn tm f
  have tame : ∀ k, k ∉ ({f} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t k).1 → Tame {f} w.1.col (plc r α c t) k ((tgt r α c t k).2 - rowOf w.1.col X k) :=
    fun k hk hk' => tame_fit (hfr k (by simpa using hk) hk')
  by_cases bar : Barred r α c l l' {f} X (plc r α c t) t
  · exact hO (SevenLastPending.over_of_trueCall (M := {f}) D hn hF hH hN (by linarith) hb hS hc.1 V (fun k hk => by rw [Finset.mem_singleton.1 hk]; exact hf) C bar tame
      (by simp) far hE₃)
  have one : ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col g := fun j hj hj' => by_contra fun h =>
    bar (.inl ⟨j, g, ⟨by simp [hj], hj'⟩, ⟨by simp [hfg.symm], hc.1⟩, h⟩)
  refine hx' (.inl ⟨rfl, one, fun hfa => ?_, hP, fun ⟨p, hp, hU⟩ => ?_, far, ?_⟩)
  · -- else all robots have one colour
    have all : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col g := fun j hj => by
      by_cases h1 : j = f
      · rw [h1]; exact hfa
      · exact one j h1 hj
    have any : ∀ j, w.1.col j = w.1.col g := fun j => by
      rcases tm.foll_or j with h | ⟨β, h⟩
      · exact all j (inner_of tm h)
      · obtain ⟨k, hk, hk'⟩ := hP j ((D.third h).imp And.right And.right)
        rw [← hk']; exact all k (D.inner t hk)
    obtain ⟨j₁, j₂, hj⟩ := tm.two
    exact hj ((any j₁).trans (any j₂).symm)
  · exact bar (barred_of_under D tm C hP (fun k _ hk' => tame_fit (fit k hk'.foll)) ⟨p, hp, fun k hk => hU k (by simpa using hk)⟩)
  · refine cross_of (fun h => bar (.inr (.inr ⟨f, by simp, fun k hk hk' => ?_⟩))) sink
    have : rowOf w.1.col X k = row X (rk (palette w.1.col) (w.1.col g)) := by unfold rowOf; rw [one k (by simpa using hk) hk']
    rw [this]; exact h

/-- The number of epochs that `over_or_left6` needs. -/
def leftEpochs6 (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  SevenLooseInner.boundLast n κ ρ H N + (SevenHaltSix.haltEpochs J N S + (N + 2 + 1) +
    (SevenLastPending.oneEpochs J N S + SevenLooseReturn.outEpochs N + (J + N + 8 + SevenLastMono.sunkEpochs J N S)))

/-- **Item (3): from `LooseOrder`, what is left**, every even `n ≥ 6`: in time the start is over, or there is a first last step `t`, with `Loose`, some robot has an old target at `t`, and one of
these is true: no follower is called at `t` with all leaders on their base columns (then the last step is that of a leader, and `away_view` tells what it sees if the other one is off its column);
or some leader has an old target that is not on its base column; or two followers have old targets; or one follower `f` beside the called one has, and `Remains` holds.
`LooseOrder` holds at `t`, unless a leader has its target outside. -/
theorem over_or_left6 (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → SevenLooseInner.LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ Views w.1.col (plc r α c t) g a X ∧ Remains r α c l l' f g a X t) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  unfold leftEpochs6 at hE
  obtain ⟨A, hA⟩ : ∃ A, A = SevenLastPending.oneEpochs J N (SevenStartEnds.size δ w.1) + SevenLooseReturn.outEpochs N := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = J + N + 8 + SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  rw [← hA, ← hA'] at hE
  rcases SevenLastPending.over_or_first (k := A + A') D hn hF hH hN (J := J) (by linarith) K hE with h | ⟨t, t1, hL, first, S, E⟩
  · exact .inl h
  have E₁ : r.EpochsBetween (SevenLastPending.oneEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer E (by rw [hA]; omega)
  have E₂ := epochs_fewer E (Nat.le_add_left A' A)
  rw [hA'] at E₂
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have tT := epochs_le E
  by_cases h0 : tgt r α c t = plc r α c t
  · exact hO (over_of_anyRestStep D hn hF hH hN (by linarith) h0 hL E₂)
  have LO : (∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → SevenLooseInner.LooseOrder r α c b b' l l' t := fun h =>
    SevenLastPending.order_at D hn hF hH hN (fun u hu h => hO ⟨u, hu, h⟩) K t1 first (h b l (D.lead t)) (h b' l' (D.lead' t)) (epochs_fewer E (by rw [hA]; omega))
  have hx' := fun h => hx ⟨t, t1, tT, hL, first, S, LO, h0, h⟩
  obtain ⟨x1, x2, x3, x4⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨fun h => hx' (.inl h), fun h => hx' (.inr (.inl h)), fun h => hx' (.inr (.inr (.inl h))), fun h => hx' (.inr (.inr (.inr h)))⟩
  obtain ⟨g, hc, hb₀⟩ := not_not.1 x1
  have hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => ⟨hb₀ β p hp, by_contra fun h => x2 ⟨β, p, hp, h⟩⟩
  have tm := team_le D fun β p hp => (by rw [hb₀ β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨f, hf, hfg, rest⟩ : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := by
    by_cases hp : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f
    · obtain ⟨f, hf, hft⟩ := hp
      exact ⟨f, hf, fun h => hft (by rw [h]; exact (D.look hc.2.1).1), fun i hi hi' => by_contra fun h => x3 ⟨i, f, hi, hi', hf, h, hft⟩⟩
    · obtain ⟨f, hf, -, -, hf'⟩ := foll_ne tm hn D.even g g g
      exact ⟨f, inner_of tm hf', hf, fun i _ hi' => by_contra fun h => hp ⟨i, hi', h⟩⟩
  rcases over_or_remains D hn hF hH hN hJ hb hc hf hfg rest (S.sink f hf) E₁ with h | ⟨a, X, V, h⟩
  · exact hO h
  · exact x4 ⟨g, f, a, X, hc, hf, hfg, V, h⟩

end runs

end SevenLastSixAway

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
