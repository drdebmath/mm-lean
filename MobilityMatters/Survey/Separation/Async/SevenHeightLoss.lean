module

public import MobilityMatters.Survey.Separation.Async.SevenHeightFinal

@[expose] public section

/-!
# Seventh revision for `separation/async`: the common height after a view of the final phase fails (odd `n ≥ 7`)

Hub task 7252, continues task 7243.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenHeightFinal` left open whether the common height `Z` holds with a loss of `1/4` at **all** later times while no break is complete
(`Loss`).  **It does not**, by an exact run that is only partly in Lean: the last eight events are theorems (`loss_fails`), the way from
`Dropped` to their start is an exact computation for `n = 7`, and the way to `Dropped` is by hand.  A follower at distance 2 or more can get a target up to `κ - 1` rows below its right row (`κ` colours),
with no complete break.  This speaks against the statement about the height and the claim, made by hand in task 7243, that below `Z` only the
follower that spoiled the view can be called.  **The program does not fall by it**: the leader is then on its way out.

**How it happens.**  A robot does not know its own colour.  A follower `a` next to the middle has an old target exactly `1/4` below its
row.  When it gets there, a leader of another colour takes this for a last signal and goes down from `(0, Z)`.  Then `a`, which knows by
the leader's colour that nobody waits for it, goes back to its row.  Now all followers are on their rows, but the leader stands between
two rows and sees no sound places for any own colour.  It breaks sideways at its height and passes signal points of followers that
are on their rows; such a follower takes the rank it is shown for its own and obeys.

| source | Lean | status |
|---|---|---|
| ours: the loss of `1/4` fails: eight literal events give any follower the row of any later rank | `SevenHeightLoss.loss_fails` | PROVED for odd `n ≥ 7`, from the state that its hypotheses describe (CONDITIONAL also: some other follower has not the rank `k`, and the least move is at most the depth of the signal point below `Ξ`); the target is too low for every `Z ≥ Ξ - 1/10` |
| ours: this state has the invariant of `SevenColumnHeight`, if `a` is next to the middle | `SevenHeightLoss.before_inv` | PROVED for odd `n ≥ 7` |
| ours: seven robots, three colours, the follower in column 3: right row `-3/2`, target `-7/2` | `SevenHeightLoss.seven_loses` | PROVED (least move `q ≤ 1/4`) |
| ours: that a run from `Dropped` reaches the state | none | NOT in Lean: exact computation, `n = 7`; that a run reaches its `Dropped` start is by hand (tasks 7201, 7221) |
| p. 188, LAST SIGNAL, in our program: the leader follows a follower of another colour | `SevenHeightLoss.False4.leader` | PROVED (`False4`, two followers have the leader's colour) |
| ours: this follower then goes back to its row | `SevenHeightLoss.False4.back` | PROVED (same hypotheses) |
| ours: leader on the middle column less than `1/3` below `Ξ`, all followers on their rows: not sound for any own colour, it breaks sideways | `SevenHeightLoss.not_sound_mid`, `breaks_mid` | PROVED for odd `n ≥ 7` |
| ours: one event keeps the order `InOrder`, with the same height | `SevenHeightLoss.order_evt` | PROVED (every `n`) |
| ours: a run that is in order at one time stays so | `SevenHeightLoss.order_run` | PROVED for odd `n ≥ 5` (`InOrder` and the leader near the middle at that time) |
| ours: after the ordinary end of a service the height holds with a loss of `1/4` for ever, and no target is above it | `SevenHeightLoss.ended_keeps` | PROVED for odd `n ≥ 5` (`EndedAt`: all rest, no old target) |
| ours: `Loss` with `1/4` at all later times from `Dropped` | none | NOT STATED; false by the exact run, its negation for runs is not in Lean |

`Framed`, `EndedAt` and `InOrder` at one time are **hypotheses about the run**.  No hypothesis about breaks or views is needed after that
time.  `Kept` also says who can be off its row: only nearest followers of the leader's colour, at most `1/4` below.

## The proof

* **Leader.**  Its view does not hold its colour.  Give it the colour of `a` (`swap`): then the places are in order, and the
  lemmas of `SixService` for a last signal apply.  This needs each colour twice after the change, so two followers of the leader's colour.
* **Follower `a`.**  The gate does not use the leader's colour, so it is open by the same change.  The only reading is `Ξ`, and it is not
  legitimate; for odd `n` that does not stop a follower.  No leader of its colour waits, so it goes to its row.
* **Break.**  A service needs a leader on the middle column to be at the height read, a final phase needs it on its row, at `Ξ`, or called.
* **Call.**  `SevenColumnFirst.obeys_any`.

## The search that came first

Exact arithmetic (integer vectors over a cyclotomic basis; no tolerance), literal rules.  **One directed run**, `n = 7`, colours of the
columns `-3, ..., 3` of ranks `1, 3, 2, 1, 2, 3, 1`: from a level row with old targets of rule W and the leader on the middle column, the
follower in column 1 is called for the wrong rank 3 (as in task 7201) and is stopped `1/4` below its right row; the leader comes home,
serves all others, and then the events of `loss_fails` follow.  All 52 states were checked for a complete break: none.  The loss is `2`.

Random walks (`n = 7` with two and three colours, `n = 9` with two; about 7 CPU-minutes) found **no** loss above `1/4`: they missed this
run, so they are no evidence for what is left below.  Control: with the clause for `3/4` removed from the break the directed run stops
at its first sideways break; the walks have no working control for this question.

## What is left (a flat list)

1. The negation for runs in Lean: an admitted run from an idle start to the state of `loss_fails`.
2. Which weaker bound holds at all later times.  The exact run loses `κ - 1` rows; whether more is possible, and how often, is open.
3. The first last view with an old target next to the middle that is not exactly `1/4` below the row.
4. The first phase after an early last view: nothing is proved here.
5. The link from `first_last_view` to `EndedAt`: that without old targets next to the middle the state is in order.  By hand it needs
   that no far follower rests between `Z` and its row while the leader is on the middle column; `SevenColumnHeight.Geo.Two` does not say it.
6. `loss_fails` when only one follower has the leader's colour.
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

namespace SevenHeightLoss

open Settle (Cells same_lead inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event)
open SevenRow (offs_mid)
open SevenRowRest (cells_run)
open SevenSideEnds (foll_of onCol_of own_zero team_near same_col)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (view_insert tidy_mem sight_ex cells_move obeys_any)
open SevenColumnHeight (Evt Team' geo hts row_le col_dist)
open SevenHeightFinal (home_of facts_of Loss)
open Six.Service (InOrder)

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g a : Fin n} {col : Fin n → Fin m} {Ξ h h₀ q σ : ℝ}
  {Q : GridView m} {s : ℝ × ℝ}

/-! ## The end of a service is in order -/

/-- **A resting end of a service is a final phase**: the leader is on `(0, Ξ)`, every follower is on its row, or `1/4` below it if it
is a nearest one of the leader's colour. -/
theorem finish_rest (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ))
    (hf : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f ∨ (x f).2 = rowOf col Ξ f - 1 / 4 ∧ col f = col l ∧
      ∀ g, g ≠ l → col g = col l → |(x f).1| ≤ |(x g).1|) : Finish col x x Ξ := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e', hx]; unfold Near; norm_num)
  have lead : ∀ b l', Leads x b l' → b = 0 ∧ l' = l := fun b l' h => by
    obtain rfl := (base_odd ho).1 h.1
    exact ⟨rfl, lead_one hn hc h hl⟩
  have key : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0 ∨ gap col x Ξ f = -(1 / 4) ∧ Caller col x 0 l f := fun f hff => by
    unfold gap
    rcases hf f (ne_l hff) with h | ⟨h, h1, h2⟩
    · exact .inl (by rw [h, sub_self])
    · refine .inr ⟨by rw [h]; ring, hff, h1, fun g hg hcg => ?_⟩
      rw [sub_zero, sub_zero]; exact h2 g (ne_l hg) hcg
  have call : ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → Caller col x 0 l f ∧ Towards x 0 f (gap col x Ξ f) := fun f hff h0 => by
    obtain ⟨h, hC⟩ := (key f hff).resolve_left h0
    exact ⟨hC, .inl ⟨by rw [h]; norm_num, own_zero _⟩⟩
  refine ⟨fun f hff => ?_, fun f hff h0 => ?_, fun f hff h0 => ?_, fun f hff h0 => ?_, fun b l' hl' => ?_, fun f hff h0 => ⟨fun g hg h1 => ?_,
    fun b l' hl' => ?_⟩⟩
  · have : |gap col x Ξ f| ≤ 1 / 4 := by
      rcases key f hff with h | ⟨h, -⟩ <;> rw [h]
      · norm_num
      · rw [abs_neg, abs_of_pos (by norm_num)]
    exact ⟨rfl, this, this⟩
  · obtain ⟨a, b⟩ := call f hff h0
    exact ⟨0, l, hl, a, b, fun h => absurd h (by rw [sq]; exact lt_irrefl _)⟩
  · obtain ⟨a, b⟩ := call f hff h0
    exact ⟨0, l, hl, a, b, fun h => absurd h (by rw [sq]; exact lt_irrefl _)⟩
  · exfalso
    rcases key f hff with h | ⟨h, -⟩ <;> rw [h] at h0 <;> norm_num at h0
  · obtain ⟨rfl, rfl⟩ := lead b l' hl'
    exact .inr (.inl ⟨hx, rfl⟩)
  · rw [(call f hff (h0.elim id id)).1.2.1, (call g hg (h1.elim id id)).1.2.1]
  · obtain ⟨rfl, rfl⟩ := lead b l' hl'
    have := (call f hff (h0.elim id id)).1.2.1
    exact ⟨fun h => absurd h (by rw [this]; exact lt_irrefl _), fun h => absurd h (by rw [this]; exact lt_irrefl _)⟩

/-- Such an end is in order, if some follower has the leader's colour. -/
theorem order_rest (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ))
    (htw : ∃ g, g ≠ l ∧ col g = col l)
    (hf : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f ∨ (x f).2 = rowOf col Ξ f - 1 / 4 ∧ col f = col l ∧
      ∀ g, g ≠ l → col g = col l → |(x f).1| ≤ |(x g).1|) : InOrder col x x Ξ := by
  refine ⟨.inr (finish_rest ho hn hc hl hx hf), fun b l' hl' hno _ => ?_⟩
  obtain rfl := (base_odd ho).1 hl'.1
  obtain rfl := lead_one hn hc hl' hl
  obtain ⟨g, hg, hcg⟩ := htw
  exact absurd hcg (hno g (foll_of ((inner_ne ho hn hc hl).2 hg)))

/-! ## The state in order stays so -/

/-- **Every event keeps the order**, with the same height. -/
theorem order_evt (hT : Team x col e) (hC : InOrder col x y Ξ) (hE : Evt col q x y x' y') : Team x' col e ∧ InOrder col x' y' Ξ := by
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hs, β, b0, b1, hz, -⟩
  · exact ⟨hT, hC⟩
  · exact Six.Service.inOrder_move hT hC b0 b1 hi hne
  · refine ⟨hT, ?_⟩
    have hT' := Six.Service.team_shift hT (x' i).2
    have hC' := Six.Service.inOrder_shift (x' i).2 hC
    have h0 : (lower (x' i).2 x' i).2 = 0 := sub_self _
    have hs' := (look_six (σ := σ) hT' hC' hQ h0).1 hs
    have := Six.Service.inOrder_look (y' := lower (x' i).2 y') hT' hC' hQ h0 hs' (by unfold lower; rw [hy]) b0 b1
      (by unfold lower; rw [hz]; unfold partWay; exact Prod.ext rfl (by simp only; ring))
      (fun j hj => by unfold lower; rw [hne j hj])
    have := Six.Service.inOrder_shift (-(x' i).2) this
    rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this

/-- **What the order says for odd `n`**: no follower and no target is above `Ξ`, none is more than `1/4` below the right row, and
one that is below its row has the leader's colour and is a nearest one of it. -/
theorem order_loss (ho : Odd n) (hT : Team x col e) (hC : InOrder col x y Ξ) (hl : Leads x 0 l) (hf : Foll n (x f).1) :
    ((x f).2 ≤ Ξ ∧ (y f).2 ≤ Ξ) ∧ (rowOf col Ξ f - 1 / 4 ≤ (x f).2 ∧ rowOf col Ξ f - 1 / 4 ≤ (y f).2) ∧
      ((x f).2 < rowOf col Ξ f ∨ (y f).2 < rowOf col Ξ f → Caller col x 0 l f) := by
  have hr : rowOf col Ξ f ≤ Ξ - 3 / 2 := row_le (rk_pos (mem_palette col f))
  rcases hC.1 with ⟨hS, -⟩ | hF
  · obtain ⟨-, ⟨e1, h | h⟩ | ⟨h1, h2, h3, -⟩⟩ := hS.foll f hf
    · rw [e1, h]; exact ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, by linarith⟩, fun h => by rcases h with h | h <;> linarith⟩
    · rw [e1, h]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => by rcases h with h | h <;> linarith⟩
    · exact ⟨⟨h3, h2.trans h3⟩, ⟨by linarith, by linarith⟩, fun h => by rcases h with h | h <;> linarith⟩
  · obtain ⟨-, h1, h2⟩ := hF.foll f hf
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    unfold gap at a1 a2
    have lead : ∀ b l', Leads x b l' → Caller col x b l' f → Caller col x 0 l f := fun b l' h hc => by
      obtain rfl := (base_odd ho).1 h.1
      rwa [hT.lead_one h hl] at hc
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
    rcases h with h | h
    · obtain ⟨b, l', h3, h4, -⟩ := hF.back f hf (by unfold gap; linarith)
      exact lead b l' h3 h4
    · obtain ⟨b, l', h3, h4, -⟩ := hF.out f hf (by unfold gap; linarith)
      exact lead b l' h3 h4

/-! ## The leader on the middle column -/

/-- With the leader on the middle column there is no homecoming and no complete break. -/
theorem mid_rules (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h0 : (x l).1 = 0) :
    (¬ ∃ H, HomeX x H) ∧ ¬ ∃ h, WaitX x h := by
  constructor
  · rintro ⟨H, -, -, b, l', hl', hne⟩
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl] at hne
    exact hne h0
  · rintro ⟨h, hw, -⟩
    have := (hw 0 l hl).1
    rw [offs_mid, h0, abs_zero] at this
    norm_num at this

/-- On the middle column a leader in reach is at the height that is read. -/
theorem reach_mid (ho : Odd n) {K : Finset (Fin m)} {S : GridView m} {p : ℝ × ℝ} (hK : ∀ q ∈ S, q.2 ∈ K)
    (hS : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1) (h : Reach n K S 0 Ξ p) (h0 : p.1 = 0) : p.2 = Ξ := by
  rcases h with rfl | ⟨q, hq, hf, -, ⟨s, -, -, e1, e2⟩, -⟩
  · rfl
  · have h3 := (SevenRow.sig_circle ho (hS q hq hf) hf (rk_pos (hK q hq)) (rk_le _ _) Ξ).2.2
    have e1 : p.1 - 0 = s * ((sig n K.card 0 Ξ q.1.1 (rk K q.2)).1 - 0) := e1
    rw [h0, sub_zero, sub_zero] at e1
    obtain rfl := (mul_eq_zero.1 e1.symm).resolve_right h3
    linarith

/-- **All followers are on their rows and the leader is on the middle column, less than `1/3` below `Ξ`: no own colour makes the places
sound.** -/
theorem not_sound_mid (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hx : x l = (0, h₀)) (hh : Ξ - 1 / 3 < h₀ ∧ h₀ < Ξ) (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f)
    {v : ℝ} {S : GridView m} (hV : View col x l v S) : ¬ Sound n (palette col) S := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have ne_l : ∀ {u : ℝ}, Foll n u → u ≠ 0 := fun hu e' => hu 0 hb (by rw [e']; unfold Near; norm_num)
  have back : ∀ q ∈ S, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (((x j).1, (x j).2 - v), col j) := fun q hq hf => by
    obtain ⟨j, h1, h2⟩ := hV.back q hq
    have hj : j ≠ l := by
      rintro rfl
      exact ne_l hf (by rw [h1, hx])
    exact ⟨j, hj, Prod.ext h1 (h2 (inn j hj) hj)⟩
  have mem : ∀ g, g ≠ l → (((x g).1, (x g).2 - v), col g) ∈ S := fun g hg => by
    obtain ⟨c, h1, h2⟩ := hV.all g
    rwa [h2 (inn g hg) hg] at h1
  have onc : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hf => by
    obtain ⟨j, hj, rfl⟩ := back q hq hf
    exact onCol_of h5 hc (inn j hj)
  obtain ⟨c, hcS, -⟩ := hV.all l
  have hwl : Wide (((x l).1, (x l).2 - v), c).1.1 0 := hl.2
  have pick : ∀ j : ℝ, j = 1 ∨ j = 2 ∨ j = 3 → ∃ f, f ≠ l ∧ |(x f).1| = j := fun j hj => by
    obtain ⟨f, -, hf⟩ := (geo ho hn col hle).ex 1 (.inl rfl) j hj
    exact ⟨f.1, f.2, by rw [col_dist ho hn col hle hc (inn f.1 f.2) f.2]; exact hf⟩
  have rowx : ∀ g, g ≠ l → (x g).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := hr
  have rk1 : ∀ c, c ∈ palette col → (1 : ℝ) ≤ (rk (palette col) c : ℕ) := fun c hc => by exact_mod_cast rk_pos hc
  rintro ⟨-, Ξ', ⟨-, hg, hR⟩ | ⟨h1, h2⟩⟩
  · -- a service
    have e1 : h₀ - v = Ξ' := by
      have := reach_mid ho hV.pal onc (hR 0 hb _ hcS hwl) (by show (x l).1 = 0; rw [hx])
      rw [← this]; show _ = (x l).2 - v; rw [hx]
    obtain ⟨g, hgl, -⟩ := pick 1 (.inl rfl)
    have k1 := rk1 _ (mem_palette col g)
    have hxg := rowx g hgl
    rcases hg _ (mem g hgl) (foll_of (inn g hgl)) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
    · have h : (x g).2 - v = Ξ' := h
      linarith [hh.1]
    · have h : (x g).2 - v = Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
      linarith [hh.2]
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      have hjl : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, by rw [hj] at hw'; exact hw'⟩) hl
      refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn g hgl)) (foll_of (inn g hgl)) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ').2.2 ?_
      have h : l'.1 = sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g)) := h
      rw [← h, hj, hjl]; show (x l).1 = 0; rw [hx]
  · -- a final phase
    have offg : ∀ g, g ≠ l → off (palette col) Ξ' (((x g).1, (x g).2 - v), col g) = Ξ - v - Ξ' := fun g hg => by
      show (x g).2 - v - (Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2)) = _
      rw [rowx g hg]; ring
    have e0 : Ξ - v - Ξ' = 0 := by
      by_contra hne
      obtain ⟨f, hf, f1⟩ := pick 1 (.inl rfl)
      obtain ⟨g, hg, g1⟩ := pick 3 (.inr (.inr rfl))
      have o1 := offg f hf
      have o2 := offg g hg
      obtain ⟨a1, ⟨b, l', -, -, -, hbb, hcl, -⟩, -⟩ := (h1 _ (mem g hg) (foll_of (inn g hg))).2 (by rw [o2]; exact hne)
      obtain rfl := (base_odd ho).1 hbb
      have := hcl _ (mem f hf) (foll_of (inn f hf)) (a1 _ (mem f hf) (foll_of (inn f hf)) (by rw [o1]; exact hne))
      have : |(x g).1 - 0| ≤ |(x f).1 - 0| := this
      rw [sub_zero, sub_zero, f1, g1] at this
      norm_num at this
    have hcK := rk1 c (hV.pal _ hcS)
    rcases h2 0 hb _ hcS hwl with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hf, -, ⟨-, -, h⟩, -⟩ | ⟨-, h | ⟨h, -⟩⟩
    · have h : (x l).2 - v = Ξ' - ((rk (palette col) c : ℕ) + 1 / 2) := h
      have xh : (x l).2 = h₀ := by rw [hx]
      linarith [hh.1]
    · have h : (x l).2 - v = Ξ' := congrArg Prod.snd h
      have xh : (x l).2 = h₀ := by rw [hx]
      linarith [hh.2]
    · obtain ⟨j, hj, rfl⟩ := back q hq hf
      rw [offg j hj, e0] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl _ h
    · have := reach_mid ho hV.pal onc h (by show (x l).1 = 0; rw [hx])
      have this : (x l).2 - v = Ξ' := this
      have xh : (x l).2 = h₀ := by rw [hx]
      linarith [hh.2]
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hV.pal _ hcS)
      have hj : col j = c := hj
      by_cases hjl : j = l
      · obtain ⟨j', h3, h4⟩ := htw l
        exact h _ (mem j' h3) (foll_of (inn j' h3)) (by show col j' = c; rw [h4, ← hjl]; exact hj)
      · exact h _ (mem j hjl) (foll_of (inn j hjl)) hj

/-- **Then the leader breaks sideways at its height**, by the literal rule, to `1/2` on the side `σ`. -/
theorem breaks_mid (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hx : x l = (0, h)) (hh : Ξ - 1 / 3 < h ∧ h < Ξ) (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f)
    (hQ : Sight (lower (x l).2 x) col l Q) : GridStep σ n (palette col) Q (x l).1 (σ / 2, 0) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hv := view_pts hQ
  have x0 : (x l).1 = 0 := by rw [hx]
  have xh : (x l).2 = h := by rw [hx]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  obtain ⟨g, hgl, -⟩ := htw l
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun h => h 0 hb hl.2, 0, hb, hl.2, .inr ⟨?_, ?_⟩⟩⟩⟩
  · rintro ⟨H, h⟩; exact m1 ⟨_, (homeAt_iff hv).1 h⟩
  · rintro ⟨H, h⟩; exact m2 ⟨_, (waitAt_iff hv).1 h⟩
  · rintro ⟨c, hcK, hS⟩
    exact not_sound_mid ho hn hle hc hl htw hx hh hr (view_insert hQ hcK) hS
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => Inner n (x j).1) (fun j => (x j).2)
      ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, inn g hgl⟩⟩
    have hj := (Finset.mem_filter.1 hj).2
    have hjl : j ≠ l := fun h => hj 0 hb (h ▸ hl.2)
    have low : (x j).2 ≤ Ξ - 3 / 2 := by rw [hr j hjl]; exact row_le (rk_pos (mem_palette col j))
    refine ⟨(x j).2 - (x l).2, ⟨⟨_, tidy_mem ho hQ hj hjl, foll_of hj, rfl⟩, fun q hq hq' => ?_⟩, ?_⟩
    · obtain ⟨h1, h3⟩ := tidy_inner h5 hq hq'
      obtain ⟨k, -, rfl⟩ := (hQ q).1 h1
      have := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
      show _ ≤ (x k).2 - (x l).2
      linarith
    · have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
      unfold BreakAt
      rw [offs_mid, x0, abs_zero, xh]
      refine .inr ⟨by norm_num, .inr ⟨by linarith [hh.1], .inl ⟨⟨by norm_num, by linarith [hh.1]⟩, ?_⟩⟩⟩
      unfold outward
      rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]

/-! ## A false last signal -/

/-- The colours with the leader's colour replaced by that of `a`. -/
def swap (col : Fin n → Fin m) (l a : Fin n) : Fin n → Fin m := Function.update col l (col a)

theorem swap_of (h : f ≠ l) : swap col l a f = col f := Function.update_of_ne h ..

theorem swap_self : swap col l a l = col a := Function.update_self ..

theorem swap_palette (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : palette (swap col l a) = palette col := by
  ext c
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    by_cases hj : j = l
    · rw [hj, swap_self]; exact mem_palette col a
    · rw [swap_of hj]; exact mem_palette col j
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    by_cases hj : j = l
    · obtain ⟨j', h1, h2⟩ := htw l
      rw [hj, ← h2, ← swap_of (col := col) (a := a) h1]; exact mem_palette _ j'
    · rw [← swap_of (col := col) (a := a) hj]; exact mem_palette _ j

theorem swap_row (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : f ≠ l) : rowOf (swap col l a) Ξ f = rowOf col Ξ f := by
  unfold rowOf; rw [swap_palette htw, swap_of h]

/-- **A false last signal**: the leader is on `(0, Ξ)`, all followers but `a` are on their rows, and `a` is `1/4` below its row and a
nearest follower of its colour; the leader may have another colour. -/
structure False4 (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (l a : Fin n) : Prop where
  ne : a ≠ l
  lead : x l = (0, Ξ)
  low : (x a).2 = rowOf col Ξ a - 1 / 4
  rows : ∀ f, f ≠ l → f ≠ a → (x f).2 = rowOf col Ξ f
  near : ∀ g, g ≠ l → col g = col a → |(x a).1| ≤ |(x g).1|

/-- With the leader's colour replaced by that of `a` the places are in order. -/
theorem False4.order (hS : False4 col x Ξ l a) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : InOrder (swap col l a) x x Ξ := by
  refine order_rest ho hn hc hl hS.lead ⟨a, hS.ne, by rw [swap_self, swap_of hS.ne]⟩ fun f hf => ?_
  rw [swap_row htw hf, swap_of hf, swap_self]
  by_cases hfa : f = a
  · subst hfa
    exact .inr ⟨hS.low, rfl, fun g hg hcg => hS.near g hg (by rwa [swap_of hg] at hcg)⟩
  · exact .inl (hS.rows f hf hfa)

theorem False4.team (hS : False4 col x Ξ l a) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hcol : col a ≠ col l)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) : Team x (swap col l a) e := by
  obtain ⟨f, g, hf, hg, hfg, ef, eg⟩ := h3
  have : ∀ i, ∃ j, j ≠ i ∧ swap col l a j = swap col l a i := by
    intro i
    by_cases hi : i = l
    · subst hi; exact ⟨a, hS.ne, by rw [swap_self, swap_of hS.ne]⟩
    by_cases hci : col i = col l
    · by_cases hif : i = f
      · exact ⟨g, fun h => hfg (hif.symm.trans h.symm), by rw [swap_of hg, swap_of hi, eg, hci]⟩
      · exact ⟨f, Ne.symm hif, by rw [swap_of hf, swap_of hi, ef, hci]⟩
    · obtain ⟨j, h1, h2⟩ := htw i
      have hj : j ≠ l := by rintro rfl; exact hci h2.symm
      exact ⟨j, h1, by rw [swap_of hj, swap_of hi, h2]⟩
  exact team_near hn ho hc ⟨a, f, by rw [swap_of hS.ne, swap_of hf, ef]; exact hcol⟩ this hl (by rw [hS.lead]; unfold Near; norm_num)

/-- **The leader takes it for a last signal**: it does not know its own colour, and the literal rule sends it to the row of `a`. -/
theorem False4.leader (hS : False4 col x Ξ l a) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hcol : col a ≠ col l)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 s) : s = (0, rowOf col Ξ a - Ξ) := by
  have hT := Six.Service.team_shift (hS.team ho hn hc hl htw hcol h3) (x l).2
  have hO := Six.Service.inOrder_shift (x l).2 (hS.order ho hn hc hl htw)
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hQ' : Sight (lower (x l).2 x) (swap col l a) l Q := fun q => (hQ q).trans
    ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, by rw [h, swap_of hj]⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, by rw [h, swap_of hj]⟩⟩
  rw [← swap_palette (a := a) htw] at hs
  have hs' := (Six.Service.look_same hT hO hQ' h0).1 ((look_six (σ := σ) hT hO hQ' h0).1 hs)
  have hfin : Finish (swap col l a) (lower (x l).2 x) (lower (x l).2 x) (Ξ - (x l).2) := by
    refine finish_shift (x l).2 (finish_rest ho hn hc hl hS.lead fun f hf => ?_)
    rw [swap_row htw hf, swap_of hf, swap_self]
    by_cases hfa : f = a
    · subst hfa
      exact .inr ⟨hS.low, rfl, fun g hg hcg => hS.near g hg (by rwa [swap_of hg] at hcg)⟩
    · exact .inl (hS.rows f hf hfa)
  have ra : rowOf (swap col l a) (Ξ - (x l).2) a = rowOf col Ξ a - (x l).2 := by rw [swap_row htw hS.ne, rowOf_shift]
  have hg : gap (swap col l a) (lower (x l).2 x) (Ξ - (x l).2) a = -(1 / 4) := by
    unfold gap; rw [ra]; show (x a).2 - (x l).2 - _ = _; rw [hS.low]; ring
  have x0 : (x l).1 = 0 := by rw [hS.lead]
  rcases hs' with ⟨hi, -⟩ | ⟨-, b, hb, hw, hs'⟩
  · exact absurd hl.2 (hi 0 hl.1)
  obtain rfl := (base_odd ho).1 hb
  have := Six.Service.finish_called (f := a) hT hfin hQ' h0 hl x0 ⟨foll_of ((inner_ne ho hn hc hl).2 hS.ne), by rw [swap_self, swap_of hS.ne],
    fun g hg hcg => by
      have hgl : g ≠ l := fun h => hg 0 hb (by rw [h]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num)
      rw [sub_zero, sub_zero]
      exact hS.near g hgl (by rwa [swap_of hgl, swap_self] at hcg)⟩ (by rw [hg, abs_neg, abs_of_pos (by norm_num)])
    (.inl ⟨by rw [hg]; norm_num, own_zero _⟩) hs'
  rw [this]
  have : rowOf (swap col l a) (Ξ - (x l).2) l = rowOf (swap col l a) (Ξ - (x l).2) a := by
    unfold rowOf; rw [swap_self, swap_of hS.ne]
  rw [this, ra, hS.lead]

/-- **The follower `a` goes back to its row**: the leader has not its colour, so nobody waits for its signal, and the literal rule
gives the row. -/
theorem False4.back (hS : False4 col x Ξ l a) (ho : Odd n) (hn : 7 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hcol : col a ≠ col l)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l) (hQ : Sight (lower (x a).2 x) col a Q) :
    GridStep σ n (palette col) Q (x a).1 ((x a).1, rowOf col Ξ a - (x a).2) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have x0 : (x l).1 = 0 := by rw [hS.lead]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have ne_l : ∀ {j}, Foll n (x j).1 → j ≠ l := fun {j} hf e' => hf 0 hb (by rw [e', x0]; unfold Near; norm_num)
  have isl : ∀ {j b}, Base n b → Near (x j).1 b → b = 0 ∧ j = l := fun {j b} hb' hj => by
    obtain rfl := (base_odd ho).1 hb'
    exact ⟨rfl, lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hj⟩) hl⟩
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  have h0 : (lower (x a).2 x a).2 = 0 := sub_self _
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  have mem : ∀ q, q ∈ insert (((x a).1, (0 : ℝ)), col a) Q ↔ ∃ j, q = (lower (x a).2 x j, col j) := hQ.all h0
  have offo : ∀ Ξ' j, j ≠ l → j ≠ a → off (palette col) Ξ' (lower (x a).2 x j, col j) = Ξ - (x a).2 - Ξ' := fun Ξ' j hj hja => by
    show (x j).2 - (x a).2 - (Ξ' - ((rk (palette col) (col j) : ℕ) + 1 / 2)) = _
    have : (x j).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := hS.rows j hj hja
    rw [this]; ring
  have offa : ∀ Ξ', off (palette col) Ξ' (lower (x a).2 x a, col a) = Ξ - (x a).2 - Ξ' - 1 / 4 := fun Ξ' => by
    show (x a).2 - (x a).2 - (Ξ' - ((rk (palette col) (col a) : ℕ) + 1 / 2)) = _
    have : (x a).2 = Ξ - ((rk (palette col) (col a) : ℕ) + 1 / 2) - 1 / 4 := hS.low
    linarith
  set I := insert (((x a).1, (0 : ℝ)), col a) Q with hI
  have ma : (lower (x a).2 x a, col a) ∈ I := (mem _).2 ⟨a, rfl⟩
  have calla : Calls n (palette col) I (Ξ - (x a).2) (lower (x a).2 x a, col a) 0 := by
    refine ⟨hb, fun q hq hf hcq => ?_, .inl ⟨by rw [offa]; linarith, own_zero _⟩⟩
    obtain ⟨j, rfl⟩ := (mem q).1 hq
    rw [sub_zero, sub_zero]
    exact hS.near j (ne_l hf) hcq
  -- who is off its row under `Ξ` is `a`
  have only : ∀ j, j ≠ l → off (palette col) (Ξ - (x a).2) (lower (x a).2 x j, col j) ≠ 0 → j = a := fun j hj h => by
    by_contra hja
    exact h (by rw [offo _ j hj hja, sub_self])
  obtain ⟨g, -, hg, -, -, eg, -⟩ := id h3
  have hga : g ≠ a := by rintro rfl; exact hcol eg
  have pat : OnePattern n (palette col) I (Ξ - (x a).2) := by
    refine ⟨⟨⟨_, (mem _).2 ⟨g, rfl⟩, foll_of (inn g hg), ?_⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hC hC' => ?_⟩,
      fun q hq q' hq' hf hf' h h' => ?_⟩
    · have := offo (Ξ - (x a).2) g hg hga
      rw [sub_self] at this
      exact sub_eq_zero.1 this
    · obtain ⟨j, rfl⟩ := (mem q).1 hq
      by_cases hja : j = a
      · subst hja
        refine ⟨?_, fun _ => ⟨0, calla⟩⟩
        rw [offa, sub_self, zero_sub, abs_neg, abs_of_pos (by norm_num)]
      · have := offo (Ξ - (x a).2) j (ne_l hf) hja
        rw [sub_self] at this
        exact ⟨by rw [this, abs_zero]; norm_num, fun h => absurd this h⟩
    · obtain ⟨j, rfl⟩ := (mem q).1 hq
      obtain ⟨j', rfl⟩ := (mem q').1 hq'
      have h1 := only j (ne_l hf) (by rcases hC.2.2 with h | h; exacts [h.1.ne, h.1.ne'])
      have h2 := only j' (ne_l hf') (by rcases hC'.2.2 with h | h; exacts [h.1.ne, h.1.ne'])
      rw [h1, h2]
    · obtain ⟨j, rfl⟩ := (mem q).1 hq
      obtain ⟨j', rfl⟩ := (mem q').1 hq'
      rw [only j (ne_l hf) h, only j' (ne_l hf') h']
  have nolegit : ¬ Legit n (palette col) I (Ξ - (x a).2) := fun h =>
    hcol (h _ ma (foll_of (inn a hS.ne)) 0 calla _ ((mem _).2 ⟨l, rfl⟩) (by show Near (x l).1 0; rw [x0]; unfold Near; norm_num)).symm
  have uniq : ∀ Ξ', OnePattern n (palette col) I Ξ' → Ξ' = Ξ - (x a).2 := fun Ξ' hP => by
    obtain ⟨⟨⟨q, hq, hf, hq0⟩, hall, -⟩, -⟩ := hP
    have le0 : Ξ - (x a).2 - Ξ' ≤ 0 := by
      by_contra hne
      have o := offo Ξ' g hg hga
      obtain ⟨b, hC⟩ := (hall _ ((mem _).2 ⟨g, rfl⟩) (foll_of (inn g hg))).2 (by rw [o]; exact (not_le.1 hne).ne')
      rcases hC.2.2 with ⟨h, -⟩ | ⟨-, h⟩
      · rw [o] at h; exact hne h.le
      · obtain rfl := (base_odd ho).1 hC.1
        exact h (own_zero _)
    obtain ⟨j, rfl⟩ := (mem q).1 hq
    have hq0 : off (palette col) Ξ' (lower (x a).2 x j, col j) = 0 := sub_eq_zero.2 hq0
    by_cases hja : j = a
    · subst hja; rw [offa] at hq0; linarith
    · rw [offo Ξ' j (ne_l hf) hja] at hq0; linarith
  have hR : Reading n (palette col) I (Ξ - (x a).2) :=
    ⟨pat, .inr fun Ξ' h => by rw [uniq Ξ' h]; exact nolegit, fun Ξ' h _ => (uniq Ξ' h).le⟩
  have hK := mem_palette col a
  have hrow : row (Ξ - (x a).2) (rk (palette col) (col a)) = rowOf col Ξ a - (x a).2 := by unfold rowOf row; ring
  refine .inr ⟨?_, .inr ⟨?_, .inl ⟨inn a hS.ne, .inl ⟨⟨col a, hK, fun _ => col a, fun _ => hK, ?_⟩, .inr ⟨?_, .inr ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · rintro ⟨H, h⟩; exact m1 ⟨_, (homeAt_iff hv).1 h⟩
  · rintro ⟨H, h⟩; exact m2 ⟨_, (waitAt_iff hv).1 h⟩
  · -- the gate
    have h1 := Six.Service.inOrder_sound (Six.Service.team_shift (hS.team ho h5 hc hl htw hcol h3) (x a).2)
      (Six.Service.inOrder_shift (x a).2 (hS.order ho h5 hc hl htw))
    rw [swap_palette htw] at h1
    convert h1 using 1
    ext q
    have one : ∀ j, ((lower (x a).2 x j, if Inner n (lower (x a).2 x j).1 then col j else col a) : (ℝ × ℝ) × Fin m) =
        (lower (x a).2 x j, swap col l a j) := fun j => by
      refine Prod.ext rfl ?_
      show (if Inner n (x j).1 then col j else col a) = swap col l a j
      by_cases hj : j = l
      · rw [hj, swap_self]; exact ite_eq_right fun h => h 0 hb hl.2
      · rw [swap_of hj]; exact ite_eq_left (inn j hj)
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, rfl⟩ := (mem p).1 hp
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, (one j).symm⟩
    · intro hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_image.2 ⟨_, (mem _).2 ⟨j, rfl⟩, one j⟩
  all_goals try rw [hT]
  · -- no signal: the leader is on the middle column
    rintro ⟨t', b, hb', q, hq, hN, Ξ', k, ⟨h1, k1, k2, -⟩, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, rfl⟩ := isl hb' hN
    refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn a hS.ne)) (foll_of (inn a hS.ne)) k1 k2 Ξ').2.2 ?_
    have h1 : lower (x a).2 x j = sig n (palette col).card 0 Ξ' (x a).1 k := h1
    rw [← h1]; exact x0
  · rintro ⟨b, hb', q, hq, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this] at hne; exact hne x0
  · refine .inl ⟨⟨col a, hK, _, hR⟩, col a, hK, _, hR, .inr ⟨fun h => h.1 ho, .inr ⟨?_, by rw [hrow]⟩⟩⟩
    rintro ⟨⟨b, hb', -, q, hq, h1, h2, -⟩, -⟩
    obtain ⟨j, rfl⟩ := (mem q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have h1 : (x j).1 = 0 := h1
    obtain ⟨-, rfl⟩ := isl (j := j) hb (by rw [h1]; unfold Near; norm_num)
    exact hcol h2.symm

/-! ## The height fails -/

/-- **One event while no break is complete**, before it and after it; a state is the places and the targets. -/
def Unbroken (col : Fin n → Fin m) (q : ℝ) (p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop :=
  Evt col q p.1 p.2 p'.1 p'.2 ∧ (¬ ∃ h, WaitX p.1 h) ∧ ¬ ∃ h, WaitX p'.1 h

/-- A look whose robot goes the part `β` of its way; the target is given. -/
theorem look_evt {y₁ : Fin n → ℝ × ℝ} {z : ℝ × ℝ} (hy : y i = x i) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hy' : y₁ = Function.update y i z)
    (hT : SevenOver.Toward q (x i) z s) : Evt col q x y x y₁ := by
  subst hy'
  exact .inr (.inr ⟨i, rfl, hy, fun j hj => Function.update_of_ne hj .., Q, σ, s, hQ, hs, by rw [Function.update_self]; exact hT⟩)

theorem move_evt {x₁ : Fin n → ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hx : x₁ = Function.update x i (partWay (x i) (y i) β)) :
    Evt col q x y x₁ y := by
  subst hx
  exact .inr (.inl ⟨i, β, b0, b1, Function.update_self .., fun j hj => Function.update_of_ne hj .., rfl⟩)

/-- **The height with a loss of `1/4` fails.**  All followers are on their rows under `Ξ` and rest, but `a`, a nearest follower of its
colour, still has an old target `1/4` below its row; the leader rests on `(0, Ξ)`, has another colour than `a`, and two followers have
its colour.  `f` is any follower and `k` any later rank than its own.  Then eight literal events, with no complete break, give `f` the
row of rank `k` for its target.  All followers are on their rows again when this happens.  `hot`: some other follower has not the rank `k`;
`hq`: the least move is at most the depth of the signal point below `Ξ`. -/
theorem loss_fails (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hx : x l = (0, Ξ)) (hr : ∀ g, g ≠ l → (x g).2 = rowOf col Ξ g)
    (hal : a ≠ l) (hcol : col a ≠ col l) (hnear : ∀ g, g ≠ l → col g = col a → |(x a).1| ≤ |(x g).1|)
    (h3 : ∃ f g, f ≠ l ∧ g ≠ l ∧ f ≠ g ∧ col f = col l ∧ col g = col l)
    (hya : y a = ((x a).1, rowOf col Ξ a - 1 / 4)) (hy : ∀ g, g ≠ a → y g = x g)
    (hf : f ≠ l) {k : ℕ} (hk : rk (palette col) (col f) < k ∧ k ≤ (palette col).card)
    (hot : ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ k)
    (hq : 0 ≤ q ∧ q ≤ Ξ - (sig n (palette col).card 0 Ξ (x f).1 k).2) :
    ∃ x' y', Relation.ReflTransGen (Unbroken col q) (x, y) (x', y') ∧ x' l = sig n (palette col).card 0 Ξ (x f).1 k ∧
      (∀ g, g ≠ l → x' g = x g) ∧ y' f = ((x f).1, row Ξ k) ∧ ∀ Z, Ξ - 1 / 10 ≤ Z → (y' f).2 < rowOf col Z f - 1 / 4 := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have k1 : 1 ≤ k := (rk_pos (mem_palette col f)).trans hk.1.le
  obtain ⟨c1, c2, c3⟩ := SevenRow.sig_circle ho (onCol_of h5 hc (inn f hf)) (foll_of (inn f hf)) k1 hk.2 Ξ
  set p := sig n (palette col).card 0 Ξ (x f).1 k with hp
  have p1 : |p.1| < 1 / 3 := abs_lt_of_sq_lt_sq (by nlinarith [mul_pos (sub_pos.2 c2) (sub_pos.2 c2)]) (by norm_num)
  have p2 : Ξ - 1 / 3 < p.2 := by nlinarith [sq_pos_of_ne_zero c3]
  have pa : 0 < |p.1| := abs_pos.2 c3
  -- the side
  obtain ⟨σ₀, hσ, hσp⟩ : ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧ σ₀ * |p.1| = p.1 := by
    rcases le_total 0 p.1 with h | h
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have xl0 : (x l).1 = 0 := by rw [hx]
  -- the states
  let x₁ := Function.update x a ((x a).1, rowOf col Ξ a - 1 / 4)
  let y₁ := Function.update y l (0, p.2)
  let y₂ := Function.update y₁ a (x a)
  let x₃ := Function.update x l (0, p.2)
  let y₃ := Function.update y₂ l (σ₀ / 2, p.2)
  let x₄ := Function.update x₃ l p
  let y₄ := Function.update y₃ f ((x f).1, row Ξ k)
  have x1a : x₁ a = ((x a).1, rowOf col Ξ a - 1 / 4) := Function.update_self ..
  have x1 : ∀ g, g ≠ a → x₁ g = x g := fun g h => Function.update_of_ne h ..
  have x3l : x₃ l = (0, p.2) := Function.update_self ..
  have x3 : ∀ g, g ≠ l → x₃ g = x g := fun g h => Function.update_of_ne h ..
  have x4l : x₄ l = p := Function.update_self ..
  have x4 : ∀ g, g ≠ l → x₄ g = x g := fun g h => (Function.update_of_ne h ..).trans (x3 g h)
  have hc1 : Cells x₁ e := cells_move h5 hc (.inl rfl)
  have hl1 : Leads x₁ 0 l := ⟨hb, by rw [x1 l hal.symm]; exact hl.2⟩
  have hc3 : Cells x₃ e := cells_move h5 hc (.inr ⟨hl, by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num⟩)
  have hl3 : Leads x₃ 0 l := ⟨hb, by rw [x3l]; unfold Wide; rw [ite_eq_left rfl]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num⟩
  have hc4 : Cells x₄ e := cells_move h5 hc3 (.inr ⟨hl3, by linarith⟩)
  have hl4 : Leads x₄ 0 l := ⟨hb, by rw [x4l]; unfold Wide; rw [ite_eq_left rfl]; linarith⟩
  have hS : False4 col x₁ Ξ l a := ⟨hal, by rw [x1 l hal.symm]; exact hx, by rw [x1a], fun g h h' => by rw [x1 g h']; exact hr g h,
    fun g h h' => by
      have e1 : (x₁ a).1 = (x a).1 := by rw [x1a]
      have e2 : (x₁ g).1 = (x g).1 := by
        by_cases hga : g = a
        · rw [hga, x1a]
        · rw [x1 g hga]
      rw [e1, e2]; exact hnear g h h'⟩
  -- no complete break
  have w0 := (mid_rules ho h5 hc hl xl0).2
  have w1 := (mid_rules ho h5 hc1 hl1 (by rw [x1 l hal.symm]; exact xl0)).2
  have w3 := (mid_rules ho h5 hc3 hl3 (by rw [x3l])).2
  have w4 : ¬ ∃ h, WaitX x₄ h := by
    rintro ⟨h, hw, -⟩
    have := (hw 0 l hl4).1
    rw [offs_mid, x4l] at this
    linarith
  have hra : rowOf col Ξ a ≤ Ξ - 3 / 2 := row_le (rk_pos (mem_palette col a))
  have hal' : l ≠ a := hal.symm
  have xa : x a = ((x a).1, rowOf col Ξ a) := Prod.ext rfl (hr a hal)
  -- 1. the old move ends
  have E1 : Evt col q x y x₁ y := move_evt zero_le_one le_rfl (i := a) (by
    show Function.update x a _ = _
    congr 1; rw [hya]; unfold partWay; exact Prod.ext (by simp) (by simp))
  -- 2. the leader looks and goes down
  have E2 : Evt col q x₁ y x₁ y₁ := by
    obtain ⟨Q, hQ⟩ := sight_ex x₁ col l (x₁ l).2
    obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of h5 hc1 hQ)
    have es := hS.leader ho h5 hc1 hl1 htw hcol h3 hQ hs
    have e1 : x₁ l = (0, Ξ) := by rw [x1 l hal', hx]
    have hD : 0 < Ξ - rowOf col Ξ a := by linarith
    refine look_evt (i := l) (z := (0, p.2)) (by rw [hy l hal', x1 l hal']) hQ hs rfl ⟨(Ξ - p.2) / (Ξ - rowOf col Ξ a), ?_, ?_, ?_, .inr ?_⟩
    · exact div_nonneg (by linarith) hD.le
    · rw [div_le_one hD]; linarith
    · rw [es, e1]; unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      have : (Ξ - p.2) / (Ξ - rowOf col Ξ a) * (Ξ - rowOf col Ξ a) = Ξ - p.2 := div_mul_cancel₀ _ hD.ne'
      linear_combination this
    · rw [e1]; unfold Six.Service.sqDist; simp only
      nlinarith [hq.1, hq.2]
  -- 3. `a` looks and goes back to its row
  have E3 : Evt col q x₁ y₁ x₁ y₂ := by
    obtain ⟨Q, hQ⟩ := sight_ex x₁ col a (x₁ a).2
    refine look_evt (σ := 1) (i := a) (z := x a) ?_ hQ (hS.back ho hn hc1 hl1 htw hcol h3 hQ) rfl ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
    · show Function.update y l _ a = _
      rw [Function.update_of_ne hal, hya, x1a]
    · rw [x1a]; unfold partWay
      exact Prod.ext (by simp) (by simp only; rw [hr a hal]; ring)
  -- 4. it moves
  have E4 : Evt col q x₁ y₂ x y₂ := move_evt zero_le_one le_rfl (i := a) (by
    have e1 : y₂ a = x a := Function.update_self ..
    rw [e1]
    funext j
    by_cases hj : j = a
    · subst hj; rw [Function.update_self]; unfold partWay; exact Prod.ext (by simp) (by simp)
    · rw [Function.update_of_ne hj, x1 j hj])
  have y2l : y₂ l = (0, p.2) := (Function.update_of_ne hal' ..).trans (Function.update_self ..)
  -- 5. the leader moves
  have E5 : Evt col q x y₂ x₃ y₂ := move_evt zero_le_one le_rfl (i := l) (by
    show Function.update x l _ = _
    congr 1; rw [y2l]; unfold partWay; exact Prod.ext (by simp) (by simp))
  -- 6. it looks and breaks sideways
  have hr3 : ∀ g, g ≠ l → (x₃ g).2 = rowOf col Ξ g := fun g h => by rw [x3 g h]; exact hr g h
  have E6 : Evt col q x₃ y₂ x₃ y₃ := by
    obtain ⟨Q, hQ⟩ := sight_ex x₃ col l (x₃ l).2
    refine look_evt (σ := σ₀) (i := l) (z := (σ₀ / 2, p.2)) (by rw [y2l, x3l]) hQ
      (breaks_mid ho hn hle hc3 hl3 htw x3l ⟨p2, c2⟩ hr3 hQ) rfl ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
    rw [x3l]; unfold partWay; exact Prod.ext (by simp) (by simp)
  have y3l : y₃ l = (σ₀ / 2, p.2) := Function.update_self ..
  -- 7. it passes the signal point
  have E7 : Evt col q x₃ y₃ x₄ y₃ := move_evt (β := 2 * |p.1|) (by linarith) (by linarith) (i := l) (by
    show Function.update x₃ l _ = _
    congr 1; rw [y3l, x3l]; unfold partWay
    refine Prod.ext ?_ (by simp)
    simp only
    linear_combination -hσp)
  -- 8. `f` looks
  have y3f : y₃ f = x₄ f := by
    rw [x4 f hf]
    show Function.update y₂ l _ f = _
    rw [Function.update_of_ne hf]
    by_cases hfa : f = a
    · rw [hfa]; exact Function.update_self ..
    · show Function.update y₁ a _ f = _
      rw [Function.update_of_ne hfa]
      show Function.update y l _ f = _
      rw [Function.update_of_ne hf]; exact hy f hfa
  have kr : (rk (palette col) (col f) : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
  have rf : (x f).2 = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := hr f hf
  have r0 : (0 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := Nat.cast_nonneg _
  have rwk : row Ξ k = Ξ - ((k : ℝ) + 1 / 2) := rfl
  have E8 : Evt col q x₄ y₃ x₄ y₄ := by
    obtain ⟨Q, hQ⟩ := sight_ex x₄ col f (x₄ f).2
    have e1 := x4 f hf
    refine look_evt (σ := 1) (i := f) (z := ((x f).1, row Ξ k)) y3f hQ (obeys_any (Ξ := Ξ) (k := k) ho h5 hc4 hl4 hf ⟨k1, hk.2⟩ ?_ ?_
      (fun g h _ => .inl (by rw [x4 g h]; exact hr g h)) hot hQ) rfl ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
    · rw [x4l, e1]
    · rw [e1, rf, rwk]; constructor <;> linarith
    · rw [e1]; unfold partWay; exact Prod.ext (by simp) (by simp)
  refine ⟨x₄, y₄, ?_, x4l, x4, Function.update_self .., fun Z hZ => ?_⟩
  · have R : ∀ {p₁ p₂ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)}, Unbroken col q p₁ p₂ → Relation.ReflTransGen (Unbroken col q) p₁ p₂ :=
      .single
    exact (((((((R (p₂ := (x₁, y)) ⟨E1, w0, w1⟩).tail (c := (x₁, y₁)) ⟨E2, w1, w1⟩).tail (c := (x₁, y₂)) ⟨E3, w1, w1⟩).tail
      (c := (x, y₂)) ⟨E4, w1, w0⟩).tail (c := (x₃, y₂)) ⟨E5, w0, w3⟩).tail (c := (x₃, y₃)) ⟨E6, w3, w3⟩).tail (c := (x₄, y₃))
      ⟨E7, w3, w4⟩).tail ⟨E8, w4, w4⟩
  · have e1 : y₄ f = ((x f).1, row Ξ k) := Function.update_self ..
    show (y₄ f).2 < Z - ((rk (palette col) (col f) : ℕ) + 1 / 2) - 1 / 4
    rw [e1]; show row Ξ k < _; rw [rwk]; linarith

/-- **The state before is one of the invariant** of `SevenColumnHeight`, if `a` is next to the middle column. -/
theorem before_inv (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hx : x l = (0, Ξ))
    (hl : Leads x 0 l) (hr : ∀ g, g ≠ l → (x g).2 = rowOf col Ξ g) (hal : a ≠ l) (ha : |(x a).1| = 1)
    (hya : y a = ((x a).1, rowOf col Ξ a - 1 / 4)) (hy : ∀ g, g ≠ a → y g = x g) :
    (geo ho hn col hle).Inv Ξ Ξ (hts l x) (hts l y) (x l) (y l) := by
  set G := geo ho hn col hle
  have hX : ∀ f, hts l x f = G.ro Ξ f := fun f => hr f.1 f.2
  have hY : ∀ f : Team' l, f.1 ≠ a → hts l y f = G.ro Ξ f := fun f h => by
    show (y f.1).2 = _; rw [hy f.1 h]; exact hX f
  have hYa : ∀ f : Team' l, f.1 = a → hts l y f = G.ro Ξ f - 1 / 4 := fun f h => by
    show (y f.1).2 = _; rw [h, hya]
    show rowOf col Ξ a - 1 / 4 = rowOf col Ξ f.1 - 1 / 4; rw [h]
  have hyx : ∀ f, hts l y f ≤ hts l x f := fun f => by
    by_cases h : f.1 = a
    · rw [hYa f h, hX f]; linarith
    · rw [hY f h, hX f]
  obtain ⟨g, -, hg⟩ := G.ex 1 (.inl rfl) 3 (.inr (.inr rfl))
  have ray : G.Ray (x l) Ξ g (G.r g) 0 := ⟨by rw [hx]; simp, by rw [hx]; simp⟩
  rw [hy l hal.symm]
  refine ⟨⟨by linarith, le_rfl, hyx, fun f => ?_, fun f h2 => ?_, by rw [hx]; show Ξ ≤ _; linarith,
    by rw [hx]; show Ξ ≤ _; linarith⟩, .inr ⟨fun f _ => hX f, fun f _ => (hX f).le, .inl ⟨g, 0, 0, hg.ge, ⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩, ray, ray, .inl le_rfl, fun f _ => (hX f).le, fun f _ _ => .inl (hX f).le⟩⟩⟩
  · rw [hX f]; linarith [G.ro_le (Z := Ξ) f]
  · refine (hY f fun h => ?_).ge
    have := col_dist ho hn col hle hc ((inner_ne ho (by omega) hc hl).2 f.2) f.2
    have : |(x f.1).1| = |G.u f| := this
    rw [h, ha] at this
    rw [← this] at h2; norm_num at h2

end grid

/-! ### Seven robots -/

/-- The colours of the columns `-3, ..., 3`: ranks `1, 3, 2, 1, 2, 3, 1`. -/
def hue : Fin 7 → Fin 3 := ![0, 2, 1, 0, 1, 2, 0]

/-- The end of a service of seven robots under `0`. -/
def ended (j : Fin 7) : ℝ × ℝ := if j = 3 then (0, 0) else (((j : ℕ) : ℝ) - 3, rowOf hue 0 j)

/-- The targets: all rest, but the follower in column `1` has an old target `1/4` below its row. -/
def pending (j : Fin 7) : ℝ × ℝ := if j = 4 then (1, rowOf hue 0 4 - 1 / 4) else ended j

/-- **A loss of `2`** for the follower in column `3`: seven robots, three colours, the literal rules, no complete break.  The first
state has the invariant of `SevenColumnHeight`; at the end the right row is `-3/2` and the target `-7/2`. -/
theorem seven_loses {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 4) :
    ∃ (ho : Odd 7) (hle : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) = half 7) (x' y' : Fin 7 → ℝ × ℝ),
      (geo ho le_rfl hue hle).Inv 0 0 (hts 3 ended) (hts 3 pending) (ended 3) (pending 3) ∧
      Relation.ReflTransGen (Unbroken hue q) (ended, pending) (x', y') ∧ (∀ g, g ≠ 3 → x' g = ended g) ∧
      (ended 6).1 = 3 ∧ rowOf hue 0 6 = -(3 / 2) ∧ y' 6 = (3, -(7 / 2)) := by
  have ho : Odd 7 := by decide
  have h7 : half 7 = 3 := by unfold half; norm_num
  have hle : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) = half 7 := by rw [h7]; norm_num
  have e3 : ended 3 = (0, 0) := by unfold ended; rw [ite_eq_left rfl]
  have ej : ∀ j : Fin 7, j ≠ 3 → ended j = (((j : ℕ) : ℝ) - 3, rowOf hue 0 j) := fun j hj => by unfold ended; rw [ite_eq_right hj]
  have hw : Wide (ended 3).1 0 := by rw [e3]; unfold Wide; rw [ite_eq_left rfl]; norm_num
  have hc : Cells ended (Equiv.refl _) := fun j => by
    unfold FCol
    rw [h7]
    by_cases hj : j = 3
    · subst hj
      have e0 : (((Equiv.refl (Fin 7)) 3 : ℕ) : ℝ) - 3 = 0 := by norm_num
      exact .inl ⟨(base_odd ho).2 e0, by rw [e0]; exact hw⟩
    · refine .inr ⟨fun h => hj ?_, by rw [ej j hj]; rfl⟩
      have h := (base_odd ho).1 h
      have h : ((j : ℕ) : ℝ) = (3 : ℕ) := by push_cast; exact sub_eq_zero.1 h
      exact Fin.ext (by exact_mod_cast h)
  have hl : Leads ended 0 3 := ⟨(base_odd ho).2 rfl, hw⟩
  have pK : (palette hue).card = 3 := by decide
  have r6 : rk (palette hue) (hue 6) = 1 := by decide
  have r4 : rk (palette hue) (hue 4) = 2 := by decide
  have x4 : ended 4 = (1, rowOf hue 0 4) := by rw [ej 4 (by decide)]; exact Prod.ext (by show ((4 : ℕ) : ℝ) - 3 = 1; norm_num) rfl
  have x6 : (ended 6).1 = 3 := by rw [ej 6 (by decide)]; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  have hr : ∀ g, g ≠ 3 → (ended g).2 = rowOf hue 0 g := fun g hg => by rw [ej g hg]
  have pa : pending 4 = ((ended 4).1, rowOf hue 0 4 - 1 / 4) := by unfold pending; rw [ite_eq_left rfl, x4]
  have po : ∀ g, g ≠ 4 → pending g = ended g := fun g hg => by unfold pending; rw [ite_eq_right hg]
  have hsig : q ≤ 0 - (sig 7 (palette hue).card 0 0 (ended 6).1 3).2 := by
    rw [pK, x6]
    have e1 : ang 7 3 0 3 3 = Real.pi / 2 - Real.pi / 14 := by
      unfold ang; rw [sub_zero, abs_of_pos (by norm_num)]; push_cast; ring
    show q ≤ 0 - (0 - Real.sin (ang 7 3 0 3 3) / 3)
    rw [e1, Real.sin_pi_div_two_sub]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 14)
    have h2 := Real.pi_lt_d2
    have h3 := Real.pi_pos
    have h4 : (Real.pi / 14) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [hq.2]
  obtain ⟨x', y', a1, -, a3, a4, -⟩ := loss_fails (y := pending) (q := q) (a := 4) (f := 6) (k := 3) ho le_rfl hle hc hl (by decide) e3 hr
    (by decide) (by decide) (fun g hg hcg => by
      rw [x4, ej g hg]
      fin_cases g
      · exact absurd hcg (by decide)
      · exact absurd hcg (by decide)
      · show |(1 : ℝ)| ≤ |((2 : ℕ) : ℝ) - 3|; norm_num
      · exact absurd rfl hg
      · show |(1 : ℝ)| ≤ |((4 : ℕ) : ℝ) - 3|; norm_num
      · exact absurd hcg (by decide)
      · exact absurd hcg (by decide)) ⟨0, 6, by decide⟩ pa po (by decide) ⟨by rw [r6]; norm_num, by rw [pK]⟩
    ⟨4, by decide, by decide, by rw [r4]; norm_num⟩ ⟨hq.1, hsig⟩
  refine ⟨ho, hle, x', y', before_inv (a := 4) ho le_rfl hle hc e3 hl hr (by decide) (by rw [x4]; norm_num) pa po, a1, a3, x6, ?_, ?_⟩
  · unfold rowOf row; rw [r6]; norm_num
  · rw [a4, x6]; unfold row; norm_num

/-! ## Runs: the ordinary end of a service -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c Ξ : ℝ} {t t' : ℕ}

/-- **The service has ended under `Ξ`, with no old target**: the leader rests on `(0, Ξ)` and every follower rests on its row. -/
def EndedAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop :=
  (∀ l, Leads (placesAt r α c t) 0 l → placesAt r α c t l = (0, Ξ)) ∧
  (∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 = rowOf w.1.col Ξ f) ∧ aimsAt r α c t = placesAt r α c t

/-- **What holds at a time after the ordinary end**: no follower and no target of one is above `Ξ`; none is more than `1/4` below its
right row; those below their rows have the leader's colour and are the nearest ones of it. -/
structure Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop where
  high : ∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 ≤ Ξ ∧ (aimsAt r α c t f).2 ≤ Ξ
  low : ∀ f, Inner w.1.n (placesAt r α c t f).1 →
    rowOf w.1.col Ξ f - 1 / 4 ≤ (placesAt r α c t f).2 ∧ rowOf w.1.col Ξ f - 1 / 4 ≤ (aimsAt r α c t f).2
  below : ∀ f, Inner w.1.n (placesAt r α c t f).1 →
    ((placesAt r α c t f).2 < rowOf w.1.col Ξ f ∨ (aimsAt r α c t f).2 < rowOf w.1.col Ξ f) →
      ∃ l, Leads (placesAt r α c t) 0 l ∧ Caller w.1.col (placesAt r α c t) 0 l f

/-- **Once in order, always in order**, for odd `n`, with the same height and with no hypothesis about breaks or views. -/
theorem order_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (hN : ∀ l, Leads (placesAt r α c t) 0 l → Near (placesAt r α c t l).1 0)
    (hC : InOrder w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) (ht : t ≤ t') :
    InOrder w.1.col (placesAt r α c t') (aimsAt r α c t') Ξ ∧ Kept r α c Ξ t' := by
  have fr : ∀ u ≥ t, Framed α c (r.posAt u) (aimAt r u) := p2_frame δ hδ w r hr hn h2 α c t hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  obtain ⟨b, l, hl⟩ := Settle.lead_ex hn (hc t le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have key : ∀ u ≥ t, Team (placesAt r α c u) w.1.col e ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Ξ := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact ⟨team_near hn ho (hc t le_rfl) h2 w.2.2.2 hl (hN l hl), hC⟩
    | succ u hu ih => exact order_evt ih.1 ih.2 (unit_event hδ hr hn h2 (fr u hu)).2.1
  obtain ⟨hT, hO⟩ := key t' ht
  have hl' : Leads (placesAt r α c t') 0 l := same_lead hn (hc t le_rfl) (hc t' ht) hl
  have F := fun f (hf : Inner w.1.n (placesAt r α c t' f).1) => order_loss ho hT hO hl' (foll_of hf)
  exact ⟨hO, fun f hf => (F f hf).1, fun f hf => (F f hf).2.1, fun f hf h => ⟨l, hl', (F f hf).2.2 h⟩⟩

/-- **The ordinary end of a service**, for odd `n`: if at time `t` the service has ended under `Ξ` with no old target, then at all later
times the height `Ξ` holds with a loss of at most `1/4`; no follower gets a target above `Ξ`. -/
theorem ended_keeps (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (hE : EndedAt r α c Ξ t) (ht : t ≤ t') :
    Kept r α c Ξ t' ∧ Loss r α c Ξ Ξ (1 / 4) t' := by
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  obtain ⟨b, l, hl⟩ := Settle.lead_ex hn (hc t le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨h1, h3, h4⟩ := hE
  have hK := (order_run hδ hr ho hn h2 hFr (fun l' hl' => by rw [h1 l' hl']; unfold Near; norm_num) (by
    rw [h4]
    refine order_rest ho hn (hc t le_rfl) hl (h1 l hl) (w.2.2.2 l) fun f hf => .inl (h3 f ((inner_ne ho hn (hc t le_rfl) hl).2 hf))) ht).2
  exact ⟨hK, by linarith, le_rfl, fun f hf => ⟨(hK.high f hf).1, by linarith [(hK.high f hf).2]⟩, fun f hf _ => (hK.low f hf).2⟩


end SevenHeightLoss

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
