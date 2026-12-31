module

public import MobilityMatters.Survey.Separation.Async.SevenOddHeld
public import MobilityMatters.Survey.Separation.Async.SevenIdleLoss

@[expose] public section

/-!
# Odd teams: the leader serves again while a wrong call is pending, and a state `Held` with a crowd (our revised program, seventh revision)

Hub task 7442, after task 7426 (`SevenOddHeld.lean`: every odd team separates if `LooseEnds` holds).  This is about **OUR** seventh revision
(`RevisedSeven.lean`) of the program for [Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals and the final phase,
pp. 187-188), never about the printed program.  No survey row is booked here.  `LooseEnds` itself **stays open**.

## Result 1: the case that 7426 found by hand is an admitted run (`call_while_pending`)

Five robots in the columns `-2, ..., 2`, two colours (ranks `2, 1, 1, 1, 2`), every least move `δ ≤ 1/100` of the spacing, idle start in no frame:
a level row, the leader (robot `2`) at `3/5`.  With `τ = π/10`:

* The leader goes towards the middle.  It passes `2/5` (the first frame, so `Entry`); the robots `0, 1, 4` look there and get targets at
  `dip = (sin τ - sin 2τ)/3`, about `-0.093`, by rule W; robot `3` does not look.  The leader stops at `(cos 2τ/3, 0)`: the row is `Dropped`.
* It goes down to `(cos 2τ/3, -sin 2τ/3)`, the signal point of the column `1` for the rank `2` under the height `0`.  Robot `3` has the rank `1`; it
  obeys, and its move to `-5/2` pauses at `dip - 3/2`, its right row under `dip`.
* The view of the leader is not sound now, so it breaks sideways and stops at `(cos τ/3, -sin 2τ/3)`.  The others land on `dip`.  This point is
  the signal point of robot `3` for its right rank under `dip`, and the view is good again.
* The leader has a good *Look* and **serves again**: home, out to the next follower `f`, and `f` comes to its row.  All this time the wrong move
  is pending.  Then robot `3` falls on to `-5/2`, below its right row `dip - 3/2`, and all robots rest.

So "after a wrong call the leader does not serve again" is **false** for `n = 5`, also under all hypotheses of `LooseEnds`: the run has `Entry`, the
state `Held`, and no crowd in any `Dropped` row up to `Held`.  A proof of `LooseEnds` must follow this case.  The run does **not** refute
`LooseEnds`: it comes to rest.

## Result 2: an admitted run reaches a state `Held` with a crowd (`crowd_run`)

From the same start the leader goes to the middle and only robot `0` looks while it passes `2/5`.  When it arrives, robot `0` has an old move and the
robots `1, 3, 4`, of both colours, rest on the row.  So the hypotheses of `SevenOddHeld.heldEnds_crowd` hold together in a run, and
`SevenOddHeld.soon_of_crowd` gives its end within six epochs.

## Status

| statement | status | hypotheses |
|---|---|---|
| `dip_call`: the wrong call and the sideways break, by literal events of the grid rules | PROVED | odd `n ≥ 5`, the listed positions of the signal points, `a` in a nearest column, two more followers, one of a rank other than `r` |
| `round_again`: the next round with the move of `a` pending | PROVED | odd `n ≥ 5`, `SevenLossRun.Held`, every colour twice, for each follower another one of another rank, a follower off its row |
| `chain_ext`: a chain of literal events is a stretch of an event run | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, a frame before |
| `call_while_pending` | PROVED | `n = 5`, the start and colours above, `0 < δ ≤ 1/100` |
| `crowd_run` | PROVED | `n = 5`, the start and colours above, `0 < δ ≤ 1/100` |
| `SevenOddHeld.LooseEnds`, also for `n = 5` only or for one pending follower | OPEN | |

In `call_while_pending` the time `t₁` of `Held` is the first good *Look* after the drop; that it is the *Look* of the second service (`t₁ = k`) is not
claimed, only `t₁ ≤ k`.  The place of the leader at the wrong call is in `dip_call`, not in the statement on the run.

## The search, before the proof (evidence, not a proof)

The C++ port of task 7426, long double with the tolerance `1e-11`, **not exact arithmetic**.  The start was **planted** at the wrong call: `n = 5`, two
colours, the leader goes down to the signal point of rank `2` for a follower of rank `1` in the column `±1`, some others are pending.  Seeds 1, 2, 3
with 60 CPU-seconds each: 1071015, 1074963 and 1065511 starts.  A service while the wrong call was pending: 34, 49 and 41 runs; a second call while
one was pending: 5, 11 and 6.  Every run was over or at rest after at most 2 completed epochs.  This supports `LooseEnds` for `n = 5`; it is not
exhaustive and says nothing about other starts.

## What is used again

The layer of event runs has the statements of `SevenLooseRun` (even teams) and `SevenLossCalls` (seven robots), here for every odd `n` and a start
that need not be in a frame.  Importing those files would break the limit on the import closure.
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

namespace SevenOddLoose

open Settle (Cells lead_one)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (cells_run Dropped OldWait)
open SevenSideEnds (foll_of team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (sight_ex cells_move obeys_any)
open SevenHeightFinal (facts_of)
open SevenLossRun (Act leads_of pos_l pos_a pos_o pos_in pos_out upd_l upd_a upd_o pos_skip cells_pos move_full look_full toward_down
  goes_down goes_wide sound_weak pair_height serve_order goes_home goes_out dest_unit look_ex way_one)
open SevenIdleLoss (look_act move_act stop_toward)
open SevenOddEnter (Entry rests_of_units)
open SevenOddHeld (lead_see)

/-! ## Chains of literal events with a property -/

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l f g a : Fin n} {col : Fin n → Fin m} {Ξ q : ℝ}
  {u : Fin n → ℝ} {Z : ℝ} {L L' A A' : ℝ × ℝ} {T : Finset (Fin n)}

/-- **One literal event of the grid rules** (`SevenLossRun.Act`) to a state of places and targets with the property `O`. -/
def Go (col : Fin n → Fin m) (q : ℝ) (O : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop) (p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop :=
  Act col q p p' ∧ O p'

/-- **No crowd, and a pending move**: every follower but `a` has a target below the row `0`, and some follower is not at its target. -/
def Dip (l a : Fin n) (p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop :=
  (∀ j, j ≠ l → j ≠ a → (p.2 j).2 < 0) ∧ ∃ f, f ≠ l ∧ p.2 f ≠ p.1 f

theorem dip_pos (hZ : Z < 0) (h : (∃ g, g ≠ l ∧ g ≠ a ∧ g ∉ T) ∨ a ≠ l ∧ A' ≠ A) :
    Dip l a (SevenLossRun.pos u l a Z L A T, SevenLossRun.pos u l a Z L' A' Finset.univ) := by
  refine ⟨fun j h1 h2 => ?_, ?_⟩
  · show (SevenLossRun.pos u l a Z L' A' Finset.univ j).2 < 0
    rw [pos_in h1 h2 (Finset.mem_univ _)]; exact hZ
  · rcases h with ⟨g, h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine ⟨g, h1, fun h => ?_⟩
      have h : SevenLossRun.pos u l a Z L' A' Finset.univ g = SevenLossRun.pos u l a Z L A T g := h
      rw [pos_in h1 h2 (Finset.mem_univ _), pos_out h1 h2 h3] at h
      exact hZ.ne (congrArg Prod.snd h)
    · refine ⟨a, h1, ?_⟩
      show SevenLossRun.pos u l a Z L' A' Finset.univ a ≠ SevenLossRun.pos u l a Z L A T a
      rw [pos_a h1, pos_a h1]; exact h2

/-- The old moves of the followers end one after the other, while the move of `a` is pending. -/
theorem dip_lands (hZ : Z < 0) (hal : a ≠ l) (hA : A' ≠ A) (T S : Finset (Fin n)) :
    Relation.ReflTransGen (Go col q (Dip l a)) (SevenLossRun.pos u l a Z L A T, SevenLossRun.pos u l a Z L' A' Finset.univ)
      (SevenLossRun.pos u l a Z L A (T ∪ S), SevenLossRun.pos u l a Z L' A' Finset.univ) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert i S _ ih =>
    rw [Finset.union_insert]
    by_cases h : i = l ∨ i = a
    · rw [pos_skip h]; exact ih
    · have h1 := fun k => h (.inl k)
      have h2 := fun k => h (.inr k)
      refine ih.tail ⟨?_, dip_pos hZ (.inr ⟨hal, hA⟩)⟩
      have := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z L A (T ∪ S)) (SevenLossRun.pos u l a Z L' A' Finset.univ) i
        (pos_in h1 h2 (Finset.mem_univ i))
      rwa [upd_o h1 h2] at this

/-- **Two followers on `H`, a third one neither on `H` nor on its row under `H` nor called under `H`: not sound.** -/
theorem third_unsound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) (hf : f ≠ l) (hg : g ≠ l)
    (hfg : f ≠ g) (ha : a ≠ l) {H : ℝ} (h1 : (x f).2 = H) (h2 : (x g).2 = H) (hH : (x l).2 ≤ H) (a1 : (x a).2 ≠ H)
    (a2 : (x a).2 ≠ rowOf col H a) (a3 : x l ≠ signalFor col x 0 H a) {v : ℝ} {S : GridView m}
    (hV : View col x l v S) : ¬ Sound n (palette col) S := fun hS => by
  obtain ⟨Ξ, hd, h, -⟩ := sound_weak ho hn hc hl l0 hV hS
  obtain rfl := pair_height ho hn hc hl hd h hf hg hfg h1 h2 hH
  rcases h a ha with h | h | h
  · exact a1 h
  · exact a2 h
  · exact a3 h

/-- **The wrong call for every odd `n ≥ 5`.**  The followers but `a` have old targets on `Z < 0`.  The leader goes down to the signal point of `a`
for the wrong rank `r` under `0`; `a` obeys and pauses on its right row under `Z`; now the places are not sound and the leader goes sideways to the
signal point of `a` for its right rank under `Z`; the others land on `Z`.  (`SevenQuietInstance.wrong_call` needs four other followers.) -/
theorem dip_call (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l) {d₁ d d₁' d' : ℝ} {r : ℕ} (a0 : 0 < d₁') (a1 : d₁' < d₁)
    (a2 : d₁ < 1 / 3) (b0 : 0 < d) (b1 : d < d') (b2 : d' < 1 / 3) (hZ : Z = d - d')
    (hsig : sig n (palette col).card 0 0 (u a) r = (d₁', 0 - d'))
    (hown : sig n (palette col).card 0 0 (u a) (rk (palette col) (col a)) = (d₁, 0 - d))
    (hkr : rk (palette col) (col a) < r) (hr : r ≤ (palette col).card)
    (hc : Cells (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅) e) (hnear : ∀ g, g ≠ l → g ≠ a → |u a| ≤ |u g|)
    (hot : ∃ g, g ≠ l ∧ g ≠ a ∧ rk (palette col) (col g) ≠ r) (hf : f ≠ l ∧ f ≠ a) (hg : g ≠ l ∧ g ≠ a) (hfg : f ≠ g)
    (hq : 0 ≤ q ∧ q ≤ d' ∧ q ≤ d₁ - d₁' ∧ q ≤ 1) :
    Relation.ReflTransGen (Go col q (Dip l a)) (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (d₁, -d') (u a, rowOf col Z a) Finset.univ, SevenLossRun.pos u l a Z (d₁, -d') (u a, row 0 r) Finset.univ) := by
  obtain ⟨q0, q1, q2, q3⟩ := hq
  have Z0 : Z < 0 := by linarith
  have w0 : d₁' ≠ 0 := a0.ne'
  have abs1 : |d₁'| = d₁' := abs_of_pos a0
  have hl : Leads (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; show |d₁'| ≤ _; linarith)
  have hcc : ∀ (L A : ℝ × ℝ) (T : Finset (Fin n)), |L.1| ≤ 1 / 2 → A.1 = u a → Cells (SevenLossRun.pos u l a Z L A T) e := fun L A T h1 h2 =>
    cells_pos hn hal hc hl h1 h2 T
  have hK : (1 : ℝ) ≤ (rk (palette col) (col a) : ℕ) := by exact_mod_cast rk_pos (mem_palette col a)
  have hK' : ((rk (palette col) (col a) : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hkr
  have eR : rowOf col Z a = Z - ((rk (palette col) (col a) : ℕ) + 1 / 2) := rfl
  have e0 : rowOf col 0 a = 0 - ((rk (palette col) (col a) : ℕ) + 1 / 2) := rfl
  have ew : row 0 r = 0 - ((r : ℝ) + 1 / 2) := rfl
  have card0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  set R := rowOf col Z a with hRdef
  have wR : row 0 r < R := by rw [eR, ew]; linarith
  have some : ∃ g, g ≠ l ∧ g ≠ a ∧ g ∉ (∅ : Finset (Fin n)) := ⟨f, hf.1, hf.2, Finset.notMem_empty _⟩
  -- 1, 2: the leader goes down
  have E1 : Act col q (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) Finset.univ) := by
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅) col l (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅ l).2
    have lev : ∀ j, j ≠ l → (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅ j).2 = (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅ l).2 := fun j hj => by
      rw [pos_l]
      by_cases hja : j = a
      · rw [hja, pos_a hal]
      · rw [pos_out hj hja (Finset.notMem_empty _)]
    have h := goes_down (σ := 1) ho hn hc hl (by rw [pos_l]; show |d₁'| < _; linarith) (by rw [pos_l]; exact w0) hf.1 hg.1 hfg lev hQ
    refine look_act (by rw [pos_l, pos_l]) hQ h (upd_l (L' := (d₁', -d'))).symm ?_
    rw [pos_l]
    have := toward_down (q := q) (p := (d₁', (0 : ℝ))) (D := 0 - 2 * ((palette col).card : ℝ) - 2) (w := -d') (by linarith) (by linarith) (by linarith) q0
      (by linarith)
    rwa [show ((d₁', (0 : ℝ)).1, (d₁', (0 : ℝ)).2 + -d') = (d₁', -d') from by rw [zero_add]] at this
  have E2 := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z (d₁', 0) (u a, 0) ∅) (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) Finset.univ) l pos_l
  rw [upd_l] at E2
  -- 3, 4: the wrong call, and the pause on the right row
  have E3 : Act col q (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (d₁', -d') (u a, row 0 r) Finset.univ) := by
    have hc2 := hcc (d₁', -d') (u a, 0) ∅ (by show |d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; show |d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅) col a (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅ a).2
    have h := obeys_any (σ := 1) (Ξ := 0) (k := r) ho hn hc2 hl2 hal ⟨by omega, hr⟩ (by rw [pos_l, pos_a hal, hsig, zero_sub])
      (by rw [pos_a hal, ew]; constructor <;> simp only <;> linarith)
      (fun j hj hja => .inr (by
        rw [pos_out hj hja (Finset.notMem_empty _), pos_a hal]
        exact ⟨rfl, not_lt.2 (hnear j hj hja)⟩)) hot hQ
    have := look_full (q := q) (y := SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) Finset.univ) (by rw [pos_a hal, pos_a hal]) hQ h
    rw [sub_add_cancel, pos_a hal, upd_a hal] at this
    exact this
  have E4 : Act col q (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (d₁', -d') (u a, row 0 r) Finset.univ)
      (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅, SevenLossRun.pos u l a Z (d₁', -d') (u a, row 0 r) Finset.univ) := by
    have hD : row 0 r < 0 := by rw [ew]; linarith
    have := Act.move (col := col) (q := q) (SevenLossRun.pos u l a Z (d₁', -d') (u a, 0) ∅) (SevenLossRun.pos u l a Z (d₁', -d') (u a, row 0 r) Finset.univ) a
      (R / row 0 r) (div_nonneg_of_nonpos (by linarith) hD.le) ((div_le_one_of_neg hD).2 wR.le)
    have e1 : partWay (u a, (0 : ℝ)) (u a, row 0 r) (R / row 0 r) = (u a, R) := by
      have := div_mul_cancel₀ R hD.ne
      unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination this
    rwa [pos_a hal, pos_a hal, e1, upd_a hal] at this
  -- 5, 6: the leader breaks sideways and comes to the signal point under `Z`
  have E5 : Act col q (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅, SevenLossRun.pos u l a Z (d₁', -d') (u a, row 0 r) Finset.univ)
      (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅, SevenLossRun.pos u l a Z (d₁, -d') (u a, row 0 r) Finset.univ) := by
    have hc2 := hcc (d₁', -d') (u a, R) ∅ (by show |d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅) 0 l := leads_of ho (by rw [pos_l]; show |d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅) col l (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅ l).2
    have pf : (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅ f).2 = 0 := by rw [pos_out hf.1 hf.2 (Finset.notMem_empty _)]
    have pg : (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅ g).2 = 0 := by rw [pos_out hg.1 hg.2 (Finset.notMem_empty _)]
    have pa : (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅ a).2 = R := by rw [pos_a hal]
    have h := goes_wide (σ := 1) ho hn hc2 hl2 (by rw [pos_l]; show |d₁'| < _; linarith) (by rw [pos_l]; exact w0) hal
      (by rw [pa, pos_l]; show R + 3 / 4 < -d'; linarith)
      (by
        rintro ⟨H, h1, -⟩
        have e1 := h1 f ((inner_ne ho hn hc2 hl2).2 hf.1)
        have e2 := h1 a ((inner_ne ho hn hc2 hl2).2 hal)
        rw [pf] at e1; rw [pa] at e2; linarith)
      (fun S hV => third_unsound ho hn hc2 hl2 (by rw [pos_l]; exact w0) hf.1 hg.1 hfg hal pf pg (by rw [pos_l]; show -d' ≤ 0; linarith)
        (by rw [pa]; linarith) (by rw [pa]; linarith) (by
          unfold signalFor
          rw [pos_l, pos_a hal, hown]
          intro h
          have := congrArg Prod.snd h
          simp only at this; linarith) hV) hQ
    refine look_act (by rw [pos_l, pos_l]) hQ h (upd_l (L' := (d₁, -d'))).symm ?_
    rw [pos_l]
    have den : 0 < 1 / 2 - d₁' := by linarith
    refine ⟨(d₁ - d₁') / (1 / 2 - d₁'), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
    · have := div_mul_cancel₀ (d₁ - d₁') den.ne'
      show _ = partWay (d₁', -d') (Real.sign d₁' / 2, 0 + -d') _
      rw [Real.sign_of_pos a0]; unfold partWay
      refine Prod.ext ?_ (by simp)
      simp only
      linear_combination -this
    · unfold Six.Service.sqDist; simp only
      nlinarith
  have E6 := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z (d₁', -d') (u a, R) ∅) (SevenLossRun.pos u l a Z (d₁, -d') (u a, row 0 r) Finset.univ) l pos_l
  rw [upd_l] at E6
  have ne : ((u a, row 0 r) : ℝ × ℝ) ≠ (u a, R) := fun h => wR.ne (congrArg Prod.snd h)
  -- the old moves end
  have M := dip_lands (col := col) (q := q) (u := u) (L := (d₁, -d')) (L' := (d₁, -d')) Z0 hal ne ∅ Finset.univ
  rw [Finset.empty_union] at M
  exact Relation.ReflTransGen.trans (((((Relation.ReflTransGen.single ⟨E1, dip_pos Z0 (.inl some)⟩).tail ⟨E2, dip_pos Z0 (.inl some)⟩).tail
    ⟨E3, dip_pos Z0 (.inl some)⟩).tail ⟨E4, dip_pos Z0 (.inl some)⟩).tail ⟨E5, dip_pos Z0 (.inl some)⟩ |>.tail ⟨E6, dip_pos Z0 (.inl some)⟩) M

/-- **The leader serves again while the move of `a` is pending.**  In a state between two rounds (`SevenLossRun.Held`) with a follower off its row
the leader looks, its view is sound and its target is `(0, Ξ)`.  Then it goes home, out to the signal point of a nearest such follower `f`, and
`f` obeys and comes to its row.  In all these states the place and the target of `a` are the same. -/
theorem round_again {z : ℝ × ℝ} (h : SevenLossRun.Held col e l a Ξ z u x y g) (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hmix : ∀ f, f ≠ l → ∃ g, g ≠ l ∧ g ≠ f ∧ rk (palette col) (col g) ≠ rk (palette col) (col f))
    (todo : ∃ f, f ≠ l ∧ (x f).2 ≠ rowOf col Ξ f) (q : ℝ) :
    (∃ Q s, Sight (lower (x l).2 x) col l Q ∧ GridStep 1 n (palette col) Q (x l).1 s ∧ (s.1, s.2 + (x l).2) = (0, Ξ)) ∧
      SevenMixed.Snd col x l ∧ ∃ f x' y', f ≠ l ∧ f ≠ a ∧ (x f).2 = Ξ ∧
        Relation.ReflTransGen (Go col q fun p => p.1 a = x a ∧ p.2 a = z) (x, Function.update y l (0, Ξ)) (x', y') ∧
        x' l = signalFor col x 0 Ξ f ∧ x' f = ((x f).1, rowOf col Ξ f) ∧ (∀ j, j ≠ l → j ≠ f → x' j = x j) ∧ y' a = z ∧
        ∀ j, j ≠ a → y' j = x' j := by
  have two : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f' := by
    obtain ⟨g', h1, -, h2⟩ := hmix a hal
    exact ⟨g', a, h1, hal, fun e' => h2 (by rw [e'])⟩
  obtain ⟨n0, hN, hT, hS, hO⟩ := h.start ho hn htw two
  have hc := h.cells
  have hl := h.wide
  have hla : l ≠ a := hal.symm
  have hg := (inner_ne ho hn hc hl).2 h.ne
  obtain ⟨-, low, -⟩ := SevenRow.sig_circle ho (SevenSideEnds.onCol_of hn hc hg) (foll_of hg) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ
  have low : (x l).2 < Ξ := by rw [h.lead]; exact low
  -- home
  obtain ⟨Q, s, hQ, hs⟩ := look_ex hn hc l col
  have es := goes_home ho hT hc hl hN h.ne h.lead h.done hS todo (dest_unit (.inl rfl) hT hO hQ hs)
  let y₁ := Function.update y l (0, Ξ)
  let x₁ := Function.update x l (0, Ξ)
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
  -- the view is sound: a leader that breaks does not go up
  have hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun h => by
    have hlt : |(x l).1| < 2 / 5 := by linarith
    exact SevenLossRun.no_wait ho hlt (SevenMixed.wait_x.1 h)
  have snd : SevenMixed.Snd col x l := by
    rcases lead_see (z := (0, Ξ)) (ρ := 1) ho hn hc hl hW
      ⟨Q, 1, 1, s, .inl rfl, hQ, hs, zero_le_one, le_rfl, by rw [es]; unfold partWay; exact Prod.ext (by simp) (by simp), .inl rfl⟩ with
      ⟨-, V, h1, -⟩ | h1 | h1
    · obtain ⟨f, hf, hoff⟩ := todo
      have fΞ := (h.good f hf).resolve_right hoff
      have k1 : (0 : ℝ) ≤ (rk (palette col) (col a) : ℕ) := Nat.cast_nonneg _
      have e1 : (x a).2 = Ξ - ((rk (palette col) (col a) : ℕ) + 1 / 2) := h.onRow
      rw [h1 a hal, ← h1 f hf, fΞ] at e1; linarith
    · exact absurd h1.le (not_le.2 low)
    · exact h1.1
  refine ⟨⟨Q, s, hQ, hs, es⟩, snd, ?_⟩
  -- out
  obtain ⟨Q', s', hQ', hs'⟩ := look_ex hn hc1 l col
  obtain ⟨f, hf, et, hoff, hnear⟩ := goes_out ho hT1 hc1 hl1 x1l hS1 todo1 (dest_unit (.inl rfl) hT1 hO1 hQ' hs')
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
  have y1 : ∀ j, j ≠ l → y₁ j = y j := fun j hj => Function.update_of_ne hj ..
  have y2 : ∀ j, j ≠ l → y₂ j = y j := fun j hj => (Function.update_of_ne hj ..).trans (y1 j hj)
  have E5 : Act col q (x₂, y₂) (x₂, y₃) := by
    have := look_full (q := q) (y := y₂) (by rw [y2 f hf, x2 f hf]; exact h.rest f hfa) hQ₂ ob
    have er : (((x₂ f).1, row Ξ (rk (palette col) (col f)) - (x₂ f).2 + (x₂ f).2) : ℝ × ℝ) = r := by
      rw [sub_add_cancel, x2 f hf]; rfl
    rwa [er] at this
  have E6 : Act col q (x₂, y₃) (x₃, y₃) := move_full x₂ y₃ f (Function.update_self ..)
  have x3 : ∀ j, j ≠ l → j ≠ f → x₃ j = x j := fun j h1 h2 => (Function.update_of_ne h2 ..).trans (x2 j h1)
  have x3l : x₃ l = p := (Function.update_of_ne hf.symm ..).trans x2l
  have y3 : ∀ j, j ≠ f → y₃ j = y₂ j := fun j hj => Function.update_of_ne hj ..
  have a3 : y₃ a = z := by rw [y3 a hfa.symm, y2 a hal]; exact h.old
  refine ⟨f, x₃, y₃, hf, hfa, fΞ, ((((Relation.ReflTransGen.single ⟨E2, x1 a hal, (y1 a hal).trans h.old⟩).tail
    ⟨E3, x1 a hal, (y2 a hal).trans h.old⟩).tail ⟨E4, x2 a hal, (y2 a hal).trans h.old⟩).tail ⟨E5, x2 a hal, a3⟩).tail
    ⟨E6, x3 a hal hfa.symm, a3⟩, ?_, Function.update_self .., x3, a3, fun j hj => ?_⟩
  · rw [x3l, hp]; unfold signalFor; rw [x1 f hf]
  · by_cases hjf : j = f
    · rw [hjf]; exact (Function.update_self (β := fun _ => ℝ × ℝ) f r y₂).trans (Function.update_self (β := fun _ => ℝ × ℝ) f r x₂).symm
    · rw [y3 j hjf]
      by_cases hjl : j = l
      · rw [hjl, x3l]; exact Function.update_self ..
      · rw [y2 j hjl, x3 j hjl hjf]; exact h.rest j hj

end grid

/-! ## Event runs: gluing

These lemmas on runs of any number of robots are proved in `SevenIdleLoss`; `SevenLooseRun` states the same for even teams, which is not imported
here so as not to break the limit on the import closure. -/

section generic

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The run `r` up to time `N`, then the events `e` with the choices `a`. -/
abbrev join (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) : ERun sys alg paths :=
  SevenIdleLoss.join_any r N e a

theorem join_state (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) :
    ∀ k ≤ N, (join r N e a).state k = r.state k :=
  SevenIdleLoss.join_state_any r N e a

theorem join_ev (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) (u : ℕ) : (join r N e a).ev (N + u) = e u :=
  SevenIdleLoss.join_ev_any r N e a u

theorem join_adv (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv)
    (X : sys.Adv → Prop) (h : ∀ k, X (r.adv k)) (h' : ∀ k, X (a k)) (k : ℕ) : X ((join r N e a).adv k) :=
  SevenIdleLoss.join_adv_any r N e a X h h' k

theorem join_succ (r : ERun sys alg paths) (N : ℕ) (e : Ev n sys.Pos) (a : sys.Adv) :
    (join r N (fun _ => e) (fun _ => a)).state (N + 1) = (r.state N).run alg paths a e :=
  SevenIdleLoss.join_succ_any r N e a

theorem ev_look (s : EState sys S) (a : sys.Adv) (i : Fin n) (h : s.phase i = .idle) :
    s.run alg paths a (.look i) = { s with phase := Function.update s.phase i (.looked a s.seen) } :=
  SevenIdleLoss.ev_look_any s a i h

theorem ev_compute (s : EState sys S) (a a' : sys.Adv) (cf : Fin n → sys.Pos × sys.Light) (i : Fin n) (h : s.phase i = .looked a cf) :
    s.run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) } :=
  SevenIdleLoss.ev_compute_any s a a' cf i h

/-- The end of a *Compute* of a robot that has not looked changes nothing. -/
theorem ev_nothing (s : EState sys S) (a : sys.Adv) (i : Fin n) (h : ∀ b cf, s.phase i ≠ .looked b cf) : s.run alg paths a (.compute i) = s :=
  SevenIdleLoss.ev_nothing_any s a i h

theorem ev_progress (s : EState sys S) (a : sys.Adv) (i : Fin n) (y q : sys.Pos)
    (h : s.phase i = .moving y) (hq : paths.on (s.conf i).1.1 y q) :
    s.run alg paths a (.progress i q) = { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } :=
  SevenIdleLoss.ev_progress_any s a i y q h hq

theorem ev_arrive (s : EState sys S) (a : sys.Adv) (i : Fin n) (y : sys.Pos) (h : s.phase i = .moving y) :
    s.run alg paths a (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle } :=
  SevenIdleLoss.ev_arrive_any s a i y h

/-- The fair continuation: robot after robot ends its cycle and does a complete one. -/
abbrev rest {Q : Type*} (h0 : 0 < n) (k : ℕ) : Ev n Q :=
  SevenIdleLoss.rest_any h0 k

theorem join_fair (h0 : 0 < n) (r : ERun sys alg paths) (N : ℕ) (a : ℕ → sys.Adv) : (join r N (rest h0) a).Fair :=
  SevenIdleLoss.join_fair_any h0 r N a

end generic

/-! ## Event runs of an odd team from any start

The statements are those of `SevenLossCalls` (seven robots) and `SevenLooseRun` (even teams, starts in a frame); here `n` is odd, and the start need
not be in a frame. -/

section runs

variable {n m : ℕ} {δ : ℝ} {col : Fin n → Fin m}

/-- The points of the plane with these coordinates. -/
def plane (x : Fin n → ℝ × ℝ) (i : Fin n) : P := pt (x i).1 (x i).2

theorem shape_plane (ho : Odd n) (x : Fin n → ℝ × ℝ) : shape n 1 0 (plane x) = x := funext fun j => by
  show (fold n ((plane x j 0 - 0) / 1), (plane x j 1 - 0) / 1) = _
  rw [fold_odd ho, sub_zero, div_one, sub_zero, div_one]; simp [plane]

theorem plane_shape (ho : Odd n) (p : Fin n → P) : plane (shape n 1 0 p) = p := funext fun j => by
  show pt (fold n ((p j 0 - 0) / 1)) ((p j 1 - 0) / 1) = _
  rw [fold_odd ho, sub_zero, div_one, sub_zero, div_one]
  exact eq_pt rfl rfl |>.symm

variable {x₀ : Fin n → ℝ × ℝ}

/-- The world with the start `x₀`. -/
abbrev World (hn : 5 ≤ n) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hp : Function.Injective (plane x₀)) : SepWorld :=
  ⟨⟨n, m, col, plane x₀⟩, ⟨lt_of_lt_of_le (by norm_num) hn, hp, ht⟩⟩

/-- The event runs of the program from this start. -/
abbrev Run (hn : 5 ≤ n) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hp : Function.Injective (plane x₀)) (δ : ℝ) :=
  SepERun (axesAt δ) program (World hn ht hp).1 (World hn ht hp).junk

/-- The states. -/
abbrev St (n m : ℕ) (δ : ℝ) := EState (colouredSystem (axesAt δ) n m) (Fin m)

/-- Compass frames; a *Look* leads to a stop at the fraction `τ`. -/
def halt {n : ℕ} (τ : ℝ) : PlaneAdv n := ⟨fun _ => compassFrame, fun _ => τ⟩

theorem halt_ok (δ τ : ℝ) : FramesOk (framesValue (axesAt δ).frames) (halt (n := n) τ) := fun _ => (framesValue (axesAt δ).frames).frames.one_mem

/-- One event with these choices. -/
def go (J : Fin m) (s : St n m δ) (τ : ℝ) (e : Ev n P) : St n m δ :=
  s.run (progAlg (axesAt δ) program n m J) (colouredPaths (axesAt δ) n m) (halt τ) e

/-- The places and the targets in a state. -/
def vis (s : St n m δ) : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
  (shape n 1 0 fun i => (s.conf i).1.1, shape n 1 0 (Two.aimBy program s))

/-- **Between two cycles**: the places are `x`; every robot is idle with its place for its target, or it is on its way to its target `y`. -/
structure Norm (col : Fin n → Fin m) (s : St n m δ) (x y : Fin n → ℝ × ℝ) : Prop where
  conf : ∀ j, s.conf j = ((plane x j, col j), col j)
  phase : ∀ j, (s.phase j = .idle ∧ y j = x j) ∨ s.phase j = .moving (plane y j)

variable {x y : Fin n → ℝ × ℝ} {i : Fin n} {hn : 5 ≤ n} {ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {hp : Function.Injective (plane x₀)}

theorem Norm.vis (ho : Odd n) {s : St n m δ} (h : Norm col s x y) : vis s = (x, y) := by
  refine Prod.ext ?_ ?_
  · show shape n 1 0 (fun i => (s.conf i).1.1) = x
    have : (fun i => (s.conf i).1.1) = plane x := funext fun j => by rw [h.conf j]
    rw [this, shape_plane ho]
  · show shape n 1 0 (Two.aimBy program s) = y
    have : Two.aimBy program s = plane y := funext fun j => by
      rcases h.phase j with ⟨h1, h2⟩ | h1
      · unfold Two.aimBy; rw [h1]
        show (s.conf j).1.1 = _
        rw [h.conf j]; unfold plane; rw [h2]
      · unfold Two.aimBy; rw [h1]
    rw [this, shape_plane ho]

/-- The run starts in the world, in frames of the axes. -/
structure Good (r : Run hn ht hp δ) : Prop where
  start : r.c₀ = startConf (axesAt δ) (World hn ht hp).1
  fine : ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- **`r'` goes on from `r` at time `N` up to time `N'`**, and places and targets have the property `O` all the time. -/
structure Ext (O : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop) (r r' : Run hn ht hp δ) (N N' : ℕ) : Prop where
  le : N ≤ N'
  old : ∀ k ≤ N, r'.state k = r.state k
  evs : ∀ k < N, r'.ev k = r.ev k
  ok : ∀ k, N ≤ k → k ≤ N' → O (vis (r'.state k))

variable {O : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop} {r r' r'' : Run hn ht hp δ} {N N' N'' s : ℕ}

theorem Ext.refl (r : Run hn ht hp δ) {N : ℕ} (h : O (vis (r.state N))) : Ext O r r N N :=
  ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun k h1 h2 => by rw [le_antisymm h2 h1]; exact h⟩

theorem Ext.mono {O' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop} (h : Ext O r r' N N') (hO : ∀ q, O q → O' q) : Ext O' r r' N N' :=
  ⟨h.le, h.old, h.evs, fun k h1 h2 => hO _ (h.ok k h1 h2)⟩

theorem Ext.trans (h : Ext O r r' N N') (h' : Ext O r' r'' N' N'') : Ext O r r'' N N'' := by
  refine ⟨h.le.trans h'.le, fun k hk => (h'.old k (hk.trans h.le)).trans (h.old k hk),
    fun k hk => (h'.evs k (lt_of_lt_of_le hk h.le)).trans (h.evs k hk), fun k h1 h2 => ?_⟩
  by_cases hk : k ≤ N'
  · rw [h'.old k hk]; exact h.ok k h1 hk
  · exact h'.ok k (not_le.1 hk).le h2

/-- One more event. -/
theorem one (hG : Good r) (N : ℕ) (τ : ℝ) (e : Ev n P) (h0 : O (vis (r.state N))) (h : O (vis (go (World hn ht hp).junk (r.state N) τ e))) :
    ∃ r' : Run hn ht hp δ, Good r' ∧ Ext O r r' N (N + 1) ∧ r'.state (N + 1) = go (World hn ht hp).junk (r.state N) τ e ∧ r'.ev N = e := by
  have hs := join_succ r N e (halt τ)
  have ho := join_state r N (fun _ => e) (fun _ => halt τ)
  refine ⟨join r N (fun _ => e) (fun _ => halt τ), ⟨hG.start, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ τ⟩, ⟨Nat.le_succ N, ho, fun k hk => ite_eq_left hk, fun k h1 h2 => ?_⟩, hs,
    ite_eq_right (lt_irrefl N)⟩
  rcases Nat.lt_or_ge N k with h3 | h3
  · obtain rfl : k = N + 1 := by omega
    rw [hs]; exact h
  · rw [ho k h3, le_antisymm h3 h1]; exact h0

/-- **A move goes on**: one event, or none if the robot rests. -/
theorem move_ext (ho : Odd n) (hG : Good r) (hN : Norm col (r.state N) x y) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h0 : O (x, y))
    {x' : Fin n → ℝ × ℝ} (hx' : Function.update x i (partWay (x i) (y i) β) = x') (h1 : O (x', y)) :
    ∃ (r' : Run hn ht hp δ) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') x' y := by
  have hO : O (SevenOddLoose.vis (r.state N)) := by rw [hN.vis ho]; exact h0
  rcases hN.phase i with ⟨h2, h3⟩ | h2
  · refine ⟨r, N, hG, Ext.refl r hO, ?_⟩
    have e : x' = x := by
      have : partWay (x i) (y i) β = x i := by rw [h3]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [← hx', this]; exact Function.update_eq_self i x
    rw [e]; exact hN
  · have x'i : x' i = partWay (x i) (y i) β := by rw [← hx']; exact Function.update_self ..
    have x'o : ∀ j, j ≠ i → x' j = x j := fun j hj => by rw [← hx']; exact Function.update_of_ne hj _ _
    have hq : (colouredPaths (axesAt δ) n m).on ((r.state N).conf i).1.1 (plane y i) (plane x' i) := by
      rw [hN.conf i]
      show plane x' i ∈ segment ℝ (plane x i) (plane y i)
      rw [segment_eq_image']
      refine ⟨β, ⟨b0, b1⟩, ?_⟩
      unfold plane; rw [x'i]
      refine eq_pt ?_ ?_
      · show (pt (x i).1 (x i).2) 0 + β * ((pt (y i).1 (y i).2) 0 - (pt (x i).1 (x i).2) 0) = _
        rw [pt_zero, pt_zero]; rfl
      · show (pt (x i).1 (x i).2) 1 + β * ((pt (y i).1 (y i).2) 1 - (pt (x i).1 (x i).2) 1) = _
        rw [pt_one, pt_one]; rfl
    have e1 : go (World hn ht hp).junk (r.state N) 1 (.progress i (plane x' i)) = { r.state N with
        conf := Function.update (r.state N).conf i ((plane x' i, ((r.state N).conf i).1.2), ((r.state N).conf i).2) } :=
      ev_progress (r.state N) (halt 1) i (plane y i) (plane x' i) h2 hq
    have n1 : Norm col (go (World hn ht hp).junk (r.state N) 1 (.progress i (plane x' i))) x' y := by
      rw [e1]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; exact (Function.update_self ..).trans (by rw [hN.conf j]; rfl)
        · refine ((Function.update_of_ne hj _ _).trans (hN.conf j)).trans ?_
          unfold plane; rw [x'o j hj]
      · by_cases hj : j = i
        · subst hj; exact .inr h2
        · exact (hN.phase j).imp (fun h => ⟨h.1, by rw [x'o j hj]; exact h.2⟩) id
    obtain ⟨r', g, E, e, -⟩ := one (O := O) hG N 1 (.progress i (plane x' i)) hO (by rw [n1.vis ho]; exact h1)
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1⟩

/-- A robot whose place is its target ends its cycle: at most one event, with no visible change. -/
theorem idle_ext (ho : Odd n) (hG : Good r) (hN : Norm col (r.state N) x y) (hy : y i = x i) (h0 : O (x, y)) :
    ∃ (r' : Run hn ht hp δ) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') x y ∧ (r'.state N').phase i = .idle := by
  have hO : O (SevenOddLoose.vis (r.state N)) := by rw [hN.vis ho]; exact h0
  rcases hN.phase i with ⟨h1, -⟩ | h1
  · exact ⟨r, N, hG, Ext.refl r hO, hN, h1⟩
  · have e1 : go (World hn ht hp).junk (r.state N) 1 (.arrive i) =
        { conf := Function.update (r.state N).conf i ((plane y i, ((r.state N).conf i).1.2), ((r.state N).conf i).2)
          phase := Function.update (r.state N).phase i .idle } := ev_arrive (r.state N) (halt 1) i (plane y i) h1
    have p1 : (go (World hn ht hp).junk (r.state N) 1 (.arrive i)).phase i = .idle := by rw [e1]; exact Function.update_self ..
    have n1 : Norm col (go (World hn ht hp).junk (r.state N) 1 (.arrive i)) x y := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [e1]
        show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; refine (Function.update_self ..).trans ?_
          rw [hN.conf j]
          show ((plane y j, col j), col j) = ((plane x j, col j), col j)
          unfold plane; rw [hy]
        · exact (Function.update_of_ne hj _ _).trans (hN.conf j)
      · by_cases hj : j = i
        · subst hj; exact .inl ⟨p1, hy⟩
        · have p2 : (go (World hn ht hp).junk (r.state N) 1 (.arrive i)).phase j = (r.state N).phase j := by
            rw [e1]; exact Function.update_of_ne hj _ _
          rw [p2]; exact hN.phase j
    obtain ⟨r', g, E, e, -⟩ := one (O := O) hG N 1 (.arrive i) hO (by rw [n1.vis ho]; exact h0)
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1, by rw [e]; exact p1⟩

/-- **A Look**: robot `i` waits, its destination is `d`, and `z` is a stop on the way.  At most three events. -/
theorem look_ext (ho : Odd n) (hG : Good r) (hN : Norm col (r.state N) x y) (hy : y i = x i) {z d : ℝ × ℝ}
    (hD : worldDest 1 (plane x i) (othersOf (fun j => (plane x j, col j)) i) = pt d.1 d.2) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : z = partWay (x i) d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist (x i) z)
    {y' : Fin n → ℝ × ℝ} (hy' : Function.update y i z = y') (h0 : O (x, y)) (h1 : O (x, y')) :
    ∃ (r' : Run hn ht hp δ) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') x y' ∧
      ∃ k, N ≤ k ∧ k < N' ∧ r'.Looks k i ∧ SevenOddLoose.vis (r'.state k) = (x, y) ∧ SevenOddLoose.vis (r'.state (k + 1)) = (x, y') ∧
        (∀ s, N ≤ s → s ≤ k → SevenOddLoose.vis (r'.state s) = (x, y)) ∧ ∀ s, k < s → s ≤ N' → SevenOddLoose.vis (r'.state s) = (x, y') := by
  have y'i : y' i = z := by rw [← hy']; exact Function.update_self ..
  have y'o : ∀ j, j ≠ i → y' j = y j := fun j hj => by rw [← hy']; exact Function.update_of_ne hj _ _
  obtain ⟨r₁, N₁, g₁, E₀, n₁, hi⟩ := idle_ext (O := fun q => q = (x, y)) ho hG hN hy rfl
  have E₁ : Ext O r r₁ N N₁ := E₀.mono fun q hq => by rw [hq]; exact h0
  set cfg : Fin n → P × Fin m := fun j => (plane x j, col j) with hcfg
  have hstop : Two.stopBy program δ (halt β) cfg i = plane y' i := by
    have hl := program_look δ (halt β) cfg i (halt_ok δ β)
    have hR : ((halt (n := n) β).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    have e3 : plane y' i = pt z.1 z.2 := by unfold plane; rw [y'i]
    rw [e3, ← stop_toward b0 b1 hz h, ← hl]
    rfl
  have hseen : (r₁.state N₁).seen = cfg := funext fun j => congrArg Prod.fst (n₁.conf j)
  have e1 : go (World hn ht hp).junk (r₁.state N₁) β (.look i) =
      { r₁.state N₁ with phase := Function.update (r₁.state N₁).phase i (.looked (halt β) (r₁.state N₁).seen) } :=
    ev_look (r₁.state N₁) (halt β) i hi
  rw [hseen] at e1
  have p1 : (go (World hn ht hp).junk (r₁.state N₁) β (.look i)).phase i = .looked (halt β) cfg := by rw [e1]; exact Function.update_self ..
  have c1 : (go (World hn ht hp).junk (r₁.state N₁) β (.look i)).conf = (r₁.state N₁).conf := by rw [e1]
  have o1 : ∀ j, j ≠ i → (go (World hn ht hp).junk (r₁.state N₁) β (.look i)).phase j = (r₁.state N₁).phase j := fun j hj => by
    rw [e1]; exact Function.update_of_ne hj _ _
  have v1 : SevenOddLoose.vis (go (World hn ht hp).junk (r₁.state N₁) β (.look i)) = (x, y') := by
    refine Prod.ext ?_ ?_
    · show shape n 1 0 (fun j => ((go (World hn ht hp).junk (r₁.state N₁) β (.look i)).conf j).1.1) = x
      rw [c1]; exact congrArg Prod.fst (n₁.vis ho)
    · show shape n 1 0 (Two.aimBy program (go (World hn ht hp).junk (r₁.state N₁) β (.look i))) = y'
      have : Two.aimBy program (go (World hn ht hp).junk (r₁.state N₁) β (.look i)) = plane y' := funext fun j => by
        by_cases hj : j = i
        · subst hj; unfold Two.aimBy; rw [p1]; exact hstop
        · have e4 : plane y' j = plane y j := by unfold plane; rw [y'o j hj]
          unfold Two.aimBy; rw [o1 j hj, c1]
          rcases n₁.phase j with ⟨q1, q2⟩ | q1
          · rw [q1]
            show ((r₁.state N₁).conf j).1.1 = _
            rw [n₁.conf j, e4]; unfold plane; rw [q2]
          · rw [q1]; exact e4.symm
      rw [this, shape_plane ho]
  obtain ⟨r₂, g₂, E₂, s₂, l₂⟩ := one (O := O) g₁ N₁ β (.look i) (by rw [n₁.vis ho]; exact h0) (by rw [v1]; exact h1)
  have p2 : (r₂.state (N₁ + 1)).phase i = .looked (halt β) cfg := by rw [s₂]; exact p1
  have c2 : (r₂.state (N₁ + 1)).conf = (r₁.state N₁).conf := by rw [s₂]; exact c1
  have o2 : ∀ j, j ≠ i → (r₂.state (N₁ + 1)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [s₂]; exact o1 j hj
  have v2 : SevenOddLoose.vis (r₂.state (N₁ + 1)) = (x, y') := by rw [s₂]; exact v1
  have e2 : go (World hn ht hp).junk (r₂.state (N₁ + 1)) β (.compute i) =
      { conf := Function.update (r₂.state (N₁ + 1)).conf i
          ((((r₂.state (N₁ + 1)).conf i).1.1, ((r₂.state (N₁ + 1)).conf i).2), ((r₂.state (N₁ + 1)).conf i).2)
        phase := Function.update (r₂.state (N₁ + 1)).phase i (.moving (Two.stopBy program δ (halt β) cfg i)) } :=
    ev_compute (r₂.state (N₁ + 1)) (halt β) (halt β) cfg i p2
  rw [hstop] at e2
  have n2 : Norm col (go (World hn ht hp).junk (r₂.state (N₁ + 1)) β (.compute i)) x y' := by
    rw [e2]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show Function.update (r₂.state (N₁ + 1)).conf i _ j = _
      by_cases hj : j = i
      · subst hj; exact (Function.update_self ..).trans (by rw [c2, n₁.conf j]; rfl)
      · exact (Function.update_of_ne hj _ _).trans (by rw [c2, n₁.conf j])
    · show (Function.update (r₂.state (N₁ + 1)).phase i _ j = _ ∧ y' j = x j) ∨
        Function.update (r₂.state (N₁ + 1)).phase i _ j = .moving (plane y' j)
      by_cases hj : j = i
      · subst hj; exact .inr (Function.update_self ..)
      · rw [Function.update_of_ne hj, y'o j hj, o2 j hj]
        have : plane y' j = plane y j := by unfold plane; rw [y'o j hj]
        rw [this]; exact n₁.phase j
  obtain ⟨r₃, g₃, E₃, s₃, -⟩ := one (O := O) g₂ (N₁ + 1) β (.compute i) (by rw [v2]; exact h1) (by rw [n2.vis ho]; exact h1)
  refine ⟨r₃, N₁ + 1 + 1, g₃, (E₁.trans E₂).trans E₃, by rw [s₃]; exact n2, N₁, E₀.le, by omega,
    ⟨(E₃.evs N₁ (Nat.lt_succ_self _)).trans l₂, by rw [E₃.old N₁ (Nat.le_succ _), E₂.old N₁ le_rfl]; exact hi⟩,
    by rw [E₃.old N₁ (Nat.le_succ _), E₂.old N₁ le_rfl]; exact n₁.vis ho, by rw [E₃.old _ le_rfl]; exact v2,
    fun s h1 h2 => by rw [E₃.old s (h2.trans (Nat.le_succ _)), E₂.old s h2]; exact E₀.ok s h1 h2, fun s h1 h2 => ?_⟩
  rcases Nat.lt_or_ge (N₁ + 1) s with h3 | h3
  · obtain rfl : s = N₁ + 1 + 1 := by omega
    rw [s₃]; exact n2.vis ho
  · obtain rfl : s = N₁ + 1 := by omega
    rw [E₃.old _ le_rfl]; exact v2

/-- A *Look* of the first part is one of the longer run. -/
theorem Ext.looks (h : Ext O r r' N N') {k : ℕ} (hk : k < N) (hl : r.Looks k i) : r'.Looks k i :=
  ⟨(h.evs k hk).trans hl.1, by rw [h.old k hk.le]; exact hl.2⟩

/-- Any finite part of a run is a part of an admitted one. -/
theorem fair_run (hG : Good r) (N : ℕ) : ∃ r' : Run hn ht hp δ, EAdmitted (axesAt δ) (World hn ht hp).1 r' ∧
    (∀ k ≤ N, r'.state k = r.state k) ∧ ∀ k < N, r'.ev k = r.ev k :=
  ⟨join r N (rest (lt_of_lt_of_le (by norm_num) hn)) (fun _ => halt 1),
    ⟨hG.start, join_fair (lt_of_lt_of_le (by norm_num) hn) r N _, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ 1⟩,
    join_state r N _ _, fun _ hk => ite_eq_left hk⟩

/-- The start with idle robots. -/
theorem init (hn : 5 ≤ n) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (δ : ℝ) (hp : Function.Injective (plane x₀)) :
    ∃ r : Run hn ht hp δ, Good r ∧ Norm col (r.state 0) x₀ x₀ :=
  ⟨⟨startConf (axesAt δ) (World hn ht hp).1, fun _ => .idle, fun _ => halt 1⟩, ⟨rfl, fun _ => halt_ok δ 1⟩,
    ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩

/-- A state in the frame with spacing `1` about `x = 0`. -/
def Fr (s : St n m δ) : Prop := Framed 1 0 (fun i => (s.conf i).1.1) (Two.aimBy program s)

/-- Places and targets in the same cells. -/
theorem fr_of {s : St n m δ} (hv : SevenOddLoose.vis s = (x, y)) {e : Fin n ≃ Fin n} (h1 : Cells x e) (h2 : Cells y e) : Fr s :=
  by
  have e1 : x = (SevenOddLoose.vis s).1 := by rw [hv]
  have e2 : y = (SevenOddLoose.vis s).2 := by rw [hv]
  subst e1; subst e2
  exact ⟨one_pos, e, fun i => ⟨h1 i, h2 i⟩⟩

/-- **The destination of the program in a frame** with spacing `1` about `x = 0` is the one of the grid rules. -/
theorem dest_grid (ho : Odd n) (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {e : Fin n ≃ Fin n}
    (hc : Cells x e) {Q : GridView m} {t : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hg : GridStep 1 n (palette col) Q (x i).1 t) :
    worldDest 1 (plane x i) (othersOf (fun j => (plane x j, col j)) i) = pt t.1 (t.2 + (x i).2) := by
  have hsh := shape_plane ho x
  have he : ∀ i, FCol n (e i) (fold n ((plane x i 0 - 0) / 1)) := fun i => by
    have := hc i; rw [← hsh] at this; exact this
  have hFr : Framed 1 0 (plane x) (plane x) := ⟨one_pos, e, fun i => ⟨he i, he i⟩⟩
  have hinj : Function.Injective (plane x) := fun a b h => hFr.inj hn (congrArg (fun q : P => q 0) h)
  have hv := Two.viewOf (c := col) hinj ht i
  have sp := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (World hn ht hinj).2 (p := plane x) hinj i)
  obtain ⟨Q', t', hQ', ht', hsp, -⟩ := step_units (w := World hn ht hinj) hn h2 hFr he hv (.inl rfl) sp
  have hQ' : Sight (lower (x i).2 x) col i Q' := by
    have hQ' : Sight (lower (shape n 1 0 (plane x) i).2 (shape n 1 0 (plane x))) col i Q' := hQ'
    rwa [hsh] at hQ'
  have ht' : GridStep 1 n (palette col) Q' (x i).1 t' := by
    have ht' : GridStep 1 n (palette col) Q' (shape n 1 0 (plane x) i).1 t' := ht'
    rwa [hsh] at ht'
  obtain rfl : Q' = Q := by ext q; rw [hQ', hQ]
  obtain rfl := (gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of hn hc hQ)).unique ht' hg
  refine eq_pt ?_ ?_
  · have h := congrArg Prod.fst hsp
    unfold spot at h
    simp only [fold_odd ho, sub_zero, div_one] at h; exact h
  · have h := congrArg Prod.snd hsp
    unfold spot at h
    simp only [div_one] at h
    have e1 : plane x i 1 = (x i).2 := pt_one _ _
    rw [e1] at h
    exact sub_eq_iff_eq_add.1 h

/-- The frame is kept, so that the places are in cells. -/
theorem cells_at (h2 : ∃ i j, col i ≠ col j) (hδ : 0 < δ) (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) :
    ∃ e, Cells (vis (r.state N)).1 e := by
  obtain ⟨r₁, h1, h3, -⟩ := fair_run hG N
  have hF' : Fr (r₁.state s) := by rw [h3 s hs]; exact hF
  obtain ⟨e, h⟩ := cells_run hδ h1 hn h2 (s := s) (α := 1) (c := 0) hF'
  refine ⟨e, ?_⟩
  have h : Cells (vis (r₁.state N)).1 e := h N hs
  rwa [h3 N le_rfl] at h

/-- **Every chain of literal events of the grid rules is a stretch of an event run**, once the robots are in the frame. -/
theorem chain_ext (ho : Odd n) (h2 : ∃ i j, col i ≠ col j) (hδ : 0 < δ) {p p' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)}
    (h : Relation.ReflTransGen (Go col δ O) p p') (h0 : O p) (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s))
    (hN : Norm col (r.state N) p.1 p.2) :
    ∃ (r' : Run hn ht hp δ) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') p'.1 p'.2 ∧ O p' := by
  induction h with
  | refl => exact ⟨r, N, hG, Ext.refl r (by rw [hN.vis ho]; exact h0), hN, h0⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r₁, N₁, g₁, E₁, n₁, o₁⟩ := ih
    obtain ⟨hA, hO⟩ := hbc
    have hF₁ : Fr (r₁.state s) := by rw [E₁.old s hs]; exact hF
    obtain ⟨e, hc⟩ := cells_at h2 hδ g₁ (hs.trans E₁.le) hF₁
    rw [n₁.vis ho] at hc
    suffices H : ∃ (r' : Run hn ht hp δ) (N' : ℕ), Good r' ∧ Ext O r₁ r' N₁ N' ∧ Norm col (r'.state N') c.1 c.2 by
      obtain ⟨r₂, N₂, g₂, E₂, n₂⟩ := H
      exact ⟨r₂, N₂, g₂, E₁.trans E₂, n₂, hO⟩
    cases hA with
    | move x y i β b0 b1 => exact move_ext ho g₁ n₁ b0 b1 o₁ rfl hO
    | look x y i z Q t hy hQ hg hT =>
      obtain ⟨β, b0, b1, hz, h⟩ := hT
      obtain ⟨r₂, N₂, g₂, E₂, n₂, -⟩ := look_ext ho g₁ n₁ hy (d := (t.1, t.2 + (x i).2)) (dest_grid ho hn h2 ht hc hQ hg) b0 b1 hz h rfl o₁ hO
      exact ⟨r₂, N₂, g₂, E₂, n₂⟩

/-- Places in cells are in a frame. -/
theorem isFrame_of {p : Fin n → P} {e : Fin n ≃ Fin n} (hc : Cells (shape n 1 0 p) e) : IsFrame n 1 0 (Finset.univ.image p) :=
  Framed.isFrame (g := p) ⟨one_pos, e, fun i => ⟨hc i, hc i⟩⟩

end runs

/-! ## Five robots, two colours: the numbers and the states -/

theorem odd5 : Odd 5 := by decide

theorem five : 5 ≤ 5 := le_rfl

/-- The colours: ranks `2, 1, 1, 1, 2`; robot `2` is the leader, and robot `3` of rank `1` is the one that is called for the rank `2`. -/
def hue : Fin 5 → Fin 2 := ![1, 0, 0, 0, 1]

theorem twice : ∀ i : Fin 5, ∃ j, j ≠ i ∧ hue j = hue i := by decide

theorem two_hues : ∃ i j : Fin 5, hue i ≠ hue j := ⟨0, 1, by decide⟩

theorem card_hue : (palette hue).card = 2 := by decide

theorem rk_hue (j : Fin 5) : rk (palette hue) (hue j) = (hue j : ℕ) + 1 := by
  have : palette hue = Finset.univ := by unfold palette; decide
  rw [this]; unfold rk; revert j; decide

theorem mix_hue : ∀ f : Fin 5, f ≠ 2 → ∃ g, g ≠ 2 ∧ g ≠ f ∧ rk (palette hue) (hue g) ≠ rk (palette hue) (hue f) := by
  simp only [rk_hue]; decide

/-- The angle `π / 10` of the signals for five robots and two colours. -/
def tau : ℝ := Real.pi / 10

/-- The signal points for the column `1`: rank `1` is at `(wide, -small)`, rank `2` is at `(near, -big)`, under the height `0`. -/
def wide : ℝ := Real.cos tau / 3

@[inherit_doc wide]
def small : ℝ := Real.sin tau / 3

@[inherit_doc wide]
def near : ℝ := Real.cos (2 * tau) / 3

@[inherit_doc wide]
def big : ℝ := Real.sin (2 * tau) / 3

/-- The height of the targets of rule W: `small - big`, about `-0.093`, so that `(wide, -big)` is the signal point of rank `1` under it. -/
def dip : ℝ := small - big

theorem numbers : 1 / 4 < near ∧ near + 1 / 100 ≤ wide ∧ wide < 1 / 3 ∧ 0 < small ∧ small < big ∧ big < 1 / 3 ∧ 1 / 100 ≤ big ∧
    -(1 / 10) ≤ dip ∧ dip ≤ -(1 / 100) := by
  have hC : Real.cos (2 * tau) = (1 + √5) / 4 := by
    rw [show 2 * tau = Real.pi / 5 by unfold tau; ring]; exact Real.cos_pi_div_five
  have q1 : (2.236 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √5 < (2.2361 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have pi0 := Real.pi_pos
  have s0 : 0 < Real.sin tau := Real.sin_pos_of_pos_of_lt_pi (by unfold tau; linarith) (by unfold tau; linarith)
  have c0 : 0 < Real.cos tau := Real.cos_pos_of_mem_Ioo ⟨by unfold tau; linarith, by unfold tau; linarith⟩
  have h1 := Real.sin_two_mul tau
  have h2 := Real.cos_two_mul tau
  have h3 := Real.sin_sq_add_cos_sq tau
  set s := Real.sin tau
  set c := Real.cos tau
  have c1 : 0.951 < c := by nlinarith
  have c2 : c < 0.9512 := by nlinarith
  have s1 : 0.3089 < s := by nlinarith
  have s2 : s < 0.3091 := by nlinarith
  have b1 : 0.5875 < Real.sin (2 * tau) := by rw [h1]; nlinarith
  have b2 : Real.sin (2 * tau) < 0.5881 := by rw [h1]; nlinarith
  unfold dip near wide small big
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The columns `-2, ..., 2`. -/
def seat (j : Fin 5) : ℝ := ((j : ℕ) : ℝ) - 2

theorem seat_three : seat 3 = 1 := by unfold seat; show ((3 : ℕ) : ℝ) - 2 = 1; norm_num

/-- The signal points for the column `1`. -/
theorem sig_one (Ξ : ℝ) (k : ℕ) : sig 5 (palette hue).card 0 Ξ (seat 3) k = (Real.cos (k * tau) / 3, Ξ - Real.sin (k * tau) / 3) := by
  have ea : ang 5 2 0 1 k = k * tau := by unfold ang tau; rw [sub_zero, abs_one]; push_cast; ring
  unfold sig
  rw [card_hue, seat_three, ea, sub_zero, Real.sign_one, zero_add, one_mul]

theorem seat_far : ∀ g : Fin 5, g ≠ 2 → 1 ≤ |seat g| := by
  intro g hg
  unfold seat
  fin_cases g
  · show 1 ≤ |((0 : ℕ) : ℝ) - 2|; norm_num
  · show 1 ≤ |((1 : ℕ) : ℝ) - 2|; norm_num
  · exact absurd rfl hg
  · show 1 ≤ |((3 : ℕ) : ℝ) - 2|; norm_num
  · show 1 ≤ |((4 : ℕ) : ℝ) - 2|; norm_num

/-- The leader at `(D, 0)`, the followers in their columns on `0`; those in `T` (but robot `3`) on `dip`. -/
def olds (D : ℝ) (T : Finset (Fin 5)) : Fin 5 → ℝ × ℝ := SevenLossRun.pos seat 2 3 dip (D, 0) (seat 3, 0) T

/-- A level row with the leader at `(D, 0)`. -/
def level (D : ℝ) : Fin 5 → ℝ × ℝ := olds D ∅

/-- **The start**: a level row, the leader outside the middle at `3/5`. -/
def first : Fin 5 → ℝ × ℝ := level (3 / 5)

theorem olds_lead (D : ℝ) (T : Finset (Fin 5)) : olds D T 2 = (D, 0) := by unfold olds; exact pos_l

theorem olds_three (D : ℝ) (T : Finset (Fin 5)) : olds D T 3 = (seat 3, 0) := by unfold olds; exact pos_a (by decide)

theorem level_lead (D : ℝ) : level D 2 = (D, 0) := olds_lead D ∅

theorem level_foll (D : ℝ) {j : Fin 5} (h : j ≠ 2) : level D j = (seat j, 0) := by
  by_cases h3 : j = 3
  · rw [h3]; exact olds_three D ∅
  · exact pos_out h h3 (Finset.notMem_empty _)

theorem half_five : half 5 = 2 := by unfold half; norm_num

theorem level_cells {D : ℝ} (hD : |D| ≤ 1 / 2) : Cells (level D) (Equiv.refl _) := fun j => by
  unfold FCol
  rw [half_five]
  by_cases hj : j = 2
  · subst hj
    have e0 : (((Equiv.refl (Fin 5)) 2 : ℕ) : ℝ) - 2 = 0 := by norm_num
    refine .inl ⟨(base_odd odd5).2 e0, ?_⟩
    rw [e0, level_lead]; unfold Wide; rw [ite_eq_left rfl]
    exact hD
  · refine .inr ⟨fun h => hj ?_, by rw [level_foll D hj]; rfl⟩
    have h := (base_odd odd5).1 h
    have h : ((j : ℕ) : ℝ) = (2 : ℕ) := by push_cast; exact sub_eq_zero.1 h
    exact Fin.ext (by exact_mod_cast h)

theorem level_leads {D : ℝ} (hD : |D| ≤ 1 / 2) : Leads (level D) 0 2 := leads_of odd5 (by rw [level_lead]; exact hD)

theorem passing : |(2 / 5 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]; norm_num

theorem first_lead : first 2 = (3 / 5, 0) := level_lead _

theorem first_foll {j : Fin 5} (h : j ≠ 2) : first j = (seat j, 0) := level_foll _ h

theorem first_lt {i j : Fin 5} (h : i < j) : (first i).1 < (first j).1 := by
  have key : ∀ a b : Fin 5, a < b → ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := fun a b h => by exact_mod_cast h
  have h3 : (((2 : Fin 5) : ℕ) : ℝ) = 2 := by norm_num
  by_cases hi : i = 2
  · subst hi
    have := key _ _ h
    rw [first_lead, first_foll h.ne']
    show (3 / 5 : ℝ) < ((j : ℕ) : ℝ) - 2
    linarith
  · by_cases hj : j = 2
    · subst hj
      have := key _ _ h
      rw [first_lead, first_foll hi]
      show ((i : ℕ) : ℝ) - 2 < (3 / 5 : ℝ)
      linarith
    · have := key _ _ h
      rw [first_foll hi, first_foll hj]
      show ((i : ℕ) : ℝ) - 2 < ((j : ℕ) : ℝ) - 2
      linarith

theorem first_lt_iff {i j : Fin 5} : (first i).1 < (first j).1 ↔ i < j :=
  ⟨fun h => by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h' | h'
    · exact lt_asymm h (first_lt h')
    · rw [h'] at h; exact lt_irrefl _ h, first_lt⟩

theorem first_inj : Function.Injective (plane first) := fun i j h => by
  have h0 : (first i).1 = (first j).1 := by simpa [plane] using congrArg (fun p : P => p 0) h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h0 (first_lt h').ne
  · exact h'
  · exact absurd h0 (first_lt h').ne'

/-! ## The start: rule C -/

/-- **The start is in no frame**: the leader is farther than `1/2` from the middle. -/
theorem first_no_frame {α c : ℝ} : ¬ IsFrame 5 α c (Finset.univ.image (plane first)) := by
  rintro ⟨hα, h⟩
  have h' : ∀ i : Fin 5, ∃ j : Fin 5, FCol 5 i (((first j).1 - c) / α) := fun i => by
    obtain ⟨p, hp, hf⟩ := h i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    rw [fold_odd odd5] at hf
    unfold plane at hf; rw [pt_zero] at hf
    exact ⟨j, hf⟩
  choose f hf using h'
  have mono : ∀ i j : Fin 5, i < j → (f i : ℕ) < (f j : ℕ) := fun i j hij => by
    have h1 := (hf i).lt (by norm_num) (hf j) hij
    have h2 : (first (f i)).1 < (first (f j)).1 := by
      have := (div_lt_div_iff_of_pos_right hα).1 h1
      linarith
    exact first_lt_iff.1 h2
  have a0 := mono 0 1 (by decide)
  have a1 := mono 1 2 (by decide)
  have a2 := mono 2 3 (by decide)
  have a3 := mono 3 4 (by decide)
  have a4 := (f 4).isLt
  have f0 : f 0 = 0 := Fin.ext (by show (f 0 : ℕ) = 0; omega)
  have f2 : f 2 = 2 := Fin.ext (by show (f 2 : ℕ) = 2; omega)
  have f4 : f 4 = 4 := Fin.ext (by show (f 4 : ℕ) = 4; omega)
  have h0 := hf 0
  have h4 := hf 4
  have h2 := (hf 2).abs
  rw [f0, first_foll (by decide)] at h0
  rw [f4, first_foll (by decide)] at h4
  rw [f2, first_lead, half_five] at h2
  have k0 : (((0 : Fin 5) : ℕ) : ℝ) = 0 := by norm_num
  have k2 : (((2 : Fin 5) : ℕ) : ℝ) = 2 := by norm_num
  have k4 : (((4 : Fin 5) : ℕ) : ℝ) = 4 := by norm_num
  have e0 : (-2 - c) / α = -2 := by
    rcases h0 with ⟨hb, -⟩ | ⟨-, h0⟩
    · have := (base_odd odd5).1 hb
      rw [half_five, k0] at this; norm_num at this
    · have h0 : ((((0 : Fin 5) : ℕ) : ℝ) - 2 - c) / α = _ := h0
      rw [half_five, k0] at h0
      rw [show (-2 - c : ℝ) = 0 - 2 - c by ring, h0]; norm_num
  have e4 : (2 - c) / α = 2 := by
    rcases h4 with ⟨hb, -⟩ | ⟨-, h4⟩
    · have := (base_odd odd5).1 hb
      rw [half_five, k4] at this; norm_num at this
    · have h4 : ((((4 : Fin 5) : ℕ) : ℝ) - 2 - c) / α = _ := h4
      rw [half_five, k4] at h4
      rw [show (2 - c : ℝ) = 4 - 2 - c by ring, h4]; norm_num
  rw [div_eq_iff hα.ne'] at e0 e4
  have c0 : c = 0 := by linarith
  have α1 : α = 1 := by linarith
  rw [k2, c0, α1] at h2
  have h2 : |((3 : ℝ) / 5 - 0) / 1 - (2 - 2)| ≤ 1 / 2 := h2
  rw [show ((3 : ℝ) / 5 - 0) / 1 - (2 - 2) = 3 / 5 by norm_num, abs_of_pos (by norm_num)] at h2
  norm_num at h2

theorem first_left : leftOf (Finset.univ.image (plane first)) (plane first 2 0) = 2 := by
  unfold leftOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ first_inj]
  have e : (Finset.univ.filter fun j : Fin 5 => plane first j 0 < plane first 2 0) = {0, 1} := by
    ext j
    rw [Finset.mem_filter]
    have : plane first j 0 < plane first 2 0 ↔ j < 2 := by unfold plane; rw [pt_zero, pt_zero]; exact first_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

theorem first_right : rightOf (Finset.univ.image (plane first)) (plane first 2 0) = 2 := by
  unfold rightOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ first_inj]
  have e : (Finset.univ.filter fun j : Fin 5 => plane first 2 0 < plane first j 0) = {3, 4} := by
    ext j
    rw [Finset.mem_filter]
    have : plane first 2 0 < plane first j 0 ↔ 2 < j := by unfold plane; rw [pt_zero, pt_zero]; exact first_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

/-- **Rule C at the start**: the leader has two robots on each side, so its place is the middle; no robot is on its way. -/
theorem first_dest : worldDest 1 (plane first 2) (othersOf (fun j => (plane first j, hue j)) 2) = pt 0 0 := by
  have hv := Two.viewOf (c := hue) first_inj twice 2
  have hsc := scene_of_world (World five twice first_inj).2 (p := plane first) first_inj (2 : Fin 5)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane first 2) (othersOf (fun j => (plane first j, hue j)) 2) (pt 0 0)
  set O := othersOf (fun j => (plane first j, hue j)) 2
  have hO : O.card + 1 = 5 := hv.card
  have mO : ∀ j : Fin 5, j ≠ 2 → (plane first j, hue j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨hue 0, Finset.mem_image.2 ⟨_, mO 0 (by decide), rfl⟩, hue 1, Finset.mem_image.2 ⟨_, mO 1 (by decide), rfl⟩, by decide⟩
  have hS : pos (plane first 2) O = Finset.univ.image (plane first) := hv.pos_eq
  have p0 : ∀ j, plane first j 0 = (first j).1 := fun j => pt_zero _ _
  have p1 : ∀ j, plane first j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 2
    · rw [hj, first_lead]
    · rw [first_foll hj]
  have f0 : (first 0).1 = -2 := by rw [first_foll (by decide)]; show (((0 : Fin 5) : ℕ) : ℝ) - 2 = -2; norm_num
  have f4 : (first 4).1 = 2 := by rw [first_foll (by decide)]; show (((4 : Fin 5) : ℕ) : ℝ) - 2 = 2; norm_num
  have mS : ∀ j, plane first j ∈ pos (plane first 2) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (first_lt h').ne h
    · exact hne (by rw [h'])
    · exact (first_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 2).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact first_no_frame h
  · refine ⟨by rw [pt_one, p1], plane first 0, mS 0, plane first 4, mS 4, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (first_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 4 with rfl | h
        · exact le_rfl
        · exact (first_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 4 := fun k => h (Fin.ext k)
            show (j : ℕ) < 4; omega)).le
    · unfold IsSpot
      rw [hS, first_left, first_right, p0, p0, f0, f4]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane first j 0 - plane first 2 0) * (plane first j 0 - 0) ≤ 0 := h
      rw [p0, p0, first_foll hj, first_lead] at h
      have h : (seat j - 3 / 5) * (seat j - 0) ≤ 0 := h
      have hs := seat_far j hj
      rcases le_abs.1 hs with h1 | h1 <;> nlinarith

/-! ## The two runs -/

/-- **Rule W for one follower**, while the leader passes `(2/5, 0)`: it gets the destination `-1/10` and is stopped at `dip`. -/
theorem wait_look {q D : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) {i : Fin 5} (h2 : i ≠ 2) (h3 : i ≠ 3) {T : Finset (Fin 5)} (hT : i ∉ T) :
    Act hue q (level (2 / 5), olds D T) (level (2 / 5), olds D (insert i T)) := by
  obtain ⟨-, -, -, -, -, -, -, z1, z2⟩ := numbers
  have hc := level_cells passing
  have hl := level_leads passing
  have xi := level_foll (2 / 5) h2
  have inn : ∀ {f}, Inner 5 (level (2 / 5) f).1 ↔ f ≠ 2 := inner_ne odd5 five hc hl
  obtain ⟨Q, hQ⟩ := sight_ex (level (2 / 5)) hue i (level (2 / 5) i).2
  have hv := view_pts hQ
  have hwt : WaitX (level (2 / 5)) (0 + (level (2 / 5) i).2) := by
    rw [xi]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd odd5).1 h.1
      obtain rfl := lead_one five hc h hl
      rw [level_lead, offs_mid]
      exact ⟨abs_of_pos (by norm_num), by norm_num⟩
    · rw [level_foll _ (inn.1 hf)]; norm_num
  have hwt := (waitAt_iff hv).2 hwt
  have hs : GridStep 1 5 (palette hue) Q (level (2 / 5) i).1 ((level (2 / 5) i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨inn.2 h2, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hv).1 h
    have a1 := h1 0 (inn.2 (by decide))
    have a2 := (h2 0 2 hl).2
    rw [level_foll _ (by decide)] at a1
    rw [level_lead, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(2 / 5 : ℝ)| / 4 := a2
    rw [abs_of_pos (by norm_num)] at a2
    linarith
  have hy : olds D T i = level (2 / 5) i := by rw [xi]; exact pos_out h2 h3 hT
  refine look_act hy hQ hs (upd_o h2 h3).symm ?_
  rw [xi]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := dip) (by norm_num) (by linarith) (by linarith) hq.1 (by linarith [hq.2])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + dip) = (seat i, dip) from by rw [zero_add]] at this

/-- The looks by rule W of the followers in `S`; the leader is on its way from `(2/5, 0)` to `(D, 0)`. -/
theorem wait_looks {q : ℝ} (D : ℝ) (hq : 0 ≤ q ∧ q ≤ 1 / 100) (S : Finset (Fin 5)) :
    Relation.ReflTransGen (Go hue q fun p => p.1 = level (2 / 5) ∧ p.2 2 = (D, 0)) (level (2 / 5), level D) (level (2 / 5), olds D S) := by
  induction S using Finset.induction_on with
  | empty => exact .refl
  | insert i S hi ih =>
    by_cases h : i = 2 ∨ i = 3
    · have e1 : olds D (insert i S) = olds D S := pos_skip h
      rw [e1]; exact ih
    · exact ih.tail ⟨wait_look hq (fun k => h (.inl k)) (fun k => h (.inr k)) hi, rfl, olds_lead D (insert i S)⟩

section final

variable {δ : ℝ}

/-- The event runs from the start `first`. -/
abbrev Runs (δ : ℝ) := Run five twice first_inj δ

/-- **The first part of the runs**: the leader goes from `3/5` to `(D, 0)`; it is at `2/5` from the time `N₂` to the time `N₃`, and then the
followers in `T` (but robot `3`) have targets at `dip`; it is at `(D, 0)` at the time `N₄`. -/
structure Opened (r : Runs δ) (D : ℝ) (T : Finset (Fin 5)) (N₂ N₃ N₄ : ℕ) : Prop where
  le₁ : N₂ ≤ N₃
  le₂ : N₃ ≤ N₄
  one : ∀ k ≤ N₂, (vis (r.state k)).1 = first ∨ vis (r.state k) = (level (2 / 5), level D)
  two : ∀ k, N₂ ≤ k → k ≤ N₃ → (vis (r.state k)).1 = level (2 / 5) ∧ (vis (r.state k)).2 2 = (D, 0)
  start : vis (r.state N₂) = (level (2 / 5), level D)
  aims : vis (r.state N₃) = (level (2 / 5), olds D T)
  three : ∀ k, N₃ ≤ k → k ≤ N₄ → vis (r.state k) = (level (2 / 5), olds D T) ∨ vis (r.state k) = (level D, olds D T)
  stop : vis (r.state N₄) = (level D, olds D T)

theorem Opened.congr {r r' : Runs δ} {D : ℝ} {T : Finset (Fin 5)} {N₂ N₃ N₄ : ℕ} (h : Opened r D T N₂ N₃ N₄)
    (e : ∀ k ≤ N₄, r'.state k = r.state k) : Opened r' D T N₂ N₃ N₄ := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨a, b, fun k hk => ?_, fun k k1 k2 => ?_, ?_, ?_, fun k k1 k2 => ?_, ?_⟩
  · rw [e k (by omega)]; exact h1 k hk
  · rw [e k (by omega)]; exact h2 k k1 k2
  · rw [e _ (by omega)]; exact h3
  · rw [e _ b]; exact h4
  · rw [e k k2]; exact h5 k k1 k2
  · rw [e _ le_rfl]; exact h6

/-- **There is a run with such a first part** from idle robots, for every place `D` of the leader between `0` and `1/3`. -/
theorem opened_ex (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) {D : ℝ} (D0 : 0 ≤ D) (D1 : D < 1 / 3) (T : Finset (Fin 5)) :
    ∃ (r : Runs δ) (N₂ N₃ N₄ : ℕ), SevenOddLoose.Good r ∧ Opened r D T N₂ N₃ N₄ ∧ Norm hue (r.state N₄) (level D) (olds D T) ∧ Fr (r.state N₂) := by
  obtain ⟨r₀, g₀, m₀⟩ := init (x₀ := first) five twice δ first_inj
  have den : 0 < 3 / 5 - D := by linarith
  have ez : ((D, (0 : ℝ)) : ℝ × ℝ) = partWay (first 2) (0, 0) (1 - 5 / 3 * D) := by
    rw [first_lead]; unfold partWay
    exact Prod.ext (by simp only; ring) (by simp)
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := fun p => p.1 = first ∨ p = (level (2 / 5), level D)) odd5 g₀ m₀ (i := 2) (d := (0, 0)) rfl
    first_dest (β := 1 - 5 / 3 * D) (by linarith) (by linarith) ez (.inr (by
      rw [first_lead]; unfold Six.Service.sqDist
      show δ ^ 2 ≤ (D - 3 / 5) ^ 2 + (0 - 0) ^ 2
      nlinarith)) (y' := level D) upd_l (.inl rfl) (.inl rfl)
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := fun p => p.1 = first ∨ p = (level (2 / 5), level D)) (i := 2) (β := 1 / 5 / (3 / 5 - D)) odd5 g₁ m₁
    (by positivity) ((div_le_one den).2 (by linarith)) (.inl rfl) (x' := level (2 / 5)) (by
      have := div_mul_cancel₀ (1 / 5 : ℝ) den.ne'
      have e : partWay (first 2) (level D 2) (1 / 5 / (3 / 5 - D)) = (2 / 5, 0) := by
        rw [first_lead, level_lead]; unfold partWay
        refine Prod.ext ?_ (by simp)
        simp only
        linear_combination -this
      rw [e]; exact upd_l) (.inr rfl)
  have aD : |D| ≤ 1 / 2 := by rw [abs_of_nonneg D0]; linarith
  have F₂ : Fr (r₂.state N₂) := fr_of (m₂.vis odd5) (level_cells passing) (level_cells aD)
  obtain ⟨r₃, N₃, g₃, E₃, m₃, -⟩ := chain_ext odd5 two_hues h0 (wait_looks D ⟨h0.le, h1⟩ T) ⟨rfl, level_lead D⟩ g₂ le_rfl F₂ m₂
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := move_ext (O := fun p => p = (level (2 / 5), olds D T) ∨ p = (level D, olds D T)) (i := 2) (β := 1) odd5 g₃ m₃
    zero_le_one le_rfl (.inl rfl) (x' := level D) (by
      have e : partWay (level (2 / 5) 2) (olds D T 2) 1 = (D, 0) := by
        rw [olds_lead]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [e]; exact upd_l) (.inr rfl)
  have E := E₁.trans E₂
  have i3 := E₃.le
  have i4 := E₄.le
  have s₃ : ∀ k ≤ N₃, r₄.state k = r₃.state k := E₄.old
  have s₂ : ∀ k ≤ N₂, r₄.state k = r₂.state k := fun k hk => (s₃ k (hk.trans i3)).trans (E₃.old k hk)
  refine ⟨r₄, N₂, N₃, N₄, g₄, ⟨i3, i4, fun k hk => ?_, fun k k1 k2 => ?_, ?_, ?_, E₄.ok, m₄.vis odd5⟩, m₄, by rw [s₂ _ le_rfl]; exact F₂⟩
  · rw [s₂ k hk]; exact E.ok k (Nat.zero_le k) hk
  · rw [s₃ k k2]; exact E₃.ok k k1 k2
  · rw [s₂ _ le_rfl]; exact m₂.vis odd5
  · rw [s₃ _ le_rfl]; exact m₃.vis odd5

/-- **What the first part gives**: a time `s` with `Entry`, the row at the height `0`; the crossing of `2/5` with an old target; the first
`Dropped` row is the one with the leader at `(D, 0)`. -/
theorem Opened.entry {r : Runs δ} {D : ℝ} {T : Finset (Fin 5)} {N₂ N₃ N₄ : ℕ} (h : Opened r D T N₂ N₃ N₄) (h0 : 0 < δ)
    (hr : EAdmitted (axesAt δ) (World five twice first_inj).1 r) (D0 : 0 ≤ D) (D1 : D < 1 / 3) (hT : (0 : Fin 5) ∈ T) :
    ∃ s ≤ N₂, Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ Leads (placesAt r 1 0 s) 0 (2 : Fin 5) ∧ (∃ t, OldWait r 1 0 s (2 : Fin 5) t) ∧
      Dropped r 1 0 0 N₄ ∧ ∀ t, s ≤ t → t ≤ N₄ → Dropped r 1 0 0 t → vis (r.state t) = (level D, olds D T) := by
  obtain ⟨i3, i4, H1, H2, H3, H4, H5, H6⟩ := h
  obtain ⟨-, -, -, -, -, -, -, z1, z2⟩ := numbers
  have aD : |D| ≤ 1 / 2 := by rw [abs_of_nonneg D0]; linarith
  have isF : ∀ t, vis (r.state t) = (level (2 / 5), level D) → IsFrame 5 1 0 (Finset.univ.image (r.posAt t)) := fun t ht =>
    isFrame_of (e := Equiv.refl _) (by
      have : shape 5 1 0 (r.posAt t) = level (2 / 5) := congrArg Prod.fst ht
      rw [this]; exact level_cells passing)
  have noF : ∀ t, (vis (r.state t)).1 = first → ∀ α c, ¬ IsFrame 5 α c (Finset.univ.image (r.posAt t)) := fun t ht α c => by
    have e : r.posAt t = plane first := (plane_shape odd5 (r.posAt t)).symm.trans (congrArg plane ht)
    rw [e]; exact first_no_frame
  obtain ⟨s, sN, ⟨α, c, hs⟩, hmin⟩ := first_frame (r := r) ⟨1, 0, isF N₂ H3⟩
  have Vs : vis (r.state s) = (level (2 / 5), level D) := (H1 s sN).resolve_left fun h => noF s h α c hs
  have s0 : s ≠ 0 := by
    rintro rfl
    have h1 : (vis (r.state 0)).1 = first := by
      have e : r.posAt 0 = plane first := start_at hr
      show shape 5 1 0 (r.posAt 0) = first
      rw [e]; exact shape_plane odd5 first
    exact noF 0 h1 α c hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have hF := isF _ Vs
  have hE : Entry r 1 0 (d + 1) := ⟨hmin, p2_enter δ h0 _ r hr five two_hues 1 0 _ hF,
    enterRow δ h0 _ r hr five two_hues 1 0 d (fun u hu => hmin u (by omega)) hF, spacing δ h0 _ r hr five two_hues 1 0 _ hmin hF⟩
  have all : ∀ t, d + 1 ≤ t → t ≤ N₂ → vis (r.state t) = (level (2 / 5), level D) := fun t h1 h2 => (H1 t h2).resolve_left fun h =>
    noF t h 1 0 (p2_frame δ h0 _ r hr five two_hues 1 0 _ hE.framed t h1).isFrame
  have pass : ∀ t, d + 1 ≤ t → t ≤ N₃ → (vis (r.state t)).1 = level (2 / 5) ∧ (vis (r.state t)).2 2 = (D, 0) := fun t h1 h2 => by
    rcases Nat.lt_or_ge N₂ t with h | h
    · exact H2 t h.le h2
    · rw [all t h1 h]; exact ⟨rfl, level_lead D⟩
  have l25 := level_leads passing
  have lD := level_leads aD
  refine ⟨d + 1, sN, hE, fun i => ?_, ?_, ?_, ?_, fun t h1 h2 hd => ?_⟩
  · have e : (r.posAt (d + 1) i 1 - 0) / 1 = (level (2 / 5) i).2 := congrArg Prod.snd (congrFun (congrArg Prod.fst Vs) i)
    have : (level (2 / 5) i).2 = 0 := by
      by_cases hi : i = 2
      · rw [hi, level_lead]
      · rw [level_foll _ hi]
    rw [this, sub_zero] at e; exact e
  · show Leads (vis (r.state (d + 1))).1 0 2
    rw [Vs]; exact l25
  · -- the first change of the target of robot `0`
    by_contra hno
    have key : ∀ t, N₂ ≤ t → t ≤ N₃ → (vis (r.state t)).2 0 = (seat 0, 0) := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [H3]; exact level_foll D (j := 0) (by decide)
      | succ t ht ih =>
        intro h2
        by_contra hne
        refine hno ⟨t, by omega, fun t' h3 h4 h => ?_, ?_, (0 : Fin 5), by decide, fun h => hne (Eq.trans h (ih (by omega)))⟩
        · obtain ⟨e1, e2⟩ := pass t' h3 (by omega)
          have h : (vis (r.state t')).2 2 = (vis (r.state t')).1 2 := h
          rw [e1, e2, level_lead] at h
          have := congrArg Prod.fst h
          simp only at this; linarith
        · show |((vis (r.state t)).1 2).1| = 2 / 5
          rw [(pass t (by omega) (by omega)).1, level_lead]; exact abs_of_pos (by norm_num)
    have h1 := key N₃ i3 le_rfl
    rw [H4] at h1
    have h2 : olds D T 0 = (seat 0, dip) := pos_in (by decide) (by decide) hT
    have h1 : olds D T 0 = (seat 0, 0) := h1
    rw [h2] at h1
    have := congrArg Prod.snd h1
    simp only at this; linarith
  · have hd : SevenRowRest.Drop (level D) (olds D T) 0 := by
      refine ⟨fun l h => ?_, fun f hf => ?_⟩
      · obtain rfl := lead_one five (level_cells aD) h lD
        rw [level_lead, olds_lead]; exact ⟨rfl, rfl⟩
      · have hne : f ≠ 2 := (inner_ne odd5 five (level_cells aD) lD).1 hf
        rw [level_foll D hne]
        by_cases h3 : f = 3
        · have a2 := olds_three D T
          rw [h3, a2]; norm_num
        · have a2 : olds D T f = (seat f, if f ∈ T then dip else 0) := pos_o hne h3
          rw [a2]
          show (0 : ℝ) - 1 / 10 ≤ (if f ∈ T then dip else 0) ∧ (if f ∈ T then dip else 0) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0
          split_ifs
          · exact ⟨by linarith, by linarith, le_rfl⟩
          · norm_num
    show SevenRowRest.Drop (vis (r.state N₄)).1 (vis (r.state N₄)).2 0 ∧ ∀ l, Leads (vis (r.state N₄)).1 0 l →
      (vis (r.state N₄)).2 l = (vis (r.state N₄)).1 l ∧ |((vis (r.state N₄)).1 l).1| < 2 / 5
    rw [H6]
    refine ⟨hd, fun l h => ?_⟩
    obtain rfl := lead_one five (level_cells aD) h lD
    show olds D T 2 = level D 2 ∧ |(level D 2).1| < 2 / 5
    rw [olds_lead, level_lead]; exact ⟨rfl, by show |D| < _; rw [abs_of_nonneg D0]; linarith⟩
  · have no : (vis (r.state t)).1 ≠ level (2 / 5) := fun e => by
      have h := (hd.2 (2 : Fin 5) (by show Leads (vis (r.state t)).1 0 2; rw [e]; exact l25)).2
      have h : |((vis (r.state t)).1 2).1| < 2 / 5 := h
      rw [e, level_lead] at h
      have h : |(2 / 5 : ℝ)| < 2 / 5 := h
      rw [abs_of_pos (by norm_num)] at h; exact lt_irrefl _ h
    rcases Nat.lt_or_ge N₃ t with h | h
    · exact (H5 t h.le h2).resolve_left fun e => no (by rw [e])
    · exact absurd (pass t h1 h).1 no

/-- **A state `Held` with a crowd in an admitted run** (`n = 5`, two colours, `δ ≤ 1/100` of the spacing).  The leader goes from `3/5` to the middle and
only robot `0` looks while it is at `2/5`.  When the leader arrives, robot `0` has an old target below the row, and the robots `1`, `3`, `4`, of both
colours, rest on the row.  All hypotheses of `heldEnds_crowd` hold, and `soon_of_crowd` gives its end within six epochs. -/
theorem crowd_run (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World five twice first_inj).1 r ∧ ∃ s t₁, s ≤ t₁ ∧ Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧
      SevenOddEnter.Held r 1 0 0 s t₁ (2 : Fin 5) ∧ Dropped r 1 0 0 t₁ ∧ SevenOddHeld.Crowd r 1 0 0 t₁ ∧
      ∃ T, r.EpochsBetween 6 t₁ T ∧ SevenOddEnter.Soon r 1 0 (0 * 1) t₁ T := by
  obtain ⟨-, -, -, -, -, -, -, z1, z2⟩ := numbers
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, -, -⟩ := opened_ex h0 h1 le_rfl (by norm_num : (0 : ℝ) < 1 / 3) {0}
  obtain ⟨r, hr, st, -⟩ := fair_run g₁ N₄
  have O := O₁.congr st
  obtain ⟨s, sN, hE, hρ, hl, hw, hD, -⟩ := O.entry h0 hr le_rfl (by norm_num) (Finset.mem_singleton_self _)
  have i1 : s ≤ N₄ := sN.trans (O.le₁.trans O.le₂)
  have V := O.stop
  have a0 : |(0 : ℝ)| ≤ 1 / 2 := by rw [abs_zero]; norm_num
  have hC : SevenOddHeld.Crowd r 1 0 0 N₄ := by
    refine ⟨fun a : Fin 5 => a ≠ 2 ∧ a ≠ 0, ⟨(1 : Fin 5), (3 : Fin 5), (4 : Fin 5), by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨(1 : Fin 5), (4 : Fin 5), by decide, by decide, by show hue 1 ≠ hue 4; decide⟩, fun a ha => ?_⟩
    show Inner 5 ((vis (r.state N₄)).1 a).1 ∧ (vis (r.state N₄)).2 a = (vis (r.state N₄)).1 a ∧ ((vis (r.state N₄)).1 a).2 = 0
    rw [V]
    have e1 : level 0 a = (seat a, 0) := level_foll 0 ha.1
    have e2 : olds 0 {0} a = (seat a, 0) := by
      by_cases h3 : a = 3
      · rw [h3]; exact olds_three 0 _
      · exact pos_out ha.1 h3 (by rw [Finset.mem_singleton]; exact ha.2)
    exact ⟨(inner_ne odd5 five (level_cells a0) (level_leads a0)).2 ha.1, e2.trans e1.symm, by show (level 0 a).2 = 0; rw [e1]⟩
  have hH : SevenOddEnter.Held r 1 0 0 s N₄ (2 : Fin 5) := by
    refine ⟨hl, hw, ⟨N₄, i1, le_rfl, hD, .inl ⟨?_, rfl⟩⟩, (0 : Fin 5), by decide, ?_⟩
    · show ((vis (r.state N₄)).1 2).1 = 0
      rw [V]; show (level 0 2).1 = 0; rw [level_lead]
    · show (vis (r.state N₄)).2 0 ≠ (vis (r.state N₄)).1 0
      rw [V]
      have e1 : level 0 0 = (seat 0, 0) := level_foll 0 (by decide)
      have e2 : olds 0 {0} 0 = (seat 0, dip) := pos_in (by decide) (by decide) (Finset.mem_singleton_self _)
      show olds 0 {0} 0 ≠ level 0 0
      rw [e1, e2]; intro h
      have := congrArg Prod.snd h
      simp only at this; linarith
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 6 N₄
  exact ⟨r, hr, s, N₄, i1, hE, hρ, hH, hD, hC, T, hT,
    SevenOddHeld.soon_of_crowd h0 hr odd5 five two_hues (p2_frame δ h0 _ r hr five two_hues 1 0 s hE.framed N₄ i1) hD hC hT⟩

/-- **The leader serves again while a wrong call is pending: an admitted run** (`n = 5`, two colours, `δ ≤ 1/100` of the spacing, idle start in no
frame).  The time `s` has `Entry`, `t₁` is the time of `Held`, and no `Dropped` row from `s` to `t₁` has a crowd: these are the hypotheses of `LooseEnds`.
At `t₀` the row is `Dropped` and robot `3` rests on it.  At `k ≥ t₁` the leader has a good *Look* and gets the target `(0, dip)`, the start of a
round; the other followers are on `dip`, and robot `3`, of rank `1`, is on its right row under `dip`, but its target is the row of rank `2` under `0`.
At `t₂` the round is over: the leader is on the signal point of `f`, and `f` has come to its row; robot `3` was pending all the time.  At `t₃` robot `3`
is below its right row, and all robots rest. -/
theorem call_while_pending (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World five twice first_inj).1 r ∧ ∃ s t₀ t₁ k t₂ t₃, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ k ∧ k < t₂ ∧ t₂ ≤ t₃ ∧
      Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (2 : Fin 5) ∧
      (∀ t, s ≤ t → t ≤ t₁ → Dropped r 1 0 0 t → ¬ SevenOddHeld.Crowd r 1 0 0 t) ∧
      (Dropped r 1 0 0 t₀ ∧ placesAt r 1 0 t₀ (3 : Fin 5) = (1, 0) ∧ aimsAt r 1 0 t₀ (3 : Fin 5) = (1, 0)) ∧
      (r.Looks k (2 : Fin 5) ∧ SevenRowRest.Good r 1 0 k (2 : Fin 5) ∧ aimsAt r 1 0 (k + 1) (2 : Fin 5) = (0, dip)) ∧
      (∀ g : Fin 5, g ≠ 2 → g ≠ 3 → placesAt r 1 0 k g = (seat g, dip)) ∧
      (∀ t, k ≤ t → t ≤ t₂ → placesAt r 1 0 t (3 : Fin 5) = (1, rowOf hue dip 3) ∧ aimsAt r 1 0 t (3 : Fin 5) = (1, row 0 2)) ∧
      (∃ f : Fin 5, f ≠ 2 ∧ f ≠ 3 ∧ placesAt r 1 0 t₂ (2 : Fin 5) = signalFor hue (placesAt r 1 0 t₂) 0 dip f ∧
        placesAt r 1 0 t₂ f = (seat f, rowOf hue dip f)) ∧
      placesAt r 1 0 t₃ (3 : Fin 5) = (1, row 0 2) ∧ row 0 2 < rowOf hue dip 3 ∧ SevenOddEnter.Rests r t₃ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, z1, z2⟩ := numbers
  have near3 : near < 1 / 3 := by linarith
  have aN : |near| ≤ 1 / 2 := by rw [abs_of_pos (by linarith)]; linarith
  have aW : |wide| ≤ 1 / 2 := by rw [abs_of_pos (by linarith)]; linarith
  have r3 : rk (palette hue) (hue 3) = 1 := by rw [rk_hue]; rfl
  have hown : ∀ Ξ, sig 5 (palette hue).card 0 Ξ (seat 3) (rk (palette hue) (hue 3)) = (wide, Ξ - small) := fun Ξ => by
    rw [r3, sig_one]; unfold wide small; push_cast; rw [one_mul]
  have hsig : sig 5 (palette hue).card 0 0 (seat 3) 2 = (near, 0 - big) := by rw [sig_one]; unfold near big; push_cast; rfl
  have hnear : ∀ g : Fin 5, g ≠ 2 → g ≠ 3 → |seat 3| ≤ |seat g| := fun g hg _ => by rw [seat_three, abs_one]; exact seat_far g hg
  have lt3 : row 0 2 < rowOf hue dip 3 := by unfold rowOf; rw [r3]; unfold row; push_cast; linarith
  -- the first part, and the wrong call
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1 (by linarith : 0 ≤ near) near3 Finset.univ
  have call := dip_call (l := 2) (a := 3) (f := 0) (g := 4) (u := seat) (Z := dip) (col := hue) (q := δ) (r := 2) (e := Equiv.refl _) odd5 five (by decide)
    (by linarith) (by linarith : near < wide) n3 n4 n5 n6 rfl hsig (hown 0) (by rw [r3]; norm_num) (by rw [card_hue]) (level_cells aN) hnear
    ⟨1, by decide, by decide, by rw [rk_hue]; decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
    ⟨h0.le, by linarith, by linarith, by linarith⟩
  have d0 : Dip 2 3 (level near, olds near Finset.univ) := dip_pos (by linarith) (.inl ⟨0, by decide, by decide, Finset.notMem_empty _⟩)
  have iN := O₁.le₁.trans O₁.le₂
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd5 two_hues h0 call d0 g₁ iN F₁ m₁
  have F₂ : Fr (r₂.state N₂) := by rw [E₂.old _ iN]; exact F₁
  -- the state between two rounds
  set xc := SevenLossRun.pos seat 2 3 dip (wide, -big) (seat 3, rowOf hue dip 3) Finset.univ with hxc
  set yc := SevenLossRun.pos seat 2 3 dip (wide, -big) (seat 3, row 0 2) Finset.univ with hyc
  have x2 : xc 2 = (wide, -big) := pos_l
  have x3 : xc 3 = (seat 3, rowOf hue dip 3) := pos_a (by decide)
  have xo : ∀ g, g ≠ 2 → g ≠ 3 → xc g = (seat g, dip) := fun g h h' => pos_in h h' (Finset.mem_univ _)
  have hcc : Cells xc (Equiv.refl _) := cells_pos (L := (near, 0)) (A := (seat 3, 0)) (T := ∅) (L' := (wide, -big)) (A' := (seat 3, rowOf hue dip 3)) five (by decide) (level_cells aN) (level_leads aN) aW rfl _
  have hH : SevenLossRun.Held hue (Equiv.refl _) 2 3 dip (seat 3, row 0 2) seat xc yc 3 := by
    refine ⟨hcc, leads_of odd5 (by rw [x2]; exact aW), by decide, ?_, by rw [x3], fun f hf hlt => ?_, fun f hf => ?_, fun f hf => ?_, pos_a (by decide),
      by rw [x3], fun f hf => ?_⟩
    · unfold signalFor
      rw [x2, x3, hown]; unfold dip; exact Prod.ext rfl (by simp only; ring)
    · by_cases h : f = 3
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [xo f hf h, x3] at hlt; exact absurd hlt (not_lt.2 (hnear f hf h))
    · by_cases h : f = 3
      · rw [h, x3]; exact .inr rfl
      · rw [xo f hf h]; exact .inl rfl
    · by_cases h : f = 2
      · rw [h, x2]; exact pos_l
      · rw [xo f h hf]; exact pos_in h hf (Finset.mem_univ _)
    · by_cases h : f = 3
      · rw [h, x3]
      · rw [xo f hf h]
  obtain ⟨⟨Q, t, hQ, ht, et⟩, snd, f, x', y', hf, hf3, -, R, e2, ef, eo, y3, ey⟩ := round_again hH odd5 five (by decide) twice mix_hue
    ⟨0, by decide, by rw [xo 0 (by decide) (by decide)]; unfold rowOf row; intro h; simp only at h
                      have := Nat.cast_nonneg (α := ℝ) (rk (palette hue) (hue 0)); linarith⟩ δ
  -- the second service starts
  have go2 := dest_grid odd5 five two_hues twice hcc hQ ht
  have e01 : t.1 = 0 := congrArg Prod.fst et
  have e02 : t.2 + (xc 2).2 = dip := congrArg Prod.snd et
  rw [e01, e02] at go2
  have old3 : Function.update yc 2 (0, dip) 3 = (seat 3, row 0 2) := (Function.update_of_ne (by decide) _ _).trans hH.old
  obtain ⟨r₃, N₆, g₃, E₃, m₃, k, k1, k2, kL, kv, kv', kb, ka⟩ := look_ext (O := fun p => p.1 3 = xc 3 ∧ p.2 3 = (seat 3, row 0 2)) (i := 2) (z := (0, dip)) (d := (0, dip))
    (β := 1) odd5 g₂ m₂ (hH.rest 2 (by decide)) go2 zero_le_one le_rfl
    (by unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) rfl ⟨rfl, hH.old⟩
    ⟨rfl, old3⟩
  have i₅ : N₂ ≤ N₅ := iN.trans E₂.le
  have F₃ : Fr (r₃.state N₂) := by rw [E₃.old _ i₅]; exact F₂
  obtain ⟨r₄, N₇, g₄, E₄, m₄, -⟩ := chain_ext odd5 two_hues h0 R ⟨rfl, old3⟩ g₃ (i₅.trans E₃.le) F₃ m₃
  -- the wrong move ends
  have x'3 : x' 3 = xc 3 := eo 3 (by decide) hf3.symm
  obtain ⟨r₅, N₈, g₅, E₅, m₅⟩ := move_ext (O := fun _ => True) (i := 3) (β := 1) odd5 g₄ m₄ zero_le_one le_rfl trivial
    (x' := Function.update x' 3 (y' 3)) (by congr 1; unfold partWay; exact Prod.ext (by simp) (by simp)) trivial
  obtain ⟨r, hr, st, ev⟩ := fair_run g₅ N₈
  have j4 := E₂.le
  have j5 := E₃.le
  have j6 := E₄.le
  have j7 := E₅.le
  have s4 : ∀ t ≤ N₇, r.state t = r₄.state t := fun t h => (st t (h.trans j7)).trans (E₅.old t h)
  have s3 : ∀ t ≤ N₆, r.state t = r₃.state t := fun t h => (s4 t (h.trans j6)).trans (E₄.old t h)
  have s2 : ∀ t ≤ N₅, r.state t = r₂.state t := fun t h => (s3 t (h.trans j5)).trans (E₃.old t h)
  have s1 : ∀ t ≤ N₄, r.state t = r₁.state t := fun t h => (s2 t (h.trans j4)).trans (E₂.old t h)
  have O := O₁.congr s1
  obtain ⟨s, sN, hE, hρ, hl, hw, hD, hd⟩ := O.entry h0 hr (by linarith) near3 (Finset.mem_univ _)
  have i1 : s ≤ N₄ := sN.trans iN
  have looks : r.Looks k (2 : Fin 5) :=
    ⟨(ev k (by omega)).trans ((E₅.evs k (by omega)).trans ((E₄.evs k k2).trans kL.1)), by rw [s3 k k2.le]; exact kL.2⟩
  have Vk : vis (r.state k) = (xc, yc) := by rw [s3 k k2.le]; exact kv
  have good : SevenRowRest.Good r 1 0 k (2 : Fin 5) := ⟨.inl looks, .inr (by
    show SevenMixed.Snd hue (vis (r.state k)).1 2
    rw [Vk]; exact snd)⟩
  have hx : ∃ t, N₄ ≤ t ∧ SevenRowRest.Good r 1 0 t (2 : Fin 5) := ⟨k, by omega, good⟩
  obtain ⟨p1, p2⟩ := Nat.find_spec hx
  have p3 : Nat.find hx ≤ k := Nat.find_min' hx ⟨by omega, good⟩
  have p4 : ∀ t, N₄ ≤ t → t < Nat.find hx → ¬ SevenRowRest.Good r 1 0 t (2 : Fin 5) := fun t h h' hG => Nat.find_min hx h' ⟨h, hG⟩
  generalize Nat.find hx = t₁ at p1 p2 p3 p4
  -- no crowd, and a pending move
  have dk : Dip 2 3 (xc, yc) := d2
  have dips : ∀ t, N₄ ≤ t → t ≤ k → Dip 2 3 (vis (r.state t)) := fun t h h' => by
    rcases Nat.lt_or_ge N₅ t with h2 | h2
    · rw [s3 t (h'.trans k2.le), kb t h2.le h']; exact dk
    · rw [s2 t h2]; exact E₂.ok t h h2
  have noC : ∀ t, Dip 2 3 (vis (r.state t)) → ¬ SevenOddHeld.Crowd r 1 0 0 t := by
    rintro t ⟨hdip, -⟩ ⟨A, ⟨a, b, d, ha, hb, hd', ab, ad, bd⟩, -, hA⟩
    have only : ∀ j : Fin 5, A j → j = 2 ∨ j = 3 := fun j hj => by
      obtain ⟨-, q2, q3⟩ := hA j hj
      by_contra h
      have q4 : ((vis (r.state t)).2 j).2 = 0 := (congrArg Prod.snd q2).trans q3
      exact (hdip j (fun k => h (.inl k)) (fun k => h (.inr k))).ne q4
    rcases only a ha with h1 | h1 <;> rcases only b hb with h2 | h2 <;> rcases only d hd' with h3 | h3
    · exact ab (h1.trans h2.symm)
    · exact ab (h1.trans h2.symm)
    · exact ad (h1.trans h3.symm)
    · exact bd (h2.trans h3.symm)
    · exact bd (h2.trans h3.symm)
    · exact ad (h1.trans h3.symm)
    · exact ab (h1.trans h2.symm)
    · exact ab (h1.trans h2.symm)
  have S4 : vis (r.state N₄) = (level near, olds near Finset.univ) := O.stop
  have six : ∀ t, k ≤ t → t ≤ N₇ → (vis (r.state t)).1 3 = xc 3 ∧ (vis (r.state t)).2 3 = (seat 3, row 0 2) := fun t h h' => by
    rcases Nat.lt_or_ge N₆ t with h2 | h2
    · rw [s4 t h']; exact E₄.ok t h2.le h'
    · rw [s3 t h2]; exact E₃.ok t (k1.trans h) h2
  have V7 : vis (r.state N₇) = (x', y') := by rw [s4 _ le_rfl]; exact m₄.vis odd5
  have up3 : Function.update x' 3 (y' 3) 3 = y' 3 := Function.update_self (β := fun _ => ℝ × ℝ) 3 (y' 3) x'
  have V8 : vis (r.state N₈) = (Function.update x' 3 (y' 3), y') := by rw [st _ le_rfl]; exact m₅.vis odd5
  refine ⟨r, hr, s, N₄, t₁, k, N₇, N₈, i1, p1, p3, by omega, j7, hE, hρ, ⟨hl, hw, ⟨N₄, i1, p1, hD, .inr ⟨?_, p2, p4⟩⟩, ?_⟩, fun t h h' hdt => ?_,
    ⟨hD, ?_, ?_⟩, ⟨looks, good, ?_⟩, fun g hg hg' => ?_, fun t h h' => ?_, ⟨f, hf, hf3, ?_, ?_⟩, ?_, lt3, ?_⟩
  · show ((vis (r.state N₄)).1 2).1 ≠ 0
    rw [S4]; show (level near 2).1 ≠ 0; rw [level_lead]; show near ≠ 0; linarith
  · exact (dips t₁ p1 p3).2
  · rcases Nat.lt_or_ge N₄ t with h2 | h2
    · exact noC t (dips t h2.le (h'.trans p3))
    · refine noC t ?_
      rw [hd t h h2 hdt]; exact d0
  · show (vis (r.state N₄)).1 3 = _
    rw [S4, ← seat_three]; exact level_foll near (j := 3) (by decide)
  · show (vis (r.state N₄)).2 3 = _
    rw [S4, ← seat_three]; exact olds_three near Finset.univ
  · show (vis (r.state (k + 1))).2 2 = _
    rw [s3 _ k2, kv']; exact Function.update_self (β := fun _ => ℝ × ℝ) 2 (0, dip) yc
  · show (vis (r.state k)).1 g = _
    rw [Vk]; exact xo g hg hg'
  · show (vis (r.state t)).1 3 = _ ∧ (vis (r.state t)).2 3 = _
    rw [← seat_three, ← x3]; exact six t h h'
  · show (vis (r.state N₇)).1 2 = signalFor hue (vis (r.state N₇)).1 0 dip f
    rw [V7]; show x' 2 = signalFor hue x' 0 dip f
    rw [e2]; unfold signalFor; rw [ef]
  · show (vis (r.state N₇)).1 f = _
    rw [V7]; show x' f = _
    rw [ef, hH.abs f hf]
  · show (vis (r.state N₈)).1 3 = _
    rw [V8, ← seat_three]; exact up3.trans y3
  · refine rests_of_units odd5 one_pos (α := 1) (c := 0) ?_
    show (vis (r.state N₈)).2 = (vis (r.state N₈)).1
    rw [V8]; funext j
    show y' j = Function.update x' 3 (y' 3) j
    by_cases hj : j = 3
    · rw [hj]; exact up3.symm
    · rw [Function.update_of_ne hj]; exact ey j hj

end final


end SevenOddLoose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
