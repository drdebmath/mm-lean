module

public import MobilityMatters.Survey.Separation.Async.SevenLastFalls

@[expose] public section

/-!
# Even teams: a last step beside an old target near the row that no leader can use

Hub task 7503, after 7497 (`SevenLastFalls.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result**: item 2 of the
task is proved for one follower `f` with its place less than `3/4` off its row, for all colourings; items 1, 3 and 4 are open.

`SevenHaltSix.Fit` allows a follower to be off its row by at most `1/4`, and only as the true caller of a leader.  `SevenHaltSix.over_of_fit` bounds the time after a last step with old
targets that `Fit` allows, `SevenLastFalls.over_of_oldLow` with one old target at least `3/4` below the row.  Here is what lies between.

## Results

1. **An old target near the row** (`over_of_oldNear`, item 2): one follower `f` is less than `3/4` off its row, for example on it, and has an old target less than `3/4` off its row,
   below or above, that `Fit` forbids; the others are as `Fit` allows, places and targets.  The start is over within `J + N + 6` epochs.  Moves of all robots may be pending, and
   **there is no condition on the colours**.  `over_of_nearOld` is the same with the weaker `SevenLastFalls.Calm` for the others.
2. **Together with `over_of_oldLow`** (`over_of_anyOld`): the target of `f` may be anywhere below its row.  Only for a target at least `3/4` below do the others need two colours.

## Why

Let `d` be the height of the target of `f` above its row, `d ≠ 0` and `|d| < 3/4`.
* **No service** (`near_final`).  In a view of a service every follower is on the level `X` or on its row under `X`.  These heights are at least `3/2` apart, seen from the rows, but all
  followers are less than `3/2` apart; and if all are on `X` they have one colour.  So a good view is one of the final phase, whatever the colours are.
* **After `f` has landed nobody moves** (`frozen_look`).  A follower that moves reads its own colour and the level `Ξ` rightly (`views_true`), and asks that `f` be on its row or a true
  caller.  `Fit` forbids this.  So one epoch later all followers rest for ever (`Knot.stiff_of`).
* **Then one of the two leaders is blind** (`other_blind`).  A leader `p` does not know its own colour, so it can still read `f`, or another follower, as its caller.  But then some
  follower on the right side for `p` has another colour than `p` (`wrong_caller`).  The other leader sees the colour of `p`, so it never has a good view.
* **The blind leader comes down** by a least move `δ / α` with each look (`Knot.falls`), until the start ends.  A leader that goes out ends it by `Opn.outside_end`.

**The quantity that falls** is the target height of the blind leader.  `SevenHaltSix.held_frozen` treats a halt, where the reading of the leader is given and all are within `1/4` of
their rows under it; here no reading is given, and `f` may be up to `3/4` off.

## The search

Before the proof, with programs outside the library (evidence, no proof), exact arithmetic modulo a prime; walks of at most 500 events from planted states.

* **Item 2.**  States as in `over_of_nearOld`: 146747 (`n = 6`, two colours), 111482 (`n = 6`, three), 59976 (`n = 8`, two).  After `f` had landed no follower got a new target; a leader
  had a good view 509 times, never both leaders in one walk; no leader went inside; at most 11 epochs.  29404 walks were cut.
* **Item 1, the others have one colour.**  302694 open planted states, `n = 6`, two colours, `f` of the other colour and at least `3/4` off its row.  In 1467 walks a leader had a good
  view: 1250 times first with `f` on the height of the others, 217 times with `f` on its row under this height as level, never otherwise.  At most 8 epochs followed; 161 of these walks were cut.
  Of the other 1306, 69 ended with `f` on its row under that level.

By hand, no Lean statement: such a view needs both leaders on their bases at the height `R` of the others, and `f` at `R` or on its row under `R`.  Then leaders go inside to signal while old
moves are pending, and followers go down, so neither `Stray` nor the state used here lasts.

## Status

`D : Duo` is an admitted run, even `n ≥ 5`, two colours, the two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each follower.
*Size* is `hN`, a lower bound for the number `N`, and `hJ`, one for the number `J`.  *Home* is `hb`: all leaders are on their base columns, and so are their targets.  *Epochs* is
`hE`: that many epochs follow, up to `T`; the conclusion is `Over` at some time `u ≤ T`, which may be before `t`.

| Statement (with its hypotheses) | Status |
|---|---|
| Item 2: `over_of_oldNear` (`D`, `6 ≤ n`, frame, low, sizes, home, `hf` a follower, `hK` places and targets of the others allowed by `Fit`, `place` and `old` place and target of `f` less than `3/4` off its row, `bad` the target forbidden by `Fit`, epochs) | PROVED here, all colourings |
| `over_of_nearOld` (the same with `Calm` in `hK`) | PROVED here, all colourings |
| `over_of_anyOld` (`D`, `6 ≤ n`, frame, low, sizes with `D₀ ≥ 0`, home, `hf`, `hK` by `Fit`, `place` between `-3/4` and `1/4`, `old` between `-D₀` and `3/4`, `two` if it is at most `-3/4` then `TwoBeside`, `bad`, epochs) | PROVED here |
| Item 2 with the place of `f` `3/4` or more off its row while its target is near it | OPEN |
| Item 1, `over_of_oldLow` and `over_of_foreign` when the other followers have one colour | OPEN |
| Two or more followers with targets that `Fit` forbids | OPEN |
| Item 3, a leader inside or on its way inside at a last step | OPEN |
| Item 4, a quantity that falls from one last step to the next, and so a bound for the whole start | OPEN |
| Odd teams | NOT TREATED here |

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

namespace SevenLastPlain

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (lev seenBy mem_seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of ne_of)
open SevenOver (HomeX WaitX)
open SevenHaltSix (Fit Reads reads_of_final reads_eq row_two foll_ne final_of_good final_look Rim rim_base at_home towards_lev lev_ne)
open SevenLastFalls (gap_eq rk_close Views look_read Nearest Calm calm_of_fit free_beside calm_look TwoBeside over_of_oldLow)

/-! ## One view -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β Ξ X ρ : ℝ} {p p' i f : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **What a follower other than `f` reads is true**: its own colour, and the level `Ξ`, if the followers other than `f` are `Calm`. -/
theorem views_true (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hif : i ≠ f)
    (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j)) (V : Views col x i a X) : a = col i ∧ X = Ξ := by
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside h hn ho f
  have k0 := (hK k hkf hk).free hkN
  have sh : ∀ j, gap col x X j = gap col x Ξ j - (X - Ξ) := fun j => SevenHaltSix.gap_shift
  have o1 := abs_le.1 V.own.1
  have i1 := abs_le.1 (hK i hif hi).1
  obtain rfl : a = col i := by
    refine rk_close V.mem (mem_palette col i) ?_
    rw [gap_eq] at i1
    unfold row at o1
    rw [abs_lt]
    by_cases hki : k = i
    · subst hki
      obtain ⟨j, hjk, hjf, -, hj⟩ := foll_ne h hn ho k f f
      have j1 := abs_le.1 (hK j hjf hj).1
      have j2 := abs_le.1 (V.others j hjk hj).1
      rw [sh] at j2
      rw [gap_eq] at k0
      constructor <;> linarith [o1.1, o1.2, j1.1, j1.2, j2.1, j2.2]
    · have j2 := abs_le.1 (V.others k hki hk).1
      rw [sh, k0] at j2
      constructor <;> linarith [o1.1, o1.2, i1.1, i1.2, j2.1, j2.2]
  refine ⟨rfl, ?_⟩
  by_contra hX
  have k1 : gap col x X k ≠ 0 := by rw [sh, k0, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
  by_cases hki : k = i
  · subst hki
    obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 k1
    refine hkN ⟨β, p, hp, hc, fun j _ hj hjc => ?_⟩
    by_cases hji : j = k
    · rw [hji]
    · exact H j hji hj hjc
  · obtain ⟨β, p, hp, hc, -, H, H'⟩ := (V.others k hki hk).2 k1
    refine hkN ⟨β, p, hp, hc, fun j _ hj hjc => ?_⟩
    by_cases hji : j = i
    · rw [hji]; exact H' (by rw [← hji]; exact hjc)
    · exact H j hji hj hjc

/-- **A follower at a forbidden height near its row freezes every follower**: `f` is less than `3/4` off its row, and `Fit` forbids this height.  Then no follower
that looks moves, `f` itself included. -/
theorem frozen_look (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hf : Foll n (x f).1) (hT : Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j))
    (hd : |gap col x Ξ f| < 3 / 4) (bad : ¬ Fit col x f (gap col x Ξ f)) : z = x i := by
  rcases look_read h ho hi hT home with hz | ⟨a, X, V, -⟩
  · exact hz
  exfalso
  by_cases hif : i = f
  · subst hif
    obtain ⟨k, hkf, hk, hkN⟩ := free_beside h hn ho i
    have k0 := (hK k hkf hk).free hkN
    obtain rfl : X = Ξ := by
      by_contra hX
      have k1 : gap col x X k ≠ 0 := by rw [SevenHaltSix.gap_shift (Ξ := Ξ), k0, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
      obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others k hkf hk).2 k1
      exact hkN ⟨β, p, hp, hc, H⟩
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    obtain ⟨d1, d2⟩ := abs_lt.1 hd
    rw [gap_eq] at d1 d2
    unfold row at o1 o2
    obtain rfl : a = col i := rk_close V.mem (mem_palette col i) (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine bad ⟨V.own.1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H⟩ := V.own.2 h0
    refine ⟨β, p, hp, ⟨hi, hc.symm, fun k hk hkc => ?_⟩, ht⟩
    by_cases hki : k = i
    · rw [hki]
    · exact H k hki hk (hkc.trans hc)
  · obtain ⟨rfl, rfl⟩ := views_true h hn ho hi hif hK V
    obtain ⟨h1, h2⟩ := V.others f (Ne.symm hif) hf
    refine bad ⟨h1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H, H'⟩ := h2 h0
    refine ⟨β, p, hp, ⟨hf, hc.symm, fun k hk hkc => ?_⟩, ht⟩
    by_cases hki : k = i
    · rw [hki]; exact H' (by rw [← hki]; exact hkc.trans hc)
    · exact H k hki hk (hkc.trans hc)

/-- **A good view is final**, whatever the colours are, if `f` is less than `3/4` off its row and the other followers are `Calm`. -/
theorem near_final (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j)) (hd : |gap col x Ξ f| < 3 / 4) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, X, hX | hX⟩ := id hS
  swap
  · exact ⟨a, ha, X, hX⟩
  obtain ⟨⟨q, hq, q', hq', hqF, hqF', hne⟩, hG, -⟩ := hX
  have good : ∀ k, Foll n (x k).1 → (x k).2 = X ∨ gap col x X k = 0 := fun k hk => by
    rcases hG _ (mem_seenBy (ne_of h hk hp)) hk with (h1 | h1) | ⟨β', hβ, hog, -, q₁, hq₁, hw, h1⟩
    · exact .inl h1
    · exact .inr (sub_eq_zero.2 h1)
    · exfalso
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
      have h2 := home β' j ⟨hβ, hw⟩
      exact SevenMixed.sig_off hβ (h.onCol hk) hog hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans h2)
  obtain ⟨k₀, hkf, hk₀, hkN⟩ := free_beside h hn ho f
  have k0 := (hK k₀ hkf hk₀).free hkN
  have small : ∀ j, Foll n (x j).1 → |gap col x Ξ j| < 3 / 4 := fun j hj => by
    by_cases hjf : j = f
    · rw [hjf]; exact hd
    · exact (hK j hjf hj).1.trans_lt (by norm_num)
  have pair : ∀ i j, Foll n (x i).1 → Foll n (x j).1 → gap col x Ξ i - gap col x Ξ j < 3 / 2 := fun i j hi hj => by
    linarith [(abs_lt.1 (small i hi)).2, (abs_lt.1 (small j hj)).1]
  by_cases hr : ∃ j, Foll n (x j).1 ∧ gap col x X j = 0
  · obtain ⟨j, hj, j0⟩ := hr
    refine final_of_good h home (Ξ := X) (fun k hk => ?_) hp hS
    have : gap col x X k = 0 := by
      refine (good k hk).resolve_left fun hkX => ?_
      have h1 := pair k j hk hj
      have h2 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
      have h3 : gap col x X k = rk (palette col) (col k) + 1 / 2 := by rw [gap_eq, hkX]; ring
      rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at h3 j0
      linarith
    rw [this, abs_zero]; norm_num
  · exfalso
    push Not at hr
    have one : ∀ j, Foll n (x j).1 → col j = col k₀ := fun j hj => by
      have h1 := (good j hj).resolve_right (hr j hj)
      have h2 := (good k₀ hk₀).resolve_right (hr k₀ hk₀)
      have h3 := small j hj
      rw [gap_eq, h1] at h3
      rw [gap_eq, h2] at k0
      refine rk_close (mem_palette col j) (mem_palette col k₀) (abs_lt.2 ?_)
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      constructor <;> linarith
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
    refine hne ?_
    show (if j = p then a else col j) = if j' = p then a else col j'
    rw [ite_eq_right (ne_of h hqF hp), ite_eq_right (ne_of h hqF' hp), one j hqF, one j' hqF']

/-- **Who has a good view is called by a follower of another colour**: some follower is off its row under the reading `X`, on the right side for `p`, and does not have the
colour of `p`. -/
theorem wrong_caller (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hf : Foll n (x f).1)
    (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j)) (bad : ¬ Fit col x f (gap col x Ξ f)) (hp : Leads x β p)
    (hI : InFinal n (palette col) (seenBy col x p a) X) :
    ∃ g, Foll n (x g).1 ∧ gap col x X g ≠ 0 ∧ Towards x β g (gap col x X g) ∧ col g ≠ col p := by
  by_contra hno
  push Not at hno
  have fit : ∀ g, Foll n (x g).1 → Fit col x g (gap col x X g) := by
    intro g hg
    refine ⟨by rw [← lev_gap]; exact final_near hI (inner_of h hg) (ne_of h hg hp), fun h0 => ?_⟩
    obtain ⟨β', q, hq, hc, h3, h4⟩ := final_off hI (inner_of h hg) (ne_of h hg hp) (lev_ne h0)
    have ht := towards_lev h4
    have hqc : col g = col q := by
      by_cases hqp : q = p
      · subst hqp
        obtain rfl : β' = β := wide_unique h.n5 hq.1 hp.1 hq.2 hp.2
        exact hno g hg h0 ht
      · rw [ite_eq_right hqp] at hc; exact hc.symm
    exact ⟨β', q, hq, ⟨hg, hqc, fun k hk hkc => h3 k (ne_of h hk hp) (inner_of h hk) (hkc.trans hqc.symm)⟩, ht⟩
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside h hn ho f
  have k0 := (hK k hkf hk).free hkN
  have k1 : gap col x X k = 0 := (calm_of_fit (f := f) (fit k hk)).free hkN
  obtain rfl : X = Ξ := by
    rw [SevenHaltSix.gap_shift (Ξ := Ξ), k0] at k1
    linarith
  exact bad (fit f hf)

/-- **One of the two leaders is blind**: the followers have the same heights in `x` and `x'`, the leaders are on their base columns in both.  If `p` has a good view in `x`,
the other leader has none in `x'`. -/
theorem other_blind (h : Team x col e) (h' : Team x' col e) (hc' : Cells x' e) (hn : 6 ≤ n) (ho : ¬ Odd n)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (home' : ∀ b l, Leads x' b l → (x' l).1 = b) (same : ∀ j, Foll n (x j).1 → (x' j).2 = (x j).2)
    (hf : Foll n (x f).1) (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j)) (hd : |gap col x Ξ f| < 3 / 4)
    (bad : ¬ Fit col x f (gap col x Ξ f)) {β' : ℝ} (hp : Leads x β p) (hp' : Leads x' β' p') (hne : p ≠ p') (hS : Snd col x p) : ¬ Snd col x' p' := by
  intro hS'
  have sg : ∀ (Y : ℝ) j, Foll n (x j).1 → gap col x' Y j = gap col x Y j := fun Y j hj => by unfold gap; rw [same j hj]
  obtain ⟨a, -, X, hI⟩ := near_final h hn ho home hK hd hp hS
  have hK' : ∀ j, j ≠ f → Foll n (x' j).1 → Calm col x' f j (gap col x' Ξ j) := fun j hjf hj => by
    have hj := (h.same_foll h').1 hj
    rw [sg Ξ j hj]; exact (hK j hjf hj).same h h' hj
  obtain ⟨a', -, X', hI'⟩ := near_final h' hn ho home' hK' (by rw [sg Ξ f hf]; exact hd) hp' hS'
  obtain ⟨g, hg, g0, gt, gc⟩ := wrong_caller h hn ho hf hK bad hp hI
  obtain rfl : X = X' := reads_eq h' hc' hn ho ((reads_of_final h hp hI).same h h' (sg X)) (reads_of_final h' hp' hI')
  have hg' := (h.same_foll h').2 hg
  have g0' : gap col x' X g ≠ 0 := by rw [sg X g hg]; exact g0
  obtain ⟨β₁, q, hq, hqc, -, h4⟩ := final_off hI' (inner_of h' hg') (ne_of h' hg' hp') (lev_ne g0')
  have ht := towards_lev h4
  rw [sg X g hg] at ht
  obtain rfl := h'.towards_one hq.1 hp.1 hg' ht (SevenHaltSix.towards_same h h' hg gt) (mul_self_pos.2 g0)
  obtain rfl := h'.lead_one hq ((h.same_lead h').2 hp)
  rw [ite_eq_right hne] at hqc
  exact gc hqc.symm

end static

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f i : Fin w.1.n}
  {s t t₀ T N J : ℕ} {Ξ B D₀ H d : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- **The state that lasts**: the followers other than `f` are `Calm` with places and targets; the target of `f` is `d` above its row, its place less than `3/4` off;
the leaders are on their base columns or outside, places and targets. -/
structure Snagged (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Ξ d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  calm : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Calm w.1.col x₀ f i (gap w.1.col (plc r α c t) Ξ i) ∧ Calm w.1.col x₀ f i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)
  aim : (tgt r α c t f).2 - rowOf w.1.col Ξ f = d
  near : |gap w.1.col (plc r α c t) Ξ f| < 3 / 4
  rim : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  rim' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

theorem Snagged.symm (S : Snagged r α c b b' l l' f Ξ d x₀ t) : Snagged r α c b' b l' l f Ξ d x₀ t := ⟨S.calm, S.aim, S.near, S.rim', S.rim⟩

/-- What does not change: an open run, the follower `f`, and its forbidden height `d`. -/
structure Knot (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (d : ℝ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (B : ℝ) (N T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  six : 6 ≤ w.1.n
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  team : Team x₀ w.1.col e
  cells : Cells x₀ e
  foll : Inner w.1.n (plc r α c 0 f).1
  small : |d| < 3 / 4
  bad : ¬ Fit w.1.col x₀ f d

namespace Knot

variable (A : Knot r α c e b b' l l' f d x₀ B N T)
include A

theorem symm : Knot r α c e b' b l' l f d x₀ B N T :=
  ⟨A.opn.symm, A.six, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.team, A.cells, A.foll, A.small, A.bad⟩

/-- Some follower other than `f` is on its row at all times. -/
theorem free : ∃ k, k ≠ f ∧ Inner w.1.n (plc r α c 0 k).1 ∧ ∀ t, Snagged r α c b b' l l' f Ξ d x₀ t → gap w.1.col (plc r α c t) Ξ k = 0 := by
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside A.team A.six A.opn.duo.even f
  have hk0 := Settle.same_inner A.opn.duo.n5 A.cells (A.opn.duo.cells 0) (inner_of A.team hk)
  exact ⟨k, hkf, hk0, fun t S => (S.calm k hkf (A.opn.duo.inner t hk0)).1.free hkN⟩

/-- Once `f` has landed, the followers are not on one height, so there is no homecoming. -/
theorem no_home (S : Snagged r α c b b' l l' f Ξ d x₀ t) (hL : gap w.1.col (plc r α c t) Ξ f = d) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH, -⟩
  obtain ⟨k, -, hk, h0⟩ := A.free (Ξ := Ξ)
  have k0 := h0 t S
  have e1 := (hH k (A.opn.duo.inner t hk)).trans (hH f (A.opn.duo.inner t A.foll)).symm
  have e2 : d = rk (palette w.1.col) (w.1.col f) - rk (palette w.1.col) (w.1.col k) := by
    rw [gap_eq] at k0 hL
    linarith
  have hc : w.1.col f = w.1.col k := rk_close (mem_palette _ _) (mem_palette _ _) (by rw [← e2]; exact A.small.trans (by norm_num))
  rw [hc, sub_self] at e2
  exact A.bad (by rw [e2]; exact Fit.zero)

/-- What the places look like while both leaders are exactly on their base columns. -/
theorem home_at (S : Snagged r α c b b' l l' f Ξ d x₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Foll w.1.n (plc r α c t f).1 ∧
      ∀ j, j ≠ f → Foll w.1.n (plc r α c t j).1 → Calm w.1.col (plc r α c t) f j (gap w.1.col (plc r α c t) Ξ j) := by
  have D := A.opn.duo
  have K := at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, (D.inner t A.foll).foll,
    fun j hjf hj => (S.calm j hjf (inner_of K.team hj)).1.same A.team K.team ((A.team.same_foll K.team).1 hj)⟩

/-- A good view of any robot needs both leaders exactly on their base columns. -/
theorem zero_of_good (S : Snagged r α c b b' l l' f Ξ d x₀ t) (hS : Snd w.1.col (plc r α c t) i) :
    offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  exact ⟨le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS) S.rim.1,
    le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim'.1⟩

/-- **A look of a leader does not send it inside.** -/
theorem rim_look (S : Snagged r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) (hl : r.Looks t l') : 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := A.opn.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z1, z2⟩ := A.zero_of_good S hS
    obtain ⟨tm, home, -, hK⟩ := A.home_at S z1 z2
    obtain ⟨a, ha, X, hI⟩ := near_final tm A.six D.even home hK S.near (D.lead' t) hS
    obtain ⟨Q1, Q2⟩ := reads_of_final tm (D.lead' t) hI
    obtain ⟨j, -, hj, j0⟩ := row_two tm A.six D.even (fun f hf h0 => (Q1 f hf h0).imp fun _ h => ⟨h.1, h.2.1⟩) Q2 l'
    rw [(final_look tm D.even (D.lead' t) home (D.look hl).2.2 (A.opn.no_wait ht) ha hI ⟨j, hj, j0⟩).1, offs_base D.b0']
  · by_cases hH : ∃ H, HomeX (plc r α c t) H
    · rcases D.symm.good (s := t) (T := t + 1) (fun τ h1 h2 _ => by
          obtain rfl : τ = t := by omega
          exact SevenMixed.Duo.sees_iff.2 (.inl hH)) le_rfl (Nat.lt_succ_self t) hl with ⟨H, -, β, b0, b1, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]
        show 0 ≤ offs b' ((plc r α c t l').1 + β * (b' - (plc r α c t l').1))
        rw [offs_mix D.b0', offs_base D.b0']
        nlinarith [S.rim'.1]
      · rw [h]; exact S.rim'.1
      · exact absurd h hS
    · exact (le_min (by norm_num) S.rim'.1).trans (D.bad_mono hl ⟨hH, hS⟩).1

theorem rim_step (S : Snagged r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := A.opn.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rw [e2, e3]
    exact ⟨by nlinarith [S.rim'.1, S.rim'.2], S.rim'.2⟩
  · rw [e2]
    exact ⟨S.rim'.1, A.rim_look S ht hl⟩

/-- A follower that looks while a leader is outside stays. -/
theorem home_or_stay (S : Snagged r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i := by
    intro β p hp h3
    have hb := ne_zero D.n5 D.even hp.1
    rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact h
    · exact absurd ⟨h, h'⟩ (A.opn.no_wait ht)
    · exact h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3
  rcases S.rim.1.eq_or_lt with z1 | z1
  · rcases S.rim'.1.eq_or_lt with z2 | z2
    · exact .inr ⟨z1.symm, z2.symm⟩
    · exact .inl (out (D.lead' t) z2)
  · exact .inl (out (D.lead t) z1)

/-- **Once `f` has landed no follower that looks moves.** -/
theorem frozen (S : Snagged r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) (hL : gap w.1.col (plc r α c t) Ξ f = d) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) : tgt r α c (t + 1) i = plc r α c t i := by
  rcases A.home_or_stay S ht hi hT with h | ⟨z1, z2⟩
  · exact h
  · obtain ⟨tm, home, hf, hK⟩ := A.home_at S z1 z2
    exact frozen_look tm A.six A.opn.duo.even hi.foll hf hT home hK S.near (by rw [hL]; exact fun h => A.bad (h.same tm A.team))

/-- **One event keeps the state.** -/
theorem next (S : Snagged r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) : Snagged r α c b b' l l' f Ξ d x₀ (t + 1) := by
  have D := A.opn.duo
  have ff : (tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f = d ∧ |gap w.1.col (plc r α c (t + 1)) Ξ f| < 3 / 4 := by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ f = gap w.1.col (plc r α c t) Ξ f + β * (d - gap w.1.col (plc r α c t) Ξ f) := by
        rw [← S.aim]; unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      rw [e2, e3]
      refine ⟨S.aim, ?_⟩
      obtain ⟨p1, p2⟩ := abs_lt.1 S.near
      obtain ⟨p3, p4⟩ := abs_lt.1 A.small
      rcases b0.eq_or_lt with rfl | b0
      · rw [zero_mul, add_zero]; exact S.near
      · exact abs_lt.2 ⟨by nlinarith [mul_pos b0 (sub_pos.2 p3), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 p1).le],
          by nlinarith [mul_pos b0 (sub_pos.2 p4), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 p2).le]⟩
    · have hL : gap w.1.col (plc r α c t) Ξ f = d := by have := S.aim; rw [e0] at this; exact this
      rw [e2, A.frozen S ht hL (D.inner t A.foll) hT]
      exact ⟨hL, S.near⟩
  refine ⟨fun i hif hi' => ?_, ff.1, ff.2, A.symm.rim_step S.symm ht, A.rim_step S ht⟩
  have hi := D.inner t hi'
  obtain ⟨k1, k2⟩ := S.calm i hif hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ i =
        gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i) := by
      unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
    rw [e2, e3]
    exact ⟨k1.mix k2 b0 b1, k2⟩
  · rw [e2]
    refine ⟨k1, ?_⟩
    rcases A.home_or_stay S ht hi hT with h | ⟨z1, z2⟩
    · rw [h]; exact k1
    · obtain ⟨tm, home, -, hK⟩ := A.home_at S z1 z2
      exact (calm_look tm A.six D.even hi.foll hif hT home hK).same tm A.team hi.foll

theorem keeps (S : Snagged r α c b b' l l' f Ξ d x₀ t₀) : ∀ t, t₀ ≤ t → t ≤ T → Snagged r α c b b' l l' f Ξ d x₀ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.next (ih (by omega)) (by omega)

/-- Once a follower rests at its target after `f` has landed, it rests for ever; in particular `f` stays landed. -/
theorem rest_next (S : Snagged r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) (hL : gap w.1.col (plc r α c t) Ξ f = d) (hi : Inner w.1.n (plc r α c t i).1)
    (h : tgt r α c t i = plc r α c t i) : plc r α c (t + 1) i = plc r α c t i ∧ tgt r α c (t + 1) i = plc r α c t i := by
  rcases A.opn.duo.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · rw [e1, e2, h]
    refine ⟨Prod.ext ?_ ?_, rfl⟩
    · show _ + β * (_ - _) = _; ring
    · show _ + β * (_ - _) = _; ring
  · exact ⟨by rw [e2], A.frozen S ht hL hi hT⟩

/-- `f` rests at the height `d` at the time `t`. -/
theorem rests (S : Snagged r α c b b' l l' f Ξ d x₀ t₀) (hf : tgt r α c t₀ f = plc r α c t₀ f) (hi : Inner w.1.n (plc r α c t₀ i).1)
    (h : tgt r α c t₀ i = plc r α c t₀ i) : ∀ t, t₀ ≤ t → t ≤ T →
      gap w.1.col (plc r α c t) Ξ f = d ∧ plc r α c t i = plc r α c t₀ i ∧ tgt r α c t i = plc r α c t₀ i := by
  have D := A.opn.duo
  have key : ∀ t, t₀ ≤ t → t ≤ T → (plc r α c t f = plc r α c t₀ f ∧ tgt r α c t f = plc r α c t₀ f) ∧
      plc r α c t i = plc r α c t₀ i ∧ tgt r α c t i = plc r α c t₀ i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨rfl, hf⟩, rfl, h⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih (by omega)
      have S' := A.keeps S t ht (by omega)
      have hL : gap w.1.col (plc r α c t) Ξ f = d := by have := S'.aim; rw [a2, ← a1] at this; exact this
      have q1 := A.rest_next S' (by omega) hL (D.inner t A.foll) (a2.trans a1.symm)
      have q2 := A.rest_next S' (by omega) hL (D.inner t hi) (a4.trans a3.symm)
      exact ⟨⟨q1.1.trans a1, q1.2.trans a1⟩, q2.1.trans a3, q2.2.trans a3⟩
  intro t h1 h2
  obtain ⟨⟨a1, a2⟩, a3⟩ := key t h1 h2
  refine ⟨?_, a3⟩
  have := (A.keeps S t h1 h2).aim
  rw [a2, ← a1] at this
  exact this

/-- A leader outside with its target ends the start. -/
theorem outside (S : Snagged r α c b b' l l' f Ξ d x₀ t) (hf : tgt r α c t f = plc r α c t f) (hE : r.EpochsBetween (N + 2) t T) :
    ¬ (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) := fun h =>
  A.opn.outside_end A.nonneg A.rel h (fun τ m1 m2 => A.no_home (A.keeps S τ m1 m2) (A.rests S hf (A.opn.duo.inner t A.foll) hf τ m1 m2).1) A.size hE

end Knot

/-- **The last phase**: all followers rest, `f` at the height `d`; a leader that is outside has its target outside. -/
structure Stiff (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Ξ d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (s t : ℕ) : Prop where
  tied : Snagged r α c b b' l l' f Ξ d x₀ t
  rest : ∀ i, Inner w.1.n (plc r α c s i).1 → plc r α c t i = plc r α c s i ∧ tgt r α c t i = plc r α c s i
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1
  out' : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1

theorem Stiff.symm (S : Stiff r α c b b' l l' f Ξ d x₀ s t) : Stiff r α c b' b l' l f Ξ d x₀ s t := ⟨S.tied.symm, S.rest, S.out', S.out⟩

namespace Knot

variable (A : Knot r α c e b b' l l' f d x₀ B N T)
include A

theorem landed (S : Stiff r α c b b' l l' f Ξ d x₀ s t) : tgt r α c t f = plc r α c t f ∧ gap w.1.col (plc r α c t) Ξ f = d := by
  obtain ⟨h1, h2⟩ := S.rest f (A.opn.duo.inner s A.foll)
  have h3 : tgt r α c t f = plc r α c t f := h2.trans h1.symm
  refine ⟨h3, ?_⟩
  have := S.tied.aim
  rw [h3] at this
  exact this

theorem out_next (S : Snagged r α c b b' l l' f Ξ d x₀ t) (hL : gap w.1.col (plc r α c t) Ξ f = d)
    (h : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1) :
    0 < offs b' (plc r α c (t + 1) l').1 → 0 < offs b' (tgt r α c (t + 1) l').1 := by
  have D := A.opn.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rw [e2, e3]
    intro h3
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) S.rim'.2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h' => h4 (h h')) S.rim'.1
    rw [h5, h6] at h3
    simp at h3
  · rw [e2]
    intro h3
    have hS : ¬ Snd w.1.col (plc r α c t) l' := SevenMixed.out_not_snd (D.lead' t) h3 D.b0' l'
    exact (lt_min (by norm_num) h3).trans_le (D.bad_mono hl ⟨A.no_home S hL, hS⟩).1

theorem stiff_next (S : Stiff r α c b b' l l' f Ξ d x₀ s t) (ht : t ≤ T) : Stiff r α c b b' l l' f Ξ d x₀ s (t + 1) := by
  have hL := (A.landed S).2
  refine ⟨A.next S.tied ht, fun i hi => ?_, A.symm.out_next S.tied.symm hL S.out, A.out_next S.tied hL S.out'⟩
  obtain ⟨h1, h2⟩ := S.rest i hi
  have := A.rest_next S.tied ht hL (A.opn.duo.inner t hi) (h2.trans h1.symm)
  exact ⟨this.1.trans h1, this.2.trans h1⟩

theorem stiff_keeps (S : Stiff r α c b b' l l' f Ξ d x₀ s t₀) : ∀ t, t₀ ≤ t → t ≤ T → Stiff r α c b b' l l' f Ξ d x₀ s t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.stiff_next (ih (by omega)) (by omega)

/-- **The last phase comes in two epochs**: in the first one `f` lands, in the second one everybody ends its old move. -/
theorem stiff_of {u₂ : ℕ} (S : Snagged r α c b b' l l' f Ξ d x₀ t) (hE : r.EpochsBetween 2 t u₂) (hu : u₂ ≤ T) : Stiff r α c b b' l l' f Ξ d x₀ u₂ u₂ := by
  have D := A.opn.duo
  obtain ⟨u₁, E₁, u₂', E₂, h22⟩ := hE
  have h22 : u₂' ≤ u₂ := h22
  have g1 := E₁.1
  have g2 := E₂.1
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₁ f
  have Sv := A.keeps S v v1 (by omega)
  have hfv : tgt r α c v f = plc r α c v f := v4.trans v3.symm
  have S₁ := A.keeps S u₁ g1 (by omega)
  have fr := fun τ h1 h2 => A.rests Sv hfv (D.inner v A.foll) hfv τ h1 h2
  have hf₁ : ∀ τ, v ≤ τ → τ ≤ T → tgt r α c τ f = plc r α c τ f := fun τ h1 h2 => (fr τ h1 h2).2.2.trans (fr τ h1 h2).2.1.symm
  refine ⟨A.keeps S u₂ (by omega) hu, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ i
    have h := A.rests (A.keeps S q (by omega) (by omega)) (hf₁ q (by omega) (by omega)) (D.inner q hi) (q4.trans q3.symm) u₂ (by omega) hu
    exact ⟨rfl, h.2.2.trans h.2.1.symm⟩
  · obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ l
    have key : ∀ τ, q ≤ τ → τ ≤ T → 0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _ h; rw [q4, ← q3]; exact h
      | succ τ hτ ih =>
        intro hT
        exact A.symm.out_next (A.keeps S τ (by omega) (by omega)).symm (fr τ (by omega) (by omega)).1 (ih (by omega))
    exact key u₂ (by omega) hu
  · obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ l'
    have key : ∀ τ, q ≤ τ → τ ≤ T → 0 < offs b' (plc r α c τ l').1 → 0 < offs b' (tgt r α c τ l').1 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _ h; rw [q4, ← q3]; exact h
      | succ τ hτ ih =>
        intro hT
        exact A.out_next (A.keeps S τ (by omega) (by omega)) (fr τ (by omega) (by omega)).1 (ih (by omega))
    exact key u₂ (by omega) hu

/-- In the last phase a leader is on its base column with its target, up to `N + 3` epochs before the end. -/
theorem column (S : Stiff r α c b b' l l' f Ξ d x₀ s t) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
  have z : offs b' (tgt r α c t l').1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) S.tied.rim'.2
    obtain ⟨u, E, hE⟩ := hE
    have hu := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look A.opn.duo E l'
    have Sv := A.stiff_keeps S v v1 (by omega)
    exact A.outside Sv.tied (A.landed Sv).1 (epochs_earlier v2.le hE) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩
  exact ⟨le_antisymm (not_lt.1 fun h => (S.out' h).ne' z) S.tied.rim'.1, z⟩

/-- One of the two leaders, `l'` or `l`, has no good view from `s` on. -/
theorem blind_or (S : Stiff r α c b b' l l' f Ξ d x₀ s s) :
    (∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l') ∨ ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l := by
  have D := A.opn.duo
  by_contra hno
  push Not at hno
  obtain ⟨⟨τ, h1, h2, hS⟩, τ', h1', h2', hS'⟩ := hno
  have K := A.stiff_keeps S τ h1 h2
  have K' := A.stiff_keeps S τ' h1' h2'
  obtain ⟨z1, z2⟩ := A.zero_of_good K.tied hS
  obtain ⟨z1', z2'⟩ := A.zero_of_good K'.tied hS'
  obtain ⟨tm, home, hf, hK⟩ := A.home_at K.tied z1 z2
  obtain ⟨tm', home', -, -⟩ := A.home_at K'.tied z1' z2'
  have hne : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead τ).1 (D.lead' τ).1 (D.lead τ).2 (h ▸ (D.lead' τ).2))
  refine other_blind tm tm' (D.cells τ') A.six D.even home home' (fun j hj => ?_) hf hK K.tied.near ?_ (D.lead' τ) (D.lead τ') hne hS hS'
  · have hj := D.inner s (inner_of tm hj)
    rw [(K.rest j hj).1, (K'.rest j hj).1]
  · rw [(A.landed K).2]; exact fun h => A.bad (h.same tm A.team)

/-- **A look of a blind leader in the last phase** brings it down by at least one least move, and not below a fixed height; otherwise the start ends. -/
theorem falls (S : Stiff r α c b b' l l' f Ξ d x₀ s t) (hS : ¬ Snd w.1.col (plc r α c t) l') (hl : r.Looks t l')
    (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α ∧ Ξ - 3 * (palette w.1.col).card - 4 < (tgt r α c (t + 1) l').2 := by
  have O := A.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hT : t + 1 ≤ T := epochs_le hE
  have hno := A.no_home S.tied (A.landed S).2
  have z := (A.column S (epochs_earlier (Nat.le_succ t) hE)).1
  rcases O.break_leg (by omega) ⟨hl, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, h2, W, hW, h3⟩ | ⟨h2, h3, W, hW, h4⟩ | ⟨-, h2, -⟩
  · exact (O.finished_end A.nonneg A.rel hl hno hS hf A.size hE).elim
  · exfalso
    obtain ⟨u, E, hE⟩ := hE
    have hu := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4, -⟩ := SevenLooseBreak.leg D hl E
    have Sv := A.stiff_keeps S v (by omega) (by omega)
    have hfs := D.inner s A.foll
    refine O.lost_end A.nonneg A.rel A.foll (s := v) (.inr (O.deep_of (by omega) (by rw [v3, h3]) (by rw [v4, h3]) (D.inner v A.foll) ?_)) A.size
      (epochs_earlier v2.le hE)
    rw [(Sv.rest f hfs).1, ← (S.rest f hfs).1]
    exact hW.2 f (D.inner t A.foll)
  · refine ⟨h3, ?_⟩
    obtain ⟨⟨g, hg, hgW⟩, -⟩ := hW
    have k2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have k3 : -(3 / 4) ≤ gap w.1.col (plc r α c t) Ξ g := by
      by_cases hgf : g = f
      · rw [hgf]; exact (abs_lt.1 S.tied.near).1.le
      · linarith [(abs_le.1 (S.tied.calm g hgf hg).1.1).1]
    rw [gap_eq] at k3
    linarith
  · have z' := (A.column (A.stiff_next S (by omega)) hE).2
    have := D.step_pos
    linarith

/-- **The quantity that falls** is the target height of the blind leader. -/
theorem falls_end : ∀ (J t : ℕ), s ≤ t → Stiff r α c b b' l l' f Ξ d x₀ s t → (∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l') →
    (tgt r α c t l').2 ≤ Ξ - 3 * (palette w.1.col).card - 4 + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) t T → False := by
  have D := A.opn.duo
  have hρ := D.step_pos
  intro J
  induction J with
  | zero =>
    rintro t hst S hB h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    obtain ⟨k1, k2⟩ := A.falls (A.stiff_keeps S v v1 (by omega)) (hB v (by omega) (by omega)) v3 E'
    rw [v4] at k1
    push_cast at h2
    linarith
  | succ J ih =>
    rintro t hst S hB h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    obtain ⟨k1, k2⟩ := A.falls (A.stiff_keeps S v v1 (by omega)) (hB v (by omega) (by omega)) v3 E'
    rw [v4] at k1
    push_cast at h2
    refine ih (v + 1) (by omega) (A.stiff_keeps S _ (by omega) hv) hB (by linarith) (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

/-- A blind leader ends the start. -/
theorem blind_end (S : Stiff r α c b b' l l' f Ξ d x₀ s s) (hB : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l')
    (hJ : B + 3 * (palette w.1.col).card + 4 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have hf := A.opn.duo.inner s A.foll
  refine A.falls_end J s le_rfl S hB ?_ hE
  have h1 := ((A.rel s (epochs_le hE)).2 f hf).2.1
  have h2 := (abs_lt.1 S.tied.near).2
  have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  rw [gap_eq] at h2
  linarith

end Knot

/-- **A follower with a forbidden target near its row: the start is over in time**, moves of all robots pending.  Every even team of at least six robots, **all colourings**.
Place and target of `f` are less than `3/4` off its row under `Ξ`, and `Fit` forbids the target; the other followers are `Calm`, places and targets; the leaders are on their base
columns with their targets, at any height. -/
theorem over_of_nearOld (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 9 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) f i (gap w.1.col (plc r α c t) Ξ i) ∧
      Calm w.1.col (plc r α c t) f i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (place : |gap w.1.col (plc r α c t) Ξ f| < 3 / 4) (old : |(tgt r α c t f).2 - rowOf w.1.col Ξ f| < 3 / 4)
    (bad : ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f)) (hE : r.EpochsBetween (J + N + 6) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hR⟩ := O.rels hH
  have A : Knot r α c e b b' l l' f ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (plc r α c t) (H + 4 * (palette w.1.col).card + 5) N T :=
    ⟨O, hn, hB, hR, by linarith, tm, D.cells t, D.inner 0 hf, old, bad⟩
  have R := rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2
  have R' := rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2
  have S : Snagged r α c b b' l l' f Ξ ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (plc r α c t) t := ⟨hK, rfl, place, ⟨R.1, R.2.1⟩, R'.1, R'.2.1⟩
  rw [show J + N + 6 = 2 + (J + (N + 2 + 1) + 1) by ring] at hE
  obtain ⟨u, hE₁, hE₂⟩ := epochs_add 2 hE
  have Z := A.stiff_of S hE₁ (epochs_le hE₂)
  rcases A.blind_or Z with h | h
  · exact A.blind_end Z h (by linarith) hE₂
  · exact A.symm.blind_end Z.symm h (by linarith) hE₂

/-- **Item 2: an old target near the row that `Fit` forbids.**  The follower `f` is less than `3/4` off its row, for example on it, and has an old target less than `3/4` off its
row, below or above, that `SevenHaltSix.Fit` does not allow; the other followers, with places and targets, are as `Fit` allows.  No robot has to rest, and there is no condition on the
colours. -/
theorem over_of_oldNear (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 9 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧
      Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (place : |gap w.1.col (plc r α c t) Ξ f| < 3 / 4) (old : |(tgt r α c t f).2 - rowOf w.1.col Ξ f| < 3 / 4)
    (bad : ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f)) (hE : r.EpochsBetween (J + N + 6) t T) : ∃ u ≤ T, Over r α c u :=
  over_of_nearOld D hn hF hH hN hJ hb hf (fun i hi hi' => ⟨calm_of_fit (hK i hi hi').1, calm_of_fit (hK i hi hi').2⟩) place old bad hE

/-- **Any forbidden old target of one follower near its row**, with `SevenLastFalls.over_of_oldLow`: the target of `f` is anywhere below its row, or less than `3/4` above.  Only for a
target at least `3/4` below the row the other followers have to have two colours. -/
theorem over_of_anyOld (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 9 + D₀ ≤ J * (δ / α)) (h0 : 0 ≤ D₀)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧
      Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (place : -(3 / 4) < gap w.1.col (plc r α c t) Ξ f ∧ gap w.1.col (plc r α c t) Ξ f ≤ 1 / 4)
    (old : -D₀ ≤ (tgt r α c t f).2 - rowOf w.1.col Ξ f ∧ (tgt r α c t f).2 - rowOf w.1.col Ξ f < 3 / 4)
    (two : (tgt r α c t f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4) → TwoBeside r α c f)
    (bad : ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f)) (hE : r.EpochsBetween (J + N + 6) t T) : ∃ u ≤ T, Over r α c u := by
  by_cases h : (tgt r α c t f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4)
  · exact over_of_oldLow D hn hF hH hN (by linarith) hb hf (two h) hK place.2 h old.1 (epochs_fewer hE (by omega))
  · exact over_of_oldNear D hn hF hH hN (by linarith) hb hf hK (abs_lt.2 ⟨place.1, by linarith [place.2]⟩) (abs_lt.2 ⟨not_le.1 h, old.2⟩) bad hE

end runs

end SevenLastPlain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
