module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsHueSink

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: does `CutsHueSink` occur after `Rising`?

Hub task 8101, after 8082 (`SevenLastHomeOutCutsHueSink.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: with exactly two colours `Rising` does not occur, so items (1) and (2) of the task are closed for two colours; of the two cases of item (3) one is closed and one stays open.

`Rising` is the only way in which the residual reaches `CutsHueSink`: all robots are on `H`, `l'` looks with a good view, and `l`, exactly at `(b, H)`, has an old target straight above.  The earlier tasks asked what comes after it.  Here the question is where this old target comes from.

## Results

1. **`cutsOccur_rising`**: in an open run from a frame `Rising` occurs only if **both leaders have one colour and no follower has it** (`CutsOccurHue`, a condition on the colours only).  Then there are three or more colours.
2. **Two colours** (`cutsOccur_two`): with exactly two colours there is no `Rising`.  So no run reaches `CutsHueSink`, `CutsBare` or `CutsHue` *after* `Rising` (item (1)), and the states of item (2) are not reached this way.  In the residual only a false start or `Inside` is left (`CutsOccurLeaves.two`).
3. **Three or more colours** (item (3), `CutsOccur.left`): no follower is shielded from `l`, so the second case of `CutsHueSink.left` (one follower that is shielded from `l`) is closed.  In the first case now no follower at all has the colour of `l`, and `l'` has this colour too.
4. **`cutsOccur_after`**: if the run has a rest as its origin (`RestRooted`) and `t` is the first last step, then `l` got the target of `Rising` at `t` or later, by a last step of its own with a good view.  This is a tool for the open case; the residual does not use it.
5. **The residual** (`cutsOccur_over_or_home`): `cutsHueSink_over_or_home` with `CutsOccurHue` added where `Rising` was the origin, with the same number of epochs.  It is contained in the old one (`CutsOccurHome.older`).

**What is taken out is settled**: the states of `CutsHueSink` and `Reunion` after a `Rising` in which some follower has the colour of a leader, or the leaders have two colours.  They do not occur after `Rising`, as this `Rising` does not occur.  The file does not say that such a *state* is impossible in another run, or that a run through
it is over in time.

## Why

* **The target straight above comes from a look on the base column** (`cutsOccur_up`).  The run starts at rest, and a robot keeps its target until it looks.  A place on the way that is on the base column, and not at the target, starts on the base column.
* **This look has a good view** (`cutsOccur_look`).  A homecoming and a break do not send a leader up.  A leader with a good view that gets a new target on its base column sees a final phase (`SevenLastAlone.final_of_step`).
* **In a final phase a leader goes up only if some leader has a colour that no follower has** (`cutsOccur_final`).  It goes down to a row if it is called, and it is not lower than this row; and it goes up to the level only if no follower has the colour that it takes for its own, or no follower has the colour of the other leader.  This is
  the proof of `SevenHaltSix.final_look`, which asks that both leaders are on their base columns; here the other leader may be strictly inside.
* **Each colour occurs twice** (part of `SepWorld`).  So a colour that a leader has and no follower has is the colour of the other leader too (`cutsOccur_hue`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question; *Eight* is `n8 : 8 ≤ n`.  *Bounds* is `hB : Low`, `hN`, `hJ` (lower bounds for `N` and `J`).
*Hues* is `hu : Hues` (two followers have different colours).  *Rooted* is `K : RestRooted` at `s` and `first` (no last step from `s` to `t`, `t` not counted).  *Epochs* is `hE`.

| Statement | Hypotheses | Status |
|---|---|---|
| `cutsOccur_final` | `h : Team`, `ho` (`n` even), `hl` (`i` leads), `hib` (`i` on its base column), `hin` (no leader outside), `hT : Turn`, `hH`, `hW` (no homecoming, no complete break), `ha`, `hI` (`i` sees a final phase, with own colour `a`), `hex` (a follower exactly on its row), `up` (the target is above) | PROVED, one look |
| `cutsOccur_row` | `h : Team`, `hl`, `hI` (a final phase), `hf`, `hf'`, `hne` (two followers of different colours) | PROVED, one state |
| `cutsOccur_hue` | Duo, `hp` (`p` leads), `h` (no follower has the colour of `p`) | PROVED, colours only |
| `CutsOccurHue.symm`, `.no_shield` | `h : CutsOccurHue` | PROVED, colours only |
| `CutsOccurHue.three` | `h : CutsOccurHue`, Hues | PROVED, colours only |
| `cutsOccur_look` | Open, Hues, `hl` (`l` looks), `home` (`l` on its base column), `aim` (its new target too), `up` (this target is above) | PROVED, one look |
| `cutsOccur_up` | Open, Hues, `rest` (`l` rests at `s`); at `t ≥ s`: `l` and its target on the base column, the target above | PROVED, over time |
| **`cutsOccur_rising`** | Open, `h : Rising` | PROVED |
| **`cutsOccur_two`** | Open, `h2` (exactly two colours) | PROVED: no `Rising` |
| `cutsOccur_after` | Open, Rooted, `sτ` (`s ≤ τ`), `h : Rising` at `τ` | PROVED, over time |
| **`CutsOccur.left`** | `h : CutsOccur`, Duo, Eight, `p` (`l'` at `(b', H)`), `o` (its target outside) | PROVED, one state |
| `cutsOccur_from` | Open, Eight, Bounds, `h : Rising`, Epochs | PROVED, over time |
| `CutsOccurLeaves.older`, `CutsOccurBack.older`, `CutsOccurHome.older` | `h`, the smaller residual | PROVED: contained in the old one |
| `CutsOccurLeaves.two` | `h : CutsOccurLeaves`, `h2` (exactly two colours) | PROVED |
| `cutsOccurLeaves_of`; `cutsOccurBack_of` | `h : Left`, or `h : OutLast`, up to `T₁`; Open, Eight, Bounds, Epochs from `T₁` to `T` | PROVED, over time |
| **`cutsOccur_over_or_home`** | Duo, Eight, `hF : IsFrame`, Bounds, Rooted, `st` (`s ≤ t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target of a leader is off its base column), Epochs | PROVED, over time; `CutsOccurHome` is OPEN |
| `CutsOccurHue`, `CutsOccur`, `CutsOccurLeaves`, `CutsOccurBack`, `CutsOccurHome` | | DEFINED |

## Not covered

* **Item (1) for three or more colours**: whether `Rising` occurs if both leaders have one colour that no follower has.  Neither a run nor a proof is given.  By `cutsOccur_after` the target straight above comes from the first last step or later.
* **Item (2) for three or more colours**: `l'` at its end with an old target inside, or straight down, while its half does not hold `H`; now with `CutsOccurHue`.
* **Item (3), the first case**, with `CutsOccurHue`: `l'` at its end with its target outside, the nearest follower of its half on its row.  Also `l'` strictly inside in `CutsOccur`, and `Reunion`; both only with `CutsOccurHue`.
* **The other parts of the residual are as before, for any number of colours, two included**: `SomeFalse`, `Inside`, `OldFoll`, `Falsely` (with `Apart`, and the half of `l` not `Mixed`), and `InLess` (the target of `l'` inside at `t`).
* The bare states `CutsHueSink`, `CutsHue` and `CutsBare` in a run that does not come from `Rising`: nothing is said, also for two colours.
* `n = 6`, odd teams, and starts without a frame.

No search was made: everything here is a proof.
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

namespace SevenLastHomeOutCutsOccur

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenSeenInside (lev seenBy final_off)
open SevenSeenOver (lev_gap)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside Left)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutCutsRest (CutsRestShield)
open SevenLastHomeOutCutsHueSink

/-! ## 1. One look, in grid units -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ b Ξ : ℝ} {i : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **A look in a final phase that lifts a leader on its base column**: some leader has a colour that no follower has.  The other leader may be off its base column, but not outside.  (With both leaders on their base columns this is `SevenHaltSix.final_look`.) -/
theorem cutsOccur_final (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hib : (x i).1 = b) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1) (hT : Turn col x i ρ z)
    (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (up : (x i).2 < z.2) : ∃ β p, Leads x β p ∧ ∀ f, Foll n (x f).1 → col f ≠ col p := by
  by_contra hno
  have hpr : ∀ β p, Leads x β p → ∃ f, Foll n (x f).1 ∧ col f = col p := fun β p hp => by
    by_contra k
    exact hno ⟨β, p, hp, fun f hf hc => k ⟨f, hf, hc⟩⟩
  refine absurd up (not_lt.2 ?_)
  obtain ⟨zt, β, b0, b1, hz, -, hcase⟩ := SevenSeenOver.lead_go h ho hl hT hH hW hin ha hI hex
  have snd : zt.2 ≤ (x i).2 → z.2 ≤ (x i).2 := fun hzt => by
    rw [hz]; show (x i).2 + β * (zt.2 - (x i).2) ≤ _
    linarith [mul_nonpos_of_nonneg_of_nonpos b0 (sub_nonpos.2 hzt)]
  have fp : ∀ {k}, Foll n (x k).1 → k ≠ i := fun hk e' => h.not_foll hl (e' ▸ hk)
  have inn : ∀ {k}, Foll n (x k).1 → Inner n (x k).1 := fun hk _ hb hw => h.not_foll ⟨hb, hw⟩ hk
  rcases hcase with ⟨hoff | ⟨b', l', hl', -, hab⟩, -⟩ | ⟨-, -, hcase⟩
  · exact absurd hib hoff
  · obtain ⟨f, hf, hc⟩ := hpr b' l' hl'
    exact absurd hc (hab f hf)
  refine snd ?_
  have hplace := SevenSeenOver.home_place h (fun f hf => fp hf) hI hl hib
  simp only [ite_true] at hplace
  have full : ∀ f, Foll n (x f).1 → SevenSeenOver.Full col x b Ξ f → col f = a := by
    intro f hf hF
    have g0 : gap col x Ξ f ≠ 0 := by rcases hF with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    have ht : Towards x b f (gap col x Ξ f) := by
      rcases hF with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl ⟨by rw [h']; norm_num, h⟩
      · exact .inr ⟨by rw [h']; norm_num, h⟩
    obtain ⟨β₁, q, hq, hc, -, hs⟩ := final_off hI (inn hf) (fp hf) (by rw [← sub_ne_zero, lev_gap]; exact g0)
    have hs : Towards x β₁ f (gap col x Ξ f) := by
      rw [← lev_gap]
      exact hs.imp (fun h => ⟨sub_neg.2 h.1, h.2⟩) fun h => ⟨sub_pos.2 h.1, h.2⟩
    obtain rfl := h.towards_one hq.1 hl.1 hf hs ht (mul_self_pos.2 g0)
    obtain rfl := h.lead_one hq hl
    rw [ite_eq_left rfl] at hc
    exact hc.symm
  have pres : ∃ f, Foll n (x f).1 ∧ col f = a := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    rcases h.foll_or j with hj | ⟨β', hj⟩
    · exact ⟨j, hj, rfl⟩
    · exact hpr β' j hj
  rcases hcase with ⟨f, hf, hF, h2⟩ | ⟨hno, ⟨h2, -⟩ | ⟨h2, hrow⟩⟩
  · rw [h2]
    have hfa := full f hf hF
    have hle : rowOf col Ξ f ≤ Ξ := (rowOf_le col Ξ f).trans (by linarith)
    have e1 : rowOf col Ξ f = row Ξ (rk (palette col) a) := by unfold rowOf; rw [hfa]
    rcases hplace with ⟨h3, -⟩ | h3 | ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [h3, e1]
    · rw [h3]; exact hle
    · rw [e1]; exact h3
    · exact absurd (by rw [ite_eq_right (fp hf)]; exact hfa) (h3 f hf)
  · rw [h2]
  · rw [h2]
    rcases hplace with ⟨h3, -⟩ | h3 | ⟨-, -, f, hf, hc, hC, hq⟩ | ⟨h3, -⟩
    · exact absurd h3 (hrow _ (rk_pos ha) (rk_le _ _))
    · exact h3.ge
    · refine absurd ⟨f, hf, ?_⟩ hno
      rw [ite_eq_right (fp hf)] at hC hq
      have hq : |gap col x Ξ f| = 1 / 4 := hq
      rcases hC.2.2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · have h4 : gap col x Ξ f < 0 := h4
        exact .inl ⟨h5, by rw [abs_of_neg h4] at hq; linarith⟩
      · have h4 : 0 < gap col x Ξ f := h4
        exact .inr ⟨h5, by rw [abs_of_pos h4] at hq; exact hq⟩
    · obtain ⟨f, hf, hc⟩ := pres
      exact absurd (by rw [ite_eq_right (fp hf)]; exact hc) (h3 f hf)

/-- In a final phase some follower is exactly on its row, if two followers have different colours: only one colour is off its row. -/
theorem cutsOccur_row (h : Team x col e) (hl : Leads x b i) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) {f f' : Fin n} (hf : Foll n (x f).1) (hf' : Foll n (x f').1) (hne : col f ≠ col f') :
    ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0 := by
  by_contra hno
  push Not at hno
  have fp : ∀ {k}, Foll n (x k).1 → k ≠ i := fun hk e' => h.not_foll hl (e' ▸ hk)
  exact hne (((hI.1 _ (SevenSeenInside.mem_seenBy (fp hf')) hf').2 (hno f' hf')).1 _ (SevenSeenInside.mem_seenBy (fp hf)) hf (hno f hf))

end places

/-! ## 2. A target of a leader straight above -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f j p : Fin w.1.n}
  {s t T T₁ N J σ τ : ℕ} {H B X : ℝ}

/-- **Both leaders have one colour, and no follower has it**: a condition on the colours only. -/
def CutsOccurHue (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop := w.1.col l = w.1.col l' ∧ ∀ f, Fo r α c f → w.1.col f ≠ w.1.col l

theorem CutsOccurHue.symm (h : CutsOccurHue r α c l l') : CutsOccurHue r α c l' l := ⟨h.1.symm, fun f hf => by rw [← h.1]; exact h.2 f hf⟩

/-- **If a leader has a colour that no follower has, the other leader has it too**: each colour occurs twice. -/
theorem cutsOccur_hue (D : Duo r α c e b b' l l') {β : ℝ} (hp : Leads (plc r α c t) β p) (h : ∀ f, Fo r α c f → w.1.col f ≠ w.1.col p) : CutsOccurHue r α c l l' := by
  have foll : ∀ {i}, i ≠ l → i ≠ l' → Fo r α c i := fun h1 h2 β hβ hw => by
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
    exacts [h1 k, h2 k]
  obtain ⟨j, jp, cj⟩ := w.2.2.2 p
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · by_cases k : j = l'
    · rw [k] at cj; exact ⟨cj.symm, h⟩
    · exact absurd cj (h j (foll jp k))
  · by_cases k : j = l
    · rw [k] at cj; exact ⟨cj, fun f hf => by rw [cj]; exact h f hf⟩
    · exact absurd cj (h j (foll k jp))

/-- Two colours on the followers and one more on the leaders: three or more colours. -/
theorem CutsOccurHue.three (h : CutsOccurHue r α c l l') (hu : Hues r α c) : 3 ≤ (palette w.1.col).card := by
  obtain ⟨f, f', hf, hf', ne⟩ := hu
  have k : ({w.1.col f, w.1.col f', w.1.col l} : Finset (Fin w.1.m)).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, ne, h.2 f hf, h.2 f' hf', rfl⟩
  rw [← k]
  refine Finset.card_le_card fun a ha => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> exact mem_palette _ _

/-- **No follower is shielded from a leader** then. -/
theorem CutsOccurHue.no_shield (h : CutsOccurHue r α c l l') {β : ℝ} : ¬ CutsRestShield r α c β l f := fun ⟨j, _, h2, h3, _⟩ => h.2 j h2 h3

/-- **A look that sends `l` straight up**: from its base column, with a good view of a final phase, so it is a last step; and `CutsOccurHue`. -/
theorem cutsOccur_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (hl : r.Looks t l) (home : (plc r α c t l).1 = b) (aim : (tgt r α c (t + 1) l).1 = b)
    (up : (plc r α c t l).2 < (tgt r α c (t + 1) l).2) : (LastStep r α c t ∧ Snd w.1.col (plc r α c t) l) ∧ CutsOccurHue r α c l l' := by
  have D := O.duo
  have D' := D.symm
  obtain ⟨-, -, hT⟩ := D.look hl
  have n6 : 6 ≤ w.1.n := by
    have h5 := D.n5
    have h : w.1.n ≠ 5 := fun h => D.even (by rw [h]; decide)
    omega
  have hS : Snd w.1.col (plc r α c t) l := by
    by_contra hS
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨H, hH⟩ := hH
      obtain ⟨H', hH', β, b0, b1, hz⟩ := SevenLastMono.home_look D.n5 (D.lead t) hH hT
      have k := (hH'.2.1 b l (D.lead t)).1.2
      have e2 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + β * (H' - (plc r α c t l).2) := by rw [hz]; rfl
      have k : H' ≤ (plc r α c t l).2 := by
        have := (hH'.2.1 b l (D.lead t)).2
        have := (hH'.2.1 b l (D.lead t)).1.1
        linarith
      nlinarith [mul_nonneg b0 (sub_nonneg.2 k)]
    · exact absurd up (not_lt.2 (D'.bad_mono hl ⟨hH, hS⟩).2)
  have ne : tgt r α c (t + 1) l ≠ plc r α c t l := fun h => by rw [h] at up; exact lt_irrefl _ up
  refine ⟨⟨.inr ⟨b, l, D.lead t, home, hl, hS, ne, aim⟩, hS⟩, ?_⟩
  obtain ⟨tm, hin⟩ := SevenRestsOver.team_of_snd D.n5 (D.cells t) D.two w.2.2.2 hS
  obtain ⟨-, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne home
    · exact hne (SevenReturns.offs_inj D.b0' ((le_antisymm z' h1).trans (SevenRowGroups.offs_base D.b0').symm))
  obtain ⟨a, ha, Ξ, hI⟩ := SevenLastAlone.final_of_step tm n6 D.even (D.lead t) D.b0 hT hS home ne aim
  obtain ⟨f, f', hf, hf', hne⟩ := hu
  obtain ⟨β, p, hp, h⟩ := cutsOccur_final tm D.even (D.lead t) home hin hT hH (O.no_wait ht) ha hI (cutsOccur_row tm (D.lead t) hI (D.inner t hf).foll (D.inner t hf').foll hne) up
  exact cutsOccur_hue D hp fun f hf => h f (D.inner t hf).foll

/-- **A target of `l` straight above comes from such a look**, since a time `s` at which `l` rests. -/
theorem cutsOccur_up (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (rest : tgt r α c s l = plc r α c s l) : ∀ t, s ≤ t → t ≤ T → (plc r α c t l).1 = b → (tgt r α c t l).1 = b →
    (plc r α c t l).2 < (tgt r α c t l).2 → ∃ y, s ≤ y ∧ y < t ∧ r.Looks y l ∧ LastStep r α c y ∧ Snd w.1.col (plc r α c y) l ∧ CutsOccurHue r α c l l' := by
  have D := O.duo
  intro t st
  induction t, st using Nat.le_induction with
  | base => intro _ _ _ h; rw [rest] at h; exact absurd h (lt_irrefl _)
  | succ t st ih =>
    intro ht h1 h2 h3
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2] at h2 h3
      rw [e1] at h1 h3
      have h1 : (plc r α c t l).1 + β * ((tgt r α c t l).1 - (plc r α c t l).1) = b := h1
      have h3 : (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) < (tgt r α c t l).2 := h3
      have lt : β < 1 := lt_of_le_of_ne b1 fun h => by rw [h] at h3; linarith
      have k1 : (plc r α c t l).1 = b := by
        rw [h2] at h1
        have : (1 - β) * ((plc r α c t l).1 - b) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))
      have k3 : (plc r α c t l).2 < (tgt r α c t l).2 := by
        by_contra k
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 k))]
      obtain ⟨y, y1, y2, y3⟩ := ih (by omega) k1 h2 k3
      exact ⟨y, y1, by omega, y3⟩
    · rw [e1] at h1 h3
      obtain ⟨⟨k1, k2⟩, k3⟩ := cutsOccur_look O (by omega) hu hl h1 h2 h3
      exact ⟨t, st, by omega, hl, k1, k2, k3⟩

/-! ## 3. `Rising` -/

/-- **`Rising` occurs only if both leaders have one colour that no follower has**; so there are three or more colours. -/
theorem cutsOccur_rising (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : Rising r α c b b' l l' H t) : CutsOccurHue r α c l l' ∧ 3 ≤ (palette w.1.col).card := by
  obtain ⟨-, -, -, -, -, -, k⟩ := cutsOccur_up O h.hues (congrFun O.idle l) t (Nat.zero_le _) ht (by rw [h.ends.1]) h.up.1 (by rw [h.ends.1]; exact h.up.2)
  exact ⟨k, k.three h.hues⟩

/-- **With exactly two colours there is no `Rising`** in an open run from a frame. -/
theorem cutsOccur_two (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h2 : (palette w.1.col).card = 2) : ¬ Rising r α c b b' l l' H t := fun h => by
  have := (cutsOccur_rising O ht h).2
  omega

/-- **The look that sends `l` up comes at the first last step or later**, if the run has a rest as its origin. -/
theorem cutsOccur_after (O : Opn r α c e b b' l l' T) (K : RestRooted r α c b b' l l' s) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (sτ : s ≤ τ) (hτ : τ ≤ T) (h : Rising r α c b b' l l' H τ) :
    ∃ y, t ≤ y ∧ y < τ ∧ r.Looks y l ∧ LastStep r α c y ∧ Snd w.1.col (plc r α c y) l := by
  obtain ⟨s₀, h0, -, rest, no⟩ := K
  obtain ⟨y, y1, y2, y3, y4, y5, -⟩ := cutsOccur_up O h.hues (congrFun rest l) τ (h0.trans sτ) hτ (by rw [h.ends.1]) h.up.1 (by rw [h.ends.1]; exact h.up.2)
  refine ⟨y, not_lt.1 fun yt => ?_, y2, y3, y4, y5⟩
  rcases lt_or_ge y s with k | k
  · exact no y y1 k y4
  · exact first y k yt y4

/-! ## 4. The smaller residual -/

/-- **The residual, a condition on one state**: `CutsHueSink`, and both leaders have one colour that no follower has. -/
structure CutsOccur (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : CutsHueSink r α c b b' l l' H t
  hue : CutsOccurHue r α c l l'

/-- **What is left with `l'` at its end and its target outside**: three or more colours; both leaders have one colour that no follower has; and the follower of the half of `l'` that is nearest to `b'` is on its row under `H`.  The second case of `CutsHueSink.left`, a follower that is
shielded from `l`, is gone. -/
theorem CutsOccur.left (h : CutsOccur r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) :
    3 ≤ (palette w.1.col).card ∧ (w.1.col l = w.1.col l' ∧ ∀ j, Fo r α c j → w.1.col j ≠ w.1.col l) ∧ (∀ g, ¬ CutsRestShield r α c b l g) ∧
      ∃ f, InHalf r α c b' f ∧ (plc r α c t f).2 = rowOf w.1.col H f ∧ ∀ g, InHalf r α c b' g → g ≠ f → |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'| := by
  obtain ⟨h3, -, f, hf, ef, near, -⟩ := h.old.left D n8 p o
  exact ⟨h3, h.hue, fun g => h.hue.no_shield, f, hf, ef, near⟩

/-- **From `Rising`: over in time, or `CutsOccurHue` and a `Reunion` or `CutsOccur`.** -/
theorem cutsOccur_from (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsHueSinkRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    CutsOccurHue r α c l l' ∧ ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsOccur r α c b b' l l' H u) := by
  have k := (cutsOccur_rising O (epochs_le hE) h).1
  obtain ⟨u, h1, h2, h3⟩ := cutsHueSink_rising O n8 hB hN hJ h hE
  exact ⟨k, u, h1, h2, h3.imp id fun h3 => ⟨h3, k⟩⟩

/-- **`CutsHueSinkLeaves` with `CutsOccurHue`**: a false start, or `Inside`; or the followers have two colours, both leaders have one colour that no follower has, and there is a `Reunion` or `CutsOccur`. -/
def CutsOccurLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ ((Hues r α c ∧ CutsOccurHue r α c l l') ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsOccur r α c b b' l l' H τ)))

/-- `CutsOccurLeaves` is contained in `CutsHueSinkLeaves`. -/
theorem CutsOccurLeaves.older (h : CutsOccurLeaves r α c b b' l l' H s T) : CutsHueSinkLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨⟨hu, _⟩, k⟩ => ⟨hu, k.imp id fun k => k.old⟩⟩

/-- **With exactly two colours only a false start or `Inside` is left.** -/
theorem CutsOccurLeaves.two (h : CutsOccurLeaves r α c b b' l l' H s T) (h2 : (palette w.1.col).card = 2) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Inside r α c b b' l l' H τ :=
  h.imp id fun ⟨τ, h1, h3, h4⟩ => ⟨τ, h1, h3, h4.resolve_right fun ⟨⟨hu, k⟩, _⟩ => by have := k.three hu; omega⟩

/-- `Left` up to `T₁`, and `cutsHueSinkLeaveEpochs` more: `CutsOccurLeaves`. -/
theorem cutsOccurLeaves_of (h : Left r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (cutsHueSinkLeaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    CutsOccurLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3 | a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · obtain ⟨k, u, v1, v2, v3⟩ := cutsOccur_from O n8 hB hN hJ a3 (epochs_earlier a2 (epochs_fewer hE (by unfold cutsHueSinkLeaveEpochs; omega)))
    exact .inr ⟨u, a1.trans v1, v2, .inr ⟨⟨a3.hues, k⟩, v3⟩⟩
  · exact .inr ⟨τ, a1, a2.trans h0, .inl a3⟩

/-- **`CutsHueSinkBack` with `CutsOccurLeaves` in place of `CutsHueSinkLeaves`.** -/
structure CutsOccurBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsOccurLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsOccurBack` is contained in `CutsHueSinkBack`. -/
theorem CutsOccurBack.older (h : CutsOccurBack r α c b b' l l' X t T) : CutsHueSinkBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.older⟩⟩, k'⟩) id⟩

/-- `OutLast` up to `T₁`, and `cutsHueSinkLeaveEpochs` more: `CutsOccurBack`. -/
theorem cutsOccurBack_of (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (cutsHueSinkLeaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : CutsOccurBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | h5
  · exact .inl ⟨⟨H, h5.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsOccurLeaves_of a3 O n8 hB hN hJ hE⟩⟩, h6⟩
  · obtain ⟨k1, _, _, _, _, _, _, _, k2⟩ := SevenLastHomeOutHalfway.falsely_or_lift O n8 hB hN hJ h5 (epochs_earlier h3 (epochs_fewer hE (by unfold cutsHueSinkLeaveEpochs; omega)))
    obtain ⟨H, h5, h6, τ, h7, h8, h9⟩ := h5
    exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2.apart, k1⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsOccurBack`, or `InLess` as it is. -/
def CutsOccurHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsOccurBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsOccurHome` is contained in `CutsHueSinkHome`**, the residual of task 8082. -/
theorem CutsOccurHome.older (h : CutsOccurHome r α c b b' l l' t T) : CutsHueSinkHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsOccurBack.older id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsOccurHome` for one of the leaders.  The number of epochs is the one of `cutsHueSink_over_or_home`. -/
theorem cutsOccur_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsHueSinkHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsOccurHome r α c b b' l l' t T ∨ CutsOccurHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsHueSinkHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsOccurBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsOccurBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsOccur
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
