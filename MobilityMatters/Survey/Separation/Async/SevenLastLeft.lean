module

public import MobilityMatters.Survey.Separation.Async.SevenLastHeld

@[expose] public section

/-!
# Even teams, `n ≥ 8`: after the follower has left the row, only the leader that is sent to it (or still at home) is open

Hub task 7558, after 7545 (`SevenLastHeld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result**: of the three cases that
`SevenLastHeld` left open, (iii) is closed, except where it is (i) or (ii); (i) is closed if `g` is above the row; (ii) is closed if the other leader does not look before `l` arrives, or
looks from its base with two followers of its half still on the row; the rest of (ii), and (i) with `g` below the row, are open.

The state is `SevenLastHeld.OffRow`: all followers but `g` have the colour `a`; the follower `g`, next to its base, has just left the row `R` with its old target; the leader `l` of its half
is on the way to serve it.

## Results

1. **`g` never obeys a signal for a wrong rank here** (`Left.still`).  A service needs followers of two colours (`InService`, first clause).  A follower does not know its own colour; if
   `g` takes the colour `a` of all others for its own, its view has one colour only, and its gate is shut.  So **obstacle (A) of task 7545 does not occur**: a leader that stops, while it
   falls, at the signal point of `g` for the other rank does not move `g`.
2. **The leader has to be sent to the signal point of `g`** (`offRow_ends`).  If `g` is above the row, or if `l` has left `(b, R)` and its target is not the signal point of `g`, then no
   leader has a good view again and the start is over within `J + (N + 2) + 1` epochs, for both orders of the colours.  `SevenLastHeld.left_ends` had this for `g` below the row only if
   `a` is before the colour of `g`.
3. **From `Begins` and from a last step at rest** (`offRow_of_half`, `over_or_offRow_of_restStep`): over in time, or `g` is below the row and `l` is still at `(b, R)` or is sent to the signal
   point of `g`.

4. **In case (ii) the other half stays in order until the other leader `l'` looks** (`sent_of_begins`, `Sent`, `sent_next`), for `l` off its base.  With `l` put at the signal point of `g`,
   places and targets are an orderly state under `R`, the target of `g` included.  While `l` is on its way every follower that looks stays (`Left.shut`), so if `l'` does not look, the
   state is clean when `l` arrives, and the start is over.  So **`l'` looks before `l` arrives** (`sent_look`), and its view is then bad.
5. **Obstacle (B) with `l'` at home is closed** (`sent_home_ends`): if `l'` then looks from its base column, and at least two followers of its half are still on the row, the start is over
   in time, wherever `l` goes afterwards.  The reason (`base_look_ends`): such a look gives a target under the home line, and `SevenLastMono.over_of_sunk` allows the leader `l` to be inside.
6. **What is left of case B, `n ≥ 8`** (`open_of_half`, `over_or_open_of_restStep`): the open cases as listed next, as a Lean statement.

## What is open

* **(ii)** `g` below the row, `l` off its base and sent to the signal point of `g`: open only if `l'` looks before `l` arrives and at that look is strictly inside its base, or is at home
  with at most one follower of its half on the row.  By hand, no Lean statement: `l'` can keep a pending target at a good place for up to an epoch, and in that time `l` can serve its whole
  half; and a break is not always straight down (`BreakAt`: out to `1/2` at the same height if a follower is more than `3/4` lower), so a leader that breaks can stop on the rays of all
  farther followers, not only of the next one.  A proof has to count these returns; the followers of the half that are not on their rows are a candidate for the measure.
* **(i)** `g` below the row, `l` still at `(b, R)`.  This is not a part of (ii): if `l'` is at `(b', R)` too and `l` has the colour `a`, then `g` takes `a` for its own colour, reads a
  final phase and goes **up** again, to `R` (seen in the program below, no Lean statement).
* The case `n = 6`, and `over_of_foreign` and `over_of_restStep` without `TwoBeside`.

## Tests: evidence, not a proof

These programs were run for results 1 to 3; no new search was run for results 4 to 6.  Own C++ programs (`ownscratch/lane6/t7558`: `walk.cpp`, `walkA.cpp`, `bfs.cpp`, `climb.cpp`), with the literal rule; equality is tested by residues modulo a prime near `2^60`, order in long double.
Two colours; a move can stop at the heights and abscissae that matter for the rules, and at some points between.

* **(A)**: planted states (`l` on the ray of `g`, exactly above its signal point for the other rank), `n = 8, 10, 12`: about `2.4·10⁶` runs, `g` obeyed no wrong rank.  Result 1 is the reason.
* **(B) occurs.**  Runs from `Begins`, `n = 8` and `10`, about `4.5·10⁶`: the other leader broke first, while `l` was on its way to the signal point of `g`, in about `3.3·10⁵` of them.  In
  some, that leader stopped on the ray of the next follower and had a good view again (seen for `n = 8`, `g` of rank 1, and once for `n = 10`, `g` of rank 2); in others, only with `g` of
  rank 2, it gave a wrong rank in its own half.
* In all these runs the start was over, or a leader was lost (outside with two followers at rest on different heights, or below all followers), after at most 5 full epochs.  A search of all
  states from `Begins` for `n = 8` was cut off in all four runs (at `8.7·10⁶` to `9.1·10⁶` states) and found no cycle in the part it saw.  So no counterexample is known, and none is excluded.

## Status

`K : Base8`, `M : Nest`, `L : OffRow` are the hypotheses of `SevenLastHeld`: an open run (`Opn`), `n` even and `8 ≤ n`, the heights and sizes `H`, `N`, `J`, followers with the colours of both
leaders, `g` a follower and the colour `a ≠ col g` of all others; the columns of the half of `g`; the state when `g` has left the row.

| Statement (with its hypotheses) | Status |
|---|---|
| `Left.levels`, `Left.apart` (`S : Left`) | PROVED here, heights |
| `Left.nosig` (`S`, `h : Team`, `R` on the level or its row, `g` below the level) | PROVED here, geometry |
| `Left.no_service` (`S`, `h`, `P` contains all followers with their colours, `led` its leader with base `b` is `l`) | PROVED here, one view |
| `Left.blind` (`S`, `h`) | PROVED here, one view |
| `Left.keeps` (`S`, `h`, even `n`, no `WaitX`, no `HomeX`, a look of `k₀`) | PROVED here, one look |
| `Left.still` (`S`, `h`, no `WaitX`, no `HomeX`, `k₁` closer than `k₀`, a follower `u` of the other half, a look of `g`) | PROVED here, one look |
| `only_two` (`K`) | PROVED here |
| `Astray.views` (`I : Astray`, `K`, `M`, `ho` the signal point of `g` is more than `o` inside) | PROVED here, one state |
| `astray_next` (the same, `0 ≤ o`, `t ≤ T`) | PROVED here, one event |
| `astray_ends` (the same, `J + (N + 2) + 1` epochs): `False` | PROVED here, over time |
| `offRow_ends` (`K`, `M`, `L`, `hc`: `g` above `R`, or `l` neither at `(b, R)` nor sent to the signal point of `g`; `J + (N + 2) + 1` epochs): `False` | PROVED here, over time |
| Case (iii) of `SevenLastHeld`: `g` below `R`, its colour before `a`, `l` not at `(b, R)` | PROVED here (`offRow_ends`), except where it is case (ii) |
| Case (i), `g` above `R` | PROVED here (`offRow_ends`) |
| `offRow_of_half` (`K`, `og` the half of `g`, `C : NextToBase`, `B : Begins`, `sunkEpochs` epochs) | PROVED here, over time |
| `over_or_offRow_of_restStep` (hypotheses of `SevenLastHeld.over_or_begins_of_restStep`): over in time, or case (ii), or case (i) with `g` below `R` | PROVED here, over time |
| `Left.shut` (`S`, `h`, no `WaitX`, no `HomeX`, a look of a follower other than `g`, `k₀`, `k₁`) | PROVED here, one look |
| `order_sent` (`h`, `hC : InOrder`, the leader rests at the signal point of `g`, `g` on the level, `q` between its row and the level), `order_in` (`h`, `hC`, `b ≠ 0`) | PROVED here, one state |
| `open_not_order` (`K`, `t ≤ T`, an orderly state): `False`; `foll_or_lead` (`D`); `rest_at_home` (`h`, `S : Serve`, the leader on its base column); `epochs_joined` | PROVED here |
| `Sent.short`, `Sent.views` (`I : Sent`, `K`, `t ≤ T`; for `views` also `M`, `hZ` the signal point of `g` is `Z`) | PROVED here, one state |
| `sent_next` (`I : Sent`, `K`, `M`, `hZ`, `t ≤ T`, no look of `l'`) | PROVED here, one event |
| `sent_look` (`I`, `K`, `M`, `hZ`, a look of `l'` at `v ≤ T`): the first look of `l'`, with `Sent` | PROVED here, over time |
| `base_look_ends` (`K`, two followers of the half of `l'` other than `g` at rest on `R`, `l'` looks at `(b', R)` in a bad view, no `HomeX`, `pin`: `l` not above `R` if inside; `sunkEpochs` epochs): `False` | PROVED here, over time |
| `sent_home_ends` (`I`, `K`, `M`, `hZ`, `l'` looks on its base column, two followers of its half on `R`; `sunkEpochs` epochs): `False` | PROVED here, over time |
| `sent_of_begins` (`K`, `M`, `B : Begins`, one epoch): `OffRow`, and `Sent` if `g` is below `R` and `l` is off its base and sent to the signal point of `g` | PROVED here, over time |
| `open_of_half` (`K`, `og`, `C`, `B`, `2 + sunkEpochs` epochs): case (i), or a look of `l'` with `Sent`, strictly inside or with at most one follower of its half on `R` | PROVED here, over time |
| `over_or_open_of_restStep` (hypotheses of `over_or_offRow_of_restStep`, two more epochs): over in time, or the same | PROVED here, over time |
| Case (ii) for the two kinds of looks of `l'` that `open_of_half` leaves; case (i) with `g` below `R` | OPEN |
| `over_of_foreign` and `over_of_restStep` without `TwoBeside` for `n ≥ 8` | OPEN |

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

namespace SevenLastLeft

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views look_read rk_close)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn)
open SevenOver (HomeX WaitX)
open SevenLastMono (team_in sunkEpochs)
open SevenLastHeld (Base8 Nest OffRow Begins NextToBase nest_ex sig_offs left_of_begins over_or_begins_of_restStep order_look ray_of_order)
open SevenRowGroups (offs_base)

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R X ρ v : ℝ} {g j l k₀ k₁ : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **The places after `g` has left the row and while `l` cannot serve it.**  Two followers `k₀`, `k₁` of the half of the leader `l` are on `R`, `g` is at most `1/4` off it, all other
followers have the colour `a` and there is no third colour.  If `g` is below `R`, then `l` is below `R` too and not at the signal point of `g` for its own colour; nothing is said about
the signal points for the other rank. -/
structure Left (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b R : ℝ) (g k₀ k₁ l : Fin n) (a : Fin m) : Prop where
  lead : Leads x b l
  fg : Inner n (x g).1
  f0 : Inner n (x k₀).1
  f1 : Inner n (x k₁).1
  og : Own b (x g).1
  o0 : Own b (x k₀).1
  o1 : Own b (x k₁).1
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  n01 : k₁ ≠ k₀
  one : ∀ i, i ≠ g → Inner n (x i).1 → col i = a
  two : ∀ i, col i = a ∨ col i = col g
  cg : col g ≠ a
  p0 : (x k₀).2 = R
  p1 : (x k₁).2 = R
  sep : (x g).2 ≠ R
  near : |(x g).2 - R| ≤ 1 / 4
  low : (x l).2 ≤ R
  edge : (x g).2 < R → (x l).2 < R ∧ x l ≠ signalFor col x b R g

namespace Left

variable (S : Left col x b R g k₀ k₁ l a)

include S

theorem c0 : col k₀ = a := S.one _ S.n0 S.f0

theorem c1 : col k₁ = a := S.one _ S.n1 S.f1

theorem swap : Left col x b R g k₁ k₀ l a :=
  ⟨S.lead, S.fg, S.f1, S.f0, S.og, S.o1, S.o0, S.n1, S.n0, S.n01.symm, S.one, S.two, S.cg, S.p1, S.p0, S.sep, S.near, S.low, S.edge⟩

theorem ranks : (1 : ℝ) ≤ rk (palette col) a ∧ (1 : ℝ) ≤ rk (palette col) (col g) ∧ 1 ≤ |(rk (palette col) a : ℝ) - rk (palette col) (col g)| := by
  have ha : a ∈ palette col := S.c0 ▸ mem_palette col k₀
  refine ⟨by exact_mod_cast rk_pos ha, by exact_mod_cast rk_pos (mem_palette col g), ?_⟩
  by_contra h
  exact S.cg (rk_close ha (mem_palette col g) (not_le.1 h)).symm

/-- `R` and `g` are not both on a level or on their rows under it. -/
theorem levels (h0 : R = X ∨ R = row X (rk (palette col) a)) (hg : (x g).2 = X ∨ (x g).2 = rowOf col X g) : False := by
  obtain ⟨r1, r2, r3⟩ := S.ranks
  have n := abs_le.1 S.near
  unfold rowOf at hg
  unfold row at h0 hg
  rcases h0 with h0 | h0 <;> rcases hg with hg | hg
  · exact S.sep (hg.trans h0.symm)
  · linarith [n.1]
  · linarith [n.2]
  · rcases le_abs.1 r3 with r | r <;> linarith [n.1, n.2]

/-- `R` and `g` are not both within `1/4` of their rows under a level. -/
theorem apart (h0 : |R - row X (rk (palette col) a)| ≤ 1 / 4) (hg : |(x g).2 - rowOf col X g| ≤ 1 / 4) : False := by
  obtain ⟨-, -, r3⟩ := S.ranks
  have n := abs_le.1 S.near
  have n0 := abs_le.1 h0
  have n1 := abs_le.1 hg
  unfold rowOf at n1
  unfold row at n0 n1
  rcases le_abs.1 r3 with r | r <;> linarith [n.1, n.2, n0.1, n0.2, n1.1, n1.2]

/-- `l` does not signal to `g` for its own colour, under any level that fits `R`. -/
theorem nosig (h : Team x col e) (hX : R = X ∨ R = row X (rk (palette col) a)) (hg : (x g).2 < X) : x l ≠ signalFor col x b X g := by
  intro he
  rcases hX with rfl | hX
  · exact (S.edge hg).2 he
  obtain ⟨s, a', d, -, -, -, hsq, -, e1⟩ := sig_form S.lead.1 (h.onCol S.fg.foll) S.og S.fg.foll (rk_pos (mem_palette col g)) (rk_le (palette col) (col g))
  have e2 : (x l).2 = X - d := by rw [he]; exact congrArg Prod.snd (e1 X)
  have hd1 : d < 1 := by nlinarith
  have := S.ranks.1
  have := S.low
  unfold row at hX
  linarith

/-- **The places are those of no service**, for every set `P` of coloured places, in heights from `v`, that has all followers with their colours. -/
theorem no_service (h : Team x col e) {P : GridView m} (mem : ∀ {f}, Foll n (x f).1 → (lower v x f, col f) ∈ P)
    (led : ∀ q ∈ P, Wide q.1.1 b → q.1 = lower v x l) : ¬ InService n (palette col) P X := by
  rintro ⟨-, I2, -⟩
  have one : ∀ {f}, Foll n (x f).1 → Own b (x f).1 → (x f).2 = X + v ∨ (x f).2 = rowOf col (X + v) f ∨
      (x l = signalFor col x b (X + v) f ∧ (x f).2 < X + v) := fun {f} hf ho => by
    rcases I2 _ (mem hf) hf with (h1 | h1) | ⟨b₁, hb₁, ho₁, ⟨-, h4⟩, q, hq, hw, h3⟩
    · have h1 : (x f).2 - v = X := h1
      exact .inl (by linarith)
    · have h1 : (x f).2 - v = X - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h1
      refine .inr (.inl ?_)
      show (x f).2 = X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)
      linarith
    · obtain rfl := own_unique S.lead.1 hb₁ (h.onCol hf) ho ho₁
      have h4 : (x f).2 - v < X := h4
      have h5 := (led q hq hw).symm.trans h3
      have h6 : (x l).2 - v = X - Real.sin (ang n (palette col).card b (x f).1 (rk (palette col) (col f))) / 3 := congrArg Prod.snd h5
      have h7 : (x l).1 = (signalFor col x b (X + v) f).1 := by
        have := congrArg Prod.fst h5; exact this
      refine .inr (.inr ⟨Prod.ext h7 ?_, by linarith⟩)
      show (x l).2 = X + v - Real.sin (ang n (palette col).card b (x f).1 (rk (palette col) (col f))) / 3
      linarith
  have hg : R = X + v ∨ R = row (X + v) (rk (palette col) a) → False := fun hR => by
    rcases one S.fg.foll S.og with h1 | h1 | ⟨h1, h2⟩
    · exact S.levels hR (.inl h1)
    · exact S.levels hR (.inr h1)
    · exact S.nosig h hR h2 h1
  rcases one S.f0.foll S.o0 with h1 | h1 | ⟨h1, -⟩
  · exact hg (.inl (S.p0.symm.trans h1))
  · exact hg (.inr (by rw [← S.p0, h1, ← S.c0]; rfl))
  rcases one S.f1.foll S.o1 with h2 | h2 | ⟨h2, -⟩
  · exact hg (.inl (S.p1.symm.trans h2))
  · exact hg (.inr (by rw [← S.p1, h2, ← S.c1]; rfl))
  exact S.n01 (h.signal_inj (Ξ := X + v) (s := 1) S.lead.1 S.f1.foll S.o1 S.f0.foll S.o0 zero_le_one le_rfl (by rw [onWay_one, ← h1, ← h2])).2

/-- **No leader has a good view then.** -/
theorem blind (h : Team x col e) (hj : Leads x β j) : ¬ Snd col x j := by
  rintro ⟨c, -, -, X, hI⟩
  have mem : ∀ {f}, Foll n (x f).1 → (x f, col f) ∈ Finset.univ.image fun i => (x i, if i = j then c else col i) := fun {f} hf =>
    Finset.mem_image.2 ⟨f, Finset.mem_univ _, by rw [ite_eq_right (SevenLooseHalt.ne_of h hf hj)]⟩
  have l0 : ∀ f, lower 0 x f = x f := fun f => Prod.ext rfl (sub_zero _)
  rcases hI with hI | hI
  · refine S.no_service (v := 0) h (fun hf => by rw [l0]; exact mem hf) (fun q hq hw => ?_) hI
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl := h.lead_one S.lead ⟨S.lead.1, hw⟩
    exact (l0 _).symm
  · refine S.apart (X := X) ?_ (hI.1 _ (mem S.fg.foll) S.fg.foll).1
    have := (hI.1 _ (mem S.f0.foll) S.f0.foll).1
    rw [← S.p0, ← S.c0]; exact this

/-- **The follower `k₀` keeps its place then.** -/
theorem keeps (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hT : Turn col x k₀ ρ z) : z = x k₀ := by
  rcases SevenSeenService.foll_look h hW hH S.f0.foll hT with h1 | home | ⟨b₁, l₁, hl₁, ho₁, X, k, -, -, -, h2, -⟩
  · exact h1
  · rcases look_read h ho S.f0.foll hT home with h1 | ⟨c, X, V, -⟩
    · exact h1
    · refine (S.apart (X := X) ?_ (V.others g S.n0.symm S.fg.foll).1).elim
      have := (V.others k₁ S.n01 S.f1.foll).1
      rw [← S.p1, ← S.c1]; exact this
  · obtain rfl := own_unique S.lead.1 hl₁.1 (h.onCol S.f0.foll) S.o0 ho₁
    refine (S.levels (X := X) ?_ (h2 g S.fg.foll S.og S.n0.symm)).elim
    rw [← S.p1, ← S.c1]; exact h2 k₁ S.f1.foll S.o1 S.n01

/-- **The follower `g` keeps its place then, wherever the leaders are.**  A service needs followers of two colours.  If `g` takes the colour `a` of all others for its own, there is one
colour only; so `g` never obeys a signal for the rank of `a`.  If it takes its own colour, `l` is at no signal point for it.  A final phase fits only if `g` is below the row and `l` is
at `(b, R)`, which is excluded. -/
theorem still {u : Fin n} (h : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H)
    (lt : |(x k₁).1 - b| < |(x k₀).1 - b|) (fu : Inner n (x u).1) (nu : u ≠ g)
    (hu : ∀ β, Base n β → β ≠ b → |(x u).1 - β| < |(x g).1 - β| ∧ |(x u).1 - β| < |(x k₀).1 - β|) (hT : Turn col x g ρ z) : z = x g := by
  have hc0 := S.c0
  have hc1 := S.c1
  have cu := S.one _ nu fu
  have near := abs_le.1 S.near
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x g).1, 0) → z = x g := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x g) β
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd S.fg hu'
  rcases hs with ⟨hG, -⟩ | ⟨-, ht⟩
  swap
  · exact stay ht
  exfalso
  obtain ⟨c, hc, F, hF, -, X, hX⟩ := hG
  obtain ⟨P, hP⟩ : ∃ P, P = Paint n F (insert (((x g).1, (0 : ℝ)), c) Q) := ⟨_, rfl⟩
  rw [← hP] at hX
  have mem : ∀ {f}, f ≠ g → Inner n (x f).1 → (lower (x g).2 x f, col f) ∈ P := fun {f} hf hi => by
    rw [hP]
    exact Finset.mem_image.2 ⟨(lower (x g).2 x f, col f), Finset.mem_insert_of_mem (hQ.mem hf), Prod.ext rfl (ite_eq_left hi)⟩
  have own : (((x g).1, (0 : ℝ)), c) ∈ P := by
    rw [hP]
    exact Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext rfl (ite_eq_left S.fg)⟩
  -- who is in the picture
  have who : ∀ q ∈ P, ∃ i, q.1 = lower (x g).2 x i ∧ (Inner n (x i).1 → q.2 = if i = g then c else col i) := by
    intro q hq
    rw [hP] at hq
    obtain ⟨q₀, h1, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · exact ⟨g, Prod.ext rfl (sub_self _).symm, fun hi => by rw [ite_eq_left rfl]; exact ite_eq_left hi⟩
    · obtain ⟨i, hi, rfl⟩ := (hQ q₀).1 h1
      exact ⟨i, rfl, fun hi' => by rw [ite_eq_right hi]; exact ite_eq_left hi'⟩
  have pick : c = a ∨ c = col g := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact S.two i
  have ha : a ∈ palette col := hc0 ▸ mem_palette col k₀
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ha
  rcases pick with rfl | rfl
  swap
  · -- `g` takes its own colour
    have mem' : ∀ {f}, Foll n (x f).1 → (lower (x g).2 x f, col f) ∈ P := fun {f} hf => by
      by_cases hfg : f = g
      · subst hfg
        have : lower (x f).2 x f = ((x f).1, 0) := Prod.ext rfl (sub_self _)
        rw [this]; exact own
      · exact mem hfg (inner_of h hf)
    rcases hX with hX | hX
    · refine S.no_service h mem' (fun q hq hw => ?_) hX
      obtain ⟨i, hi, -⟩ := who q hq
      rw [hi] at hw ⊢
      rw [h.lead_one S.lead ⟨S.lead.1, hw⟩]
    · have r : ∀ j, row (X + (x g).2) j = row X j + (x g).2 := fun j => by unfold row; ring
      refine S.apart (X := X + (x g).2) ?_ ?_
      · have : |(x k₀).2 - (x g).2 - row X (rk (palette col) (col k₀))| ≤ 1 / 4 := (hX.1 _ (mem S.n0 S.f0) S.f0.foll).1
        rw [S.p0, hc0] at this
        rw [r]
        have e1 : R - (row X (rk (palette col) a) + (x g).2) = R - (x g).2 - row X (rk (palette col) a) := by ring
        rw [e1]; exact this
      · have : |0 - row X (rk (palette col) (col g))| ≤ 1 / 4 := (hX.1 _ own S.fg.foll).1
        unfold rowOf
        rw [r]
        have e1 : (x g).2 - (row X (rk (palette col) (col g)) + (x g).2) = 0 - row X (rk (palette col) (col g)) := by ring
        rw [e1]; exact this
  -- `g` takes the colour `a` of all others
  rcases hX with hX | hX
  · obtain ⟨⟨q, hq, q', hq', hf, hf', hne⟩, -⟩ := hX
    have all : ∀ q ∈ P, Foll n q.1.1 → q.2 = c := fun q hq hf => by
      obtain ⟨i, h1, h2⟩ := who q hq
      rw [h1] at hf
      have hi : Inner n (x i).1 := inner_of h hf
      rw [h2 hi]
      split_ifs with hig
      · rfl
      · exact S.one i hig hi
    exact hne ((all q hq hf).trans (all q' hq' hf').symm)
  -- a final phase: `k₀` calls nobody, so it is on its row; `g` can only call `l`
  have k0R : (lower (x g).2 x k₀).2 = R - (x g).2 := by
    show (x k₀).2 - (x g).2 = _
    rw [S.p0]
  have e0 : R - (x g).2 = row X (rk (palette col) c) := by
    by_contra hne
    have hne' : off (palette col) X (lower (x g).2 x k₀, col k₀) ≠ 0 := by
      unfold off
      rw [hc0]
      show (lower (x g).2 x k₀).2 - _ ≠ 0
      rw [k0R]; exact sub_ne_zero.2 hne
    obtain ⟨-, ⟨b₁, l₁, -, -, -, hb₁, hcl, -⟩, -⟩ := (hX.1 _ (mem S.n0 S.f0) S.f0.foll).2 hne'
    by_cases hbb : b₁ = b
    · subst hbb
      exact absurd (hcl _ (mem S.n1 S.f1) S.f1.foll (hc1.trans hc0.symm)) (not_le.2 lt)
    · exact absurd (hcl _ (mem nu fu) fu.foll (cu.trans hc0.symm)) (not_le.2 (hu b₁ hb₁ hbb).2)
  have eo : off (palette col) X (((x g).1, (0 : ℝ)), c) = (x g).2 - R := by
    show 0 - row X (rk (palette col) c) = _
    rw [← e0]; ring
  have hne : off (palette col) X (((x g).1, (0 : ℝ)), c) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 S.sep
  obtain ⟨-, ⟨b₁, l₁, hl₁, hw₁, hc₁, hb₁, hcl, hdir⟩, -⟩ := (hX.1 _ own S.fg.foll).2 hne
  by_cases hbb : b₁ = b
  swap
  · exact absurd (hcl _ (mem nu fu) fu.foll cu) (not_le.2 (hu b₁ hb₁ hbb).1)
  subst hbb
  have hlow : (x g).2 < R := by
    rcases hdir with ⟨h1, -⟩ | ⟨-, h1⟩
    · rw [eo] at h1; linarith
    · exact absurd S.og h1
  obtain ⟨i, hi, -⟩ := who l₁ hl₁
  obtain rfl := h.lead_one S.lead ⟨hb₁, by rw [hi] at hw₁; exact hw₁⟩
  have lR : (lower (x g).2 x l).2 < R - (x g).2 := by
    show (x l).2 - (x g).2 < _
    linarith [(S.edge hlow).1]
  rw [← hi] at lR
  rcases hX.2 b₁ hb₁ l₁ hl₁ hw₁ with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -⟩ | ⟨h1, -⟩
  · have h1 : l₁.1.2 = row X (rk (palette col) l₁.2) := h1
    rw [hc₁] at h1
    linarith
  · rw [h1] at lR
    unfold row at e0
    linarith
  · rw [hc₁] at h1
    linarith
  · exact hne (sub_eq_zero.2 (h1 _ own S.fg.foll))

/-- **Every other follower keeps its place then too**, whatever colour it takes for its own: `k₀`, `k₁` and `g` alone fit no level, so its gate is shut. -/
theorem shut {i : Fin n} (h : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Inner n (x i).1) (ng : i ≠ g) (i0 : i ≠ k₀) (i1 : i ≠ k₁)
    (hT : Turn col x i ρ z) : z = x i := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hi hu'
  rcases hs with ⟨hG, -⟩ | ⟨-, ht⟩
  swap
  · exact stay ht
  exfalso
  obtain ⟨c, -, F, -, -, X, hX⟩ := hG
  obtain ⟨P, hP⟩ : ∃ P, P = Paint n F (insert (((x i).1, (0 : ℝ)), c) Q) := ⟨_, rfl⟩
  rw [← hP] at hX
  have mem : ∀ {f}, f ≠ i → Inner n (x f).1 → (lower (x i).2 x f, col f) ∈ P := fun {f} hf hi => by
    rw [hP]
    exact Finset.mem_image.2 ⟨(lower (x i).2 x f, col f), Finset.mem_insert_of_mem (hQ.mem hf), Prod.ext rfl (ite_eq_left hi)⟩
  have who : ∀ q ∈ P, ∃ j, q.1 = lower (x i).2 x j := by
    intro q hq
    rw [hP] at hq
    obtain ⟨q₀, h1, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · exact ⟨i, Prod.ext rfl (sub_self _).symm⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q₀).1 h1
      exact ⟨j, rfl⟩
  have led : ∀ q ∈ P, Wide q.1.1 b → q.1 = lower (x i).2 x l := fun q hq hw => by
    obtain ⟨j, hj⟩ := who q hq
    rw [hj] at hw ⊢
    rw [h.lead_one S.lead ⟨S.lead.1, hw⟩]
  obtain ⟨v, hv⟩ : ∃ v, v = (x i).2 := ⟨_, rfl⟩
  rw [← hv] at mem led
  rcases hX with ⟨-, I2, -⟩ | hX
  · have one : ∀ {f}, f ≠ i → Inner n (x f).1 → Own b (x f).1 → (x f).2 = X + v ∨ (x f).2 = rowOf col (X + v) f ∨
        (x l = signalFor col x b (X + v) f ∧ (x f).2 < X + v) := fun {f} hfi hf ho => by
      rcases I2 _ (mem hfi hf) hf.foll with (h1 | h1) | ⟨b₁, hb₁, ho₁, ⟨-, h4⟩, q, hq, hw, h3⟩
      · have h1 : (x f).2 - v = X := h1
        exact .inl (by linarith)
      · have h1 : (x f).2 - v = X - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h1
        refine .inr (.inl ?_)
        show (x f).2 = X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)
        linarith
      · obtain rfl := own_unique S.lead.1 hb₁ (h.onCol hf.foll) ho ho₁
        have h4 : (x f).2 - v < X := h4
        have h5 := (led q hq hw).symm.trans h3
        have h6 : (x l).2 - v = X - Real.sin (ang n (palette col).card b (x f).1 (rk (palette col) (col f))) / 3 := congrArg Prod.snd h5
        have h7 : (x l).1 = (signalFor col x b (X + v) f).1 := by
          have := congrArg Prod.fst h5; exact this
        refine .inr (.inr ⟨Prod.ext h7 ?_, by linarith⟩)
        show (x l).2 = X + v - Real.sin (ang n (palette col).card b (x f).1 (rk (palette col) (col f))) / 3
        linarith
    have hg : R = X + v ∨ R = row (X + v) (rk (palette col) a) → False := fun hR => by
      rcases one ng.symm S.fg S.og with h1 | h1 | ⟨h1, h2⟩
      · exact S.levels hR (.inl h1)
      · exact S.levels hR (.inr h1)
      · exact S.nosig h hR h2 h1
    rcases one i0.symm S.f0 S.o0 with h1 | h1 | ⟨h1, -⟩
    · exact hg (.inl (S.p0.symm.trans h1))
    · exact hg (.inr (by rw [← S.p0, h1, ← S.c0]; rfl))
    rcases one i1.symm S.f1 S.o1 with h2 | h2 | ⟨h2, -⟩
    · exact hg (.inl (S.p1.symm.trans h2))
    · exact hg (.inr (by rw [← S.p1, h2, ← S.c1]; rfl))
    exact S.n01 (h.signal_inj (Ξ := X + v) (s := 1) S.lead.1 S.f1.foll S.o1 S.f0.foll S.o0 zero_le_one le_rfl (by rw [onWay_one, ← h1, ← h2])).2
  · have r : ∀ j, row (X + v) j = row X j + v := fun j => by unfold row; ring
    refine S.apart (X := X + v) ?_ ?_
    · have : |(x k₀).2 - v - row X (rk (palette col) (col k₀))| ≤ 1 / 4 := (hX.1 _ (mem i0.symm S.f0) S.f0.foll).1
      rw [S.p0, S.c0] at this
      rw [r]
      have e1 : R - (row X (rk (palette col) a) + v) = R - v - row X (rk (palette col) a) := by ring
      rw [e1]; exact this
    · have : |(x g).2 - v - row X (rk (palette col) (col g))| ≤ 1 / 4 := (hX.1 _ (mem ng.symm S.fg) S.fg.foll).1
      unfold rowOf
      rw [r]
      have e1 : (x g).2 - (row X (rk (palette col) (col g)) + v) = (x g).2 - v - row X (rk (palette col) (col g)) := by ring
      rw [e1]; exact this

end Left

/-- **The obeying follower in an orderly state**: if the leader holds the signal of `g`, and `g` waits on the level, then `g` may have any target between its row and the level. -/
theorem order_sent {y : Fin n → ℝ × ℝ} {q : ℝ} (h : Team x col e) (hC : Service.InOrder col x y R) (hl : Leads x b l) (fg : Foll n (x g).1) (og : Own b (x g).1)
    (xl : x l = signalFor col x b R g) (yl : y l = x l) (xg : (x g).2 = R) (q1 : rowOf col R g ≤ q) (q2 : q ≤ R) :
    Service.InOrder col x (Function.update y g ((x g).1, q)) R := by
  have ne : ∀ {β : ℝ} {p : Fin n}, Leads x β p → p ≠ g := fun hp hpg => h.not_foll hp (hpg ▸ fg)
  rcases hC with ⟨⟨S, O⟩ | F, L⟩
  · refine ⟨.inl ⟨⟨S.two, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩, L⟩
    · by_cases hfg : f = g
      · subst hfg
        rw [Function.update_self]
        exact ⟨rfl, .inr ⟨q1, q2.trans xg.ge, xg.le, b, l, hl, og, xl, by rw [Function.update_of_ne (ne hl)]; exact yl⟩⟩
      · rw [Function.update_of_ne hfg]
        refine ⟨(S.foll f hf).1, (S.foll f hf).2.imp id ?_⟩
        rintro ⟨h1, h2, h3, β, p, hp, h4, h5, h6⟩
        exact ⟨h1, h2, h3, β, p, hp, h4, h5, by rw [Function.update_of_ne (ne hp)]; exact h6⟩
    · rw [Function.update_of_ne (ne hp)]; exact S.lead β p hp
    · rw [Function.update_of_ne (ne hp)]; exact O β p hp
  · exfalso
    have h1 := (abs_le.1 (F.foll g fg).2.1).2
    unfold gap at h1
    linarith [rowOf_le col R g]

/-- A leader of an orderly state is not outside. -/
theorem order_in {y : Fin n → ℝ × ℝ} (h : Team x col e) (hC : Service.InOrder col x y R) (hl : Leads x b l) (b0 : b ≠ 0) : offs b (x l).1 ≤ 0 := by
  by_contra hc
  exact ((orderly_sound h hC.1).1 b hl.1 _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩) hl.2).2 (SevenStretch.outside_of_offs b0 (not_le.1 hc))

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k₀ k₁ u : Fin w.1.n}
  {s t T N J : ℕ} {H R o : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}

/-- There are two colours only: the one of `g` and the one of all other followers. -/
theorem only_two (K : Base8 r α c e b b' l l' g a H N J x₀ T) (i : Fin w.1.n) : w.1.col i = a ∨ w.1.col i = w.1.col g := by
  have foll : ∀ f, Inner w.1.n (plc r α c 0 f).1 → w.1.col f = a ∨ w.1.col f = w.1.col g := fun f hf => by
    by_cases hfg : f = g
    · exact .inr (by rw [hfg])
    · exact .inl (K.one f hfg hf)
  by_cases hi : Inner w.1.n (plc r α c 0 i).1
  · exact foll i hi
  unfold Inner at hi
  push Not at hi
  obtain ⟨β, h3, h4⟩ := hi
  obtain ⟨f, h5, h6⟩ := K.hP i (by rcases K.O.duo.third ⟨h3, h4⟩ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])
  rw [← h6]; exact foll f h5

/-- **After `g` has left the row, while its leader cannot serve it any more**, places and targets: `k₀` and `k₁` rest at `R`; `g` is off `R` on one side, by at most `1/4`; `l` is not above
`R`; and if `g` is below `R`, then `l` is below `R` and at most `o` inside.  Here `o` is less than the distance of the signal point of `g` from the base column. -/
structure Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l g k₀ k₁ : Fin w.1.n) (R o : ℝ) (t : ℕ) : Prop where
  r0 : (plc r α c t k₀).2 = R ∧ tgt r α c t k₀ = plc r α c t k₀
  r1 : (plc r α c t k₁).2 = R ∧ tgt r α c t k₁ = plc r α c t k₁
  gp : |(plc r α c t g).2 - R| ≤ 1 / 4
  gt : |(tgt r α c t g).2 - R| ≤ 1 / 4
  side : 0 < ((plc r α c t g).2 - R) * ((tgt r α c t g).2 - R)
  low : (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R
  pp : (plc r α c t g).2 < R → (-o ≤ offs b (plc r α c t l).1 ∧ -o ≤ offs b (tgt r α c t l).1) ∧ (plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R

/-- Then the places are `Left`, nobody is called home, and no leader has a good view. -/
theorem Astray.views (I : Astray r α c b l g k₀ k₁ R o t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (ho : ∀ t, offs b (signalFor w.1.col (plc r α c t) b R g).1 < -o) : Left w.1.col (plc r α c t) b R g k₀ k₁ l a ∧ (¬ ∃ H, HomeX (plc r α c t) H) ∧
      ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have D := K.O.duo
  have sep : (plc r α c t g).2 ≠ R := fun h => by
    have := I.side
    rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  have S : Left w.1.col (plc r α c t) b R g k₀ k₁ l a := by
    refine ⟨D.lead t, M.fg t, M.f0 t, M.f1 t, M.og t, M.o0 t, M.o1 t, M.n0, M.n1, fun h => ?_, fun i hi hf => K.one i hi (D.inner 0 hf), only_two K, K.ne.symm, I.r0.1, I.r1.1,
      sep, I.gp, I.low.1, fun hlt => ⟨(I.pp hlt).2.1, fun h => ?_⟩⟩
    · have := M.lt t
      rw [h] at this; exact lt_irrefl _ this
    · have h1 := ho t
      rw [← h] at h1
      linarith [(I.pp hlt).1.1]
  refine ⟨S, fun ⟨H', hH'⟩ => ?_, fun β p hp => ?_⟩
  · exact sep ((hH'.1 g (M.fg t)).trans ((hH'.1 k₀ (M.f0 t)).symm.trans I.r0.1))
  · by_cases z1 : 0 < offs b (plc r α c t l).1
    · exact SevenMixed.out_not_snd (D.lead t) z1 D.b0 p
    by_cases z2 : 0 < offs b' (plc r α c t l').1
    · exact SevenMixed.out_not_snd (D.lead' t) z2 D.b0' p
    exact S.blind (team_in D (not_lt.1 z1) (not_lt.1 z2)) hp

/-- **The state is kept by every event of an open run**, whatever the other half does. -/
theorem astray_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (o0 : 0 ≤ o)
    (ho : ∀ t, offs b (signalFor w.1.col (plc r α c t) b R g).1 < -o) (ht : t ≤ T) (I : Astray r α c b l g k₀ k₁ R o t) : Astray r α c b l g k₀ k₁ R o (t + 1) := by
  have O := K.O
  have D := O.duo
  obtain ⟨S, hH, hS⟩ := I.views K M ho
  have hW := O.no_wait ht
  have stay : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      (Team (plc r α c t) w.1.col e → tgt r α c (t + 1) i = plc r α c t i) → tgt r α c (t + 1) i = plc r α c t i := by
    intro i hi hT h
    by_cases z1 : 0 < offs b (plc r α c t l).1
    · exact SevenLastMono.out_stay O ht hi hT (D.lead t) z1
    by_cases z2 : 0 < offs b' (plc r α c t l').1
    · exact SevenLastMono.out_stay O ht hi hT (D.lead' t) z2
    exact h (team_in D (not_lt.1 z1) (not_lt.1 z2))
  have rest : ∀ {i}, tgt r α c t i = plc r α c t i → (Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) → tgt r α c (t + 1) i = plc r α c t i) →
      plc r α c (t + 1) i = plc r α c t i ∧ tgt r α c (t + 1) i = plc r α c (t + 1) i := by
    intro i h1 h2
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : plc r α c (t + 1) i = plc r α c t i := by rw [e1, h1, mix_self]
      exact ⟨e3, by rw [e2, h1, e3]⟩
    · exact ⟨by rw [e2], by rw [h2 hT, e2]⟩
  obtain ⟨a1, a2⟩ := rest I.r0.2 fun hT => stay (M.f0 t) hT fun h => S.keeps h D.even hW hH hT
  obtain ⟨a3, a4⟩ := rest I.r1.2 fun hT => stay (M.f1 t) hT fun h => S.swap.keeps h D.even hW hH hT
  -- the height of a robot in a move
  have mv : ∀ {i β}, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β →
      (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := fun h => by rw [h]; rfl
  have hg : (|(plc r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧
      0 < ((plc r α c (t + 1) g).2 - R) * ((tgt r α c (t + 1) g).2 - R)) ∧ ((plc r α c (t + 1) g).2 < R → (plc r α c t g).2 < R) := by
    have p := abs_le.1 I.gp
    have q := abs_le.1 I.gt
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 := mv e1
      rcases lt_or_gt_of_ne S.sep with h1 | h1
      · have h2 : (tgt r α c t g).2 < R := by
          by_contra h
          have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 (not_lt.1 h))
          linarith [I.side]
        have h3 : (plc r α c (t + 1) g).2 < R := by
          rw [e3]
          rcases b1.eq_or_lt with rfl | b1
          · linarith
          · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 h1), mul_nonneg b0 (sub_pos.2 h2).le]
        refine ⟨⟨?_, by rw [e2]; exact I.gt, by rw [e2]; exact mul_pos_of_neg_of_neg (sub_neg.2 h3) (sub_neg.2 h2)⟩, fun _ => h1⟩
        rw [e3]
        exact abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩
      · have h1' : 0 < (plc r α c t g).2 - R := sub_pos.2 h1
        have h2 : 0 < (tgt r α c t g).2 - R := (mul_pos_iff_of_pos_left h1').1 I.side
        have h3 : R < (plc r α c (t + 1) g).2 := by
          rw [e3]
          rcases b1.eq_or_lt with rfl | b1
          · linarith
          · nlinarith [mul_pos (sub_pos.2 b1) h1', mul_nonneg b0 h2.le]
        refine ⟨⟨?_, by rw [e2]; exact I.gt, by rw [e2]; exact mul_pos (sub_pos.2 h3) h2⟩, fun h => absurd h (not_lt.2 h3.le)⟩
        rw [e3]
        exact abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩
    · have e3 := stay (M.fg t) hT fun h => S.still h hW hH (M.lt t) (M.fu t) M.nu (M.away t) hT
      rw [e3, e2]
      exact ⟨⟨I.gp, I.gp, mul_self_pos.2 (sub_ne_zero.2 S.sep)⟩, fun h => h⟩
  have hp : ((plc r α c (t + 1) l).2 ≤ R ∧ (tgt r α c (t + 1) l).2 ≤ R) ∧ ((plc r α c t g).2 < R →
      (-o ≤ offs b (plc r α c (t + 1) l).1 ∧ -o ≤ offs b (tgt r α c (t + 1) l).1) ∧ (plc r α c (t + 1) l).2 < R ∧ (tgt r α c (t + 1) l).2 < R) := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 := mv e1
      have e4 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
        rw [e1]; exact offs_mix D.b0 _ _ _
      rw [e2, e3, e4]
      refine ⟨⟨by nlinarith [I.low.1, I.low.2], I.low.2⟩, fun h => ?_⟩
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := I.pp h
      refine ⟨⟨by nlinarith, i2⟩, ?_, i4⟩
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 i3), mul_nonneg b0 (sub_pos.2 i4).le]
    · obtain ⟨h1, h2⟩ := D.symm.bad_mono hl ⟨hH, hS b l (D.lead t)⟩
      rw [e2]
      refine ⟨⟨I.low.1, h2.trans I.low.1⟩, fun h => ?_⟩
      obtain ⟨⟨i1, -⟩, i3, -⟩ := I.pp h
      exact ⟨⟨i1, (le_min (by linarith) i1).trans h1⟩, i3, h2.trans_lt i3⟩
  exact ⟨⟨by rw [a1]; exact I.r0.1, a2⟩, ⟨by rw [a3]; exact I.r1.1, a4⟩, hg.1.1, hg.1.2.1, hg.1.2.2, hp.1, fun h => hp.2 (hg.2 h)⟩

/-- **Such a state ends the start**: nobody has a good view any more. -/
theorem astray_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (o0 : 0 ≤ o)
    (ho : ∀ t, offs b (signalFor w.1.col (plc r α c t) b R g).1 < -o) (I : Astray r α c b l g k₀ k₁ R o s) (hE : r.EpochsBetween (J + (N + 2) + 1) s T) : False := by
  have O := K.O
  have D := O.duo
  obtain ⟨u₁, E₁, hE⟩ := hE
  obtain ⟨v, E₂, E₃⟩ := epochs_add J hE
  have h1 : s ≤ u₁ := E₁.1
  have h2 := epochs_le E₂
  have h3 := epochs_le E₃
  have all : ∀ t, s ≤ t → t ≤ T → Astray r α c b l g k₀ k₁ R o t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => I
    | succ t ht ih => exact fun h => astray_next K M o0 ho (by omega) (ih (by omega))
  have home : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 => ((all t t1 t2).views K M ho).2.1
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E₁ l
  obtain ⟨hB, hR⟩ := O.rels K.low
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN := K.hN
  have hJ := K.hJ
  have low := SevenCalledBack.Duo.bad_out D.symm (s := s) (T := T) (V := R) (g := k₀)
    (fun t t1 t2 _ => ⟨home t t1 t2.le, ((all t t1 t2.le).views K M ho).2.2 b l (D.lead t)⟩) (fun t ht => O.no_wait ht) (M.f0 s)
    (fun t t1 t2 => (all t t1 t2).r0.1) q1 q3 q2 E₂ h3 (by
      have := ((hR u₁ (by omega)).1 k₀ (M.f0 u₁)).1.1
      rw [(all u₁ h1 (by omega)).r0.1] at this
      linarith)
  refine O.symm.still hB (fun t ht => (hR t ht).symm) (M.f0 0) (s := v) (fun t t1 t2 => ?_) (fun t t1 t2 => home t (by omega) t2) (by linarith) E₃
  rw [(all t (by omega) t2).r0.1]
  exact low t t1 t2

/-- **The follower `g` is lost for its leader.**  The start is over in time if `g` is above the row, wherever its leader is; and if `g` is below the row and the leader has left its base
and is not sent to the signal point of `g`.  No order of the colours is assumed: case (iii) of `SevenLastHeld` is contained, except where it is case (ii). -/
theorem offRow_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (L : OffRow r α c b l g R t)
    (hc : R < (plc r α c t g).2 ∨ (plc r α c t l ≠ (b, R) ∧ tgt r α c t l ≠ signalFor w.1.col (plc r α c t) b R g)) (hE : r.EpochsBetween (J + (N + 2) + 1) t T) :
    False := by
  have D := K.O.duo
  have n8 := K.n8
  obtain ⟨s, s', s0, ss, s1, f1, f2⟩ := L.ray
  have on : OnCol w.1.n (plc r α c t g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) (M.fg t)⟩
  have k1 := rk_pos (mem_palette w.1.col g)
  have k2 := rk_le (palette w.1.col) (w.1.col g)
  obtain ⟨s₂, a₂, d, -, -, hd, -, -, e1⟩ := sig_form (D.lead t).1 on (M.og t) (M.fg t).foll k1 k2
  have hS2 : (signalFor w.1.col (plc r α c t) b R g).2 = R - d := congrArg Prod.snd (e1 R)
  have hC : 0 < Real.cos (Real.pi / w.1.n) := by
    have hn : (8 : ℝ) ≤ w.1.n := by exact_mod_cast n8
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := div_pos Real.pi_pos (by linarith : (0 : ℝ) < w.1.n); linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have same : ∀ τ, signalFor w.1.col (plc r α c τ) b R g = signalFor w.1.col (plc r α c t) b R g := fun τ => by
    unfold signalFor; rw [D.column τ (M.fg t)]
  obtain ⟨A, hA⟩ : ∃ A, A = -offs b (signalFor w.1.col (plc r α c t) b R g).1 := ⟨_, rfl⟩
  have A0 : 0 < A := by
    have := (sig_offs (D.lead t).1 D.b0 on (M.og t) (M.fg t).foll (M.one t) k1 k2 R).1
    have h2 : offs b (signalFor w.1.col (plc r α c t) b R g).1 ≤ -(Real.cos (Real.pi / w.1.n) / 3) := this
    linarith
  have high : ∀ q : ℝ, (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).2 = R - q * d := fun q => by
    show R + q * ((signalFor w.1.col (plc r α c t) b R g).2 - R) = _
    rw [hS2]; ring
  have way : ∀ q : ℝ, offs b (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).1 = -(q * A) := fun q => by
    have : offs b (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).1 = q * offs b (signalFor w.1.col (plc r α c t) b R g).1 := by
      rw [SevenReturns.offs_end D.b0, SevenReturns.offs_end D.b0]
      show Real.sign b * (b + q * (_ - b) - b) = _
      ring
    rw [this, hA]; ring
  have s0' := s0.trans ss
  have low : (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R := by
    rw [f1, f2, high, high]
    exact ⟨by nlinarith, by nlinarith⟩
  have h0 := L.half k₀ M.n0 (M.f0 t) (M.o0 t)
  have h1 := L.half k₁ M.n1 (M.f1 t) (M.o1 t)
  rcases hc with hc | ⟨p0, p1⟩
  · exact astray_ends K M (o := 0) le_rfl (fun τ => by rw [same]; linarith) ⟨h0, h1, L.gp, L.gt, L.side, low, fun h => absurd h (not_lt.2 hc.le)⟩ hE
  have hs0 : 0 < s := lt_of_le_of_ne s0 fun h => p0 (by rw [f1, ← h, onWay_zero])
  have hs1 : s' < 1 := lt_of_le_of_ne s1 fun h => p1 (by rw [f2, h, onWay_one])
  refine astray_ends K M (o := s' * A) (by positivity) (fun τ => by rw [same]; nlinarith) ⟨h0, h1, L.gp, L.gt, L.side, low, fun _ => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ hE
  · rw [f1, way]; nlinarith
  · rw [f2, way]
  · rw [f1, high]; nlinarith [mul_pos hs0 hd]
  · rw [f2, high]; nlinarith [mul_pos (hs0.trans_le ss) hd]

/-- **From `Begins`, for the half of `g`**: in time `g` leaves the row, and then it is below the row, and the place of the leader `l` of the half is still `(b, R)` or `l` is sent to the
signal point of `g`. -/
theorem offRow_of_half (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s < τ ∧ τ ≤ T ∧ Own b (plc r α c τ g).1 ∧ OffRow r α c b l g R τ ∧ (plc r α c τ g).2 < R ∧
      (plc r α c τ l = (b, R) ∨ tgt r α c τ l = signalFor w.1.col (plc r α c τ) b R g) := by
  obtain ⟨k₀, k₁, u, M⟩ := nest_ex K og C
  obtain ⟨v, E₁, E₂⟩ := epochs_fewer (a' := J + (N + 2) + 1 + 1) hE (by unfold sunkEpochs; omega)
  have hv := epochs_le E₂
  obtain ⟨τ, h1, h2, L⟩ := left_of_begins K M B E₁ hv
  have sep : (plc r α c τ g).2 ≠ R := fun h => by
    have := L.side
    rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  refine ⟨τ, h1, h2.trans hv, M.og τ, L, ?_⟩
  by_contra hno
  refine offRow_ends K M L ?_ (epochs_earlier h2 E₂)
  rcases lt_or_gt_of_ne sep with h | h
  · refine .inr ⟨fun q => hno ⟨h, .inl q⟩, fun q => hno ⟨h, .inr q⟩⟩
  · exact .inl h

/-- **A last step at rest for `n ≥ 8`.**  The start is over in time, or at some time the follower `g` has left the row downwards with its old target, and the leader `p` of its half is
still at `(β, R)` or is sent to the signal point of `g`.  The order of the two colours plays no part any more. -/
theorem over_or_offRow_of_restStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a β p R τ, t < τ ∧ τ ≤ T ∧ a ≠ w.1.col g ∧ (∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a) ∧
      Leads (plc r α c τ) β p ∧ Own β (plc r α c τ g).1 ∧ OffRow r α c β p g R τ ∧ (plc r α c τ g).2 < R ∧
      (plc r α c τ p = (β, R) ∨ tgt r α c τ p = signalFor w.1.col (plc r α c τ) β R g) := by
  rcases over_or_begins_of_restStep D n8 hF hH hN hJ h0 hb h hE with h | ⟨g, a, R, s, K, C, h1, -, B, E⟩
  · exact .inl h
  have one : ∀ τ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a := fun τ i hi hi' => K.one i hi (D.inner 0 hi')
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    have hh : b' = -b := by
      rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
        | exact absurd (h2.trans h1.symm) D.ne
        | exact absurd (h1.trans h2.symm) D.ne
        | linarith
    unfold Own
    rw [hh]
    rcases le_total 0 ((plc r α c t g).1 * b) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rcases ho with ho | ho
  · obtain ⟨τ, h3, h4, h5, h6, h7⟩ := offRow_of_half K ho C B E
    exact .inr ⟨g, a, _, l, R, τ, h1.trans_lt h3, h4, K.ne, one τ, D.lead τ, h5, h6, h7⟩
  · obtain ⟨τ, h3, h4, h5, h6, h7⟩ := offRow_of_half K.symm ho C B E
    exact .inr ⟨g, a, _, l', R, τ, h1.trans_lt h3, h4, K.ne, one τ, D.lead' τ, h5, h6, h7⟩

/-! ## While the leader is on its way to the signal point of `g` -/

/-- **`l` is on its way to the signal point `Z` of `g`**, and off its base: `k₀`, `k₁` rest at `R`; `g` and its target are below `R` by at most `1/4`; and **all the rest is in order**: with
`l` put at `Z` the places and targets are those of an orderly state under `R`.  So the other leader and its half are in order too. -/
structure Sent (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l g k₀ k₁ : Fin w.1.n) (R : ℝ) (Z : ℝ × ℝ) (t : ℕ) : Prop where
  r0 : (plc r α c t k₀).2 = R ∧ tgt r α c t k₀ = plc r α c t k₀
  r1 : (plc r α c t k₁).2 = R ∧ tgt r α c t k₁ = plc r α c t k₁
  gl : (plc r α c t g).2 < R ∧ (tgt r α c t g).2 < R
  gp : R - 1 / 4 ≤ (plc r α c t g).2 ∧ R - 1 / 4 ≤ (tgt r α c t g).2
  ray : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ plc r α c t l = onWay b R Z s
  aim : tgt r α c t l = Z
  ord : Team (Function.update (plc r α c t) l Z) w.1.col e ∧ Service.InOrder w.1.col (Function.update (plc r α c t) l Z) (Function.update (tgt r α c t) l Z) R

variable {Z : ℝ × ℝ} {f₀ f₁ : Fin w.1.n}

/-- An open run is in no orderly state. -/
theorem open_not_order (K : Base8 r α c e b b' l l' g a H N J x₀ T) (ht : t ≤ T) (h1 : Team (plc r α c t) w.1.col e) (h2 : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) R) :
    False :=
  K.O.3 t ht (.inl ((Service.clean_iff K.O.duo.n5 K.O.duo.two w.2.2.2).2 ⟨(K.O.duo.stay t).framed, fun _ _ hp => h1.lead_near hp, R, h2⟩))

/-- **`l` has not arrived yet**: on arrival the state would be clean. -/
theorem Sent.short (I : Sent r α c b e l g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (ht : t ≤ T) : plc r α c t l ≠ Z := by
  intro h
  obtain ⟨h1, h2⟩ := I.ord
  have e1 : Function.update (plc r α c t) l Z = plc r α c t := by rw [← h]; exact Function.update_eq_self _ _
  have e2 : Function.update (tgt r α c t) l Z = tgt r α c t := by rw [← I.aim]; exact Function.update_eq_self _ _
  rw [e1] at h1
  rw [e1, e2] at h2
  exact open_not_order K ht h1 h2

/-- **The view while `l` is on its way**: a team with no leader outside, the places are `Left`, nobody is called home. -/
theorem Sent.views (I : Sent r α c b e l g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (ht : t ≤ T) :
    Team (plc r α c t) w.1.col e ∧ Left w.1.col (plc r α c t) b R g k₀ k₁ l a ∧ (¬ ∃ H, HomeX (plc r α c t) H) ∧ offs b' (plc r α c t l').1 ≤ 0 := by
  have D := K.O.duo
  have hs := I.short K ht
  have lg : l ≠ g := fun h => M.fg 0 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  have ll : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
  obtain ⟨h1, h2⟩ := I.ord
  have eg : Function.update (plc r α c t) l Z g = plc r α c t g := Function.update_of_ne lg.symm _ _
  have sg : signalFor w.1.col (Function.update (plc r α c t) l Z) b R g = Z :=
    (show _ = signalFor w.1.col (plc r α c t) b R g by unfold signalFor; rw [eg]).trans (hZ t)
  obtain ⟨s, s0, s1, f1⟩ := I.ray
  obtain ⟨-, q2, q3, -, -, -, q7⟩ := h1.way_facts (col := w.1.col) (Ξ := R) (f := g) (D.lead t).1 (by rw [eg]; exact (M.fg t).foll) (by rw [eg]; exact M.og t) s0.le s1
  rw [sg, ← f1] at q2 q3 q7
  have z1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => q2 (SevenStretch.outside_of_offs D.b0 h)
  have z2 : offs b' (plc r α c t l').1 ≤ 0 := by
    have hl : Leads (Function.update (plc r α c t) l Z) b' l' := ⟨(D.lead' t).1, by rw [Function.update_of_ne ll]; exact (D.lead' t).2⟩
    have := order_in h1 h2 hl D.b0'
    rwa [Function.update_of_ne ll] at this
  refine ⟨team_in D z1 z2, ⟨D.lead t, M.fg t, M.f0 t, M.f1 t, M.og t, M.o0 t, M.o1 t, M.n0, M.n1, fun h => ?_, fun i hi hf => K.one i hi (D.inner 0 hf), only_two K, K.ne.symm, I.r0.1,
    I.r1.1, I.gl.1.ne, abs_le.2 ⟨by linarith [I.gp.1], by linarith [I.gl.1]⟩, q3, fun _ => ⟨lt_of_le_of_ne q3 fun h => s0.ne' (q7 h), by rw [hZ t]; exact hs⟩⟩, fun ⟨H', hH'⟩ => ?_, z2⟩
  · have := M.lt t
    rw [h] at this; exact lt_irrefl _ this
  · have e1 := (hH'.1 g (M.fg t)).trans ((hH'.1 k₀ (M.f0 t)).symm.trans I.r0.1)
    linarith [I.gl.1]

/-- A robot is a follower or one of the two leaders. -/
theorem foll_or_lead (D : Duo r α c e b b' l l') (t : ℕ) (i : Fin w.1.n) : Inner w.1.n (plc r α c t i).1 ∨ i = l ∨ i = l' := by
  by_cases hi : Inner w.1.n (plc r α c t i).1
  · exact .inl hi
  unfold Inner at hi
  push Not at hi
  obtain ⟨β, h3, h4⟩ := hi
  rcases D.third ⟨h3, h4⟩ with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **One event while `l` is on its way**, without a look of the other leader, keeps the state. -/
theorem sent_next (I : Sent r α c b e l g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (ht : t ≤ T) (hno : ¬ r.Looks t l') : Sent r α c b e l g k₀ k₁ R Z (t + 1) := by
  have O := K.O
  have D := O.duo
  obtain ⟨tm, S, hH, -⟩ := I.views K M hZ ht
  have hW := O.no_wait ht
  by_cases hL : ∃ i, r.Looks t i
  · -- a look: the robot is a follower, and it stays
    obtain ⟨i, hi⟩ := hL
    obtain ⟨q1, q2, q3⟩ := D.look hi
    have il : i ≠ l := fun h => I.short K ht (by rw [← I.aim, ← h, q1])
    have hf : Inner w.1.n (plc r α c t i).1 := by
      rcases foll_or_lead D t i with h | h | h
      · exact h
      · exact absurd h il
      · exact absurd (h ▸ hi) hno
    have st : tgt r α c (t + 1) i = plc r α c t i := by
      by_cases h1 : i = g
      · subst h1; exact S.still tm hW hH (M.lt t) (M.fu t) M.nu (M.away t) q3
      by_cases h2 : i = k₀
      · subst h2; exact S.keeps tm D.even hW hH q3
      by_cases h3 : i = k₁
      · subst h3; exact S.swap.keeps tm D.even hW hH q3
      exact S.shut tm hW hH hf h1 h2 h3 q3
    have et : tgt r α c (t + 1) = tgt r α c t := by
      funext j
      by_cases hj : j = i
      · rw [hj, st, q1]
      rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hi) hj
    exact ⟨by rw [q2, et]; exact I.r0, by rw [q2, et]; exact I.r1, by rw [q2, et]; exact I.gl, by rw [q2, et]; exact I.gp, by rw [q2]; exact I.ray, by rw [et]; exact I.aim,
      by rw [q2, et]; exact I.ord⟩
  -- a move
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have rest : ∀ {k}, (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k → (plc r α c (t + 1) k).2 = R ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
    rintro k ⟨h1, h2⟩
    have h3 : plc r α c (t + 1) k = plc r α c t k := by rw [e1, h2, mix_self]
    exact ⟨by rw [h3]; exact h1, by rw [e2, h2, h3]⟩
  have eg : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
  have hord := Service.inOrder_stop I.ord.1 I.ord.2 (s := fun i => if i = l then 0 else β i) (fun i => by
    by_cases hi : i = l
    · simp [hi]
    · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
  have ex : (fun j => partWay (Function.update (plc r α c t) l Z j) (Function.update (tgt r α c t) l Z j) ((fun i => if i = l then (0 : ℝ) else β i) j)) =
      Function.update (plc r α c (t + 1)) l Z := by
    funext j
    by_cases hj : j = l
    · rw [hj, Function.update_self, Function.update_self, Function.update_self, mix_self]
    · simp only [ite_eq_right hj]; rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj, e1]
  rw [ex] at hord
  obtain ⟨s, s0, s1, f1⟩ := I.ray
  have p1 := I.gl
  have p2 := I.gp
  have g0 := b0 g
  have g1 := b1 g
  refine ⟨rest I.r0, rest I.r1, ⟨?_, by rw [e2]; exact p1.2⟩, ⟨?_, by rw [e2]; exact p2.2⟩, ⟨s + β l * (1 - s), ?_, ?_, ?_⟩, by rw [e2]; exact I.aim, by rw [funext e2]; exact hord⟩
  · rw [eg]
    rcases g1.eq_or_lt with h | h
    · rw [h]; linarith [p1.2]
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 p1.1), mul_nonneg g0 (sub_pos.2 p1.2).le]
  · rw [eg]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p2.1), mul_nonneg g0 (sub_nonneg.2 p2.2)]
  · have := mul_nonneg (b0 l) (sub_nonneg.2 s1); linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 (b1 l)) (sub_nonneg.2 s1)]
  · rw [e1, f1, I.aim]
    have : Z = onWay b R Z 1 := (onWay_one _ _ _).symm
    conv_lhs => rw [this]
    rw [onWay_one, ← mix_onWay, onWay_one]

/-- **The other leader looks before `l` arrives**, and at its first look the state is still kept. -/
theorem sent_look {v : ℕ} (I : Sent r α c b e l g k₀ k₁ R Z s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (sv : s ≤ v) (hv : v ≤ T) (hl : r.Looks v l') :
    ∃ t, s ≤ t ∧ t ≤ v ∧ r.Looks t l' ∧ Sent r α c b e l g k₀ k₁ R Z t := by
  by_contra hno
  push Not at hno
  have all : ∀ t, s ≤ t → t ≤ v → Sent r α c b e l g k₀ k₁ R Z t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => I
    | succ t ht ih => exact fun h => sent_next (ih (by omega)) K M hZ (by omega) fun h' => hno t ht (by omega) h' (ih (by omega))
  exact hno v sv le_rfl hl (all v sv le_rfl)

/-- **A leader that looks at its home place in a bad view ends the start**, if two followers of its half, other than `g`, rest on the row and the other leader is not above the row when
it is inside: its new target is under the home line (`SevenLastMono.over_of_sunk`). -/
theorem base_look_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (n0 : f₀ ≠ g) (n1 : f₁ ≠ g) (i0 : Inner w.1.n (plc r α c t f₀).1) (i1 : Inner w.1.n (plc r α c t f₁).1)
    (o0 : Own b' (plc r α c t f₀).1) (o1 : Own b' (plc r α c t f₁).1) (lt : |(plc r α c t f₁).1 - b'| < |(plc r α c t f₀).1 - b'|)
    (p0 : (plc r α c t f₀).2 = R ∧ tgt r α c t f₀ = plc r α c t f₀) (p1 : (plc r α c t f₁).2 = R ∧ tgt r α c t f₁ = plc r α c t f₁)
    (hl : r.Looks t l') (hp : plc r α c t l' = (b', R)) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (pin : (offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0) → (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R) (ht : t ≤ T)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  have D := K.O.duo
  have n8 := K.n8
  obtain ⟨-, q2, -⟩ := D.look hl
  have oth : ∀ {j}, j ≠ l' → tgt r α c (t + 1) j = tgt r α c t j := fun {j} hj => by
    rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
    · exact h
    · exact absurd (SevenNoSink.looks_same hj' hl) hj
  obtain ⟨W, -, hmin, o₁, h₁, β, b0, b1, hA, e1, e2, hd⟩ := K.O.bad_look ht hl hH hS
  have a1 : offs b' (plc r α c t l').1 = 0 := by rw [hp]; exact offs_base D.b0'
  have a2 : (plc r α c t l').2 = R := by rw [hp]
  rw [a1, a2] at hA hd
  rw [a1] at e1
  rw [a2] at e2
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hW : W ≤ R := p0.1 ▸ hmin f₀ i0
  have bp : 0 < β := by
    refine lt_of_le_of_ne b0 fun h => ?_
    subst h
    rcases hd with h | h
    · norm_num at h
    · have := pow_pos D.step_pos 2
      rw [e1, e2] at h
      have e3 : (0 + 0 * (o₁ - 0) - 0) ^ 2 + (R + 0 * (h₁ - R) - R) ^ 2 = 0 := by ring
      rw [e3] at h
      linarith
  have und : 0 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ SevenLastMono.Under b' R (tgt r α c (t + 1) l') := by
    unfold SevenLastMono.Under
    rw [e1, e2]
    rcases hA with ⟨h, -⟩ | ⟨-, -, h1, h2⟩ | ⟨h, -⟩ | ⟨-, h1, h2, h3⟩
    · norm_num at h
    · subst h1 h2
      have m : 0 < min (0 + β * (1 / 2 - 0)) (2 / 5 : ℝ) := lt_min (by linarith) (by norm_num)
      refine ⟨by linarith, .inl ?_⟩
      have e3 : h₁ + β * (h₁ - h₁) = h₁ := by ring
      rw [e3]; linarith
    · exfalso; linarith
    · subst h2 h3
      have e4 : min (0 : ℝ) (2 / 5) = 0 := min_eq_left (by norm_num)
      have e5 : (0 : ℝ) + β * (0 - 0) = 0 := by ring
      rw [e5, e4]
      exact ⟨le_rfl, .inl (by nlinarith [mul_pos bp (sub_pos.2 h1)])⟩
  have fl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => hf _ (D.lead' t).1 (h ▸ (D.lead' t).2)
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
  obtain ⟨u, -, un, -, iu, -, ou, -, -⟩ := K.pair (D.lead t).1 t
  have one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => K.one i h1 (D.inner 0 h2)
  have on : OnCol w.1.n (plc r α c t u).1 := ⟨e u, (e u).isLt, Settle.inner_at D.n5 (D.cells t) iu⟩
  have on₀ : OnCol w.1.n (plc r α c t f₀).1 := ⟨e f₀, (e f₀).isLt, Settle.inner_at D.n5 (D.cells t) i0⟩
  have near : |R - R| ≤ 1 / 4 := by rw [sub_self, abs_zero]; norm_num
  obtain ⟨u', h1, h2⟩ := SevenLastMono.over_of_sunk (R := R) (s := t + 1) D (by omega) K.O.frame K.low K.hN K.hJ K.hP (k₀ := f₀) (k₁ := f₁) (u := u)
    (by
      rw [q2]
      exact ⟨i0.foll, i1.foll, iu.foll, (one f₁ n1 i1).trans (one f₀ n0 i0).symm, (one u un iu).trans (one f₀ n0 i0).symm, lt,
        own_closer (D.lead t).1 on ou fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 on₀ h o0), o0, o1⟩)
    (by rw [q2]; exact i0) (by rw [q2]; exact i1) (by rw [q2]; exact iu)
    ⟨by rw [q2]; exact p0.1, by rw [oth (fl i0), p0.2]; exact p0.1, by rw [q2, p1.1]; exact near, by rw [oth (fl i1), p1.2, p1.1]; exact near,
      by
        unfold SevenHaltSix.Rim
        rw [q2, a1]
        exact ⟨le_rfl, und.1, fun h => absurd h (lt_irrefl _)⟩,
      by
        unfold SevenLastMono.Below
        rw [q2, a1, a2, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        linarith,
      und.2, by rw [q2, oth ll]; exact pin⟩ hE
  exact K.O.opn u' h1 h2

/-- A follower of an orderly service that is on the level rests there, if its leader is on the base column. -/
theorem rest_at_home {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β R : ℝ} {p f : Fin n} (h : Team x col e) (S : Serve col x y R) (hp : Leads x β p)
    (h0 : (x p).1 = β) (hf : Foll n (x f).1) (ho : Own β (x f).1) : y f = x f := by
  rcases (S.foll f hf).2 with h1 | ⟨-, -, -, β₁, q, hq, o1, h2, -⟩
  · exact h1.1
  exfalso
  obtain rfl := own_unique hp.1 hq.1 (h.onCol hf) ho o1
  obtain rfl := h.lead_one hp hq
  have := (h.way_facts (col := col) (Ξ := R) hp.1 hf ho zero_le_one le_rfl).2.2.2.2.2.1
  rw [onWay_one, ← h2] at this
  exact one_ne_zero (this h0)

/-- **Case (ii), the other leader at home**: if it looks from its base column while `l` is on its way to the signal point of `g`, and two followers of its half are still on the row, the
start is over in time. -/
theorem sent_home_ends (I : Sent r α c b e l g k₀ k₁ R Z t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (ht : t ≤ T) (hl : r.Looks t l') (h0 : (plc r α c t l').1 = b')
    (i0 : Inner w.1.n (plc r α c t f₀).1) (i1 : Inner w.1.n (plc r α c t f₁).1) (o0 : Own b' (plc r α c t f₀).1) (o1 : Own b' (plc r α c t f₁).1) (ne : f₁ ≠ f₀)
    (p0 : (plc r α c t f₀).2 = R) (p1 : (plc r α c t f₁).2 = R) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  have D := K.O.duo
  obtain ⟨tm, S, hH, -⟩ := I.views K M hZ ht
  obtain ⟨h1, h2⟩ := I.ord
  have ll : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
  have fl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ l := fun hf h => hf _ (D.lead t).1 (h ▸ (D.lead t).2)
  have hlead : Leads (Function.update (plc r α c t) l Z) b' l' := ⟨(D.lead' t).1, by rw [Function.update_of_ne ll]; exact (D.lead' t).2⟩
  have hx0 : (Function.update (plc r α c t) l Z l').1 = b' := by rw [Function.update_of_ne ll]; exact h0
  -- the state is a service, since `k₀` is on the level
  have hS : Serve w.1.col (Function.update (plc r α c t) l Z) (Function.update (tgt r α c t) l Z) R := by
    rcases h2.1 with h | F
    · exact h.1
    exfalso
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne (fl (M.f0 t))]; exact (M.f0 t).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne (fl (M.f0 t)), I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have hrest : ∀ {f}, Inner w.1.n (plc r α c t f).1 → Own b' (plc r α c t f).1 → tgt r α c t f = plc r α c t f := fun {f} hf ho => by
    have := rest_at_home h1 hS hlead hx0 (f := f) (by rw [Function.update_of_ne (fl hf)]; exact hf.foll) (by rw [Function.update_of_ne (fl hf)]; exact ho)
    rwa [Function.update_of_ne (fl hf), Function.update_of_ne (fl hf)] at this
  have hp : plc r α c t l' = (b', R) := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b' l' hlead
    have hs := (h1.way_facts (col := w.1.col) (Ξ := R) hlead.1 hf ho s0 s1).2.2.2.2.2.1 (by rw [← ex]; exact hx0)
    rw [hs, onWay_zero, Function.update_of_ne ll] at ex
    exact ex
  have away : ∀ {f}, Inner w.1.n (plc r α c t f).1 → Own b' (plc r α c t f).1 → f ≠ g := fun {f} hf ho h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.foll) (M.og t) ho)
  have low : (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R := by
    refine ⟨S.low, ?_⟩
    have eg : Function.update (plc r α c t) l Z g = plc r α c t g := Function.update_of_ne (fl (M.fg t)).symm.symm _ _
    have := (tm.way_facts (col := w.1.col) (Ξ := R) (f := g) (D.lead t).1 (M.fg t).foll (M.og t) zero_le_one le_rfl).2.2.1
    rw [onWay_one, hZ t] at this
    rw [I.aim]; exact this
  rcases lt_trichotomy (|(plc r α c t f₁).1 - b'|) (|(plc r α c t f₀).1 - b'|) with h | h | h
  · exact base_look_ends K (away i0 o0) (away i1 o1) i0 i1 o0 o1 h ⟨p0, hrest i0 o0⟩ ⟨p1, hrest i1 o1⟩ hl hp hH (S.blind tm (D.lead' t)) (fun _ => low) ht hE
  · exact ne (tm.foll_inj i1.foll i0.foll (dist_one D.even (D.lead' t).1 (tm.onCol i1.foll) (tm.onCol i0.foll) h))
  · exact base_look_ends K (away i1 o1) (away i0 o0) i1 i0 o1 o0 h ⟨p1, hrest i1 o1⟩ ⟨p0, hrest i0 o0⟩ hl hp hH (S.blind tm (D.lead' t)) (fun _ => low) ht hE

/-- **From `Begins`, with the other half.**  As `left_of_begins`; and if `g` leaves the row downwards while `l`, off its base, is sent to the signal point of `g`, then all the rest is in
order (`Sent`). -/
theorem sent_of_begins (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (B : Begins r α c g R s) {v : ℕ} (E : r.Epoch s v) (hv : v ≤ T) :
    ∃ τ, s < τ ∧ τ ≤ v ∧ OffRow r α c b l g R τ ∧ ((plc r α c τ g).2 < R → plc r α c τ l ≠ (b, R) → tgt r α c τ l = signalFor w.1.col (plc r α c τ) b R g →
      Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c τ) b R g) τ) := by
  have D := K.O.duo
  have lg : l ≠ g := fun h => M.fg 0 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  -- the first time at which `g` is off the row
  have hex : ∃ τ, s < τ ∧ τ ≤ v ∧ (plc r α c τ g).2 ≠ R := by
    obtain ⟨τ, h1, h2, L⟩ := left_of_begins K M B E hv
    exact ⟨τ, h1, h2, fun h => by
      have := L.side
      rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this⟩
  obtain ⟨⟨h1, h2, hoff⟩, hmin⟩ := And.intro (Nat.find_spec hex) (fun t (ht : t < Nat.find hex) => Nat.find_min hex ht)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [ht] at h1 h2 hoff hmin
  have on : ∀ q, s ≤ q → q ≤ t → (plc r α c q g).2 = R := fun q q1 q2 => by
    rcases q1.eq_or_lt with rfl | q1
    · exact B.2.1.1
    by_contra h
    exact hmin q (by omega) ⟨q1, by omega, h⟩
  let P : ℕ → Prop := fun t => (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
    |(tgt r α c t g).2 - R| ≤ 1 / 4 ∧ ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R
  have half : ∀ {q}, s ≤ q → q ≤ t → P q → ∀ k, k ≠ g → Inner w.1.n (plc r α c q k).1 → Own b (plc r α c q k).1 → tgt r α c q k = plc r α c q k := by
    rintro q q1 q2 ⟨⟨h1, h2⟩, -⟩ k hk hi ho
    have := (ray_of_order h1 h2 (D.lead q) (M.fg q).foll (M.og q) (on q q1 q2) fun k hk hf ho => M.close q k hk (inner_of h1 hf) ho).2 k hk hi.foll ho
    rwa [Function.update_of_ne hk] at this
  have all : ∀ q, s ≤ q → q ≤ t → P q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h1, ⟨h2, h3, -⟩, h4, -⟩ := B
      have z : offs b (plc r α c s l).1 = 0 ∧ offs b' (plc r α c s l').1 = 0 := by
        rw [(h4 b l (D.lead s)).1, (h4 b' l' (D.lead' s)).1]
        exact ⟨offs_base D.b0, offs_base D.b0'⟩
      have tm := team_in D z.1.le z.2.le
      have hy : Function.update (tgt r α c s) g (plc r α c s g) = plc r α c s := by
        funext i
        by_cases hi : i = g
        · rw [hi, Function.update_self]
        rw [Function.update_of_ne hi]
        rcases tm.foll_or i with hf | ⟨β, hf⟩
        · exact (h1 i hi (inner_of tm hf)).2
        · exact (h4 β i hf).2
      refine ⟨⟨tm, ?_⟩, h3, fun k hk hi _ => (h1 k hk hi).1⟩
      rw [hy]
      have two : ∃ f f', Foll w.1.n (plc r α c s f).1 ∧ Foll w.1.n (plc r α c s f').1 ∧ w.1.col f ≠ w.1.col f' :=
        ⟨k₀, g, (M.f0 s).foll, (M.fg s).foll, by rw [K.one _ M.n0 (M.f0 0)]; exact K.ne⟩
      have hSv : Serve w.1.col (plc r α c s) (plc r α c s) R := ⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl (by
        by_cases hfg : f = g
        · rw [hfg]; exact h2
        · exact (h1 f hfg (inner_of tm hf)).1)⟩⟩, fun β p hp => by
        obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
        exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact (h4 β p hp).1, by rw [onWay_zero]; exact (h4 β p hp).1,
          fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩⟩
      exact ⟨.inl ⟨hSv, fun β p hp => by rw [(h4 β p hp).1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩⟩, SevenSeenService.serve_notLow tm hSv⟩
    | succ q hq ih =>
      intro hqt
      have Pq := ih (by omega)
      have hh := half hq (by omega) Pq
      have h3 := on q hq (by omega)
      obtain ⟨⟨h1, h2⟩, h4, h5⟩ := Pq
      by_cases hL : ∃ i, r.Looks q i
      · obtain ⟨i, hi⟩ := hL
        obtain ⟨q1, q2, q3⟩ := D.look hi
        by_cases hig : i = g
        · subst hig
          rw [← q1, Function.update_eq_self] at h2
          exact (open_not_order K (by omega) h1 h2).elim
        have oth : ∀ j, j ≠ i → tgt r α c (q + 1) j = tgt r α c q j := fun j hj => by
          rcases D.one q j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
          · exact h
          · exact absurd (SevenNoSink.looks_same hj' hi) hj
        have hk := order_look h1 h2 q3 (by rw [Function.update_of_ne hig]; exact q1)
        refine ⟨⟨by rw [q2]; exact h1, ?_⟩, by rw [oth g (Ne.symm hig)]; exact h4, by rw [q2]; exact h5⟩
        rw [q2]
        convert hk using 1
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
        by_cases hji : j = i
        · rw [hji, Function.update_self, Function.update_of_ne hig]
        · rw [Function.update_of_ne hj, Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
      have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (q + 1) i = partWay (plc r α c q i) (tgt r α c q i) β ∧ tgt r α c (q + 1) i = tgt r α c q i :=
        fun i => (D.one q i).resolve_right fun h => hL ⟨i, h.1⟩
      choose β b0 b1 e1 e2 using mv
      have eg : plc r α c (q + 1) g = plc r α c q g := Prod.ext (D.column (q + 1) (M.fg q)) ((on (q + 1) (by omega) hqt).trans h3.symm)
      have hk := Service.inOrder_stop h1 h2 (s := fun i => if i = g then 0 else β i) (fun i => by
        by_cases hi : i = g
        · simp [hi]
        · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
      have ex : (fun j => partWay (plc r α c q j) (Function.update (tgt r α c q) g (plc r α c q g) j) ((fun i => if i = g then (0 : ℝ) else β i) j)) = plc r α c (q + 1) := by
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, mix_self, eg]
        · simp only [ite_eq_right hj]; rw [Function.update_of_ne hj, e1]
      rw [ex] at hk
      refine ⟨⟨hk.1, by rw [eg, funext e2]; exact hk.2⟩, by rw [e2]; exact h4, fun k hk' hi ho => ?_⟩
      have hi' := D.inner q hi
      rw [D.column (q + 1) hi'] at ho
      rw [e1, hh k hk' hi' ho, mix_self]
      exact h5 k hk' hi' ho
  -- the event in which `g` leaves the row
  have st : s ≤ t := by omega
  have Pt := all t st le_rfl
  have hh := half st le_rfl Pt
  have h3 := on t st le_rfl
  obtain ⟨⟨t1, t2⟩, h4, h5⟩ := Pt
  have hL : ¬ ∃ i, r.Looks t i := fun ⟨i, hi⟩ => hoff (by rw [(D.look hi).2.1]; exact h3)
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have kk : ∀ k, k ≠ g → Inner w.1.n (plc r α c (t + 1) k).1 → Own b (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = R ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
    intro k hk hi ho
    have hi' := D.inner t hi
    rw [D.column (t + 1) hi'] at ho
    have h6 := hh k hk hi' ho
    have h7 : plc r α c (t + 1) k = plc r α c t k := by rw [e1, h6, mix_self]
    exact ⟨by rw [h7]; exact h5 k hk hi' ho, by rw [e2, h6, h7]⟩
  obtain ⟨s₁, s₂, z0, z1, z2, f1, f2⟩ := (ray_of_order t1 t2 (D.lead t) (M.fg t).foll (M.og t) h3 fun k hk hf ho => M.close t k hk (inner_of t1 hf) ho).1
  rw [Function.update_of_ne lg] at f2
  have sg : signalFor w.1.col (plc r α c (t + 1)) b R g = signalFor w.1.col (plc r α c t) b R g := by
    unfold signalFor; rw [D.column (t + 1) (M.fg t)]
  have eh : (plc r α c (t + 1) g).2 - R = β g * ((tgt r α c t g).2 - R) := by
    rw [e1]
    show (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) - R = _
    rw [h3]; ring
  have hne : β g * ((tgt r α c t g).2 - R) ≠ 0 := by rw [← eh]; exact sub_ne_zero.2 hoff
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 hne
  have bg : 0 < β g := lt_of_le_of_ne (b0 g) (Ne.symm n1)
  have L : OffRow r α c b l g R (t + 1) := by
    refine ⟨⟨s₁ + β l * (s₂ - s₁), s₂, ?_, ?_, z2, by rw [e1, f1, f2, sg, mix_onWay], by rw [e2, f2, sg]⟩, kk, ?_, by rw [e2]; exact h4, ?_⟩
    · have := mul_nonneg (b0 l) (sub_nonneg.2 z1); linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 (b1 l)) (sub_nonneg.2 z1)]
    · rw [eh, abs_mul, abs_of_nonneg (b0 g)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b1 g)).trans h4
    · rw [e2, eh, mul_assoc]
      exact mul_pos bg (mul_self_pos.2 n2)
  refine ⟨t + 1, h1, h2, L, fun gl p0 aim => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = signalFor w.1.col (plc r α c (t + 1)) b R g := ⟨_, rfl⟩
  rw [← hZ] at aim ⊢
  have aim' : tgt r α c t l = Z := by rw [← e2]; exact aim
  have gt : (tgt r α c t g).2 < R := by
    by_contra h
    have := mul_nonneg bg.le (sub_nonneg.2 (not_lt.1 h))
    linarith
  have h4' := abs_le.1 h4
  have gp := abs_le.1 L.gp
  -- `l` goes all the way, `g` waits
  have A := Service.inOrder_stop t1 t2 (s := fun i => if i = g then 0 else if i = l then 1 else β i) (fun i => by
    by_cases hi : i = g
    · simp [hi]
    by_cases hl : i = l
    · simp [hl, lg]
    · simp only [ite_eq_right hi, ite_eq_right hl]; exact ⟨b0 i, b1 i⟩)
  obtain ⟨X, hX⟩ : ∃ X : Fin w.1.n → ℝ × ℝ, X = fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j)
      ((fun i => if i = g then (0 : ℝ) else if i = l then 1 else β i) j) := ⟨_, rfl⟩
  rw [← hX] at A
  have X1 : X g = plc r α c t g := by rw [hX]; simp only [Function.update_self, mix_self]
  have X2 : X l = Z := by
    rw [hX]
    simp only [ite_eq_right lg, ite_true]
    rw [Function.update_of_ne lg, aim']
    unfold partWay; ext <;> simp
  have X3 : ∀ j, j ≠ g → j ≠ l → X j = plc r α c (t + 1) j := fun j h1 h2 => by
    rw [hX]; simp only [ite_eq_right h1, ite_eq_right h2]; rw [Function.update_of_ne h1, e1]
  have sX : signalFor w.1.col X b R g = Z := by rw [hZ, sg]; unfold signalFor; rw [X1]
  -- `g` gets its target
  have Q := order_sent (b := b) (l := l) (g := g) (q := (tgt r α c t g).2) A.1 A.2 ⟨(D.lead t).1, by
      have := (A.1.same_lead t1 (b := b) (j := l)).1 (D.lead t)
      exact this.2⟩ (by rw [X1]; exact (M.fg t).foll) (by rw [X1]; exact M.og t) (X2.trans sX.symm)
    (by rw [Function.update_of_ne lg, aim', X2]) (by rw [X1]; exact h3) (by linarith [rowOf_le w.1.col R g, h4'.1]) gt.le
  have tc : (tgt r α c t g).1 = (plc r α c t g).1 := by
    have h6 : (plc r α c (t + 1) g).1 = (plc r α c t g).1 + β g * ((tgt r α c t g).1 - (plc r α c t g).1) := by rw [e1]; rfl
    rw [D.column (t + 1) (M.fg t)] at h6
    have h7 : β g * ((tgt r α c t g).1 - (plc r α c t g).1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h7).resolve_left n1]
  have ey : Function.update (Function.update (tgt r α c t) g (plc r α c t g)) g ((X g).1, (tgt r α c t g).2) = Function.update (tgt r α c (t + 1)) l Z := by
    rw [Function.update_idem, funext e2]
    funext j
    by_cases hj : j = g
    · rw [hj, Function.update_self, Function.update_of_ne lg.symm, X1, ← tc]
    rw [Function.update_of_ne hj]
    by_cases hjl : j = l
    · rw [hjl, Function.update_self, aim']
    · rw [Function.update_of_ne hjl]
  rw [ey] at Q
  -- and moves
  have F := Service.inOrder_stop A.1 Q (s := fun i => if i = g then β g else 0) (fun i => by
    by_cases hi : i = g
    · simp only [hi, ite_true]; exact ⟨b0 g, b1 g⟩
    · simp [hi])
  have ex : (fun j => partWay (X j) (Function.update (tgt r α c (t + 1)) l Z j) ((fun i => if i = g then β g else (0 : ℝ)) j)) = Function.update (plc r α c (t + 1)) l Z := by
    funext j
    by_cases hj : j = g
    · rw [hj, Function.update_of_ne lg.symm, Function.update_of_ne lg.symm, X1, e2, e1]; simp
    have e0 : ∀ p q : ℝ × ℝ, partWay p q 0 = p := fun p q => by unfold partWay; ext <;> simp
    simp only [ite_eq_right hj]
    rw [e0]
    by_cases hjl : j = l
    · rw [hjl, Function.update_self, X2]
    · rw [Function.update_of_ne hjl, X3 j hj hjl]
  rw [ex] at F
  obtain ⟨s₃, s₄, w0, w1, w2, g1, -⟩ := L.ray
  rw [← hZ] at g1
  exact ⟨kk k₀ M.n0 (M.f0 _) (M.o0 _), kk k₁ M.n1 (M.f1 _) (M.o1 _), ⟨gl, by rw [e2]; exact gt⟩, ⟨by linarith [gp.1], by rw [e2]; linarith [h4'.1]⟩,
    ⟨s₃, lt_of_le_of_ne w0 fun h => p0 (by rw [g1, ← h, onWay_zero]), w1.trans w2, g1⟩, aim, F⟩

/-- **Case B from `Begins`, what is left.**  In time `g` leaves the row downwards, and then either `l` is still at `(b, R)`, or `l` is sent to the signal point of `g` and the other leader
looks before `l` arrives; at its first look everything but the place of `l` is in order (`Sent`), and the other leader is strictly inside its base, or at most one follower of its half is
still on the row. -/
theorem open_of_half (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (1 + (1 + sunkEpochs J N (SevenStartEnds.size δ w.1))) s T) :
    ∃ τ, s < τ ∧ τ ≤ T ∧ OffRow r α c b l g R τ ∧ (plc r α c τ g).2 < R ∧ (plc r α c τ l = (b, R) ∨
      ∃ k₀ k₁ t, τ ≤ t ∧ t ≤ T ∧ r.Looks t l' ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c τ) b R g) t ∧
        (offs b' (plc r α c t l').1 < 0 ∨ ∀ f f', Inner w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c t f').1 → Own b' (plc r α c t f).1 → Own b' (plc r α c t f').1 →
          (plc r α c t f).2 = R → (plc r α c t f').2 = R → f = f')) := by
  have D := K.O.duo
  obtain ⟨k₀, k₁, u, M⟩ := nest_ex K og C
  obtain ⟨u₁, ⟨u₁', E₁, h₁⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h₂⟩, hE⟩ := epochs_add 1 hE
  have h₁ : u₁' ≤ u₁ := h₁
  have h₂ : u₂' ≤ u₂ := h₂
  have m₂ : u₁ ≤ u₂' := E₂.1
  have m₃ := epochs_le hE
  obtain ⟨τ, a1, a2, L, hs⟩ := sent_of_begins K M B E₁ (by omega)
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E₂ l'
  have sep : (plc r α c τ g).2 ≠ R := fun h => by
    have := L.side
    rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  have hends : ¬ (R < (plc r α c τ g).2 ∨ (plc r α c τ l ≠ (b, R) ∧ tgt r α c τ l ≠ signalFor w.1.col (plc r α c τ) b R g)) := fun h =>
    offRow_ends K M L h (epochs_earlier (by omega) (epochs_fewer hE (by unfold sunkEpochs; omega)))
  have gl : (plc r α c τ g).2 < R := lt_of_le_of_ne (not_lt.1 fun h => hends (.inl h)) sep
  refine ⟨τ, a1, by omega, L, gl, ?_⟩
  by_cases p0 : plc r α c τ l = (b, R)
  · exact .inl p0
  have aim : tgt r α c τ l = signalFor w.1.col (plc r α c τ) b R g := by
    by_contra h
    exact hends (.inr ⟨p0, h⟩)
  have hZ : ∀ q, signalFor w.1.col (plc r α c q) b R g = signalFor w.1.col (plc r α c τ) b R g := fun q => by
    unfold signalFor; rw [D.column q (M.fg τ)]
  obtain ⟨t, t1, t2, t3, I⟩ := sent_look (hs gl p0 aim) K M hZ (by omega) (by omega) v3
  refine .inr ⟨k₀, k₁, t, t1, by omega, t3, I, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨z, f, f', i0, i1, o0, o1, p, p', ne⟩ := hno
  have z' := (I.views K M hZ (by omega)).2.2.2
  exact sent_home_ends I K M hZ (by omega) t3 (SevenHaltSix.base_of_offs D.b0' (le_antisymm z' z)) i0 i1 o0 o1 ne.symm p p' (epochs_earlier (by omega) hE)

/-- Two stretches of epochs, one after the other. -/
theorem epochs_joined : ∀ (i : ℕ) {j s q T : ℕ}, r.EpochsBetween i s q → r.EpochsBetween j q T → r.EpochsBetween (i + j) s T
  | 0, _, _, _, _, h, h' => by rw [Nat.zero_add]; exact epochs_earlier h h'
  | i + 1, j, _, _, _, ⟨u, E, h⟩, h' => by rw [Nat.add_right_comm]; exact ⟨u, E, epochs_joined i h h'⟩

/-- **A last step at rest for `n ≥ 8`, what is left of case B**: `open_of_half` for the half of `g`, whichever of the two it is; `p` is the leader of this half and `p'` the other one. -/
theorem over_or_open_of_restStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1) + 2) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g β β' p p' R τ, β ≠ β' ∧ Leads (plc r α c τ) β p ∧ Leads (plc r α c τ) β' p' ∧ t < τ ∧ τ ≤ T ∧ OffRow r α c β p g R τ ∧
      (plc r α c τ g).2 < R ∧ (plc r α c τ p = (β, R) ∨
      ∃ k₀ k₁ q, τ ≤ q ∧ q ≤ T ∧ r.Looks q p' ∧ Sent r α c β e p g k₀ k₁ R (signalFor w.1.col (plc r α c τ) β R g) q ∧
        (offs β' (plc r α c q p').1 < 0 ∨ ∀ f f', Inner w.1.n (plc r α c q f).1 → Inner w.1.n (plc r α c q f').1 → Own β' (plc r α c q f).1 → Own β' (plc r α c q f').1 →
          (plc r α c q f).2 = R → (plc r α c q f').2 = R → f = f')) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  push Not at hO
  refine .inr ?_
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases over_or_begins_of_restStep D n8 hF hH hN hJ h0 hb h E₁ with ⟨u, h1, h2⟩ | ⟨g, a, R, s, K₁, C, h1, -, B, E⟩
  · exact absurd h2 (hO u (h1.trans hT))
  have K : Base8 r α c e b b' l l' g a H N J (plc r α c t) T := { K₁ with O := ⟨D, hF, hO⟩ }
  have E' : r.EpochsBetween (1 + (1 + sunkEpochs J N (SevenStartEnds.size δ w.1))) s T := epochs_fewer (epochs_joined _ E E₂) (by omega)
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    have hh : b' = -b := by
      rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
        | exact absurd (h2.trans h1.symm) D.ne
        | exact absurd (h1.trans h2.symm) D.ne
        | linarith
    unfold Own
    rw [hh]
    rcases le_total 0 ((plc r α c t g).1 * b) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rcases ho with ho | ho
  · obtain ⟨τ, h3, h4, h5⟩ := open_of_half K ho C B E'
    exact ⟨g, b, b', l, l', R, τ, D.ne, D.lead τ, D.lead' τ, h1.trans_lt h3, h4, h5⟩
  · obtain ⟨τ, h3, h4, h5⟩ := open_of_half K.symm ho C B E'
    exact ⟨g, b', b, l', l, R, τ, D.ne.symm, D.lead' τ, D.lead τ, h1.trans_lt h3, h4, h5⟩

end SevenLastLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
