module

public import MobilityMatters.Survey.Separation.Async.SevenLastThenSignal

@[expose] public section

/-!
# Seventh revision for `separation/async`: the last colour excludes wrong signals, any number of colours, even `n ≥ 8`

Hub task 7246, which continues 7235 (`Async/SevenLastThenSignal.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are
on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the
printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenLastThenSignal.right_or_low` left one case beside last signals: three colours or more, the leader saw a final phase from its base
column, and two followers of its half have rank sum less than the number of colours.  **This case is excluded here if no last signal
is obeyed in either half**, by the followers of the last colour, which may be in the other half.  With a last signal in the other
half it stays open.  **`SevenSeen.InsideEnds`, `LateRight` and `LateServiceFirst` stay OPEN.**

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: late signals are right | `SevenLateSignals.LateRight` | **OPEN**, not used here |
| p. 188, LAST SIGNAL: a leader is called down only if a follower has the colour of the other leader | `SevenLowRanks.lead_absent` | PROVED, one *Look* (CONDITIONAL: `n` even, no waiting view and no homecoming, no leader outside, some follower exactly on its row) |
| ours: then a follower has the last colour | `SevenLowRanks.last_colour` | PROVED (every colour is on two robots, as in the model) |
| pp. 187-188: one *Look* of a leader in the numbers of both halves | `SevenLowRanks.sees` | PROVED (CONDITIONAL: `Unlifted` for this leader) |
| ours: before a wrong signal the whole other half waits | `SevenLowRanks.far_waits` | PROVED (CONDITIONAL: `Unlifted` for both leaders, one epoch and a *Look* of the other leader before) |
| ours: no signal is read under another `Ξ` than that of the last view of its leader | `SevenLowRanks.no_bad` | PROVED (CONDITIONAL: `Half`, `Sees`, three followers or more, that last view at least five epochs after the start, and `hW`, which `far_waits` proves) |
| ours: every signal is right after 6 epochs | `SevenLowRanks.right` | PROVED (CONDITIONAL: `Unlifted` for both leaders, so even `n ≥ 8`) |
| ours: after 6 epochs a signal is right if no last signal was obeyed before it since the start | `SevenLowRanks.right_of_quiet` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, two colours or more, `Seen`, `Inside`) |
| ours: `right_or_low` with its third case narrowed | `SevenLowRanks.right_or_both` | PROVED (CONDITIONAL: the same) |
| ours: the text of `LateRight` with `C = 6` and one more hypothesis; this is not `LateRight` | `SevenLowRanks.lateRight_of_quiet` | PROVED (CONDITIONAL: the same, and no last signal is obeyed in the stretch) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `SevenLastThenSignal.Unlifted`, for a leader `l`: every view of `l` is a service or a final phase, no follower of `l` obeys a last
  signal, both leaders stay within `1/3` of their base columns and not outside, no waiting state, no homecoming.  Used only
  inside this file; `right_of_quiet` proves it for both leaders from its own hypotheses.
* `SevenLastThenSignal.Half`: the events of one half in numbers; `Unlifted.half` proves it.  `Sees`: what a leader on its base column does,
  in numbers; `sees` proves it.

As in `Async/SevenLateSignals.lean`, only signals given while a leader is off its base column are meant (`hoff`), and `RightSignal` says
that the leader *can* read the `Ξ` in its last view.

## Why

`κ` is the number of colours, the row of rank `k` is `k + 1/2` below `Ξ`.  Let a signal to `f` be read under `Y`, not under the `X` of the
last view of the leader `q`, at the time `a₀`, and let it be the first such one in its leg.  Then `X < Y ≤ X + 1/3`, and all other
followers of the half wait on `X` at `a₀` (`waits`).

1. **An older wrong signal** (`back`, `wrong_one`).  Each of them got its target from a signal before `a₀`.  A right signal goes to the
   closest follower that is not on its row, so of two of them one, `c`, obeyed a wrong signal, under some `Y'`, and another one, `c'`, was on
   its row under `Y'` then.
2. **The leader was called down** (`stays_low`).  `c'` was far below the leader and waits on its reading at `a₀`.  Services, final phases
   seen from off the column and *Looks* that do not lower the leader cannot do this.
3. **A follower has the last colour** (`lead_absent`, `last_colour`).  A leader is not called down if the colour of the other leader is on
   no follower.  Every colour is on two robots, and only two robots lead, so the last colour is on a follower `g`.
4. **The heights** (`drop`).  When the leader is called down, all are within `1/4` of their rows under some `Z`.  By `c'`,
   `Z ≤ Y' + 1/4`; so `g` is at most at `Y' - κ`.  The signal to `c` gives `Y ≥ Y' - κ + 1`.  If `g` waits on `X` at `a₀`, then
   `X ≤ Y' - κ ≤ Y - 1`, against `Y ≤ X + 1/3`.
5. **`g` waits on `X`.**  In the half of `q` this is clear for `g ≠ f`.  If `g = f`, take the older wrong signal, to `c`: there `g` is another
   follower (`no_bad`).  In the other half (`other_waits`): on its row under `X` it would be too low when `f` obeys.  On its way down its
   leader stands at its signal point under `X`, it is the closest follower there, and the leader stays (`pinned`); but that point is on no
   ray under `Y`.

Six epochs: one until no old target is above a place, two for each of the two steps back, one for the last *Look*.

## What is left (a flat list)

1. **Last signals of the same half**, as in `Async/SevenLastThenSignal.lean`.
2. **A last signal in the other half**, together with a final phase seen from the base column and two low ranks in the half of the signal:
   the third case of `right_or_both`.  Step 5 needs that the heights of the other half only fall, and step 4 that `g` does not rise.
3. From `LateRight` to `LateServiceFirst`, `n = 6` and odd `n`: not treated here.

## Search: evidence, not a proof

Run before the proof: the program of task 7235 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with starts
aimed at this case: both leaders have the last colour, a follower calls one of them, a half has two low ranks, the followers have
planted old targets just below the next level.  About 9 CPU-minutes, `(n, colours) = (8, 3)` twice, `(8, 4)`, `(10, 3)`.  Signals in such a
half after such a view: 4410 in the first epoch, 2919, 1536 and 124 in the next three.  Wrong: 894 in the first epoch, all in one of the four
runs and many from the same saved states, and none later.  So the case occurs with planted targets, and the theorem needs some
epochs.  No wrong signal was found whose targets were all given in the run; whether a run from a frame has one in the first
epochs is not decided.  Control: the homecoming of task 7160 is found.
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

namespace SevenLowRanks

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenSeenOver (Full lead_go lead_call off_ray)
open SevenLateSignals (last_look leg_on stands gate_both half_three obeyed_of LeadReads final_view RightSignal Reads)
open SevenLastThenSignal (Half Unlifted last_such)

/-! ## One half as numbers -/

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H F : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R : ℝ} {s T : ℕ} {Q : Fin w.1.n → Prop}

/-- **All followers `F` of both halves are within `1/4` of their rows** under one `Ξ`, and one of them has the last colour: its row is
`R` below `Ξ`.  So it is when a final phase calls a leader down. -/
def Called (F : Finset (Fin w.1.n)) (ρ : Fin w.1.n → ℝ) (R : ℝ) (y : Fin w.1.n → ℝ) : Prop :=
  (∃ g ∈ F, ρ g = R) ∧ ∃ Ξ, ∀ j ∈ F, |y j - (Ξ - ρ j)| ≤ 1 / 4

/-- **What the leader `q` sees when it looks at the time `t`**: a service (or a final phase from off its base column), or it is on
its base column, stays on it and does not go down, or it is called down. -/
def Sees (r : SepERun (axesAt δ) program w.1 w.junk) (H F : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R : ℝ) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t < T → r.Looks t q → (∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))) ∨
    (p t = 0 ∧ p' (t + 1) = 0 ∧ (v t ≤ v' (t + 1) ∨ Called F ρ R (h t)))

/-- **A signal under another reading than that of the leader**: `f` obeys at the time `t` a signal under `Y`, and the leader read
`X ≠ Y` at its last *Look* before, at the time `a₀`. -/
structure Bad (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (T a₀ t : ℕ) (X Y : ℝ) (f : Fin w.1.n) : Prop where
  lt : a₀ < t
  tT : t < T
  lq : r.Looks a₀ q
  no : ∀ k, a₀ < k → k < t → ¬ r.Looks k q
  V : View H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))
  hf : f ∈ H
  lf : r.Looks t f
  mv : z (t + 1) f ≠ h t f
  O : Obeyed H a d ρ (h t) f Y (p t) (v t) (z (t + 1) f)
  ne : Y ≠ X

/-- A signal at one place has one reading. -/
theorem obeyed_unique {y y' : Fin w.1.n → ℝ} {f f' : Fin w.1.n} {Y Y' x x' P V : ℝ} (O : Obeyed H a d ρ y f Y P V x)
    (O' : Obeyed H a d ρ y' f' Y' P V x') : Y = Y' := by
  obtain ⟨A, D, W, hD, hN, hp, hv, -⟩ := O
  obtain ⟨A', D', W', hD', hN', hp', hv', -⟩ := O'
  have e : A = A' := hp.symm.trans hp'
  have : (D - D') * (D + D') = 0 := by rw [e] at hN; linear_combination hN - hN'
  rcases mul_eq_zero.1 this with k | k <;> linarith

/-- A view of one half has one reading. -/
theorem view_unique (G : Geo H a d ρ κ) {y : Fin w.1.n → ℝ} {X X' P V x x' u u' : ℝ} (V₁ : View H a d ρ κ y X P V x u)
    (V₂ : View H a d ρ κ y X' P V x' u') : X' = X := by
  have I := V₁.half G (z := y) (p₀ := 0) (v₀ := 0) fun _ _ => .inl rfl
  obtain ⟨V21, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := V₂
  exact I.reading G V21 ⟨g, hg, σ, s0, s1, e1⟩

section S

variable (S : Half r H q a d ρ κ h z p v p' v' R s T)

include S

/-- A *Look* that gives a follower a new target is a signal, and its leader is off the base column. -/
theorem signal {t : ℕ} {c : Fin w.1.n} (h1 : s ≤ t) (h2 : t < T) (hc : c ∈ H) (hl : r.Looks t c) (hz : z (t + 1) c ≠ h t c) :
    p t ≠ 0 ∧ ∃ Y, Obeyed H a d ρ (h t) c Y (p t) (v t) (z (t + 1) c) ∧ Y - R ≤ z (t + 1) c := by
  rcases S.step t h1 h2 with ⟨hq', -⟩ | ⟨-, f', hf', hl', -, -, -, -, -, hz'⟩ | ⟨-, hn'', -⟩
  · exact absurd (looks_same hl hq' ▸ hc) S.out
  · obtain rfl := looks_same hl hl'
    exact hz'.resolve_left hz
  · exact absurd hl (hn'' c hc)

/-- The last *Look* of a leader that is off its base column, and the leg that it began. -/
theorem leg_look {u₀ k : ℕ} (h0 : s ≤ u₀) (hk : k < T) (hd : ∀ j, u₀ ≤ j → j ≤ T → ∀ g ∈ H, z j g ≤ h j g)
    (hex : ∃ u, u₀ ≤ u ∧ u < k ∧ r.Looks u q) (hp : p k ≠ 0) :
    ∃ u X, u₀ ≤ u ∧ u < k ∧ r.Looks u q ∧ (∀ j, u < j → j < k → ¬ r.Looks j q) ∧
      View H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)) ∧
      OnLeg H a d ρ (fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X - ρ g') (h k) (p k) (v k) (p' k) (v' k) X := by
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look hex
  have V : ∃ Ξ, View H a d ρ κ (h u) Ξ (p u) (v u) (p' (u + 1)) (v' (u + 1)) := by
    rcases S.step u (by omega) (by omega) with ⟨-, -, -, -, V | ⟨k1, k2⟩⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
    · exact V
    · exact absurd (S.home (by omega) u2 hk.le u3 k1 k2 u4) hp
    · exact absurd u3 hq'
    · exact absurd u3 hq'
  have S' := S.sys (u := u) (T' := k) (by omega) hk.le fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact V
    · exact absurd hj (u4 j j1 j2)
  obtain ⟨X, V⟩ := V
  obtain ⟨L₀, -⟩ := S'.view_leg (Q := fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X - ρ g') le_rfl u2 u3 V fun g _ hx => hx
  exact ⟨u, X, u1, u2, u3, u4, V, (leg_on S' (by omega) u2 le_rfl (fun j j1 j2 => hd j (by omega) (by omega))
    (fun j j1 j2 => u4 j (by omega) j2) L₀).1⟩

/-- **A wrong reading `Y`**: it is above the reading `X` of the leader, by at most `1/3`; every other follower of the half waits on
`X` at the last *Look* of the leader and is on its row under `Y` now.  Until then the leader is on its leg, and it does not
rest at a signal point. -/
theorem waits {a₀ t : ℕ} {X Y : ℝ} {f : Fin w.1.n} (h0 : s ≤ a₀) (hd : ∀ k, a₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (B : Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f) :
    X < Y ∧ Y ≤ X + 1 / 3 ∧ (∀ c ∈ H, c ≠ f → h a₀ c = X ∧ h t c = Y - ρ c) ∧
      (∀ c ∈ H, ∀ k, a₀ + 1 ≤ k → k ≤ t → On (a c) (d c) X 1 (p k) (v k) → On (a c) (d c) X 1 (p' k) (v' k) → False) ∧
      ∀ k, a₀ + 1 ≤ k → k ≤ t → OnLeg H a d ρ (fun _ => True) (h k) (p k) (v k) (p' k) (v' k) X := by
  have G := S.geo
  obtain ⟨at', tT, hq, hn, V, hf, hlf, -, O, hne⟩ := B
  have S' : Sys r H q a d ρ κ h z p v p' v' a₀ (t + 1) := S.sys h0 (by omega) fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact ⟨X, V⟩
    · rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
      · exact absurd (looks_same hlf hj ▸ hf) S.out
      · exact absurd hj (hn j j1 j2)
  obtain ⟨L₀, hh⟩ := S'.view_leg (Q := fun _ => True) le_rfl (by omega) hq V fun _ _ _ => trivial
  have hn' : ∀ k, a₀ + 1 ≤ k → k < t → ¬ r.Looks k q := fun k k1 k2 => hn k (by omega) k2
  have hd' : ∀ k, a₀ + 1 ≤ k → k ≤ t + 1 → ∀ g ∈ H, z k g ≤ h k g := fun k k1 k2 => hd k (by omega) (by omega)
  have legs : ∀ k, a₀ + 1 ≤ k → k ≤ t → OnLeg H a d ρ (fun _ => True) (h k) (p k) (v k) (p' k) (v' k) X := fun k k1 k2 =>
    (leg_on S' (by omega) k1 (by omega) hd' (fun j j1 j2 => hn' j j1 (by omega)) L₀).1
  obtain ⟨L, low⟩ := leg_on S' (by omega) at' (by omega) hd' hn' L₀
  have W := (L.wrong G O).2 hne
  have lt := lt_of_le_of_ne (L.wrong G O).1 (Ne.symm hne)
  have up : Y ≤ X + 1 / 3 := by
    obtain ⟨A, D, W', hD, hN, hp1, hv1, -⟩ := id O
    obtain ⟨-, g, hg, σ, σ', s0, s1, -, -, o1, -⟩ := id L
    exact (G.circle hg s0 s1 o1 hD hN hp1 hv1).2.1
  have no : ∀ c ∈ H, ∀ k, a₀ + 1 ≤ k → k ≤ t → On (a c) (d c) X 1 (p k) (v k) → On (a c) (d c) X 1 (p' k) (v' k) → False := by
    intro c hc k k1 k2 o1 o2
    obtain ⟨A, D, W', hD, hN, hp, hv, -⟩ := O
    exact hne (G.at_point hc (stands S' (by omega) k2 (by omega) (fun j j1 j2 => hn' j (by omega) j2) o1 o2).1 hD hN hp hv)
  refine ⟨lt, up, fun c hc hcf => ⟨?_, (W c hc hcf).2⟩, no, legs⟩
  obtain ⟨w1, w2⟩ := W c hc hcf
  have lc := low c hc
  rw [hh c hc] at lc
  rcases V.1 c hc with h1 | h1 | ⟨h1, -, h2⟩
  · exact h1
  · linarith
  · exfalso
    obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ := id V
    obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 h2 o1
    subst es
    have : σ' = 1 := by
      by_contra hx
      exact h1.ne' (c2 (lt_of_le_of_ne s1' hx))
    subst this
    rcases S'.step a₀ le_rfl (by omega) with ⟨-, d1, d2, -, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
    · exact no c hc _ le_rfl at' (by rw [d1, d2]; exact h2) o2
    · exact absurd hq hq''
    · exact absurd hq hq''

/-- **Before the first wrong signal of a leg every other follower `c` got its target from an older signal**, at a time `k` before the
last *Look* `a₀` of the leader, under a reading `Y'`; the leader looked before that at the time `u` and read `X'`. -/
theorem back {s₀ s₁ s₂ s₃ : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {a₀ t : ℕ} {X Y : ℝ} {f : Fin w.1.n} (h₀ : s₃ ≤ a₀)
    (B : Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f)
    (first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X) {c : Fin w.1.n} (hc : c ∈ H) (hcf : c ≠ f) :
    ∃ k Y' u X', s₁ ≤ u ∧ k < a₀ ∧ Y' - R ≤ z (k + 1) c ∧ z (k + 1) c ≤ Y - ρ c ∧
      OnLeg H a d ρ (fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X' - ρ g') (h k) (p k) (v k) (p' k) (v' k) X' ∧
      (Y' ≠ X' → Bad r H q a d ρ κ h z p v p' v' T u k X' Y' c) ∧ u < k ∧
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) := by
  have G := S.geo
  have e2 := E₂.1
  have e3 := E₃.1
  have at' := B.lt
  have tT := B.tT
  obtain ⟨lt, -, W, no, legs⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  have hex : ∃ k, s₂ ≤ k ∧ k < t ∧ (r.Looks k c ∧ z (k + 1) c ≠ h k c) := by
    by_contra hno
    push Not at hno
    have eq := S.same_height hc (by omega) E₃ (show s₃ ≤ t by omega) tT.le hno
    have h5 := eq a₀ h₀ at'.le
    have h6 := eq t (by omega) le_rfl
    have h7 := W c hc hcf
    have h8 := G.row c hc
    have h9 := (waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B).2.1
    linarith [h7.1, h7.2]
  obtain ⟨k, k1, k2, ⟨kl, kz⟩, k4⟩ := last_such hex
  obtain ⟨hp, Y', O', hY⟩ := signal S (by omega) (by omega) hc kl kz
  have kb : k < a₀ := by
    by_contra hk
    rcases (not_lt.1 hk).eq_or_lt with rfl | h4
    · exact S.out (looks_same kl B.lq ▸ hc)
    obtain rfl := first k h4 k2 c hc kl kz Y' O'
    rcases ((legs k h4 k2.le).right G O').2.2.2.2 with h5 | ⟨h5, h6⟩
    · exact kz h5
    · exact no c hc k h4 k2.le h5 h6
  have hz : z (k + 1) c ≤ h t c := by
    refine S.above hc (by omega) k2 tT.le kl ?_ fun j j1 j2 hl => ?_
    · obtain ⟨A, D, W', -, -, -, -, -, -, -, -, h9⟩ := O'
      exact h9
    · by_contra hx
      exact k4 j j1 j2 ⟨hl, hx⟩
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₂ q
  obtain ⟨u, X', u1, u2, u3, u4, V, L⟩ := leg_look S (u₀ := s₁) (by omega) (show k < T by omega)
    (fun j j1 j2 => hd j (by omega) j2) ⟨u₀, v1, by omega, v3⟩ hp
  exact ⟨k, Y', u, X', u1, kb, hY, by rw [← (W c hc hcf).2]; exact hz, L,
    fun hne => ⟨u2, by omega, u3, u4, V, hc, kl, kz, O', hne⟩, u2, O'⟩

/-- **Of two other followers one obeyed a wrong signal**, before the last *Look* of the leader, and all others were on their
rows then. -/
theorem wrong_one {s₀ s₁ s₂ s₃ : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {a₀ t : ℕ} {X Y : ℝ} {f : Fin w.1.n} (h₀ : s₃ ≤ a₀) (h3 : 3 ≤ H.card)
    (B : Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f)
    (first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X) :
    ∃ c ∈ H, ∃ c' ∈ H, c' ≠ c ∧ c' ≠ f ∧ ∃ k Y' u X', s₁ ≤ u ∧ u < k ∧ k < a₀ ∧ Y' - R ≤ z (k + 1) c ∧ z (k + 1) c ≤ Y - ρ c ∧
      OnLeg H a d ρ (fun _ => True) (h k) (p k) (v k) (p' k) (v' k) X' ∧ Bad r H q a d ρ κ h z p v p' v' T u k X' Y' c ∧
      h k c' = Y' - ρ c' ∧ h k c' ≤ X' - 7 / 6 := by
  have G := S.geo
  have e2 := E₂.1
  have e3 := E₃.1
  have at' := B.lt
  have tT := B.tT
  obtain ⟨-, up, W, -, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  -- a right signal goes to the closer one of two waiting followers
  have key : ∀ c ∈ H, c ≠ f → ∀ c' ∈ H, c' ≠ f → c' ≠ c → κ c < κ c' ∨ ∃ k Y' u X', s₁ ≤ u ∧ u < k ∧ k < a₀ ∧
      Y' - R ≤ z (k + 1) c ∧ z (k + 1) c ≤ Y - ρ c ∧ OnLeg H a d ρ (fun _ => True) (h k) (p k) (v k) (p' k) (v' k) X' ∧
      Bad r H q a d ρ κ h z p v p' v' T u k X' Y' c ∧ h k c' = Y' - ρ c' ∧ h k c' ≤ X' - 7 / 6 := by
    intro c hc hcf c' hc' hcf' hne
    obtain ⟨k, Y', u, X', k1, k2, k3, k4, L, b, k5, O⟩ := back S hs h01 hd E₂ E₃ h₀ B first hc hcf
    by_cases hY : Y' = X'
    · left
      subst hY
      obtain ⟨hQ, z1, -⟩ := L.right G O
      by_contra hlt
      have hlt : κ c' < κ c := lt_of_le_of_ne (not_lt.1 hlt) fun e => hne (G.key c' hc' c hc e)
      have a1 := hQ c' hc' hlt
      have a2 := S.fall hc' (show s ≤ u by omega) (show u ≤ a₀ by omega) (by omega) fun j j1 j2 => hd j (by omega) j2
      have a3 := G.row c' hc'
      linarith [(W c' hc' hcf').1]
    · obtain ⟨a1, a2⟩ := (L.wrong G O).2 hY c' hc' hne
      exact .inr ⟨k, Y', u, X', k1, k5, k2, k3, k4, L.any, b hY, a2, a1⟩
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (show 1 < (H.erase f).card by
    have := Finset.pred_card_le_card_erase (s := H) (a := f); omega)
  rw [Finset.mem_erase] at hc hc'
  rcases key c hc.2 hc.1 c' hc'.2 hc'.1 (Ne.symm hcc) with h1 | h1
  · rcases key c' hc'.2 hc'.1 c hc.2 hc.1 hcc with h2 | h2
    · exact absurd h1 (lt_asymm h2)
    · exact ⟨c', hc'.2, c, hc.2, hcc, hc.1, h2⟩
  · exact ⟨c, hc.2, c', hc'.2, Ne.symm hcc, hc'.1, h1⟩

/-- **Who is far below the leader never waits again, unless the leader is called down**: `SevenLateSignals.stays_low`, with *Looks* on
the base column that do not lower the leader. -/
theorem stays_low (ha : ∀ g ∈ H, a g ≠ 0) {c : Fin w.1.n} (hc : c ∈ H) {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t < T)
    (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (hn : ∀ k, u ≤ k → k < t → r.Looks k q → (∃ Ξ, View H a d ρ κ (h k) Ξ (p k) (v k) (p' (k + 1)) (v' (k + 1))) ∨
      (p k = 0 ∧ p' (k + 1) = 0 ∧ v k ≤ v' (k + 1)))
    {Ξ : ℝ} (L : OnLeg H a d ρ Q (h u) (p u) (v u) (p' u) (v' u) Ξ) (hl : h u c ≤ Ξ - 7 / 6) {X : ℝ}
    (V : View H a d ρ κ (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1))) : h t c < X := by
  have G := S.geo
  have R' := G.row c hc
  have flat : ∀ {Y P W x y : ℝ} {y' : Fin w.1.n → ℝ}, View H a d ρ κ y' Y P W x y → P = 0 → W = Y := by
    rintro Y P W x y y' ⟨-, g, hg, σ, -, -, -, -, -, ⟨e1, e2⟩, -⟩ h0
    have : σ = 0 := (mul_eq_zero.1 (e1.symm.trans h0)).resolve_right (ha g hg)
    rw [e2, this]; ring
  have inv : ∀ k, u ≤ k → k ≤ t → (∃ Y, OnLeg H a d ρ (fun _ => True) (h k) (p k) (v k) (p' k) (v' k) Y ∧ h k c ≤ Y - 7 / 6) ∨
      (∃ Y, Held a d (h k) c Y (p k) (v k) (p' k) (v' k)) ∨
      ∃ Y, p k = 0 ∧ p' k = 0 ∧ Y ≤ v k ∧ Y ≤ v' k ∧ h k c ≤ Y - 7 / 6 := by
    refine Sys.run (.inl ⟨Ξ, L.any, hl⟩) fun k k1 k2 hP => ?_
    have hdk := hd k k1 (by omega)
    have low : h (k + 1) c ≤ h k c := S.fall hc (by omega) (Nat.le_succ k) (by omega) fun j j1 j2 => hd j (by omega) j2
    by_cases hqk : r.Looks k q
    · obtain ⟨d1, d2⟩ : p (k + 1) = p k ∧ v (k + 1) = v k := by
        rcases S.step k (by omega) (by omega) with ⟨-, d1, d2, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
        · exact ⟨d1, d2⟩
        · exact absurd hqk hq''
        · exact absurd hqk hq''
      rcases hn k k1 k2 hqk with ⟨Y, V⟩ | ⟨p0, p0', vv⟩
      · have S₁ := S.sys (u := k) (T' := k + 1) (by omega) (by omega) fun j j1 j2 _ => by
          obtain rfl : j = k := by omega
          exact ⟨Y, V⟩
        obtain ⟨L', hh⟩ := S₁.view_leg (Q := fun _ => True) le_rfl (Nat.lt_succ_self k) hqk V fun _ _ _ => trivial
        by_cases hr : h k c = Y - ρ c
        · exact .inl ⟨Y, L', by rw [hh c hc]; linarith⟩
        rcases hP with ⟨Y', L₀, l0⟩ | ⟨Y', I⟩ | ⟨Y', i1, i2, i3, i4, i5⟩
        · right; left
          have g1 := L₀.gap' G V
          have hY : On (a c) (d c) Y 1 (p k) (v k) := by
            rcases V.1 c hc with h | h | h
            · linarith [g1.1]
            · exact absurd h hr
            · exact h.2.2
          have hlo : h k c ≤ Y - 5 / 6 := by linarith [g1.1]
          exact ⟨Y, by rw [d1, d2]; exact hY, (V.held G hc hY hlo hr).2, low.trans hlo⟩
        · right; left
          obtain ⟨e1, e2⟩ := V.held G hc I.1 I.2.2 hr
          subst e1
          exact ⟨Y, by rw [d1, d2]; exact I.1, e2, low.trans I.2.2⟩
        · exact .inl ⟨Y, L', by rw [hh c hc]; linarith [flat V i1]⟩
      · right; right
        rcases hP with ⟨Y', L₀, l0⟩ | ⟨Y', I⟩ | ⟨Y', i1, i2, i3, i4, i5⟩
        · obtain ⟨-, g, hg, σ, σ', -, -, -, -, ⟨e1, e2⟩, -⟩ := L₀
          have : σ = 0 := (mul_eq_zero.1 (e1.symm.trans p0)).resolve_right (ha g hg)
          have e3 : v k = Y' := by rw [e2, this]; ring
          exact ⟨Y', by rw [d1, p0], p0', by rw [d2, e3], by linarith, low.trans l0⟩
        · exact absurd (by rw [← p0, I.1.1, one_mul]) (ha c hc)
        · exact ⟨Y', by rw [d1, p0], p0', by rw [d2]; exact i3, by linarith, low.trans i5⟩
    · have S₁ := S.sys (u := k) (T' := k + 1) (by omega) (by omega) fun j j1 j2 hj => by
        obtain rfl : j = k := by omega
        exact absurd hj hqk
      rcases hP with ⟨Y, L₀, l0⟩ | ⟨Y, I⟩ | ⟨Y', i1, i2, i3, i4, i5⟩
      · exact .inl ⟨Y, S₁.leg_step le_rfl (Nat.lt_succ_self k) hdk hqk L₀, low.trans l0⟩
      · exact .inr (.inl ⟨Y, S₁.held_step hc le_rfl (Nat.lt_succ_self k) hdk I fun h => absurd h hqk⟩)
      · right; right
        rcases S.step k (by omega) (by omega) with ⟨hq', -⟩ | ⟨-, f, -, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, b0, b1, d1, d2, d3, d4⟩, -⟩
        · exact absurd hq' hqk
        · exact ⟨Y', by rw [d1, i1], by rw [d3, i2], by rw [d2]; exact i3, by rw [d4]; exact i4, low.trans i5⟩
        · refine ⟨Y', by rw [d1, i1, i2]; ring, by rw [d3, i2], ?_, by rw [d4]; exact i4, low.trans i5⟩
          rw [d2]
          nlinarith [mul_nonneg b0 (sub_nonneg.2 i4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i3)]
  rcases inv t ut le_rfl with ⟨Y, L₀, l0⟩ | ⟨Y, I⟩ | ⟨Y', i1, i2, i3, i4, i5⟩
  · linarith [(L₀.gap' G V).1]
  · by_cases hr : h t c = X - ρ c
    · linarith
    · have := (V.held G hc I.1 I.2.2 hr).1
      linarith [I.2.2]
  · linarith [flat V i1]

/-- **The last colour excludes a wrong signal.**  At the time `k` the follower `c` got a target under `Y'`, while `c'` was on its row
under `Y'` and far below the leader.  At the later *Look* `a₀` of the leader `c'` waits on `X`, so the leader was called down in
between.  If every follower of the last colour waits on `X` too, the new reading `Y` is `1` or more above `X`. -/
theorem drop (ha : ∀ g ∈ H, a g ≠ 0) (hL : Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) {s₀ : ℕ} (hs : s ≤ s₀)
    (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) (hfall : ∀ g ∈ F, ∀ u t, s₀ ≤ u → u ≤ t → t ≤ T → h t g ≤ h u g)
    {k a₀ : ℕ} {c c' : Fin w.1.n} {X' Y' X Y y : ℝ} (sk : s₀ ≤ k) (ka : k < a₀) (aT : a₀ < T)
    (L : OnLeg H a d ρ Q (h k) (p k) (v k) (p' k) (v' k) X')
    (V : View H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))) (hc : c ∈ H) (hc' : c' ∈ H)
    (r1 : h k c' = Y' - ρ c') (r2 : h k c' ≤ X' - 7 / 6) (w' : h a₀ c' = X) (t1 : Y' - R ≤ y) (t2 : y ≤ Y - ρ c)
    (up : Y ≤ X + 1 / 3) (W : ∀ g ∈ F, ρ g = R → h a₀ g = X) : False := by
  by_cases hC : ∃ j, k ≤ j ∧ j < a₀ ∧ Called F ρ R (h j)
  · obtain ⟨j, j1, j2, ⟨g, hg, gR⟩, Ξ, hj⟩ := hC
    have a1 := abs_le.1 (hj g hg)
    have a2 := abs_le.1 (hj c' (hHF hc'))
    have a3 := hfall g hg j a₀ (by omega) j2.le aT.le
    have a4 := hfall c' (hHF hc') k j sk j1 (by omega)
    have a5 := S.geo.row c hc
    rw [W g hg gR] at a3
    rw [gR] at a1
    linarith [a1.2, a2.1]
  · push Not at hC
    refine (stays_low S ha hc' (hs.trans sk) ka.le aT (fun j j1 j2 => hd j (by omega) j2) (fun j j1 j2 hj => ?_) L r2 V).ne w'
    exact (hL j (by omega) (by omega) hj).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.resolve_right (hC j j1 j2)⟩

/-- **No wrong signal in a leg at whose start all followers of the last colour wait**, three epochs after the start. -/
theorem inner (ha : ∀ g ∈ H, a g ≠ 0) (hL : Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) (h3 : 3 ≤ H.card)
    {s₀ s₁ s₂ s₃ : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (hfall : ∀ g ∈ F, ∀ u t, s₀ ≤ u → u ≤ t → t ≤ T → h t g ≤ h u g) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {a₀ : ℕ} {X : ℝ}
    (h₀ : s₃ ≤ a₀) (W : ∀ g ∈ F, ρ g = R → h a₀ g = X) : ∀ t f Y, ¬ Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f := by
  have e2 := E₂.1
  have e3 := E₃.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f Y B
  have first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X := fun k k1 k2 c hc hl hz Y' O => by
    by_contra hne
    exact ih k k2 c Y' ⟨k1, k2.trans B.tT, B.lq, fun j j1 j2 => B.no j j1 (by omega), B.V, hc, hl, hz, O, hne⟩
  obtain ⟨-, up, wt, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  obtain ⟨c, hc, c', hc', -, hcf', k, Y', u, X', k1, k2, k3, k4, k5, L, -, k6, k7⟩ := wrong_one S hs h01 hd E₂ E₃ h₀ h3 B first
  exact drop S ha hL hHF hs hd hfall (show s₀ ≤ k by omega) k3 (B.lt.trans B.tT) L B.V hc hc' k6 k7 (wt c' hc' hcf').1 k4 k5 up W

/-- **No wrong signal from the fifth epoch on**: `hW` says that at the last *Look* before a wrong signal all followers of the other
half wait; `other_waits` proves it. -/
theorem no_bad (ha : ∀ g ∈ H, a g ≠ 0) (hL : Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) (h3 : 3 ≤ H.card)
    {s₀ s₁ s₂ s₃ s₄ s₅ : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (hfall : ∀ g ∈ F, ∀ u t, s₀ ≤ u → u ≤ t → t ≤ T → h t g ≤ h u g) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃)
    (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (hW : ∀ a₀ t X Y f, s₃ ≤ a₀ → Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f → ∀ g ∈ F, g ∉ H → h a₀ g = X)
    {a₀ : ℕ} {X : ℝ} (h₀ : s₅ ≤ a₀) : ∀ t f Y, ¬ Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f := by
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f Y B
  have first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X := fun k k1 k2 c hc hl hz Y' O => by
    by_contra hne
    exact ih k k2 c Y' ⟨k1, k2.trans B.tT, B.lq, fun j j1 j2 => B.no j j1 (by omega), B.V, hc, hl, hz, O, hne⟩
  have aT := B.lt.trans B.tT
  obtain ⟨-, up, wt, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  obtain ⟨c, hc, c', hc', hne, hcf', k, Y', u, X', k1, k2, k3, k4, k5, -, B', k6, -⟩ :=
    wrong_one S hs (show s₀ ≤ s₃ by omega) hd E₄ E₅ h₀ h3 B first
  -- the older signal, to `c`, is wrong too; in its leg every follower of the last colour waits
  refine inner S ha hL hHF h3 hs h01 hd hfall E₂ E₃ k1 (fun g hg gR => ?_) k c Y' B'
  by_cases hgH : g ∈ H
  · by_cases hgc : g = c
    · exfalso
      subst hgc
      have a1 := hfall c' (hHF hc') k a₀ (by omega) k3.le aT.le
      have a2 := S.geo.row c' hc'
      linarith [(wt c' hc' hcf').1]
    · exact ((waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B').2.2.1 g hgH hgc).1
  · exact hW u k X' Y' c k1 B' g hg hgH

/-- **A leader at the signal point of its closest follower stays there** while this follower is above its row. -/
theorem pinned (ha : ∀ g ∈ H, a g ≠ 0) {o : Fin w.1.n} (ho : o ∈ H) (hmin : ∀ g ∈ H, g ≠ o → κ o < κ g) {u t : ℕ} (hu : s ≤ u)
    (ut : u ≤ t) (ht : t ≤ T) {Y : ℝ} (h1 : On (a o) (d o) Y 1 (p u) (v u)) (h2 : On (a o) (d o) Y 1 (p' u) (v' u))
    (hh : ∀ k, u ≤ k → k < t → Y - ρ o < h k o) : On (a o) (d o) Y 1 (p t) (v t) ∧ On (a o) (d o) Y 1 (p' t) (v' t) := by
  have G := S.geo
  induction t, ut using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k a1 a2 => hh k a1 (by omega)
    have hho := hh t ut (Nat.lt_succ_self t)
    rcases S.step t (by omega) (by omega) with ⟨hq, d1, d2, -, hV⟩ | ⟨-, f, -, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, -, -, d1, d2, d3, d4⟩, -⟩
    · refine ⟨by rw [d1, d2]; exact i1, ?_⟩
      rcases hV with ⟨X, V1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, -, c2, c3⟩ | ⟨h0, -⟩
      swap
      · exact absurd (by rw [← h0, i1.1, one_mul]) (ha o ho)
      obtain ⟨g1, -, g3⟩ := G.circle hg s0 s1 e1 (G.pos o ho) (G.norm o ho) (by rw [i1.1, one_mul]) (by rw [i1.2, one_mul])
      have hno : h t o ≠ X - ρ o := fun e => by linarith
      have hs0 : 0 < σ := lt_of_le_of_ne s0 fun e => ha o ho (by
        have := i1.1.symm.trans e1.1
        rw [← e, one_mul, zero_mul] at this; exact this)
      obtain rfl : g = o := by
        by_contra hgo
        exact hno (c3 (.inl hs0) o ho (hmin g hg hgo))
      have es : σ = 1 := by
        have := i1.1.symm.trans e1.1
        have : (1 - σ) * a g = 0 := by linear_combination this
        rcases mul_eq_zero.1 this with k | k
        · linarith
        · exact absurd k (ha g hg)
      subst es
      have eX : X = Y := by linarith [e1.2, i1.2]
      subst eX
      rcases s1'.eq_or_lt with rfl | hlt
      · exact e2
      · exact absurd (c2 hlt) hno
    · rw [d1, d2, d3, d4]; exact ⟨i1, i2⟩
    · have p1 : p (t + 1) = p t := by rw [d1, i1.1, i2.1]; ring
      have p2 : v (t + 1) = v t := by rw [d2, i1.2, i2.2]; ring
      rw [p1, p2, d3, d4]; exact ⟨i1, i2⟩

/-- **The other half waits as well.**  At the time `a₀` all followers of this half fit `X`, and at the later time `t` they are not
below their rows under `Y > X`, where the leader of the half is on its base column or on a ray under `Y`.  Then all of them wait on
`X` at the time `a₀`: a follower on its way down would hold its leader at a signal point under `X`, which is on no ray under `Y`. -/
theorem other_waits (ha : ∀ g ∈ H, a g ≠ 0) {s₀ a₀ t : ℕ} {X Y : ℝ} (hs : s ≤ s₀)
    (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) (hex : ∃ u, s₀ ≤ u ∧ u < a₀ ∧ r.Looks u q) (at' : a₀ ≤ t) (tT : t < T)
    (hXY : X < Y) (h1 : ∀ g ∈ H, Seen1 (a g) (d g) (ρ g) X (h a₀ g) (p a₀) (v a₀)) (h2 : ∀ g ∈ H, Y - ρ g ≤ h t g)
    (h3 : p t = 0 ∨ ∃ g ∈ H, ∃ σ, 0 ≤ σ ∧ σ ≤ 1 ∧ On (a g) (d g) Y σ (p t) (v t)) : ∀ g ∈ H, h a₀ g = X := by
  have G := S.geo
  obtain ⟨u₀, v1, v2, v3⟩ := hex
  have fall : ∀ g ∈ H, ∀ k k', s₀ ≤ k → k ≤ k' → k' ≤ T → h k' g ≤ h k g := fun g hg k k' a1 a2 a3 =>
    S.fall hg (hs.trans a1) a2 a3 fun j j1 j2 => hd j (by omega) j2
  have above : ∀ g ∈ H, ∀ k, s₀ ≤ k → k ≤ t → X - ρ g < h k g := fun g hg k a1 a2 => by
    have := fall g hg k t a1 a2 tT.le
    linarith [h2 g hg]
  intro g hg
  rcases h1 g hg with e | e | ⟨-, -, hon⟩
  · exact e
  · exact absurd e (above g hg a₀ (by omega) at').ne'
  exfalso
  have hp : p a₀ ≠ 0 := by rw [hon.1, one_mul]; exact ha g hg
  obtain ⟨u, X', u1, u2, -, -, -, L⟩ := leg_look S hs (by omega) hd ⟨u₀, v1, v2, v3⟩ hp
  -- another follower waits on `X`, so the reading of the leader is `X`
  obtain ⟨g₁, hg₁, hne⟩ := G.other g
  have w₁ : h a₀ g₁ = X := by
    rcases h1 g₁ hg₁ with e | e | ⟨-, -, e⟩
    · exact e
    · exact absurd e (above g₁ hg₁ a₀ (by omega) at').ne'
    · exact absurd (G.ray hg₁ hg one_pos zero_le_one e hon).2 hne
  have low := L.1 g₁ hg₁
  obtain ⟨-, g₀, hg₀, σ, σ', s0, s1, s0', s1', e1, e2, c1, hQ⟩ := L
  obtain ⟨c2, -, c3⟩ := G.circle hg₀ s0 s1 e1 (G.pos g hg) (G.norm g hg) (by rw [hon.1, one_mul]) (by rw [hon.2, one_mul])
  obtain rfl : X = X' := le_antisymm (by linarith) c2
  obtain ⟨rfl, ea, ed⟩ := c3 rfl
  obtain rfl := G.inj g₀ hg₀ g hg ea ed
  have hon' : On (a g₀) (d g₀) X 1 (p' a₀) (v' a₀) := by
    rcases s1'.eq_or_lt with rfl | hlt
    · exact e2
    · exact absurd (c1 hlt) (not_le.2 (above g₀ hg a₀ (by omega) at'))
  have hmin : ∀ j ∈ H, j ≠ g₀ → κ g₀ < κ j := fun j hj hjg => by
    by_contra hlt
    have hlt : κ j < κ g₀ := lt_of_le_of_ne (not_lt.1 hlt) fun e => hjg (G.key j hj g₀ hg e)
    exact absurd (hQ (.inl one_pos) j hj hlt) (above j hj u u1 (by omega)).ne'
  obtain ⟨o1, -⟩ := pinned S ha hg hmin (by omega) at' tT.le hon hon' fun k k1 k2 => above g₀ hg k (by omega) k2.le
  rcases h3 with h0 | ⟨j, hj, τ, t0, t1, e3⟩
  · exact ha g₀ hg (by rw [← h0, o1.1, one_mul])
  · have := (G.circle hj t0 t1 e3 (G.pos g₀ hg) (G.norm g₀ hg) (by rw [o1.1, one_mul]) (by rw [o1.2, one_mul])).1
    linarith

end S

end half

/-! ## What a leader on its base column sees and does -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i p l l' : Fin n} {a : Fin m} {b b' Ξ ρ : ℝ}
  {z : ℝ × ℝ}

/-- **If no follower has the colour of the other leader**, a leader that sees a final phase goes to `(b, Ξ)`: it is never called
down.  (The first case of the rule; `SevenSeenOver.lead_go` does not say that the other cases exclude it.) -/
theorem lead_absent (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : SevenMixed.Turn col x i ρ z)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (habs : ∃ b' l', Leads x b' l' ∧ b' ≠ b ∧ ∀ f, Foll n (x f).1 → col f ≠ col l') :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb' hl.1 hw' hl.2
  have hN : ∀ q ∈ seenBy col x i a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Ξ, .inr hI⟩
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hI' := SevenSeenOver.final_down (x i).2 hI
  rw [SevenSeenOver.seenBy_down] at hI'
  have hC := lead_call (i := i) (b := b') (x := lower (x i).2 x) h' ho hQ (sub_self _) hl hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [SevenSeenOver.gap_lower]; exact hg⟩) ht
  refine ⟨β, b0, b1, ?_⟩
  rcases hC with ⟨-, rfl⟩ | ⟨hnc, -⟩
  · rw [hz]; congr 1; exact Prod.ext rfl (sub_add_cancel _ _)
  · obtain ⟨b₁, l₁, hl₁, hbb, hab⟩ := habs
    refine absurd (.inr ⟨b₁, hl₁.1, hbb, _, hQ.mem (fun e' => hbb (h.lead_base (e' ▸ hl₁) hl)), h.lead_near hl₁, fun q hq hf => ?_⟩) hnc
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    exact hab f hf

/-- In a final phase no leader is above `Ξ`. -/
theorem lead_le (h : Team x col e) (hl : Leads x b l) (hp : Leads x b' p)
    (hI : InFinal n (palette col) (seenBy col x p a) Ξ) : (x l).2 ≤ Ξ := by
  have mem := Finset.mem_image_of_mem (fun i => (x i, if i = p then a else col i)) (Finset.mem_univ l)
  have low : ∀ k : ℕ, row Ξ k ≤ Ξ := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold row; linarith
  rcases hI.2 b hl.1 _ mem hl.2 with ⟨-, -, h1⟩ | h1 | ⟨-, -, h1, -⟩ | ⟨-, (h1 | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, e1, e2⟩, -⟩) | ⟨-, -, -, h1⟩⟩
  · exact (show (x l).2 = _ from h1).trans_le (low _)
  · exact (congrArg Prod.snd h1).le
  · exact h1
  · exact (congrArg Prod.snd h1).le
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
    have hfp : f ≠ p := fun e' => h.not_foll hp (e' ▸ hqf)
    simp only [hfp, ite_false] at e2
    have e2 : (x l).2 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ) := e2
    obtain ⟨σ, A, D, -, -, hD, -, -, hs⟩ := h.signal_form (col := col) hl.1 hqf hqo
    rw [hs Ξ] at e2
    simp only at e2
    nlinarith [mul_nonneg s0 hD.le]
  · exact h1

/-- **A follower has the last colour**, if one has the colour of the leader `l'`: every colour is on two robots, and only `l` and `l'`
are no followers. -/
theorem last_colour (h : Team x col e) (hlead : ∀ β j, Leads x β j → j = l ∨ j = l')
    (hf : ∃ f, Foll n (x f).1 ∧ col f = col l') : ∃ g, Foll n (x g).1 ∧ rk (palette col) (col g) = (palette col).card := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ col ⟨l, Finset.mem_univ l⟩
  have top : ∀ g, col g = col i → rk (palette col) (col g) = (palette col).card := fun g hg => by
    unfold rk
    rw [Finset.filter_true_of_mem fun c hc => ?_]
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    rw [hg]; exact hi j (Finset.mem_univ j)
  have lead : ∀ j, ¬ Foll n (x j).1 → j = l ∨ j = l' := fun j hj => by
    unfold Foll at hj
    push Not at hj
    obtain ⟨β, hβ, hw⟩ := hj
    exact hlead β j ⟨hβ, wide_of_near hw⟩
  obtain ⟨j, hji, hj⟩ := h.twice i
  by_cases h1 : Foll n (x i).1
  · exact ⟨i, h1, top i rfl⟩
  by_cases h2 : Foll n (x j).1
  · exact ⟨j, h2, top j hj⟩
  obtain ⟨f, hff, hfc⟩ := hf
  refine ⟨f, hff, top f ?_⟩
  rcases lead i h1 with rfl | rfl
  · rcases lead j h2 with rfl | rfl
    · exact absurd rfl hji
    · rw [hfc, hj]
  · exact hfc

end views

/-! ## Signals in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **One *Look* of the leader `l`** in the numbers of both halves: a service, or a final phase seen from off the base column; or it is on
its base column and stays on it, and it does not go down unless the followers are as in `Called`. -/
theorem sees (B : Unlifted r α c e b b' l l' s T) {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t l) :
    (∃ Ξ, (∀ g ∈ halfOf (plc r α c s) b', Seen1 (sigA w.1.col (plc r α c s) b' g) (sigD w.1.col (plc r α c s) b' g)
        (below w.1.col g) Ξ (plc r α c t g).2 ((plc r α c t l').1 - b') (plc r α c t l').2) ∧
      View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
        (far (plc r α c s) b) (fun g => (plc r α c t g).2) Ξ ((plc r α c t l).1 - b) (plc r α c t l).2
        ((tgt r α c (t + 1) l).1 - b) (tgt r α c (t + 1) l).2) ∨
    ((plc r α c t l).1 - b = 0 ∧ (tgt r α c (t + 1) l).1 - b = 0 ∧ ((plc r α c t l).2 ≤ (tgt r α c (t + 1) l).2 ∨
      Called (halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b') (below w.1.col) ((palette w.1.col).card + 1 / 2)
        (fun g => (plc r α c t g).2))) := by
  have D := B.duo
  have h₀ := B.team le_rfl (h1.trans h2.le)
  have h := B.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hq
  obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp => (B.near t h1 h2.le β p hp).2
  have fne : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ l := fun hf e' => h.not_foll (D.lead t) (e' ▸ hf)
  by_cases hF : SeesFinal r α c t l
  swap
  · obtain ⟨a, Ξ, hI⟩ := (B.view t h1 h2 hq).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead t) hT hI hF
    have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    obtain ⟨S', O'⟩ := serve_of h (D.lead t) hI
    exact .inl ⟨Ξ, (view_of h₀ h (D.lead' t) S' O' fun _ _ => rfl).1, V⟩
  obtain ⟨a, ha, Ξ, hI⟩ := id hF
  by_cases hx : (plc r α c t l).1 = b
  swap
  · refine .inl ⟨Ξ, fun g hg => .inr (.inl ?_), final_view h₀ h D.even (D.lead t) hT q2 q1 hin ha hI hx⟩
    have := (off_ray hI (fun f hf => fne hf) (D.lead t) hx).1 g ((same_half h₀ h).1 hg).1
    unfold gap at this
    rw [row_at] at this; linarith
  right
  have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
    obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
    have h8 := B.n8
    obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
    obtain ⟨i1, k1⟩ := (hNK g).1 hg
    obtain ⟨i2, k2⟩ := (hNK g').1 hg'
    rcases SevenSeenInside.one_off D (D.lead t) hI i1 i2 k1 k2 hne with h | h
    · exact ⟨g, (D.inner t i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
    · exact ⟨g', (D.inner t i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
  have le := lead_le h (D.lead t) (D.lead t) hI
  refine ⟨by rw [hx, sub_self], ?_⟩
  by_cases hA : ∃ b' l', Leads (plc r α c t) b' l' ∧ b' ≠ b ∧ ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l'
  · obtain ⟨β, b0, b1, hz⟩ := lead_absent h D.even (D.lead t) hT q2 q1 hin ha hI hex hA
    rw [hz]; unfold partWay; simp only
    exact ⟨by rw [hx]; ring, .inl (by nlinarith)⟩
  obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := lead_go h D.even (D.lead t) hT q2 q1 hin ha hI hex
  rcases hc with ⟨hc, -⟩ | ⟨-, hc1, hc⟩
  · exact absurd hc (not_or.2 ⟨fun h => h hx, hA⟩)
  rw [hz]; unfold partWay; simp only
  refine ⟨by rw [hx, hc1]; ring, ?_⟩
  rcases hc with -  | ⟨-, ⟨hc, -⟩ | ⟨hc, -⟩⟩
  · right
    push Not at hA
    obtain ⟨g, hg, hgk⟩ := last_colour (l := l) (l' := l') h (fun β j hj => (D.third hj).imp And.right And.right)
      (hA b' l' (D.lead' t) D.ne.symm)
    have mF : ∀ {j}, Foll w.1.n (plc r α c t j).1 → j ∈ halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b' := fun {j} hj => by
      rw [Finset.mem_union, same_half h₀ h, same_half h₀ h]
      by_cases ho : Own b (plc r α c t j).1
      · exact .inl ⟨hj, ho⟩
      · refine .inr ⟨hj, ?_⟩
        by_contra ho'
        exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 ho ho')
    refine ⟨⟨g, mF hg, by unfold below; rw [hgk]⟩, Ξ, fun j hj => ?_⟩
    have hjf : Foll w.1.n (plc r α c t j).1 := by
      rcases Finset.mem_union.1 hj with hj | hj
      · exact ((same_half h₀ h).1 hj).1
      · exact ((same_half h₀ h).1 hj).1
    exact (hI.1 _ (SevenSeenInside.mem_seenBy (fne hjf)) hjf).1
  · left; rw [hc]; linarith
  · left; rw [hc]; nlinarith

/-- `sigA` is never zero: every signal point is off the base column. -/
theorem sigA_ne {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (hb : Base n b) :
    ∀ g ∈ halfOf x b, sigA col x b g ≠ 0 := fun g hg => by
  obtain ⟨hf, ho⟩ := mem_half.1 hg
  obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := h.signal_form (col := col) hb hf ho
  unfold sigA
  rw [hs 0]
  simp only
  rcases hσ with rfl | rfl <;> intro h0 <;> linarith

/-- **At the last *Look* of `l` before a wrong signal of `l` all followers of the other half wait** on the `X` that `l` reads. -/
theorem far_waits (B : Unlifted r α c e b b' l l' s T) (B' : Unlifted r α c e b' b l' l s T) {s₀ a₀ t : ℕ} {X Y : ℝ} {f : Fin w.1.n}
    (E₁ : r.Epoch s s₀) (hex : ∃ u, s₀ ≤ u ∧ u < a₀ ∧ r.Looks u l')
    (Bd : Bad r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - b)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2) T a₀ t X Y f) :
    ∀ g ∈ halfOf (plc r α c s) b', (plc r α c a₀ g).2 = X := by
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have e1 := E₁.1
  obtain ⟨u₀, v1, v2, v3⟩ := hex
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) tT.le
  have S := B.half hsT
  have S' := B'.half hsT
  have hXY := (waits S (by omega) (fun k k1 k2 => S.down E₁ (by omega) k (by omega) k2) Bd).1
  -- the leader is off its base column when the signal is obeyed
  have hp := (signal S (by omega) tT Bd.hf Bd.lf Bd.mv).1
  -- its last view, with the other half
  obtain ⟨Ξ, h1, V⟩ := (sees B (show s ≤ a₀ by omega) (by omega) Bd.lq).resolve_right fun h0 =>
    hp (S.home (by omega) at' tT.le Bd.lq h0.1 h0.2.1 Bd.no)
  obtain rfl := view_unique S.geo V Bd.V
  -- the signal, read by the followers of both halves
  obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 Bd.hf
  obtain ⟨-, x2, hT⟩ := D.look Bd.lf
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) tT.le
  obtain ⟨b₁, l₁, Y', k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hff hT (fun h0 => Bd.mv (congrArg Prod.snd h0))
    ⟨b, l, D.lead t, fun h0 => hp (by simp only [h0, sub_self])⟩
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hff) hfo Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  obtain rfl := obeyed_unique Bd.O (obeyed_of h₀ h hff Rd r1 r2)
  refine other_waits S' (sigA_ne h₀ (D.lead' s).1) e1 (S'.down E₁ (by omega)) ⟨u₀, v1, v2, v3⟩ at'.le tT hXY h1 (fun g hg => ?_) ?_
  · obtain ⟨hgf, hgo⟩ := (same_half h₀ h).1 hg
    have hne : g ≠ f := by
      rintro rfl
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (h.onCol hgf) hfo hgo)
    have hb := (S'.geo.row g hg)
    rcases Rd.other g hgf hne with (h3 | h3) | ⟨h3, -⟩
    · show Y - below w.1.col g ≤ (plc r α c t g).2
      linarith
    · exact h3.ge
    · exact h3.le
  · rcases Rd.leads b' l' (D.lead' t) D.ne.symm with ⟨g, hg, hgo, σ, s0, s1, h3⟩ | ⟨h3, -⟩
    · have hm := (same_half (b := b') h₀ h).2 ⟨hg, hgo⟩
      exact .inr ⟨g, hm, σ, s0, s1, on_iff.2 (by rw [← h₀.same_signal h (mem_half.1 hm).1]; exact h3)⟩
    · exact .inl (by simp only [h3, sub_self])

/-- **Every signal is right after six epochs**, for any number of colours, if no follower of either half obeys a last signal. -/
theorem right (B : Unlifted r α c e b b' l l' s T) (B' : Unlifted r α c e b' b l' l s T) {m t : ℕ} {f : Fin w.1.n}
    (hE : r.EpochsBetween 6 s m) (h1 : m ≤ t) (h2 : t < T) (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₅, E₅, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₆, E₆, hE, l6⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  have e6 := E₆.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.half hsT
  have S' := B'.half hsT
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₆ l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨-, x2, hT⟩ := D.look hM.1
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) h2.le
  obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hf hT hM.2 hoff
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hf) ho Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  have O := obeyed_of h₀ h hf Rd r1 r2
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
  -- the target is not the place, and both are in one column
  have hcol : (tgt r α c (t + 1) f).1 = (plc r α c t f).1 := by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  have mv : (tgt r α c (t + 1) f).2 ≠ (plc r α c t f).2 := fun hx => hM.2 (Prod.ext hcol hx)
  have off := (signal S (by omega) h2 hm hM.1 mv).1
  obtain ⟨X, hX, V⟩ := (B.look (show s ≤ u by omega) (show u < T by omega) u3).resolve_right fun h0 =>
    off (S.home (by omega) u2 h2.le u3 h0.1 h0.2 u4)
  have hW : ∀ g ∈ halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b', ∀ k k', s₁ ≤ k → k ≤ k' → k' ≤ T →
      (plc r α c k' g).2 ≤ (plc r α c k g).2 := fun g hg k k' a1 a2 a3 => by
    rcases Finset.mem_union.1 hg with hg | hg
    · exact S.fall hg (by omega) a2 a3 fun j j1 j2 => S.down E₁ (by omega) j (by omega) j2
    · exact S'.fall hg (by omega) a2 a3 fun j j1 j2 => S'.down E₁ (by omega) j (by omega) j2
  obtain ⟨y₀, y1, y2, y3⟩ := Sys.look_in E₂ l'
  obtain rfl : Ξ = X := by
    by_contra hne
    exact no_bad S (F := halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b') (sigA_ne h₀ (D.lead s).1)
      (fun k k1 k2 hk => (sees B k1 k2 hk).imp (fun ⟨Ξ, _, V⟩ => ⟨Ξ, V⟩) id) Finset.subset_union_left
      (half_three h₀ D.even hn (D.lead s).1) e1 le_rfl (S.down E₁ (by omega)) hW E₂ E₃ E₄ E₅
      (fun a₀ t X Y f a1 Bd g hg hgH => far_waits B B' E₁ ⟨y₀, y1, by omega, y3⟩ Bd g ((Finset.mem_union.1 hg).resolve_left hgH))
      u1 t f Ξ ⟨u2, h2, u3, u4, V, hm, hM.1, mv, O, hne⟩
  have S₁ := S.sys (u := u) (T' := t) (by omega) h2.le fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact ⟨Ξ, V⟩
    · exact absurd hj (u4 j j1 j2)
  obtain ⟨L₀, -⟩ := S₁.view_leg (Q := fun _ => True) le_rfl u2 u3 V fun _ _ _ => trivial
  obtain ⟨L, -⟩ := leg_on S₁ (by omega) u2 le_rfl (fun k k1 k2 => S.down E₁ (by omega) k (by omega) (by omega))
    (fun k k1 k2 => u4 k (by omega) k2) L₀
  obtain ⟨-, r3, -, -, r5⟩ := L.right S.geo O
  obtain ⟨o1, o2⟩ := r5.resolve_left mv
  have p1 := on_iff.1 o1
  have p2 := on_iff.1 o2
  rw [onWay_one, ← h₀.same_signal h (mem_half.1 hm).1] at p1 p2
  have hk : k = rk (palette w.1.col) (w.1.col f) := (h.way_decode (Ξ := Ξ) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by
    rw [onWay_one, ← p1]; exact Rd.point)).2.2
  subst hk
  refine ⟨Ξ, u, u2, u3, u4, hX, Rd, r1, fun t' t1 hn' => ?_⟩
  have stand : plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f ∧ tgt r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f := by
    induction t', t1 using Nat.le_induction with
    | base => exact ⟨p1, p2⟩
    | succ t' t1 ih =>
      obtain ⟨i1, i2⟩ := ih fun k k1 k2 => hn' k k1 (by omega)
      obtain ⟨β, -, -, x3, x4⟩ := (D.one t' l).resolve_right fun hx => hn' t' t1 (by omega) hx.1
      exact ⟨by rw [x3, i1, i2, SevenSeenInside.way_rest], by rw [x4, i2]⟩
  exact stand.1

/-- **After six epochs a signal is right, unless a last signal was obeyed before it**, in one of the halves, since the start `s`.  Even
`n ≥ 8`, any number of colours, two or more; `Seen` and `Inside` are the hypotheses of `InsideEnds`.  The leader `l` is that of the half of `f`. -/
theorem right_of_quiet (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 6 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β)
    (hL : ¬ ∃ u g, s ≤ u ∧ u < t ∧ LastSignal r α c u g) {b : ℝ} {l : Fin w.1.n} (hl : Leads (plc r α c t) b l)
    (hfo : Own b (plc r α c t f).1) : RightSignal r α c b l t f := by
  have sm := epochs_le hE
  obtain ⟨e, b₁, b₂, l₁, l₂, D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  have sign : ∀ u, s ≤ u → u < t + 1 → ∀ g, ¬ LastSignal r α c u g := fun u a1 a2 g hg => by
    rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
    · obtain ⟨β, p, hp, hne⟩ := hoff
      exact hne (hg.2.2 β p hp)
    · exact hL ⟨u, g, a1, a2, hg⟩
  have mk : ∀ {b b' l l'}, Duo r α c e b b' l l' → Unlifted r α c e b b' l l' s (t + 1) := fun {b b' l l'} D =>
    ⟨D, hn, fun u a1 a2 => hN u a1 (by omega), fun u a1 a2 => hQ u a1 (by omega),
      fun u a1 a2 hl => hV u a1 (by omega) b l (D.lead u) hl, fun u a1 a2 g _ => sign u a1 a2 g⟩
  rcases D.third hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact right (mk D) (mk D.symm) hE h1 (Nat.lt_succ_self t) hf hfo hM hoff
  · exact right (mk D.symm) (mk D) hE h1 (Nat.lt_succ_self t) hf hfo hM hoff

/-- **After six epochs a signal is right, or a last signal was obeyed before it in the same half, or both of these happened**: a last
signal was obeyed in the other half, and the leader of `f` saw a final phase from its base column and has two followers of low
rank.  This is `SevenLastThenSignal.right_or_low` with its third case narrowed.  Even `n ≥ 8`, any number of colours. -/
theorem right_or_both (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 6 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      (∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∨
      ((∃ u g, s ≤ u ∧ u < t ∧ ¬ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∧
        (∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b) ∧
        ∃ g g', g ≠ g' ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ Foll w.1.n (plc r α c t g').1 ∧
          Own b (plc r α c t g').1 ∧
          rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') < (palette w.1.col).card)) := by
  obtain ⟨m₄, E₄, E₂⟩ := epochs_add 4 (b := 2) hE
  have k2 := epochs_le E₂
  obtain ⟨b, l, hl, hfo, h | h | ⟨h4, h5⟩⟩ :=
    SevenLastThenSignal.right_or_low hδ hr hn ho h2 hF hS hI E₄ (k2.trans h1) h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, .inl h⟩
  · exact ⟨b, l, hl, hfo, .inr (.inl h)⟩
  refine ⟨b, l, hl, hfo, ?_⟩
  by_cases hL : ∃ u g, s ≤ u ∧ u < t ∧ LastSignal r α c u g
  swap
  · exact .inl (right_of_quiet hδ hr hn ho h2 hF hS hI hE h1 h3 hf hM hoff hL hl hfo)
  obtain ⟨u, g, u1, u2, hg⟩ := hL
  by_cases hgo : Own b (plc r α c u g).1
  · exact .inr (.inl ⟨u, g, u1, u2, hgo, hg⟩)
  · exact .inr (.inr ⟨⟨u, g, u1, u2, hgo, hg⟩, h4, h5⟩)

/-- **`LateRight` in stretches without last signals**, any number of colours, with `C = 6`: the text of `SevenLateSignals.LateRight` with
one more hypothesis, no last signal is obeyed in the stretch (`hL`). -/
theorem lateRight_of_quiet (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m : ℕ} (hE : r.EpochsBetween 6 s m)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hL : ∀ t, s ≤ t → t < T → ∀ g, ¬ LastSignal r α c t g) :
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → SevenNoSink.Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f := by
  intro t f h1 h3 hf hM hoff
  obtain ⟨b, l, hl, hfo, h | ⟨u, g, u1, u2, -, h⟩ | ⟨⟨u, g, u1, u2, -, h⟩, -⟩⟩ :=
    right_or_both hδ hr hn ho h2 hF hyp.1 hyp.2 hE h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, h⟩
  · exact absurd h (hL u u1 (u2.trans h3) g)
  · exact absurd h (hL u u1 (u2.trans h3) g)

end runs

end SevenLowRanks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
