module

public import MobilityMatters.Survey.Separation.Async.SevenOwnRank
public import MobilityMatters.Survey.Separation.Async.SevenApartTwo

@[expose] public section


/-!
# Seventh revision for `separation/async`, two colours: the closest follower does not read the rank 2 after a signal.  Even `n ≥ 8`

Hub task 7271, which continues 7261 (`Async/SevenOwnRank.lean`, item 1 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateNear` is neither proved nor refuted; it stays OPEN, also for two colours.**  The case is: two colours, the closest follower `g`
of a half and another follower of this half have rank 1, and `g` obeys a last signal with the rank 2 (`ReadsTwo`).  Proved is that this
does not happen late once *any other kind of Look* has moved `g`.  Left is a `g` all of whose moves were such readings (`LateWoken`).

| source | Lean | status |
|---|---|---|
| ours: from `C` epochs on, every signal given while a leader is off its base column is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: a late reading of 2 comes after a move of `g` of another kind, two colours | `SevenNearRanks.LateWoken` | a hypothesis here; PROVED later: `SevenWoken.lateWoken` (hub task 7313) |
| ours: `SevenOwnRank.LateNear` with the hypothesis of two colours | `SevenNearRanks.LateNearTwo` | **OPEN**; follows from the two above |
| p. 188, LAST SIGNAL: what one *Look* says about the callers in the half of the reader | `SevenNearRanks.look_of_last` | PROVED, one *Look* (CONDITIONAL: `n` even, no waiting view, no homecoming, all leaders on their base columns) |
| ours: a signal that is let go was given just after a reading of 2 | `SevenNearRanks.let_go` | PROVED (CONDITIONAL: `Field`, `AllRight`, two colours, two epochs before) |
| ours: two mates on one height do not both have a target `1/4` lower | `SevenNearRanks.no_pair` | PROVED (CONDITIONAL: `Field`, `AllRight`, two colours, four epochs before, the leader at no signal point of the two) |
| ours, (1) of the task: after a right signal `g` does not read 2 | `SevenNearRanks.signal_then` | PROVED (CONDITIONAL: `Field`, `AllRight`, two colours, four epochs before) |
| ours, (2) of the task: once a signal or an own reading has moved `g`, it never reads 2 again | `SevenNearRanks.never_again` | PROVED (CONDITIONAL: the same) |
| ours: the same late in a stretch | `SevenNearRanks.lateNear_woken` | PROVED (CONDITIONAL: `LateRight`, open) |
| ours, (3) of the task: `LateNear` for two colours | `SevenNearRanks.lateNearTwo_of` | PROVED (CONDITIONAL: `LateRight`, open, and `LateWoken`, proved in `SevenWoken`) |
| ours, (3) of the task: `LateHeld` for two colours | `SevenNearRanks.lateHeldTwo_of` | PROVED (CONDITIONAL: `LateRight`, open, and `LateWoken`, proved in `SevenWoken`) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenHeldSignals.Field`: even `n ≥ 8`, two colours or more, both leaders near their bases and not outside, no waiting state and no
  homecoming, every view of a leader a service or a final phase.  `SevenHeldSignals.field_of` proves it from `Seen` and `Inside`.
* `SevenOwnRank.AllRight`: every signal that moves a follower while a leader is off its base column is right.  `LateRight` gives it.
* `SevenHeldSignals.Gives`: the follower obeys at this time a right signal, read under a level.
* `First`: `g` is the closest follower of the half and has rank 1.  `Mate`: another follower of this half with rank 1.

## Why

The row of rank `k` under `Ξ` is `k + 1/2` below `Ξ`.  If `g` reads 2 under `Ξ`, all others of rank 1 are **exactly** on `Ξ - 3/2`, and `g` is
within `1/4` of `Ξ - 5/2`.

1. **The state at the reading** (`no_last_between`, `mate_high`).  Let the last move of `g` be a right signal at `t` under `X`.  This signal
   is held, so `g` rests on `X - 3/2` and `Ξ` is in `X + [3/4, 5/4]`.  A last signal in between would be read with `g` on its true row, and
   then the others of rank 1 stay at `X - 1` or below, but they are at `X - 3/4` or above at the reading.  So every mate was on `X` at
   the time `t` and falls to `Ξ - 3/2` on a move that was pending then.
2. **No follower of rank 2** is in the half (`no_second`): its signals are held by `held_of_ranks`, so it cannot be on its way.  A half
   has three followers, so there are two mates, both on `X`, both with a target `1/4` lower or more.
3. **Two mates do not fall together** (`no_pair`).  Take the later of their two last *Looks*, that of `B`; `A` is the other one.
   * `B` obeyed a last signal with the rank 1: `g` is closer, so `B` goes to its row at most, and `A` is not above this row (`Look`).
   * `B` obeyed a last signal with the rank 2, `A` a last signal: `A` was `3/4` higher then, but it stays within `1/4` of one row.
   * `B` obeyed a last signal with the rank 2, `A` a signal: `no_two_below`, **by induction on the time of the reading by `B`**.
   * `B` obeyed a signal, `A` a last signal: the signal was let go, so `g` had read 2 just before (`let_go`); the heights do not fit.
   * both obeyed signals: `two_signals`.
4. **After an own reading** `SevenOwnRank.no_greater` excludes the rank 2.  Induction over the moves of `g` gives `never_again`.

## What is left (a flat list)

1. `LateWoken`: a closest follower `g` of rank 1, with a mate, all of whose moves since the start of the stretch were readings of 2.
   PROVED later: `SevenWoken.lateWoken`.
2. `LateRight`, for any number of colours.
3. Three colours or more: `LateNear` with `rank g + rank f` not more than the number of colours.  Nothing is proved here about this.

## Search: evidence, not a proof

Run before the proof: the program of task 7261 (exact arithmetic, integer vectors, no tolerance; an adversary that looks for stops), with
the kind of the last move of every follower, and new starts built backwards from the state in 1.  `(n, colours) = (8, 2), (10, 2)`, 9
CPU-minutes.  The closest follower of rank 1, with a mate, obeyed a last signal with the rank 2 in 463 cases, **all in the first epoch**.
Its last move before was: none since the start 364; another reading of 2: 99; a right signal 0; an own reading 0.
17 of the 463 are in runs from **idle** starts, which are the time 0 of a run; all others are from planted old targets, and it is not
shown that a run reaches those.  Control: the program finds the homecoming of task 7160, for `n = 6` and `n = 8`.
**Limits**: sampled, stops at special heights only; the zeros in later epochs alone are weak evidence for `LateWoken`.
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

namespace SevenNearRanks

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLateSignals (LateRight last_look)
open SevenLastThenSignal (last_such)
open SevenHeldSignals
open SevenHeldService (rest_or foll_at abs_at tgt_col point_off)
open SevenLateClear
open SevenApartTwo (Takes drift one_way)
open SevenOwnRank

/-! ## One *Look*: who may call from where -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ : ℝ} {z : ℝ × ℝ}

/-- **A last signal of the follower `i`, read under `Ξ` with the rank `k`**: `SevenApartTwo.Takes`, and what the rule for callers
adds inside the half of `i`.  Another follower farther from the base with the colour of rank `k` is not below its row (`low`).  If
a closer follower has this colour, then `i` gets no target below its row, unless it is there already (`fall`).  If `i` is above its
row, then no other follower of this colour in the half is above its row (`above`). -/
structure Look (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  takes : Takes col x i z Ξ k
  low : ∀ g b, Base n b → Foll n (x g).1 → g ≠ i → Own b (x g).1 → Own b (x i).1 → rk (palette col) (col g) = k →
    |(x i).1 - b| < |(x g).1 - b| → Ξ - (k + 1 / 2) ≤ (x g).2
  fall : ∀ g b, Base n b → Foll n (x g).1 → g ≠ i → Own b (x g).1 → Own b (x i).1 → rk (palette col) (col g) = k →
    |(x g).1 - b| < |(x i).1 - b| → Ξ - (k + 1 / 2) ≤ z.2 ∨ (x i).2 ≤ z.2
  above : ∀ g b, Base n b → Foll n (x g).1 → g ≠ i → Own b (x g).1 → Own b (x i).1 → rk (palette col) (col g) = k →
    Ξ - (k + 1 / 2) < (x i).2 → (x g).2 ≤ Ξ - (k + 1 / 2)

/-- **Every last signal is read as `Look` says**, for some level and some rank. -/
theorem look_of_last (h : Team x col e) (hn : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, Look col x i z Ξ k := by
  obtain ⟨Q, k, Ξ, β, t, hQ, hk, hR, -, hRep, stay, b0, b1, ez⟩ := own_look h hn hW hH hi hT hz hon
  have mi : (((x i).1, (0 : ℝ)), k) ∈ insert (((x i).1, (0 : ℝ)), k) Q := Finset.mem_insert_self _ _
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert (((x i).1, (0 : ℝ)), k) Q := fun {g} hg =>
    Finset.mem_insert_of_mem (hQ.mem hg)
  obtain ⟨R, hRd⟩ : ∃ R, R = row Ξ (rk (palette col) k) := ⟨_, rfl⟩
  have hR' : R = Ξ - (rk (palette col) k + 1 / 2) := hRd
  have oi : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) = 0 - R := by rw [hRd]; rfl
  have og : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = (x g).2 - (Ξ + (x i).2 - below col g) := fun g => by
    unfold off row below; simp only; ring
  have ho := (hR.1.1.2.1 _ mi hi).1
  rw [oi, abs_le] at ho
  have b1' := sub_nonneg.2 b1
  have hue : ∀ {g}, rk (palette col) (col g) = rk (palette col) k → col g = k := fun h => rk_inj (mem_palette col _) hk h
  have hbe : ∀ {g}, rk (palette col) (col g) = rk (palette col) k → below col g = rk (palette col) k + 1 / 2 := fun h => by
    unfold below; rw [h]
  -- the answer, and which targets are possible
  obtain ⟨θ, t1, t2, ht, hex, hcall⟩ : ∃ θ : ℝ, -(1 / 4) ≤ θ ∧ θ ≤ 1 / 4 ∧ t.2 = R + θ ∧ (∀ g, Foll n (x g).1 → g ≠ i → col g ≠ k →
      off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0) ∧
      (θ < 0 → ∃ b, Base n b ∧ Own b (x i).1 ∧ Closest n (insert (((x i).1, (0 : ℝ)), k) Q) (((x i).1, 0), k) b) := by
    have hRep := hRep
    unfold Reply at hRep
    rw [← hRd] at hRep
    rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨hSt, ⟨⟨b, hN, hob⟩, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · exact ⟨-(1 / 4), le_rfl, by norm_num, by rw [ht]; ring, fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne),
        fun _ => ⟨b, hN.1, hob, hN.2.1⟩⟩
    · exact ⟨1 / 4, by norm_num, le_rfl, by rw [ht], fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne),
        fun h => absurd h (by norm_num)⟩
    · exact absurd ht stay
    · refine ⟨0, by norm_num, by norm_num, by rw [ht, add_zero], fun g hg hgi hne => ?_, fun h => absurd h (lt_irrefl _)⟩
      by_contra hx
      refine hne (hR.1.2 _ (mem hgi) _ mi hg hi hx fun h0 => stay ?_)
      rw [oi] at h0
      rw [ht, show R = 0 by linarith]
  refine ⟨Ξ + (x i).2, rk (palette col) k, ⟨rk_pos hk, rk_le _ _, fun g hg hgi => ?_, fun g hg hgi hne => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← og]; exact (hR.1.1.2.1 _ (mem hgi) hg).1
  · have := hex g hg hgi fun e' => hne (by rw [e'])
    rw [og] at this; linarith
  · rw [abs_le]; constructor <;> linarith [ho.1, ho.2]
  · rw [ez, ht, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
      mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
  · intro g b hb hg hgi hog hoi hrg hlt
    by_contra hc
    have hneg : off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) < 0 := by rw [og, hbe hrg]; linarith
    obtain ⟨b₁, h1, h2, h3⟩ := (hR.1.1.2.1 _ (mem hgi) hg).2 hneg.ne
    have hob : Own b₁ (x g).1 := by
      rcases h3 with h3 | h3
      · exact h3.2
      · exact absurd h3.1 (not_lt.2 hneg.le)
    obtain rfl := own_unique hb h1 (h.onCol hg) hog hob
    exact absurd (h2 _ mi hi (hue hrg).symm) (not_le.2 hlt)
  · intro g b hb hg hgi hog hoi hrg hlt
    have hθ : 0 ≤ θ := by
      by_contra hc
      obtain ⟨b₁, h1, h2, h3⟩ := hcall (not_le.1 hc)
      obtain rfl := own_unique hb h1 (h.onCol hi) hoi h2
      exact absurd (h3 _ (mem hgi) hg (hue hrg)) (not_le.2 hlt)
    rw [ez]
    rcases le_total 0 t.2 with h0 | h0
    · right; nlinarith [mul_nonneg b0 h0]
    · left; nlinarith [mul_nonneg b1' (neg_nonneg.2 h0)]
  · intro g b hb hg hgi hog hoi hrg hlt
    by_contra hc
    have p1 : 0 < off (palette col) Ξ (((x i).1, (0 : ℝ)), k) := by rw [oi]; linarith
    have p2 : 0 < off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) := by rw [og, hbe hrg]; linarith
    obtain ⟨b₁, h1, h2, h3⟩ := (hR.1.1.2.1 _ mi hi).2 p1.ne'
    obtain ⟨b₂, k1, k2, k3⟩ := (hR.1.1.2.1 _ (mem hgi) hg).2 p2.ne'
    have o1 : ¬ Own b₁ (x i).1 := by
      rcases h3 with h3 | h3
      · exact absurd h3.1 (not_lt.2 p1.le)
      · exact h3.2
    have o2 : ¬ Own b₂ (x g).1 := by
      rcases k3 with k3 | k3
      · exact absurd k3.1 (not_lt.2 p2.le)
      · exact k3.2
    have o3 : ¬ Own b₁ (x g).1 := fun ho => o1 (by
      obtain rfl := own_unique hb h1 (h.onCol hg) hog ho
      exact hoi)
    obtain rfl := not_own_one h1 k1 o3 o2
    exact hgi (same_far h hn h1 hg hi (le_antisymm (k2 _ mi hi (hue hrg).symm) (h2 _ (mem hgi) hg (hue hrg))))

end look

/-! ## Heights between two events -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' f g A B : Fin w.1.n} {s T : ℕ}

/-- A robot that still has a lower target fell all the time since its last *Look*. -/
theorem fall_on (D : Duo r α c e b b' l l') {x : Fin w.1.n} {a i j t : ℕ} (h1 : a ≤ i) (h2 : i ≤ j) (h3 : j ≤ t)
    (hn : ∀ k, a ≤ k → k < t → ¬ r.Looks k x) (hz : (tgt r α c t x).2 < (plc r α c t x).2) :
    (tgt r α c j x).2 = (tgt r α c t x).2 ∧ (plc r α c j x).2 ≤ (plc r α c i x).2 ∧ (tgt r α c t x).2 < (plc r α c j x).2 := by
  obtain ⟨e1, β, b0, b1, x1⟩ := glide D h2 fun k a1 a2 => hn k (by omega) (by omega)
  obtain ⟨e2, γ, c0, c1, x2⟩ := glide D h3 fun k a1 a2 => hn k (by omega) (by omega)
  rw [e2] at hz ⊢
  have y1 : (tgt r α c j x).2 < (plc r α c j x).2 := by
    by_contra hc
    rw [x2] at hz
    nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 (not_lt.1 hc))]
  refine ⟨rfl, ?_, y1⟩
  have y2 : (tgt r α c i x).2 < (plc r α c i x).2 := by
    by_contra hc
    rw [e1, x1] at y1
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 hc))]
  rw [x1]
  nlinarith [mul_nonneg b0 (sub_nonneg.2 y2.le)]

/-- The same from the last *Look* itself on. -/
theorem fall_from (D : Duo r α c e b b' l l') {x : Fin w.1.n} {v i j t : ℕ} (hv : r.Looks v x) (h1 : v ≤ i) (h2 : i ≤ j) (h3 : j ≤ t)
    (hvt : v < t) (hn : ∀ k, v < k → k < t → ¬ r.Looks k x) (hz : (tgt r α c t x).2 < (plc r α c t x).2) :
    (tgt r α c (v + 1) x).2 = (tgt r α c t x).2 ∧ (plc r α c j x).2 ≤ (plc r α c i x).2 ∧
      (tgt r α c t x).2 < (plc r α c j x).2 := by
  have hn' : ∀ k, v + 1 ≤ k → k < t → ¬ r.Looks k x := fun k a1 a2 => hn k (by omega) a2
  have e0 := (D.look hv).2.1
  have h0 := fall_on D (le_refl (v + 1)) le_rfl (show v + 1 ≤ t from hvt) hn' hz
  refine ⟨h0.1, ?_⟩
  rcases h1.eq_or_lt with rfl | h1
  · rcases h2.eq_or_lt with rfl | h2
    · rw [← e0]; exact ⟨le_rfl, h0.2.2⟩
    · rw [← e0]; exact (fall_on D le_rfl h2 h3 hn' hz).2
  · exact (fall_on D h1 h2 h3 hn' hz).2

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- A last signal in a run. -/
theorem look_at {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ∃ Ξ k, Look w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k := by
  obtain ⟨-, -, hT⟩ := F.duo.look hL.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  exact look_of_last (F.team h1 h2) F.duo.even q1 q2 hL.1 hT hL.2.1.2 hL.2.2

/-- **A height that no last signal passes is kept**: signals only lower a follower. -/
theorem bound_on {x : Fin w.1.n} {a j : ℕ} {M : ℝ} (h1 : s ≤ a) (h2 : a ≤ j) (h3 : j ≤ T) (hx : Foll w.1.n (plc r α c a x).1)
    (hp : (plc r α c a x).2 ≤ M) (ht : (tgt r α c a x).2 ≤ M)
    (hL : ∀ k, a ≤ k → k < j → LastSignal r α c k x → (tgt r α c (k + 1) x).2 ≤ M) :
    (plc r α c j x).2 ≤ M ∧ (tgt r α c j x).2 ≤ M := by
  have D := F.duo
  induction j, h2 using Nat.le_induction with
  | base => exact ⟨hp, ht⟩
  | succ j h2 ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k a1 a2 => hL k a1 (by omega)
    by_cases hl : r.Looks j x
    · rw [(D.look hl).2.1]
      refine ⟨i1, ?_⟩
      rcases look_low F (by omega) (by omega) hl (foll_at F h1 (by omega) (by omega) (by omega) hx) with h | h
      · exact h.trans i1
      · exact hL j h2 (Nat.lt_succ_self j) h
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one j x).resolve_right fun hx => hl hx.1
      rw [x1, x2]
      refine ⟨?_, i2⟩
      unfold partWay
      simp only
      nlinarith [mul_le_mul_of_nonneg_left i2 b0, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 b1)]

/-- A follower that a *Look* moves gets a target of another height. -/
theorem moves_height {x : Fin w.1.n} {v : ℕ} (h1 : s ≤ v) (h2 : v < T) (hx : Foll w.1.n (plc r α c v x).1) (hM : Moves r α c v x) :
    (tgt r α c (v + 1) x).2 ≠ (plc r α c v x).2 := fun h =>
  hM.2 (Prod.ext (by rw [tgt_col F (v + 1) h1 h2.le hx]) h)

/-- **A *Look* that moves a follower**, if all signals are right: a last signal, or a right signal of the leader of its half. -/
theorem kind_of (hR : AllRight r α c s T) {x : Fin w.1.n} {v : ℕ} (h1 : s ≤ v) (h2 : v < T) (hx : Foll w.1.n (plc r α c v x).1)
    (ho : Own b (plc r α c v x).1) (hM : Moves r α c v x) : LastSignal r α c v x ∨ ∃ Y, Gives r α c b l v x Y :=
  (look_of F hR h1 h2 hM.1 hx ho).resolve_left (moves_height F h1 h2 hx hM)

/-- The leader is at the signal point of one follower at most. -/
theorem one_point {x y : Fin w.1.n} {t : ℕ} {X Y : ℝ} (h1 : s ≤ t) (h2 : t ≤ T) (hx : Foll w.1.n (plc r α c t x).1)
    (hox : Own b (plc r α c t x).1) (hy : Foll w.1.n (plc r α c t y).1) (hoy : Own b (plc r α c t y).1)
    (e1 : plc r α c t l = signalFor w.1.col (plc r α c t) b X x) (e2 : plc r α c t l = signalFor w.1.col (plc r α c t) b Y y) :
    x = y := by
  have h := F.team h1 h2
  have := F.n8
  have G := geo_of h F.duo.even (by omega) (F.duo.lead t).1
  have o1 : On (sigA w.1.col (plc r α c t) b x) (sigD w.1.col (plc r α c t) b x) X 1 ((plc r α c t l).1 - b)
      (plc r α c t l).2 := by
    rw [on_iff, onWay_one]; exact e1
  have o2 : On (sigA w.1.col (plc r α c t) b y) (sigD w.1.col (plc r α c t) b y) Y 1 ((plc r α c t l).1 - b)
      (plc r α c t l).2 := by
    rw [on_iff, onWay_one]; exact e2
  have hxH := mem_half.2 ⟨hx, hox⟩
  have hyH := mem_half.2 ⟨hy, hoy⟩
  have e3 := G.at_point hxH o1 (G.pos y hyH) (G.norm y hyH) (by rw [o2.1, one_mul]) (by rw [o2.2, one_mul])
  subst e3
  exact G.inj x hxH y hyH (by linarith [o1.1, o2.1]) (by linarith [o1.2, o2.2])

/-- After a last signal read under `Ξ` with the rank `k` a follower stays within `1/4` of this row until the next *Look* that moves it. -/
theorem stays_near {u t k : ℕ} {Ξ : ℝ} (h : u ≤ t) (hl : r.Looks u g) (K : Look w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k)
    (hn : ∀ j, u < j → j < t → ¬ Moves r α c j g) : |(plc r α c t g).2 - (Ξ - (k + 1 / 2))| ≤ 1 / 4 := by
  rcases h.eq_or_lt with rfl | h
  · exact K.takes.own
  · exact SevenApartTwo.band F hl K.takes h hn

end field

/-! ## The closest follower of rank 1 and the others of rank 1 in its half -/

/-- **`g` is the closest follower of the half of `b`, and it has rank 1**, at all times from `s` to `T`. -/
structure First (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (s T : ℕ) (g : Fin w.1.n) : Prop where
  foll : ∀ t, s ≤ t → t ≤ T → Foll w.1.n (plc r α c t g).1
  near : ∀ t, s ≤ t → t ≤ T → Nearest r α c b t g
  one : SevenOwnRank.rank w g = 1

/-- `x` is another follower of the half of `b`, also of rank 1. -/
structure Mate (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (s T : ℕ) (g x : Fin w.1.n) : Prop where
  foll : ∀ t, s ≤ t → t ≤ T → Foll w.1.n (plc r α c t x).1
  own : ∀ t, s ≤ t → t ≤ T → Own b (plc r α c t x).1
  ne : x ≠ g
  one : SevenOwnRank.rank w x = 1

/-- **The follower `g` reads the rank 2** in the last signal at the time `u`. -/
def ReadsTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) (g : Fin w.1.n) : Prop :=
  LastSignal r α c u g ∧ ∃ Ξ, Look w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ 2

theorem row_one {x : Fin w.1.n} (h : SevenOwnRank.rank w x = 1) (Y : ℝ) : rowOf w.1.col Y x = Y - 3 / 2 := by
  unfold rowOf row; unfold SevenOwnRank.rank at h; rw [h]; norm_num

theorem below_one {x : Fin w.1.n} (h : SevenOwnRank.rank w x = 1) : below w.1.col x = 3 / 2 := by
  unfold below; unfold SevenOwnRank.rank at h; rw [h]; norm_num

/-- What a *Look* with rank 1 or 2 says about another follower of rank 1: near the first row, exactly on it if the rank read is 2. -/
theorem Look.mate {x : Fin w.1.n} {z : ℝ × ℝ} {Ξ : ℝ} {k u : ℕ} (K : Look w.1.col (plc r α c u) g z Ξ k)
    (hx : Foll w.1.n (plc r α c u x).1) (hne : x ≠ g) (h1 : SevenOwnRank.rank w x = 1) :
    |(plc r α c u x).2 - (Ξ - 3 / 2)| ≤ 1 / 4 ∧ (k = 2 → (plc r α c u x).2 = Ξ - 3 / 2) := by
  have a1 := K.takes.near x hx hne
  rw [below_one h1] at a1
  refine ⟨a1, fun hk => ?_⟩
  have := K.takes.exact' x hx hne (by unfold SevenOwnRank.rank at h1; rw [h1, hk]; norm_num)
  rwa [below_one h1] at this

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- The rank read is 1 or 2, for at most two colours. -/
theorem look_two (hK : (palette w.1.col).card ≤ 2) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ReadsTwo r α c u g ∨ ∃ Ξ, Look w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ 1 := by
  obtain ⟨Ξ, k, K⟩ := look_at F h1 h2 hL
  have a1 := K.takes.k1
  have a2 := K.takes.k2.trans hK
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact .inr ⟨Ξ, K⟩
  · exact .inl ⟨hL, Ξ, K⟩

/-- **A follower of rank 1 that does not read 2 reads its own rank**, also in the sense of `LevelReads`. -/
theorem two_or_own (hK : (palette w.1.col).card ≤ 2) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ReadsTwo r α c u g ∨ ∃ Ξ, LevelReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ 1 := by
  rcases look_two F hK h1 h2 hL with h | ⟨Ξ', K⟩
  · exact .inl h
  right
  obtain ⟨Ξ, k, R, hk⟩ := levels_at F h1 h2 hL
  have a1 := R.reads.k1
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact ⟨Ξ, R⟩
  exfalso
  obtain ⟨j, -, -, ⟨j1, j2, -, j3⟩, -⟩ := R.two
  have c1 := (abs_le.1 (K.takes.near j j2 j1)).2
  have c2 := abs_le.1 K.takes.own
  have c3 := abs_le.1 R.reads.own
  unfold lv at j3
  unfold below at c1
  unfold row at c3
  push_cast at c2 c3
  linarith [c2.1, c2.2, c3.1, c3.2]

omit F in
/-- A follower of rank 1 that reads 2 does not read its own rank in the sense of `LevelReads`. -/
theorem not_both {u : ℕ} (hg : SevenOwnRank.rank w g = 1) (h : ReadsTwo r α c u g) {Ξ : ℝ}
    (R : LevelReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ 1) : False := by
  obtain ⟨-, Ξ', K⟩ := h
  obtain ⟨j, -, -, ⟨j1, j2, j3, j4⟩, -⟩ := R.two
  have c0 := R.top hg.symm j j2 j3
  have c1 := (abs_le.1 (K.takes.near j j2 j1)).1
  have c2 := abs_le.1 K.takes.own
  have c3 := abs_le.1 R.reads.own
  unfold lv at c0
  unfold below at c1
  unfold row at c3
  push_cast at c2 c3
  linarith [c2.1, c2.2, c3.1, c3.2]

/-- `First` and `Mate` from one time. -/
theorem first_of {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (hg : Foll w.1.n (plc r α c t g).1) (hN : Nearest r α c b t g)
    (h : SevenOwnRank.rank w g = 1) : First r α c b s T g :=
  ⟨fun _ a1 a2 => foll_at F h1 h2 a1 a2 hg, fun _ a1 a2 => hN.at (F.team h1 h2) (F.team a1 a2) hg, h⟩

theorem mate_of {t : ℕ} {x : Fin w.1.n} (h1 : s ≤ t) (h2 : t ≤ T) (hx : Foll w.1.n (plc r α c t x).1)
    (ho : Own b (plc r α c t x).1) (hne : x ≠ g) (h : SevenOwnRank.rank w x = 1) : Mate r α c b s T g x :=
  ⟨fun _ a1 a2 => foll_at F h1 h2 a1 a2 hx, fun _ a1 a2 => by rw [abs_at F h1 h2 a1 a2 hx]; exact ho, hne, h⟩

omit F in
theorem closer {x : Fin w.1.n} (G : First r α c b s T g) (M : Mate r α c b s T g x) {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) :
    |(plc r α c t g).1 - b| < |(plc r α c t x).1 - b| := (G.near t h1 h2).2 x (M.foll t h1 h2) (M.own t h1 h2) M.ne

/-- **A signal whose follower still has a lower target is not held** if the leader is not at its signal point any more. -/
theorem not_held {x : Fin w.1.n} {v t : ℕ} {Y : ℝ} (h1 : s ≤ v) (h2 : v < t) (h3 : t ≤ T) (Gv : Gives r α c b l v x Y)
    (hn : ∀ k, v < k → k < t → ¬ r.Looks k x) (hz : (tgt r α c t x).2 < (plc r α c t x).2)
    (hpt : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X x) : ¬ HeldUntil r α c b l x Y v T := by
  intro H
  rcases H t h2.le h3 with h | ⟨u, u1, u2, -, u4⟩
  · exact hpt Y (by rw [(F.team h1 (h2.le.trans h3)).same_signal (F.team (h1.trans h2.le) h3) Gv.foll]; exact h)
  · obtain ⟨a1, -, a3⟩ := fall_from F.duo Gv.look le_rfl u1 u2.le h2 hn hz
    have := Gv.low
    rw [a1, ← u4] at this
    linarith

/-- **A signal for a mate `x` that is let go.**  The closest follower `g` read the rank 2 at its last *Look* `u` before, it is on its
row now with a lower target, and so have all others of the half but `x` lower targets. -/
theorem let_go (hR : AllRight r α c s T) (hK : (palette w.1.col).card ≤ 2) {n₁ n₂ v : ℕ} {x : Fin w.1.n} {Y : ℝ}
    (E₀ : r.Epoch s n₁) (E : r.Epoch n₁ n₂) (h1 : n₂ ≤ v) (h2 : v < T) (G : First r α c b s T g) (M : Mate r α c b s T g x)
    (Gv : Gives r α c b l v x Y) (hH : ¬ HeldUntil r α c b l x Y v T) :
    ∃ u, n₁ ≤ u ∧ u < v ∧ ReadsTwo r α c u g ∧ (∀ k, u < k → k < v → ¬ r.Looks k g) ∧ (plc r α c v g).2 = Y - 3 / 2 ∧
      ∀ q, Foll w.1.n (plc r α c v q).1 → Own b (plc r α c v q).1 → q ≠ x → (tgt r α c v q).2 < (plc r α c v q).2 := by
  have D := F.duo
  have hs := E₀.1
  have hs' := E.1
  obtain ⟨g₀, u, u1, u2, hL, u3, ⟨g1, g2⟩, g3, g4, g5, g6⟩ :=
    (F.held_or_last hs E h1 h2 (fun t f a1 => hR t f (by omega)) Gv).resolve_left hH
  obtain rfl : g₀ = g := by
    by_contra hne
    exact lt_asymm (g4 g (G.foll v (by omega) h2.le) (G.near v (by omega) h2.le).1 (Ne.symm hne))
      ((G.near v (by omega) h2.le).2 g₀ g1 g2 hne)
  rw [row_one G.one] at g5
  refine ⟨u, u1, u2, ?_, u3, g5, g6⟩
  by_contra hno
  obtain ⟨Ξ₀, R'⟩ := (two_or_own F hK (by omega) (by omega) hL).resolve_left hno
  have R := R'.reads
  refine hH ?_
  have lo := (far_below F hR E₀ u1 u2.le h2.le hL R (by rw [G.one, M.one]; norm_num) u3 (M.foll u (by omega) (by omega))
    (M.own u (by omega) (by omega)) M.ne).1
  have t2 := le_glide D (i := g₀) (show u + 1 ≤ v from u2) fun k a1 a2 => u3 k (by omega) a2
  rw [(D.look hL.2.1.1).2.1, g5] at t2
  have t3 : row Ξ₀ 1 - 1 / 4 ≤ Y - 3 / 2 :=
    (le_min (by linarith [(abs_le.1 R.own).1]) (by linarith [(abs_le.1 R.aim).1])).trans t2
  have hfar : (plc r α c v x).2 ≤ Y - 1 / 2 := by
    unfold row at t3
    rw [G.one] at lo
    push_cast at t3 lo
    linarith
  by_contra hH
  unfold HeldUntil at hH
  push Not at hH
  have sp := Nat.find_spec hH
  have mn := fun k => Nat.find_min (H := hH) (m := k)
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.find hH := ⟨_, rfl⟩
  rw [← hN] at sp mn
  obtain ⟨a1, a2, a3, a4⟩ := sp
  obtain ⟨j, Y', j1, j2, -, -, y2, y3, -⟩ := F.lets_go (by omega) a1 a2 Gv a3 a4
  have atS : ∀ k, v ≤ k → k < N → plc r α c k l = signalFor w.1.col (plc r α c v) b Y x := fun k k1 k2 => by
    by_contra hne
    exact mn k k2 ⟨k1, by omega, hne, fun q v1 v2 => a4 q v1 (by omega)⟩
  linarith [(falls F hR (show s ≤ v by omega) a2 Gv atS j j1 j2.le).1]

/-- **Two mates do not both fall from one height on signals.** -/
theorem two_signals (hR : AllRight r α c s T) (hK : (palette w.1.col).card ≤ 2) {n₁ n₂ va vb t : ℕ} {Y₁ Y₂ : ℝ}
    (E₀ : r.Epoch s n₁) (E : r.Epoch n₁ n₂) (h1 : n₂ ≤ va) (h2 : va < vb) (h3 : vb < t) (h4 : t ≤ T)
    (G : First r α c b s T g) (MA : Mate r α c b s T g A) (MB : Mate r α c b s T g B) (hAB : A ≠ B)
    (GA : Gives r α c b l va A Y₁) (GB : Gives r α c b l vb B Y₂)
    (nA : ∀ k, va < k → k < t → ¬ r.Looks k A) (nB : ∀ k, vb < k → k < t → ¬ r.Looks k B)
    (hA : (tgt r α c t A).2 < (plc r α c t A).2) (hB : (tgt r α c t B).2 < (plc r α c t B).2)
    (he : (plc r α c t A).2 = (plc r α c t B).2)
    (pA : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X A)
    (pB : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X B) : False := by
  have D := F.duo
  have hs := E₀.1
  have hs' := E.1
  obtain ⟨-, -, -, -, -, gA, lA⟩ := let_go F hR hK E₀ E h1 (by omega) G MA GA
    (not_held F (by omega) (by omega) h4 GA nA hA pA)
  obtain ⟨u, u1, u2, ⟨hL, Ξ, K⟩, u3, gB, lB⟩ := let_go F hR hK E₀ E (by omega) (by omega) G MB GB
    (not_held F (by omega) h3 h4 GB nB hB pB)
  have gband := stays_near F (show u ≤ vb by omega) hL.2.1.1 K fun j a1 a2 hM => u3 j a1 a2 hM.1
  rw [gB] at gband
  have gband := abs_le.1 gband
  push_cast at gband
  -- `A` waits on `Y₂` at the second signal
  obtain ⟨b1, b2, b3⟩ := fall_from D GB.look (le_refl vb) le_rfl h3.le h3 nB hB
  obtain ⟨a1, a2, a3⟩ := fall_from D GA.look (le_refl va) h2.le h3.le (by omega) nA hA
  obtain ⟨-, a4, -⟩ := fall_from D GA.look h2.le h3.le le_rfl (by omega) nA hA
  have lowB := GB.low
  have lowA := GA.low
  rw [row_one MB.one, b1] at lowB
  rw [row_one MA.one, a1] at lowA
  have hAY : (plc r α c vb A).2 = Y₂ := by
    rcases GB.reads.half A (MA.foll vb (by omega) (by omega)) (MA.own vb (by omega) (by omega)) hAB with h | h
    · exact h
    · rw [row_one MA.one] at h; linarith
  rcases lt_trichotomy u va with h | h | h
  · -- `B` rose between the two signals, on a last signal of its own
    have cl : |(plc r α c va B).1 - b| < |(plc r α c va A).1 - b| := by
      rcases lt_trichotomy |(plc r α c vb B).1 - b| |(plc r α c vb A).1 - b| with h' | h' | h'
      · rwa [abs_at F (show s ≤ vb by omega) (by omega) (show s ≤ va by omega) (by omega) (MB.foll vb (by omega) (by omega)),
          abs_at F (show s ≤ vb by omega) (by omega) (show s ≤ va by omega) (by omega) (MA.foll vb (by omega) (by omega))]
      · exact absurd (same_far (F.team (show s ≤ vb by omega) (by omega)) D.even (D.lead vb).1
          (MB.foll vb (by omega) (by omega)) (MA.foll vb (by omega) (by omega)) h').symm hAB
      · have := GB.reads.clear A (MA.foll vb (by omega) (by omega)) (MA.own vb (by omega) (by omega)) h'
        rw [row_one MA.one, hAY] at this; linarith
    have hBa := GA.reads.clear B (MB.foll va (by omega) (by omega)) (MB.own va (by omega) (by omega)) cl
    rw [row_one MB.one] at hBa
    have hBt := lB
    have hBl := lA B (MB.foll va (by omega) (by omega)) (MB.own va (by omega) (by omega)) hAB.symm
    have hex : ∃ k, va ≤ k ∧ k < vb ∧ LastSignal r α c k B := by
      by_contra hc
      push Not at hc
      have := (bound_on F (show s ≤ va by omega) h2.le (by omega) (MB.foll va (by omega) (by omega)) (M := Y₁ - 3 / 2)
        hBa.le (by linarith) fun k c1 c2 c3 => absurd c3 (hc k c1 c2)).1
      obtain ⟨-, b4, -⟩ := fall_from D GB.look le_rfl h3.le le_rfl h3 nB hB
      linarith
    obtain ⟨k, k1, k2, hLk⟩ := hex
    obtain ⟨Z, j, K'⟩ := look_at F (show s ≤ k by omega) (by omega) hLk
    have n1 := abs_le.1 (K'.mate (MA.foll k (by omega) (by omega)) hAB MA.one).1
    have n2 := abs_le.1 (K'.mate (G.foll k (by omega) (by omega)) MB.ne.symm G.one).1
    have n3 := abs_le.1 (stays_near F (show u ≤ k by omega) hL.2.1.1 K fun j a1 a2 hM => u3 j a1 (by omega) hM.1)
    push_cast at n3
    obtain ⟨-, a5, -⟩ := fall_from D GA.look k1 k2.le h3.le (by omega) nA hA
    linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, gband.1, gband.2]
  · exact MA.ne (looks_same (h ▸ GA.look) hL.2.1.1)
  · -- `A` stood lower already when `g` read the rank 2
    have ex := (K.mate (MA.foll u (by omega) (by omega)) MA.ne MA.one).2 rfl
    obtain ⟨-, a5, -⟩ := fall_from D GA.look h.le u2.le h3.le (by omega) nA hA
    linarith [gband.1]

/-- At a last signal the leader is at no signal point. -/
theorem no_point {u : ℕ} {x y : Fin w.1.n} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u y)
    (hx : Foll w.1.n (plc r α c u x).1) (ho : Own b (plc r α c u x).1) (X : ℝ) :
    plc r α c u l ≠ signalFor w.1.col (plc r α c u) b X x := fun h =>
  point_off (F.team h1 h2) (F.duo.lead u).1 hx ho (by rw [← h]; exact hL.2.2 b l (F.duo.lead u))

/-- What is pending for a mate with a lower target: its last *Look*, and what it obeyed. -/
theorem kinds (hR : AllRight r α c s T) {n₁ n₂ t : ℕ} {x : Fin w.1.n} (h0 : s ≤ n₁) (E : r.Epoch n₁ n₂) (h1 : n₂ ≤ t) (h2 : t ≤ T)
    (hx : Foll w.1.n (plc r α c t x).1) (ho : Own b (plc r α c t x).1) (hz : (tgt r α c t x).2 < (plc r α c t x).2) :
    ∃ v, n₁ ≤ v ∧ v < t ∧ (∀ k, v < k → k < t → ¬ r.Looks k x) ∧ (LastSignal r α c v x ∨ ∃ Y, Gives r α c b l v x Y) := by
  rcases rest_or (F.mono h0 le_rfl) E h1 x with h | ⟨v, v1, v2, hM, -, v4, -⟩ | ⟨v, v1, v2, hL, v4⟩
  · rw [h] at hz; exact absurd hz (lt_irrefl _)
  · exact ⟨v, v1, v2, v4, kind_of F hR (by omega) (by omega) (foll_at F (by omega) h2 (by omega) (by omega) hx)
      (by rw [abs_at F (show s ≤ t by omega) h2 (by omega) (by omega) hx]; exact ho) hM⟩
  · exact ⟨v, v1, v2, v4, .inl hL⟩

end field

/-! ## Two mates do not fall together -/

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- Place and target at `M` or above: the follower stays there until a *Look* moves it. -/
theorem drift_ge {x : Fin w.1.n} {a j : ℕ} {M : ℝ} (h : a ≤ j) (hn : ∀ k, a ≤ k → k < j → ¬ Moves r α c k x)
    (h1 : M ≤ (plc r α c a x).2) (h2 : M ≤ (tgt r α c a x).2) : M ≤ (plc r α c j x).2 := by
  obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := drift F.duo h hn
  rw [i1]
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]

/-- **A held signal, after the leader has gone**: the follower is on its row, until a *Look* moves it. -/
theorem held_row {x : Fin w.1.n} {v j : ℕ} {Y : ℝ} (h1 : s ≤ v) (h2 : v < j) (h3 : j ≤ T) (Gv : Gives r α c b l v x Y)
    (hH : HeldUntil r α c b l x Y v T) (hn : ∀ k, v < k → k < j → ¬ Moves r α c k x)
    (hpt : ∀ X, plc r α c j l ≠ signalFor w.1.col (plc r α c j) b X x) : (plc r α c j x).2 = rowOf w.1.col Y x := by
  have D := F.duo
  have hx := (D.look Gv.look).2.1
  have hlow := Gv.low
  have hle := Gv.le
  have low : ∀ i, v + 1 ≤ i → i ≤ j → rowOf w.1.col Y x ≤ (plc r α c i x).2 := fun i i1 i2 =>
    drift_ge F i1 (fun k a1 a2 => hn k (by omega) (by omega)) (by rw [hx]; exact hlow.trans hle) hlow
  rcases hH j h2.le h3 with h | ⟨u, u1, u2, -, u4⟩
  · exact absurd (by rw [(F.team h1 (h2.le.trans h3)).same_signal (F.team (h1.trans h2.le) h3) Gv.foll]; exact h) (hpt Y)
  obtain ⟨i, i1, i2, i3⟩ : ∃ i, v + 1 ≤ i ∧ i ≤ j ∧ (plc r α c i x).2 = rowOf w.1.col Y x := by
    rcases u1.eq_or_lt with rfl | u1
    · exact ⟨v + 1, le_rfl, h2, by rw [hx]; exact u4⟩
    · exact ⟨u, u1, u2.le, u4⟩
  refine le_antisymm ?_ (low j h2 le_rfl)
  rcases one_way D (g := x) i1 i2 fun k a1 a2 => hn k (by omega) a2 with ⟨h, -⟩ | ⟨h, -⟩
  · have z1 : (plc r α c (v + 1) x).2 = rowOf w.1.col Y x := le_antisymm (h.trans i3.le) (low _ le_rfl h2)
    obtain ⟨⟨β, -, -, i4⟩, -⟩ := drift D (show v + 1 ≤ j from h2) fun k a1 a2 => hn k (by omega) a2
    have z2 : (tgt r α c (v + 1) x).2 = rowOf w.1.col Y x := le_antisymm (hle.trans (by rw [← hx]; exact z1.le)) hlow
    rw [i4, z1, z2]; linarith
  · exact h.trans i3.le

omit F in
/-- The first last signal after `a`, if there is one up to `j`. -/
theorem first_last {a j : ℕ} {q : Fin w.1.n} (h : a < j) (hL : LastSignal r α c j q) :
    ∃ k q, a < k ∧ k ≤ j ∧ LastSignal r α c k q ∧ ∀ i, a < i → i < k → ∀ q', ¬ LastSignal r α c i q' := by
  have hex : ∃ k, a < k ∧ ∃ q, LastSignal r α c k q := ⟨j, h, q, hL⟩
  obtain ⟨h1, q', h2⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, q', h1, Nat.find_min' hex ⟨h, q, hL⟩, h2, fun i i1 i2 q'' hq => Nat.find_min hex i2 ⟨i1, q'', hq⟩⟩

variable (hR : AllRight r α c s T) (hK : (palette w.1.col).card ≤ 2)

include hR hK

/-- When `g` reads the rank 2 at the time `j` while `A` falls on a signal, then `B` does not get `3/4` lower without a new target. -/
theorem both_high {n₁ n₂ n₃ va j k t : ℕ} {Y : ℝ} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (h1 : n₃ ≤ va)
    (h2 : va < j) (h3 : j ≤ k) (h4 : k ≤ t) (h5 : t ≤ T) (G : First r α c b s T g) (MA : Mate r α c b s T g A)
    (MB : Mate r α c b s T g B) (hAB : A ≠ B) (GA : Gives r α c b l va A Y) (nA : ∀ k, va < k → k < t → ¬ r.Looks k A)
    (hA : (tgt r α c t A).2 < (plc r α c t A).2) (h6 : ReadsTwo r α c j g) (nB : ∀ i, j ≤ i → i < k → ¬ Moves r α c i B)
    (hB : (plc r α c k B).2 ≤ (plc r α c j B).2 - 3 / 4) : False := by
  have D := F.duo
  have := E₀.1
  have := E₁.1
  have := E₂.1
  obtain ⟨hL, Ξ, K⟩ := h6
  have eA := (K.mate (MA.foll j (by omega) (by omega)) MA.ne MA.one).2 rfl
  have eB := (K.mate (MB.foll j (by omega) (by omega)) MB.ne MB.one).2 rfl
  obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := drift D h3 nB
  have low : (tgt r α c j B).2 < (plc r α c j B).2 := by
    by_contra hc
    nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 hc))]
  obtain ⟨v, v1, v2, v3, hv⟩ := kinds F hR (show s ≤ n₂ by omega) E₂ (by omega) (by omega)
    (MB.foll j (by omega) (by omega)) (MB.own j (by omega) (by omega)) low
  rcases hv with hv | ⟨Yb, GB⟩
  · obtain ⟨Z, i, K'⟩ := look_at F (by omega) (by omega) hv
    have m1 := abs_le.1 (stays_near F v2.le hv.2.1.1 K' fun q a1 a2 hM => v3 q a1 a2 hM.1)
    have m2 := abs_le.1 (stays_near F (show v ≤ k by omega) hv.2.1.1 K' fun q a1 a2 hM => by
      rcases Nat.lt_or_ge q j with h | h
      · exact v3 q a1 h hM.1
      · exact nB q h a2 hM)
    linarith [m1.1, m1.2, m2.1, m2.2]
  · obtain ⟨a1, -, a3⟩ := fall_from D GA.look h2.le le_rfl (show j ≤ t by omega) (by omega) nA hA
    have hA' : (tgt r α c j A).2 < (plc r α c j A).2 := by
      rw [(fall_on D (show va + 1 ≤ j from h2) le_rfl (show j ≤ t by omega) (fun q a1 a2 => nA q (by omega) a2) hA).1]
      exact a3
    have pA := no_point F (show s ≤ j by omega) (by omega) hL (MA.foll j (by omega) (by omega)) (MA.own j (by omega) (by omega))
    have pB := no_point F (show s ≤ j by omega) (by omega) hL (MB.foll j (by omega) (by omega)) (MB.own j (by omega) (by omega))
    have nA' : ∀ q, va < q → q < j → ¬ r.Looks q A := fun q a1 a2 => nA q a1 (by omega)
    rcases lt_trichotomy va v with h | h | h
    · exact two_signals F hR hK E₀ E₁ (by omega) h v2 (by omega) G MA MB hAB GA GB nA' v3 hA' low (by rw [eA, eB]) pA pB
    · exact hAB (looks_same (h ▸ GA.look) GB.look)
    · exact two_signals F hR hK E₀ E₁ v1 h h2 (by omega) G MB MA hAB.symm GB GA v3 nA' low hA' (by rw [eA, eB]) pB pA

/-- **While `A` falls on a signal that was let go, another mate `B` does not read the rank 2**, if `A` is still high. -/
theorem no_two_below {n₁ n₂ n₃ va t : ℕ} {Y : ℝ} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (h1 : n₃ ≤ va)
    (h5 : t ≤ T) (G : First r α c b s T g) (MA : Mate r α c b s T g A)
    (MB : Mate r α c b s T g B) (hAB : A ≠ B) (GA : Gives r α c b l va A Y) (nA : ∀ k, va < k → k < t → ¬ r.Looks k A)
    (hA : (tgt r α c t A).2 < (plc r α c t A).2) (hH : ¬ HeldUntil r α c b l A Y va T) :
    ∀ vb, va < vb → vb < t → ReadsTwo r α c vb B → Y - 3 / 4 ≤ (plc r α c vb A).2 → False := by
  intro vb
  induction vb using Nat.strong_induction_on with
  | _ vb ih =>
  intro h2 h3 h4 h6
  have D := F.duo
  have := E₀.1
  have := E₁.1
  have := E₂.1
  obtain ⟨-, -, -, -, -, gA, lA⟩ := let_go F hR hK E₀ E₁ (by omega) (by omega) G MA GA hH
  have lg := lA g (G.foll va (by omega) (by omega)) (G.near va (by omega) (by omega)).1 MA.ne.symm
  obtain ⟨hLb, Z, K⟩ := h4
  have eA := (K.mate (MA.foll vb (by omega) (by omega)) hAB MA.one).2 rfl
  have eg := (K.mate (G.foll vb (by omega) (by omega)) MB.ne.symm G.one).2 rfl
  have oB := (abs_le.1 K.takes.own).2
  push_cast at oB
  have fA : ∀ i, va ≤ i → i ≤ vb → (plc r α c vb A).2 ≤ (plc r α c i A).2 := fun i i1 i2 =>
    (fall_from D GA.look i1 i2 h3.le (by omega) nA hA).2.1
  -- a last signal at which `g` is low and `A` is high is a reading of the rank 2 by `g`
  have only : ∀ {j q M}, va < j → j ≤ vb → LastSignal r α c j q → (plc r α c j g).2 ≤ M - 3 / 2 → M - 3 / 4 ≤ (plc r α c vb A).2 →
      q = g ∧ ReadsTwo r α c j g := by
    intro j q M j1 j2 hq hg hM
    have a1 := fA j j1.le j2
    have hqA : A ≠ q := fun e' => nA j j1 (by omega) (e' ▸ hq.2.1.1)
    obtain ⟨Z', k, K'⟩ := look_at F (show s ≤ j by omega) (by omega) hq
    have m1 := abs_le.1 (K'.mate (MA.foll j (by omega) (by omega)) hqA MA.one).1
    by_cases hqg : q = g
    · refine ⟨hqg, ?_⟩
      subst hqg
      refine (look_two F hK (by omega) (by omega) hq).resolve_right fun ⟨Z₁, K₁⟩ => ?_
      have m2 := abs_le.1 (K₁.mate (MA.foll j (by omega) (by omega)) hqA MA.one).1
      have m3 := abs_le.1 K₁.takes.own
      push_cast at m3
      linarith [m2.1, m2.2, m3.1, m3.2]
    · exfalso
      have m2 := abs_le.1 (K'.mate (G.foll j (by omega) (by omega)) (Ne.symm hqg) G.one).1
      linarith [m1.1, m1.2, m2.1, m2.2]
  by_cases hex : ∃ i, va ≤ i ∧ i < vb ∧ Moves r α c i B
  swap
  · -- `B` got no target since the signal for `A`
    push Not at hex
    obtain ⟨j, q, j1, j2, hq, j4⟩ := first_last h2 hLb
    have hg := (bound_on F (show s ≤ va by omega) j1.le (by omega) (G.foll va (by omega) (by omega)) (M := Y - 3 / 2) gA.le
      (by linarith) fun k a1 a2 hk => by
        rcases a1.eq_or_lt with rfl | a1
        · exact absurd (looks_same GA.look hk.2.1.1) MA.ne
        · exact absurd hk (j4 k a1 a2 g)).1
    obtain ⟨-, h7⟩ := only j1 j2 hq hg h6
    obtain ⟨-, Ξ, K₁⟩ := id h7
    have e1 := (K₁.mate (MA.foll j (by omega) (by omega)) MA.ne MA.one).2 rfl
    have e2 := (K₁.mate (MB.foll j (by omega) (by omega)) MB.ne MB.one).2 rfl
    have a1 := fA j j1.le j2
    exact both_high F hR hK E₀ E₁ E₂ h1 j1 j2 h3.le h5 G MA MB hAB GA nA hA h7 (fun i i1 i2 => hex i (by omega) i2) (by linarith)
  -- the last *Look* that moved `B` before
  obtain ⟨σ, s1, s2, hM, s4⟩ := last_such hex
  have s1 : va < σ := lt_of_le_of_ne s1 fun h => hAB (looks_same GA.look (h ▸ hM.1))
  have a0 := fA σ s1.le s2.le
  rcases kind_of F hR (by omega) (by omega) (MB.foll σ (by omega) (by omega)) (MB.own σ (by omega) (by omega)) hM with hL | ⟨Yb, GB⟩
  · rcases two_or_own F hK (by omega) (by omega) hL with h | ⟨Ξ, R⟩
    · exact ih σ s2 s1 (by omega) h (h6.trans a0)
    · obtain ⟨Ξ', k', R', hk'⟩ := levels_at F (show s ≤ vb by omega) (by omega) hLb
      have := no_greater F E₀ (show n₁ ≤ σ by omega) s2 (by omega) hL R MB.one.symm s4 R'
      have hk1 := R'.reads.k1
      rw [MB.one] at this
      obtain rfl : k' = 1 := by omega
      exact not_both MB.one ⟨hLb, Z, K⟩ R'
  -- it was a signal
  have gb := GB.reads.clear g (G.foll σ (by omega) (by omega)) (G.near σ (by omega) (by omega)).1
    (closer G MB (by omega) (by omega))
  rw [row_one G.one] at gb
  have hBx := (D.look GB.look).2.1
  have hBl := GB.low
  rw [row_one MB.one] at hBl
  have hB1 : Yb - 3 / 2 ≤ (plc r α c vb B).2 := drift_ge F (show σ + 1 ≤ vb from s2) (fun k a1 a2 => s4 k (by omega) a2)
    (by rw [hBx]; exact hBl.trans GB.le) hBl
  obtain ⟨j, q, j1, j2, hq, j4⟩ := first_last s2 hLb
  have noL : ∀ k, σ ≤ k → k < j → ¬ LastSignal r α c k g := fun k a1 a2 hk => by
    rcases a1.eq_or_lt with rfl | a1
    · exact MB.ne (looks_same GB.look hk.2.1.1)
    · exact j4 k a1 a2 g hk
  have a1 := fA j (by omega) j2
  by_cases hHb : HeldUntil r α c b l B Yb σ T
  · have hup := F.up E₀ (show n₁ ≤ σ by omega) (by omega) (G.foll σ (by omega) (by omega))
    have hg := (bound_on F (show s ≤ σ by omega) j1.le (by omega) (G.foll σ (by omega) (by omega)) (M := Yb - 1) (by linarith)
      (by linarith) fun k a1 a2 hk => absurd hk (noL k a1 a2)).1
    rcases j2.eq_or_lt with rfl | j2
    · linarith
    · have rB := held_row F (show s ≤ σ by omega) j1 (by omega) GB hHb (fun k a1 a2 => s4 k a1 (by omega))
        (no_point F (by omega) (by omega) hq (MB.foll j (by omega) (by omega)) (MB.own j (by omega) (by omega)))
      rw [row_one MB.one] at rB
      obtain ⟨Z', k, K'⟩ := look_at F (show s ≤ j by omega) (by omega) hq
      have m1 := abs_le.1 (K'.mate (MA.foll j (by omega) (by omega)) (fun e' => nA j (by omega) (by omega) (e' ▸ hq.2.1.1)) MA.one).1
      have m2 := abs_le.1 (K'.mate (MB.foll j (by omega) (by omega)) (fun e' => s4 j j1 j2 (e' ▸ hq.2.1)) MB.one).1
      linarith [m1.1, m1.2, m2.1, m2.2]
  · obtain ⟨-, -, -, -, -, -, lB⟩ := let_go F hR hK E₀ E₁ (by omega) (by omega) G MB GB hHb
    have lg' := lB g (G.foll σ (by omega) (by omega)) (G.near σ (by omega) (by omega)).1 MB.ne.symm
    have hg := (bound_on F (show s ≤ σ by omega) j1.le (by omega) (G.foll σ (by omega) (by omega)) (M := Yb - 3 / 2) gb.le
      (by linarith) fun k a1 a2 hk => absurd hk (noL k a1 a2)).1
    obtain ⟨-, h7⟩ := only (by omega) j2 hq hg (by linarith)
    obtain ⟨-, Ξ, K₁⟩ := id h7
    have e1 := (K₁.mate (MA.foll j (by omega) (by omega)) MA.ne MA.one).2 rfl
    have e2 := (K₁.mate (MB.foll j (by omega) (by omega)) MB.ne MB.one).2 rfl
    exact both_high F hR hK E₀ E₁ E₂ h1 (by omega) j2 h3.le h5 G MA MB hAB GA nA hA h7 (fun i i1 i2 => s4 i (by omega) i2) (by linarith)

/-- `no_pair`, with the order of the two last *Looks*. -/
theorem no_pair_lt {n₁ n₂ n₃ va vb t : ℕ} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (h1 : n₃ ≤ va)
    (h2 : va < vb) (h3 : vb < t) (h5 : t ≤ T) (G : First r α c b s T g) (MA : Mate r α c b s T g A)
    (MB : Mate r α c b s T g B) (hAB : A ≠ B)
    (nA : ∀ k, va < k → k < t → ¬ r.Looks k A) (nB : ∀ k, vb < k → k < t → ¬ r.Looks k B)
    (KA : LastSignal r α c va A ∨ ∃ Y, Gives r α c b l va A Y) (KB : LastSignal r α c vb B ∨ ∃ Y, Gives r α c b l vb B Y)
    (he : (plc r α c t A).2 = (plc r α c t B).2)
    (hA : (tgt r α c t A).2 ≤ (plc r α c t A).2 - 1 / 4) (hB : (tgt r α c t B).2 ≤ (plc r α c t B).2 - 1 / 4)
    (pA : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X A)
    (pB : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X B) : False := by
  have D := F.duo
  have := E₀.1
  have := E₁.1
  have := E₂.1
  have hA' : (tgt r α c t A).2 < (plc r α c t A).2 := by linarith
  have hB' : (tgt r α c t B).2 < (plc r α c t B).2 := by linarith
  have lA : r.Looks va A := KA.elim (fun h => h.2.1.1) fun ⟨_, h⟩ => h.look
  have lB : r.Looks vb B := KB.elim (fun h => h.2.1.1) fun ⟨_, h⟩ => h.look
  obtain ⟨a1, a2, a3⟩ := fall_from D lA h2.le h3.le le_rfl (by omega) nA hA'
  obtain ⟨c1, c2, c3⟩ := fall_from D lB le_rfl h3.le le_rfl h3 nB hB'
  rcases KB with KB | ⟨Y₂, GB⟩
  · -- the later one obeyed a last signal
    rcases look_two F hK (by omega) (by omega) KB with h | ⟨Z, K⟩
    · obtain ⟨-, Z, K⟩ := id h
      have eA := (K.mate (MA.foll vb (by omega) (by omega)) hAB MA.one).2 rfl
      have oB := (abs_le.1 K.takes.own).2
      push_cast at oB
      rcases KA with KA | ⟨Y₁, GA⟩
      · obtain ⟨Z', k, K'⟩ := look_at F (by omega) (by omega) KA
        have m1 := abs_le.1 (stays_near F h2.le lA K' fun q a1 a2 hM => nA q a1 (by omega) hM.1)
        have m2 := abs_le.1 (stays_near F (show va ≤ t by omega) lA K' fun q a1 a2 hM => nA q a1 a2 hM.1)
        linarith [m1.1, m1.2, m2.1, m2.2]
      · have hl := GA.low
        rw [row_one MA.one, a1] at hl
        exact no_two_below F hR hK E₀ E₁ E₂ h1 h5 G MA MB hAB GA nA hA'
          (not_held F (by omega) (by omega) h5 GA nA hA' pA) vb h2 h3 h (by linarith)
    · have hb := (D.lead vb).1
      have o1 := K.fall g b hb (G.foll vb (by omega) (by omega)) MB.ne.symm (G.near vb (by omega) (by omega)).1
        (MB.own vb (by omega) (by omega)) G.one (closer G MB (by omega) (by omega))
      have o2 := K.above A b hb (MA.foll vb (by omega) (by omega)) hAB (MA.own vb (by omega) (by omega))
        (MB.own vb (by omega) (by omega)) MA.one
      rw [c1] at o1
      rcases o1 with o1 | o1
      · linarith [o2 (by linarith)]
      · linarith
  · rcases KA with KA | ⟨Y₁, GA⟩
    swap
    · exact two_signals F hR hK E₀ E₁ (by omega) h2 h3 h5 G MA MB hAB GA GB nA nB hA' hB' he pA pB
    obtain ⟨u, u1, u2, ⟨hL, Ξ, K⟩, u3, gB, -⟩ := let_go F hR hK E₀ E₁ (by omega) (by omega) G MB GB
      (not_held F (by omega) h3 h5 GB nB hB' pB)
    have hl := GB.low
    rw [row_one MB.one, c1] at hl
    have hAY : (plc r α c vb A).2 = Y₂ := by
      rcases GB.reads.half A (MA.foll vb (by omega) (by omega)) (MA.own vb (by omega) (by omega)) hAB with h | h
      · exact h
      · rw [row_one MA.one] at h; linarith
    have gband := abs_le.1 (stays_near F u2.le hL.2.1.1 K fun j a1 a2 hM => u3 j a1 a2 hM.1)
    push_cast at gband
    rw [gB] at gband
    rcases lt_trichotomy u va with h | h | h
    · obtain ⟨Z', k, K'⟩ := look_at F (by omega) (by omega) KA
      have m1 := abs_le.1 K'.takes.own
      have m2 := abs_le.1 (K'.mate (G.foll va (by omega) (by omega)) MA.ne.symm G.one).1
      have m3 := abs_le.1 (stays_near F h.le hL.2.1.1 K fun j a1 a2 hM => u3 j a1 (by omega) hM.1)
      push_cast at m3
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast K'.takes.k1
      obtain ⟨-, a5, -⟩ := fall_from D lA le_rfl h2.le h3.le (by omega) nA hA'
      linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, gband.1, gband.2]
    · exact MA.ne (looks_same (h ▸ lA) hL.2.1.1)
    · have ex := (K.mate (MA.foll u (by omega) (by omega)) MA.ne MA.one).2 rfl
      obtain ⟨-, a5, -⟩ := fall_from D lA h.le u2.le h3.le (by omega) nA hA'
      linarith [gband.1, gband.2]

/-- **Two mates on one height do not both have a target `1/4` lower or more**, four epochs after the start, if the leader of the half
is at the signal point of neither of them. -/
theorem no_pair {n₁ n₂ n₃ n₄ t : ℕ} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (E₃ : r.Epoch n₃ n₄)
    (h1 : n₄ ≤ t) (h5 : t ≤ T) (G : First r α c b s T g) (MA : Mate r α c b s T g A) (MB : Mate r α c b s T g B) (hAB : A ≠ B)
    (he : (plc r α c t A).2 = (plc r α c t B).2)
    (hA : (tgt r α c t A).2 ≤ (plc r α c t A).2 - 1 / 4) (hB : (tgt r α c t B).2 ≤ (plc r α c t B).2 - 1 / 4)
    (pA : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X A)
    (pB : ∀ X, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b X B) : False := by
  have := E₀.1
  have := E₁.1
  have := E₂.1
  have := E₃.1
  obtain ⟨va, a1, a2, a3, a4⟩ := kinds F hR (show s ≤ n₃ by omega) E₃ h1 h5 (MA.foll t (by omega) h5) (MA.own t (by omega) h5)
    (by linarith)
  obtain ⟨vb, c1, c2, c3, c4⟩ := kinds F hR (show s ≤ n₃ by omega) E₃ h1 h5 (MB.foll t (by omega) h5) (MB.own t (by omega) h5)
    (by linarith)
  rcases lt_trichotomy va vb with h | h | h
  · exact no_pair_lt F hR hK E₀ E₁ E₂ a1 h c2 h5 G MA MB hAB a3 c3 a4 c4 he hA hB pA pB
  · subst h
    exact hAB (looks_same (a4.elim (fun h => h.2.1.1) fun ⟨_, h⟩ => h.look) (c4.elim (fun h => h.2.1.1) fun ⟨_, h⟩ => h.look))
  · exact no_pair_lt F hR hK E₀ E₁ E₂ c1 h a2 h5 G MB MA hAB.symm c3 a3 c4 a4 he.symm hB hA pB pA

end field

/-! ## After a signal the closest follower does not read the rank 2 -/

section field

variable (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) (hK : (palette w.1.col).card ≤ 2)

include F

/-- The closest follower after its signal: on its row, once the leader is not at its signal point any more. -/
theorem signal_row {t j : ℕ} {X : ℝ} (h1 : s ≤ t) (h2 : t < j) (h3 : j ≤ T) (G : First r α c b s T g) (Gv : Gives r α c b l t g X)
    (hn : ∀ k, t < k → k < j → ¬ Moves r α c k g)
    (hpt : ∀ Y, plc r α c j l ≠ signalFor w.1.col (plc r α c j) b Y g) : (plc r α c j g).2 = X - 3 / 2 := by
  have H := F.closest_held h1 Gv fun q hq ho => by
    by_cases h : q = g
    · rw [h]
    · exact ((G.near t h1 (by omega)).2 q hq ho h).le
  rw [← row_one G.one]
  exact held_row F h1 h2 h3 Gv H hn hpt

omit F in
/-- The leader is at the signal point at the time of the signal. -/
theorem at_point {x : Fin w.1.n} {t : ℕ} {X : ℝ} (Gv : Gives r α c b l t x X) :
    plc r α c t l = signalFor w.1.col (plc r α c t) b X x := Gv.stay t le_rfl fun k a1 a2 => absurd a2 (by omega)

include hR

/-- **Between the signal for `g` and the reading of the rank 2 there is no last signal** of any follower. -/
theorem no_last_between {n₁ t u : ℕ} {X : ℝ} (E₀ : r.Epoch s n₁) (h1 : n₁ ≤ t) (h2 : t < u) (h3 : u < T) (G : First r α c b s T g)
    (M : Mate r α c b s T g f) (Gv : Gives r α c b l t g X) (hn : ∀ k, t < k → k < u → ¬ Moves r α c k g)
    (hu : ReadsTwo r α c u g) : ∀ j q, t ≤ j → j < u → ¬ LastSignal r α c j q := by
  intro j q j1 j2 hq
  have D := F.duo
  have := E₀.1
  have at0 : ∀ q, ¬ LastSignal r α c t q := fun q hq =>
    no_point F (by omega) (by omega) hq (G.foll t (by omega) (by omega)) (G.near t (by omega) (by omega)).1 X (at_point Gv)
  rcases j1.eq_or_lt with rfl | j1
  · exact at0 q hq
  have on : ∀ {i q}, t < i → i ≤ u → LastSignal r α c i q → (plc r α c i g).2 = X - 3 / 2 := fun {i q} i1 i2 hi =>
    signal_row F (by omega) i1 (by omega) G Gv (fun k a1 a2 => hn k a1 (by omega))
      (no_point F (by omega) (by omega) hi (G.foll i (by omega) (by omega)) (G.near i (by omega) (by omega)).1)
  obtain ⟨hLu, Ξ, K⟩ := hu
  have gu := on h2 le_rfl hLu
  have fu := (K.mate (M.foll u (by omega) (by omega)) M.ne M.one).2 rfl
  have o1 := abs_le.1 K.takes.own
  push_cast at o1
  rw [gu] at o1
  have lev : ∀ i q, t < i → i < u → LastSignal r α c i q →
      (plc r α c i f).2 ≤ X - 1 ∧ (q = f → (tgt r α c (i + 1) f).2 ≤ X - 1) := by
    intro i q i1 i2 hi
    obtain ⟨Z, k, K'⟩ := look_at F (show s ≤ i by omega) (by omega) hi
    have hqg : g ≠ q := fun e' => hn i i1 i2 (e' ▸ hi.2.1)
    have m1 := abs_le.1 (K'.mate (G.foll i (by omega) (by omega)) hqg G.one).1
    rw [on i1 i2.le hi] at m1
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast K'.takes.k1
    have m2 := abs_le.1 K'.takes.own
    have m3 := abs_le.1 K'.takes.aim
    by_cases hqf : q = f
    · subst hqf
      exact ⟨by linarith [m1.1, m2.2], fun _ => by linarith [m1.1, m3.2]⟩
    · have m4 := abs_le.1 (K'.mate (M.foll i (by omega) (by omega)) (Ne.symm hqf) M.one).1
      exact ⟨by linarith [m1.1, m4.2], fun h => absurd h hqf⟩
  obtain ⟨τ, q', t1, t2, hτ, t4⟩ := first_last j1 hq
  have none : ∀ k, t ≤ k → k < τ → ∀ q, ¬ LastSignal r α c k q := fun k a1 a2 q hk => by
    rcases a1.eq_or_lt with rfl | a1
    · exact at0 q hk
    · exact t4 k a1 a2 q hk
  have pτ := (lev τ q' t1 (by omega) hτ).1
  have zτ : (tgt r α c τ f).2 ≤ X - 1 := by
    rcases Gv.reads.half f (M.foll t (by omega) (by omega)) (M.own t (by omega) (by omega)) M.ne with h | h
    · have inv : ∀ i, t ≤ i → i ≤ τ → (tgt r α c i f).2 ≤ (plc r α c i f).2 ∨ X ≤ (plc r α c i f).2 ∧ X ≤ (tgt r α c i f).2 := by
        intro i i1
        induction i, i1 using Nat.le_induction with
        | base => exact fun _ => (le_total _ _).imp id fun h' => ⟨h.ge, h.ge.trans h'⟩
        | succ i i1 ih =>
          intro i2
          by_cases hl : r.Looks i f
          · left
            rw [(D.look hl).2.1]
            rcases look_of F hR (by omega) (by omega) hl (M.foll i (by omega) (by omega)) (M.own i (by omega) (by omega))
              with h' | h' | ⟨Y, h'⟩
            · exact h'.le
            · exact absurd h' (none i i1 (by omega) f)
            · exact h'.le
          · obtain ⟨a1, β, b0, b1, a2⟩ := glide D (i := f) (Nat.le_succ i) fun k k1 k2 => by
              obtain rfl : k = i := by omega
              exact hl
            rw [a1, a2]
            rcases ih (by omega) with h' | ⟨h', h''⟩
            · left; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h')]
            · right
              exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h''), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h')], h''⟩
      rcases inv τ t1.le le_rfl with h' | ⟨h', -⟩
      · exact h'.trans pτ
      · linarith
    · rw [row_one M.one] at h
      have hup := F.up E₀ h1 (by omega) (M.foll t (by omega) (by omega))
      exact (bound_on F (show s ≤ t by omega) t1.le (by omega) (M.foll t (by omega) (by omega)) (M := X - 1) (by linarith)
        (by linarith) fun k a1 a2 hk => absurd hk (none k a1 a2 f)).2
  have := (bound_on F (show s ≤ τ by omega) (show τ ≤ u by omega) (by omega) (M.foll τ (by omega) (by omega)) pτ zτ
    fun k a1 a2 hk => (lev k f (by omega) a2 hk).2 rfl).1
  linarith [o1.1, o1.2]

/-- Another follower that is not on its row at the reading got no target since the signal for `g`, if its signals are held. -/
theorem still {t u : ℕ} {X : ℝ} {y : Fin w.1.n} (h1 : s ≤ t) (h2 : t < u) (h3 : u < T) (G : First r α c b s T g)
    (Gv : Gives r α c b l t g X) (hn : ∀ k, t < k → k < u → ¬ Moves r α c k g) (hLu : LastSignal r α c u g)
    (nl : ∀ j q, t ≤ j → j < u → ¬ LastSignal r α c j q) (hy : Foll w.1.n (plc r α c t y).1) (ho : Own b (plc r α c t y).1)
    (hne : y ≠ g) (hrow : (plc r α c u y).2 ≠ rowOf w.1.col X y)
    (hH : ∀ v Y, t < v → v < u → Gives r α c b l v y Y → HeldUntil r α c b l y Y v T) :
    ∀ k, t ≤ k → k < u → ¬ Moves r α c k y := by
  have hf : ∀ {i}, s ≤ i → i ≤ T → Foll w.1.n (plc r α c i y).1 := fun i1 i2 => foll_at F h1 (by omega) i1 i2 hy
  have hw : ∀ {i}, s ≤ i → i ≤ T → Own b (plc r α c i y).1 := fun i1 i2 => by rw [abs_at F h1 (by omega) i1 i2 hy]; exact ho
  by_contra hcon
  push Not at hcon
  obtain ⟨v, v1, v2, hM, v4⟩ := last_such hcon
  obtain ⟨Y, GY⟩ := (kind_of F hR (by omega) (by omega) (hf (by omega) (by omega)) (hw (by omega) (by omega)) hM).resolve_left
    (nl v y v1 v2)
  have off : ∀ Z, plc r α c v l ≠ signalFor w.1.col (plc r α c v) b Z g := fun Z h =>
    hne (one_point F (by omega) (by omega) (hf (by omega) (by omega)) (hw (by omega) (by omega)) (G.foll v (by omega) (by omega))
      (G.near v (by omega) (by omega)).1 (at_point GY) h)
  rcases v1.eq_or_lt with rfl | v1
  · exact off X (at_point Gv)
  have g1 := signal_row F h1 v1 (by omega) G Gv (fun k a1 a2 => hn k a1 (by omega)) off
  have g2 := GY.reads.clear g (G.foll v (by omega) (by omega)) (G.near v (by omega) (by omega)).1
    ((G.near v (by omega) (by omega)).2 y (hf (by omega) (by omega)) (hw (by omega) (by omega)) hne)
  rw [row_one G.one] at g2
  obtain rfl : Y = X := by linarith
  exact hrow (held_row F (by omega) v2 h3.le GY (hH v Y v1 v2 GY) v4
    (no_point F (by omega) h3.le hLu (hf (by omega) (by omega)) (hw (by omega) (by omega))))

include hK

/-- **Every other follower of rank 1 was on the level** when `g` got its signal, with a target `1/4` lower or more. -/
theorem mate_high {n₁ n₂ t u : ℕ} {X : ℝ} {x : Fin w.1.n} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (h1 : n₂ ≤ t) (h2 : t < u) (h3 : u < T)
    (G : First r α c b s T g) (M : Mate r α c b s T g x) (Gv : Gives r α c b l t g X) (hn : ∀ k, t < k → k < u → ¬ Moves r α c k g)
    (hu : ReadsTwo r α c u g) : (plc r α c t x).2 = X ∧ (tgt r α c t x).2 ≤ X - 1 / 4 := by
  have D := F.duo
  have := E₀.1
  have := E₁.1
  have nl := no_last_between F hR E₀ (by omega) h2 h3 G M Gv hn hu
  obtain ⟨hLu, Ξ, K⟩ := hu
  have gu := signal_row F (by omega) h2 h3.le G Gv hn
    (no_point F (by omega) h3.le hLu (G.foll u (by omega) (by omega)) (G.near u (by omega) (by omega)).1)
  have xu := (K.mate (M.foll u (by omega) (by omega)) M.ne M.one).2 rfl
  have o1 := abs_le.1 K.takes.own
  push_cast at o1
  rw [gu] at o1
  have nx := still F hR (by omega) h2 h3 G Gv hn hLu nl (M.foll t (by omega) (by omega)) (M.own t (by omega) (by omega)) M.ne
    (by rw [row_one M.one]; intro h; linarith [o1.1, o1.2]) fun v Y v1 v2 GY => by
      by_contra hH
      obtain ⟨i, -, i2, hi, i4, -⟩ := let_go F hR hK E₀ E₁ (by omega) (by omega) G M GY hH
      rcases Nat.lt_or_ge i t with h | h
      · exact i4 t h v1 Gv.look
      · exact nl i g h (by omega) hi.1
  have ht : (plc r α c t x).2 = X := by
    rcases Gv.reads.half x (M.foll t (by omega) (by omega)) (M.own t (by omega) (by omega)) M.ne with h | h
    · exact h
    · exfalso
      rw [row_one M.one] at h
      have hup := F.up E₀ (show n₁ ≤ t by omega) (by omega) (M.foll t (by omega) (by omega))
      have := (bound_on F (show s ≤ t by omega) h2.le h3.le (M.foll t (by omega) (by omega)) (M := X - 1) (by linarith)
        (by linarith) fun k a1 a2 hk => absurd hk (nl k x a1 a2)).1
      linarith [o1.1, o1.2]
  refine ⟨ht, ?_⟩
  obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := drift D h2.le nx
  rw [ht] at i1
  have hlow : (tgt r α c t x).2 < X := by
    by_contra hc
    nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 hc)), o1.1, o1.2]
  nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hlow.le), o1.1, o1.2]

/-- **There is no follower of rank 2 in the half** if `g` reads the rank 2 after a signal. -/
theorem no_second {n₁ n₂ n₃ t u : ℕ} {X : ℝ} {y : Fin w.1.n} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (h1 : n₃ ≤ t)
    (h2 : t < u) (h3 : u < T) (G : First r α c b s T g) (M : Mate r α c b s T g f) (Gv : Gives r α c b l t g X)
    (hn : ∀ k, t < k → k < u → ¬ Moves r α c k g) (hu : ReadsTwo r α c u g) (hy : Foll w.1.n (plc r α c t y).1)
    (ho : Own b (plc r α c t y).1) (hne : y ≠ g) (h : SevenOwnRank.rank w y = 2) : False := by
  have D := F.duo
  have := E₀.1
  have := E₁.1
  have := E₂.1
  have hf : ∀ {i}, s ≤ i → i ≤ T → Foll w.1.n (plc r α c i y).1 := fun i1 i2 => foll_at F (show s ≤ t by omega) (by omega) i1 i2 hy
  have hw : ∀ {i}, s ≤ i → i ≤ T → Own b (plc r α c i y).1 := fun i1 i2 => by
    rw [abs_at F (show s ≤ t by omega) (by omega) i1 i2 hy]; exact ho
  have hr : ∀ Y, rowOf w.1.col Y y = Y - 5 / 2 := fun Y => by
    have h := h
    unfold rowOf row; unfold SevenOwnRank.rank at h; rw [h]; norm_num
  have nl := no_last_between F hR E₀ (by omega) h2 h3 G M Gv hn hu
  obtain ⟨hLu, Ξ, K⟩ := hu
  have gu := signal_row F (by omega) h2 h3.le G Gv hn
    (no_point F (by omega) h3.le hLu (G.foll u (by omega) (by omega)) (G.near u (by omega) (by omega)).1)
  have o1 := abs_le.1 K.takes.own
  push_cast at o1
  rw [gu] at o1
  have lo := K.low y b (D.lead u).1 (hf (by omega) h3.le) hne (hw (by omega) h3.le) (G.near u (by omega) h3.le).1 h
    ((G.near u (by omega) h3.le).2 y (hf (by omega) h3.le) (hw (by omega) h3.le) hne)
  push_cast at lo
  have hi := (abs_le.1 (K.takes.near y (hf (by omega) h3.le) hne)).2
  rw [show below w.1.col y = 5 / 2 by have h := h; unfold below; unfold SevenOwnRank.rank at h; rw [h]; norm_num] at hi
  have held : ∀ v Y, n₂ ≤ v → v < T → Gives r α c b l v y Y → HeldUntil r α c b l y Y v T := fun v Y v1 v2 GY =>
    held_of_ranks F hR E₀ E₁ v1 v2 GY fun q _ _ => by have := rank_pos q; omega
  have ny := still F hR (by omega) h2 h3 G Gv hn hLu nl hy ho hne (by rw [hr]; intro h; linarith [o1.1, o1.2])
    fun v Y v1 v2 GY => held v Y (by omega) (by omega) GY
  rcases Gv.reads.half y hy ho hne with ht | ht
  swap
  · rw [hr] at ht
    have hup := F.up E₀ (show n₁ ≤ t by omega) (by omega) hy
    have := (bound_on F (show s ≤ t by omega) h2.le h3.le hy (M := X - 2) (by linarith)
      (by linarith) fun k a1 a2 hk => absurd hk (nl k y a1 a2)).1
    linarith [o1.1, o1.2]
  obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := drift D h2.le ny
  rw [ht] at i1
  have hlow : (tgt r α c t y).2 < (plc r α c t y).2 := by
    by_contra hc
    rw [ht] at hc
    nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 hc)), o1.1, o1.2]
  obtain ⟨v, v1, v2, v3, hv⟩ := kinds F hR (show s ≤ n₂ by omega) E₂ h1 (by omega) hy ho hlow
  rcases hv with hv | ⟨Y, GY⟩
  · obtain ⟨Z, k, K'⟩ := look_at F (by omega) (by omega) hv
    have m1 := abs_le.1 (stays_near F v2.le hv.2.1.1 K' fun q a1 a2 hM => v3 q a1 a2 hM.1)
    have m2 := abs_le.1 (stays_near F (show v ≤ u by omega) hv.2.1.1 K' fun q a1 a2 hM => by
      rcases Nat.lt_or_ge q t with h | h
      · exact v3 q a1 h hM.1
      · exact ny q h a2 hM)
    linarith [m1.1, m1.2, m2.1, m2.2, o1.1, o1.2]
  · have e1 := held_row F (by omega) v2 (by omega) GY (held v Y v1 (by omega) GY) (fun k a1 a2 hM => v3 k a1 a2 hM.1) fun Z h =>
      hne (one_point F (by omega) (by omega) hy ho (G.foll t (by omega) (by omega)) (G.near t (by omega) (by omega)).1 h (at_point Gv))
    have e2 := (fall_from D GY.look v2.le le_rfl le_rfl v2 v3 hlow).1
    have := GY.low
    rw [e2] at this
    linarith

/-- **After a right signal the closest follower does not read the rank 2** (two colours, `g` and another follower `f` of the half have
rank 1): four epochs after the start of the stretch, if no *Look* moves `g` in between.  This is the case (1) of the task. -/
theorem signal_then {n₁ n₂ n₃ n₄ t u : ℕ} {X : ℝ} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (E₃ : r.Epoch n₃ n₄)
    (h1 : n₄ ≤ t) (h2 : t < u) (h3 : u < T) (G : First r α c b s T g) (M : Mate r α c b s T g f) (Gv : Gives r α c b l t g X)
    (hn : ∀ k, t < k → k < u → ¬ Moves r α c k g) : ¬ ReadsTwo r α c u g := by
  intro hu
  have := E₀.1
  have := E₁.1
  have := E₂.1
  have := E₃.1
  obtain ⟨y, hy, y1, y2⟩ : ∃ y ∈ halfOf (plc r α c t) b, y ≠ g ∧ y ≠ f := by
    by_contra hcon
    push Not at hcon
    have h3 := SevenLateSignals.half_three (F.team (show s ≤ t by omega) (by omega)) F.duo.even F.n8 (F.duo.lead t).1
    have hs : halfOf (plc r α c t) b ⊆ {g, f} := fun q hq => by
      by_cases h : q = g
      · simp [h]
      · simp [hcon q hq h]
    have := (Finset.card_le_card hs).trans Finset.card_le_two
    omega
  obtain ⟨hy, ho⟩ := mem_half.1 hy
  have r1 := rank_pos y
  have r2 : SevenOwnRank.rank w y ≤ (palette w.1.col).card := rk_le _ _
  rcases (show SevenOwnRank.rank w y = 1 ∨ SevenOwnRank.rank w y = 2 by omega) with h | h
  · have My : Mate r α c b s T g y := mate_of F (by omega) (by omega) hy ho y1 h
    obtain ⟨a1, a2⟩ := mate_high F hR hK E₀ E₁ (by omega) h2 h3 G M Gv hn hu
    obtain ⟨c1, c2⟩ := mate_high F hR hK E₀ E₁ (by omega) h2 h3 G My Gv hn hu
    have off : ∀ {x}, Mate r α c b s T g x → ∀ Z, plc r α c t l ≠ signalFor w.1.col (plc r α c t) b Z x := fun {x} Mx Z h =>
      Mx.ne (one_point F (by omega) (by omega) (Mx.foll t (by omega) (by omega)) (Mx.own t (by omega) (by omega))
        (G.foll t (by omega) (by omega)) (G.near t (by omega) (by omega)).1 h (at_point Gv))
    exact no_pair F hR hK E₀ E₁ E₂ E₃ h1 (by omega) G M My y2.symm (by rw [a1, c1]) (by rw [a1]; exact a2) (by rw [c1]; exact c2)
      (off M) (off My)
  · exact no_second F hR hK E₀ E₁ E₂ (by omega) h2 h3 G M Gv hn hu hy ho y1 h

/-- **Once another *Look* has moved `g`, it does not read the rank 2 any more**: four epochs after the start of the stretch, after a
right signal or a last signal read with the own rank, `g` never obeys a last signal with the rank 2.  This is the case (2). -/
theorem never_again {n₁ n₂ n₃ n₄ v : ℕ} (E₀ : r.Epoch s n₁) (E₁ : r.Epoch n₁ n₂) (E₂ : r.Epoch n₂ n₃) (E₃ : r.Epoch n₃ n₄)
    (h1 : n₄ ≤ v) (G : First r α c b s T g) (M : Mate r α c b s T g f) (hM : Moves r α c v g) (hv : ¬ ReadsTwo r α c v g) :
    ∀ u, v < u → u < T → ¬ ReadsTwo r α c u g := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro h2 h3 hu
  have := E₀.1
  have := E₁.1
  have := E₂.1
  have := E₃.1
  obtain ⟨j, j1, j2, hj, j4⟩ := last_such (P := fun k => Moves r α c k g) ⟨v, le_rfl, h2, hM⟩
  have hj2 : ¬ ReadsTwo r α c j g := by
    rcases j1.eq_or_lt with rfl | j1
    · exact hv
    · exact ih j j2 j1 (by omega)
  rcases kind_of F hR (by omega) (by omega) (G.foll j (by omega) (by omega)) (G.near j (by omega) (by omega)).1 hj with hL | ⟨X, Gv⟩
  · obtain ⟨Ξ, R⟩ := (two_or_own F hK (by omega) (by omega) hL).resolve_left hj2
    obtain ⟨Ξ', k', R', -⟩ := levels_at F (show s ≤ u by omega) h3.le hu.1
    have := no_greater F E₀ (show n₁ ≤ j by omega) j2 h3 hL R G.one.symm j4 R'
    have hk1 := R'.reads.k1
    rw [G.one] at this
    obtain rfl : k' = 1 := by omega
    exact not_both G.one hu R'
  · exact signal_then F hR hK E₀ E₁ E₂ E₃ (by omega) j2 h3 G M Gv j4 hu

end field

/-! ## Late in a stretch, for two colours -/

/-- `field_of` with the leader `l` of the base `b` named. -/
theorem field_at (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) {u : ℕ} (h1 : s ≤ u) (h3 : u ≤ T)
    (hl : Leads (plc r α c u) b l) : ∃ e b' l', Field r α c e b b' l l' s T := by
  obtain ⟨e, β, β', p, p', F⟩ := field_of hδ hr hn ho h2 hF hS hI
  have h := F.team h1 h3
  have hb := hl.1
  have c1 := (F.duo.lead u).1
  have c2 := (F.duo.lead' u).1
  have hne := F.duo.ne
  rw [base_even ho] at hb c1 c2
  have : b = β ∨ b = β' := by
    rcases hb with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> simp_all
  rcases this with rfl | rfl
  · obtain rfl := h.lead_one (F.duo.lead u) hl
    exact ⟨e, β', p', F⟩
  · obtain rfl := h.lead_one (F.duo.lead' u) hl
    exact ⟨e, β, p, F.symm⟩

/-- **Late in a stretch a follower that another *Look* has moved does not read the rank 2**: from `LateRight`, for two colours.  The
closest follower `g` of a half and another follower `f` of this half have rank 1. -/
theorem lateNear_woken (hR : LateRight) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ v u g b l, m ≤ v → v < u → u < T → Leads (plc r α c u) b l → Foll w.1.n (plc r α c u g).1 → Nearest r α c b u g →
      SevenOwnRank.rank w g = 1 → ∀ f, f ≠ g → Foll w.1.n (plc r α c u f).1 → Own b (plc r α c u f).1 → SevenOwnRank.rank w f = 1 →
      Moves r α c v g → ¬ ReadsTwo r α c v g → ¬ ReadsTwo r α c u g := by
  obtain ⟨C, hR⟩ := hR
  refine ⟨C + 4, fun δ hδ w hn ho hc h2 r hr α c hF s m T hE hmT hyp v u g b l a1 a2 a3 hl hg hN g1 f hfg hf hfo f1 hM hv => ?_⟩
  obtain ⟨n₀, E, E'⟩ := epochs_add C hE
  obtain ⟨n₁, D₁, E', -⟩ := Sys.split_epoch E'
  obtain ⟨n₂, D₂, E', -⟩ := Sys.split_epoch E'
  obtain ⟨n₃, D₃, E', -⟩ := Sys.split_epoch E'
  obtain ⟨n₄, D₄, E', -⟩ := Sys.split_epoch E'
  have := epochs_le E
  have := epochs_le E'
  have := D₁.1
  have := D₂.1
  have := D₃.1
  have := D₄.1
  obtain ⟨e, b', l', F⟩ := field_at hδ hr hn ho hc hF hyp.1 hyp.2 (show s ≤ u by omega) a3.le hl
  have F := F.mono (show s ≤ n₀ by omega) (le_refl T)
  exact never_again F (hR δ hδ w hn ho hc r hr α c hF s n₀ T E (by omega) hyp) h2 D₁ D₂ D₃ D₄ (by omega)
    (first_of F (by omega) a3.le hg hN g1) (mate_of F (by omega) a3.le hf hfo hfg f1) hM hv u a2 a3

/-- **A late reading of the rank 2 is not the only kind of move so far**, even `n ≥ 8`, two colours: STATED here, PROVED in
`SevenWoken.lateWoken`.  From `C` epochs
on, if the closest follower `g` of a half and another follower `f` of this half have rank 1 and `g` obeys a last signal with the rank 2,
then a *Look* since the start of the stretch moved `g` that was not such a reading. -/
def LateWoken : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u g b l, m ≤ u → u < T → Leads (plc r α c u) b l → Nearest r α c b u g → SevenOwnRank.rank w g = 1 →
    ∀ f, f ≠ g → Foll w.1.n (plc r α c u f).1 → Own b (plc r α c u f).1 → SevenOwnRank.rank w f = 1 → ReadsTwo r α c u g →
    ∃ v, s ≤ v ∧ v < u ∧ Moves r α c v g ∧ ¬ ReadsTwo r α c v g

/-- **`LateNear` for two colours**: its statement with one more hypothesis, `(palette w.1.col).card ≤ 2`. -/
def LateNearTwo : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u g b l, m ≤ u → u < T → Leads (plc r α c u) b l → Nearest r α c b u g → LastSignal r α c u g →
    ∀ f, f ≠ g → Foll w.1.n (plc r α c u f).1 → Own b (plc r α c u f).1 →
      ReadsBelow r α c u g (SevenOwnRank.rank w g + SevenOwnRank.rank w f)

/-- `LateNear` for two colours, from `LateRight` and `LateWoken`. -/
theorem lateNearTwo_of (hR : LateRight) (hW : LateWoken) : LateNearTwo := by
  obtain ⟨C, h⟩ := lateNear_woken hR
  obtain ⟨C', hW⟩ := hW
  refine ⟨C + C', fun δ hδ w hn ho hc h2 r hr α c hF s m T hE hmT hyp u g b l a1 a2 hl hN hL f hfg hf hfo => ?_⟩
  obtain ⟨n₀, E, E'⟩ := epochs_add C hE
  have := epochs_le E
  have := epochs_le E'
  obtain ⟨e, b', l', F⟩ := field_at hδ hr hn ho hc hF hyp.1 hyp.2 (show s ≤ u by omega) a2.le hl
  have r1 := rank_pos g
  have r2 := rank_pos f
  by_cases h3 : 3 ≤ SevenOwnRank.rank w g + SevenOwnRank.rank w f
  · exact (below_card F (by omega) a2.le hL).mono (by omega)
  have g1 : SevenOwnRank.rank w g = 1 := by omega
  have f1 : SevenOwnRank.rank w f = 1 := by omega
  rcases two_or_own F h2 (by omega) a2.le hL with hu | ⟨Ξ, R⟩
  · exfalso
    obtain ⟨v, v1, v2, hM, hv⟩ := hW δ hδ w hn ho hc h2 r hr α c hF n₀ m T E' hmT
      ⟨fun p t t1 t2 => hyp.1 p t (by omega) t2, fun t t1 t2 => hyp.2 t (by omega) t2⟩ u g b l a1 a2 hl hN g1 f hfg hf hfo f1 hu
    exact h δ hδ w hn ho hc h2 r hr α c hF s n₀ T E (by omega) hyp v u g b l v1 v2 a2 hl hL.1 hN g1 f hfg hf hfo f1 hM hv hu
  · exact ⟨Ξ, 1, R.reads, by omega⟩

/-- **Two colours: every late signal is held**, from `LateRight` and `LateWoken`: `LateHeld` with one more hypothesis,
`(palette w.1.col).card ≤ 2`. -/
theorem lateHeldTwo_of (hR : LateRight) (hW : LateWoken) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  obtain ⟨C', hK⟩ := lateNearTwo_of hR hW
  obtain ⟨C, h⟩ := right_held hR
  refine ⟨C + C' + 2, fun δ hδ w hn ho hc hp r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨n₀, E₃, E₄⟩ := epochs_add (C + C') hE
  obtain ⟨n₁, D₁, E₄, -⟩ := Sys.split_epoch E₄
  obtain ⟨n₂, D₂, E₄, -⟩ := Sys.split_epoch E₄
  obtain ⟨p₁, P₁, P₁'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s n₀ by rwa [Nat.add_comm])
  have := epochs_le E₄
  have := epochs_le P₁
  have := epochs_le P₁'
  have d1 := D₁.1
  have d2 := D₂.1
  obtain ⟨p₂, P₂, P₂'⟩ := epochs_add C E₃
  obtain ⟨b, l, Ξ, hl, hfo, Gv, hH⟩ := h δ hδ w hn ho hc r hr α c hF s n₀ n₁ n₂ T (epochs_later P₂ (epochs_le P₂')) D₁ D₂ (by omega)
    hyp t f (by omega) a2 hf hM hoff
  refine ⟨b, l, Ξ, hl, hfo, Gv, hH fun g u u1 u2 hg hN hL => ?_⟩
  obtain ⟨e, b', l', F⟩ := field_at hδ hr hn ho hc hF hyp.1 hyp.2 (show s ≤ t by omega) a2.le hl
  have ht := F.team (show s ≤ t by omega) a2.le
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  exact hK δ hδ w hn ho hc hp r hr α c hF s p₁ T P₁ (by omega) hyp u g b l (by omega) (by omega) ((ht.same_lead hu).2 hl)
    (hN.at ht hu ((hu.same_foll ht).2 hL.1)) hL f hg.symm ((ht.same_foll hu).2 hf) (by rw [ht.same_abs hu hf]; exact hfo)

end runs

end SevenNearRanks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
