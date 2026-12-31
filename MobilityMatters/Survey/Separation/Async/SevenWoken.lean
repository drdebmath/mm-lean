module

public import MobilityMatters.Survey.Separation.Async.SevenNearRanks

@[expose] public section


/-!
# Seventh revision for `separation/async`, two colours: `LateWoken` holds.  Even `n ≥ 8`

Hub task 7313, which continues 7271 (`Async/SevenNearRanks.lean`, item 1 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateWoken` is proved, as it stands and without a hypothesis on signals**, with twelve epochs.  The case is: two colours, the closest
follower `g` of a half and another follower `f` of this half (a mate) have rank 1, and `g` obeys a last signal with the rank 2
(`ReadsTwo`).  Twelve epochs after the start of a stretch this needs an earlier *Look* that moved `g` and was not such a reading.
So `LateNear` and `LateHeld`, for two colours, now rest on `LateRight` alone, which is **open**.

| source | Lean | status |
|---|---|---|
| ours: `SevenNearRanks.LateWoken`, its text unchanged | `SevenWoken.lateWoken` | PROVED, no open hypothesis |
| ours, (1) of the task: `g` has rested for five epochs; then it does not read 2 (some follower has rank 2) | `SevenWoken.rest_two` | PROVED (CONDITIONAL: `Field`, `Kit`) |
| ours, (1) of the task: the same with three epochs (all followers have rank 1) | `SevenWoken.rest_one` | PROVED (CONDITIONAL: `Field`, `Kit`) |
| ours, (1) and (2) of the task: all moves of `g` were readings of 2; then after twelve epochs it does not read 2 | `SevenWoken.never_two`, `SevenWoken.never_one` | PROVED (CONDITIONAL: `Field`, `Kit`) |
| ours: `LateWoken` in one stretch | `SevenWoken.woken` | PROVED (CONDITIONAL: `Field`, two colours) |
| p. 188, LAST SIGNAL: who moves is the closest one of the colour it reads, to some base | `SevenWoken.called_of_last` | PROVED, one *Look* (CONDITIONAL: `n` even, no waiting view, no homecoming, all leaders on their base columns) |
| ours, (3) of the task: `LateNear` for two colours | `SevenWoken.lateNearTwo_of_right` | PROVED (CONDITIONAL: `LateRight`, open) |
| ours, (3) of the task: `LateHeld` for two colours | `SevenWoken.lateHeldTwo_of_right` | PROVED (CONDITIONAL: `LateRight`, open) |

The hypotheses are about the stretch from `s` to `T`:

* `SevenHeldSignals.Field`: even `n ≥ 8`, two colours or more, both leaders near their bases and not outside, no waiting state and no
  homecoming, every view of a leader a service or a final phase.  `SevenHeldSignals.field_of` proves it from `Seen` and `Inside`, which
  are hypotheses of `LateWoken` itself.
* `SevenNearRanks.First` and `Mate`: `g` is the closest follower of its half, `f` another one there, both of rank 1.
* `Kit`: two numbers for the heights, see below.  `woken` proves it in both cases, from `Field`, `First`, `Mate` and two colours.

## Why

Let `p` and `h` be the heights of `g` and of a mate.  Suppose that all moves of `g` since the start were readings of 2.

1. **At a reading** `h - p` is from `1` to `5/4` if some follower has rank 2 (`band_two`): above the row of rank 2 `g` would have to
   be the closest follower of this rank to the other base.  If all followers have rank 1 it is from `3/4` to `5/4` (`band_any`).  The
   leader is on its base column.
2. **When the leader looks** (`stuck`, `cap`): `h - p` is at most `1/2`, or it is `3/2`, or the leader is at the signal point of `g` or
   of the mate and does not leave it, so it is not back on its base column at the next reading.
3. **A last signal of the mate** sends it to `p + 1/2` at most (`last_low`), or to `p - 3/4` if all followers have rank 1 (`last_one`).
   Then `h` is too low at the next reading.  So the mate obeys none, neither between two readings in a row (`none_between`) nor while `g`
   rests (`none_rest`).  All other *Looks* only lower it (`sinks`).
4. **`g` rests** (`rest_two`).  The mate only sinks, so `h - p ≥ 1` at the last *Look* of the leader, so it is `3/2` there and at all
   *Looks* of the leader before.  The signal that lowers the mate later is read under the level the leader has read; so the leader is at
   the signal point of the mate, goes nowhere else, and is not on its base column at the reading.
5. **`g` moves** (`never_two`).  By 4 there is a reading in every five epochs, so the last *Look* of the leader lies between two readings
   in a row.  The mate only sinks between them and `p` stays in a band of width `1/4`, so `h - p` is from `3/4` to `5/4` at this *Look*:
   impossible by 2.
6. **All followers of rank 1** (`never_one`).  There is no view of a service, so `h - p ≤ 1/2` whenever the leader looks.  After a reading
   both leaders keep to their base columns (`keeps_base`), no signal is given, and the mate rests; this contradicts 1.

## What is left (a flat list)

1. `SevenLateSignals.LateRight`, for any number of colours: **open**, a hypothesis of `lateNearTwo_of_right` and `lateHeldTwo_of_right`.
2. Three colours or more: `LateNear` with `rank g + rank f` not more than the number of colours.  Nothing is proved here about this.
3. The number twelve is what the proof gives; it is not claimed to be the least one.

## Search: evidence, not used in the proof

Run before the proof: the program of task 7271 (exact arithmetic, integer vectors, no tolerance; an adversary that looks for stops), with
half of the walks started again from states just after a reading of 2 by `g`.  `(n, colours) = (8, 2), (10, 2)`, 11 CPU-minutes.  The
last move of `g` before the reading was: none since the start 1472 times, another reading of 2 33987 times, a right signal 4 times, an
own reading never.  **All were in the first epoch of a walk.**  30 of the readings were in walks that began in an **idle** start, the
time 0 of a run; the others come from planted old targets, not shown to be reachable, or from the states kept from both kinds.
Control: the program finds the homecoming of task 7160, for `n = 6` (182 times) and `n = 8` (163 times).
**Limits**: sampled, stops at special heights only; a walk that leaves the good views starts its count of epochs again.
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

namespace SevenWoken

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (way_rest)
open SevenSeenService
open SevenLateSignals (LateRight last_look gate_both obeyed_of)
open SevenLastThenSignal (last_such)
open SevenHeldSignals
open SevenHeldService (rest_or foll_at abs_at inner_of point_off look_view)
open SevenApartTwo (Takes drift rise_last)
open SevenOwnRank
open SevenNearRanks

/-! ## One *Look*: a follower that moves is the closest one of the colour it reads -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ : ℝ} {z : ℝ × ℝ}

/-- **A last signal of the follower `i`, read under `Ξ` with the rank `k`**: `SevenApartTwo.Takes`; and to some base no other
follower of rank `k` is closer than `i` (`call`); if the place or the new target of `i` is above the row of rank `k`, then this
base is not the own one of `i` (`up`). -/
structure Called (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  takes : Takes col x i z Ξ k
  call : ∃ b, Base n b ∧ ∀ g, Foll n (x g).1 → g ≠ i → rk (palette col) (col g) = k → |(x i).1 - b| ≤ |(x g).1 - b|
  up : Ξ - (k + 1 / 2) < (x i).2 ∨ Ξ - (k + 1 / 2) < z.2 → ∃ b, Base n b ∧ ¬ Own b (x i).1 ∧
    ∀ g, Foll n (x g).1 → g ≠ i → rk (palette col) (col g) = k → |(x i).1 - b| ≤ |(x g).1 - b|

/-- **Every last signal is read as `Called` says**, for some level and some rank. -/
theorem called_of_last (h : Team x col e) (hn : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, Called col x i z Ξ k := by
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
  have near : ∀ {b}, Closest n (insert (((x i).1, (0 : ℝ)), k) Q) (((x i).1, 0), k) b →
      ∀ g, Foll n (x g).1 → g ≠ i → rk (palette col) (col g) = rk (palette col) k → |(x i).1 - b| ≤ |(x g).1 - b| :=
    fun hC g hg hgi hrg => hC _ (mem hgi) hg (rk_inj (mem_palette col _) hk hrg)
  obtain ⟨θ, t1, t2, ht, hex, hcall⟩ : ∃ θ : ℝ, -(1 / 4) ≤ θ ∧ θ ≤ 1 / 4 ∧ t = ((x i).1, R + θ) ∧
      (∀ g, Foll n (x g).1 → g ≠ i → col g ≠ k → off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0) ∧
      (θ ≠ 0 → ∃ b, Base n b ∧ Closest n (insert (((x i).1, (0 : ℝ)), k) Q) (((x i).1, 0), k) b ∧ (0 < θ → ¬ Own b (x i).1)) := by
    have hRep := hRep
    unfold Reply at hRep
    rw [← hRd] at hRep
    rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨⟨⟨b₁, hN₁⟩, -⟩, ⟨hSt, ⟨⟨b, hN, hob⟩, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · exact ⟨-(1 / 4), le_rfl, by norm_num, by rw [ht]; rfl, fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne),
        fun _ => ⟨b, hN.1, hN.2.1, fun h => absurd h (by norm_num)⟩⟩
    · exact ⟨1 / 4, by norm_num, le_rfl, by rw [ht], fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne),
        fun _ => ⟨b₁, hN₁.1, hN₁.2.1, fun _ ho => hno ⟨b₁, hN₁, ho⟩⟩⟩
    · exact absurd ht stay
    · refine ⟨0, by norm_num, by norm_num, by rw [ht, add_zero], fun g hg hgi hne => ?_, fun h => absurd rfl h⟩
      by_contra hx
      refine hne (hR.1.2 _ (mem hgi) _ mi hg hi hx fun h0 => stay ?_)
      rw [oi] at h0
      rw [ht, show R = 0 by linarith]
  have ht2 : t.2 = R + θ := by rw [ht]
  refine ⟨Ξ + (x i).2, rk (palette col) k, ⟨rk_pos hk, rk_le _ _, fun g hg hgi => ?_, fun g hg hgi hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← og]; exact (hR.1.1.2.1 _ (mem hgi) hg).1
  · have := hex g hg hgi fun e' => hne (by rw [e'])
    rw [og] at this; linarith
  · rw [abs_le]; constructor <;> linarith [ho.1, ho.2]
  · rw [ez, ht2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
      mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
  · by_cases h0 : R = 0
    · obtain ⟨b, hb, hC, -⟩ := hcall fun h => stay (by rw [ht, h0, h, add_zero])
      exact ⟨b, hb, near hC⟩
    · obtain ⟨b, hb, hC, -⟩ := (hR.1.1.2.1 _ mi hi).2 (by rw [oi]; intro h; exact h0 (by linarith))
      exact ⟨b, hb, near hC⟩
  · intro hup
    by_cases h0 : R < 0
    · obtain ⟨b, hb, hC, h3⟩ := (hR.1.1.2.1 _ mi hi).2 (by rw [oi]; intro h; linarith)
      rcases h3 with h3 | h3
      · rw [oi] at h3; linarith [h3.1]
      · exact ⟨b, hb, h3.2, near hC⟩
    · have h0 := not_lt.1 h0
      have hθ : 0 < θ := by
        by_contra hc
        have hc := not_lt.1 hc
        rcases hup with hup | hup
        · linarith
        · rw [ez, ht2] at hup
          nlinarith [mul_nonneg b1' h0, mul_nonneg b0 (neg_nonneg.2 hc)]
      obtain ⟨b, hb, hC, h3⟩ := hcall hθ.ne'
      exact ⟨b, hb, h3 hθ, near hC⟩

/-- The closest follower of a half is not the closest one, among itself and any other follower `y`, to a base that is not its own. -/
theorem far_other (h : Team x col e) (hn : ¬ Odd n) {b b' : ℝ} (hb : Base n b) (hb' : Base n b') {g y : Fin n}
    (hg : Foll n (x g).1) (hy : Foll n (x y).1) (ho : Own b (x g).1) (ho' : ¬ Own b' (x g).1)
    (hN : Own b (x y).1 → |(x g).1 - b| < |(x y).1 - b|) : |(x y).1 - b'| < |(x g).1 - b'| := by
  by_cases h1 : Own b' (x y).1
  · exact SevenOwnRank.own_closer h hn hb' hy hg h1 ho'
  have hbb : b ≠ b' := fun e' => ho' (e' ▸ ho)
  have h2 : Own b (x y).1 := by
    by_contra h2
    exact hbb (not_own_one hb hb' h2 h1)
  have h3 := hN h2
  obtain ⟨g1, g2⟩ := SevenOwnRank.between h hn hg
  obtain ⟨y1, y2⟩ := SevenOwnRank.between h hn hy
  rcases (base_even hn).1 hb with rfl | rfl <;> rcases (base_even hn).1 hb' with rfl | rfl
  · exact absurd rfl hbb
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h3
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · exact absurd rfl hbb

/-- The signal point of any rank is off the base column. -/
theorem point_ne (h : Team x col e) {b Ξ : ℝ} {κ k : ℕ} (hb : Base n b) (hf : Foll n (x i).1) (ho : Own b (x i).1) (h1 : 1 ≤ k)
    (h2 : k ≤ κ) : (sig n κ b Ξ (x i).1 k).1 ≠ b := by
  obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form hb (h.onCol hf) ho hf h1 h2
  rw [hs Ξ]
  rcases hσ with rfl | rfl <;> intro h' <;> simp only at h' <;> linarith

end look

/-! ## Robots between two *Looks* -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' f g : Fin w.1.n} {s T : ℕ}

section way

variable (D : Duo r α c e b b' l l')

include D

/-- Without a *Look* a robot keeps its target and is on the way to it, in both coordinates. -/
theorem way {i : Fin w.1.n} {a j : ℕ} (h : a ≤ j) (hn : ∀ k, a ≤ k → k < j → ¬ r.Looks k i) :
    tgt r α c j i = tgt r α c a i ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c j i = partWay (plc r α c a i) (tgt r α c a i) β := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨rfl, 0, le_rfl, zero_le_one, by unfold partWay; simp⟩
  | succ j h ih =>
    obtain ⟨i1, β, b0, b1, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    obtain ⟨β', b0', b1', x1, x2⟩ := (D.one j i).resolve_right fun hx => hn j h (by omega) hx.1
    refine ⟨x2.trans i1, β + β' * (1 - β), by nlinarith, by nlinarith, ?_⟩
    rw [x1, i1, i2]
    unfold partWay
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- After its *Look* at `i` a robot is on the way from its place to its new target. -/
theorem way_from {q : Fin w.1.n} {i j : ℕ} (hl : r.Looks i q) (h : i < j) (hn : ∀ k, i < k → k < j → ¬ r.Looks k q) :
    tgt r α c j q = tgt r α c (i + 1) q ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c j q = partWay (plc r α c i q) (tgt r α c (i + 1) q) β := by
  have := way D (i := q) (show i + 1 ≤ j from h) fun k a1 a2 => hn k (by omega) a2
  rwa [(D.look hl).2.1] at this

/-- A follower that no *Look* moved during an epoch rests from then on, until a *Look* moves it. -/
theorem rests {q : Fin w.1.n} {a n₁ u : ℕ} (E : r.Epoch a n₁) (h1 : n₁ ≤ u) (F : Field r α c e b b' l l' a u)
    (hn : ∀ k, a ≤ k → k < u → ¬ Moves r α c k q) : ∀ i, n₁ ≤ i → i ≤ u → (plc r α c i q).2 = (plc r α c n₁ q).2 := by
  have := E.1
  intro i i1 i2
  have ht : tgt r α c n₁ q = plc r α c n₁ q := by
    rcases rest_or F E le_rfl q with h | ⟨v, v1, v2, hM, -⟩ | ⟨v, v1, v2, hL, -⟩
    · exact h
    · exact absurd hM (hn v v1 (by omega))
    · exact absurd hL.2.1 (hn v v1 (by omega))
  obtain ⟨⟨β, -, -, h⟩, -⟩ := drift D i1 fun k a1 a2 => hn k (by omega) (by omega)
  rw [h, ht]; ring

/-- Between two bounds after a *Look*: a follower stays between them until a *Look* moves it. -/
theorem holds {q : Fin w.1.n} {v i : ℕ} {A B : ℝ} (hl : r.Looks v q) (h : v ≤ i) (hn : ∀ k, v < k → k < i → ¬ Moves r α c k q)
    (h1 : A ≤ (plc r α c v q).2 ∧ (plc r α c v q).2 ≤ B) (h2 : A ≤ (tgt r α c (v + 1) q).2 ∧ (tgt r α c (v + 1) q).2 ≤ B) :
    A ≤ (plc r α c i q).2 ∧ (plc r α c i q).2 ≤ B := by
  rcases h.eq_or_lt with rfl | h
  · exact h1
  obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := drift D (show v + 1 ≤ i from h) fun k a1 a2 => hn k (by omega) a2
  rw [(D.look hl).2.1] at i1
  have b1' := sub_nonneg.2 b1
  rw [i1]
  constructor
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 h2.1), mul_nonneg b1' (sub_nonneg.2 h1.1)]
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 h2.2), mul_nonneg b1' (sub_nonneg.2 h1.2)]

end way

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-! ## What the leader sees -/

/-- **A view of the leader `l`**, for its followers of rank 1. -/
theorem sees {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) :
    (∃ Ξ, (∀ q, Foll w.1.n (plc r α c t q).1 → Own b (plc r α c t q).1 → SevenOwnRank.rank w q = 1 →
        (plc r α c t q).2 = Ξ ∨ (plc r α c t q).2 = Ξ - 3 / 2 ∨ (Ξ - 3 / 2 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ Ξ ∧
          plc r α c t l = signalFor w.1.col (plc r α c t) b Ξ q)) ∧
      ∃ q q', Foll w.1.n (plc r α c t q).1 ∧ Foll w.1.n (plc r α c t q').1 ∧ w.1.col q ≠ w.1.col q') ∨
    ∃ Ξ, ∀ q, Foll w.1.n (plc r α c t q).1 → SevenOwnRank.rank w q = 1 → |(plc r α c t q).2 - (Ξ - 3 / 2)| ≤ 1 / 4 := by
  have h := F.team h1 h2.le
  rcases F.view t h1 h2 b l (F.duo.lead t) hl with ⟨a, Ξ, hI⟩ | ⟨a, -, Ξ, hI⟩
  · obtain ⟨S, -⟩ := serve_of h (F.duo.lead t) hI
    refine .inl ⟨Ξ, fun q hq ho h1 => ?_, S.two⟩
    rcases (S.foll q hq).2 with ⟨-, h9 | h9⟩ | ⟨h3, -, h4, β, p, hp, ho', e3, -⟩
    · exact .inl h9
    · rw [row_one h1] at h9; exact .inr (.inl h9)
    · obtain rfl := own_unique (F.duo.lead t).1 hp.1 (h.onCol hq) ho ho'
      obtain rfl := h.lead_one (F.duo.lead t) hp
      rw [row_one h1] at h3
      exact .inr (.inr ⟨h3, h4, e3⟩)
  · refine .inr ⟨Ξ, fun q hq h1' => ?_⟩
    have := SevenSeenInside.final_near hI (inner_of F h1 h2.le hq) fun e' => h.not_foll (F.duo.lead t) (e' ▸ hq)
    unfold SevenSeenInside.lev at this
    unfold SevenOwnRank.rank at h1'
    rw [h1'] at this
    rw [abs_le] at this ⊢
    push_cast at this
    constructor <;> linarith [this.1, this.2]

/-- **When the leader leaves the signal point of `q`** although `q` is not on its row, then it sees `q` on a lower level, and all
others of the half on this level or on their rows. -/
theorem leaves {t : ℕ} {q : Fin w.1.n} {X : ℝ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) (hq : Foll w.1.n (plc r α c t q).1)
    (ho : Own b (plc r α c t q).1) (hp : plc r α c t l = signalFor w.1.col (plc r α c t) b X q)
    (lo : X - below w.1.col q < (plc r α c t q).2) (hne : tgt r α c (t + 1) l ≠ signalFor w.1.col (plc r α c t) b X q) :
    ∃ Y, Y < X ∧ (plc r α c t q).2 = Y ∧ ∀ q', Foll w.1.n (plc r α c t q').1 → Own b (plc r α c t q').1 →
      (plc r α c t q').2 = Y ∨ (plc r α c t q').2 = Y - below w.1.col q' := by
  have h := F.team h1 h2.le
  have := F.n8
  have hb := (F.duo.lead t).1
  rcases look_view F h1 h2 hl with ⟨Y, -, V⟩ | ⟨h3, -⟩
  · obtain ⟨y1, -, y3, -, y5⟩ := leave_point (geo_of h F.duo.even (by omega) hb) (mem_half.2 ⟨hq, ho⟩) (X := X)
      (sigA_ne h hb hq ho) V (on_iff.2 (by rw [onWay_one]; exact hp))
      (fun h' => hne (by have := on_iff.1 h'; rwa [onWay_one] at this)) lo.le lo.ne'
    exact ⟨Y, y1, y3, fun q' a1 a2 => y5 q' (mem_half.2 ⟨a1, a2⟩)⟩
  · exact absurd (by rw [← hp]; linarith) (point_off (Ξ := X) (col := w.1.col) h hb hq ho)

/-- **The leader does not get back to its base column** after its last *Look* `t`, if then the mate `f` is more than `1/2` and less
than `3/2` above `g`. -/
theorem stuck {t j : ℕ} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f) (h1 : s ≤ t) (h2 : t < j) (h3 : j ≤ T)
    (hl : r.Looks t l) (hn : ∀ k, t < k → k < j → ¬ r.Looks k l) (hj : (plc r α c j l).1 = b)
    (lo : (plc r α c t g).2 + 1 / 2 < (plc r α c t f).2) (hi : (plc r α c t f).2 < (plc r α c t g).2 + 3 / 2) : False := by
  have h := F.team h1 (show t ≤ T by omega)
  have hb := (F.duo.lead t).1
  have g1 := G.foll t h1 (by omega)
  have g2 := (G.near t h1 (by omega)).1
  have f1 := M.foll t h1 (by omega)
  have f2 := M.own t h1 (by omega)
  -- the leader is at a signal point and stays there
  have key : ∀ {q X}, Foll w.1.n (plc r α c t q).1 → Own b (plc r α c t q).1 → SevenOwnRank.rank w q = 1 →
      plc r α c t l = signalFor w.1.col (plc r α c t) b X q → X - 3 / 2 < (plc r α c t q).2 → False := by
    intro q X q1 q2 q3 hp q4
    have ht : tgt r α c (t + 1) l = signalFor w.1.col (plc r α c t) b X q := by
      by_contra hne
      obtain ⟨Y, -, -, y⟩ := leaves F h1 (by omega) hl q1 q2 hp (by rw [below_one q3]; exact q4) hne
      have y1 := y g g1 g2
      have y2 := y f f1 f2
      rw [below_one G.one] at y1
      rw [below_one M.one] at y2
      rcases y1 with y1 | y1 <;> rcases y2 with y2 | y2 <;> linarith
    obtain ⟨-, β, -, -, e1⟩ := way_from F.duo hl h2 hn
    rw [ht, hp, way_rest] at e1
    exact point_off (Ξ := X) (col := w.1.col) h hb q1 q2 (by rw [← e1]; exact hj)
  rcases sees F h1 (by omega) hl with ⟨Ξ, hS, -⟩ | ⟨Ξ, hS⟩
  · have s1 := hS g g1 g2 G.one
    have s2 := hS f f1 f2 M.one
    rcases s1 with s1 | s1 | ⟨s1, s1', p1⟩
    · rcases s2 with s2 | s2 | ⟨s2, s2', p2⟩ <;> linarith
    · rcases s2 with s2 | s2 | ⟨s2, s2', p2⟩
      · linarith
      · linarith
      · exact key f1 f2 M.one p2 (by linarith)
    · rcases s1.eq_or_lt with s1 | s1
      · rcases s2 with s2 | s2 | ⟨s2, s2', p2⟩
        · linarith
        · linarith
        · exact key f1 f2 M.one p2 (by linarith)
      · exact key g1 g2 G.one p1 s1
  · have s1 := abs_le.1 (hS g g1 G.one)
    have s2 := abs_le.1 (hS f f1 M.one)
    linarith [s1.1, s1.2, s2.1, s2.2]

/-- At a *Look* of its leader a mate is at most `3/2` above `g`. -/
theorem cap {t : ℕ} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f) (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) :
    (plc r α c t f).2 ≤ (plc r α c t g).2 + 3 / 2 := by
  rcases sees F h1 h2 hl with ⟨Ξ, hS, -⟩ | ⟨Ξ, hS⟩
  · rcases hS g (G.foll t h1 h2.le) (G.near t h1 h2.le).1 G.one with s1 | s1 | ⟨s1, s1', -⟩ <;>
      rcases hS f (M.foll t h1 h2.le) (M.own t h1 h2.le) M.one with s2 | s2 | ⟨s2, s2', -⟩ <;> linarith
  · have s1 := abs_le.1 (hS g (G.foll t h1 h2.le) G.one)
    have s2 := abs_le.1 (hS f (M.foll t h1 h2.le) M.one)
    linarith [s1.1, s1.2, s2.1, s2.2]

/-! ## Readings of the rank 2, and last signals of a mate -/

/-- At a reading of the rank 2 the place and the new target of `g` are `3/4` to `5/4` below each mate. -/
theorem band_any {j : ℕ} (M : Mate r α c b s T g f) (h1 : s ≤ j) (h2 : j ≤ T) (h : ReadsTwo r α c j g) :
    ((plc r α c j f).2 - 5 / 4 ≤ (plc r α c j g).2 ∧ (plc r α c j g).2 ≤ (plc r α c j f).2 - 3 / 4) ∧
      (plc r α c j f).2 - 5 / 4 ≤ (tgt r α c (j + 1) g).2 ∧ (tgt r α c (j + 1) g).2 ≤ (plc r α c j f).2 - 3 / 4 := by
  have _ := F.n8
  obtain ⟨-, Ξ, K⟩ := h
  have e1 := (K.mate (M.foll j h1 h2) M.ne M.one).2 rfl
  have o1 := abs_le.1 K.takes.own
  have o2 := abs_le.1 K.takes.aim
  push_cast at o1 o2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [o1.1, o1.2, o2.1, o2.2]

/-- A last signal in a run, read as `Called`. -/
theorem called_at {u : ℕ} {q : Fin w.1.n} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u q) :
    ∃ Ξ k, Called w.1.col (plc r α c u) q (tgt r α c (u + 1) q) Ξ k := by
  obtain ⟨-, -, hT⟩ := F.duo.look hL.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  exact called_of_last (F.team h1 h2) F.duo.even q1 q2 hL.1 hT hL.2.1.2 hL.2.2

/-- **If some follower `y` has rank 2**, then at a reading of the rank 2 the place and the new target of `g` are `1` to `5/4` below
each mate: above the row of rank 2 it would be the closest one of this rank to the other base. -/
theorem band_two (hK : (palette w.1.col).card ≤ 2) {j : ℕ} {y : Fin w.1.n} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f)
    (h1 : s ≤ j) (h2 : j ≤ T) (hy : Foll w.1.n (plc r α c j y).1) (hy1 : SevenOwnRank.rank w y ≠ 1) (h : ReadsTwo r α c j g) :
    ((plc r α c j f).2 - 5 / 4 ≤ (plc r α c j g).2 ∧ (plc r α c j g).2 ≤ (plc r α c j f).2 - 1) ∧
      (plc r α c j f).2 - 5 / 4 ≤ (tgt r α c (j + 1) g).2 ∧ (tgt r α c (j + 1) g).2 ≤ (plc r α c j f).2 - 1 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := band_any F M h1 h2 h
  obtain ⟨Ξ, k, C⟩ := called_at F h1 h2 h.1
  have ht := F.team h1 h2
  have k1 := C.takes.k1
  have k2 := C.takes.k2.trans hK
  have o1 := abs_le.1 C.takes.own
  have n1 := C.takes.near f (M.foll j h1 h2) M.ne
  rw [below_one M.one] at n1
  have n1 := abs_le.1 n1
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · push_cast at o1
    linarith [o1.1, o1.2, n1.1, n1.2]
  have ex := C.takes.exact' f (M.foll j h1 h2) M.ne (by have := M.one; unfold SevenOwnRank.rank at this; rw [this]; norm_num)
  rw [below_one M.one] at ex
  have hyg : y ≠ g := fun e' => hy1 (e' ▸ G.one)
  have y2 : rk (palette w.1.col) (w.1.col y) = 2 := by
    have := rank_pos y
    have h3 : SevenOwnRank.rank w y ≤ (palette w.1.col).card := rk_le _ _
    show SevenOwnRank.rank w y = 2
    omega
  have hup : ¬ (Ξ - ((2 : ℕ) + 1 / 2) < (plc r α c j g).2 ∨ Ξ - ((2 : ℕ) + 1 / 2) < (tgt r α c (j + 1) g).2) := fun hup => by
    obtain ⟨β, hβ, ho, hC⟩ := C.up hup
    exact absurd (hC y hy hyg y2) (not_le.2 (far_other ht F.duo.even (F.duo.lead j).1 hβ (G.foll j h1 h2) hy (G.near j h1 h2).1 ho
      fun hoy => (G.near j h1 h2).2 y hy hoy hyg))
  push Not at hup
  push_cast at hup
  exact ⟨⟨a1, by linarith [hup.1]⟩, a3, by linarith [hup.2]⟩

/-- **A last signal of a mate** finds it at most `1/2` above `g`, and sends it no higher. -/
theorem last_low {v : ℕ} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f) (h1 : s ≤ v) (h2 : v ≤ T) (hL : LastSignal r α c v f) :
    (plc r α c v f).2 ≤ (plc r α c v g).2 + 1 / 2 ∧ (tgt r α c (v + 1) f).2 ≤ (plc r α c v g).2 + 1 / 2 := by
  obtain ⟨Ξ, k, K⟩ := look_at F h1 h2 hL
  have n1 := abs_le.1 (K.mate (G.foll v h1 h2) M.ne.symm G.one).1
  have o1 := abs_le.1 K.takes.own
  have o2 := abs_le.1 K.takes.aim
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast K.takes.k1
  constructor <;> linarith [n1.1, o1.2, o2.2]

/-- **If all followers have rank 1**, a last signal of a mate finds it at least `3/4` below `g`: with its own rank it would be the
closest follower to some base. -/
theorem last_one {v : ℕ} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f) (h1 : s ≤ v) (h2 : v ≤ T)
    (one : ∀ q, Foll w.1.n (plc r α c v q).1 → SevenOwnRank.rank w q = 1) (hL : LastSignal r α c v f) :
    (plc r α c v f).2 ≤ (plc r α c v g).2 + -(3 / 4) ∧ (tgt r α c (v + 1) f).2 ≤ (plc r α c v g).2 + -(3 / 4) := by
  obtain ⟨Ξ, k, C⟩ := called_at F h1 h2 hL
  have h := F.team h1 h2
  have g1 := G.foll v h1 h2
  have f1 := M.foll v h1 h2
  have g2 := (G.near v h1 h2).1
  have f2 := M.own v h1 h2
  have hb := (F.duo.lead v).1
  have hk : k ≠ 1 := by
    rintro rfl
    obtain ⟨β, hβ, hC⟩ := C.call
    by_cases hof : Own β (plc r α c v f).1
    · obtain rfl := own_unique hb hβ (h.onCol f1) f2 hof
      exact absurd (hC g g1 M.ne.symm (one g g1)) (not_le.2 (SevenNearRanks.closer G M h1 h2))
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (halfOf (plc r α c v) β).card by
        have := SevenLateSignals.half_three h F.duo.even F.n8 hβ; omega)
      obtain ⟨y1, y2⟩ := mem_half.1 hy
      exact absurd (hC y y1 (fun e' => hof (e' ▸ y2)) (one y y1)) (not_le.2 (SevenOwnRank.own_closer h F.duo.even hβ y1 f1 y2 hof))
  have k1 := C.takes.k1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have ex := C.takes.exact' g g1 M.ne.symm fun e' => hk (by rw [← e']; exact G.one)
  rw [below_one G.one] at ex
  have o1 := abs_le.1 C.takes.own
  have o2 := abs_le.1 C.takes.aim
  constructor <;> linarith [o1.2, o2.2]

/-- **A mate only sinks** as long as it obeys no last signal, if its target is not above its place at the start. -/
theorem sinks {a j : ℕ} (M : Mate r α c b s T g f) (h1 : s ≤ a) (h2 : a ≤ j) (h3 : j ≤ T)
    (h0 : (tgt r α c a f).2 ≤ (plc r α c a f).2) (hn : ∀ v, a ≤ v → v < j → ¬ LastSignal r α c v f) :
    (plc r α c j f).2 ≤ (plc r α c a f).2 :=
  (bound_on F h1 h2 h3 (M.foll a h1 (by omega)) le_rfl h0 fun k a1 a2 hk => absurd hk (hn k a1 a2)).1

/-- **A mate does not rise** if it obeyed no last signal during the last epoch. -/
theorem no_rise {a n₁ i : ℕ} (M : Mate r α c b s T g f) (E : r.Epoch a n₁) (h1 : s ≤ a) (h2 : n₁ ≤ i) (h3 : i ≤ T)
    (hn : ∀ v, a ≤ v → v < i → ¬ LastSignal r α c v f) : (tgt r α c i f).2 ≤ (plc r α c i f).2 := by
  have := E.1
  by_contra hc
  obtain ⟨v, v1, v2, hL, -⟩ := rise_last (F.mono h1 le_rfl) E h2 h3 (M.foll i (by omega) h3) (not_le.1 hc)
  exact hn v v1 v2 hL

omit F in
/-- The two numbers used: at a reading of 2 `g` is `q` to `5/4` below the mate, a last signal of the mate sends it to at most `k`
above `g`. -/
structure Kit (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) (g f : Fin w.1.n) (q k : ℝ) : Prop where
  band : ∀ j, s ≤ j → j ≤ T → ReadsTwo r α c j g →
    ((plc r α c j f).2 - 5 / 4 ≤ (plc r α c j g).2 ∧ (plc r α c j g).2 ≤ (plc r α c j f).2 - q) ∧
      (plc r α c j f).2 - 5 / 4 ≤ (tgt r α c (j + 1) g).2 ∧ (tgt r α c (j + 1) g).2 ≤ (plc r α c j f).2 - q
  last : ∀ v, s ≤ v → v ≤ T → LastSignal r α c v f →
    (plc r α c v f).2 ≤ (plc r α c v g).2 + k ∧ (tgt r α c (v + 1) f).2 ≤ (plc r α c v g).2 + k
  gap : k + 5 / 4 < 2 * q
  less : k < q

/-- After a last signal the mate stays low, as long as `g` is not above `P`. -/
theorem after_last {q k P : ℝ} {v j : ℕ} (K : Kit r α c s T g f q k) (M : Mate r α c b s T g f) (h1 : s ≤ v) (h2 : v < j)
    (h3 : j ≤ T) (hL : LastSignal r α c v f) (hP : ∀ i, v ≤ i → i ≤ j → (plc r α c i g).2 ≤ P) : (plc r α c j f).2 ≤ P + k := by
  obtain ⟨a1, a2⟩ := K.last v h1 (by omega) hL
  have p0 := hP v le_rfl h2.le
  refine (bound_on F (show s ≤ v + 1 by omega) h2 h3 (M.foll (v + 1) (by omega) (by omega)) (M := P + k) ?_ (by linarith)
    fun i i1 i2 hi => ?_).1
  · rw [(F.duo.look hL.2.1.1).2.1]; linarith
  · linarith [(K.last i (by omega) (by omega) hi).2, hP i (by omega) i2.le]

/-- **Between two readings of 2 in a row no mate obeys a last signal.** -/
theorem none_between {q k : ℝ} {j₁ v j₂ : ℕ} (K : Kit r α c s T g f q k) (M : Mate r α c b s T g f) (h1 : s ≤ j₁) (h2 : j₁ < v)
    (h3 : v < j₂) (h4 : j₂ ≤ T) (R₁ : ReadsTwo r α c j₁ g) (R₂ : ReadsTwo r α c j₂ g)
    (hn : ∀ i, j₁ < i → i < j₂ → ¬ Moves r α c i g) : ¬ LastSignal r α c v f := by
  intro hL
  obtain ⟨a1, a2⟩ := K.band j₁ h1 (by omega) R₁
  obtain ⟨c1, -⟩ := K.band j₂ (by omega) h4 R₂
  have hh := fun i (i1 : j₁ ≤ i) (i2 : i ≤ j₂) => holds F.duo R₁.1.2.1.1 i1 (fun k k1 k2 => hn k k1 (by omega)) a1 a2
  have := after_last F K M (by omega) h3 h4 hL fun i i1 i2 => (hh i (by omega) i2).2
  have := K.gap
  linarith [(hh j₂ (by omega) le_rfl).1, c1.2]

/-- **While `g` rests before a reading of 2, no mate obeys a last signal.** -/
theorem none_rest {q k : ℝ} {a n₁ v u : ℕ} (K : Kit r α c s T g f q k) (M : Mate r α c b s T g f) (E : r.Epoch a n₁) (h1 : s ≤ a)
    (h2 : n₁ ≤ v) (h3 : v < u) (h4 : u ≤ T) (R : ReadsTwo r α c u g) (hn : ∀ i, a ≤ i → i < u → ¬ Moves r α c i g) :
    ¬ LastSignal r α c v f := by
  intro hL
  have := E.1
  have hh := rests F.duo E (by omega) (F.mono h1 h4) hn
  have h5 := after_last F K M (by omega) h3 h4 hL (P := (plc r α c n₁ g).2) fun i i1 i2 => (hh i (by omega) i2).le
  have := K.less
  linarith [(K.band u (by omega) h4 R).1.2, hh u (by omega) le_rfl]

/-! ## The case (1): `g` rests since the start -/

/-- If all followers have rank 1, a mate is at most `1/2` above `g` when the leader looks. -/
theorem cap_one {t : ℕ} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f) (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l)
    (one : ∀ q, Foll w.1.n (plc r α c t q).1 → SevenOwnRank.rank w q = 1) : (plc r α c t f).2 ≤ (plc r α c t g).2 + 1 / 2 := by
  rcases sees F h1 h2 hl with ⟨-, -, q, q', hq, hq', hne⟩ | ⟨Ξ, hS⟩
  · exact absurd (rk_inj (mem_palette w.1.col _) (mem_palette w.1.col _) ((one q hq).trans (one q' hq').symm)) hne
  · have s1 := abs_le.1 (hS g (G.foll t h1 h2.le) G.one)
    have s2 := abs_le.1 (hS f (M.foll t h1 h2.le) M.one)
    linarith [s1.1, s1.2, s2.1, s2.2]

/-- **(1), all followers of rank 1**: if no *Look* moved `g` for three epochs, `g` does not read the rank 2. -/
theorem rest_one {k : ℝ} {a u : ℕ} (K : Kit r α c s T g f (3 / 4) k) (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f)
    (one : ∀ t, s ≤ t → t ≤ T → ∀ q, Foll w.1.n (plc r α c t q).1 → SevenOwnRank.rank w q = 1)
    (hE : r.EpochsBetween 3 a u) (h1 : s ≤ a) (h2 : u ≤ T) (hn : ∀ i, a ≤ i → i < u → ¬ Moves r α c i g) :
    ¬ ReadsTwo r α c u g := by
  intro R
  obtain ⟨n₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨n₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨n₃, E₃, -, h3⟩ := Sys.split_epoch hE
  have := E₁.1
  have := E₂.1
  have := E₃.1
  obtain ⟨t₀, t1, t2, t3⟩ := Sys.look_in E₃ l
  have nl := fun v (v1 : n₁ ≤ v) (v2 : v < u) => none_rest F K M E₁ h1 v1 v2 h2 R hn
  have hh := rests F.duo E₁ (by omega) (F.mono h1 h2) hn
  have c1 := cap_one F G M (show s ≤ t₀ by omega) (by omega) t3 (one t₀ (by omega) (by omega))
  have c2 := sinks F M (show s ≤ t₀ by omega) (show t₀ ≤ u by omega) h2
    (no_rise F M E₂ (by omega) t1 (by omega) fun v v1 v2 => nl v v1 (by omega)) fun v v1 v2 => nl v (by omega) v2
  linarith [(K.band u (by omega) h2 R).1.2, hh u (by omega) le_rfl, hh t₀ (by omega) (by omega)]

/-- **(1), some follower of rank 2**: if no *Look* moved `g` for five epochs, `g` does not read the rank 2. -/
theorem rest_two {k : ℝ} {a u : ℕ} (K : Kit r α c s T g f 1 k) (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f)
    (hE : r.EpochsBetween 5 a u) (h1 : s ≤ a) (h2 : u ≤ T) (hn : ∀ i, a ≤ i → i < u → ¬ Moves r α c i g) :
    ¬ ReadsTwo r α c u g := by
  intro R
  have D := F.duo
  have n8 := F.n8
  obtain ⟨n₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨n₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨n₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨n₄, E₄, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨n₅, E₅, -, h3⟩ := Sys.split_epoch hE
  have := E₁.1
  have := E₂.1
  have := E₃.1
  have := E₄.1
  have := E₅.1
  have nl := fun v (v1 : n₁ ≤ v) (v2 : v < u) => none_rest F K M E₁ h1 v1 v2 h2 R hn
  obtain ⟨p, hp⟩ : ∃ p, p = (plc r α c n₁ g).2 := ⟨_, rfl⟩
  have hh : ∀ i, n₁ ≤ i → i ≤ u → (plc r α c i g).2 = p := by rw [hp]; exact rests D E₁ (by omega) (F.mono h1 h2) hn
  have down : ∀ i j, n₂ ≤ i → i ≤ j → j ≤ u → (plc r α c j f).2 ≤ (plc r α c i f).2 := fun i j i1 i2 i3 =>
    sinks F M (by omega) i2 (by omega) (no_rise F M E₂ (by omega) i1 (by omega) fun v v1 v2 => nl v v1 (by omega))
      fun v v1 v2 => nl v (by omega) (by omega)
  obtain ⟨⟨u1, u2⟩, -⟩ := K.band u (by omega) h2 R
  rw [hh u (by omega) le_rfl] at u1 u2
  have base : (plc r α c u l).1 = b := R.1.2.2 b l (D.lead u)
  -- the last *Look* of the leader, and one long before
  obtain ⟨t₀, t1, t2, t3⟩ := Sys.look_in E₅ l
  obtain ⟨t, t4, t5, t6, t7⟩ := last_look (k := u) ⟨t₀, t1, by omega, t3⟩
  obtain ⟨i₀, i1, i2, i3⟩ := Sys.look_in E₃ l
  have ht : (plc r α c t f).2 = p + 3 / 2 := by
    have c1 := cap F G M (show s ≤ t by omega) (by omega) t6
    have c2 := down t u (by omega) t5.le le_rfl
    rw [hh t (by omega) t5.le] at c1
    refine le_antisymm c1 (not_lt.1 fun hc => ?_)
    exact stuck F G M (by omega) t5 h2 t6 t7 base (by rw [hh t (by omega) t5.le]; linarith) (by rw [hh t (by omega) t5.le]; exact hc)
  have hX : ∀ i, i₀ ≤ i → i ≤ t → (plc r α c i f).2 = p + 3 / 2 := fun i a1 a2 => by
    have c1 := cap F G M (show s ≤ i₀ by omega) (by omega) i3
    rw [hh i₀ (by omega) (by omega)] at c1
    exact le_antisymm ((down i₀ i i1 a1 (by omega)).trans c1) (by rw [← ht]; exact down i t (by omega) a2 t5.le)
  -- the *Look* that sends the mate down
  obtain ⟨i₁, j1, j2, j3⟩ := Sys.look_in E₄ f
  have hex : ∃ v, i₁ ≤ v ∧ v < u ∧ Moves r α c v f := by
    by_contra hno
    push Not at hno
    obtain ⟨⟨β, -, -, e1⟩, -⟩ := drift D (show i₁ ≤ u by omega) hno
    rw [(D.look j3).1, hX i₁ (by omega) (by omega)] at e1
    linarith
  obtain ⟨v, v1, v2, hM, -⟩ := last_such hex
  have fv := M.foll v (by omega) (by omega)
  have ov := M.own v (by omega) (by omega)
  have hv := F.team (show s ≤ v by omega) (by omega)
  have hoff : ∃ β p, Leads (plc r α c v) β p ∧ (plc r α c v p).1 ≠ β := by
    by_contra hno
    push Not at hno
    exact nl v (by omega) v2 ⟨fv, hM, hno⟩
  obtain ⟨q1, q2⟩ := F.quiet v (by omega) (by omega)
  obtain ⟨b₁, l₁, Y, k', Rd, r1, r2⟩ := gate_both hv (by omega) D.even q1 q2 fv (D.look hM.1).2.2 hM.2 hoff
  obtain rfl := own_unique (D.lead v).1 Rd.lead.1 (hv.onCol fv) ov Rd.own
  obtain rfl := hv.lead_one (D.lead v) Rd.lead
  have hY : Y = p + 3 / 2 := by
    have := Rd.clear g (G.foll v (by omega) (by omega)) (G.near v (by omega) (by omega)).1 (SevenNearRanks.closer G M (by omega) (by omega))
    rw [row_one G.one, hh v (by omega) v2.le] at this
    linarith
  -- the last *Look* of the leader before it
  obtain ⟨i, k1, k2, k3, k4⟩ := last_look (k := v) ⟨i₀, le_rfl, by omega, i3⟩
  have it : i ≤ t := by
    by_contra hc
    exact t7 i (by omega) (by omega) k3
  have hi := F.team (show s ≤ i by omega) (by omega)
  have fi := M.foll i (by omega) (by omega)
  have oi := M.own i (by omega) (by omega)
  have gi := G.foll i (by omega) (by omega)
  have ogi := (G.near i (by omega) (by omega)).1
  have hb := (D.lead i).1
  have Ge := geo_of (col := w.1.col) hi D.even (by omega) hb
  obtain ⟨A, Dd, W, hD, hN, hA, hV, -, hd, -⟩ := obeyed_of hi hv fv Rd r1 r2
  obtain ⟨tv, β, b0, b1, pv⟩ := way_from D k3 k2 k4
  have offv : (plc r α c v l).1 ≠ b := by rw [Rd.point]; exact point_ne hv (D.lead v).1 fv ov Rd.k1 Rd.k2
  rcases look_view F (show s ≤ i by omega) (by omega) k3 with ⟨Ξ, -, V⟩ | ⟨z1, z2⟩
  swap
  · refine offv ?_
    rw [pv]; unfold partWay; simp only
    linear_combination (1 - β) * z1 + β * z2
  obtain ⟨V1, q, hq, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ := V
  have hΞ : Ξ = p + 3 / 2 := by
    have e1 := V1 g (mem_half.2 ⟨gi, ogi⟩)
    have e2 := V1 f (mem_half.2 ⟨fi, oi⟩)
    unfold Seen1 at e1 e2
    simp only [below_one G.one, below_one M.one, hh i (by omega) (by omega), hX i k1 it] at e1 e2
    rcases e1 with e1 | e1 | ⟨e1, e1', -⟩ <;> rcases e2 with e2 | e2 | ⟨e2, e2', -⟩ <;> linarith
  have b1' := sub_nonneg.2 b1
  have on'' : On (sigA w.1.col (plc r α c i) b q) (sigD w.1.col (plc r α c i) b q) Ξ (σ + β * (σ' - σ))
      ((plc r α c v l).1 - b) (plc r α c v l).2 := by
    obtain ⟨x1, x2⟩ := o1
    obtain ⟨x3, x4⟩ := o2
    rw [pv]; unfold partWay; simp only
    constructor
    · linear_combination (1 - β) * x1 + β * x3
    · linear_combination (1 - β) * x2 + β * x4
  obtain ⟨-, -, ci⟩ := Ge.circle hq (by nlinarith [mul_nonneg b0 s0', mul_nonneg b1' s0])
    (by nlinarith [mul_nonneg b0 (sub_nonneg.2 s1'), mul_nonneg b1' (sub_nonneg.2 s1)]) on'' hD hN hA hV
  obtain ⟨σ1, aq, dq⟩ := ci (hY.trans hΞ.symm)
  obtain ⟨rfl, -⟩ := hd q hq aq dq
  have hσ' : σ' = 1 := by
    by_contra hne
    have lt : σ' < 1 := lt_of_le_of_ne s1' hne
    have b00 : β = 0 := by
      by_contra hb0
      have : 0 < β := lt_of_le_of_ne b0 (Ne.symm hb0)
      nlinarith [mul_pos this (sub_pos.2 lt), mul_nonneg b1' (sub_nonneg.2 s1)]
    rw [b00] at σ1
    have h5 : (plc r α c i q).2 = Ξ - below w.1.col q := c2 (by linarith)
    rw [below_one M.one, hX i k1 it] at h5
    linarith
  rw [σ1] at on''
  rw [hσ'] at o2
  have pS := on_iff.1 on''
  have tS := on_iff.1 o2
  rw [onWay_one] at pS tS
  -- from now on the leader stays at the signal point
  have stay : ∀ j, v ≤ j → j ≤ u → plc r α c j l = signalFor w.1.col (plc r α c i) b Ξ q ∧
      tgt r α c j l = signalFor w.1.col (plc r α c i) b Ξ q := by
    intro j a1
    induction j, a1 using Nat.le_induction with
    | base => exact fun _ => ⟨pS, tv.trans tS⟩
    | succ j a1 ih =>
      intro a2
      obtain ⟨y1, y2⟩ := ih (by omega)
      by_cases hl : r.Looks j l
      · have jt : j ≤ t := by
          by_contra hc
          exact t7 j (by omega) (by omega) hl
        have hj := F.team (show s ≤ j by omega) (by omega)
        have fj := M.foll j (by omega) (by omega)
        have same : signalFor w.1.col (plc r α c j) b Ξ q = signalFor w.1.col (plc r α c i) b Ξ q := hi.same_signal hj fi
        refine ⟨by rw [(D.look hl).2.1]; exact y1, ?_⟩
        by_contra hne
        obtain ⟨Y', y3, y4, -⟩ := leaves F (show s ≤ j by omega) (by omega) hl fj (M.own j (by omega) (by omega))
          (by rw [same]; exact y1) (by rw [below_one M.one, hX j (by omega) jt]; linarith) (by rw [same]; exact hne)
        rw [hX j (by omega) jt] at y4
        linarith
      · obtain ⟨β', -, -, x1, x2⟩ := (D.one j l).resolve_right fun hx => hl hx.1
        exact ⟨by rw [x1, y1, y2, way_rest], by rw [x2, y2]⟩
  exact point_off (Ξ := Ξ) (col := w.1.col) hi hb fi oi (by rw [← (stay u v2.le le_rfl).1]; exact base)

/-! ## All moves of `g` are readings of 2 -/

section late

variable {q k : ℝ} {N u : ℕ} (K : Kit r α c s T g f q k) (M : Mate r α c b s T g f) (hu : u ≤ T)
  (A : ∀ a j, r.EpochsBetween N a j → s ≤ a → j ≤ T → (∀ i, a ≤ i → i < j → ¬ Moves r α c i g) → ¬ ReadsTwo r α c j g)
  (R : ReadsTwo r α c u g) (all : ∀ i, s ≤ i → i < u → Moves r α c i g → ReadsTwo r α c i g)

omit F in
include R all in
/-- The first reading of 2 from the time `a` on, up to `u`. -/
theorem next_read {a : ℕ} (h1 : s ≤ a) (h2 : a ≤ u) : ∃ j, a ≤ j ∧ j ≤ u ∧ ReadsTwo r α c j g ∧
    ∀ i, a ≤ i → i < j → ¬ Moves r α c i g := by
  have hex : ∃ j, a ≤ j ∧ ReadsTwo r α c j g := ⟨u, h2, R⟩
  obtain ⟨j1, j2⟩ := Nat.find_spec hex
  have j3 := Nat.find_min' hex ⟨h2, R⟩
  exact ⟨Nat.find hex, j1, j3, j2, fun i i1 i2 hM => Nat.find_min hex i2 ⟨i1, all i (by omega) (by omega) hM⟩⟩

omit F in
include A R all hu in
/-- **In every window of `N` epochs a *Look* moves `g`.** -/
theorem some_read {a a' : ℕ} (hE : r.EpochsBetween N a a') (h1 : s ≤ a) (h2 : a' ≤ u) : ∃ j, a ≤ j ∧ j < a' ∧ Moves r α c j g := by
  have := epochs_le hE
  obtain ⟨j, j1, j2, j3, j4⟩ := next_read R all (show s ≤ a' by omega) h2
  by_contra hno
  push Not at hno
  refine A a j (epochs_later hE j1) h1 (by omega) (fun i i1 i2 => ?_) j3
  rcases Nat.lt_or_ge i a' with h | h
  · exact hno i i1 h
  · exact j4 i h i2

include K M A R all hu

/-- **After `N` epochs no mate obeys a last signal**, up to the time `u`. -/
theorem none_late {m₁ v : ℕ} (hE : r.EpochsBetween N s m₁) (h1 : m₁ ≤ v) (h2 : v < u) : ¬ LastSignal r α c v f := by
  intro hL
  have := epochs_le hE
  obtain ⟨j₂, j1, j2, j3, j4⟩ := next_read R all (show s ≤ v by omega) h2.le
  have hv : v < j₂ := lt_of_le_of_ne j1 fun e' => M.ne (looks_same hL.2.1.1 (e' ▸ j3.1.2.1.1))
  by_cases hex : ∃ i, s ≤ i ∧ i < v ∧ Moves r α c i g
  · obtain ⟨j₁, i1, i2, i3, i4⟩ := last_such hex
    refine none_between F K M i1 i2 hv (by omega) (all j₁ i1 (by omega) i3) j3 (fun i a1 a2 => ?_) hL
    rcases Nat.lt_or_ge i v with h | h
    · exact i4 i a1 h
    · exact j4 i h a2
  · push Not at hex
    refine A s j₂ (epochs_later hE (by omega)) le_rfl (by omega) (fun i a1 a2 => ?_) j3
    rcases Nat.lt_or_ge i v with h | h
    · exact hex i a1 h
    · exact j4 i h a2

end late

/-- **(2), some follower of rank 2**: twelve epochs after the start `g` does not read the rank 2 if all its moves were such readings. -/
theorem never_two {k : ℝ} {u : ℕ} (K : Kit r α c s T g f 1 k) (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f)
    (hE : r.EpochsBetween 12 s u) (hu : u ≤ T) (all : ∀ i, s ≤ i → i < u → Moves r α c i g → ReadsTwo r α c i g) :
    ¬ ReadsTwo r α c u g := by
  intro R
  have A : ∀ a j, r.EpochsBetween 5 a j → s ≤ a → j ≤ T → (∀ i, a ≤ i → i < j → ¬ Moves r α c i g) → ¬ ReadsTwo r α c j g :=
    fun a j h1 h2 h3 h4 => rest_two F K G M h1 h2 h3 h4
  obtain ⟨m₁, H₁, hE⟩ := epochs_add 5 (b := 7) hE
  obtain ⟨m₂, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨m₃, H₂, hE⟩ := epochs_add 5 (b := 1) hE
  obtain ⟨m₄, E₂, -, h4⟩ := Sys.split_epoch hE
  have := epochs_le H₁
  have := epochs_le H₂
  have := E₁.1
  have := E₂.1
  have nl := fun v (v1 : m₁ ≤ v) (v2 : v < u) => none_late F K M hu A R all H₁ v1 v2
  obtain ⟨t₀, t1, t2, t3⟩ := Sys.look_in E₂ l
  obtain ⟨t, t4, t5, t6, t7⟩ := last_look (k := u) ⟨t₀, t1, by omega, t3⟩
  obtain ⟨i, i1, i2, i3⟩ := some_read hu A R all H₂ (by omega) (by omega)
  obtain ⟨j₁, j1, j2, j3, j4⟩ := last_such (P := fun i => Moves r α c i g) (k := t) ⟨i, i1, by omega, i3⟩
  obtain ⟨j₂, k1, k2, k3, k4⟩ := next_read R all (show s ≤ t by omega) t5.le
  have tj : t < j₂ := lt_of_le_of_ne k1 fun e' =>
    (F.team (show s ≤ t by omega) (by omega)).not_foll (F.duo.lead t)
      (looks_same (e' ▸ k3.1.2.1.1) t6 ▸ G.foll t (by omega) (by omega))
  have still : ∀ i, j₁ < i → i < j₂ → ¬ Moves r α c i g := fun i a1 a2 => by
    rcases Nat.lt_or_ge i t with h | h
    · exact j4 i a1 h
    · exact k4 i h a2
  obtain ⟨a1, a2⟩ := K.band j₁ (by omega) (by omega) (all j₁ (by omega) (by omega) j3)
  obtain ⟨c1, -⟩ := K.band j₂ (by omega) (by omega) k3
  have pt := holds F.duo j3.1 j2.le (fun k x1 x2 => still k x1 (by omega)) a1 a2
  have pj := holds F.duo j3.1 (show j₁ ≤ j₂ by omega) still a1 a2
  have d1 := sinks F M (show s ≤ j₁ by omega) j2.le (by omega)
    (no_rise F M E₁ (by omega) j1 (by omega) fun v v1 v2 => nl v v1 (by omega)) fun v v1 v2 => nl v (by omega) (by omega)
  have d2 := sinks F M (show s ≤ t by omega) tj.le (by omega)
    (no_rise F M E₁ (by omega) (show m₂ ≤ t by omega) (by omega) fun v v1 v2 => nl v v1 (by omega))
    fun v v1 v2 => nl v (by omega) (by omega)
  exact stuck F G M (by omega) tj (by omega) t6 (fun k x1 x2 => t7 k x1 (by omega)) (k3.1.2.2 b l (F.duo.lead j₂))
    (by linarith [pt.1, pt.2, pj.1, pj.2, c1.1, c1.2]) (by linarith [pt.1, pt.2])

/-! ## All followers of one colour -/

/-- **If all followers have rank 1, a leader on its base column has its target there too**, once it has looked. -/
theorem on_base {i j : ℕ} (one : ∀ q, Foll w.1.n (plc r α c i q).1 → SevenOwnRank.rank w q = 1) (h1 : s ≤ i) (h2 : i < j)
    (h3 : j ≤ T) (hl : r.Looks i l) (hn : ∀ k, i < k → k < j → ¬ r.Looks k l) (hj : (plc r α c j l).1 = b) :
    (tgt r α c j l).1 = b := by
  have h := F.team h1 (show i ≤ T by omega)
  obtain ⟨e1, β, b0, b1, e2⟩ := way_from F.duo hl h2 hn
  rw [e1]
  rcases look_view F h1 (by omega) hl with ⟨Ξ, hR, V1, q, hq, σ, σ', s0, s1, s0', s1', o1, o2, c1, -⟩ | ⟨-, z2⟩
  swap
  · linarith
  obtain ⟨q1, q2⟩ := mem_half.1 hq
  have ha := sigA_ne (col := w.1.col) h (F.duo.lead i).1 q1 q2
  have z : (σ + β * (σ' - σ)) * sigA w.1.col (plc r α c i) b q = 0 := by
    have x1 := o1.1
    have x2 := o2.1
    rw [e2] at hj; unfold partWay at hj; simp only at hj
    linear_combination hj - (1 - β) * x1 - β * x2
  have z := (mul_eq_zero.1 z).resolve_right ha
  by_contra hne
  have p' : 0 < σ' := lt_of_le_of_ne s0' fun h' => hne (by have := o2.1; rw [← h', zero_mul] at this; linarith)
  have b1' := sub_nonneg.2 b1
  have hβ : β = 0 := by
    by_contra hb0
    have : 0 < β := lt_of_le_of_ne b0 (Ne.symm hb0)
    nlinarith [mul_pos this p', mul_nonneg b1' s0]
  have hσ : σ = 0 := by rw [hβ] at z; linarith
  have nr := c1 (by rw [hσ]; exact p')
  have top : (plc r α c i q).2 = Ξ := by
    rcases V1 q hq with h' | h' | ⟨-, -, h'⟩
    · exact h'
    · exact absurd h' nr
    · have x1 := o1.1
      rw [h'.1, hσ, one_mul, zero_mul] at x1
      exact absurd x1 ha
  rcases hR with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · obtain ⟨S, -⟩ := serve_of h (F.duo.lead i) hI
    obtain ⟨y, y', hy, hy', hc⟩ := S.two
    exact hc (rk_inj (mem_palette w.1.col _) (mem_palette w.1.col _) ((one y hy).trans (one y' hy').symm))
  · have := SevenSeenInside.final_near hI (inner_of F h1 (by omega) q1) fun e' => h.not_foll (F.duo.lead i) (e' ▸ q1)
    unfold SevenSeenInside.lev at this
    rw [top] at this
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := by exact_mod_cast rk_pos (mem_palette w.1.col q)
    linarith [(abs_le.1 this).2]

/-- **If all followers have rank 1, a leader that is on its base column stays there**, once it has looked. -/
theorem keeps_base {a n₁ j u : ℕ} (one : ∀ t, s ≤ t → t ≤ T → ∀ q, Foll w.1.n (plc r α c t q).1 → SevenOwnRank.rank w q = 1)
    (E : r.Epoch a n₁) (h1 : s ≤ a) (h2 : n₁ ≤ j) (h3 : u ≤ T) (hj : (plc r α c j l).1 = b) :
    ∀ i, j ≤ i → i ≤ u → (plc r α c i l).1 = b ∧ (tgt r α c i l).1 = b := by
  intro i i1
  induction i, i1 using Nat.le_induction with
  | base =>
    intro i2
    obtain ⟨t₀, t1, t2, t3⟩ := Sys.look_in E l
    obtain ⟨t, t4, t5, t6, t7⟩ := last_look (k := j) ⟨t₀, t1, by omega, t3⟩
    exact ⟨hj, on_base F (one t (by omega) (by omega)) (by omega) t5 (by omega) t6 t7 hj⟩
  | succ i i1 ih =>
    intro i2
    obtain ⟨y1, y2⟩ := ih (by omega)
    have := E.1
    by_cases hl : r.Looks i l
    · have e1 : (plc r α c (i + 1) l).1 = b := by rw [(F.duo.look hl).2.1]; exact y1
      exact ⟨e1, on_base F (one i (by omega) (by omega)) (by omega) (Nat.lt_succ_self i) (by omega) hl
        (fun k x1 x2 => by omega) e1⟩
    · obtain ⟨β, -, -, x1, x2⟩ := (F.duo.one i l).resolve_right fun hx => hl hx.1
      refine ⟨?_, by rw [x2]; exact y2⟩
      rw [x1]; unfold partWay; simp only
      rw [y1, y2]; ring

/-- **(2), all followers of rank 1**: twelve epochs after the start `g` does not read the rank 2 if all its moves were such
readings. -/
theorem never_one {k : ℝ} {u : ℕ} (K : Kit r α c s T g f (3 / 4) k) (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f)
    (one : ∀ t, s ≤ t → t ≤ T → ∀ q, Foll w.1.n (plc r α c t q).1 → SevenOwnRank.rank w q = 1)
    (hE : r.EpochsBetween 12 s u) (hu : u ≤ T) (all : ∀ i, s ≤ i → i < u → Moves r α c i g → ReadsTwo r α c i g) :
    ¬ ReadsTwo r α c u g := by
  intro R
  have A : ∀ a j, r.EpochsBetween 3 a j → s ≤ a → j ≤ T → (∀ i, a ≤ i → i < j → ¬ Moves r α c i g) → ¬ ReadsTwo r α c j g :=
    fun a j h1 h2 h3 h4 => rest_one F K G M one h1 h2 h3 h4
  obtain ⟨m₁, H₁, hE⟩ := epochs_add 3 (b := 9) hE
  obtain ⟨m₂, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨m₃, H₂, hE⟩ := epochs_add 3 (b := 5) hE
  obtain ⟨m₄, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨m₅, H₃, hE⟩ := epochs_add 3 (b := 1) hE
  obtain ⟨m₆, E₃, -, h6⟩ := Sys.split_epoch hE
  have := epochs_le H₁
  have := epochs_le H₂
  have := epochs_le H₃
  have := E₁.1
  have := E₂.1
  have := E₃.1
  -- after a reading of 2 both leaders keep to their base columns, so no signal is given
  obtain ⟨j₀, a1, a2, a3⟩ := some_read hu A R all H₂ (by omega) (by omega)
  have R₀ := all j₀ (by omega) (by omega) a3
  have L₁ := keeps_base F one E₁ (by omega) a1 hu (R₀.1.2.2 b l (F.duo.lead j₀))
  have L₂ := keeps_base F.symm one E₁ (by omega) a1 hu (R₀.1.2.2 b' l' (F.duo.lead' j₀))
  have nM : ∀ i, m₃ ≤ i → i < u → ¬ Moves r α c i f := fun i i1 i2 hM =>
    none_late F K M hu A R all H₁ (show m₁ ≤ i by omega) i2 ⟨M.foll i (by omega) (by omega), hM, fun β p hp => by
      rcases F.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (L₁ i (by omega) i2.le).1
      · exact (L₂ i (by omega) i2.le).1⟩
  have hf := rests F.duo E₂ (by omega) (F.mono (by omega) hu) nM
  obtain ⟨t, t1, t2, t3⟩ := Sys.look_in E₃ l
  obtain ⟨i, i1, i2, i3⟩ := some_read hu A R all H₃ (by omega) (by omega)
  obtain ⟨j₁, j1, j2, j3, j4⟩ := last_such (P := fun i => Moves r α c i g) (k := t) ⟨i, i1, by omega, i3⟩
  obtain ⟨c1, c2⟩ := K.band j₁ (by omega) (by omega) (all j₁ (by omega) (by omega) j3)
  have pt := holds F.duo j3.1 j2.le j4 c1 c2
  have := cap_one F G M (show s ≤ t by omega) (by omega) t3 (one t (by omega) (by omega))
  linarith [pt.2, hf t (by omega) (by omega), hf j₁ (by omega) (by omega)]

/-- **`LateWoken` in a stretch**, two colours: twelve epochs after the start, if `g` reads the rank 2, then a *Look* moved it before that
was not such a reading. -/
theorem woken (hK : (palette w.1.col).card ≤ 2) {u : ℕ} (G : SevenNearRanks.First r α c b s T g) (M : Mate r α c b s T g f)
    (hE : r.EpochsBetween 12 s u) (hu : u ≤ T) (R : ReadsTwo r α c u g) :
    ∃ v, s ≤ v ∧ v < u ∧ Moves r α c v g ∧ ¬ ReadsTwo r α c v g := by
  by_contra hno
  push Not at hno
  have su := epochs_le hE
  by_cases hy : ∃ y, Foll w.1.n (plc r α c u y).1 ∧ SevenOwnRank.rank w y ≠ 1
  · obtain ⟨y, hy, hy1⟩ := hy
    exact never_two F ⟨fun j j1 j2 => band_two F hK G M j1 j2 (foll_at F su hu j1 j2 hy) hy1,
      fun v v1 v2 => last_low F G M v1 v2, by norm_num, by norm_num⟩ G M hE hu hno R
  · push Not at hy
    have one : ∀ t, s ≤ t → t ≤ T → ∀ q, Foll w.1.n (plc r α c t q).1 → SevenOwnRank.rank w q = 1 := fun t t1 t2 q hq =>
      hy q (foll_at F t1 t2 su hu hq)
    exact never_one F ⟨fun j j1 j2 => band_any F M j1 j2, fun v v1 v2 => last_one F G M v1 v2 (one v v1 v2), by norm_num,
      by norm_num⟩ G M one hE hu hno R

end field

/-! ## `LateWoken`, and what follows for two colours -/

/-- **`LateWoken` holds**, with twelve epochs.  Nothing is assumed about signals. -/
theorem lateWoken : LateWoken := by
  refine ⟨12, fun δ hδ w hn ho hc h2 r hr α c hF s m T hE hmT hyp u g b l a1 a2 hl hN g1 f hfg hf hfo f1 R => ?_⟩
  have := epochs_le hE
  obtain ⟨e, b', l', F⟩ := field_at hδ hr hn ho hc hF hyp.1 hyp.2 (show s ≤ u by omega) a2.le hl
  exact woken F h2 (first_of F (by omega) a2.le R.1.1 hN g1) (mate_of F (by omega) a2.le hf hfo hfg f1) (epochs_later hE a1) a2.le R

/-- **`LateNear` for two colours, from `LateRight` alone.** -/
theorem lateNearTwo_of_right (hR : LateRight) : LateNearTwo := lateNearTwo_of hR lateWoken

/-- **Two colours: every late signal is held, from `LateRight` alone**: `LateHeld` with one more hypothesis,
`(palette w.1.col).card ≤ 2`. -/
theorem lateHeldTwo_of_right (hR : LateRight) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T :=
  lateHeldTwo_of hR lateWoken

end runs

end SevenWoken

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
