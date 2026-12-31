module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutAjar
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutInside

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: followers of one colour, and what is left of `Jarred`

Hub task 7979, after 7939 (`SevenLastHomeOutAjar.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that
the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task, two colours in all with leaders `Apart` and one of them inside, is closed in full.  Item (1), two old targets that are both not `Below`, is only reduced to a smaller condition on one state, `Jammed`; item (2), a follower with an old
target, is open.

The words of `SevenLastHomeOutAjar.lean` are used: *homecoming* (`HomeX`), *home line*, *good view* (`Snd`), *final view* (`SeesFinal`), *service*, `Below`, `Apart`, `Free`, `Bound`, `Jarred`.  *Inside* means: with a negative distance `offs` outside the base column.  A robot *rests* if its target is its place.

## Results

1. **`jarred_hue_ends`**: all followers have one colour (`¬ Hues`).  Then the start is over in time from **every** state: the leaders may be inside or not, one or both, and all old targets are allowed.  **`jarred_two_end`**: so it is for at most two colours in all and leaders that are `Apart`.
2. **`low_aim`**: in an open run an old target of a leader that is outside is never above the place of this leader.
3. **`jarred_jammed`**: in an open run a `Jarred` state is `Jammed`: one leader rests at its end `(b, X)`; the other one rests too, or goes straight up its base column, or has its target `Below` its home line; and if both rest, some follower does not, and the state is in order under no height.  So the `Jarred` states that are not `Jammed` do not occur in an open run, and `Jammed`
  has `Jarred` as a field.
4. **`Jammed.moves`**: in a `Jammed` state a follower is on its way, or one leader rests and the other one goes straight up.  This is what is left of item (1).
5. **The residual** (`over_or_homeJammed`, for case B with both leaders home): `HomeJammed` is `HomeJarred` of 7939 (a field), with followers of two colours, and with 3 at every state up to `T₁`.

## Why item (3) holds

* With followers of one colour the leaders are `Apart` (`jarred_apart`), and a good view of a leader is final.  At most one follower is off its row there, and there are three followers, so two are on one height at that time (`jarred_pair`).  So `good_go` and `look_out` of `SevenLastHomeOutInside.lean` apply at each good look; no follower has to rest for a longer time.
* So a leader that is not inside never goes inside (`jarred_side`).
* A leader inside has a good look in time (`sees_inside`, for any followers).  It is then on the way from the end of the level to a signal point.  A signal angle is at most `π / 2 - π / (2 n)`, so this way has a slope with `cos ≥ 1 / n` (`jarred_cos`, `jarred_ray`), and a move by one least step `δ / α` brings the leader nearer to its base column by `(δ / α) / n`, or onto it (`jarred_nearer`).
  No other look takes it farther in (`jarred_mono`).  It is less than `1 / 3` inside, so there are at most `N n` good looks (`jarred_climb`).  The heights are not used.
* Then neither leader is inside, and `one_ends` of `SevenLastHomeOutReunion.lean` applies.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more
than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns
at `t`).  *One* is `h1 : ¬ Hues` (the followers have one colour).  *Now* is `ht : t ≤ T`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeJammed`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeJammed` for one of the two leaders; `allEpochs`, then `homeJammedEpochs` |
| **`jarred_hue_ends`** | Open, Eight, Low, One, `hE` from `s` | PROVED: contradiction; `jarredHueEpochs` |
| **`jarred_two_end`** | Open, Eight, Low, `h2` (at most two colours in all), `A : Apart`, `hE` from `s` | PROVED: contradiction; `jarredHueEpochs` |
| **`jarred_jammed`** | Open, Now, `h : Jarred` at `t` | PROVED: `Jammed` at `t` |
| `Jammed.moves` | `h : Jammed` | PROVED: some follower does not rest, or one leader rests and the target of the other is on its base column above `X` |
| `low_aim` | Open, `t ≤ T`, the target of `l'` is outside | PROVED: it is not above the place of `l'` |
| `aimed` | Open, Now, `hp` (`l'` is at `(b', X)`), `h0` (its target is not inside) | PROVED: `Aimed` |
| `jarred_leaves` | Open, Eight, Low, One, `hE` from `s` | PROVED: at some time from `s` to `T` `l'` is not inside, place and target; `jarredLeaveEpochs` |
| `jarred_climb` | Open, Eight, Low, One, `hin` (`l'` is inside from `s` to `T`), `s ≤ a`, `l'` looks at `a` with a good view, at most `m` steps of `(δ / α) / n` from its base column, `m` rounds of epochs from `a` | PROVED: contradiction; `climbEpochs J N m` |
| `jarred_side` | Open, Eight, One, `o` (`l'` is not inside at `s`, place and target) | PROVED: the same at every time from `s` to `T` |
| `jarred_look` | Open, Eight, Now, One, `hl` (`l'` looks), `o` (it is not inside) | PROVED: its new target is not inside |
| `jarred_nearer` | Open, Eight, Now, One, `hl`, `hS` (with a good view), `o` (it is inside) | PROVED: its new target is on the base column, or nearer to it by `(δ / α) / n` |
| `jarred_mono` | Open, Eight, Now, One, `hl`, `o` (it is inside) | PROVED: its new target is not farther in |
| `jarred_pair` | Duo, Eight, One, `hp` (`p` is a leader), `hS` (it has a good view) | PROVED: two followers on one height |
| `jarred_apart` | Duo, One | PROVED: the leaders are `Apart` |
| `jarred_ray` | `tm : Team`, `even`, `hp` and `hb` (`p` and `i` are leaders), `hI` (a final view of `p`), `hin` (`i` is off its base column) | PROVED: `i` is on a way with a slope as above |
| `jarred_sig`, `jarred_cos` | a follower served from the base `b`, `n ≥ 5` even, a rank `k` from 1 to `κ`; for the second a column `i ≥ 1` with `2 i < n` and such a `k` | PROVED: a signal point is at least `1 / (3 n)` inside; the cosine is at least `1 / n` |
| `HomeJammed.three` | `h : HomeJammed`, `A : Apart` | PROVED: at least three colours in all |
| `Jammed.symm` | `h : Jammed` | PROVED |
| `Aimed`, `Jammed`, `HomeJammed`, and the numbers of epochs `jarredLeaveEpochs`, `jarredHueEpochs`, `homeJammedEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **`Jammed` with one leader at rest and the other one going straight up**, what is left of item (1): nothing is proved from there on, and it is not shown that it occurs.
* **`Jammed` with a follower that has an old target**, item (2), in a state not in order: with both leaders at rest, or with one at rest and the target of the other `Below` its home line (or above its end).  Nothing is proved from there on.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers; with followers of one colour this does not happen): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeJammed` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* Whether `Jammed` or `HomeJammed` occurs, and whether an admitted run reaches a `Jarred` state again and again, is not proved.  `HomeJammed`, like `HomeJarred`, speaks of all states up to `T₁`; only `Jammed` is a condition on one state.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastHomeOutJarred

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_end)
open SevenHaltSix (Fit)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (absent_of look_home)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (Apart all_or_apart)
open SevenLastHomeOutServed (allEpochs)
open SevenLastHomeOutHalf (Free third_foll steepMoves)
open SevenLastHomeOutReunion (Rejoin plainEpochs one_ends)
open SevenLastHomeOutInside (level view_level good_go one_col wide_low sees_inside climbEpochs)
open SevenLastHomeOutAjar

section ray

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β β' Y : ℝ} {p i : Fin n} {a : Fin m}

/-- The cosine of a signal angle is at least `1 / n`. -/
theorem jarred_cos {n κ i k : ℕ} (hi : 1 ≤ i) (hn : 2 * i < n) (hk : 1 ≤ k) (hκ : k ≤ κ) : 1 / (n : ℝ) ≤ Real.cos (theta n κ i k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ' : (k : ℝ) ≤ κ := by exact_mod_cast hκ
  have hn' : 2 * (i : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hu : 0 < Real.pi / (n * κ) := div_pos Real.pi_pos (mul_pos hn0 hκ0)
  have h1 : theta n κ i k ≤ Real.pi / 2 - Real.pi / (2 * n) := by
    calc theta n κ i k ≤ ((n - 1) / 2 * κ) * (Real.pi / (n * κ)) := mul_le_mul_of_nonneg_right (by nlinarith) hu.le
      _ = Real.pi / 2 - Real.pi / (2 * n) := by field_simp
  have h2 : Real.pi / (2 * n) ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
  have h3 := Real.mul_le_sin (x := Real.pi / (2 * n)) (by positivity) h2
  have h4 : 2 / Real.pi * (Real.pi / (2 * n)) = 1 / n := by have := Real.pi_pos.ne'; field_simp
  rw [h4, ← Real.cos_pi_div_two_sub] at h3
  exact h3.trans (Real.cos_le_cos_of_nonneg_of_le_pi (theta_mem hi hn hk hκ).1.le (by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < 2 * n)]) h1)

/-- A signal point is at least `1 / (3 n)` inside. -/
theorem jarred_sig {b u Ξ : ℝ} {k κ : ℕ} (n5 : 5 ≤ n) (even : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (ho : Own b u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ κ) :
    1 / (3 * (n : ℝ)) ≤ -offs b (sig n κ b Ξ u k).1 := by
  have h0 := (SevenRowGroups.sig_point (Ξ := Ξ) n5 even hb hu ho hf k1 k2).1
  obtain ⟨j, s, hj, hj2, hs, rfl⟩ := col_offset hb hu ho hf
  have hb0 := SevenRowGroups.ne_zero n5 even hb
  have hc := jarred_cos hj hj2 k1 k2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [sig_eval n κ b Ξ k hj hs, offs_end hb0] at h0 ⊢
  simp only at h0 ⊢
  have e : 1 / (3 * (n : ℝ)) = 1 / n / 3 := by field_simp
  have hp : 0 < 1 / (n : ℝ) := by positivity
  rw [e]
  rcases sign_cases hb0 with h | h <;> rcases hs with rfl | rfl <;> rw [h] at h0 ⊢ <;> linarith

/-- **A leader strictly inside in a final view** is on the way from the end of the level to a signal point; the part of the way is `s`. -/
theorem jarred_ray (tm : Team x col e) (even : ¬ Odd n) (hp : Leads x β' p) (hI : InFinal n (palette col) (seenBy col x p a) Y) (hb : Leads x β i) (hin : (x i).1 ≠ β) :
    ∃ s c, 0 ≤ s ∧ 1 / (3 * (n : ℝ)) ≤ c ∧ offs β (x i).1 = -(s * c) ∧ (s * c) ^ 2 + (Y - (x i).2) ^ 2 = s ^ 2 / 9 := by
  have hm : (x i, if i = p then a else col i) ∈ seenBy col x p a := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rcases hI.2 β hb.1 _ hm hb.2 with h1 | h1 | h1 | ⟨-, h1 | h1⟩
  · exact absurd h1.2.1 hin
  · exact absurd (congrArg Prod.fst h1) hin
  · exact absurd h1.1 hin
  · rcases h1 with h1 | ⟨q, hq, hf, ho, ⟨s, s0, -, h1, h2⟩, -⟩
    · exact absurd (congrArg Prod.fst h1) hin
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have jp : j ≠ p := SevenLooseHalt.ne_of tm hf hp
      rw [ite_eq_right jp] at h1 h2
      have k1 := rk_pos (mem_palette col j)
      have k2 := rk_le (palette col) (col j)
      obtain ⟨-, -, -, g4⟩ := SevenRowGroups.sig_point (Ξ := Y) tm.n5 even hb.1 (tm.onCol hf) ho hf k1 k2
      have g5 := jarred_sig (Ξ := Y) tm.n5 even hb.1 (tm.onCol hf) ho hf k1 k2
      have h1 : (x i).1 - β = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (col j))).1 - β) := h1
      have h2 : (x i).2 - Y = s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (col j))).2 - Y) := h2
      have hb0 := SevenRowGroups.ne_zero tm.n5 even hb.1
      refine ⟨s, _, s0, g5, ?_, ?_⟩
      · rw [offs_end hb0, h1, offs_end hb0]; ring
      · linear_combination s ^ 2 * g4 + ((x i).2 - Y + s * ((sig n (palette col).card β Y (x j).1 (rk (palette col) (col j))).2 - Y)) * h2
  · exact absurd h1.2.1 hin

end ray

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f f' i j p : Fin w.1.n}
  {s t τ T T₁ N J : ℕ} {H B X Y β : ℝ}

/-! ## 1. One colour of followers: no leader goes inside or stays inside -/

/-- **One colour of followers: in a good view of a leader two followers are on one height.** -/
theorem jarred_pair (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    ∃ f f', Fo r α c f ∧ Fo r α c f' ∧ f' ≠ f ∧ (plc r α c t f').2 = (plc r α c t f).2 := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {i}, Foll w.1.n (plc r α c t i).1 → Fo r α c i := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  obtain ⟨a, ha, Y, hI⟩ := SevenLastAloneRest.final_of_hue tm (fun i j hi hj => one_col h1 (fo hj) (fo hi)) hp hS
  have ab := absent_of D h1
  have zero : ∀ {k}, Fo r α c k → Fit w.1.col (plc r α c t) k (gap w.1.col (plc r α c t) Y k) → gap w.1.col (plc r α c t) Y k = 0 := fun {k} hk h => by
    by_contra h0
    obtain ⟨_, q, hq, hc, -⟩ := h.2 h0
    exact ab k hk q ((D.third hq).imp And.right And.right) hc.2.1
  have same : ∀ {k k'}, Fo r α c k → Fo r α c k' → Fit w.1.col (plc r α c t) k (gap w.1.col (plc r α c t) Y k) → Fit w.1.col (plc r α c t) k' (gap w.1.col (plc r α c t) Y k') →
      (plc r α c t k').2 = (plc r α c t k).2 := fun {k k'} hk hk' h h' => by
    have g := zero hk h
    have g' := zero hk' h'
    unfold gap rowOf row at g g'
    rw [one_col h1 hk hk'] at g'
    linarith
  have wrong : ∀ {k k'}, Fo r α c k → Fo r α c k' → k ≠ k' → Fit w.1.col (plc r α c t) k (gap w.1.col (plc r α c t) Y k) ∨ Fit w.1.col (plc r α c t) k' (gap w.1.col (plc r α c t) Y k') :=
    fun {k k'} hk hk' ne => by
      by_contra no
      push Not at no
      exact ne (SevenLastAloneRest.one_wrong tm D.even hp hI (D.inner t hk).foll no.1 (D.inner t hk').foll no.2)
  obtain ⟨f₁, k1, -, -⟩ := third_foll D n8 l l
  obtain ⟨f₂, k2, n21, -⟩ := third_foll D n8 f₁ f₁
  obtain ⟨f₃, k3, n31, n32⟩ := third_foll D n8 f₁ f₂
  rcases wrong k1 k2 n21.symm with a1 | a2
  · rcases wrong k2 k3 n32.symm with a2 | a3
    · exact ⟨f₁, f₂, k1, k2, n21, same k1 k2 a1 a2⟩
    · exact ⟨f₁, f₃, k1, k3, n31, same k1 k3 a1 a3⟩
  · rcases wrong k1 k3 n31.symm with a1 | a3
    · exact ⟨f₁, f₂, k1, k2, n21, same k1 k2 a1 a2⟩
    · exact ⟨f₂, f₃, k2, k3, n32, same k2 k3 a2 a3⟩

/-- **One colour of followers: a look does not bring `l'` inside.** -/
theorem jarred_look (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (h1 : ¬ Hues r α c) (hl : r.Looks t l') (o : 0 ≤ offs b' (plc r α c t l').1) :
    0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨f, f', hf, hf', ff, hh⟩ := jarred_pair D n8 h1 (D.lead' t) hS
    exact SevenLastHomeOutInside.look_out O ht h1 hf hf' ff rfl hh hl o
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    exact (look_home D hl hH).1.1.1
  · exact (le_min (by norm_num) o).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- **One colour of followers: a leader that is not inside, place and target, stays so.** -/
theorem jarred_side (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (o : 0 ≤ offs b' (plc r α c s l').1 ∧ 0 ≤ offs b' (tgt r α c s l').1) :
    ∀ t, s ≤ t → t ≤ T → 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1 := by
  have D := O.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => o
  | succ t ht ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, i2⟩
      show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 i2, mul_nonneg (sub_nonneg.2 b1) i1]
    · rw [e1]; exact ⟨i1, jarred_look O n8 (by omega) h1 hl i1⟩

/-- **One colour of followers: a good look of a leader strictly inside** brings it onto its base column, or nearer to it by `(δ / α) / n`. -/
theorem jarred_nearer (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (h1 : ¬ Hues r α c) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l')
    (o : offs b' (plc r α c t l').1 < 0) :
    offs b' (tgt r α c (t + 1) l').1 = 0 ∨ offs b' (plc r α c t l').1 + δ / α / w.1.n ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  have ρ0 := D.step_pos
  have hn0 : (0 : ℝ) < w.1.n := by exact_mod_cast (by omega : 0 < w.1.n)
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => by linarith [(hH.2.1 b' l' (D.lead' t)).1.1]
  have off : (plc r α c t l').1 ≠ b' := fun h => by rw [h, offs_base D.b0'] at o; exact lt_irrefl _ o
  obtain ⟨f, f', hf, hf', ff, hh⟩ := jarred_pair D n8 h1 (D.lead' t) hS
  obtain ⟨β, ⟨b0, b1⟩, g1, g2, g3⟩ := good_go O ht h1 hf hf' ff rfl hh hH hl hS
  have g2 := g2 off
  obtain ⟨tm, a, ha, hI⟩ := view_level D h1 hf hf' ff rfl hh (D.lead' t) hS
  obtain ⟨σ, κ, s0, k0, r1, r2⟩ := jarred_ray tm D.even (D.lead' t) hI (D.lead' t) off
  rcases g3 with rfl | g3
  · left; rw [g1]; ring
  right
  have x3 : ((tgt r α c (t + 1) l').1 - (plc r α c t l').1) ^ 2 = (offs b' (tgt r α c (t + 1) l').1 - offs b' (plc r α c t l').1) ^ 2 := by
    rw [offs_end D.b0', offs_end D.b0']
    linear_combination (-((tgt r α c (t + 1) l').1 - (plc r α c t l').1) ^ 2) * SevenReturns.sign_sq D.b0'
  unfold Service.sqDist at g3
  rw [x3, g1, g2, r1] at g3
  have g4 : (3 * (δ / α)) ^ 2 ≤ (β * σ) ^ 2 := by linear_combination 9 * g3 + 9 * β ^ 2 * r2
  have g5 : 3 * (δ / α) ≤ β * σ := (abs_le_of_sq_le_sq' g4 (mul_nonneg b0 s0)).2
  have g6 : δ / α / w.1.n = 3 * (δ / α) * (1 / (3 * (w.1.n : ℝ))) := by field_simp
  have g7 : 3 * (δ / α) * (1 / (3 * (w.1.n : ℝ))) ≤ β * σ * κ := mul_le_mul g5 k0 (by positivity) (mul_nonneg b0 s0)
  rw [g1, r1, g6]; linarith

/-- **One colour of followers: no look takes a leader strictly inside farther in.** -/
theorem jarred_mono (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (h1 : ¬ Hues r α c) (hl : r.Looks t l') (o : offs b' (plc r α c t l').1 < 0) :
    offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have : 0 < δ / α / w.1.n := div_pos D.step_pos (by exact_mod_cast (by omega : 0 < w.1.n))
    rcases jarred_nearer O n8 ht h1 hl hS o with h | h <;> linarith
  · have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => by linarith [(hH.2.1 b' l' (D.lead' t)).1.1]
    have m := (D.bad_mono hl ⟨hH, hS⟩).1
    rwa [min_eq_right (by linarith)] at m

/-- **The count of the good looks of a leader that stays strictly inside**, one colour of followers. -/
theorem jarred_climb (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hin : ∀ τ, s ≤ τ → τ ≤ T → offs b' (plc r α c τ l').1 < 0) : ∀ (m a : ℕ), s ≤ a → r.Looks a l' →
      Snd w.1.col (plc r α c a) l' → 0 ≤ offs b' (plc r α c a l').1 + m * (δ / α / w.1.n) → r.EpochsBetween (climbEpochs J N m) a T → False := by
  have D := O.duo
  intro m
  induction m with
  | zero =>
    intro a sa hl hS hm hE
    push_cast at hm
    linarith [hin a sa (epochs_le hE)]
  | succ m ih =>
    intro a sa hl hS hm hE
    unfold climbEpochs at hE
    obtain ⟨u₁, ⟨u₁', E₀, hu₁⟩, hE⟩ := epochs_add 1 hE
    have hu₁ : u₁' ≤ u₁ := hu₁
    have au : a + 1 ≤ u₁ := by
      obtain ⟨q, q1, q2, -⟩ := SevenLooseCut.next_look D E₀ l'
      omega
    obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 (epochs_earlier au hE)
    have hu : u' ≤ u := hu
    obtain ⟨T₂, hE₁, hE₂⟩ := epochs_add _ hE
    have a1 := epochs_le hE₁
    have a2 := epochs_le hE₂
    have au' := E.1
    obtain ⟨v, v1, v2, vl, pv, zv, -⟩ := SevenLooseBreak.leg D hl E
    have ov := hin v (by omega) (by omega)
    have grow : offs b' (plc r α c a l').1 + δ / α / w.1.n ≤ offs b' (plc r α c v l').1 := by
      rw [pv] at ov ⊢
      exact (jarred_nearer O n8 (by omega) h1 hl hS (hin a sa (by omega))).resolve_left ov.ne
    obtain ⟨y, y1, y2, y3, y4⟩ := sees_inside (O.mono (t := T₂) a2) hB hN hJ vl (fun τ h2 h3 => hin τ (by omega) (by omega)) (epochs_earlier (by omega : v ≤ u) hE₁)
    have run : ∀ τ, v ≤ τ → τ ≤ y → offs b' (plc r α c v l').1 ≤ offs b' (plc r α c τ l').1 ∧ offs b' (plc r α c v l').1 ≤ offs b' (tgt r α c τ l').1 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [pv, zv]; exact ⟨le_rfl, le_rfl⟩
      | succ τ hτ ih' =>
        intro h2
        obtain ⟨i1, i2⟩ := ih' (by omega)
        rcases D.one τ l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hlk, -, e1, -⟩
        · have q1 : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + γ * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
            rw [e1]; exact offs_mix D.b0' _ _ _
          rw [e2, q1]
          exact ⟨by nlinarith [mul_nonneg c0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 i1)], i2⟩
        · rw [e1]
          exact ⟨i1, i1.trans (jarred_mono O n8 (by omega) h1 hlk (hin τ (by omega) (by omega)))⟩
    refine ih y (by omega) y3 y4 ?_ (epochs_earlier (by omega) hE₂)
    push_cast at hm
    linarith [(run y y1 le_rfl).1]

/-- The epochs of `jarred_leaves`, for `n` robots. -/
def jarredLeaveEpochs (n J N : ℕ) : ℕ := 1 + (SevenLastHomeOutInside.blindEpochs J N + climbEpochs J N (N * n))

/-- **One colour of followers: at some time `l'` is not inside**, place and target, whatever the state was. -/
theorem jarred_leaves (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (jarredLeaveEpochs w.1.n J N) s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ 0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1 := by
  have D := O.duo
  by_contra no
  push Not at no
  unfold jarredLeaveEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have a1 := epochs_le hE₁
  have a2 := epochs_le hE₂
  obtain ⟨v, v1, v2, vl, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have inv : ∀ τ, v ≤ τ → τ ≤ T → 0 ≤ offs b' (plc r α c τ l').1 → 0 ≤ offs b' (tgt r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3, v4]; exact id
    | succ τ hτ ih =>
      intro h2 h3
      rcases D.one τ l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hlk, -, e1, -⟩
      · rw [e2]
        by_contra h4
        have h4 := not_le.1 h4
        have h5 : offs b' (plc r α c τ l').1 < 0 := not_le.1 fun h => absurd (ih (by omega) h) (not_le.2 h4)
        have q1 : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + γ * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        have := SevenLastBadInside.mix_lt c0 c1 h5 h4
        linarith
      · rw [e1] at h3
        exact jarred_look O n8 (by omega) h1 hlk h3
  have hin : ∀ τ, v ≤ τ → τ ≤ T → offs b' (plc r α c τ l').1 < 0 := fun τ h2 h3 =>
    not_le.1 fun h => absurd (inv τ h2 h3 h) (not_le.2 (no τ (by omega) h3 h))
  obtain ⟨x, x1, x2, x3, x4⟩ := sees_inside (O.mono (t := T₁) a2) hB hN hJ vl (fun τ h2 h3 => hin τ h2 (by omega)) (epochs_earlier (by omega) hE₁)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ρ0 := D.step_pos
  have B0 := hB.1
  have hn0 : (0 : ℝ) < w.1.n := by exact_mod_cast (by omega : 0 < w.1.n)
  have hq : ((N * w.1.n : ℕ) : ℝ) * (δ / α / w.1.n) = N * (δ / α) := by push_cast; field_simp
  exact jarred_climb (s := v) O n8 h1 hB hN hJ hin (N * w.1.n) x x1 x3 x4 (by rw [hq]; linarith [wide_low D x]) (epochs_earlier (by omega) hE₂)

/-- With followers of one colour the leaders are `Apart`. -/
theorem jarred_apart (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) : Apart r α c l l' :=
  (all_or_apart D).resolve_left fun h => by
    obtain ⟨f, hf, h⟩ := h _ (mem_palette w.1.col l)
    exact absent_of D h1 f hf l (.inl rfl) h

/-- The epochs of `jarred_hue_ends`. -/
def jarredHueEpochs (n J N S : ℕ) : ℕ := jarredLeaveEpochs n J N + (jarredLeaveEpochs n J N + plainEpochs J N S)

/-- **Followers of one colour: over in time from every state**, the leaders inside or not, with any old targets. -/
theorem jarred_hue_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h1 : ¬ Hues r α c)
    (hE : r.EpochsBetween (jarredHueEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : False := by
  unfold jarredHueEpochs at hE
  obtain ⟨u, E₁, hE⟩ := epochs_add _ hE
  obtain ⟨u', E₂, E₃⟩ := epochs_add _ hE
  have a1 := epochs_le E₂
  have a2 := epochs_le E₃
  obtain ⟨v, v1, v2, o'⟩ := jarred_leaves (O.mono (t := u) (by omega)) n8 h1 hB hN hJ E₁
  obtain ⟨v', v3, v4, o⟩ := jarred_leaves (O.symm.mono (t := u') (by omega)) n8 h1 hB.symm hN hJ E₂
  exact one_ends O n8 hB hN hJ h1 (jarred_apart O.duo h1) ⟨o, jarred_side O n8 h1 o' v' (by omega) (by omega)⟩ (epochs_earlier v4 E₃)

/-- **Two colours in all, leaders `Apart`: over in time from every state.** -/
theorem jarred_two_end (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h2 : (palette w.1.col).card ≤ 2) (A : Apart r α c l l')
    (hE : r.EpochsBetween (jarredHueEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : False :=
  jarred_hue_ends O n8 hB hN hJ (SevenLastHomeOutReunion.one_of_two A h2) hE

/-! ## 2. The old targets of the leaders in a `Jarred` state -/

/-- **An old target of a leader outside is never above its place**: a break goes level or down, a homecoming down the home line, and a good look does not go outside. -/
theorem low_aim (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, 0 < offs b' (tgt r α c t l').1 → (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
  have D := O.duo
  intro t
  induction t with
  | zero => intro _ _; rw [O.idle]
  | succ t ih =>
    intro ht o
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2] at o ⊢
      have := ih (by omega) o
      rw [e1]
      show _ ≤ (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2)
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 this)]
    · rw [e1]
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · obtain ⟨H, hH⟩ := hH
        obtain ⟨h1, h2⟩ := look_home D hl hH
        have h3 := hH.2.1 b' l' (D.lead' t)
        rw [h1.2, h3.2]; linarith
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · exact absurd o (not_lt.2 (SevenLastHomeOutArrived.good_in O (by omega) hl hH hS))
      · exact (D.bad_mono hl ⟨hH, hS⟩).2

/-- The place of an old target of the leader with base `b` for the height `X`: the end `(b, X)`; above it on the base column; or `Below` the home line. -/
def Aimed (b X : ℝ) (z : ℝ × ℝ) : Prop := z = (b, X) ∨ (offs b z.1 = 0 ∧ X < z.2) ∨ Below b X z

/-- **`l'` at `(b', X)`, its target not inside**: the target is at the end, above it on the base column, or `Below` the home line. -/
theorem aimed (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : plc r α c t l' = (b', X)) (h0 : 0 ≤ offs b' (tgt r α c t l').1) : Aimed b' X (tgt r α c t l') := by
  have D := O.duo
  rcases h0.eq_or_lt with h | h
  · rcases lt_trichotomy (tgt r α c t l').2 X with k | k | k
    · exact .inr (.inr ⟨h0, .inl (by rw [← h, min_eq_right (by norm_num)]; linarith)⟩)
    · exact .inl (Prod.ext (offs_inj D.b0' (h.symm.trans (offs_base D.b0').symm)) k)
    · exact .inr (.inl ⟨h.symm, k⟩)
  · have := low_aim O t ht h
    rw [hp] at this
    have m : 0 < min (2 / 5) (offs b' (tgt r α c t l').1) := lt_min (by norm_num) h
    have this : (tgt r α c t l').2 ≤ X := this
    exact .inr (.inr ⟨h0, .inl (by linarith)⟩)

/-- **What is left of `Jarred`**, a condition on one state: one leader rests at its end; the other rests too, or goes straight up its base column, or has its target `Below` its home line (and is `Bound` then); no target outside is above `X`; and if
both leaders rest, then some follower does not, and the state is in order under no height. -/
structure Jammed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  jarred : Jarred r α c b b' l l' X t
  rest : tgt r α c t l = (b, X) ∨ tgt r α c t l' = (b', X)
  aim : Aimed b X (tgt r α c t l)
  aim' : Aimed b' X (tgt r α c t l')
  low : 0 < offs b (tgt r α c t l).1 → (tgt r α c t l).2 ≤ X
  low' : 0 < offs b' (tgt r α c t l').1 → (tgt r α c t l').2 ≤ X
  still : tgt r α c t l = (b, X) → tgt r α c t l' = (b', X) →
    (∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ (plc r α c t f).2) ∧ ∀ H, ¬ Service.InOrder w.1.col (plc r α c t) (tgt r α c t) H

theorem Jammed.symm (h : Jammed r α c b b' l l' X t) : Jammed r α c b' b l' l X t :=
  ⟨h.jarred.symm, h.rest.symm, h.aim', h.aim, h.low', h.low, fun h1 h2 => h.still h2 h1⟩

/-- **In an open run a `Jarred` state is `Jammed`.** -/
theorem jarred_jammed (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : Jarred r α c b b' l l' X t) : Jammed r α c b b' l l' X t := by
  have D := O.duo
  have R := h.ajar.rejoin
  obtain ⟨p1, p2⟩ := R.ends
  obtain ⟨β, p, hp, hl, hS, -⟩ := R.view
  refine ⟨h, ?_, aimed O.symm ht p1 R.free.1.2, aimed O ht p2 R.free.2.2, fun o => ?_, fun o => ?_, fun t1 t2 => ⟨?_, fun H od => ?_⟩⟩
  · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ((D.look hl).1.trans p1)
    · exact .inr ((D.look hl).1.trans p2)
  · have := low_aim O.symm t ht o
    rwa [p1] at this
  · have := low_aim O t ht o
    rwa [p2] at this
  · obtain ⟨i, hi⟩ := R.moves
    have il : i ≠ l := by rintro rfl; exact hi (t1.trans p1.symm)
    have il' : i ≠ l' := by rintro rfl; exact hi (t2.trans p2.symm)
    have hf := SevenLastHomeOutStale.foll_of D il il'
    exact ⟨i, hf, fun k => hi (Prod.ext (SevenLastHomeOutStale.tgt_line D hf) k)⟩
  · obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    exact O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun _ _ hp => tm.lead_near hp, H, od⟩))

/-- **In a `Jammed` state a follower is on its way, or one leader rests and the other goes straight up.** -/
theorem Jammed.moves (h : Jammed r α c b b' l l' X t) : (∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ (plc r α c t f).2) ∨
    (tgt r α c t l = (b, X) ∧ offs b' (tgt r α c t l').1 = 0 ∧ X < (tgt r α c t l').2) ∨ (tgt r α c t l' = (b', X) ∧ offs b (tgt r α c t l).1 = 0 ∧ X < (tgt r α c t l).2) := by
  rcases h.rest with k | k
  · rcases h.aim' with k' | k' | k'
    · exact .inl (h.still k k').1
    · exact .inr (.inl ⟨k, k'⟩)
    · exact .inl (h.jarred.bound' k').1
  · rcases h.aim with k' | k' | k'
    · exact .inl (h.still k' k).1
    · exact .inr (.inr ⟨k, k'⟩)
    · exact .inl (h.jarred.bound k').1

/-! ## 3. Case B with both leaders home -/

/-- **`HomeJarred`, and**: there are followers of two colours; and from every state up to `T₁` with the leaders `Apart` and neither inside there comes a `Jammed` state. -/
structure HomeJammed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  jarred : HomeJarred r α c b b' e l l' t T₁ T
  hues : Hues r α c
  jammed : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ Jammed r α c b b' l l' X v

/-- In a `HomeJammed` run leaders that are `Apart` leave at least three colours in all. -/
theorem HomeJammed.three (h : HomeJammed r α c b b' e l l' t T₁ T) (A : Apart r α c l l') : 3 ≤ (palette w.1.col).card := by
  by_contra k
  exact SevenLastHomeOutReunion.one_of_two A (by omega) h.hues

/-- The epochs of `over_or_homeJammed` after `T₁`, for `n` robots. -/
@[irreducible] def homeJammedEpochs (n J N S m k : ℕ) : ℕ := homeJarredEpochs J N S m k + jarredHueEpochs n J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeJammed` for one of the leaders. -/
theorem over_or_homeJammed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeJammedEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeJammed r α c b b' e l l' t T₁ T ∨ HomeJammed r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeJammedEpochs at hE₂
  have hu : Hues r α c := by
    by_contra h1
    exact jarred_hue_ends O n8 hB hN hJ h1 (epochs_fewer hE₂ (Nat.le_add_left _ _))
  rcases over_or_homeJarred D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · refine .inr (.inl ⟨h, hu, fun s hs A F => ?_⟩)
    obtain ⟨X, v, h1, h2, k⟩ := h.jarred s hs A F
    exact ⟨X, v, h1, h2, jarred_jammed O h2 k⟩
  · refine .inr (.inr ⟨h, hu, fun s hs A F => ?_⟩)
    obtain ⟨X, v, h1, h2, k⟩ := h.jarred s hs A F
    exact ⟨X, v, h1, h2, jarred_jammed O.symm h2 k⟩

end time

end SevenLastHomeOutJarred

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
