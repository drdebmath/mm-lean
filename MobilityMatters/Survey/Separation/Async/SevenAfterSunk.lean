module

public import MobilityMatters.Survey.Separation.Async.SevenAfterPhase

@[expose] public section

/-!
# Seventh revision for `separation/async`: what follows when the leader is sunk or the low follower is raised (even `n`)

Hub task 7256, which continues task 7249 (`Async/SevenAfterPhase.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (signals and last signals: p. 188).
**The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  Item (1) of the task is proved, with a premise on old targets.
Item (2), whether the loss repeats, is open.  For item (3) there is a floor for one more round only.

`κ` is the number of colours; heights are in grid units; `row Ξ k = Ξ - k - 1/2`.  `f` is *low* for `l` (`SevenLowWide.Low`): its target
is not above its place, and place and target of `l` are more than `3/4` above its place.  `l` is *over* `f` (`Over`) if only the second part
holds; every low pair is of this kind.  *The premises of a run* are those of `SevenAfterPhase.phase_floor`: the start is a frame, `n ≥ 5`, two
colours, `b ≠ 0` (so `n` is even), no clean state and no complete break up to the time `u` of some later new target of a follower,
and at time `s`: `l` leads `b` and is not outside its base, `f` is a follower of the half of `l` and low for `l`, `l` is at or above `B` with
place and target, and the target of `f` is not below its row under `B`.  `v` is the first time from `s` on at which `l` is sunk to `f` or `f` is raised
(`SevenAfterPhase.Sunk`, `SevenSecondRound.Raised`), and `B'` is `B - N (κ - 1) - M₀/2` with the calls `N` and the lowering last phases `M₀` of `f` up to `v`.

**The premise on old targets** (`hold` in Lean): at time `s` no target of a follower, of either half, is more than `a` below the last row under `B'`, where
`a ≥ κ + 1/2` is free.  It is a premise and is not proved for any run here.

`q` is the follower in the column next to the base of `l`, `g` any other follower of this half (both exist, `two_followers`); `M` counts the last phases
that lower `q` or `g` from `v + 1` on.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| p. 188, one *Look* of a leader **inside** its base that is over no follower: it stays, goes straight down or goes further in; only `2 κ + 2` below all followers it goes sideways | `SevenAfterSunk.inside_look` | PROVED (one *Look*); premises: the cells (`FCol`), `b ≠ 0`, `n ≥ 5` |
| one *Look* of a leader outside: it does not go inside | `SevenAfterSunk.outside_look` | PROVED (one *Look*); premises: the same |
| a leader `κ + 1` below a follower does not go up | `SevenAfterSunk.lost_look` | PROVED (one *Look*) |
| p. 188, the order of the signal points of one half: a farther follower, or a larger rank, is closer to the base column | `SevenAfterSunk.sig_offs`, `cos_order` | PROVED |
| the target of a follower is at most `κ + 1` below its place, at every time before the first complete break | `SevenAfterSunk.shallow` | PROVED, in runs from a frame (they start idle) |
| **the floor from a leader on its base column**: if all places and targets of followers are at or above `D`, they stay at or above `D - (2 κ + 1) - M/2`, in both halves, until `l` takes a new target over a follower | `SevenAfterSunk.first_floor` | PROVED; premises: a frame, `n ≥ 5`, two colours, `b ≠ 0`, no clean state and no complete break before, `l` on its base column, the bound `D` for places **and old targets** |
| after `Sunk` or `Raised` the leader is on its base column, and no place or target of a follower is more than `a` below the last row under `B'` | `SevenAfterSunk.at_exit` | PROVED, the premises of a run and **the premise on old targets** |
| **item (1)**: until `l` takes a new target over a follower, no place or target of a follower is below `L`, the last row under `B'` less `a + 2 κ + 1 + M/2`; and a pair that is low at such a time satisfies the premises on heights of `phase_floor` with the level `L + 3/4` | `SevenAfterSunk.after_exit` | PROVED, the premises of a run and **the premise on old targets** |
| the floor of the next round, from this level | `SevenAfterSunk.next_floor` | PROVED (CONDITIONAL on the level `L + 3/4` of the pair, which `after_exit` gives); ways out: `Sunk`, `Raised` for the new pair |
| item (2): whether the loss can repeat, a bound for the whole loss | | NOT PROVED, not refuted |
| item (3): `LowWide` for even `n` | | NOT PROVED, not refuted |
| a bound for `N`, `M₀`, `M` | | NOT PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.  In terms of `B'` the new level is `B' - (a + 3 κ + 3/4 + M/2)`.  The constants are not claimed to be sharp.

## Why only two losses

A leader that is over no follower and stands inside its base never comes closer to the base column by itself.  The signal points for `q` are farther from
the base column than all signal points for the other followers of the half.  So `g` can be called before `q`, but not after it: `g` loses at most `κ + 1/2` under the
level of `q`, then `q` loses at most `κ + 1/2` under the level of `g`, and `g` holds the level from then on.  The one way back is the sideways step, `2 κ + 2` below
all followers.  Then `l` is more than `κ + 1` below `q`, and as long as this is so no follower gets a new target.  The state is `Inv`.

## Search: evidence, not a proof

The program of task 7250 (residues modulo a 61-bit prime with a double beside them; signs from the double; a state is dropped after a
comparison of unequal numbers closer than `10⁻⁹`) with the sideways step of the break and new bookkeeping, about 20 CPU-minutes.  Most runs were cut by time.

* **The floor `D - (2 κ + 1) - M/2`**, tested for the followers of the half of `l`: 160 aimed runs (`n = 6, 8`, 2 or 3 colours; idle starts, and planted old targets
  one row deep or deeper) with about `1.9·10⁵` signals, no violation; the largest loss seen was `κ + 1/2` for `q` and `2` for the others.  570 random starts gave
  only 48 signals and are weak evidence.  60 longer runs gave no violation.
* **Item (2), planted old targets**: `n = 6`, 2 colours (`1221`, `1212`), all robots under the level `0`, followers next to the bases with an old target one row deep, `-5/2`.  The highest
  final place was `-5`: two levels were lost.  Leaders that go down give the levels `-3/2` and `-5/2`; then a leader on its way out shows wrong ranks, which makes
  new old targets.  So a premise that old targets are at most one row deep does not by itself stop a second loss.  No third loss was seen before the cut.  No idle
  start that reaches these states was found, so this refutes neither `LowWide` nor a theorem about runs.
* **Control**: the transient homecoming of task 7160 was found in the 4 colourings that were run.
* Limits: robots stop only at special heights; the runs are cut.

## What is left (a flat list)

1. A new target of `l` over a follower that is **not** low for `l`, because the target of the follower is above its place: `after_exit` ends there, and `phase_floor` does not start.
2. A pair that is low while the place of `l` is outside its base and its target is not: `next_floor` has the premise that `l` is not outside.
3. A bound for the targets that are older than `s` in runs from an idle start (the premise `hold`).
4. A bound for the number of rounds, and for `N`, `M₀` and `M` (item (2)).
5. `LowWide` for even `n` (item (3)).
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

namespace SevenAfterSunk

open SevenSpan (Look plc tgt)
open SevenLowWide (Low offs_sign)
open SevenSecondRound (New Raised)
open SevenRoundExits (col_of calls)
open SevenAfterPhase (Sunk Lowered lows)

/-! ## Points of a service -/

section points

variable {n m κ : ℕ} {K : Finset (Fin m)} {S : GridView m} {b Ξ v : ℝ} {k : ℕ} {l : ℝ × ℝ}

/-- **How far inside a signal point is**: by a third of the cosine of the signal angle, for the column at distance `i` from an end base. -/
theorem sig_offs (hb : Base n b) (h0 : b ≠ 0) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) :
    ∃ i : ℕ, 1 ≤ i ∧ 2 * i < n ∧ v = b - Real.sign b * i ∧
      ∀ k Ξ, 1 ≤ k → k ≤ κ → offs b (sig n κ b Ξ v k).1 = -(Real.cos (theta n κ i k) / 3) := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset hb hv ho hf
  have hs' : κ = 0 ∨ s = -Real.sign b := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · exact .inl h
    right
    have a := SevenLowWide.sig_inside (Ξ := 0) hb h0 hv ho hf le_rfl h
    rw [sig_eval n κ b 0 1 hi hs, offs_sign h0] at a
    obtain ⟨t0, t1⟩ := theta_mem hi hi2 le_rfl h
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
    rcases hs with rfl | rfl <;> rcases sign_cases h0 with h | h <;> rw [h] at a ⊢ <;> first | (exfalso; simp only at a; linarith) | norm_num
  rcases hs' with rfl | hs'
  · -- no rank: only the column has to be found
    have a := SevenLowWide.sig_inside (κ := 1) (Ξ := 0) hb h0 hv ho hf le_rfl le_rfl
    rw [sig_eval n 1 b 0 1 hi hs, offs_sign h0] at a
    obtain ⟨t0, t1⟩ := theta_mem hi hi2 le_rfl (le_refl 1)
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
    refine ⟨i, hi, hi2, ?_, fun k Ξ h1 h2 => absurd h1 (by omega)⟩
    rcases hs with rfl | rfl <;> rcases sign_cases h0 with h | h <;> rw [h] at a ⊢ <;> first | (exfalso; simp only at a; linarith) | ring
  · refine ⟨i, hi, hi2, by rw [hs']; ring, fun k Ξ _ _ => ?_⟩
    rw [sig_eval n κ b Ξ k hi hs, offs_sign h0, hs']
    simp only
    rcases sign_cases h0 with h | h <;> rw [h] <;> ring

/-- **The columns of the signals come in a fixed order**: a larger distance of the follower, or the same distance and a larger rank, puts the
signal point closer to the base column. -/
theorem cos_order {i i' k k' : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i') (hn : 2 * i' < n) (k1 : 1 ≤ k) (k2 : k ≤ κ) (k1' : 1 ≤ k') (k2' : k' ≤ κ)
    (h : i < i' ∨ i = i' ∧ k ≤ k') : Real.cos (theta n κ i' k') ≤ Real.cos (theta n κ i k) ∧
      (i < i' → Real.cos (theta n κ i' k') < Real.cos (theta n κ i k)) := by
  obtain ⟨-, t1⟩ := theta_mem hi' hn k1' k2'
  have hni : 2 * i < n := by omega
  obtain ⟨t0, -⟩ := theta_mem hi hni k1 k2
  have hκ : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu : 0 < Real.pi / (n * κ) := div_pos Real.pi_pos (mul_pos hn0 hκ)
  have a1 : (1 : ℝ) ≤ k' := by exact_mod_cast k1'
  have a2 : (k : ℝ) ≤ κ := by exact_mod_cast k2
  have far : i < i' → theta n κ i k < theta n κ i' k' := fun h => by
    have h : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    unfold theta
    refine mul_lt_mul_of_pos_right ?_ hu
    nlinarith
  have hpi := Real.pi_pos
  refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith) ?_, fun h =>
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two t0.le t1.le (far h)⟩
  rcases h with h | ⟨rfl, h⟩
  · exact (far h).le
  · have h : (k : ℝ) ≤ k' := by exact_mod_cast h
    unfold theta
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le

/-- A place that a service under `Ξ` allows is in the half disc of `Ξ`. -/
theorem reach_side (hb : Base n b) (hS : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1) (hK : ∀ q ∈ S, Foll n q.1.1 → q.2 ∈ K)
    (h : Reach n K S b Ξ l) : l.2 ≤ Ξ ∧ Ξ - 1 / 3 ≤ l.2 ∧ |l.1 - b| ^ 2 + (l.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ (l.1 = b → l.2 = Ξ) := by
  rcases h with rfl | ⟨q, hq, hqf, hqo, ⟨τ, τ0, τ1, a1, a2⟩, -⟩
  · simp only [sub_self, abs_zero]; norm_num
  obtain ⟨c1, c2, c3⟩ := SevenLowWide.sig_circle (Ξ := Ξ) hb (hS q hq hqf) hqo hqf (rk_pos (hK q hq hqf)) (rk_le K q.2)
  have c4 := SevenLowWide.sig_floor n K.card (rk K q.2) b Ξ q.1.1
  unfold sigOf at a1 a2
  have e : (l.1 - b) ^ 2 + (l.2 - Ξ) ^ 2 = τ ^ 2 * (1 / 9) := by rw [a1, a2, ← c1]; ring
  refine ⟨by nlinarith, by nlinarith, ?_, fun h => ?_⟩
  · rw [sq_abs, e]; nlinarith
  · rw [h, sub_self] at a1
    have : τ = 0 := (mul_eq_zero.1 a1.symm).resolve_right (sub_ne_zero.2 c2)
    rw [this, zero_mul] at a2; linarith

end points

/-! ## One *Look* of a leader -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l : Fin n} {z : ℝ × ℝ} {b : ℝ}

/-- **A leader inside its base that is over no follower goes no way back** (the key of this file).  If no follower is more than `3/4` below it, it
stays, goes straight down, or goes further inside: its abscissa does not come closer to the base column.  Only from `2 κ + 2` below **all**
followers it goes sideways, at its height. -/
theorem inside_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 < 0)
    (hno : ∀ g, Inner n (x g).1 → (x l).2 ≤ (x g).2 + 3 / 4) (hL : Look col x l z) :
    offs b z.1 ≤ offs b (x l).1 ∨
      (z.2 = (x l).2 ∧ ∀ g, Inner n (x g).1 → (x l).2 + (2 * (palette col).card + 2) ≤ (x g).2) := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have fin : offs b t.1 ≤ offs b (x l).1 → offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1 ≤ offs b (x l).1 := fun h => by
    rw [SevenLevels.offs_part h0]; simp only; nlinarith
  have stay : t.1 = (x l).1 → offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1 ≤ offs b (x l).1 := fun h => fin (by rw [h])
  have hx : (x l).1 ≠ b := fun h => by rw [h, offs_sign h0, sub_self, mul_zero] at hin; exact lt_irrefl _ hin
  have rob : ∀ q ∈ Q, ∃ j, j ≠ l ∧ q = (lower (x l).2 x j, col j) := fun q hq => (hQ q).1 hq
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · exact absurd (hH.2.1 _ (mem_pts.2 (.inl rfl)) b hl.1 hl.2).1.1 (not_le.2 hin)
  · rcases ht with ⟨hu, -⟩ | ⟨-, rfl⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact .inl (stay rfl)
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
  swap
  · -- a view that is not sound
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, ht⟩⟩⟩
    · rw [h] at hin; norm_num at hin
    · refine .inr ⟨by rw [ht]; unfold partWay; simp only; ring, fun g hg => ?_⟩
      have : w ≤ (x g).2 - (x l).2 :=
        hw _ (inner_tidy (hQ.mem fun h => SevenSpan.not_lead hg (h ▸ hl)) hg) hg.foll
      linarith
    · exfalso
      obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := rob q h1
      have : (x j).2 - (x l).2 = w := hqw
      linarith [hno j h2]
    · exact .inl (stay (by rw [ht]))
  -- a sound view
  left
  have near : ∀ q ∈ Q, ∀ b₁, Base n b₁ → Wide q.1.1 b₁ → Near q.1.1 b₁ := fun q hq b₁ h1 h2 =>
    (hS.1 b₁ h1 q (Finset.mem_insert_of_mem hq) h2).1
  have hT : tidy n Q = Q := tidy_eq near
  have hcolr : ∀ j, Foll n (x j).1 → (x j).1 = (e j : ℕ) - half n := fun j hj => by
    rcases hc j with ⟨h1, h2⟩ | ⟨-, h2⟩
    · by_cases hjl : j = l
      · subst hjl; exact absurd (hS.1 _ h1 _ (Finset.mem_insert_self _ _) h2).1 (hj _ h1)
      · exact absurd (near _ (hQ.mem hjl) _ h1 h2) (hj _ h1)
    · exact h2
  have hOn : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hqf => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    exact ⟨e j, (e j).isLt, hcolr j hqf⟩
  have hK : ∀ q ∈ Q, q.2 ∈ palette col := fun q hq => by obtain ⟨j, -, rfl⟩ := rob q hq; exact mem_palette col j
  have hinj : ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → q.1.1 = q'.1.1 → q.1 = q'.1 := fun q hq q' hq' hqf h => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    obtain ⟨j', -, rfl⟩ := rob q' hq'
    have h : (x j).1 = (x j').1 := h
    have a := hcolr j hqf
    have a' := hcolr j' (h ▸ hqf)
    have : ((e j : ℕ) : ℝ) = (e j' : ℕ) := by linarith
    have : j = j' := e.injective (Fin.ext (by exact_mod_cast this))
    subst this; rfl
  have selfn : ¬ Foll n (((x l).1, (0 : ℝ)) : ℝ × ℝ).1 := fun h =>
    h b' hb' (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').1
  have inQ : ∀ q ∈ insert (((x l).1, (0 : ℝ)), c) Q, Foll n q.1.1 → q ∈ Q := fun q hq hqf =>
    (Finset.mem_insert.1 hq).resolve_left fun h => by subst h; exact selfn hqf
  have low : ∀ q ∈ Q, Foll n q.1.1 → -(3 / 4) ≤ q.1.2 := fun q hq hqf => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    have hj : Inner n (x j).1 := fun b₁ h1 h2 => hqf b₁ h1 (near _ hq _ h1 h2)
    show _ ≤ (x j).2 - (x l).2
    linarith [hno j hj]
  have side := fun {b₁ Ξ : ℝ} {p : ℝ × ℝ} (h1 : Base n b₁) (h : Reach n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) b₁ Ξ p) =>
    reach_side h1 (fun q hq hqf => hOn q (inQ q hq hqf) hqf) (fun q hq hqf => hK q (inQ q hq hqf)) h
  have r1 : ∀ q ∈ Q, (1 : ℝ) ≤ rk (palette col) q.2 := fun q hq => by exact_mod_cast rk_pos (hK q hq)
  obtain ⟨-, Ξ', hI | ⟨hoff, hlead⟩⟩ := id hS
  swap
  · -- not in a final phase
    exfalso
    rcases hlead b' hb' _ (Finset.mem_insert_self _ _) hw' with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact hx h
    · exact hx (congrArg Prod.fst h)
    · exact hx h
    · have a := (side hb' h).2.1
      obtain ⟨f, hf, -⟩ := SevenSpan.own_foll hn hc hb'
      have hm := hQ.mem fun h => SevenSpan.not_lead hf (h ▸ hl)
      have a1 := hall _ (Finset.mem_insert_of_mem hm) hf.foll
      have a2 := low _ hm hf.foll
      have a3 := r1 _ hm
      unfold Right row at a1
      simp only at a a1 a2 a3
      linarith
    · exact hx h
  have hR := hI.2.2 b' hb' _ (Finset.mem_insert_self _ _) hw'
  obtain ⟨s1, s2, s3, -⟩ := side hb' hR
  simp only at s1 s2 s3
  have b₁0 : ∀ {b₁}, Base n b₁ → b₁ ≠ 0 := fun hb₁ h => by
    rw [h] at hb₁
    by_cases hodd : Odd n
    · exact h0 ((base_odd hodd).1 hb')
    · rw [base_even hodd] at hb₁ hb'
      rcases hb₁ with h1 | h1 <;> rcases hb' with h2 | h2 <;> exact h0 (by linarith)
  -- a follower that is not good is being called by a live signal
  have cls : ∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ' ∨ (∃ Ξ, Two.Live n (palette col) Q b' ((x l).1, 0) Ξ) ∨
      ((∃ Ξ, OtherLive n (palette col) Q b' Ξ) ∧ ¬ Own b' q.1.1) := fun q hq hqf => by
    rcases hI.2.1 q (Finset.mem_insert_of_mem hq) hqf with (h | h) | ⟨b₁, hb₁, ho₁, hr, l₁, hl₁, hw₁, he₁⟩
    · exact .inl h
    · exfalso
      have a := low q hq hqf
      have a' := r1 q hq
      unfold Right row at h; linarith
    have uniq : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → l₂.1 = l₁.1 := by
      have lead : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → ∃ j, l₂.1 = lower (x l).2 x j ∧ Leads x b₁ j := by
        intro l₂ h2 h3
        rcases Finset.mem_insert.1 h2 with rfl | h2
        · exact ⟨l, Prod.ext rfl (sub_self _).symm, hb₁, h3⟩
        · obtain ⟨j, -, rfl⟩ := rob l₂ h2
          exact ⟨j, rfl, hb₁, h3⟩
      intro l₂ h2 h3
      obtain ⟨j, e1, a1⟩ := lead l₂ h2 h3
      obtain ⟨j', e2, a2⟩ := lead l₁ hl₁ hw₁
      rw [e1, e2, SevenSpan.lead_one hn hc a1 a2]
    have live := SevenLowWide.descends_live hb₁ (b₁0 hb₁) hOn hK hinj uniq hq hqf ho₁ hr he₁
      fun q hq hqf => hI.2.1 q (Finset.mem_insert_of_mem hq) hqf
    rcases Finset.mem_insert.1 hl₁ with rfl | hl₁
    · obtain rfl := wide_unique hn hb₁ hb' hw₁ hw'
      exact .inr (.inl ⟨Ξ', live⟩)
    · have hne : b₁ ≠ b' := fun h => by
        subst h
        obtain ⟨j, hj, rfl⟩ := rob l₁ hl₁
        exact hj (SevenSpan.lead_one hn hc ⟨hb₁, hw₁⟩ hl)
      exact .inr (.inr ⟨⟨Ξ', b₁, hb₁, hne, l₁, hl₁, near l₁ hl₁ b₁ hb₁ hw₁, live⟩, fun h =>
        hne (SevenLowWide.own_one hb' h0 hb₁ (hOn q hq hqf) h ho₁)⟩)
  obtain ⟨q₀, hq₀, q₀f, q₀o, ⟨τ, τ0, -, a1, a2⟩, -⟩ := hR.resolve_left fun h => hx (congrArg Prod.fst h)
  have hq₀ := inQ q₀ hq₀ q₀f
  have τ0 : 0 < τ := lt_of_le_of_ne τ0 fun h => hx (by rw [← h, zero_mul] at a1; simp only at a1; linarith)
  have serve : (¬ ∃ Ξ, Two.Live n (palette col) Q b' ((x l).1, 0) Ξ) → ∀ Ξ, SideOK n (palette col) Q b' ((x l).1, 0) Ξ →
      SignalStep σ n (palette col) Q b' (x l).1 Ξ t → offs b' t.1 ≤ offs b' (x l).1 := fun n1 Ξ hO h => by
    have own : q₀.1.2 = Ξ' := (cls q₀ hq₀ q₀f).resolve_right fun h => h.elim n1 fun h => h.2 q₀o
    have hd := hO.2.2.1
    simp only at hd
    have hΞ : Ξ = Ξ' := by
      rcases hO.1 q₀ hq₀ q₀f q₀o with h | h
      · exact h.symm.trans own
      · exfalso
        have a := r1 q₀ hq₀
        unfold Right row at h
        nlinarith [sq_nonneg |(x l).1 - b'|]
    subst hΞ
    have onray : OnRay n (palette col) b' (x l).1 Ξ q₀ := ⟨τ, τ0, a1, a2⟩
    have todo : Todo n (palette col) b' Ξ q₀ := ⟨q₀f, q₀o, fun h => by
      have a := r1 q₀ hq₀
      unfold Right row at h; linarith⟩
    rcases h with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, q, hq, hqt, ⟨s, s0, e1, e2⟩, ht⟩ | ⟨h, -⟩⟩
    · exact absurd h hx
    · obtain ⟨c1, -, -⟩ := SevenLowWide.sig_circle (Ξ := Ξ) hb' (hOn q hq hqt.1) hqt.2.1 hqt.1 (rk_pos (hK q hq)) (rk_le _ q.2)
      have c2 := SevenLowWide.sig_inside (Ξ := Ξ) hb' h0 (hOn q hq hqt.1) hqt.2.1 hqt.1 (rk_pos (hK q hq)) (rk_le _ q.2)
      rw [ht]
      unfold sigOf at e1 e2 ⊢
      have s1 : s ≤ 1 := by
        rw [sq_abs, e1, e2] at hd
        have : s ^ 2 * (1 / 9) ≤ (1 / 3) ^ 2 := by rw [← c1]; linarith
        nlinarith
      have e3 : offs b' (x l).1 = s * offs b' (sig n (palette col).card b' Ξ q.1.1 (rk (palette col) q.2)).1 := by
        rw [offs_sign h0, offs_sign h0, e1]; ring
      rw [e3]; nlinarith
    · exact absurd ⟨q₀, hq₀, todo, onray⟩ h
  -- two followers of different colours
  obtain ⟨p₁, hp₁, p₂, hp₂, f₁, f₂, hcol⟩ := hI.1
  have hp₁ := inQ p₁ hp₁ f₁
  have hp₂ := inQ p₂ hp₂ f₂
  have hrk : rk (palette col) p₁.2 ≠ rk (palette col) p₂.2 := fun h => hcol (rk_inj (hK _ hp₁) (hK _ hp₂) h)
  have gap : (rk (palette col) p₁.2 : ℝ) + 1 ≤ rk (palette col) p₂.2 ∨ (rk (palette col) p₂.2 : ℝ) + 1 ≤ rk (palette col) p₁.2 := by
    rcases lt_or_gt_of_ne hrk with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have noread : (∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ') → ∀ Ξ, ¬ Reading n (palette col) Q Ξ := fun top Ξ hR => by
    have a1 := abs_le.1 (hR.1.1.2.1 _ hp₁ f₁).1
    have a2 := abs_le.1 (hR.1.1.2.1 _ hp₂ f₂).1
    unfold off row at a1 a2
    rw [top _ hp₁ f₁] at a1
    rw [top _ hp₂ f₂] at a2
    rcases gap with h | h <;> linarith [a1.1, a1.2, a2.1, a2.2]
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ht⟩ | ⟨n1, ⟨⟨-, h⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨n2, ht⟩⟩⟩
  · exact stay (by rw [ht])
  · exfalso
    rcases h with h | ⟨l₁, hl₁, b₁, h1, -, h2, h3⟩
    · exact (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').2 h
    · exact (hS.1 b₁ h1 l₁ (Finset.mem_insert_of_mem hl₁) h2).2 h3
  · rcases ht with ⟨-, Ξ, ⟨-, hO⟩, ht⟩ | ⟨-, ht⟩
    · exact fin (serve n1 Ξ hO ht)
    · exact stay (by rw [ht])
  have top : ∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ' := fun q hq hqf =>
    (cls q hq hqf).resolve_right fun h => h.elim n1 fun h => n2 h.1
  rcases ht with ⟨⟨Ξ, hR, -⟩, -⟩ | ⟨-, ⟨-, Ξ, hG, ht⟩ | ⟨h, -⟩⟩
  · exact absurd hR (noread top Ξ)
  · have hΞ : Ξ = Ξ' := by
      rcases hG.1 _ hp₁ f₁ with h1 | h1
      · exact h1.symm.trans (top _ hp₁ f₁)
      rcases hG.1 _ hp₂ f₂ with h2 | h2
      · exact h2.symm.trans (top _ hp₂ f₂)
      exfalso
      unfold Right row at h1 h2
      rw [top _ hp₁ f₁] at h1
      rw [top _ hp₂ f₂] at h2
      rcases gap with h | h <;> linarith
    subst hΞ
    have hO : ∀ {b₁ : ℝ} {p : ℝ × ℝ}, Base n b₁ → Reach n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) b₁ Ξ p →
        SideOK n (palette col) Q b₁ p Ξ := fun h1 h =>
      ⟨fun q hq hqf _ => .inl (top q hq hqf), (side h1 h).1, (side h1 h).2.2⟩
    rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
    · exact fin (serve n1 Ξ (hO hb' hR) ht)
    · refine absurd ?_ h
      rw [Ready, hT]
      exact ⟨hO hb' hR, fun b₁ h1 _ l₁ hl₁ h3 => hO h1 (hI.2.2 b₁ h1 l₁ (Finset.mem_insert_of_mem hl₁) h3)⟩
  · refine absurd ⟨fun ⟨Ξ, hR⟩ => noread top Ξ hR, Ξ', fun q hq hqf => .inl (top q hq hqf), p₁, hp₁, f₁, fun h => ?_⟩ h
    have a := top _ hp₁ f₁
    have a' := r1 _ hp₁
    unfold Right row at h; linarith

/-- **A leader outside its base does not come inside** in one *Look*. -/
theorem outside_look (hn : 5 ≤ n) (hl : Leads x b l) (h0 : b ≠ 0) (hin : 0 < offs b (x l).1) (hL : Look col x l z) :
    0 ≤ offs b z.1 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  suffices h : 0 ≤ offs b t.1 by
    rw [SevenLevels.offs_part h0]; exact Settle.le_mix b0 b1 hin.le h
  have out : ∀ a : ℝ, 0 ≤ a → 0 ≤ offs b (b + outward σ b (x l).1 * a) := fun a ha => by
    rw [offs_sign h0]; unfold outward; rw [ite_eq_right h0]
    rcases sign_cases h0 with h | h <;> rw [h] <;> linarith
  rcases hs with ⟨-, H, -, ht⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · rw [ht, wide_unique hn hb' hl.1 hw' hl.2, offs_sign h0, sub_self, mul_zero]
  · rcases ht with ⟨hu, -⟩ | ⟨-, rfl⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact hin.le
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨⟨c, hcK, hS⟩, -⟩ | ⟨-, w, -, hB⟩
  · refine absurd ?_ (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').2
    unfold Three.Outside
    rw [ite_eq_right h0, ← offs_sign h0]; exact hin
  · rcases hB with ⟨-, ⟨-, l', -, -, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ <;> rw [ht]
    · exact hin.le
    · exact hin.le
    · rw [div_eq_mul_inv]; exact out _ (by norm_num)
    · exact out _ (by norm_num)
    · rw [div_eq_mul_inv]; exact out _ (by norm_num)
    · exact hin.le

/-- **A leader that is `κ + 1` below some follower does not rise**: its view is neither sound nor a homecoming. -/
theorem lost_look (hl : Leads x b l) (hi : Inner n (x i).1) (h : (x l).2 + (palette col).card + 1 ≤ (x i).2)
    (hL : Look col x l z) : z.2 ≤ (x l).2 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hil : i ≠ l := fun h => SevenSpan.not_lead hi (h ▸ hl)
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  suffices h : t.2 ≤ 0 by unfold partWay; simp only; nlinarith
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · exfalso
    obtain ⟨h1, h2, -⟩ := (SevenSpan.home_iff (SevenSpan.pts_iff hQ)).1 hH
    obtain ⟨⟨h3, -⟩, h4⟩ := h2 b l hl
    linarith [h1 i hi]
  · rcases ht with ⟨hu, -⟩ | ⟨-, rfl⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact le_rfl
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  rcases ht with ⟨⟨c, hcK, hS⟩, -⟩ | ⟨-, w, -, hB⟩
  · have := sound_low hS hb' (Finset.mem_insert_self _ _) hw' (Finset.mem_insert_of_mem (hQ.mem hil)) hi
    change (x i).2 - (x l).2 < 0 + ((palette col).card : ℝ) + 1 at this
    linarith
  · rcases hB with ⟨-, ⟨-, l', -, ⟨_, -, -, -, -, h3, -⟩, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨h3, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ <;>
      rw [ht] <;> simp only <;> linarith

end look
/-! ## The state before the first time over a follower -/

section state

variable {n : ℕ} {x y : Fin n → ℝ × ℝ} {b κ E D : ℝ} {l q g : Fin n}

/-- Place and target of `j` are not below `D`. -/
def Above (D : ℝ) (x y : Fin n → ℝ × ℝ) (j : Fin n) : Prop := D ≤ (x j).2 ∧ D ≤ (y j).2

theorem Above.mono {D' : ℝ} {j : Fin n} (h : Above D x y j) (hD : D' ≤ D) : Above D' x y j := ⟨hD.trans h.1, hD.trans h.2⟩

/-- The leader is on the inner side with a way that does not lead back. -/
def Inward (b : ℝ) (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop := offs b (x l).1 ≤ 0 ∧ offs b (y l).1 ≤ offs b (x l).1

/-- **The state while the leader `l` is over no follower.**  `q` is the nearest follower of its half, `g` another one, `E` the abscissa of the signal
for `q` and the last rank.  Before a call of `q` or `g`: both are above `D`.  After a call of `g` only: `g` has lost at most `κ + 1/2`, and `l` is on its way
inside.  After a call of `q`: `l` is past the columns of all other followers, and `q` has lost at most `2 κ + 1`.  Or `l` is lost, `κ + 1` below `q`. -/
def Inv (b κ E D : ℝ) (l q g : Fin n) (x y : Fin n → ℝ × ℝ) : Prop :=
  (x q).2 - (κ + 1) ≤ (y q).2 ∧
    ((Above D x y q ∧ Above D x y g ∧ ((0 ≤ offs b (x l).1 ∧ 0 ≤ offs b (y l).1) ∨ Inward b x y l)) ∨
      (Above D x y q ∧ Above (D - (κ + 1 / 2)) x y g ∧ Inward b x y l ∧ offs b (x l).1 < 0) ∨
      (Above (D - (2 * κ + 1)) x y q ∧ Above (D - (κ + 1 / 2)) x y g ∧ Inward b x y l ∧ offs b (x l).1 ≤ E) ∨
      (Above (D - (2 * κ + 1)) x y q ∧ Above (D - (κ + 1 / 2)) x y g ∧
        ∃ h, ((x l).2 ≤ h ∧ (y l).2 ≤ h) ∧ Above (h + κ + 1) x y q))

/-- In every case the two followers have lost no more than this. -/
theorem Inv.above (hκ : 0 ≤ κ) (h : Inv b κ E D l q g x y) : Above (D - (2 * κ + 1)) x y q ∧ Above (D - (κ + 1 / 2)) x y g := by
  rcases h.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact ⟨h1.mono (by linarith), h2.mono (by linarith)⟩
  · exact ⟨h1.mono (by linarith), h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

theorem Inv.mono {D' : ℝ} (h : Inv b κ E D l q g x y) (hD : D' ≤ D) : Inv b κ E D' l q g x y := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1.mono hD, h2.mono hD, h3⟩
  · exact .inr (.inl ⟨h1.mono hD, h2.mono (by linarith), h3⟩)
  · exact .inr (.inr (.inl ⟨h1.mono (by linarith), h2.mono (by linarith), h3⟩))
  · exact .inr (.inr (.inr ⟨h1.mono (by linarith), h2.mono (by linarith), h3⟩))

/-- A robot that advances keeps the state. -/
theorem Inv.move (h0 : b ≠ 0) (hκ : 0 ≤ κ) (h : Inv b κ E D l q g x y) {x' : Fin n → ℝ × ℝ} {i : Fin n} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hj : ∀ j, j ≠ i → x' j = x j) : Inv b κ E D l q g x' y := by
  have ab : ∀ {D j}, Above D x y j → Above D x' y j := fun {D j} h => by
    refine ⟨?_, h.2⟩
    by_cases h1 : j = i
    · subst h1; rw [hi]; exact Settle.le_mix b0 b1 h.1 h.2
    · rw [hj j h1]; exact h.1
  have way : Inward b x y l → Inward b x' y l ∧ offs b (x' l).1 ≤ offs b (x l).1 := fun ⟨h1, h2⟩ => by
    by_cases h3 : l = i
    · subst h3
      have a : offs b (x' l).1 = offs b (x l).1 + β * (offs b (y l).1 - offs b (x l).1) := by rw [hi, SevenLevels.offs_part h0]
      have a1 : offs b (x' l).1 ≤ offs b (x l).1 := by rw [a]; nlinarith
      exact ⟨⟨a1.trans h1, by rw [a]; exact Settle.le_mix b0 b1 h2 le_rfl⟩, a1⟩
    · unfold Inward; rw [hj l h3]; exact ⟨⟨h1, h2⟩, le_rfl⟩
  refine ⟨?_, ?_⟩
  · by_cases h1 : q = i
    · subst h1; rw [hi]
      have a : (partWay (x q) (y q) β).2 = (x q).2 + β * ((y q).2 - (x q).2) := rfl
      rw [a]; nlinarith [h.1, mul_nonneg b0 hκ]
    · rw [hj q h1]; exact h.1
  rcases h.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, v, ⟨h3, h4⟩, h5⟩
  · refine .inl ⟨ab h1, ab h2, h3.imp (fun ⟨a1, a2⟩ => ⟨?_, a2⟩) fun h => (way h).1⟩
    by_cases h4 : l = i
    · subst h4; rw [hi, SevenLevels.offs_part h0]; exact Settle.le_mix b0 b1 a1 a2
    · rw [hj l h4]; exact a1
  · exact .inr (.inl ⟨ab h1, ab h2, (way h3).1, (way h3).2.trans_lt h4⟩)
  · exact .inr (.inr (.inl ⟨ab h1, ab h2, (way h3).1, (way h3).2.trans h4⟩))
  · refine .inr (.inr (.inr ⟨ab h1, ab h2, v, ⟨?_, h4⟩, ab h5⟩))
    by_cases h6 : l = i
    · subst h6; rw [hi]; exact Settle.mix_le b0 b1 h3 h4
    · rw [hj l h6]; exact h3

end state

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The leader `l` is over some follower** at time `t`: its place and its target are more than `3/4` above the place of this follower.  Every low pair
(`SevenLowWide.Low`) is of this kind; the converse fails only while the target of the follower is above its place. -/
def Over (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (plc r α c t f).2 + 3 / 4 < (plc r α c t l).2 ∧ (plc r α c t f).2 + 3 / 4 < (tgt r α c t l).2

theorem over_of_low {l f : Fin w.1.n} {t : ℕ} (hf : Inner w.1.n (plc r α c t f).1) (h : Low (plc r α c t) (tgt r α c t) f l) :
    Over r α c l t := ⟨f, hf, h.2⟩

/-- The least abscissa of a signal for the nearest follower `q`, seen from the base (it is negative, and it is that of the last rank). -/
def edge (w : SepWorld) (b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (q : Fin w.1.n) : ℝ :=
  offs b (sig w.1.n (palette w.1.col).card b 0 ((e q : ℕ) - half w.1.n) (palette w.1.col).card).1

/-- By how much a last phase at time `t` lowers the bound for `j`. -/
def drop (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (j : Fin w.1.n) (t : ℕ) : ℝ := if Lowered r α c j t then 1 / 2 else 0

theorem drop_nonneg (j : Fin w.1.n) (t : ℕ) : 0 ≤ drop r α c j t := by unfold drop; split_ifs <;> norm_num

variable (hδ : 0 < δ) (hF : Framed α c (r.posAt 0) (aimAt r 0)) {b : ℝ} (h0 : b ≠ 0) {q g l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  (D : SevenSeen.Team r α c e)

include D in
/-- **The bound `κ + 1/2` of one new target**, and no leader is `κ + 1` below a follower when it is given. -/
theorem new_bound {t : ℕ} {i : Fin w.1.n} (hW : ¬ SevenSpan.Complete r α c t) (hi : Inner w.1.n (plc r α c t i).1) (hN : New r α c i t) :
    (plc r α c t i).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (t + 1) i).2 ∧
      ∀ b l, Leads (plc r α c t) b l → ∀ j, Inner w.1.n (plc r α c t j).1 →
        (plc r α c t j).2 < (plc r α c t l).2 + (palette w.1.col).card + 1 := by
  obtain ⟨h1, -, hS⟩ := D.look (SevenSeen.looks_of_new D.adm fun h' => hN (by unfold tgt shape; rw [h']))
  rcases SevenTrueBreaks.foll_look hi hS hW with h | ⟨h, h2, -⟩
  · exact absurd (h.trans h1.symm) hN
  · exact ⟨h2.1, fun b l hl => (h b l hl).2⟩

include hδ hF h0 D

/-- **One step of the state**: `B` falls only by `1/2` when a last phase lowers `q` or `g`. -/
theorem inv_step {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hgq : g ≠ q)
    (hq : Inner w.1.n (plc r α c t q).1) (hqo : Own b (plc r α c t q).1) (hq1 : |(plc r α c t q).1 - b| = 1)
    (hg : Inner w.1.n (plc r α c t g).1) (hgo : Own b (plc r α c t g).1) (hO : New r α c l t → ¬ Over r α c l t)
    (I : Inv b (palette w.1.col).card (edge w b e q) B l q g (plc r α c t) (tgt r α c t)) :
    Inv b (palette w.1.col).card (edge w b e q) (B - (drop r α c q t + drop r α c g t)) l q g (plc r α c (t + 1)) (tgt r α c (t + 1)) := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have dq := drop_nonneg (r := r) (α := α) (c := c) q t
  have dg := drop_nonneg (r := r) (α := α) (c := c) g t
  have hlq : l ≠ q := fun h => SevenSpan.not_lead hq (h ▸ hl)
  have hlg : l ≠ g := fun h => SevenSpan.not_lead hg (h ▸ hl)
  have K1 : 1 ≤ (palette w.1.col).card := (rk_pos (mem_palette w.1.col q)).trans (rk_le _ _)
  -- the columns
  have cq := col_of (he t) hq
  have cg := col_of (he t) hg
  obtain ⟨i₁, i1, i2, i3, i4⟩ := sig_offs (κ := (palette w.1.col).card) hl.1 h0 ⟨e q, (e q).isLt, rfl⟩ (cq ▸ hqo) (cq ▸ hq.foll)
  obtain ⟨i₂, j1, j2, j3, j4⟩ := sig_offs (κ := (palette w.1.col).card) hl.1 h0 ⟨e g, (e g).isLt, rfl⟩ (cg ▸ hgo) (cg ▸ hg.foll)
  have one : i₁ = 1 := by
    rw [cq, i3] at hq1
    have : |b - Real.sign b * (i₁ : ℝ) - b| = i₁ := by
      have h0' : (0 : ℝ) ≤ i₁ := Nat.cast_nonneg _
      rcases sign_cases h0 with h | h <;> rw [h]
      · rw [show b - 1 * (i₁ : ℝ) - b = -i₁ by ring, abs_neg, abs_of_nonneg h0']
      · rw [show b - -1 * (i₁ : ℝ) - b = i₁ by ring, abs_of_nonneg h0']
    rw [this] at hq1; exact_mod_cast hq1
  subst one
  have far : 1 < i₂ := lt_of_le_of_ne j1 fun h => by
    subst h
    have : ((e g : ℕ) : ℝ) = (e q : ℕ) := by linarith
    exact hgq (e.injective (Fin.ext (by exact_mod_cast this)))
  have edge_q : ∀ k Ξ, 1 ≤ k → k ≤ (palette w.1.col).card →
      offs b (sig w.1.n (palette w.1.col).card b Ξ ((e q : ℕ) - half w.1.n) k).1 ≤ edge w b e q := fun k Ξ k1 k2 => by
    unfold edge; rw [i4 k Ξ k1 k2, i4 _ 0 K1 le_rfl]
    linarith [(cos_order le_rfl le_rfl i2 k1 k2 K1 le_rfl (.inr ⟨rfl, k2⟩)).1]
  have edge_g : ∀ k Ξ, 1 ≤ k → k ≤ (palette w.1.col).card →
      edge w b e q < offs b (sig w.1.n (palette w.1.col).card b Ξ ((e g : ℕ) - half w.1.n) k).1 := fun k Ξ k1 k2 => by
    unfold edge; rw [j4 k Ξ k1 k2, i4 _ 0 K1 le_rfl]
    linarith [(cos_order le_rfl j1 j2 K1 le_rfl k1 k2 (.inl far)).2 far]
  have edge0 : edge w b e q < 0 := (edge_g 1 0 le_rfl K1).trans
    (SevenLowWide.sig_inside hl.1 h0 ⟨e g, (e g).isLt, rfl⟩ (cg ▸ hgo) (cg ▸ hg.foll) le_rfl K1)
  rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
    ⟨hx, hy⟩ | ⟨i, β, b0, b1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hK⟩
  · rw [hx, hy]; exact I.mono (by linarith)
  · rw [hy]; exact (I.move h0 hκ b0 b1 hi hj).mono (by linarith)
  rw [hx]
  by_cases hN : New r α c i t
  swap
  · have : tgt r α c (t + 1) = tgt r α c t := funext fun j => by
      by_cases h : j = i
      · rw [h]; exact not_not.1 hN
      · exact hj j h
    rw [this]; exact I.mono (by linarith)
  -- the leader looks
  by_cases hil : i = l
  · subst hil
    have hno : ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t i).2 ≤ (plc r α c t f).2 + 3 / 4 := fun f hf => by
      by_contra h
      exact hO hN ⟨f, hf, not_le.1 h, by rw [hi]; exact not_le.1 h⟩
    have aq : ∀ {B}, Above B (plc r α c t) (tgt r α c t) q → Above B (plc r α c t) (tgt r α c (t + 1)) q := fun h =>
      ⟨h.1, by rw [hj q hlq.symm]; exact h.2⟩
    have ag : ∀ {B}, Above B (plc r α c t) (tgt r α c t) g → Above B (plc r α c t) (tgt r α c (t + 1)) g := fun h =>
      ⟨h.1, by rw [hj g hlg.symm]; exact h.2⟩
    refine Inv.mono (D' := B - (drop r α c q t + drop r α c g t)) (D := B) ⟨by rw [hj q hlq.symm]; exact I.1, ?_⟩ (by linarith)
    have deep : Above (B - (2 * (palette w.1.col).card + 1)) (plc r α c t) (tgt r α c t) q →
        Above (B - ((palette w.1.col).card + 1 / 2)) (plc r α c t) (tgt r α c t) g →
        ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∧ ∀ f, Inner w.1.n (plc r α c t f).1 →
          (plc r α c t i).2 + (2 * (palette w.1.col).card + 2) ≤ (plc r α c t f).2) →
        Above (B - (2 * (palette w.1.col).card + 1)) (plc r α c t) (tgt r α c (t + 1)) q ∧
          Above (B - ((palette w.1.col).card + 1 / 2)) (plc r α c t) (tgt r α c (t + 1)) g ∧
          ∃ h, ((plc r α c t i).2 ≤ h ∧ (tgt r α c (t + 1) i).2 ≤ h) ∧
            Above (h + (palette w.1.col).card + 1) (plc r α c t) (tgt r α c (t + 1)) q := fun h1 h2 ⟨h3, h4⟩ =>
      ⟨aq h1, ag h2, (plc r α c t i).2, ⟨le_rfl, h3.le⟩, aq ⟨by linarith [h4 q hq], by linarith [h4 q hq, I.1]⟩⟩
    rcases I.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, v, ⟨h3, h4⟩, h5⟩
    · rcases lt_trichotomy (offs b (plc r α c t i).1) 0 with h | h | h
      · rcases inside_look D.n5 (he t) hl h0 h hno hK with a | a
        · exact .inl ⟨aq h1, ag h2, .inr ⟨h.le, a⟩⟩
        · exact .inr (.inr (.inr (deep (h1.mono (by linarith)) (h2.mono (by linarith)) a)))
      · refine .inl ⟨aq h1, ag h2, ?_⟩
        rcases le_or_gt 0 (offs b (tgt r α c (t + 1) i).1) with a | a
        · exact .inl ⟨h.ge, a⟩
        · exact .inr ⟨h.le, by rw [h]; exact a.le⟩
      · exact .inl ⟨aq h1, ag h2, .inl ⟨h.le, outside_look D.n5 hl h0 h hK⟩⟩
    · rcases inside_look D.n5 (he t) hl h0 h4 hno hK with a | a
      · exact .inr (.inl ⟨aq h1, ag h2, ⟨h3.1, a⟩, h4⟩)
      · exact .inr (.inr (.inr (deep (h1.mono (by linarith)) h2 a)))
    · rcases inside_look D.n5 (he t) hl h0 (h4.trans_lt edge0) hno hK with a | a
      · exact .inr (.inr (.inl ⟨aq h1, ag h2, ⟨h3.1, a⟩, h4⟩))
      · exact .inr (.inr (.inr (deep h1 h2 a)))
    · refine .inr (.inr (.inr ⟨aq h1, ag h2, v, ⟨h3, ?_⟩, aq h5⟩))
      exact (lost_look hl hq (by linarith [h5.1]) hK).trans h3
  -- a follower, or the other leader
  have li : tgt r α c (t + 1) l = tgt r α c t l := hj l (Ne.symm hil)
  have way : Inward b (plc r α c t) (tgt r α c t) l → Inward b (plc r α c t) (tgt r α c (t + 1)) l := fun h => by
    unfold Inward; rw [li]; exact h
  have keep : i ≠ q → i ≠ g → Inv b (palette w.1.col).card (edge w b e q) (B - (drop r α c q t + drop r α c g t)) l q g
      (plc r α c t) (tgt r α c (t + 1)) := fun h1 h2 => by
    refine Inv.mono (D := B) ?_ (by linarith)
    unfold Inv Above Inward
    rw [hj q (Ne.symm h1), hj g (Ne.symm h2), li]
    exact I
  by_cases hiq : i = q
  · subst hiq
    obtain ⟨n1, n2⟩ := new_bound D hW hq hN
    have J : (plc r α c t i).2 - ((palette w.1.col).card + 1) ≤ (tgt r α c (t + 1) i).2 := by linarith
    have nl : ¬ ∃ h, ((plc r α c t l).2 ≤ h ∧ (tgt r α c t l).2 ≤ h) ∧ Above (h + (palette w.1.col).card + 1) (plc r α c t) (tgt r α c t) i :=
      fun ⟨h, h1, h2⟩ => by linarith [n2 b l hl i hq, h1.1, h2.1]
    have ag : ∀ {B}, Above B (plc r α c t) (tgt r α c t) g → Above B (plc r α c t) (tgt r α c (t + 1)) g := fun h =>
      ⟨h.1, by rw [hj g hgq]; exact h.2⟩
    rcases SevenAfterPhase.follower_new hδ D.adm D.n5 D.two hF h0 he hW hl hq hqo hN with ⟨hA, h1⟩ | ⟨Ξ, k, k1, k2, hs, hgood, hz⟩
    · -- a last phase
      have on : offs b (plc r α c t l).1 = 0 := by rw [hA b l hl, offs_sign h0, sub_self, mul_zero]
      rcases I.2 with ⟨a1, a2, a3⟩ | ⟨-, -, -, a4⟩ | ⟨-, -, -, a4⟩ | ⟨-, -, a4⟩
      · refine ⟨J, .inl ⟨⟨by linarith [a1.1], ?_⟩, (ag a2).mono (by linarith), a3.imp (fun h => ⟨h.1, by rw [li]; exact h.2⟩) way⟩⟩
        rcases le_or_gt (plc r α c t i).2 (tgt r α c (t + 1) i).2 with h | h
        · linarith [a1.1]
        · have : drop r α c i t = 1 / 2 := by unfold drop; exact ite_eq_left ⟨hN, hA, h⟩
          linarith [a1.1]
      · linarith
      · linarith
      · exact absurd a4 nl
    · -- a call
      have ins := SevenLowWide.sig_inside (Ξ := Ξ) hl.1 h0 ⟨e i, (e i).isLt, rfl⟩ (cq ▸ hqo) (cq ▸ hq.foll) k1 k2
      have hE := edge_q k Ξ k1 k2
      rw [← hs] at ins hE
      have hin : Inward b (plc r α c t) (tgt r α c t) l := by
        rcases I.2 with ⟨-, -, h | h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h⟩
        · linarith [h.1]
        · exact h
        · exact h
        · exact h
        · exact absurd h nl
      obtain ⟨u1, u2⟩ := I.above hκ
      have hΞ : (plc r α c t g).2 ≤ Ξ := by
        rcases hgood g hgq hg hgo with h | h
        · exact h.le
        · rw [h]; unfold row; linarith [Nat.cast_nonneg (α := ℝ) (rk (palette w.1.col) (w.1.col g))]
      have kk : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
      refine ⟨J, .inr (.inr (.inl ⟨⟨by linarith [u1.1], ?_⟩, (ag u2).mono (by linarith), way hin, hE⟩))⟩
      unfold row at hz
      linarith [u2.1]
  by_cases hig : i = g
  · subst hig
    obtain ⟨-, n2⟩ := new_bound D hW hg hN
    have J : (plc r α c t q).2 - ((palette w.1.col).card + 1) ≤ (tgt r α c (t + 1) q).2 := by rw [hj q (Ne.symm hiq)]; exact I.1
    have nl : ¬ ∃ h, ((plc r α c t l).2 ≤ h ∧ (tgt r α c t l).2 ≤ h) ∧ Above (h + (palette w.1.col).card + 1) (plc r α c t) (tgt r α c t) q :=
      fun ⟨h, h1, h2⟩ => by linarith [n2 b l hl q hq, h1.1, h2.1]
    have aq : ∀ {B}, Above B (plc r α c t) (tgt r α c t) q → Above B (plc r α c t) (tgt r α c (t + 1)) q := fun h =>
      ⟨h.1, by rw [hj q (Ne.symm hiq)]; exact h.2⟩
    rcases SevenAfterPhase.follower_new hδ D.adm D.n5 D.two hF h0 he hW hl hg hgo hN with ⟨hA, h1⟩ | ⟨Ξ, k, k1, k2, hs, hgood, hz⟩
    · have on : offs b (plc r α c t l).1 = 0 := by rw [hA b l hl, offs_sign h0, sub_self, mul_zero]
      rcases I.2 with ⟨a1, a2, a3⟩ | ⟨-, -, -, a4⟩ | ⟨-, -, -, a4⟩ | ⟨-, -, a4⟩
      · refine ⟨J, .inl ⟨(aq a1).mono (by linarith), ⟨by linarith [a2.1], ?_⟩, a3.imp (fun h => ⟨h.1, by rw [li]; exact h.2⟩) way⟩⟩
        rcases le_or_gt (plc r α c t i).2 (tgt r α c (t + 1) i).2 with h | h
        · linarith [a2.1]
        · have : drop r α c i t = 1 / 2 := by unfold drop; exact ite_eq_left ⟨hN, hA, h⟩
          linarith [a2.1]
      · linarith
      · linarith
      · exact absurd a4 nl
    · have ins := SevenLowWide.sig_inside (Ξ := Ξ) hl.1 h0 ⟨e i, (e i).isLt, rfl⟩ (cg ▸ hgo) (cg ▸ hg.foll) k1 k2
      have hE := edge_g k Ξ k1 k2
      rw [← hs] at ins hE
      have hin : Above B (plc r α c t) (tgt r α c t) q ∧ Inward b (plc r α c t) (tgt r α c t) l := by
        rcases I.2 with ⟨h', -, h | h⟩ | ⟨h', -, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩
        · linarith [h.1]
        · exact ⟨h', h⟩
        · exact ⟨h', h⟩
        · linarith
        · exact absurd h nl
      obtain ⟨-, u2⟩ := I.above hκ
      have hΞ : (plc r α c t q).2 ≤ Ξ := by
        rcases hgood q (Ne.symm hgq) hq hqo with h | h
        · exact h.le
        · rw [h]; unfold row; linarith [Nat.cast_nonneg (α := ℝ) (rk (palette w.1.col) (w.1.col q))]
      have kk : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
      refine ⟨J, .inr (.inl ⟨(aq hin.1).mono (by linarith), ⟨by linarith [u2.1], ?_⟩, way hin.2, ins⟩)⟩
      unfold row at hz
      linarith [hin.1.1]
  · exact keep hiq hig

/-- **The state on a run**: as long as `l` takes no new target over a follower, `B` falls only by `1/2` for each last phase that lowers `q` or `g`. -/
theorem inv_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hgq : g ≠ q) (hq : Inner w.1.n (plc r α c s q).1) (hqo : Own b (plc r α c s q).1)
    (hq1 : |(plc r α c s q).1 - b| = 1) (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (I : Inv b (palette w.1.col).card (edge w b e q) B l q g (plc r α c s) (tgt r α c s)) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ (New r α c l u ∧ Over r α c l u)) →
      Inv b (palette w.1.col).card (edge w b e q) (B - (lows r α c q s t + lows r α c g s t : ℝ) / 2) l q g (plc r α c t) (tgt r α c t) := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; simpa [lows] using I
  | succ t ht ih =>
    intro hE
    have I' := ih fun u h1 h2 => hE u h1 (h2.trans t.lt_succ_self)
    obtain ⟨hW, hO⟩ := hE t ht t.lt_succ_self
    have hq' := D.inner t hq
    have hg' := D.inner t hg
    have eq : (plc r α c t q).1 = (plc r α c s q).1 := by rw [col_of (he t) hq', col_of (he s) hq]
    have eg : (plc r α c t g).1 = (plc r α c s g).1 := by rw [col_of (he t) hg', col_of (he s) hg]
    have a := inv_step hδ hF h0 D hW (SevenSpan.lead_same D.n5 (he s) (he t) hl) hgq hq' (eq ▸ hqo) (eq ▸ hq1) hg' (eg ▸ hgo)
      (fun h1 h2 => hO ⟨h1, h2⟩) I'
    have cl : ∀ j, (lows r α c j s (t + 1) : ℝ) = lows r α c j s t + 2 * drop r α c j t := fun j => by
      have : lows r α c j s (t + 1) = lows r α c j s t + if Lowered r α c j t then 1 else 0 := SevenAfterPhase.count_succ _ ht
      rw [this]; unfold drop; split_ifs <;> norm_num
    rw [cl q, cl g]
    exact a.mono (by linarith)

omit h0 in
/-- A place stays above a bound of place and target. -/
theorem place_step {t : ℕ} {B : ℝ} {j : Fin w.1.n} (h : Above B (plc r α c t) (tgt r α c t) j) : B ≤ (plc r α c (t + 1) j).2 := by
  rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
    ⟨hx, -⟩ | ⟨i, β, b0, b1, hi, hj, -⟩ | ⟨i, -, hx, -⟩
  · rw [hx]; exact h.1
  · by_cases h1 : j = i
    · subst h1; rw [hi]; exact Settle.le_mix b0 b1 h.1 h.2
    · rw [hj j h1]; exact h.1
  · rw [hx]; exact h.1

omit h0 in
/-- Only one robot gets a new target at a time. -/
theorem one_new {t : ℕ} {i j : Fin w.1.n} (h : New r α c i t) (hj : j ≠ i) : tgt r α c (t + 1) j = tgt r α c t j := by
  rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
    ⟨-, hy⟩ | ⟨-, -, -, -, -, -, hy⟩ | ⟨i', -, -, hy, -⟩
  · exact absurd (congrFun hy i) h
  · exact absurd (congrFun hy i) h
  · by_cases h1 : i = i'
    · subst h1; exact hy j hj
    · exact absurd (hy i h1) h

/-- **The floor for all followers of both halves**, up to the first time at which `l` takes a new target over a follower: places and targets stay
above `B - (2 κ + 1) - M/2`. -/
theorem all_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hgq : g ≠ q) (hq : Inner w.1.n (plc r α c s q).1) (hqo : Own b (plc r α c s q).1)
    (hq1 : |(plc r α c s q).1 - b| = 1) (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (I : Inv b (palette w.1.col).card (edge w b e q) B l q g (plc r α c s) (tgt r α c s))
    (hA : ∀ j, Inner w.1.n (plc r α c s j).1 → Above B (plc r α c s) (tgt r α c s) j) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ (New r α c l u ∧ Over r α c l u)) →
      ∀ j, Inner w.1.n (plc r α c s j).1 →
        Above (B - (2 * (palette w.1.col).card + 1 + (lows r α c q s t + lows r α c g s t : ℝ) / 2)) (plc r α c t) (tgt r α c t) j := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ j hj => (hA j hj).mono (by have := Nat.cast_nonneg (α := ℝ) (lows r α c q s s); have := Nat.cast_nonneg (α := ℝ) (lows r α c g s s); linarith)
  | succ t ht ih =>
    intro hE j hj
    have hE' := fun u h1 (h2 : u < t) => hE u h1 (h2.trans t.lt_succ_self)
    have a := ih hE' j hj
    have I0 := (inv_run hδ hF h0 D hl hgq hq hqo hq1 hg hgo I t ht hE').above hκ
    have I1 := (inv_run hδ hF h0 D hl hgq hq hqo hq1 hg hgo I (t + 1) (ht.trans t.le_succ) hE).above hκ
    have mo : ∀ i, (lows r α c i s t : ℝ) ≤ lows r α c i s (t + 1) := fun i => by
      have : lows r α c i s (t + 1) = lows r α c i s t + if Lowered r α c i t then 1 else 0 := SevenAfterPhase.count_succ _ ht
      rw [this]; push_cast; split_ifs <;> norm_num
    have m1 := mo q
    have m2 := mo g
    refine ⟨le_trans (by linarith) (place_step hδ hF D a), ?_⟩
    by_cases hN : New r α c j t
    swap
    · rw [show tgt r α c (t + 1) j = tgt r α c t j from not_not.1 hN]; exact le_trans (by linarith) a.2
    by_cases hjg : j = g
    · subst hjg; linarith [I1.2.2]
    have hg' := D.inner t hg
    have hj' := D.inner t hj
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette _ g)
    obtain ⟨Ξ, h | h⟩ := SevenSecondRound.level_run D.adm D.n5 (fun ho => h0 ((base_odd ho).1 hl.1)) D.two
      (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) (hE t ht t.lt_succ_self).1 hj' hN
    · obtain ⟨-, -, ⟨k, -, k2, hz⟩, -, hall⟩ := h
      have kk : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
      have : (plc r α c t g).2 ≤ Ξ := by
        rcases hall g (Ne.symm hjg) hg' with h | h | h
        · rw [h]; unfold row; linarith
        · exact h.1.le
        · exact h.2.1.le
      unfold row at hz
      linarith [I0.2.1]
    · obtain ⟨-, hz, hall⟩ := h
      have := (abs_le.1 (hall g (Ne.symm hjg) hg')).2
      unfold row at hz this
      linarith [I0.2.1]

omit h0 in
/-- **The target of a follower stays at most `κ + 1` below its place** if it is so once. -/
theorem shallow_run {s : ℕ} (hq : Inner w.1.n (plc r α c s q).1) (h : (plc r α c s q).2 - ((palette w.1.col).card + 1) ≤ (tgt r α c s q).2) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u) →
      (plc r α c t q).2 - ((palette w.1.col).card + 1) ≤ (tgt r α c t q).2 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hE
    have a := ih fun u h1 h2 => hE u h1 (h2.trans t.lt_succ_self)
    rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, b0, b1, hi, hj, hy⟩ | ⟨i, -, hx, -, -⟩
    · rw [hx, hy]; exact a
    · rw [hy]
      by_cases h1 : q = i
      · subst h1; rw [hi]
        have e1 : (partWay (plc r α c t q) (tgt r α c t q) β).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) := rfl
        rw [e1]; nlinarith [mul_nonneg b0 hκ]
      · rw [hj q h1]; exact a
    · rw [hx]
      by_cases hN : New r α c q t
      · linarith [(new_bound D (hE t ht t.lt_succ_self) (D.inner t hq) hN).1]
      · rw [show tgt r α c (t + 1) q = tgt r α c t q from not_not.1 hN]; exact a

end runs

/-- **The nearest follower of a half**, even `n`: the column next to the base. -/
theorem nearest {n : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {b : ℝ} (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hb : Base n b)
    (h0 : b ≠ 0) : ∃ q, Inner n (x q).1 ∧ Own b (x q).1 ∧ |(x q).1 - b| = 1 := by
  have ho : ¬ Odd n := fun ho => h0 ((base_odd ho).1 hb)
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have key : ∀ k : ℕ, (hk : k < n) → ¬ Base n ((k : ℝ) - half n) → Own b ((k : ℝ) - half n) → |((k : ℝ) - half n) - b| = 1 →
      ∃ q, Inner n (x q).1 ∧ Own b (x q).1 ∧ |(x q).1 - b| = 1 := fun k hk h1 h2 h3 => by
    have h4 := hc (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at h4
    have h5 : (x (e.symm ⟨k, hk⟩)).1 = (k : ℝ) - half n := (h4.resolve_left fun h => h1 h.1).2
    exact ⟨_, inner_of_fcol hn h1 h4, by rw [h5]; exact h2, by rw [h5]; exact h3⟩
  rcases (base_even ho).1 hb with rfl | rfl
  · refine key (n - 2) (by omega) ?_ ?_ ?_ <;> rw [Nat.cast_sub (by omega)]
    · rw [base_even ho, hh]; push_cast; rintro (h | h) <;> linarith
    · unfold Own; rw [hh]; push_cast; nlinarith
    · rw [hh]; push_cast; rw [show (n : ℝ) - 2 - (n - 1) / 2 - (n - 1) / 2 = -1 by ring]; norm_num
  · refine key 1 (by omega) ?_ ?_ ?_
    · rw [base_even ho, hh]; push_cast; rintro (h | h) <;> linarith
    · unfold Own; rw [hh]; push_cast; nlinarith
    · rw [hh]; push_cast; rw [show (1 : ℝ) - (n - 1) / 2 - -((n - 1) / 2) = 1 by ring]; norm_num

/-! ## Runs from a frame -/

section floors

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b B : ℝ} {f q g l h : Fin w.1.n} {s v t u : ℕ}

/-- The cells of the robots of a run from a frame, in the form of `SevenSeen.Team`. -/
theorem team (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : ∃ e, SevenSeen.Team r α c e := by
  obtain ⟨e, h⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  exact ⟨e, hr, hn, h2, fun t => SevenReturns.stay_run hr hn h2 h t t.zero_le⟩

/-- **No target of a follower is more than `κ + 1` below its place**, in a run from a frame, up to the first complete break: the run starts idle. -/
theorem shallow (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : SevenLevels.Before r α c t) (hq : Inner w.1.n (plc r α c t q).1) :
    (plc r α c t q).2 - ((palette w.1.col).card + 1) ≤ (tgt r α c t q).2 := by
  obtain ⟨e, T⟩ := team hδ hr hn h2 hF
  obtain ⟨hF0, h00⟩ := SevenFirstTargets.start_framed hr hn hF
  refine shallow_run hδ hF0 T (T.inner 0 hq) ?_ t t.zero_le fun u _ hu => (hB u hu).2
  have : tgt r α c 0 q = plc r α c 0 q := by unfold tgt plc shape; rw [h00]
  rw [this]
  linarith [Nat.cast_nonneg (α := ℝ) (palette w.1.col).card]

/-- **The floor from a leader on its base column.**  At time `v` the leader `l` stands on its base column, all places and targets of followers are at or above `D` (the premise on old targets).  As long as `l` takes no
new target over a follower, all places and targets of the followers of **both** halves stay at most `2 κ + 1 + M/2` below `D`; `M` counts the last phases that
lower the nearest follower `q` or one other follower `g` of the half. -/
theorem first_floor {D : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hvt : v ≤ t) (hB : SevenLevels.Before r α c t)
    (hl : Leads (plc r α c v) b l) (hx : (plc r α c v l).1 = b) (hgq : g ≠ q)
    (hq : Inner w.1.n (plc r α c v q).1) (hqo : Own b (plc r α c v q).1) (hq1 : |(plc r α c v q).1 - b| = 1)
    (hg : Inner w.1.n (plc r α c v g).1) (hgo : Own b (plc r α c v g).1)
    (hD : ∀ j, Inner w.1.n (plc r α c v j).1 → D ≤ (plc r α c v j).2 ∧ D ≤ (tgt r α c v j).2)
    (hE : ∀ u, v ≤ u → u < t → ¬ (New r α c l u ∧ Over r α c l u)) {j : Fin w.1.n} (hj : Inner w.1.n (plc r α c v j).1) :
    D - (2 * (palette w.1.col).card + 1 + (lows r α c q v t + lows r α c g v t : ℝ) / 2) ≤ (plc r α c t j).2 ∧
      D - (2 * (palette w.1.col).card + 1 + (lows r α c q v t + lows r α c g v t : ℝ) / 2) ≤ (tgt r α c t j).2 := by
  obtain ⟨e, T⟩ := team hδ hr hn h2 hF
  have on : offs b (plc r α c v l).1 = 0 := by rw [hx, offs_sign h0, sub_self, mul_zero]
  refine all_run hδ (SevenLevels.framed_run hr hn hF) h0 T hl hgq hq hqo hq1 hg hgo ⟨shallow hδ hr hn h2 hF (fun z hz => hB z (hz.trans_le hvt)) hq, .inl ⟨hD q hq, hD g hg, ?_⟩⟩ hD t hvt
    (fun u h1 h3 => ⟨(hB u h3).2, hE u h1 h3⟩) j hj
  rcases le_or_gt 0 (offs b (tgt r α c v l).1) with a | a
  · exact .inl ⟨on.ge, a⟩
  · exact .inr ⟨on.le, by rw [on]; exact a.le⟩

/-- **The followers when the leader is sunk or `f` is raised.**  In the runs of `SevenAfterPhase.phase_floor`, let `v` be the first time at which `l` is sunk to `f`
or `f` is raised, with a new target of some follower at a time `u ≥ v`, and let `B'` be `B` less the losses up to `v`.  **Premise on the targets that are
older than `s`**: at time `s` no target of a follower is more than `a` below the last row under `B'`, where `a ≥ κ + 1/2`.  Then at time `v + 1` the leader is on
its base column, and no place and no target of a follower is more than `a` below the last row under `B'`. -/
theorem at_exit {a B' : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsv : s ≤ v) (hvu : v ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hE : ∀ t, s ≤ t → t < v → ¬ Sunk r α c b l f t ∧ ¬ Raised r α c f t) (hX : Sunk r α c b l f v ∨ Raised r α c f v)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u)
    (hB' : B' = B - (calls r α c b l f s v * ((palette w.1.col).card - 1) + lows r α c f s v / 2))
    (ha : (palette w.1.col).card + 1 / 2 ≤ a)
    (hold : ∀ j, Inner w.1.n (plc r α c s j).1 → row B' (palette w.1.col).card - a ≤ (tgt r α c s j).2) :
    (plc r α c (v + 1) l).1 = b ∧ ∀ j, Inner w.1.n (plc r α c s j).1 →
      row B' (palette w.1.col).card - a ≤ (plc r α c (v + 1) j).2 ∧ row B' (palette w.1.col).card - a ≤ (tgt r α c (v + 1) j).2 := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, T⟩ := team hδ hr hn h2 hF
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => T.cells t
  have hodd : ¬ Odd w.1.n := fun ho => h0 ((base_odd ho).1 hl.1)
  have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
    exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
  have rj : ∀ j, (rk (palette w.1.col) (w.1.col j) : ℝ) ≤ (palette w.1.col).card := fun j => by exact_mod_cast rk_le _ _
  -- the targets up to `v`
  have old : ∀ t ≥ s, t ≤ v → ∀ j, Inner w.1.n (plc r α c s j).1 → row B' (palette w.1.col).card - a ≤ (tgt r α c t j).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hold
    | succ t ht ih =>
      intro htv j hj
      by_cases hNj : New r α c j t
      · rcases SevenAfterPhase.phase_floor hδ hr hn h2 hF h0 ht (fun z hz => hB z (by omega)) hl hin hf ho hlow hlB hfB (T.inner t hj) hNj with
          ⟨v', a1, a2, a3⟩ | h
        · exact absurd a3 (not_or.2 (hE v' a1 (by omega)))
        · have c1 : (calls r α c b l f s t : ℝ) ≤ calls r α c b l f s v := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))
          have c2 : (lows r α c f s t : ℝ) ≤ lows r α c f s v := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))
          rw [hB']; unfold row at h ⊢
          nlinarith
      · rw [show tgt r α c (t + 1) j = tgt r α c t j from not_not.1 hNj]; exact ih (by omega) j hj
  have hf' := T.inner v hf
  -- the places at `v`
  have pl : (plc r α c v l).1 = b ∧ plc r α c (v + 1) = plc r α c v ∧
      ∀ j, Inner w.1.n (plc r α c s j).1 → row B' (palette w.1.col).card - a ≤ (plc r α c v j).2 := by
    rcases hX with hS | hR
    · refine ⟨hS.2.1, (hS.1.look hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF0 v v.zero_le)).2.1, fun j hj => ?_⟩
      have rr := rj j
      have rf := rj f
      rcases (SevenAfterPhase.sunk_run hδ hr hn h2 hF h0 hsv hvu hB hl hin hf ho hlow hlB hfB hE hS hh hN hB').2 with ⟨Ξ, h1, h3⟩ | ⟨h1, h3⟩
      · have := (abs_le.1 (h3 j (T.inner v hj))).1
        unfold row at this ⊢; linarith
      · rcases h3 j (T.inner v hj) with h | h <;> rw [h] <;> unfold row at h1 ⊢ <;> linarith
    · have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF0 v v.zero_le
      have hW := (hB v (by omega)).2
      have hA := SevenSecondRound.raised_last hr hn hodd h2 hFr hW hf' hR
      obtain ⟨-, hx, hK⟩ := hR.1.look hr hn h2 hFr
      refine ⟨hA b l (SevenSpan.lead_same hn (he s) (he v) hl), hx, fun j hj => ?_⟩
      obtain ⟨⟨low, -⟩, -, i2⟩ := SevenAfterPhase.side_run hδ hr hn h2 hF0 h0 he hl hf ho hin hlow (.inl (.inl hlB)) hfB v hsv
        (fun t t1 t2 => ⟨(hB t (by omega)).2, hE t t1 t2⟩)
        fun t t1 t2 => SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hf hh hN t t1 (t2.trans hvu)
      rw [← hB'] at i2
      have fl := i2.trans low.1
      have rf := rj f
      have rr := rj j
      obtain ⟨Ξ, k, q1, -, h3, h4, -⟩ := SevenAfterPhase.follower_phase (he v) hf' hK hW hA fun h => by
        have := hR.2; rw [h] at this; exact lt_irrefl _ this
      have kk : (1 : ℝ) ≤ k := by exact_mod_cast q1
      have h5 := (abs_le.1 h4).2
      by_cases hjf : j = f
      · rw [hjf]; unfold row at fl ⊢; linarith
      · have := (abs_le.1 (h3 j hjf (T.inner v hj))).1
        unfold row at this h5 fl ⊢; linarith
  obtain ⟨p1, p2, p3⟩ := pl
  refine ⟨by rw [p2]; exact p1, fun j hj => ⟨by rw [p2]; exact p3 j hj, ?_⟩⟩
  rcases hX with hS | hR
  · rw [one_new hδ hF0 T hS.1 fun h => SevenSpan.not_lead (T.inner v hj) (h ▸ SevenSpan.lead_same hn (he s) (he v) hl)]
    exact old v hsv le_rfl j hj
  · by_cases hjf : j = f
    · rw [hjf]; exact (p3 f hf).trans hR.2.le
    · rw [one_new hδ hF0 T hR.1 hjf]; exact old v hsv le_rfl j hj

/-- **What follows when the leader is sunk or the low follower is raised** (item (1) of task 7256), even `n`.  The runs are those of `at_exit`, with its premise
on the targets older than `s` (`a`); `q` is the nearest follower of the half.  Let
`v < t ≤ u`, and let `l` take no new target over a follower between `v` and `t`.  With `L` for the last row under `B'` less `a + 2 κ + 1 + M/2`: at time `t` no place
and no target of a follower of either half is below `L`; and **if a follower `f'` is low for `l` at time `t`**, this pair satisfies the premises of `phase_floor` on
heights with the new level `L + 3/4`.  `M` counts the last phases after `v` that lower `q` or `g`. -/
theorem after_exit {a B' L : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsv : s ≤ v) (hvt : v < t) (htu : t ≤ u)
    (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hE : ∀ t, s ≤ t → t < v → ¬ Sunk r α c b l f t ∧ ¬ Raised r α c f t) (hX : Sunk r α c b l f v ∨ Raised r α c f v)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u)
    (hB' : B' = B - (calls r α c b l f s v * ((palette w.1.col).card - 1) + lows r α c f s v / 2))
    (ha : (palette w.1.col).card + 1 / 2 ≤ a)
    (hold : ∀ j, Inner w.1.n (plc r α c s j).1 → row B' (palette w.1.col).card - a ≤ (tgt r α c s j).2)
    (hgq : g ≠ q) (hq : Inner w.1.n (plc r α c s q).1) (hqo : Own b (plc r α c s q).1) (hq1 : |(plc r α c s q).1 - b| = 1)
    (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (hO : ∀ u', v < u' → u' < t → ¬ (New r α c l u' ∧ Over r α c l u'))
    (hL : L = row B' (palette w.1.col).card - (a + 2 * (palette w.1.col).card + 1 + (lows r α c q (v + 1) t + lows r α c g (v + 1) t : ℝ) / 2)) :
    (∀ j, Inner w.1.n (plc r α c s j).1 → L ≤ (plc r α c t j).2 ∧ L ≤ (tgt r α c t j).2) ∧
      ∀ f', Inner w.1.n (plc r α c s f').1 → Low (plc r α c t) (tgt r α c t) f' l →
        (L + 3 / 4 ≤ (plc r α c t l).2 ∧ L + 3 / 4 ≤ (tgt r α c t l).2) ∧
          row (L + 3 / 4) (rk (palette w.1.col) (w.1.col f')) ≤ (tgt r α c t f').2 := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, T⟩ := team hδ hr hn h2 hF
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => T.cells t
  obtain ⟨p1, p2⟩ := at_exit hδ hr hn h2 hF h0 hsv (hvt.le.trans htu) hB hl hin hf ho hlow hlB hfB hE hX hh hN hB' ha hold
  have cq : (plc r α c (v + 1) q).1 = (plc r α c s q).1 := by rw [col_of (he _) (T.inner _ hq), col_of (he s) hq]
  have cg : (plc r α c (v + 1) g).1 = (plc r α c s g).1 := by rw [col_of (he _) (T.inner _ hg), col_of (he s) hg]
  have all : ∀ j, Inner w.1.n (plc r α c s j).1 → L ≤ (plc r α c t j).2 ∧ L ≤ (tgt r α c t j).2 := fun j hj => by
    have := first_floor hδ hr hn h2 hF h0 (Nat.succ_le_of_lt hvt) (fun z hz => hB z (by omega)) (SevenSpan.lead_same hn (he s) (he _) hl) p1 hgq
      (T.inner _ hq) (cq ▸ hqo) (cq ▸ hq1) (T.inner _ hg) (cg ▸ hgo)
      (fun j hj => p2 j (T.inner s hj)) (fun z z1 z2 => hO z (by omega) z2) (T.inner (v + 1) hj)
    rw [hL]
    exact ⟨le_trans (by linarith) this.1, le_trans (by linarith) this.2⟩
  refine ⟨all, fun f' hf' low => ?_⟩
  obtain ⟨a1, a2⟩ := all f' hf'
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f') := by exact_mod_cast rk_pos (mem_palette _ f')
  exact ⟨⟨by linarith [low.2.1], by linarith [low.2.2]⟩, by unfold row; linarith⟩

/-- **The second round**: in the runs of `after_exit`, let `f'` be low for `l` at time `t`, in the half of `l`, with `l` not outside.  Then before `u` the leader was
sunk to `f'` or `f'` was raised, or the new target at time `u` has the floor of `phase_floor` with the level `L + 3/4`. -/
theorem next_floor {L : ℝ} {f' : Fin w.1.n} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (htu : t ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c t) b l) (hin : offs b (plc r α c t l).1 ≤ 0) (hf : Inner w.1.n (plc r α c t f').1)
    (ho : Own b (plc r α c t f').1) (hlow : Low (plc r α c t) (tgt r α c t) f' l)
    (hL : (L + 3 / 4 ≤ (plc r α c t l).2 ∧ L + 3 / 4 ≤ (tgt r α c t l).2) ∧
      row (L + 3 / 4) (rk (palette w.1.col) (w.1.col f')) ≤ (tgt r α c t f').2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v', t ≤ v' ∧ v' < u ∧ (Sunk r α c b l f' v' ∨ Raised r α c f' v')) ∨
      L - ((palette w.1.col).card + 1 / 4 + calls r α c b l f' t u * ((palette w.1.col).card - 1) + lows r α c f' t u / 2) ≤
        (tgt r α c (u + 1) h).2 := by
  refine (SevenAfterPhase.phase_floor hδ hr hn h2 hF h0 htu hB hl hin hf ho hlow hL.1 hL.2 hh hN).imp_right fun a => ?_
  unfold row at a; linarith

/-- The two followers of `after_exit` exist, in each half, for even `n`. -/
theorem two_followers (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hb : Base w.1.n b) (h0 : b ≠ 0) (s : ℕ) :
    ∃ q g, g ≠ q ∧ (Inner w.1.n (plc r α c s q).1 ∧ Own b (plc r α c s q).1 ∧ |(plc r α c s q).1 - b| = 1) ∧
      Inner w.1.n (plc r α c s g).1 ∧ Own b (plc r α c s g).1 := by
  obtain ⟨e, T⟩ := team hδ hr hn h2 hF
  obtain ⟨q, hq⟩ := nearest hn (T.cells s) hb h0
  obtain ⟨g, h1, h3⟩ := SevenSecondRound.mate hn (fun ho => h0 ((base_odd ho).1 hb)) (T.cells s) hb q
  exact ⟨q, g, h1, hq, h3⟩

end floors

end SevenAfterSunk

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
