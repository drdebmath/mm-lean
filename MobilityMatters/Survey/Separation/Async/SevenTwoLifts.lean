module

public import MobilityMatters.Survey.Separation.Async.SevenLateCrossing

@[expose] public section

/-!
# Seventh revision for `separation/async`: lifts in the other half never make a wrong signal, even `n ≥ 8`, any number of colours

Hub task 7274, which continues 7263 (`Async/SevenLateCrossing.lean`, item 2 of its list).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the
printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenLateCrossing.right_or_lifted` left, for four colours or more, the exit `Lifted`: a follower of the last colour in the other half is lifted twice by
last signals.  **This exit is removed here**: after eight epochs a signal is right, or a last signal of the *same* half was obeyed before it, for any number of colours.
`Lifted` as it is written is not refuted.  The search met it in runs from idle starts, where it does no harm; what is excluded is the climb that `barred` needed from it.
**`SevenSeen.InsideEnds`, `LateRight`, `LateRecent` and `LateServiceFirst` stay OPEN.**

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: late signals are right | `SevenLateSignals.LateRight` | **OPEN** |
| ours: the same after a recent last signal of the same half | `LateRecent` | **OPEN**, STATED ONLY |
| p. 188, LAST SIGNAL: a follower is lifted only in the row of a leader's colour | `RowLift`, `lift_rows` | PROVED, one *Look* (CONDITIONAL: no waiting view, no homecoming, all leaders on their base columns) |
| the same in a run | `lift_at` | PROVED (CONDITIONAL: `Pair`) |
| ours: two rows, each counted once | `climb_most` | PROVED (numbers only) |
| ours: all lifts together are at most `1/2` | `low_since` | PROVED (CONDITIONAL: `Pair`, the half of `l` only falls from the time `j` on) |
| ours: the other half excludes an older wrong signal | `clear` | PROVED (CONDITIONAL: `Pair`, `Unlifted`) |
| ours: every signal is right after 8 epochs without last signals of its half | `right` | PROVED (CONDITIONAL: `Pair`, `Unlifted`) |
| ours: after 8 epochs a signal is right, or a last signal of the same half came before | `right_or_own` | PROVED (CONDITIONAL: `Seen` and `Inside` on the stretch, as in `InsideEnds`; a start in a frame, `EAdmitted`, two colours or more) |
| ours: that last signal is in the last 8 epochs | `right_or_recent` | PROVED (CONDITIONAL: the same) |
| ours: `LateRight` is its case after a recent last signal of the same half | `lateRight_iff` | PROVED, no hypothesis |

`Pair` and `Unlifted` follow from `Seen` and `Inside` (`SevenSeenService.stretch`); in `Unlifted` no last signal of the half of `l` is allowed.

## Why the climb is impossible

Let `g` be a follower of the half of `l'`, and let the half of `l` only fall.  A last signal lifts `g` in the row of the colour that `g` takes for its own.

1. Below this row `g` calls its own leader `l'`, and it moves only if the reading is legitimate: then `l'` has the colour of the row.  The target is the row; it is `1/4` above the
   row only if `l` has this colour too.
2. On the row or above, `g` gets a higher target only if the other leader `l` waits for its last signal: then `l` has the colour of the row, and the target is `1/4` above it.
3. So there are at most two such rows, those of the colours of `l'` and `l` (`lift_rows`).  Readings only fall, so a second lift in one row ends no higher than the first.  Each
   row gives at most `1/4`, or `1/2` if it is one row (`climb_most`, `low_since`).
4. Between an older wrong signal under `Y'` and the last *Look* `a₀` of `l` before a wrong signal, `l` saw a final phase from its base column at a time `j`.  There `g`, of the last colour, has
   place and target at `Y' - R + 1/4` or lower, `R = κ + 1/2` (`SevenLateCrossing.barred`).  To wait on `X` at `a₀` it would have to rise by `11/12`.

Steps 1 and 2 also answer what `l'` does between two lifts: whether it goes down or stays, it can offer `g` no third row.

## Search

Random runs of the literal rules in exact arithmetic, about 5 CPU-minutes, before the proof.  This is evidence and no proof.

* From idle starts, (8,4) and (8,3): 24,829 lifts, none against `lift_rows`; no signal under a wrong reading.  `Lifted` was met 314 times with (8,4), in the epochs 1 to 10.  In the run that was
  looked at, a follower stopped on its way from its row to `1/4` above it is lifted again in the same row.
* From planted states, (8,4), (8,3) and (10,3): no lift against `lift_rows` either.
* No run met the full third case of `right_or_lifted`.  Control: the known homecoming of task 7160 is found again.

## What is left (a flat list)

1. **`LateRecent`**: a signal within eight epochs after a last signal of the same half, any number of colours (`Async/SevenLastThenSignal.lean`).
2. From `LateRight` to the end of the stretch: `LateStill` or `LateOwn` (`SevenHeldService.over_of_right`, `SevenStillSignals.over_of_own`).
3. `n = 6` and odd `n`: not treated here.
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

namespace SevenTwoLifts

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenSeenOver (lead_go Full)
open SevenLateSignals (last_look leg_on stands gate_both half_three obeyed_of RightSignal Reads)
open SevenLastThenSignal (Half Unlifted)
open SevenLowRanks (Bad signal waits wrong_one stays_low sees sigA_ne other_waits obeyed_unique view_unique)
open SevenCrossRanks (Fits Rise Pair last_lift final_fits rise)
open SevenLateClear (glide_pt)
open SevenLateCrossing (Barred no_bad Wrong pair_team some_right event since_look no_lift last_waits)

/-! ## One lift -/

/-- **A lift read in the row of rank `k` under `Z`**, from the height `y` to the height `z`, for a follower whose own leader has a colour of rank `p` while
the other leader has a colour of rank `q`.  Below the row it is the row of its own leader's colour, and it goes to the row, or `1/4` above it if the other leader has
this colour too.  On the row or above it is the row of the other leader's colour, and it goes to `1/4` above it. -/
def RowLift (p q : ℕ) (y z Z : ℝ) (k : ℕ) : Prop :=
  |y - (Z - (k + 1 / 2))| ≤ 1 / 4 ∧
    ((k = p ∧ y < Z - (k + 1 / 2) ∧ (z ≤ Z - (k + 1 / 2) ∨ (k = q ∧ z ≤ Z - (k + 1 / 2) + 1 / 4))) ∨
      (k = q ∧ Z - (k + 1 / 2) ≤ y ∧ z ≤ Z - (k + 1 / 2) + 1 / 4))

section look

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l l' : Fin n} {b b' σ : ℝ} {z : ℝ × ℝ}

/-- **A last signal lifts a follower only in the row of a leader's colour** (`RowLift`), and the half of the other base `b` fits the same final phase.
This is `SevenCrossRanks.last_lift` with the clauses `Legit` and `Needs` of the rule. -/
theorem lift_rows (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hlead : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hl : Leads x b l)
    (hl' : Leads x b' l') (hi : Foll n (x i).1) (hio : ¬ Own b (x i).1) (hio' : Own b' (x i).1) (hT : SevenMixed.Turn col x i σ z)
    (hz : (x i).2 < z.2) (hall : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Z, ∃ k : ℕ, RowLift (rk (palette col) (col l')) (rk (palette col) (col l)) (x i).2 z.2 Z k ∧
      Fits (halfOf x₀ b) (below col) (fun g => (x g).2) Z := by
  obtain ⟨Q, σ', β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {g}, Foll n (x g).1 → Inner n (x g).1 := fun hg b hb hw => h.not_foll ⟨hb, hw⟩ hg
  have hu := inn hi
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have stay : t ≠ ((x i).1, 0) := fun h => by rw [ez, h] at hz; simp at hz
  have t0 : 0 < t.2 := by
    by_contra hx
    rw [ez] at hz
    nlinarith
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho₁, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
    have s1 : (x p).1 = (sig n (palette col).card b₁ Ξ (x i).1 k).1 := by have h9 := congrArg Prod.fst hs1; exact h9
    obtain ⟨σ, A, D, hσ, hA0, -, -, -, F⟩ := sig_form hb₁ (h.onCol hi) ho₁ hi k1 k2
    rw [F Ξ] at s1
    simp only at s1
    have := hall b₁ p ⟨hb₁, wide_of_near hn⟩
    rcases hσ with rfl | rfl <;> linarith
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have hb := hl.1
  have li : l ≠ i := fun e' => hu b hb (e' ▸ hl.2)
  have li' : l' ≠ i := fun e' => hu b' hl'.1 (e' ▸ hl'.2)
  have hm : ∀ {g}, g ∈ halfOf x₀ b → Foll n (x g).1 ∧ Own b (x g).1 := fun hg => (same_half h₀ h).1 hg
  have hgi : ∀ {g}, g ∈ halfOf x₀ b → g ≠ i := fun hg e' => hio (e' ▸ (hm hg).2)
  have hbb : ∀ {β}, Base n β → β = b ∨ β = b' := fun {β} hβ => by
    obtain ⟨p, hp⟩ := h.lead_ex hβ
    exact (hlead β p hp).imp And.left And.left
  -- the view with the colour `k` for the robot itself
  obtain ⟨R, hRR⟩ : ∃ R, R = insert (((x i).1, (0 : ℝ)), k) Q := ⟨_, rfl⟩
  rw [← hRR] at hR hRep
  have mi : (((x i).1, (0 : ℝ)), k) ∈ R := by rw [hRR]; exact Finset.mem_insert_self _ _
  have mg : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ R := fun {g} hg => by
    rw [hRR]; exact Finset.mem_insert_of_mem (hQ.mem hg)
  have allR : ∀ q ∈ R, q = (((x i).1, (0 : ℝ)), k) ∨ ∃ j, j ≠ i ∧ q = (((x j).1, (x j).2 - (x i).2), col j) := fun q hq => by
    rw [hRR] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact .inl rfl
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact .inr ⟨j, hj, rfl⟩
  have hP := hR.1
  have F := SevenLateCrossing.fits_of h₀ h ho hb (S := R) (v := (x i).2) (Ξ := Ξ) (fun q hq hf => hP.1.2.1 q hq hf)
    (fun q hq q' hq' f1 f2 => hP.2 q hq q' hq' f1 f2) fun g hg => mg (hgi hg)
  have oi : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) = -row Ξ (rk (palette col) k) := by unfold off; simp only; ring
  have near := (hP.1.2.1 _ mi hi).1
  rw [oi] at near
  have near := abs_le.1 near
  have ny : |(x i).2 - (Ξ + (x i).2 - (rk (palette col) k + 1 / 2))| ≤ 1 / 4 := by
    rw [show (x i).2 - (Ξ + (x i).2 - ((rk (palette col) k : ℝ) + 1 / 2)) = -row Ξ (rk (palette col) k) by unfold row; ring]
    exact abs_le.2 near
  have rz : row Ξ (rk (palette col) k) = Ξ + (x i).2 - (rk (palette col) k + 1 / 2) - (x i).2 := by unfold row; ring
  have zt : z.2 ≤ (x i).2 + t.2 := by rw [ez]; nlinarith
  unfold Reply at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨hL, hRep⟩
  · exact absurd ht stay
  have hL : Legit n (palette col) R Ξ := by
    by_contra hx
    exact hL ⟨ho, hx⟩
  -- below the row it is the row of the colour of the own leader
  have own : 0 < row Ξ (rk (palette col) k) → col l' = k := fun own0 => by
    have offR : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) < 0 := by rw [oi]; linarith
    obtain ⟨β₁, hβ₁, cl, hs⟩ := (hP.1.2.1 _ mi hi).2 offR.ne
    have hβo : Own β₁ (x i).1 := (hs.resolve_right fun h9 => absurd h9.1 (not_lt.2 offR.le)).2
    obtain rfl := (hbb hβ₁).resolve_left fun h9 => hio (h9 ▸ hβo)
    exact hL _ mi hi β₁ ⟨hβ₁, cl, .inl ⟨offR, hβo⟩⟩ _ (mg li') (h.lead_near hl')
  refine ⟨Ξ + (x i).2, rk (palette col) k, ⟨ny, ?_⟩, F⟩
  rcases hRep with ⟨⟨⟨b₁, hN⟩, -⟩, ⟨-, hRep⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · rcases hRep with ⟨-, ht⟩ | ⟨hno, ht⟩
    · exfalso
      have : t.2 = row Ξ (rk (palette col) k) - 1 / 4 := by rw [ht]
      linarith [near.1]
    -- a leader of this colour waits for a last signal, and it is the other one
    have hq : col l = k := by
      obtain ⟨hB, -, q, hq, q1, q2, -⟩ := id hN
      rcases allR q hq with rfl | ⟨j, -, rfl⟩
      · exact absurd (by unfold Near; rw [q1]; norm_num) (hi b₁ hB)
      · have hj : Leads x b₁ j := ⟨hB, wide_of_near (by unfold Near; simp only at q1; rw [q1]; norm_num)⟩
        rcases hlead b₁ j hj with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact q2
        · exact absurd ⟨b₁, hN, hio'⟩ hno
    have t2 : t.2 = row Ξ (rk (palette col) k) + 1 / 4 := by rw [ht]
    rcases lt_or_ge 0 (row Ξ (rk (palette col) k)) with h9 | h9
    · exact .inl ⟨by rw [own h9], by linarith, .inr ⟨by rw [hq], by linarith⟩⟩
    · exact .inr ⟨by rw [hq], by linarith, by linarith⟩
  · exact absurd ht stay
  · have t2 : t.2 = row Ξ (rk (palette col) k) := by rw [ht]
    exact .inl ⟨by rw [own (by linarith)], by linarith, .inl (by linarith)⟩

end look

/-! ## All lifts together, in numbers -/

/-- **Two rows, each counted once.**  A height `yy` with target `xx` starts at `A` or lower.  It moves towards its target, gets a target that is not higher,
or is lifted in one of two rows `k`, `d k` below a reading `Z`, by `c k` at most.  If the readings only fall, it never comes above `A + c true + c false`: a second lift in
one row ends no higher than the first. -/
theorem climb_most {F : ℕ → ℝ → Prop} {yy xx : ℕ → ℝ} {j a₀ : ℕ} {A : ℝ} {c d : Bool → ℝ} (hc : ∀ k, 0 ≤ c k)
    (mono : ∀ τ τ' Z Z', j ≤ τ → τ ≤ τ' → τ' < a₀ → F τ Z → F τ' Z' → Z' ≤ Z) (h1 : yy j ≤ A) (h2 : xx j ≤ A)
    (st : ∀ τ, j ≤ τ → τ < a₀ → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ yy (τ + 1) = yy τ + β * (xx τ - yy τ) ∧ xx (τ + 1) = xx τ) ∨
      (yy (τ + 1) = yy τ ∧ xx (τ + 1) ≤ yy τ) ∨
      (yy (τ + 1) = yy τ ∧ ∃ Z k, F τ Z ∧ xx (τ + 1) ≤ Z - d k ∧ Z - d k ≤ yy τ + c k)) :
    ∀ τ, j ≤ τ → τ ≤ a₀ → yy τ ≤ A + (c true + c false) ∧ xx τ ≤ A + (c true + c false) := by
  have inv : ∀ τ, j ≤ τ → τ ≤ a₀ → ∃ S : Finset Bool, (yy τ ≤ A + ∑ k ∈ S, c k ∧ xx τ ≤ A + ∑ k ∈ S, c k) ∧
      ∀ k ∈ S, ∀ τ', τ ≤ τ' → τ' < a₀ → ∀ Z, F τ' Z → Z - d k ≤ A + ∑ k ∈ S, c k := by
    refine Sys.run ⟨∅, ⟨by simpa using h1, by simpa using h2⟩, by simp⟩ fun τ t1 t2 hP => ?_
    obtain ⟨S, ⟨p1, p2⟩, p3⟩ := hP
    have later : ∀ k ∈ S, ∀ τ', τ + 1 ≤ τ' → τ' < a₀ → ∀ Z, F τ' Z → Z - d k ≤ A + ∑ k ∈ S, c k := fun k hk τ' a1 a2 =>
      p3 k hk τ' (by omega) a2
    rcases st τ t1 t2 with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, Z, k, hF, e2, e3⟩
    · refine ⟨S, ⟨?_, by rw [e2]; exact p2⟩, later⟩
      rw [e1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)]
    · exact ⟨S, ⟨by rw [e1]; exact p1, e2.trans p1⟩, later⟩
    by_cases hk : k ∈ S
    · exact ⟨S, ⟨by rw [e1]; exact p1, e2.trans (p3 k hk τ le_rfl t2 Z hF)⟩, later⟩
    have hs : ∑ k ∈ insert k S, c k = c k + ∑ k ∈ S, c k := Finset.sum_insert hk
    have hck := hc k
    refine ⟨insert k S, ⟨by rw [e1, hs]; linarith, by rw [hs]; linarith⟩, fun k' hk' τ' a1 a2 Z' hF' => ?_⟩
    rw [hs]
    rcases Finset.mem_insert.1 hk' with rfl | hk'
    · have := mono τ τ' Z Z' t1 (by omega) a2 hF hF'
      linarith
    · have := later k' hk' τ' a1 a2 Z' hF'
      linarith
  intro τ t1 t2
  obtain ⟨S, ⟨p1, p2⟩, -⟩ := inv τ t1 t2
  have h9 : ∑ k ∈ S, c k ≤ c true + c false := by
    rw [← Fintype.sum_bool]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ => hc k
  exact ⟨by linarith, by linarith⟩

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **A last signal that lifts a follower `g` of the other half**, in a run: `lift_rows` at the time `τ`. -/
theorem lift_at (P : Pair r α c e b b' l l' s T) {τ : ℕ} (t1 : s ≤ τ) (t2 : τ < T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b')
    (L : LastSignal r α c τ g) (up : (plc r α c τ g).2 < (tgt r α c (τ + 1) g).2) :
    ∃ Z, ∃ k : ℕ, RowLift (rk (palette w.1.col) (w.1.col l')) (rk (palette w.1.col) (w.1.col l)) (plc r α c τ g).2 (tgt r α c (τ + 1) g).2 Z k ∧
      Fits (halfOf (plc r α c s) b) (below w.1.col) (fun i => (plc r α c τ i).2) Z := by
  have D := P.duo
  have h₀ := pair_team P le_rfl (t1.trans t2.le)
  have h := pair_team P t1 t2.le
  obtain ⟨q1, q2⟩ := P.quiet τ t1 t2.le
  obtain ⟨g1, g2⟩ := (same_half h₀ h).1 hg
  obtain ⟨-, -, hT⟩ := D.look L.2.1.1
  exact lift_rows h₀ h D.even q1 q2 (fun β p hp => D.third hp) (D.lead τ) (D.lead' τ) g1
    (fun g3 => D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (h.onCol g1) g3 g2)) g2 hT up L.2.2

/-- **All lifts together are at most `1/2`.**  From the time `j` on let the half of `l` only fall, and let the follower `g` of the other
half have place and target at `A` or lower at the time `j`.  Then place and target stay at `A + 1/2` or lower, however often `g` is lifted by last signals. -/
theorem low_since (P : Pair r α c e b b' l l' s T) {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c s) b') {j a₀ : ℕ} (sj : s ≤ j) (aT : a₀ ≤ T)
    (fall : ∀ i ∈ halfOf (plc r α c s) b, ∀ τ τ', j ≤ τ → τ ≤ τ' → τ' ≤ a₀ → (plc r α c τ' i).2 ≤ (plc r α c τ i).2) {A : ℝ}
    (h1 : (plc r α c j g).2 ≤ A) (h2 : (tgt r α c j g).2 ≤ A) :
    ∀ τ, j ≤ τ → τ ≤ a₀ → (plc r α c τ g).2 ≤ A + 1 / 2 ∧ (tgt r α c τ g).2 ≤ A + 1 / 2 := by
  intro τ₀ t1 t2
  have D := P.duo
  have h₀ := pair_team P le_rfl (by omega : s ≤ T)
  have h3 := half_three h₀ D.even P.n8 (D.lead s).1
  obtain ⟨p, hp⟩ : ∃ p, p = rk (palette w.1.col) (w.1.col l') := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = rk (palette w.1.col) (w.1.col l) := ⟨_, rfl⟩
  -- the row `false` is that of the own leader, the row `true` that of the other one; one row only if both have one colour
  have key := climb_most (F := fun τ Z => Fits (halfOf (plc r α c s) b) (below w.1.col) (fun i => (plc r α c τ i).2) Z)
    (yy := fun τ => (plc r α c τ g).2) (xx := fun τ => (tgt r α c τ g).2) (j := j) (a₀ := a₀) (A := A)
    (c := fun k => if p = q then (if k then 0 else 1 / 2) else 1 / 4)
    (d := fun k => if p = q then (p : ℝ) + 1 / 4 else (if k then (q : ℝ) + 1 / 4 else (p : ℝ) + 1 / 2))
    (fun k => by split_ifs <;> norm_num)
    (fun τ τ' Z Z' a1 a2 a3 F F' => F.mono F' h3 fun i hi => fall i hi τ τ' a1 a2 a3.le) h1 h2 (fun τ a1 a2 => by
      rcases event P (τ := τ) (by omega) (by omega) hg with h9 | h9 | ⟨e1, up, L, -⟩
      · exact .inl h9
      · exact .inr (.inl h9)
      refine .inr (.inr ⟨e1, ?_⟩)
      obtain ⟨Z, k, ⟨e2, e3⟩, F⟩ := lift_at P (by omega) (by omega) hg L up
      rw [← hp, ← hq] at e3
      have e2 := abs_le.1 e2
      by_cases hpq : p = q
      · refine ⟨Z, false, F, ?_⟩
        simp only [ite_eq_left hpq, Bool.false_eq_true, ite_false]
        rcases e3 with ⟨rfl, -, e4 | ⟨-, e4⟩⟩ | ⟨rfl, -, e4⟩
        · exact ⟨by linarith, by linarith [e2.1]⟩
        · exact ⟨by linarith, by linarith [e2.1]⟩
        · rw [hpq]; exact ⟨by linarith, by linarith [e2.1]⟩
      · rcases e3 with ⟨rfl, -, e4 | ⟨h9, -⟩⟩ | ⟨rfl, e5, e4⟩
        · refine ⟨Z, false, F, ?_⟩
          simp only [ite_eq_right hpq, Bool.false_eq_true, ite_false]
          exact ⟨by linarith, by linarith [e2.1]⟩
        · exact absurd h9 hpq
        · refine ⟨Z, true, F, ?_⟩
          simp only [ite_eq_right hpq, ite_true]
          exact ⟨by linarith, by linarith⟩) τ₀ t1 t2
  have hsum : (if p = q then (if (true : Bool) then (0 : ℝ) else 1 / 2) else 1 / 4) + (if p = q then (if (false : Bool) then (0 : ℝ) else 1 / 2) else 1 / 4) = 1 / 2 := by
    by_cases hpq : p = q
    · simp [hpq]
    · simp only [ite_eq_right hpq]; norm_num
  simp only at key hsum
  rw [hsum] at key
  exact key

/-- **What the other half has to exclude is excluded**, for any number of colours: `SevenLateCrossing.barred` without its hypothesis on `Lifted`.  The proof is that of
`barred` up to the bounds `b1`, `b2` for place and target of `g` at the time `j`; then `low_since` replaces `climb`. -/
theorem clear (P : Pair r α c e b b' l l' s T) (B : Unlifted r α c e b b' l l' s T) {s₀ s₁ s₂ m T' : ℕ} (E₁ : r.Epoch s s₀)
    (E₂ : r.Epoch s₀ s₁) (E₃ : r.Epoch s₁ s₂) (hm : s₂ ≤ m) :
    ∀ a₀ t X Y f, m ≤ a₀ → t ≤ T' → Wrong r α c b l s T a₀ t X Y f → ∀ u k X' Y' c' j g, s₂ ≤ u → Wrong r α c b l s T u k X' Y' c' →
      k ≤ j → j < a₀ → Y' ≤ X + ((palette w.1.col).card + 1 / 2) - 7 / 6 → r.Looks j l →
      (¬ ∃ Ξ, View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
        (far (plc r α c s) b) (fun g => (plc r α c j g).2) Ξ ((plc r α c j l).1 - b) (plc r α c j l).2
        ((tgt r α c (j + 1) l).1 - b) (tgt r α c (j + 1) l).2) →
      g ∈ halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b' → g ∉ halfOf (plc r α c s) b →
      below w.1.col g = (palette w.1.col).card + 1 / 2 → False := by
  intro a₀ t X Y f ha htT Bd u k X' Y' c' j g hu Bk k2 k3 hY lj jV hgF hgH hgR
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have uk := Bk.lt
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have S := B.half hsT
  have hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ halfOf (plc r α c s) b, (tgt r α c k g).2 ≤ (plc r α c k g).2 := S.down E₁ (by omega)
  have hg := (Finset.mem_union.1 hgF).resolve_left hgH
  have gR : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card := by
    unfold below at hgR
    exact_mod_cast add_right_cancel hgR
  have K1 : (1 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast gR ▸ rk_pos (mem_palette w.1.col g)
  have fg : ∀ {τ}, s ≤ τ → τ ≤ T → Foll w.1.n (plc r α c τ g).1 ∧ ¬ Own b (plc r α c τ g).1 := fun {τ} t1 t2 => by
    have h := B.team t1 t2
    obtain ⟨g1, g2⟩ := (same_half h₀ h).1 hg
    exact ⟨g1, fun g3 => hgH ((same_half h₀ h).2 ⟨g1, g3⟩)⟩
  have ga := last_waits P B E₁ E₂ E₃ (show s₂ ≤ a₀ by omega) Bd hg gR
  have gu := last_waits P B E₁ E₂ E₃ hu Bk hg gR
  have h3 := half_three h₀ D.even hn (D.lead s).1
  have wt := (waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bd).2.2.1
  obtain ⟨-, YX', wk, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bk
  obtain ⟨g₁, m1, g₂, m2, hne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c s) b).erase f).card by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s) b) (a := f); omega)
  rw [Finset.mem_erase] at m1 m2
  have fall : ∀ i ∈ halfOf (plc r α c s) b, ∀ τ τ', k ≤ τ → τ ≤ τ' → τ' ≤ a₀ → (plc r α c τ' i).2 ≤ (plc r α c τ i).2 := fun i hi τ τ' t1 t2 t3 =>
    S.fall hi (by omega) t2 (by omega) fun x x1 x2 => hd x (by omega) x2
  have high : ∀ τ Z, k ≤ τ → τ ≤ a₀ → Fits (halfOf (plc r α c s) b) (below w.1.col) (fun i => (plc r α c τ i).2) Z → Z ≤ Y' := fun τ Z t1 t2 F =>
    F.high h3 fun i hi hic => (fall i hi k τ le_rfl t1 t2).trans (wk i hi hic).2.le
  -- the final phase at the time `j`
  have h := B.team (show s ≤ j by omega) (by omega)
  obtain ⟨-, -, hT⟩ := D.look lj
  have hF : SeesFinal r α c j l := by
    by_contra hF
    obtain ⟨a, Ξ, hI⟩ := (B.view j (by omega) (by omega) lj).resolve_right hF
    obtain ⟨S₁, O₁⟩ := lead_look h (D.lead j) hT hI hF
    have V := view_of h₀ h (D.lead j) S₁ O₁ fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact jV ⟨Ξ, V⟩
  have pj : (plc r α c j l).1 = b := by
    rcases SevenLowRanks.sees B (show s ≤ j by omega) (by omega) lj with ⟨Ξ, -, V⟩ | ⟨h9, -⟩
    · exact absurd ⟨Ξ, V⟩ jV
    · exact sub_eq_zero.1 h9
  obtain ⟨a, -, Z, hI⟩ := id hF
  obtain ⟨Fj, gj⟩ := final_fits h₀ h D.even (D.lead s).1 (D.lead j) hI (by
    obtain ⟨i, hi, hi0⟩ := some_right D hn (D.lead j) hI
    refine ⟨i, hi, ?_⟩
    unfold gap at hi0
    rw [row_at] at hi0; linarith)
  have gj := abs_le.1 (gj g (fg (show s ≤ j by omega) (by omega)).1)
  rw [hgR] at gj
  have ZY := high j Z k2 k3.le Fj
  have b1 : (plc r α c j g).2 ≤ Y' - ((palette w.1.col).card + 1 / 2) + 1 / 4 := by linarith [gj.2]
  -- its target is as low
  have b2 : (tgt r α c j g).2 ≤ Y' - ((palette w.1.col).card + 1 / 2) + 1 / 4 := by
    rcases since_look P hg e1 E₂ (show s₁ ≤ j by omega) (by omega) with h9 | ⟨i, i1, i2, L, up, h9, h8, h7⟩
    · exact h9.trans b1
    rcases lt_or_ge i k with ik | ik
    · exfalso
      rcases le_or_gt u i with ui | ui
      · exact no_lift P B E₁ E₂ (show s₁ ≤ u by omega) Bk hg gR ui ik L up (h9.trans b1)
      · have := h7 u ui (by omega)
        linarith
    · rcases event P (τ := i) (by omega) (by omega) hg with ⟨-, -, -, -, x3⟩ | ⟨-, x3⟩ | ⟨-, -, -, Z', k', -, m2, x3, x4, F⟩
      · rw [x3, (D.look L.2.1.1).1] at up; exact absurd up (lt_irrefl _)
      · exact absurd up (not_lt.2 x3)
      · have x3 := abs_le.1 x3
        have a3 := F.mono Fj h3 fun x hx => fall x hx i j ik i2.le k3.le
        have a4 := high i Z' ik (by omega) F
        have : (palette w.1.col).card ≤ k' := by
          by_contra hx
          have : (k' : ℝ) + 1 ≤ (palette w.1.col).card := by exact_mod_cast not_le.1 hx
          linarith [x3.1, gj.2]
        obtain rfl := le_antisymm m2 this
        rw [h8]; linarith
  -- so it stays too low to wait on `X`
  have top := (low_since P hg (show s ≤ j by omega) (show a₀ ≤ T by omega) (fun i hi τ τ' t1 t2 t3 => fall i hi τ τ' (by omega) t2 t3)
    b1 b2 a₀ k3.le le_rfl).1
  linarith

/-- **Every signal is right after eight epochs**, any number of colours, if no follower of its own half obeys a last signal: `SevenLateCrossing.right` without its
hypothesis on `Lifted`, with `clear` for `barred`. -/
theorem right (B : Unlifted r α c e b b' l l' s T) (P : Pair r α c e b b' l l' s T) {m t : ℕ} {f : Fin w.1.n}
    (hE : r.EpochsBetween 8 s m)
    (h1 : m ≤ t) (h2 : t < T) (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₅, E₅, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₆, E₆, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₇, E₇, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₈, E₈, hE, l8⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  have e6 := E₆.1
  have e7 := E₇.1
  have e8 := E₈.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.half hsT
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₈ l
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
  obtain rfl : Ξ = X := by
    by_contra hne
    exact no_bad S (F := halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b') (sigA_ne h₀ (D.lead s).1)
      (fun k k1 k2 hk => (SevenLowRanks.sees B k1 k2 hk).imp (fun ⟨Ξ, _, V⟩ => ⟨Ξ, V⟩) id) Finset.subset_union_left
      (half_three h₀ D.even hn (D.lead s).1) e1 (show s₁ ≤ s₃ by omega) (S.down E₁ (by omega)) E₄ E₅ E₆ E₇
      (clear P B E₁ E₂ E₃ (show s₃ ≤ s₅ by omega))
      u1 t f Ξ le_rfl ⟨u2, h2, u3, u4, V, hm, hM.1, mv, O, hne⟩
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

/-- **After eight epochs a signal is right, or a last signal was obeyed before it in the same half**, for any number of colours.  This is
`SevenLateCrossing.right_or_same` without its hypothesis of at most three colours.  Even `n ≥ 8`, two colours or more; `Seen` and `Inside` are the hypotheses of
`InsideEnds`. -/
theorem right_or_own (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 8 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) := by
  obtain ⟨b, l, hl, hfo, -⟩ := SevenLateCrossing.right_or_lifted hδ hr hn ho h2 hF hS hI hE h1 h3 hf hM hoff
  refine ⟨b, l, hl, hfo, ?_⟩
  by_cases c1 : ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g
  · exact .inr c1
  left
  obtain ⟨e, b₁, b₂, l₁, l₂, D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  have sign : ∀ u, s ≤ u → u < t + 1 → ∀ g, Own b (plc r α c u g).1 → ¬ LastSignal r α c u g := fun u a1 a2 g hgo hg => by
    rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
    · obtain ⟨β, p, hp, hne⟩ := hoff
      exact hne (hg.2.2 β p hp)
    · exact c1 ⟨u, g, a1, a2, hgo, hg⟩
  have main : ∀ {b' l'}, Duo r α c e b b' l l' → RightSignal r α c b l t f := fun {b' l'} D => by
    have P : Pair r α c e b b' l l' s (t + 1) :=
      ⟨D, hn, fun u a1 a2 => hN u a1 (by omega), fun u a1 a2 => hQ u a1 (by omega), fun u a1 a2 => hV u a1 (by omega)⟩
    exact right (P.unlifted le_rfl le_rfl sign) P hE h1 (Nat.lt_succ_self t) hf hfo hM hoff
  rcases D.third hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main D
  · exact main D.symm

/-- **The last signal of the same half is recent**: if a signal at the time `t` is not right, then in every span of eight epochs that ends at `t`, inside the
stretch, a last signal was obeyed in the same half. -/
theorem right_or_recent (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {s' t : ℕ} (hs : s ≤ s') (hE : r.EpochsBetween 8 s' t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      ∃ u g, s' ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) :=
  right_or_own hδ hr hn ho h2 hF (fun l k k1 k2 => hS l k (hs.trans k1) k2) (fun k k1 k2 => hI k (hs.trans k1) k2) hE le_rfl h3 hf hM hoff

/-! ## The consequence for `LateRight` -/

/-- **`LateRight` after a recent last signal of the same half** (OPEN): the text of `SevenLateSignals.LateRight` with one more hypothesis on the signal at the time
`t`, that every span of eight epochs in the stretch that ends at `t` holds a last signal of the half of `f`. -/
def LateRecent : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → SevenNoSink.Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    (∀ s', s ≤ s' → r.EpochsBetween 8 s' t → ∃ b u g, Base w.1.n b ∧ Own b (plc r α c t f).1 ∧ s' ≤ u ∧ u < t ∧
      Own b (plc r α c u g).1 ∧ LastSignal r α c u g) →
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f

/-- **`LateRight` is its case after a recent last signal of the same half**, any number of colours. -/
theorem lateRight_iff : SevenLateSignals.LateRight ↔ LateRecent := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C, fun δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp t f h1 h3 hf hM hoff _ =>
      h δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp t f h1 h3 hf hM hoff⟩
  · rintro ⟨C, h⟩
    refine ⟨C, fun δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp t f h1 h3 hf hM hoff => ?_⟩
    by_cases hx : ∀ s', s ≤ s' → r.EpochsBetween 8 s' t → ∃ b u g, Base w.1.n b ∧ Own b (plc r α c t f).1 ∧ s' ≤ u ∧ u < t ∧
        Own b (plc r α c u g).1 ∧ LastSignal r α c u g
    · exact h δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp t f h1 h3 hf hM hoff hx
    push Not at hx
    obtain ⟨s', hs, hE', hx⟩ := hx
    obtain ⟨b, l, hl, hfo, h9 | ⟨u, g, u1, u2, u3, u4⟩⟩ := right_or_recent hδ hr hn ho h2 hF hyp.1 hyp.2 hs hE' h3 hf hM hoff
    · exact ⟨b, l, hl, hfo, h9⟩
    · exact absurd u4 (hx b u g hl.1 hfo u1 u2 u3)

end runs

end SevenTwoLifts

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
