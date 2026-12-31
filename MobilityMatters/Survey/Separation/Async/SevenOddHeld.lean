module

public import MobilityMatters.Survey.Separation.Async.SevenOddEnter

@[expose] public section

/-!
# Odd teams: from a dropped row with three resting followers of two colours, all is over or at rest in six epochs (our revised program, seventh revision)

Hub task 7426, after task 7425 (`SevenOddEnter.lean`: every odd team separates if `HeldEnds` holds).  This is about **OUR** seventh revision
(`RevisedSeven.lean`) of the program for [Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals and the final phase,
pp. 187-188), never about the printed program.  No survey row is booked here.  "Two colours" means at least two (`∃ i j, col i ≠ col j`).

## Result: `HeldEnds` for one named class, all odd `n ≥ 5`; `HeldEnds` itself stays open

In a state `Dropped` the leader rests on the height `ρ` of the row, less than `2/5` from the middle column, and the followers are at most `1/10`
lower or have such a pending move of rule W. **The class** (`Crowd`): at least three followers, not all of one colour, rest exactly on `ρ`.  All
other followers are free. From such a state the start is over or all robots rest within **six epochs** (`soon_of_crowd`).  What is left open is
only `LooseEnds`: the runs in which no dropped row has a crowd.  Every odd team separates if `LooseEnds` holds (`separates_of_loose`).

## Why

*The level is fixed.*  A follower that rests on `ρ`, or on its row under `ρ`, is good for no other level that the leader can show, because the
leader is not above `ρ` and at most `1/3` below the level (`Fix.srv_lev`, `lev`).  One robot can be exempt from the test, the one that is called.
Three resting followers leave two.

*No final phase.*  With two colours among the three, no follower reads a last signal while the leader is on the middle column (`Fix.last_no`).

*Two kinds of states.*  `In`: the leader serves under `ρ`, or goes out before a call.  `Ex`: it goes away from a signal point, or was called to
on its way out.  From then on its distance from `(0, ρ)` does not shrink and is soon more than `1/3`, so there is no good view and no new call.

*Time.*  Assume that nothing is over and that the robots never all rest.  One epoch: the old moves have ended.  Two more: the leader looks, and
as not all rest, one follower is on its way to a call; when that one looks, all would rest, unless the leader has left (`Ex`).  Then one epoch
until the leader is outside the circle, one until all followers rest, one until the leader rests too.

## Status

| statement | status | hypotheses |
|---|---|---|
| `lead_see`: one *Look* of the leader, every rule, with its new target | PROVED | odd `n ≥ 5`, no complete break in the view |
| `soon_of_crowd`: over or at rest within 6 epochs | PROVED | odd `n ≥ 5`, two colours, `Framed`, `Dropped` and `Crowd` at the first moment |
| `heldEnds_crowd`: the conclusion of `HeldEnds` | PROVED | those of `HeldEnds`, and `Dropped` and `Crowd` at the time of the state `Held` |
| `rowSoon_of_loose`, `separates_of_loose`: all odd teams | PROVED (CONDITIONAL: `LooseEnds`) | `LooseEnds` |
| `LooseEnds` | STATED ONLY | |
| `SevenOddEnter.HeldEnds`, also for `n = 5` only | OPEN | |

Not proved here: that an admitted run reaches a state `Held` with a crowd.  `SevenQuietInstance.reach_dropped` reaches a dropped row of seven
robots in which every follower but one has a pending move, so that one has no crowd.

## The search, before the proof (evidence, not a proof)

Own C++ port of the rules, long double with the tolerance `1e-11`, **not exact arithmetic**.  The leader starts between the distances `2/5` and
`1/2`, a random non-empty set of followers looks while it is at `2/5`.  The scheduler is adversarial: it tries up to 12 events per step to avoid
an end, and stops moves on rays, on signal points of wrong ranks and on homecomings.  `(n, colours)` and starts: `(5, 2)` 207183 (two seeds),
`(7, 2)` 56024, `(7, 3)` 32436; about 3 CPU-minutes.  **No failure**: every run was over or at rest, after at most 3 completed epochs; 194 runs
had a call for a wrong rank.  Limits: not exhaustive; a first batch was stopped after an hour without any output, its result is not known.

## Why the full statement is harder

By hand, for `n = 5`, neither reached by the search nor proved in Lean: a follower that is called for a *wrong* rank can fall past its right row
while the others land on `ρ - 1/10`.  At this moment the view is good for the level `ρ - 1/10`, and the leader can serve again while that move is
still pending.  So "after a wrong call the leader does not serve again" is false without a condition like `Crowd`, and a proof of `HeldEnds` must
follow this case.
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

namespace SevenOddHeld

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff on_col same_col col_at fourth sig_facts sig_dec sig_up offs_mid own_mid pt_eq mix_abs)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv nat_near nat_half foll_zero pat_of sound_step)
open SevenMixed (Snd Turn)

/-! ## One *Look* of the leader, with the new target -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {z : ℝ × ℝ} {ρ : ℝ}

/-- **The new target `z` of a leader that breaks.** -/
structure Brk (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) : Prop where
  le : z.2 ≤ (x l).2
  ge : ∀ L : ℝ, (∀ j, j ≠ l → L ≤ (x j).2) → L - 2 * (palette col).card - 2 ≤ (x l).2 → L - 2 * (palette col).card - 2 ≤ z.2
  dn : |(x l).1| < 2 / 5 → z.2 < (x l).2 → ∀ j, j ≠ l → (x l).2 - 3 / 4 ≤ (x j).2
  out : (x l).1 ≠ 0 → Out (x l) z (fun j => j ≠ l) x
  mid : (x l).1 = 0 → z.1 = 0 ∨ z.2 = (x l).2
  bk : |(x l).1| ≤ 2 / 5 ∨ |z.1| ≤ 2 / 5 → |z.1| < 2 / 5 ∨ (z.2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) ∨
    (|z.1| = 2 / 5 ∧ z.2 = (x l).2 ∧ ∀ j, j ≠ l → (x l).2 + 2 * (palette col).card + 2 ≤ (x j).2)

/-- **The new target `z` of a leader in a good view**: it stays; or it reads a pattern; or it serves under a level `Ξ`, outwards on the
ray to a signal point, or home to `(0, Ξ)`, and then from a signal point only if the follower of this point is on its row. -/
def Sd (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (z : ℝ × ℝ) : Prop :=
  z = x l ∨ ((∀ Ξ, (x l).1 ≠ 0 → Srv col x l Ξ → ∀ j, j ≠ l → Gd col x Ξ j) ∧
    ((∃ M, Pat col x (fun j => j ≠ l) M ∧ ((x l).1 ≠ 0 → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (0, M + 1 / 2) β)) ∨
      ∃ Ξ, (∀ j, j ≠ l → Gd col x Ξ j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
        (((x l).1 = 0 ∧ (x l).2 = Ξ ∧ ∃ q, q ≠ l ∧ z = onWay 0 Ξ (signalFor col x 0 Ξ q) β) ∨
          ((x l).1 ≠ 0 ∧ ∃ q, q ≠ l ∧ ∃ s, 0 < s ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) s ∧
            z = partWay (x l) (signalFor col x 0 Ξ q) β) ∨
          ((∀ q, q ≠ l → (x l).1 ≠ 0 → x l = signalFor col x 0 Ξ q → (x q).2 = rowOf col Ξ q) ∧ z = partWay (x l) (0, Ξ) β))))

/-- Sideways to the distance `d`. -/
theorem side_abs {X s d β : ℝ} (hs : s = 1 ∨ s = -1) (hX : X * s = |X|) (hd : 0 ≤ d) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    |X + β * (s * d - X)| = |X| + β * (d - |X|) := by
  have e1 : X = |X| * s := by
    rw [← hX]; rcases hs with rfl | rfl <;> ring
  have e2 : X + β * (s * d - X) = s * (|X| + β * (d - |X|)) := by
    linear_combination (1 - β) * e1
  have h0 : 0 ≤ |X| + β * (d - |X|) := by nlinarith [abs_nonneg X, mul_nonneg b0 hd, mul_nonneg (sub_nonneg.2 b1) (abs_nonneg X)]
  rw [e2, abs_mul, abs_of_nonneg h0]
  rcases hs with rfl | rfl <;> simp

/-- **One *Look* of the leader**, every rule, odd `n`, no complete break: a homecoming, or it breaks, or it acts in a good view. -/
theorem lead_see (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l ρ z) :
    ((x l).1 ≠ 0 ∧ ∃ V, (∀ j, j ≠ l → (x j).2 = V) ∧ |(x l).1| ≤ 2 / 5 ∧ (x l).2 = V + |(x l).1| / 4) ∨ Brk col x l z ∨
      (Snd col x l ∧ Sd col x l z) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have ld : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hb => by
    obtain rfl := (base_odd ho).1 hb.1
    exact ⟨rfl, SevenSpan.lead_one hn hc hb hl⟩
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  have stay : t = ((x l).1, 0) → z = x l := fun ht => by rw [hz, ht]; exact SevenSpan.way_self (x l) β
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · obtain ⟨h1, h3, b, l', hl', hne⟩ := (SevenSpan.home_iff hA).1 hH
    obtain ⟨rfl, rfl⟩ := ld hl'
    have := h3 0 l' hl
    rw [offs_mid] at this
    exact .inl ⟨hne, H + (x l').2, fun j hj => by linarith [h1 j (inn hj)], this.1.2, by linarith [this.2]⟩
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS⟩, hT⟩ | ⟨-, w, hBot, hB⟩
  · -- a good view
    right; right
    have hSnd : Snd col x l := by
      refine ⟨c, hcK, ?_⟩
      have hS' := hS
      rw [Length.sight_insert _ hQ rfl] at hS'
      have h := Length.sound_down (-(x l).2) hS'
      rwa [back] at h
    refine ⟨hSnd, ?_⟩
    have hO : ¬ Outside 0 (x l).1 := (hS.1 0 hb0 _ (Finset.mem_insert_self _ _) hl.2).2
    have up : ∀ (Ξ : ℝ) j, signalFor col x 0 (Ξ + (x l).2) j =
        ((sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).1, (sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).2 + (x l).2) :=
      fun Ξ j => sig_up _ _ _ _ _
    by_cases hz0 : z = x l
    · exact .inl hz0
    have nst : t ≠ ((x l).1, 0) := fun h => hz0 (stay h)
    -- the signal is not still to be obeyed
    have hlive : ∀ Ξ, (x l).1 ≠ 0 → Srv col x l Ξ → ∀ j, j ≠ l → Gd col x Ξ j := by
      rintro Ξ - ⟨-, -, -, -, hfs⟩ j hj
      rcases hfs j hj with h | h | ⟨d1, d2, d3⟩
      · exact .inl h
      · exact .inr h
      exfalso
      have rj := rk_pos (mem_palette col j)
      have hLive : Two.Live n (palette col) Q 0 ((x l).1, 0) (Ξ - (x l).2) := by
        refine ⟨_, hQ.mem hj, rk (palette col) (col j), ⟨?_, rj, rk_le _ _, own_mid _, (inn hj).foll, fun q hq _ _ hne => ?_⟩, ?_, ?_⟩
        · have := sig_up (n := n) (palette col).card (Ξ - (x l).2) (x j).1 (x l).2 (rk (palette col) (col j))
          rw [sub_add_cancel] at this
          have d3 : x l = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j)) := d3
          rw [this] at d3
          refine Prod.ext (congrArg Prod.fst d3 :) ?_
          have := congrArg Prod.snd d3
          simp only at this
          show (0 : ℝ) = (sig n (palette col).card 0 (Ξ - (x l).2) (x j).1 (rk (palette col) (col j))).2
          linarith
        · obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
          rcases hfs g hg with h | h | ⟨-, -, h⟩
          · exact SevenSpanMid.of_gd (.inl h)
          · exact SevenSpanMid.of_gd (.inr h)
          · exfalso
            refine hne ?_
            have := (sig_dec ho (on_col hc (inn hg)) (inn hg).foll (on_col hc (inn hj)) (inn hj).foll
              (rk_pos (mem_palette col g)) (rk_le _ _) rj (rk_le _ _) (h.symm.trans d3)).1
            rw [same_col hc (inn hg) (inn hj) this]
        · show row _ _ < (x j).2 - (x l).2
          rw [row_eq] at d1; unfold row; linarith
        · show (x j).2 - (x l).2 ≤ _; linarith
      have hT' := hT
      unfold Three.LeaderStep at hT'
      rw [hTq] at hT'
      rcases hT' with ⟨-, ht⟩ | ⟨hno, -⟩
      · exact nst ht
      · exact hno ⟨_, hLive⟩
    refine .inr ⟨hlive, ?_⟩
    have hgood : ∃ Ξ, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ ∨
        ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := by
      by_cases h0 : (x l).1 = 0
      · obtain ⟨-, Ξ, ⟨-, hg, -⟩ | h⟩ := hS
        · refine ⟨Ξ, .inr fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right ?_⟩
          rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
          obtain rfl := (base_odd ho).1 hb
          obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
          rcases Finset.mem_insert.1 hq' with rfl | hq'
          · exact (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
              ((congrArg Prod.fst e').symm.trans h0)
          · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
            exact inn hg 0 hb0 hw
        · exact ⟨Ξ, .inl h⟩
      · obtain ⟨-, Ξ, hSrv⟩ := SevenOdd.seen_off ho hn hc hl h0 hSnd
        refine ⟨Ξ - (x l).2, .inr fun q hq _ => ?_⟩
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        exact SevenSpanMid.of_gd (hlive Ξ h0 hSrv j hj)
    rcases sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, ht⟩
    · exact absurd ht nst
    · refine .inl ⟨_, pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) hP,
        fun h0 => ⟨β, b0, b1, ?_⟩⟩
      rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
      · rw [hz, ht, sub_add_cancel]
      · exact absurd (.inl h0) h
    · have hgd := (SevenSpanMid.serves ho hn hc hl hQ hSv).1
      have hrow : ∀ {j}, Right (palette col) Ξ (lower (x l).2 x j, col j) → (x j).2 = rowOf col (Ξ + (x l).2) j := fun {j} h => by
        have h : (x j).2 - (x l).2 = row Ξ (rk (palette col) (col j)) := h
        rw [row_eq]; unfold row at h; linarith
      refine .inr ⟨Ξ + (x l).2, hgd, β, b0, b1, ?_⟩
      rcases ht with ⟨-, ⟨⟨h0, h0'⟩, ⟨-, q, hq, hTd, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨h00, ⟨-, q, hq, hTd, ⟨s, s0, s1, s2⟩, ht⟩ | ⟨hno, ht⟩⟩⟩ | ⟨hnR, ht⟩
      · left
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        refine ⟨h0, by rw [← h0', zero_add], j, hj, ?_⟩
        rw [hz, ht, up]
        unfold partWay onWay
        refine Prod.ext ?_ ?_ <;> simp only
        · rw [h0]
        · rw [← h0']; ring
      · exact absurd ht nst
      · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        have s1 : (x l).1 - 0 = _ := s1
        have hx : x l = onWay 0 (Ξ + (x l).2) (signalFor col x 0 (Ξ + (x l).2) j) s := by
          rw [up]; unfold onWay
          refine Prod.ext ?_ ?_ <;> simp only
          · linarith
          · linear_combination s2
        by_cases h0 : (x l).1 = 0
        · exfalso
          have hne := (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
          rw [h0, sub_self, sub_zero] at s1
          exact (mul_ne_zero s0.ne' hne) s1.symm
        · refine .inr (.inl ⟨h0, j, hj, s, s0, hx, ?_⟩)
          rw [hz, ht, up]
      · refine .inr (.inr ⟨fun q hq _ hx => ?_, by rw [hz, ht]⟩)
        by_contra hr
        refine hno ⟨_, hQ.mem hq, ⟨(inn hq).foll, own_mid _, fun h => hr (hrow h)⟩, 1, one_pos, ?_, ?_⟩
        · rw [up] at hx
          have := congrArg Prod.fst hx
          simp only at this
          rw [one_mul, ← this]
        · rw [up] at hx
          have := congrArg Prod.snd hx
          simp only at this
          linarith
      · refine .inr (.inr ⟨fun q hq h0 hx => ?_, by rw [hz, ht]⟩)
        exfalso
        obtain ⟨c1, c2, -, -, -⟩ := sig_facts ho (on_col hc (inn hq)) (inn hq).foll (rk_pos (mem_palette col q)) (rk_le _ _) (Ξ + (x l).2)
        have hx' : x l = sig n (palette col).card 0 (Ξ + (x l).2) (x q).1 (rk (palette col) (col q)) := hx
        rw [← hx'] at c1 c2
        refine hnR ⟨⟨fun q hq hf _ => ?_, ?_, ?_, fun h => absurd h h0⟩, fun b hb hne => absurd ((base_odd ho).1 hb) hne⟩
        · rw [hTq] at hq; exact hSv.1 q hq hf
        · show (0 : ℝ) ≤ Ξ; linarith
        · show |(x l).1 - 0| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2
          rw [sq_abs]; nlinarith
  · -- the break
    right; left
    rw [hTq] at hBot
    obtain ⟨⟨q₀, hq₀, hf₀, hw₀⟩, hmin⟩ := hBot
    obtain ⟨j₀, hj₀, rfl⟩ := (hQ q₀).1 hq₀
    have hw₀ : (x j₀).2 - (x l).2 = w := hw₀
    have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (hQ.mem hj) (inn hj).foll
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    obtain ⟨s, hsd⟩ : ∃ s, s = outward σ 0 (x l).1 := ⟨_, rfl⟩
    have hs1 : (s = 1 ∨ s = -1) ∧ (x l).1 * s = |(x l).1| ∧ ((x l).1 ≠ 0 → s = Real.sign (x l).1) := by
      unfold outward at hsd
      rw [ite_eq_left rfl] at hsd
      by_cases h0 : (x l).1 = 0
      · rw [ite_eq_left h0] at hsd
        rw [hsd, h0]; exact ⟨hσ, by simp, fun h => absurd rfl h⟩
      · rw [ite_eq_right h0] at hsd
        rcases lt_or_gt_of_ne h0 with h | h
        · rw [Real.sign_of_neg h] at hsd
          exact ⟨.inr hsd, by rw [hsd, abs_of_neg h]; ring, fun _ => by rw [hsd, Real.sign_of_neg h]⟩
        · rw [Real.sign_of_pos h] at hsd
          exact ⟨.inl hsd, by rw [hsd, abs_of_pos h]; ring, fun _ => by rw [hsd, Real.sign_of_pos h]⟩
    obtain ⟨s1, s2, s3⟩ := hs1
    unfold BreakAt at hB
    rw [← hsd, offs_mid] at hB
    -- sideways
    have side : ∀ d : ℝ, 2 / 5 ≤ d → t = (0 + s * d, 0) → z.2 = (x l).2 ∧ |z.1| = |(x l).1| + β * (d - |(x l).1|) ∧
        ((x l).1 ≠ 0 → Out (x l) z (fun j => j ≠ l) x) := fun d hd ht => by
      refine ⟨by rw [e2, ht]; ring, ?_, fun h0 => ?_⟩
      · rw [e1, ht]; simp only; rw [zero_add]
        exact side_abs s1 s2 (by linarith) b0 b1
      · have := Out.sideways (F := fun j => j ≠ l) (s := x) h0 hd b0 b1
        rw [hz, ht, s3 h0]; exact this
    have half : t = (0 + s / 2, 0) → (∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) → Brk col x l z := fun ht hlow => by
      obtain ⟨h1, -, h3⟩ := side (1 / 2) (by norm_num) (by rw [ht]; congr 1; ring)
      exact ⟨h1.le, fun L _ h => by rw [h1]; exact h, fun _ h => absurd h1 h.ne, h3, fun _ => .inr h1, fun _ => .inr (.inl ⟨h1, hlow⟩)⟩
    rcases hB with ⟨h25, ⟨-, l', -, ⟨b'', hb'', hne, -⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, ht⟩⟩⟩ | ⟨h25, ⟨hd, ht⟩ | ⟨hd, ⟨h, ht⟩ | ⟨hnd, ht⟩⟩⟩
    · exact absurd ((base_odd ho).1 hb'') hne
    · refine absurd (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩) hW
      · obtain ⟨rfl, rfl⟩ := ld hb
        exact ⟨by rw [offs_mid]; exact h25, rfl⟩
      · linarith [hw f ((foll_iff ho hn hc hl).1 hf)]
    · exact half ht ⟨j₀, hj₀, by linarith [not_le.1 h]⟩
    · obtain ⟨h1, h2, h3⟩ := side (2 / 5) le_rfl ht
      refine ⟨h1.le, fun L _ h => by rw [h1]; exact h, fun _ h => absurd h1 h.ne, h3, fun _ => .inr h1, fun hp => ?_⟩
      have : |z.1| ≤ 2 / 5 := by
        rcases hp with hp | hp
        · rw [h2]; nlinarith
        · exact hp
      rcases this.lt_or_eq with h | h
      · exact .inl h
      · exact .inr (.inr ⟨h, h1, fun j hj => by linarith [hw j hj]⟩)
    · exact half ht ⟨j₀, hj₀, by linarith [h.2]⟩
    · rw [not_le] at hd
      have a1 : z.1 = (x l).1 := by rw [e1, ht]; simp
      have a2 : z.2 = (x l).2 + β * (w - 2 * (palette col).card - 2) := by rw [e2, ht]
      have dn : |(x l).1| < 2 / 5 → z.2 < (x l).2 → ∀ j, j ≠ l → (x l).2 - 3 / 4 ≤ (x j).2 := fun hlt _ j hj => by
        have : ¬ w + 3 / 4 < 0 := fun h => hnd ⟨hlt, h⟩
        linarith [hw j hj]
      have le : z.2 ≤ (x l).2 := by rw [a2]; nlinarith
      refine ⟨le, fun L h1 h2 => ?_, dn, fun h0 => ⟨?_, fun hlt => ⟨by rw [a1], le, dn hlt⟩, fun h => by rwa [a1]⟩, fun h0 => .inl (a1.trans h0),
        fun hp => .inl ?_⟩
      · rw [a2]
        have := h1 j₀ hj₀
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2), mul_nonneg b0 (sub_nonneg.2 this)]
      · rw [a1]; have := sq_pos_of_ne_zero h0; nlinarith
      · rw [a1] at hp ⊢
        exact lt_of_le_of_ne (hp.elim id id) h25

end look

/-! ## The states between the row and the end -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a b g q : Fin n} {z p : ℝ × ℝ}
  {v ρ Ξ β t M : ℝ} {k : ℕ} {A F : Fin n → Prop} {s : Fin n → ℝ × ℝ}

/-- The square of the distance from `(0, v)`. -/
def rad (v : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + (p.2 - v) ^ 2

/-- Follower `j` rests on its row for the level `v`. -/
def Dn (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (v : ℝ) (j : Fin n) : Prop := y j = x j ∧ (x j).2 = rowOf col v j

/-- Follower `j` rests on `v` or on its row for `v`. -/
def Pin (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (v : ℝ) (j : Fin n) : Prop := y j = x j ∧ Gd col x v j

/-- The leader rests on a signal point for the column of `j`, under the level `v`, and `j` does not go below the row of this signal. -/
def Cu (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (j : Fin n) : Prop :=
  y l = x l ∧ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x j).1 k ∧ row v k ≤ (y j).2

/-- What does not change in a run. -/
structure Fix (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) : Prop where
  ho : Odd n
  hn : 5 ≤ n
  h2 : ∃ i j, col i ≠ col j
  tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i
  hc : ∀ j, FCol n (e j) (x j).1
  hy : ∀ j, FCol n (e j) (y j).1
  hl : Leads x 0 l

/-- **At least three followers, not all of one colour.** -/
structure Three3 (col : Fin n → Fin m) (l : Fin n) (A : Fin n → Prop) : Prop where
  foll : ∀ a, A a → a ≠ l
  three : ∀ i j, ∃ a, A a ∧ a ≠ i ∧ a ≠ j
  two : ∃ p q, A p ∧ A q ∧ rr col p ≠ rr col q

/-- Bounds, and what makes every complete break a settled one. -/
structure Base (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop where
  fo : ∀ j, j ≠ l → v - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v
  xl : v - 3 * (palette col).card - 5 / 2 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 5 / 2 ≤ (y l).2 ∧ (y l).2 ≤ v
  sd : 0 ≤ (x l).1 * (y l).1
  fa : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) ∨
    (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 1 / 2)

/-- **In service, or on the way out before a call.** -/
structure In (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (A : Fin n → Prop) : Prop where
  ba : Base col x y l v
  st : ∀ j, j ≠ l → v - 1 / 10 ≤ (y j).2 ∨ Dn col x y v j ∨ Cu col x y l v j
  an : ∀ a, A a → Pin col x y v a ∨ Cu col x y l v a
  dp : (∃ j, j ≠ l ∧ (Dn col x y v j ∨ Cu col x y l v j)) → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2
  ld : ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun j => j ≠ l ∧ Dn col x y v j) x) ∨
    (∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧
      y l = onWay 0 v (signalFor col x 0 v q) t' ∧ (t = 1 → t' = 1 ∨ Dn col x y v q)) ∨
    ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))
  z0 : (x l).1 = 0 → y l = x l ∨ ∃ f, f ≠ l ∧ v - 1 / 10 ≤ (y f).2

/-- **The leader leaves the circle of the signals for ever**, with the call of `g`; the followers `a` and `b` rest. -/
structure Ex (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (g a b : Fin n) : Prop where
  ba : Base col x y l v
  gl : g ≠ l
  al : a ≠ l
  bl : b ≠ l
  ag : a ≠ g
  bg : b ≠ g
  ab : a ≠ b
  pa : Pin col x y v a
  pb : Pin col x y v b
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun j => (j = a ∨ j = b) ∧ Dn col x y v j) x
  dx : 1 / 9 ≤ rad v (x l)
  dy : 1 / 9 < rad v (y l)
  ca : rad v (x l) = 1 / 9 → ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x g).1 k
  dp : (Dn col x y v a ∨ Dn col x y v b) → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2

/-- What one event keeps while the state is `In`. -/
def Keep (col : Fin n → Fin m) (x y x' y' : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  (∀ j, j ≠ l → (y j = x j ∨ Cu col x y l v j) → (y' j = x' j ∨ Cu col x' y' l v j)) ∧
    (y l = x l → (∀ j, j ≠ l → y j = x j ∨ Cu col x y l v j) → y' l = x' l ∧ x' l = x l ∧ ∀ j, j ≠ l → Cu col x y l v j → Cu col x' y' l v j)

/-- What one event keeps while the state is `Ex`. -/
def Kept (x y x' y' : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  1 / 9 < rad v (x l) → 1 / 9 < rad v (x' l) ∧ ∀ j, j ≠ l → y j = x j → y' j = x' j

/-! ### Numbers -/

theorem way_ray (v : ℝ) (S : ℝ × ℝ) (t t' β : ℝ) :
    partWay (onWay 0 v S t) (onWay 0 v S t') β = onWay 0 v S (t + β * (t' - t)) := by
  unfold partWay onWay
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem abs_mix {X Y β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) : |X + β * (Y - X)| ≤ |X| + β * (|Y| - |X|) := by
  have h := abs_add_le ((1 - β) * X) (β * Y)
  rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)] at h
  have e1 : X + β * (Y - X) = (1 - β) * X + β * Y := by ring
  rw [e1]; linarith

theorem rad_ge (h : Out p z F s) (hv : p.2 ≤ v) : rad v p ≤ rad v z ∨ 4 / 25 ≤ rad v z := by
  unfold rad
  by_cases hp : |p.1| < 2 / 5
  · obtain ⟨h1, h2, -⟩ := h.near hp
    have := sq_le_sq.2 h1
    left; nlinarith
  · have h1 := h.far (not_lt.1 hp)
    have : (2 / 5) ^ 2 ≤ |z.1| ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    rw [sq_abs] at this
    right; nlinarith [sq_nonneg (z.2 - v)]

theorem rad_eq (h : Out p z F s) (hlow : p.2 < v) (hp : rad v p = 1 / 9) (hz : rad v z ≤ 1 / 9) : z = p := by
  unfold rad at hp hz
  have h1 : |p.1| < 2 / 5 := by
    have : |p.1| ^ 2 ≤ (1 / 3) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (p.2 - v)]
    have := (pow_le_pow_iff_left₀ (abs_nonneg p.1) (by norm_num) two_ne_zero).1 this
    linarith
  obtain ⟨h2, h3, -⟩ := h.near h1
  exact pt_eq hp hz hlow h3 h2 h.side

theorem out_step (h : Out p z F s) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Out p (partWay p z β) (fun _ : Fin n => False) x := by
  have w := h.way b0 b1
  refine ⟨?_, fun hp => ?_, w.2⟩
  · have e1 : (partWay p z β).1 = p.1 + β * (z.1 - p.1) := rfl
    have hp : p.1 ≠ 0 := fun h' => by have := h.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
    have h2 := sq_pos_of_ne_zero hp
    have h3 := h.side
    rw [e1]
    rcases b0.eq_or_lt with h' | h'
    · rw [← h']; nlinarith
    · nlinarith [mul_pos h' h3, mul_nonneg (sub_nonneg.2 b1) h2.le]
  · obtain ⟨h1, h2, -⟩ := h.near hp
    have e1 : (partWay p z β).1 = p.1 + β * (z.1 - p.1) := rfl
    have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
    refine ⟨?_, by rw [e2]; nlinarith, fun _ _ h => h.elim⟩
    rw [e1, (mix_abs h.side b0 b1).1]; nlinarith

/-- **A resting follower fixes the level**: a level `Ξ` with the leader at most `1/3` below it, for which the pin is good, is `v`. -/
theorem lev {Y : ℝ} (hp : Gd col x v a) (hg : Gd col x Ξ a) (h1 : Ξ - 1 / 3 ≤ Y) (h2 : Y ≤ Ξ) (h3 : Y ≤ v)
    (h4 : (x a).2 = rowOf col v a → v - 1 / 3 ≤ Y) : Ξ = v := by
  have r := rr_one col a
  rcases hp with hp | hp
  · rcases hg with hg | hg
    · exact hg.symm.trans hp
    · rw [row_eq] at hg; linarith
  · have := h4 hp
    rw [row_eq] at hp
    rcases hg with hg | hg
    · linarith
    · rw [row_eq] at hg; linarith

/-- Two followers of different ranks that are good for two levels: the levels are the same. -/
theorem gd_two (hp : Gd col x v a) (hq : Gd col x v b) (hp' : Gd col x Ξ a) (hq' : Gd col x Ξ b) (hne : rr col a ≠ rr col b) : Ξ = v := by
  have ra := rr_one col a
  have rb := rr_one col b
  by_contra hv
  simp only [Gd, row_eq] at hp hq hp' hq'
  have key : (rr col a : ℝ) ≠ rr col b := fun h => hne (by exact_mod_cast h)
  rcases hp with hp | hp <;> rcases hp' with hp' | hp' <;> rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;>
    first
    | exact hv (by linarith)
    | exact key (by linarith)

/-- No pattern of last signals contains two resting followers of different ranks and one near the level. -/
theorem pat_no (h : Pat col x F M) (ha : F a) (hb : F b) (hg : F g) (hp : Gd col x v a) (hq : Gd col x v b) (hne : rr col a ≠ rr col b)
    (g1 : v - 1 / 10 ≤ (x g).2) : False := by
  have ra := rr_one col a
  have rb := rr_one col b
  have rg := rr_one col g
  obtain ⟨a1, a2⟩ := h.1 a ha
  obtain ⟨b1, b2⟩ := h.1 b hb
  obtain ⟨c1, c2⟩ := h.1 g hg
  simp only [Gd, row_eq] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hne (nat_near (by linarith) (by linarith))
  all_goals linarith

/-! ### Robots -/

namespace Fix

variable (C : Fix col x y e l)
include C

theorem inn (hj : j ≠ l) : Inner n (x j).1 := (foll_iff C.ho C.hn C.hc C.hl).2 hj
theorem onc (hj : j ≠ l) : OnCol n (x j).1 := on_col C.hc (C.inn hj)
theorem fol (hj : j ≠ l) : Foll n (x j).1 := (C.inn hj).foll

theorem ld {b : ℝ} {l' : Fin n} (hb : Leads x b l') : b = 0 ∧ l' = l := by
  obtain rfl := (base_odd C.ho).1 hb.1
  exact ⟨rfl, SevenSpan.lead_one C.hn C.hc hb C.hl⟩

theorem yx (hj : j ≠ l) : (y j).1 = (x j).1 := by
  rw [col_at C.hc (C.inn hj), col_at C.hy (SevenSpan.inner_same C.hn C.hc C.hy (C.inn hj))]

theorem same (C' : Fix col x' y' e l) (hj : j ≠ l) : (x' j).1 = (x j).1 := by
  rw [col_at C.hc (C.inn hj), col_at C'.hc (C'.inn hj)]

theorem facts (hj : j ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (h : p = sig n (palette col).card 0 Ξ (x j).1 k) :
    rad Ξ p = 1 / 9 ∧ p.2 < Ξ ∧ Ξ - 1 / 3 < p.2 ∧ p.1 ≠ 0 ∧ |p.1| < 1 / 3 := by
  rw [h]; exact sig_facts C.ho (C.onc hj) (C.fol hj) k1 k2 Ξ

theorem dec (hi : i ≠ l) (hj : j ≠ l) {k k' : ℕ} {Ξ' : ℝ} (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k')
    (k2' : k' ≤ (palette col).card) (h : p = sig n (palette col).card 0 Ξ (x i).1 k) (h' : p = sig n (palette col).card 0 Ξ' (x j).1 k') :
    i = j ∧ k = k' := by
  obtain ⟨h1, h3⟩ := sig_dec C.ho (C.onc hi) (C.fol hi) (C.onc hj) (C.fol hj) k1 k2 k1' k2' (h.symm.trans h')
  exact ⟨same_col C.hc (C.inn hi) (C.inn hj) h1, h3⟩

theorem cu_one (hi : i ≠ l) (hj : j ≠ l) (h : Cu col x y l v i) (h' : Cu col x y l v j) : i = j := by
  obtain ⟨-, k, k1, k2, k3, -⟩ := h
  obtain ⟨-, k', k1', k2', k3', -⟩ := h'
  exact (C.dec hi hj k1 k2 k1' k2' k3 k3').1

theorem ray (hq : q ≠ l) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : p = onWay 0 v (signalFor col x 0 v q) t) :
    rad v p = t ^ 2 / 9 ∧ v - 1 / 3 ≤ p.2 ∧ p.2 ≤ v ∧ |p.1| ≤ 1 / 3 := by
  obtain ⟨c1, c2, c3, -, c5⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have e1 : p.1 = t * (signalFor col x 0 v q).1 := by rw [h]; unfold onWay; simp only; ring
  have e2 : p.2 = v + t * ((signalFor col x 0 v q).2 - v) := by rw [h]; rfl
  unfold rad at c1 ⊢
  refine ⟨by rw [e1, e2]; linear_combination t ^ 2 * c1, by rw [e2]; nlinarith, by rw [e2]; nlinarith, ?_⟩
  rw [e1, abs_mul, abs_of_nonneg t0]; nlinarith [abs_nonneg (signalFor col x 0 v q).1]

/-- The level of a service that two resting followers see. -/
theorem srv_lev (ha : a ≠ l) (hb : b ≠ l) (hab : a ≠ b) (hp : Gd col x v a) (hq : Gd col x v b) (hS : Srv col x l Ξ) (hv : (x l).2 ≤ v)
    (h4 : (x a).2 = rowOf col v a ∨ (x b).2 = rowOf col v b → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2) :
    Ξ = v ∧ ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
  obtain ⟨q, hql, ⟨t, t0, t1, ht⟩, -, hf⟩ := hS
  obtain ⟨-, r1, r2, r3⟩ := C.ray hql t0 t1 ht
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have key : Ξ = v := by
    rcases (or_assoc.2 (hf a ha)) with h | ⟨-, -, h⟩
    · exact lev hp h r1 r2 hv fun h => h4 (.inl h) hlt
    rcases (or_assoc.2 (hf b hb)) with h' | ⟨-, -, h'⟩
    · exact lev hq h' r1 r2 hv fun h => h4 (.inr h) hlt
    · exact absurd (C.dec ha hb (rk_pos (mem_palette col a)) (rk_le _ _) (rk_pos (mem_palette col b)) (rk_le _ _) h h').1 hab
  subst key
  exact ⟨rfl, q, hql, t, t0, t1, ht⟩

/-- A homecoming is not possible. -/
theorem no_home (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (ha : a ≠ l) (hp : Gd col x v a) (hv : (x l).2 ≤ v)
    (h4 : (x a).2 = rowOf col v a → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2) (h0 : (x l).1 ≠ 0) {V : ℝ} (h1 : ∀ j, j ≠ l → (x j).2 = V)
    (h2 : |(x l).1| ≤ 2 / 5) (h3 : (x l).2 = V + |(x l).1| / 4) : False := by
  have hpos := abs_pos.2 h0
  have r := rr_one col a
  have hV := h1 a ha
  rcases hp with hp | hp
  · linarith
  rcases h2.lt_or_eq with h | h
  · have := h4 hp h
    rw [row_eq] at hp; linarith
  · refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
    · obtain ⟨rfl, rfl⟩ := C.ld hb
      exact ⟨by rw [offs_mid]; exact h, rfl⟩
    · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith

/-- **While the leader is on the middle column no follower gets a new target.** -/
theorem last_no (S : Three3 col l A) (hA : ∀ a, A a → Gd col x v a)
    (hs : ∀ j, j ≠ l → v - 1 / 10 ≤ (x j).2 ∨ (x j).2 = rowOf col v j) (hv : ∀ j, j ≠ l → (x j).2 ≤ v)
    (hf : ∃ f, f ≠ l ∧ v - 1 / 10 ≤ (x f).2) (hi : i ≠ l) (h : SevenSpanMid.LastSig col x l i z M k) : z = x i := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
  have P : ∀ j, j ≠ l → j ≠ i → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j := fun j h1 h3 => h.pat.1 j ⟨h1, h3⟩
  by_cases hd : ∃ j, j ≠ l ∧ j ≠ i ∧ (x j).2 = rowOf col v j
  · exfalso
    obtain ⟨j, j1, j2, j3⟩ := hd
    obtain ⟨f, f1, f2⟩ := hf
    have := (P j j1 j2).1
    rw [j3, row_eq] at this
    by_cases hfi : f = i
    · subst hfi; linarith [h.own.2]
    · linarith [(P f f1 hfi).2, rr_one col f]
  have fl : ∀ j, j ≠ l → j ≠ i → v - 1 / 10 ≤ (x j).2 := fun j j1 j2 => (hs j j1).resolve_right fun h => hd ⟨j, j1, j2, h⟩
  have rk1 : ∀ j j', j ≠ l → j ≠ i → j' ≠ l → j' ≠ i → rr col j = rr col j' := fun j j' h1 h3 h1' h3' =>
    nat_near (by linarith [(P j h1 h3).2, fl j h1 h3, (P j' h1' h3').1, hv j' h1'])
      (by linarith [(P j' h1' h3').2, fl j' h1' h3', (P j h1 h3).1, hv j h1])
  have hAi : A i ∧ ∃ q, A q ∧ q ≠ i ∧ rr col q ≠ rr col i := by
    obtain ⟨p, q, hp, hq, hne⟩ := S.two
    by_cases h1 : p = i
    · subst h1; exact ⟨hp, q, hq, fun h => hne (by rw [h]), hne.symm⟩
    by_cases h3 : q = i
    · subst h3; exact ⟨hq, p, hp, h1, hne⟩
    · exact absurd (rk1 p q (S.foll p hp) h1 (S.foll q hq) h3) hne
  obtain ⟨hAi, q, hq, hqi, hne⟩ := hAi
  have hql := S.foll q hq
  have xq : (x q).2 = v := (hA q hq).resolve_right fun h => hd ⟨q, hql, hqi, h⟩
  obtain ⟨q1, q2⟩ := P q hql hqi
  obtain ⟨o1, o2⟩ := h.own
  rcases hA i hAi with hx | hx
  swap
  · exfalso
    rw [row_eq] at hx
    have h1 : rr col q + rr col i < k := by
      have : ((rr col q : ℝ)) + rr col i < k := by linarith
      exact_mod_cast this
    have h3 : ((rr col q : ℝ)) + rr col i + 1 ≤ k := by exact_mod_cast h1
    linarith
  have hk : k = rr col q := nat_near (by linarith) (by linarith)
  refine Prod.ext h.side ?_
  by_cases hz : z.2 < (x i).2
  · exfalso
    obtain ⟨d1, -⟩ := h.down hz
    obtain ⟨j, j1, j2⟩ := C.tw i
    have ej : rr col j = rr col i := by unfold rr; rw [j2]
    by_cases hjl : j = l
    · subst hjl; exact hne (hk.symm.trans (d1.trans ej))
    · exact hne ((rk1 q j hql hqi hjl j1).trans ej)
  · obtain ⟨f, f1, f2, f3⟩ := h.pat.exact C.ho C.hn C.hc C.hl hi
    have : (rr col f : ℝ) = k := by rw [hk]; exact_mod_cast rk1 f q f1 f2 hql hqi
    refine le_antisymm ?_ (not_lt.1 hz)
    have := hv f f1
    linarith [h.new.2]

end Fix

/-! ### Moves -/

theorem Base.move (B : Base col x y l v) (h : Mv x y x') : Base col x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have hle : |(x' l).1| ≤ |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact abs_mix b0 b1
  refine ⟨fun j hj => ⟨(B.fo j hj).1, h.ge (B.fo j hj).2.1 le_rfl, h.le (B.fo j hj).2.2 ((B.fo j hj).2.1.trans (B.fo j hj).2.2)⟩,
    ⟨h.ge B.xl.1 B.yl.1, h.le B.xl.2 B.yl.2⟩, B.yl, ?_, fun hx => ?_, fun hx => ?_⟩
  · rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) B.sd, mul_nonneg b0 (sq_nonneg (y l).1)]
  · by_contra hy
    rw [not_le] at hy
    have : |(x l).1| < 2 / 5 := not_le.1 fun h' => absurd (B.fa h') (not_le.2 hy)
    rcases b1.lt_or_eq with hb | hb
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 hy.le), mul_pos (sub_pos.2 hb) (sub_pos.2 this)]
    · rw [hb] at hle; linarith
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      have hs : 0 < (x l).1 * (y l).1 := lt_of_le_of_ne B.sd (mul_ne_zero p1 p2).symm
      rw [e1, (mix_abs hs b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h' => by
      rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h']; ring
    rcases B.bk hx' with h1 | ⟨h1, j, hj, h3⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨heq h1, j, hj, ?_⟩)
      rw [← heq h1, h1]
      exact lt_of_le_of_lt (h.le le_rfl (B.fo j hj).2.1) h3
    · exact .inr (.inr ⟨h1, heq h3, by rw [← heq h3, h3]; exact h4⟩)

/-- **A complete break is settled.** -/
theorem Base.settled (B : Base col x y l v) (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy := B.fa h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - (palette col).card - 1 / 2 := by
    rcases B.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := (B.fo f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1
  linarith [key.2]

/-- All places and targets are near the level. -/
theorem Base.close (B : Base col x y l v) : SevenRow.Close (palette col).card x y v := fun i => by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  by_cases hi : i = l
  · rw [hi, abs_le, abs_le]
    obtain ⟨a1, a2⟩ := B.xl
    obtain ⟨b1, b2⟩ := B.yl
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨a1, a2, a3⟩ := B.fo i hi
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem Base.follow (B : Base col x y l v) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : v - (palette col).card - 1 / 2 ≤ (y' i).2)
    (h2 : (y' i).2 ≤ (x i).2) : Base col x y' l v := by
  have hl := hy l hi.symm
  refine ⟨fun j hj => ?_, B.xl, by rw [hl]; exact B.yl, by rw [hl]; exact B.sd, by rw [hl]; exact B.fa, by rw [hl]; exact B.bk⟩
  by_cases h : j = i
  · rw [h]; exact ⟨h1, h2, (B.fo i hi).2.2⟩
  · rw [hy j h]; exact B.fo j hj

theorem Base.brk (B : Base col x y l v) (hj : j ≠ l) (hy : ∀ j, j ≠ l → y' j = y j) (K : Brk col x l (y' l)) : Base col x y' l v := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hg := K.ge (v - (palette col).card - 1 / 2) (fun j hj => (B.fo j hj).1.trans (B.fo j hj).2.1) (by linarith [B.xl.1])
  refine ⟨fun j hj => by rw [hy j hj]; exact B.fo j hj, B.xl, ⟨by linarith, K.le.trans B.xl.2⟩, ?_, fun hx => ?_, fun hx => ?_⟩
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  · exact (K.out fun h0 => by rw [h0, abs_zero] at hx; linarith).far hx
  · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, h2, by linarith [h3 j hj, (B.fo j hj).2.2]⟩)

theorem Base.near (B : Base col x y l v) (hy : ∀ j, j ≠ l → y' j = y j) (h1 : |(x l).1| < 2 / 5) (h2 : |(y' l).1| < 2 / 5)
    (h3 : 0 ≤ (x l).1 * (y' l).1) (h4 : v - 3 * (palette col).card - 5 / 2 ≤ (y' l).2 ∧ (y' l).2 ≤ v) : Base col x y' l v :=
  ⟨fun j hj => by rw [hy j hj]; exact B.fo j hj, B.xl, h4, h3, fun h => absurd h (not_le.2 h1), fun _ => .inl h2⟩

namespace In

variable (I : In col x y l v A) (C : Fix col x y e l)
include I

/-- Followers that rest: all of `A` but the one that is called. -/
theorem pins (S : Three3 col l A) (i : Fin n) (hi : ∀ j, j ≠ l → Cu col x y l v j → j = i) :
    ∃ a b, a ≠ l ∧ b ≠ l ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ Pin col x y v a ∧ Pin col x y v b := by
  obtain ⟨a, ha, a1, -⟩ := S.three i i
  obtain ⟨b, hb, b1, b2⟩ := S.three i a
  exact ⟨a, b, S.foll a ha, S.foll b hb, a1, b1, b2.symm, (I.an a ha).resolve_right fun h => a1 (hi a (S.foll a ha) h),
    (I.an b hb).resolve_right fun h => b1 (hi b (S.foll b hb) h)⟩

theorem flat_no (hj : j ≠ l) (h : v - 1 / 10 ≤ (y j).2) (h' : (x j).2 = rowOf col v j) : False := by
  have := (I.ba.fo j hj).2.1
  rw [row_eq] at h'
  linarith [rr_one col j]

include C

theorem lt25 (h : Mv x y x') (hlt : |(x' l).1| < 2 / 5) : |(x l).1| < 2 / 5 := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, -, -, h1, -⟩ | ⟨h1, -⟩
  · rw [hβ] at hlt; exact ((h1.way b0 b1).1 hlt).1
  · linarith [(C.ray hq t0 t1 h1).2.2.2]
  · rw [h1, abs_zero]; norm_num

/-- **A move keeps `In`.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : In col x' y l v A ∧ Keep col x y x' y l v := by
  have cu : ∀ {j}, j ≠ l → Cu col x y l v j → Cu col x' y l v j := fun {j} hj ⟨h1, k, k1, k2, k3, k4⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, k, k1, k2, by rw [hx, C.same C' hj]; exact k3, k4⟩
  have dn : ∀ {j}, j ≠ l → Dn col x y v j → Dn col x' y v j := fun {j} hj ⟨h1, h3⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h3⟩
  have dn' : ∀ {j}, j ≠ l → Dn col x' y v j → Dn col x y v j ∨ Cu col x y l v j := fun {j} hj ⟨h1, h3⟩ => by
    rcases I.st j hj with h' | h' | h'
    · exfalso
      rw [← h1, row_eq] at h3
      linarith [rr_one col j]
    · exact .inl h'
    · exact .inr h'
  have hs : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun {q} hq => by unfold signalFor; rw [C.same C' hq]
  refine ⟨⟨I.ba.move h, fun j hj => ?_, fun a ha => ?_, fun ⟨j, hj, hd⟩ hlt => ?_, ?_, fun h0' => ?_⟩, fun j hj hd => ?_, fun hyl _ => ?_⟩
  · rcases I.st j hj with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl (dn hj h'))
    · exact .inr (.inr (cu hj h'))
  · rcases I.an a ha with ⟨h1, h3⟩ | h'
    · have hx := h.fix h1
      exact .inl ⟨by rw [hx]; exact h1, by unfold Gd; rw [hx]; exact h3⟩
    · by_cases hal : a = l
      · obtain ⟨h1, k, k1, k2, k3, k4⟩ := h'
        subst hal
        have hx := h.fix h1
        exact .inr ⟨by rw [hx]; exact h1, k, k1, k2, by rw [hx]; exact k3, k4⟩
      · exact .inr (cu hal h')
  · rcases hd with hd | ⟨h1, k, k1, k2, k3, -⟩
    · obtain ⟨p1, p2⟩ := I.dp ⟨j, hj, dn' hj hd⟩ (I.lt25 C h hlt)
      exact ⟨h.ge p1 p2, p2⟩
    · have := (C'.facts hj k1 k2 k3).2.2.1
      exact ⟨this.le, by rw [h1]; exact this.le⟩
  · obtain ⟨β, b0, b1, hβ⟩ := h l
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rcases I.ld with ⟨h0, h1⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h0, h1⟩
    · left
      by_cases hyl : y l = x l
      · have hx := h.fix hyl
        rw [hyl, hx]
        exact ⟨h0, Out.self h0⟩
      · have hm := h1.move b0 b1
        rw [← hβ] at hm
        refine ⟨fun h' => ?_, hm.mono fun j ⟨hj, hd⟩ => ?_⟩
        · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
        · have hd := (dn' hj hd).resolve_right fun h' => hyl h'.1
          exact ⟨⟨hj, hd⟩, h.fix hd.1⟩
    · refine .inr (.inl ⟨q, hq, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
      · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
      · rw [hs hq, hβ, ← way_ray, ← h1, ← h3]
      · rw [hs hq]; exact h3
      · rcases t1.lt_or_eq with ht1 | ht1
        · left
          rcases b1.lt_or_eq with hb | hb
          · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
          · rw [hb] at ht; linarith
        · exact (h4 ht1).imp_right (dn hq)
    · by_cases h0' : (x' l).1 = 0
      · refine .inr (.inr ⟨h0', h1.imp_right fun h1 => ?_⟩)
        rw [hβ]; show _ = (x l).2 + β * ((y l).2 - (x l).2); rw [h1]; ring
      · left
        have h1 : (y l).2 = (x l).2 := h1.resolve_left fun h1 => h0' (by rw [e1, h0, h1]; ring)
        exact ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h1 (by rw [← hβ]; exact h0')⟩
  · obtain ⟨β, b0, b1, hβ⟩ := h l
    by_cases h0 : (x l).1 = 0
    · exact (I.z0 h0).imp_left fun h' => by rw [h.fix h', h']
    left
    rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', h1, h3, -⟩ | ⟨h', -⟩
    · exfalso
      have := (h1.move b0 b1).side
      rw [← hβ, h0', zero_mul] at this
      exact lt_irrefl _ this
    · have hx : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, h1, h3, way_ray]
      have hne : (signalFor col x 0 v q).1 ≠ 0 := (C.facts (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
      have ht : t + β * (t' - t) = 0 := by
        have h' : (x' l).1 = 0 + (t + β * (t' - t)) * ((signalFor col x 0 v q).1 - 0) := by rw [hx]; rfl
        rw [h0'] at h'
        have h' := h'.symm
        rw [zero_add, sub_zero] at h'
        exact (mul_eq_zero.1 h').resolve_right hne
      have htp : 0 < t := lt_of_le_of_ne t0 fun h' => h0 (by rw [h1, ← h']; unfold onWay; simp)
      have ht' : t' = 0 := by
        by_contra hn
        have p := lt_of_le_of_ne t0' (Ne.symm hn)
        rcases b0.eq_or_lt with hb | hb
        · rw [← hb] at ht; linarith
        · nlinarith [mul_pos hb p, mul_nonneg (sub_nonneg.2 b1) t0]
      rw [hx, h3, ht, ht']
    · exact absurd h' h0
  · rcases hd with hd | hd
    · exact .inl (by rw [h.fix hd]; exact hd)
    · exact .inr (cu hj hd)
  · have hx := h.fix hyl
    exact ⟨by rw [hx]; exact hyl, hx, fun j hj hd => cu hj hd⟩

omit C in
theorem same_state (hy : y' = y) : In col x y' l v A ∧ Keep col x y x y' l v := by
  subst hy; exact ⟨I, fun _ _ h => h, fun h _ => ⟨h, rfl, fun _ _ h => h⟩⟩

/-- **A follower looks.** -/
theorem foll_look (S : Three3 col l A) (hrest : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    (In col x y' l v A ∧ Keep col x y x y' l v) ∨ ∃ g a b, Ex col x y' l v g a b := by
  have hyl : y' l = y l := hy l hi.symm
  have still : y' i = x i → (In col x y' l v A ∧ Keep col x y x y' l v) := fun h => I.same_state (funext fun j => by
    by_cases hj : j = i
    · rw [hj, h, hyi]
    · exact hy j hj)
  by_cases h0 : (x l).1 = 0
  · left
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact still h
    refine still ?_
    have nc : ∀ j, j ≠ l → ¬ Cu col x y l v j := fun j hj ⟨_, k, k1, k2, k3, _⟩ => (C.facts hj k1 k2 k3).2.2.2.1 h0
    have hf : ∃ f, f ≠ l ∧ v - 1 / 10 ≤ (y f).2 := by
      rcases I.z0 h0 with h' | h'
      · by_contra hno
        refine hrest (funext fun j => ?_)
        by_cases hj : j = l
        · rw [hj]; exact h'
        · rcases I.st j hj with h1 | h1 | h1
          · exact absurd ⟨j, hj, h1⟩ hno
          · exact h1.1
          · exact absurd h1 (nc j hj)
      · exact h'
    obtain ⟨f, f1, f2⟩ := hf
    refine C.last_no S (fun a ha => ((I.an a ha).resolve_right (nc a (S.foll a ha))).2) (fun j hj => ?_) (fun j hj => (I.ba.fo j hj).2.2)
      ⟨f, f1, f2.trans (I.ba.fo f f1).2.1⟩ hi h
    rcases I.st j hj with h1 | h1 | h1
    · exact .inl (h1.trans (I.ba.fo j hj).2.1)
    · exact .inr h1.2
    · exact absurd h1 (nc j hj)
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact .inl (still h)
  obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
  have hci : ∀ j, j ≠ l → Cu col x y l v j → j = i := fun j hj ⟨_, k', k1', k2', k3', _⟩ => (C.dec hj hi k1' k2' k1 k2 k3' k3).1
  obtain ⟨a, b, al, bl, ai, bi, ab, pa, pb⟩ := I.pins S i hci
  have dpa : ∀ {a}, a ≠ l → Pin col x y v a → (x a).2 = rowOf col v a → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2 := fun {a} al pa h =>
    I.dp ⟨a, al, .inl ⟨pa.1, h⟩⟩ (by linarith)
  obtain rfl : Ξ = v := lev pa.2 (hG a al ai) c3.le c2.le I.ba.xl.2 fun h => (dpa al pa h).1
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have hB : Base col x y' l Ξ := I.ba.follow hi hy (by unfold row at z2; linarith) z3
  by_cases hr : y l = x l
  · left
    have ci : Cu col x y' l Ξ i := ⟨hyl.trans hr, k, k1, k2, k3, z2⟩
    have cu : ∀ {j}, j ≠ l → Cu col x y l Ξ j → Cu col x y' l Ξ j := fun {j} hj h => by rw [hci j hj h]; exact ci
    refine ⟨⟨hB, fun j hj => ?_, fun a ha => ?_, fun _ _ => ⟨c3.le, by rw [hyl, hr]; exact c3.le⟩, .inl ⟨h0, ?_⟩, fun h => absurd h h0⟩,
      fun j hj h => ?_, fun _ _ => ⟨hyl.trans hr, rfl, fun j hj h => cu hj h⟩⟩
    · by_cases h : j = i
      · rw [h]; exact .inr (.inr ci)
      · rcases I.st j hj with h1 | h1 | h1
        · exact .inl (by rw [hy j h]; exact h1)
        · exact .inr (.inl ⟨by rw [hy j h]; exact h1.1, h1.2⟩)
        · exact .inr (.inr (cu hj h1))
    · by_cases h : a = i
      · rw [h]; exact .inr ci
      · exact (I.an a ha).imp (fun h1 => ⟨by rw [hy a h]; exact h1.1, h1.2⟩) (cu (S.foll a ha))
    · rw [hyl, hr]; exact Out.self h0
    · by_cases h' : j = i
      · rw [h']; exact .inr ci
      · exact h.imp (fun h => by rw [hy j h']; exact h) (cu hj)
  · rcases I.ld with ⟨-, h1⟩ | ⟨q, hq, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h1, -⟩
    · right
      refine ⟨i, a, b, hB, hi, al, bl, ai, bi, ab, ⟨by rw [hy a ai]; exact pa.1, pa.2⟩, ⟨by rw [hy b bi]; exact pb.1, pb.2⟩, h0, ?_, c1.ge, ?_,
        fun _ => ⟨k, k1, k2, k3⟩, fun h _ => ⟨c3.le, ?_⟩⟩
      · rw [hyl]
        refine h1.mono fun j ⟨hj, hd⟩ => ⟨?_, rfl⟩
        rcases hj with rfl | rfl
        · exact ⟨al, by rw [← hy j ai]; exact hd.1, hd.2⟩
        · exact ⟨bl, by rw [← hy j bi]; exact hd.1, hd.2⟩
      · rw [hyl]; exact not_le.1 fun h => hr (rad_eq h1 c2 c1 h)
      · rw [hyl]
        rcases h with h | h
        · exact (dpa al pa h.2).2
        · exact (dpa bl pb h.2).2
    · -- the leader is still on the signal point and goes home: the call is that of the follower on its row
      have e := (C.ray hq t0 t1 h1).1
      rw [c1] at e
      have ht : t = 1 := by nlinarith
      rcases h4 ht with ht' | hd
      · exact absurd (by rw [h1, h3, ht, ht']) hr
      left
      rw [ht, onWay_one] at h1
      obtain ⟨rfl, rfl⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 k2 h1 k3
      refine still (Prod.ext z1 (le_antisymm z3 ?_))
      rw [hd.2]; exact z2
    · exact absurd h1 h0

/-- **The leader looks.** -/
theorem lead_look (S : Three3 col l A) (hrest : y ≠ x) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    (In col x y' l v A ∧ Keep col x y x y' l v) ∨ ∃ g a b, Ex col x y' l v g a b := by
  have hB := I.ba
  have still : y' l = x l → (In col x y' l v A ∧ Keep col x y x y' l v) := fun h => I.same_state (funext fun j => by
    by_cases hj : j = l
    · rw [hj, h, hyl]
    · exact hy j hj)
  by_cases hz : y' l = x l
  · exact .inl (still hz)
  -- a follower that does not rest
  obtain ⟨j₀, j1, j2⟩ : ∃ j, j ≠ l ∧ y j ≠ x j := by
    by_contra hno
    push Not at hno
    exact hrest (funext fun j => by
      by_cases hj : j = l
      · rw [hj]; exact hyl
      · exact hno j hj)
  obtain ⟨c, hc⟩ : ∃ c, ∀ j, j ≠ l → Cu col x y l v j → j = c := by
    by_cases h : ∃ c, c ≠ l ∧ Cu col x y l v c
    · obtain ⟨c, h1, h3⟩ := h; exact ⟨c, fun j hj h => C.cu_one hj h1 h h3⟩
    · exact ⟨l, fun j hj h' => absurd ⟨j, hj, h'⟩ h⟩
  obtain ⟨a, b, al, bl, ac, bc, ab, pa, pb⟩ := I.pins S c hc
  have dpa : ∀ {a}, a ≠ l → Pin col x y v a → (x a).2 = rowOf col v a → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 := fun {a} al pa h hlt =>
    (I.dp ⟨a, al, .inl ⟨pa.1, h⟩⟩ hlt).1
  have dn : ∀ {j}, j ≠ l → Dn col x y v j → Dn col x y' v j := fun {j} hj h => ⟨by rw [hy j hj]; exact h.1, h.2⟩
  have dn' : ∀ {j}, j ≠ l → Dn col x y' v j → Dn col x y v j := fun {j} hj h => ⟨by rw [← hy j hj]; exact h.1, h.2⟩
  have nc' : ∀ {j}, ¬ Cu col x y' l v j := fun {j} h => hz h.1
  -- the new state, if all calls are over
  have build : (∀ j, j ≠ l → Cu col x y l v j → Dn col x y v j) → Base col x y' l v →
      ((∃ j, j ≠ l ∧ Dn col x y v j) → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (y' l).2) →
      (((x l).1 ≠ 0 ∧ Out (x l) (y' l) (fun j => j ≠ l ∧ Dn col x y' v j) x) ∨
        (∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t ∧
          y' l = onWay 0 v (signalFor col x 0 v q) t' ∧ (t = 1 → t' = 1 ∨ Dn col x y' v q)) ∨
        ((x l).1 = 0 ∧ ((y' l).1 = 0 ∨ (y' l).2 = (x l).2))) → In col x y' l v A ∧ Keep col x y x y' l v := fun h1 h2 h3 h4 => by
    refine ⟨⟨h2, fun j hj => ?_, fun a ha => ?_, fun ⟨j, hj, h⟩ hlt => ?_, h4, fun h0 => .inr ⟨j₀, j1, ?_⟩⟩, fun j hj h => ?_, fun _ hw => ?_⟩
    · rcases I.st j hj with h | h | h
      · exact .inl (by rw [hy j hj]; exact h)
      · exact .inr (.inl (dn hj h))
      · exact .inr (.inl (dn hj (h1 j hj h)))
    · left
      have hal := S.foll a ha
      rcases I.an a ha with h | h
      · exact ⟨by rw [hy a hal]; exact h.1, h.2⟩
      · exact ⟨by rw [hy a hal]; exact (h1 a hal h).1, .inr (h1 a hal h).2⟩
    · have h := dn' hj (h.resolve_right nc')
      exact ⟨(I.dp ⟨j, hj, .inl h⟩ hlt).1, h3 ⟨j, hj, h⟩ hlt⟩
    · rw [hy j₀ j1]
      rcases I.st j₀ j1 with h | h | h
      · exact h
      · exact absurd h.1 j2
      · exact absurd (h1 j₀ j1 h).1 j2
    · left
      rw [hy j hj]
      exact h.elim id fun h => (h1 j hj h).1
    · exact absurd ((hw j₀ j1).elim id fun h => (h1 j₀ j1 h).1) j2
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exact (C.no_home hW al pa.2 hB.xl.2 (dpa al pa) h0 h1 h2 h3).elim
  · -- the leader breaks
    have hB' := hB.brk al hy K
    have low : ∀ {j}, j ≠ l → Dn col x y v j → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (y' l).2 := fun {j} hj hd hlt => by
      have p := (I.dp ⟨j, hj, .inl hd⟩ hlt).1
      have : ¬ (y' l).2 < (x l).2 := fun h => by
        have h1 := K.dn hlt h j hj
        have h3 := hd.2
        rw [row_eq] at h3
        linarith [rr_one col j]
      linarith [not_lt.1 this]
    by_cases hcu : ∃ g, g ≠ l ∧ Cu col x y l v g
    · right
      obtain ⟨g, gl, hg⟩ := hcu
      obtain rfl := hc g gl hg
      obtain ⟨-, k, k1, k2, k3, -⟩ := hg
      obtain ⟨c1, c2, c3, c4, -⟩ := C.facts gl k1 k2 k3
      refine ⟨g, a, b, hB', gl, al, bl, ac, bc, ab, ⟨by rw [hy a al]; exact pa.1, pa.2⟩, ⟨by rw [hy b bl]; exact pb.1, pb.2⟩, c4, ?_, c1.ge, ?_,
        fun _ => ⟨k, k1, k2, k3⟩, fun h hlt => ⟨c3.le, ?_⟩⟩
      · refine (K.out c4).mono fun j ⟨hj, _⟩ => ⟨?_, rfl⟩
        rcases hj with rfl | rfl
        · exact al
        · exact bl
      · exact not_le.1 fun h => hz (rad_eq (K.out c4) c2 c1 h)
      · rcases h with h | h
        · exact low al (dn' al h) hlt
        · exact low bl (dn' bl h) hlt
    · left
      refine build (fun j hj h => absurd ⟨j, hj, h⟩ hcu) hB' (fun ⟨j, hj, h⟩ => low hj h) ?_
      by_cases h0 : (x l).1 = 0
      · exact .inr (.inr ⟨h0, K.mid h0⟩)
      · exact .inl ⟨h0, (K.out h0).mono fun j ⟨hj, _⟩ => ⟨hj, rfl⟩⟩
  · -- the leader acts in a good view
    left
    obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
    by_cases h0 : (x l).1 = 0
    · have nc : ∀ j, j ≠ l → ¬ Cu col x y l v j := fun j hj ⟨_, k, k1, k2, k3, _⟩ => (C.facts hj k1 k2 k3).2.2.2.1 h0
      obtain ⟨p, q, hp, hq, hne⟩ := S.two
      have pp := ((I.an p hp).resolve_right (nc p (S.foll p hp))).2
      have pq := ((I.an q hq).resolve_right (nc q (S.foll q hq))).2
      have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
      have flat : v - 1 / 10 ≤ (x j₀).2 := by
        rcases I.st j₀ j1 with h | h | h
        · exact h.trans (hB.fo j₀ j1).2.1
        · exact absurd h.1 j2
        · exact absurd h (nc j₀ j1)
      rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩
      · exact (pat_no hP (S.foll p hp) (S.foll q hq) j1 pp pq hne flat).elim
      obtain rfl := gd_two pp pq (hG p (S.foll p hp)) (hG q (S.foll q hq)) hne
      rcases h with ⟨-, h1, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
      · obtain ⟨-, r1, r2, r3⟩ := C.ray hf b0 b1 h3
        refine build (fun j hj h => absurd h (nc j hj)) (hB.near hy hlt (by linarith) (by rw [h0, zero_mul]) ⟨by linarith, r2⟩) (fun _ _ => r1)
          (.inr (.inl ⟨f, hf, 0, β, le_rfl, zero_le_one, b0, b1, ?_, h3, fun h => absurd h zero_ne_one⟩))
        rw [onWay_zero]; exact Prod.ext h0 h1
      · exact absurd h0 h1
      · have e1 : (y' l).1 = 0 := by rw [h1]; show (x l).1 + β * (0 - (x l).1) = 0; rw [h0]; ring
        have e2 : (y' l).2 = (x l).2 + β * (Ξ - (x l).2) := by rw [h1]; rfl
        have hv := hB.xl
        have e3 : (x l).2 ≤ (y' l).2 := by rw [e2]; nlinarith
        refine build (fun j hj h => absurd h (nc j hj)) (hB.near hy hlt (by rw [e1, abs_zero]; norm_num) (by rw [h0, zero_mul])
          ⟨hv.1.trans e3, by rw [e2]; nlinarith⟩) (fun ⟨j, hj, h⟩ hlt => (I.dp ⟨j, hj, .inl h⟩ hlt).1.trans e3) (.inr (.inr ⟨h0, .inl e1⟩))
    · obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hSnd
      obtain ⟨rfl, q, hq, t, t0, t1, ht⟩ := C.srv_lev al bl ab pa.2 pb.2 hS hB.xl.2 fun h => h.elim (dpa al pa) (dpa bl pb)
      have hg := hgd Ξ h0 hS
      obtain ⟨r0, -, -, r3⟩ := C.ray hq t0 t1 ht
      -- the new target is on a ray
      obtain ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht', hrow⟩ : ∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧
          x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) t' ∧ (t = 1 → (x q).2 = rowOf col Ξ q) := by
        have home : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Ξ) β →
            ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) t' := fun {β} b0 b1 h =>
          ⟨t + β * (0 - t), by nlinarith, by nlinarith, by rw [h, ← way_ray, ← ht, onWay_zero]⟩
        rcases hSd with ⟨M, hP, h⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
        · obtain ⟨β, b0, b1, h⟩ := h h0
          obtain ⟨e1, e2⟩ := SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg
          rw [← e1] at h
          obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h
          exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun _ => e2 q hq⟩
        obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
        obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
        rcases h with ⟨h1, -⟩ | ⟨-, f, hf, s, s0, h1, h3⟩ | ⟨h1, h3⟩
        · exact absurd h1 h0
        · have s1 : s ≤ 1 := by
            have c1 := (C.facts (p := signalFor col x 0 Ξ' f) (Ξ := Ξ') hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl).1
            have c2 : rad Ξ' (x l) = s ^ 2 * rad Ξ' (signalFor col x 0 Ξ' f) := by
              rw [h1]; unfold rad onWay; simp only; ring
            rw [r0, c1] at c2
            nlinarith
          have e : y' l = onWay 0 Ξ' (signalFor col x 0 Ξ' f) (s + β * (1 - s)) := by rw [h3, ← way_ray, ← h1, onWay_one]
          refine ⟨f, hf, s, s + β * (1 - s), s0.le, s1, by nlinarith, by nlinarith, h1, e, fun hs => absurd ?_ hz⟩
          rw [e, h1, hs]; congr 1; ring
        · obtain ⟨t', c1, c2, c3⟩ := home b0 b1 h3
          exact ⟨q, hq, t, t', t0, t1, c1, c2, ht, c3, fun h => h1 q hq h0 (by rw [ht, h, onWay_one])⟩
      obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
      obtain ⟨-, r1', r2', r3'⟩ := C.ray hq t0' t1' ht'
      have done : ∀ j, j ≠ l → Cu col x y l Ξ j → Dn col x y Ξ j := fun j hj ⟨_, k, k1, k2, k3, k4⟩ => by
        have e := (C.ray hq t0 t1 ht).1
        rw [(C.facts hj k1 k2 k3).1] at e
        have h1 : t = 1 := by nlinarith
        have hr := hrow h1
        rw [h1, onWay_one] at ht
        obtain ⟨rfl, rfl⟩ := C.dec hj hq k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) k3 ht
        exact ⟨Prod.ext (C.yx hj) (le_antisymm (hB.fo j hj).2.1 (by rw [hr]; exact k4)), hr⟩
      have hside : 0 ≤ (x l).1 * (y' l).1 := by
        rw [ht, ht']; unfold onWay; simp only
        have : (0 + t * ((signalFor col x 0 Ξ q).1 - 0)) * (0 + t' * ((signalFor col x 0 Ξ q).1 - 0)) = t * t' * (signalFor col x 0 Ξ q).1 ^ 2 := by
          ring
        rw [this]; positivity
      refine build done (hB.near hy (by linarith) (by linarith) hside ⟨by linarith, r2'⟩) (fun _ _ => r1')
        (.inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', ht, ht', fun h => .inr (dn hq ?_)⟩))
      have hr := hrow h
      rcases I.st q hq with h' | h' | h'
      · exact (I.flat_no hq h' hr).elim
      · exact h'
      · exact done q hq h'

end In

namespace Ex

variable (E : Ex col x y l v g a b) (C : Fix col x y e l)
include E C

theorem low : (x l).2 < v ∨ 1 / 9 < rad v (x l) := by
  rcases E.dx.eq_or_lt with h | h
  · obtain ⟨k, k1, k2, k3⟩ := E.ca h.symm
    exact .inl (C.facts E.gl k1 k2 k3).2.1
  · exact .inr h

/-- **A move keeps `Ex`.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Ex col x' y l v g a b ∧ Kept x y x' y l v := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hs := out_step (x := x) E.ou b0 b1
  rw [← hβ] at hs
  have fa := h.fix E.pa.1
  have fb := h.fix E.pb.1
  have hm := E.ou.move b0 b1
  rw [← hβ] at hm
  have hr := rad_ge hs E.ba.xl.2
  have pin : ∀ {a}, x' a = x a → Pin col x y v a → Pin col x' y v a := fun {a} fa pa => ⟨by rw [fa]; exact pa.1, by unfold Gd; rw [fa]; exact pa.2⟩
  have dn : ∀ {a}, x' a = x a → Dn col x' y v a → Dn col x y v a := fun {a} fa pa => ⟨by rw [← fa]; exact pa.1, by rw [← fa]; exact pa.2⟩
  refine ⟨⟨E.ba.move h, E.gl, E.al, E.bl, E.ag, E.bg, E.ab, pin fa E.pa, pin fb E.pb, fun h' => ?_, hm.mono fun j ⟨hj, hd⟩ => ?_, ?_, E.dy,
    fun h' => ?_, fun hd hlt => ?_⟩, fun h' => ⟨?_, fun j _ hj => by rw [h.fix hj]; exact hj⟩⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · rcases hj with rfl | rfl
    · exact ⟨⟨.inl rfl, dn fa hd⟩, fa⟩
    · exact ⟨⟨.inr rfl, dn fb hd⟩, fb⟩
  · rcases hr with hr | hr
    · exact E.dx.trans hr
    · linarith
  · have h1 : rad v (x l) = 1 / 9 := by
      rcases hr with hr | hr
      · exact le_antisymm (hr.trans h'.le) E.dx
      · linarith
    obtain ⟨k, k1, k2, k3⟩ := E.ca h1
    have hx := rad_eq hs (C.facts E.gl k1 k2 k3).2.1 h1 h'.le
    exact ⟨k, k1, k2, by rw [hx, C.same C' E.gl]; exact k3⟩
  · obtain ⟨p1, p2⟩ := E.dp (hd.imp (dn fa) (dn fb)) (by
      rw [hβ] at hlt; exact ((E.ou.way b0 b1).1 hlt).1)
    exact ⟨h.ge p1 p2, p2⟩
  · rcases hr with hr | hr
    · exact h'.trans_le hr
    · linarith

omit C in
theorem same_state (hy : y' = y) : Ex col x y' l v g a b ∧ Kept x y x y' l v := by
  subst hy; exact ⟨E, fun h => ⟨h, fun _ _ h => h⟩⟩

/-- **A follower looks.**  Only the call of `g` can be repeated, and only from the signal point. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : Ex col x y' l v g a b ∧ Kept x y x y' l v := by
  have hyl : y' l = y l := hy l hi.symm
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl E.o0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · exact E.same_state (funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj)
  obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi k1 k2 k3
  obtain rfl : Ξ = v := by
    by_cases h : a = i
    · exact lev E.pb.2 (hG b E.bl fun h' => E.ab (h.trans h'.symm)) c3.le c2.le E.ba.xl.2 fun h => (E.dp (.inr ⟨E.pb.1, h⟩) (by linarith)).1
    · exact lev E.pa.2 (hG a E.al h) c3.le c2.le E.ba.xl.2 fun h => (E.dp (.inl ⟨E.pa.1, h⟩) (by linarith)).1
  obtain ⟨k', k1', k2', k3'⟩ := E.ca c1
  obtain ⟨rfl, -⟩ := C.dec hi E.gl k1 k2 k1' k2' k3 k3'
  have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have ha := hy a E.ag
  have hb := hy b E.bg
  have dn : ∀ {a}, y' a = y a → Dn col x y' Ξ a → Dn col x y Ξ a := fun {a} fa pa => ⟨by rw [← fa]; exact pa.1, pa.2⟩
  refine ⟨⟨E.ba.follow hi hy (by unfold row at z2; linarith) z3, E.gl, E.al, E.bl, E.ag, E.bg, E.ab, ⟨by rw [ha]; exact E.pa.1, E.pa.2⟩,
    ⟨by rw [hb]; exact E.pb.1, E.pb.2⟩, E.o0, ?_, E.dx, by rw [hyl]; exact E.dy, E.ca, fun hd hlt => ?_⟩, fun h => absurd c1 h.ne'⟩
  · rw [hyl]
    refine E.ou.mono fun j ⟨hj, hd⟩ => ⟨⟨hj, ?_⟩, rfl⟩
    rcases hj with rfl | rfl
    · exact dn ha hd
    · exact dn hb hd
  · rw [hyl]; exact E.dp (hd.imp (dn ha) (dn hb)) hlt

/-- **The leader looks.**  It is outside the circle, so its view is not good. -/
theorem lead_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l ρ (y' l)) : Ex col x y' l v g a b ∧ Kept x y x y' l v := by
  have hd : 1 / 9 < rad v (x l) := by rw [← hyl]; exact E.dy
  have dpa : (x a).2 = rowOf col v a → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 := fun h hlt => (E.dp (.inl ⟨E.pa.1, h⟩) hlt).1
  have dpb : (x b).2 = rowOf col v b → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 := fun h hlt => (E.dp (.inr ⟨E.pb.1, h⟩) hlt).1
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, -⟩
  · exact (C.no_home hW E.al E.pa.2 E.ba.xl.2 dpa h0 h1 h2 h3).elim
  · have hO := K.out E.o0
    have low : ∀ {j}, j ≠ l → (x j).2 = rowOf col v j → |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 → v - 1 / 3 ≤ (y' l).2 := fun {j} hj hd hlt p => by
      have : ¬ (y' l).2 < (x l).2 := fun h => by
        have h1 := K.dn hlt h j hj
        rw [row_eq] at hd
        linarith [rr_one col j]
      linarith [not_lt.1 this]
    refine ⟨⟨E.ba.brk E.al hy K, E.gl, E.al, E.bl, E.ag, E.bg, E.ab, ⟨by rw [hy a E.al]; exact E.pa.1, E.pa.2⟩,
      ⟨by rw [hy b E.bl]; exact E.pb.1, E.pb.2⟩, E.o0, hO.mono fun j ⟨hj, _⟩ => ⟨?_, rfl⟩, E.dx, ?_, E.ca, fun h hlt => ?_⟩,
      fun h => ⟨h, fun j hj h => by rw [hy j hj]; exact h⟩⟩
    · rcases hj with rfl | rfl
      · exact E.al
      · exact E.bl
    · rcases rad_ge hO E.ba.xl.2 with h | h <;> linarith
    · rcases h with h | h
      · exact ⟨dpa h.2 hlt, low E.al h.2 hlt (dpa h.2 hlt)⟩
      · exact ⟨dpb h.2 hlt, low E.bl h.2 hlt (dpb h.2 hlt)⟩
  · exfalso
    obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl E.o0 hSnd
    obtain ⟨rfl, q, hq, t, t0, t1, ht⟩ := C.srv_lev E.al E.bl E.ab E.pa.2 E.pb.2 hS E.ba.xl.2 fun h => h.elim dpa dpb
    have := (C.ray hq t0 t1 ht).1
    nlinarith

end Ex

end states

/-! ## Runs -/

section runs

open SevenReturns (Stay)
open SevenQuiet (looks_in)
open SevenOddEnter (Soon Rests NearRow Entry Held HeldEnds RowSoon rests_of_units near_of_close soon_or_held row_height separates_of_rowSoon)
open SevenRowRest (Dropped)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j g a b : Fin w.1.n} {s T t u : ℕ} {A : Fin w.1.n → Prop}

/-- A robot looks at time `t` (`SevenQuiet.Solo.look`, here for runs that need not start in a frame). -/
theorem look_turn (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hS : Stay r α c e t)
    (h : r.Looks t i) : tgt r α c t i = plc r α c t i ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := by
  have hFr := hS.framed
  have hx := hFr.inj hn
  have he := hS.2
  have hα := hS.1
  obtain ⟨z, σ, d, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, hd, hD⟩ :=
    (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 i h
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hD
  refine ⟨by unfold plc tgt shape; rw [hi], Q, σ, β, s, hσ, hQ, hs, b0, b1, ?_, hd.imp_right fun hd => ?_⟩
  · have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 d) β := by
      unfold plc tgt shape
      rw [hg, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
    rw [e1, ← eD]
    congr 1
    unfold plc shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  · have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
      rw [hz 0]; exact plane_between hn hα (he i).1 hcD (on_way b0 b1)
    have h5 := Service.sqDist_spot (h := 0) hn (e i).isLt hδ.le (he i).1 cz hd
    have h6 : spot w.1.n α c 0 z = tgt r α c (t + 1) i := by
      unfold tgt shape; rw [hg, Function.update_self]
    rw [h6] at h5
    exact h5

/-- **One event**: moves, or one robot at rest looks. -/
theorem event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hS : Stay r α c e t) :
    (tgt r α c (t + 1) = tgt r α c t ∧ Mv (plc r α c t) (tgt r α c t) (plc r α c (t + 1))) ∨
      ∃ i, tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧ (∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) ∧
        Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := by
  rcases SevenSpanMid.ev_cases (SevenSpan.run_units hr hn h2 hS.framed) with h | ⟨i, h1, h3, h4, -⟩
  · exact .inl h
  by_cases h : tgt r α c (t + 1) i = tgt r α c t i
  · refine .inl ⟨funext fun j => ?_, fun j => ⟨0, le_rfl, zero_le_one, by rw [h3]; unfold partWay; simp⟩⟩
    by_cases hj : j = i
    · rw [hj]; exact h
    · exact h4 j hj
  · refine .inr ⟨i, h1, h3, h4, (look_turn hδ hr hn h2 hS (SevenMixed.looks_of_change hr fun h' => h ?_)).2⟩
    unfold tgt shape; rw [h']

/-- A run after the time `s` that is not over and never at rest up to the time `T`, as long as the bounds hold. -/
structure Going (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (A : Fin w.1.n → Prop)
    (s T : ℕ) : Prop where
  pos : 0 < δ
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  odd : Odd w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  stay : ∀ t ≥ s, Stay r α c e t
  lead : Leads (plc r α c s) 0 l
  crew : Three3 w.1.col l A
  goes : ∀ t, s ≤ t → t ≤ T → Base w.1.col (plc r α c t) (tgt r α c t) l v →
    tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h

/-- The state at time `t` is `In`. -/
abbrev InAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (A : Fin w.1.n → Prop) (t : ℕ) : Prop :=
  In w.1.col (plc r α c t) (tgt r α c t) l v A

/-- The state at time `t` is `Ex`. -/
abbrev ExAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l : Fin w.1.n) (t : ℕ) (g a b : Fin w.1.n) : Prop :=
  Ex w.1.col (plc r α c t) (tgt r α c t) l v g a b

namespace Going

variable (G : Going r α c v e l A s T)
include G

theorem fix (ht : s ≤ t) : Fix w.1.col (plc r α c t) (tgt r α c t) e l :=
  ⟨G.odd, G.n5, G.two, w.2.2.2, fun j => ((G.stay t ht).2 j).1, fun j => ((G.stay t ht).2 j).2,
    SevenReturns.lead_same G.n5 (G.stay s le_rfl) (G.stay t ht) G.lead⟩

theorem in_step (ht : s ≤ t) (hT : t ≤ T) (I : InAt r α c v l A t) :
    (InAt r α c v l A (t + 1) ∧
      Keep w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∨ ∃ g a b, ExAt r α c v l (t + 1) g a b := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  obtain ⟨hne, hW⟩ := G.goes t ht hT I.ba
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · try unfold InAt
    try unfold ExAt
    rw [h1] at C' ⊢
    exact .inl (I.move C h3 C')
  · try unfold InAt
    try unfold ExAt
    rw [h3]
    by_cases hi : i = l
    · subst hi; exact I.lead_look C G.crew hne hW h1 h4 hT
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact I.foll_look C G.crew hne hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩

theorem ex_step (ht : s ≤ t) (hT : t ≤ T) (E : ExAt r α c v l t g a b) :
    ExAt r α c v l (t + 1) g a b ∧ Kept (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l v := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  obtain ⟨-, hW⟩ := G.goes t ht hT E.ba
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · try unfold InAt
    try unfold ExAt
    rw [h1] at C' ⊢
    exact E.move C h3 C'
  · try unfold InAt
    try unfold ExAt
    rw [h3]
    by_cases hi : i = l
    · subst hi; exact E.lead_look C hW h1 h4 hT
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact E.foll_look C hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩

theorem ex_run (ht : s ≤ t) (E : ExAt r α c v l t g a b) (hu : t ≤ u) (hT : u ≤ T) : ExAt r α c v l u g a b := by
  induction u, hu using Nat.le_induction with
  | base => exact E
  | succ u hu ih => exact (G.ex_step (by omega) (by omega) (ih (by omega))).1

theorem far_run (ht : s ≤ t) (E : ExAt r α c v l t g a b) (h : 1 / 9 < rad v (plc r α c t l)) (hu : t ≤ u) (hT : u ≤ T) :
    1 / 9 < rad v (plc r α c u l) ∧ ∀ j, j ≠ l → tgt r α c t j = plc r α c t j → tgt r α c u j = plc r α c u j := by
  induction u, hu using Nat.le_induction with
  | base => exact ⟨h, fun _ _ h => h⟩
  | succ u hu ih =>
    obtain ⟨h1, h3⟩ := ih (by omega)
    obtain ⟨h4, h5⟩ := (G.ex_step (by omega) (by omega) (G.ex_run ht E hu (by omega))).2 h1
    exact ⟨h4, fun j hj h => h5 j hj (h3 j hj h)⟩

/-- In service follower `j` rests or is called; or the leader has left. -/
theorem idle_run (ht : s ≤ t) (hj : j ≠ l)
    (h : (InAt r α c v l A t ∧ (tgt r α c t j = plc r α c t j ∨ Cu w.1.col (plc r α c t) (tgt r α c t) l v j)) ∨ ∃ g a b, ExAt r α c v l t g a b)
    (hu : t ≤ u) (hT : u ≤ T) :
    (InAt r α c v l A u ∧ (tgt r α c u j = plc r α c u j ∨ Cu w.1.col (plc r α c u) (tgt r α c u) l v j)) ∨ ∃ g a b, ExAt r α c v l u g a b := by
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u hu ih =>
    rcases ih (by omega) with ⟨I, h⟩ | ⟨g, a, b, E⟩
    · rcases G.in_step (by omega) (by omega) I with ⟨I', K⟩ | h'
      · exact .inl ⟨I', K.1 j hj h⟩
      · exact .inr h'
    · exact .inr ⟨g, a, b, (G.ex_step (by omega) (by omega) E).1⟩

/-- A call while the leader rests goes on; or the leader has left. -/
theorem call_run (ht : s ≤ t) (hj : j ≠ l)
    (h : (InAt r α c v l A t ∧ tgt r α c t l = plc r α c t l ∧
      (∀ i, i ≠ l → tgt r α c t i = plc r α c t i ∨ Cu w.1.col (plc r α c t) (tgt r α c t) l v i) ∧
      Cu w.1.col (plc r α c t) (tgt r α c t) l v j) ∨ ∃ g a b, ExAt r α c v l t g a b) (hu : t ≤ u) (hT : u ≤ T) :
    (InAt r α c v l A u ∧ tgt r α c u l = plc r α c u l ∧
      (∀ i, i ≠ l → tgt r α c u i = plc r α c u i ∨ Cu w.1.col (plc r α c u) (tgt r α c u) l v i) ∧
      Cu w.1.col (plc r α c u) (tgt r α c u) l v j) ∨ ∃ g a b, ExAt r α c v l u g a b := by
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u hu ih =>
    rcases ih (by omega) with ⟨I, h1, h3, h4⟩ | ⟨g, a, b, E⟩
    · rcases G.in_step (by omega) (by omega) I with ⟨I', K1, K2⟩ | h'
      · obtain ⟨k1, -, k3⟩ := K2 h1 h3
        exact .inl ⟨I', k1, fun i hi => K1 i hi (h3 i hi), k3 j hj h4⟩
      · exact .inr h'
    · exact .inr ⟨g, a, b, (G.ex_step (by omega) (by omega) E).1⟩

/-- **Such a run has fewer than six epochs.** -/
theorem short (I : InAt r α c v l A s) (hE : r.EpochsBetween 6 s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 5) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u4, e4, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u5, e5, e6⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have l6 := epochs_le e6
  have rest : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i := fun ht h =>
    (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1
  obtain ⟨j₁, hj₁⟩ : ∃ j, j ≠ l := by
    obtain ⟨p, -, hp, -⟩ := G.crew.two; exact ⟨p, G.crew.foll p hp⟩
  have all : ∀ t, s ≤ t → t ≤ T → InAt r α c v l A t ∨ ∃ g a b, ExAt r α c v l t g a b := fun t h1 h3 => by
    induction t, h1 using Nat.le_induction with
    | base => exact .inl I
    | succ t h1 ih =>
      rcases ih (by omega) with h | ⟨g, a, b, h⟩
      · exact (G.in_step h1 (by omega) h).imp_left And.left
      · exact .inr ⟨g, a, b, (G.ex_step h1 (by omega) h).1⟩
  -- one epoch: the old moves have ended
  have h1 : ∀ i, i ≠ l → (InAt r α c v l A u1 ∧ (tgt r α c u1 i = plc r α c u1 i ∨ Cu w.1.col (plc r α c u1) (tgt r α c u1) l v i)) ∨
      ∃ g a b, ExAt r α c v l u1 g a b := fun i hi => by
    obtain ⟨a, a1, a2, a3⟩ := looks_in e1 i
    exact G.idle_run a1 hi ((all a a1 (by omega)).imp_left fun h => ⟨h, .inl (rest a1 a3)⟩) a2.le (by omega)
  -- two epochs more: the leader has left
  have h3 : ∃ g a b, ExAt r α c v l u3 g a b := by
    obtain ⟨a, a1, a2, a3⟩ := looks_in e2 l
    have hyl := rest (by omega) a3
    have ha := fun i hi => G.idle_run l1 hi (h1 i hi) a1 (by omega)
    rcases ha j₁ hj₁ with ⟨I, -⟩ | ⟨g, a', b', E⟩
    swap
    · exact ⟨g, a', b', G.ex_run (by omega) E (by omega) (by omega)⟩
    by_cases hex : ∃ g a' b', ExAt r α c v l a g a' b'
    · obtain ⟨g, a', b', E⟩ := hex
      exact ⟨g, a', b', G.ex_run (by omega) E (by omega) (by omega)⟩
    have hw : ∀ i, i ≠ l → tgt r α c a i = plc r α c a i ∨ Cu w.1.col (plc r α c a) (tgt r α c a) l v i := fun i hi =>
      ((ha i hi).resolve_right hex).2
    obtain ⟨j, hj, hjp⟩ : ∃ j, j ≠ l ∧ tgt r α c a j ≠ plc r α c a j := by
      by_contra hno
      push Not at hno
      exact (G.goes a (by omega) (by omega) I.ba).1 (funext fun j => by
        by_cases hj : j = l
        · rw [hj]; exact hyl
        · exact hno j hj)
    obtain ⟨d, d1, d2, d3⟩ := looks_in e3 j
    rcases G.call_run (u := d) (by omega) hj (.inl ⟨I, hyl, hw, (hw j hj).resolve_left hjp⟩) (by omega) (by omega) with
      ⟨I', k1, k3, k4⟩ | ⟨g, a', b', E⟩
    · exfalso
      refine (G.goes d (by omega) (by omega) I'.ba).1 (funext fun i => ?_)
      by_cases hi : i = l
      · rw [hi]; exact k1
      rcases k3 i hi with h | h
      · exact h
      · rw [(G.fix (by omega)).cu_one hi hj h k4]; exact rest (by omega) d3
    · exact ⟨g, a', b', G.ex_run (by omega) E (by omega) (by omega)⟩
  obtain ⟨g, a', b', E⟩ := h3
  -- one epoch: it is outside the circle
  obtain ⟨a4, x1, x2, x3⟩ := looks_in e4 l
  have E4 := G.ex_run (by omega) E x1 (by omega)
  have far4 : 1 / 9 < rad v (plc r α c a4 l) := by rw [← rest (by omega) x3]; exact E4.dy
  -- one epoch: all followers rest
  have h5 : ∀ i, i ≠ l → tgt r α c u5 i = plc r α c u5 i := fun i hi => by
    obtain ⟨a5, z1, z2, z3⟩ := looks_in e5 i
    have E5 := G.ex_run (by omega) E4 (u := a5) (by omega) (by omega)
    exact (G.far_run (by omega) E5 (G.far_run (by omega) E4 far4 (by omega) (by omega)).1 z2.le (by omega)).2 i hi (rest (by omega) z3)
  -- one epoch: the leader rests too
  obtain ⟨a6, z1, z2, z3⟩ := looks_in e6 l
  have E5 := G.ex_run (by omega) E4 (u := u5) (by omega) (by omega)
  have E6 := G.ex_run (by omega) E5 z1 (by omega)
  have f6 := (G.far_run (by omega) E5 (G.far_run (by omega) E4 far4 (by omega) (by omega)).1 z1 (by omega)).2
  refine (G.goes a6 (by omega) (by omega) E6.ba).1 (funext fun i => ?_)
  by_cases hi : i = l
  · rw [hi]; exact rest (by omega) z3
  · exact f6 i hi (h5 i hi)

end Going

/-- **The named class.**  Three followers, not all of one colour, rest exactly on the row `ρ`: rule W gave them no target.  The other
followers can have any pending move of the state `Dropped`. -/
def Crowd (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (s : ℕ) : Prop :=
  ∃ A : Fin w.1.n → Prop, (∃ a b d, A a ∧ A b ∧ A d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d) ∧ (∃ a b, A a ∧ A b ∧ w.1.col a ≠ w.1.col b) ∧
    ∀ a, A a → Inner w.1.n (placesAt r α c s a).1 ∧ aimsAt r α c s a = placesAt r α c s a ∧ (placesAt r α c s a).2 = ρ

/-- **From a dropped row with a crowd, odd `n ≥ 5`: within six epochs the start is over or all robots rest**, near the row. -/
theorem soon_of_crowd (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (hC : Crowd r α c ρ s) (hE : r.EpochsBetween 6 s T) :
    Soon r α c (ρ * α) s T := by
  by_contra hno
  obtain ⟨hα, e, he⟩ := id hFr
  have hst : Stay r α c e s := ⟨hα, he⟩
  have st : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 hst
  obtain ⟨b, l, hl⟩ := Settle.lead_ex (x := plc r α c s) (e := e) hn fun j => (he j).1
  obtain rfl := (base_odd ho).1 hl.1
  have hl : Leads (plc r α c s) 0 l := hl
  have hc : ∀ j, FCol w.1.n (e j) (plc r α c s j).1 := fun j => (he j).1
  have inn : ∀ {j}, Inner w.1.n (plc r α c s j).1 ↔ j ≠ l := foll_iff ho hn hc hl
  obtain ⟨hdr, hld⟩ := hD
  obtain ⟨hyl, hlt⟩ := hld l hl
  have hyl : tgt r α c s l = plc r α c s l := hyl
  have hlt : |(plc r α c s l).1| < 2 / 5 := hlt
  have hY : (plc r α c s l).2 = ρ := (hdr.lead l hl).1
  have fo : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2 ∧ (plc r α c s j).2 ≤ ρ :=
    fun j hj => hdr.foll j (inn.2 hj)
  obtain ⟨A, ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩, ⟨p, q, hp, hq, hpq⟩, hA⟩ := hC
  have hA : ∀ a, A a → a ≠ l ∧ tgt r α c s a = plc r α c s a ∧ (plc r α c s a).2 = ρ := fun a ha =>
    ⟨inn.1 (hA a ha).1, (hA a ha).2.1, (hA a ha).2.2⟩
  have crew : Three3 w.1.col l A := by
    refine ⟨fun a ha => (hA a ha).1, fun i j => ?_, p, q, hp, hq, fun h => hpq (SevenSpanMid.rr_col h)⟩
    by_contra hno
    push Not at hno
    have xa := hno a ha
    have xb := hno b hb
    have xd := hno d hd
    by_cases h1 : a = i
    · have h3 := xb fun h => ab (h1.trans h.symm)
      have h4 := xd fun h => ad (h1.trans h.symm)
      exact bd (h3.trans h4.symm)
    · have h3 := xa h1
      by_cases h4 : b = i
      · exact ad (h3.trans (xd fun h => bd (h4.trans h.symm)).symm)
      · exact ab (h3.trans (xb h4).symm)
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have G : Going r α c ρ e l A s T := ⟨hδ, hr, hn, ho, h2, st, hl, crew, fun t t1 t2 B => by
    have hN : NearRow r α (ρ * α) t := near_of_close hα B.close
    refine ⟨fun h => hno ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨t, t1, t2, .inl (.inr (.inl ?_)), hN⟩⟩
    exact B.settled ⟨ho, hn, h2, w.2.2.2, fun j => ((st t t1).2 j).1, fun j => ((st t t1).2 j).2,
      SevenReturns.lead_same hn hst (st t t1) hl⟩ h⟩
  refine G.short ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, fun _ => .inl ?_⟩, fun j hj => .inl (fo j hj).1, fun a ha => .inl ⟨(hA a ha).2.1, .inl (hA a ha).2.2⟩,
    fun _ _ => ?_, ?_, fun _ => .inl hyl⟩ hE
  · obtain ⟨h1, h3, h4⟩ := fo j hj
    exact ⟨by linarith, h3, h4⟩
  · rw [hY]; exact ⟨by linarith, le_rfl⟩
  · rw [hyl, hY]; exact ⟨by linarith, le_rfl⟩
  · rw [hyl]; exact mul_self_nonneg _
  · rw [hyl]; exact id
  · rw [hyl]; exact hlt
  · rw [hyl, hY]; constructor <;> linarith
  · by_cases h0 : (plc r α c s l).1 = 0
    · exact .inr (.inr ⟨h0, .inr (by rw [hyl])⟩)
    · exact .inl ⟨h0, by rw [hyl]; exact Out.self h0⟩

/-! ## What follows for `HeldEnds` -/

/-- **`HeldEnds` for the named class**: the states `Held` that are dropped rows with a crowd. -/
theorem heldEnds_crowd : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
    (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l → Dropped r α c ρ t₁ → Crowd r α c ρ t₁ →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → Soon r α c (ρ * α) t₁ T := by
  refine ⟨6, fun δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs h hD hC T hT => ?_⟩
  have h1 := (SevenRowRest.budget hδ hE.framed.1 hn hE.size).1
  exact soon_of_crowd hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t₁ hs) hD hC (epochs_fewer hT (by omega))

/-- **The statement that is still missing for odd `n`, now smaller** (STATED ONLY): `HeldEnds` only for the runs in which no dropped row between the entry
and the state `Held` has a crowd. -/
def LooseEnds : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → Dropped r α c ρ t₀ → ¬ Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  Soon r α c (ρ * α) t₁ T

theorem looseEnds_of_held (h : HeldEnds) : LooseEnds := by
  obtain ⟨K, h⟩ := h
  exact ⟨K, fun δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH _ => h δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ hs hH⟩

/-- **After an entry of an odd team the start is over or all robots rest, in time, if `LooseEnds` holds.** -/
theorem rowSoon_of_loose (h : LooseEnds) : RowSoon := by
  obtain ⟨K, h⟩ := h
  refine ⟨93 + (6 + K), fun δ hδ w hn ho h2 r hr α c s hE T hT => ?_⟩
  have h1 := (SevenRowRest.budget hδ hE.framed.1 hn hE.size).1
  rw [add_mul] at hT
  obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hT
  obtain ⟨ρ, hρ, hY⟩ := row_height hE.framed.1 hE.row
  rw [← hY]
  rcases soon_or_held hδ hn ho h2 hr hE.framed hE.row hE.size hρ e₁ with ⟨u, a, b, h'⟩ | ⟨t₁, l, a, b, h'⟩
  · exact ⟨u, a, b.trans (epochs_le e₂), h'⟩
  by_cases hC : ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ Dropped r α c ρ t₀ ∧ Crowd r α c ρ t₀
  · obtain ⟨t₀, b1, b3, hD, hC⟩ := hC
    have hE6 : 6 ≤ (6 + K) * epochs δ w.1 := by nlinarith
    obtain ⟨u, a', b', h''⟩ := soon_of_crowd hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t₀ b1) hD hC
      (epochs_earlier (b3.trans b) (epochs_fewer e₂ hE6))
    exact ⟨u, b1.trans a', b', h''⟩
  · push Not at hC
    obtain ⟨u, a', b', h''⟩ := h δ hδ w hn ho h2 r hr α c ρ s t₁ l hE hρ a h' (fun t₀ b1 b3 hD => hC t₀ b1 b3 hD) T
      (epochs_earlier b (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_left K 6))))
    exact ⟨u, a.trans a', b', h''⟩

/-- **Every odd team separates under our program, if `LooseEnds` holds.** -/
theorem separates_of_loose (h : LooseEnds) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  separates_of_rowSoon (rowSoon_of_loose h)

end runs

end SevenOddHeld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
