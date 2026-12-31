module

public import MobilityMatters.Survey.Separation.Async.SevenRow
public import MobilityMatters.Survey.Separation.Async.SixRun

@[expose] public section

/-!
# Seventh revision for `separation/async`: `RowOver`, the old moves of the leader through `2/5`, for odd `n`

Hub task 7172.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`RowOver` is neither proved nor refuted here.**  For odd `n` it is reduced to one narrower statement, `CalledEnds`; for even
`n` nothing new is proved.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188, `n` odd: with the leader below `ρ` and more than `1/3` from `(0, ρ)`, and two followers at any heights not below `ρ`, nothing is sound | `SevenRowRest.unsound_above` | PROVED |
| ours, `n` odd: from there to a settled break in `2 N + 1` epochs, with any pending moves of the followers | `SevenRowRest.far_ends` | PROVED |
| ours, `n` odd: one *Look* of a follower while the leader is off the middle column | `SevenRowRest.off_follower` | PROVED |
| ours, `n` odd: the old move ends within one epoch, all followers at most `1/10` below the row, also if rule W has acted | `SevenRowRest.old_ends` | PROVED |
| ours, `n` odd: from there, if the leader is off the middle column, not at `2/5`, and has no good *Look*, the start is over in `3 N + 2` epochs | `SevenRowRest.drop_ends` | PROVED |
| ours, S5 for `n` odd, `C = 93`, **if rule W gives no follower a target during the old move** | `SevenRowRest.rowOver_odd_quiet` | PROVED, a special case of `RowOver` |
| ours, S5 for `n` odd, `C = 93`, **except for an old move from `2/5` or farther out to a point nearer than `2/5`**; it may end at `2/5` | `SevenRowRest.rowOver_odd_end` | PROVED, a special case of `RowOver` |
| ours: what is left for odd `n` | `SevenRowRest.CalledEnds` | STATED ONLY, **OPEN**, searched |
| ours, S5 for all odd `n` | `SevenRowRest.rowOver_odd_of : CalledEnds → RowOverFor Odd` | PROVED (CONDITIONAL: `CalledEnds`) |
| ours, S5 | `RowOver` by `SevenRowRest.rowOver_of` | PROVED (CONDITIONAL: `CalledEnds`, and `RowOverFor` for even `n`, which is false) |
| ours, S5 without a hypothesis | `RowOver` | REFUTED: `not_rowOver` (`Async/SevenRowInside.lean`, task 7193); for odd `n` **OPEN** |

`N` is a number of least moves with `3 κ + 3 ≤ N min (δ/α) (1/10)`, `κ` the number of colours.  A good *Look* (`Good`) of the
leader is one in a sound view or a homecoming.  The two exceptions in the special cases are gaps of our proof, not
restrictions of the paper.

## Why

An old target of rule C is between the place of the middle leader and the middle, so the leader passes `2/5` at most once.
While it is there, rule W sends followers to `1/10` below the row.  Afterwards the leader rests at distance less than `2/5` from
the middle, and such moves can still be pending.

If it now breaks beside the middle column, it stays on its side.  Signals go only to followers on that side, so at least two
followers, on the other side, stay within `1/10` of the row.  They give the lowest row of a signal and, once the leader is
below, they make every view unsound.

## What is left (a flat list)

1. `CalledEnds`, `n` odd.  The leader rests on the middle column, or it gets a good view while a move of rule W is pending.  It can
   then serve followers under a row that is not the last height of the others, on both sides of the middle, until a
   pending move makes the places unsound.  By hand, not proved: after two epochs these moves are over, and then a good *Look*
   is a clean state or a homecoming.  To prove: the invariant of a service under such moves (`Six.Service.InOrder` with the
   pending targets replaced by the places), and that no follower reads a last signal while the leader is on the column.
   `far_ends` is the last step in the cases in which two followers stay high; if all but one are served, another reason
   for an unsound view is needed.
2. Even `n`, every case.  Nothing is proved here.

`CalledEnds` speaks about all states `Dropped`, also those that no run may reach, so a refutation of it would not by itself
refute `RowOver`.

## Search: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 13 CPU-minutes: beam search
scored by the epochs before the start is over; stops at all special points and at the distance `δ`.  Let
`N' = ⌈(n - 1) / δ⌉`; `RowOver` allows `C n N'`.

* **Level rows**, `n` odd with old targets of the middle leader (places `1/2, …, 2/5`, targets `2/5, …, 0` and abscissae of
  signals), `n` even with idle leaders at any offsets.  Longest starts divided by `N'`: `n = 5`: `3.0`; `n = 6`: `2.2`; `n = 7`:
  `2.5`; `n = 8`: `1.1`.  No loop; lowest target `3 κ + 5/2` below the row, the statement allows `3 κ + 3`.
* **States `Dropped`** with random pending moves, `n = 5, 7, 9`: at most `2.8 N'`, no loop, lowest target `3 κ + 13/5`.
* **The longest run found** (`n = 5`): the leader passes `2/5`, a follower gets a target `1/10` lower and does not move; the
  leader stops in the middle, serves another follower under the row, and then the first one falls.
* **Control**: from the start of `SevenPhi.bad_run` the same program finds the rise of `phi` by `2`.
* **Not searched**: `n > 9`, more than three colours; for `δ = 1/8` the depth of the beam was not enough to end the runs.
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

namespace SevenRowRest

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (Mode Close toward_side break_dest abs_mix side_mix offs_mid)

variable {n m : ℕ}

/-! ## A leader below a height, out of reach -/

/-- **Out of reach nothing is sound**, for odd `n`: the leader is off its base column, not above `ρ`, and more than `1/3`
from `(0, ρ)`; two followers are not below `ρ`, at any heights. -/
theorem unsound_above (ho : Odd n) {K : Finset (Fin m)} {S : GridView m} {ρ : ℝ}
    (hK : ∀ q ∈ S, q.2 ∈ K) {l : (ℝ × ℝ) × Fin m} (hl : l ∈ S) (hw : Wide l.1.1 0)
    (hone : ∀ l' ∈ S, Wide l'.1.1 0 → l'.1 = l.1) (hx : l.1.1 ≠ 0) (hy : l.1.2 ≤ ρ)
    (hd : 1 / 9 < l.1.1 ^ 2 + (l.1.2 - ρ) ^ 2) {q q' : (ℝ × ℝ) × Fin m} (hq : q ∈ S) (hq' : q' ∈ S)
    (hf : Foll n q.1.1) (hf' : Foll n q'.1.1) (hc : OnCol n q.1.1) (hc' : OnCol n q'.1.1) (hne : q.1.1 ≠ q'.1.1)
    (h1 : ρ ≤ q.1.2) (h2 : ρ ≤ q'.1.2) : ¬ Sound n K S := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have own : ∀ u : ℝ, Own 0 u := fun u => by show 0 ≤ u * 0; rw [mul_zero]
  have low : ∀ {Ξ}, Reach n K S 0 Ξ l.1 → Ξ < ρ := by
    intro Ξ h
    have h := SevenRow.reach_disc h
    rw [sub_zero] at h
    by_contra hge
    nlinarith [not_lt.1 hge]
  have off_row : ∀ {Ξ}, Ξ < ρ → ∀ p : (ℝ × ℝ) × Fin m, ρ ≤ p.1.2 → ¬ Right K Ξ p := by
    intro Ξ h p hp hr
    have hr : p.1.2 = Ξ - ((rk K p.2 : ℕ) + 1 / 2) := hr
    have : (0 : ℝ) ≤ (rk K p.2 : ℕ) := Nat.cast_nonneg _
    linarith
  rintro ⟨-, Ξ, ⟨-, hs, hr⟩ | ⟨-, hr⟩⟩
  · have a := low (hr 0 hb l hl hw)
    have down : ∀ p ∈ S, Foll n p.1.1 → ρ ≤ p.1.2 → l.1 = sigOf n K 0 Ξ p := by
      intro p hp hpf hpρ
      rcases hs p hp hpf with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
      · have h : p.1.2 = Ξ := h
        linarith
      · exact absurd h (off_row a p hpρ)
      · obtain rfl := (base_odd ho).1 hb'
        rw [← hone l' hl' hw', h]
    have e := (down q hq hf h1).symm.trans (down q' hq' hf' h2)
    obtain ⟨i, s, hi, hin, hs1, e1⟩ := col_offset hb hc (own _) hf
    obtain ⟨i', s', hi', hin', hs1', e1'⟩ := col_offset hb hc' (own _) hf'
    unfold sigOf at e
    rw [e1, e1'] at e
    obtain ⟨-, rfl, rfl, -⟩ := p4_decode n K.card 0 Ξ Ξ i i' _ _ s s' hi hi' hin hin' (rk_pos (hK q hq)) (rk_le K _)
      (rk_pos (hK q' hq')) (rk_le K _) hs1 hs1' e
    exact hne (e1.trans e1'.symm)
  · rcases hr 0 hb l hl hw with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact hx h
    · exact hx (congrArg Prod.fst h)
    · exact hx h
    · exact off_row (low h) q h1 (hall q hq hf)
    · exact hx h

variable {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ R : ℝ} {κ : ℕ}

/-- **The leader is out of reach** below `ρ` (for odd `n`): off its base column, not above `ρ`, more than `1/3` from
`(0, ρ)`; two followers are not below `ρ`. -/
structure Beyond (x : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ ∧ 1 / 9 < (x l).1 ^ 2 + ((x l).2 - ρ) ^ 2
  two : ∃ f f', f ≠ f' ∧ (Inner n (x f).1 ∧ ρ ≤ (x f).2) ∧ Inner n (x f').1 ∧ ρ ≤ (x f').2

theorem Beyond.not_home (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Beyond x ρ) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨f, -, -, ⟨hf, e1⟩, -⟩ := h.two
  obtain ⟨a, a1, -⟩ := h.lead l hl
  obtain ⟨⟨c1, -⟩, c2⟩ := h2 0 l hl
  have h0 : 0 < offs 0 (x l).1 := lt_of_le_of_ne c1 fun e => a (SevenOver.offs_zero e.symm)
  linarith [h1 f hf]

/-- The places in the view of robot `i`, with any colours of `K` for the robots, are not sound. -/
theorem Beyond.not_sound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Beyond x ρ) {K : Finset (Fin m)} {S : GridView m}
    {v : ℝ} (hK : ∀ q ∈ S, q.2 ∈ K) (hS : ∀ q ∈ S, ∃ j, q.1 = ((x j).1, (x j).2 - v))
    (hS' : ∀ j, ∃ c, (((x j).1, (x j).2 - v), c) ∈ S) : ¬ Sound n K S := by
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨f, f', hne, ⟨hf, e1⟩, hf', e1'⟩ := h.two
  obtain ⟨a, a1, a2⟩ := h.lead l hl
  obtain ⟨cl, hcl⟩ := hS' l
  obtain ⟨cf, hcf⟩ := hS' f
  obtain ⟨cf', hcf'⟩ := hS' f'
  have foll : ∀ {u : ℝ}, Inner n u → Foll n u := fun hu b hb hN => hu b hb (wide_of_near hN)
  have col : ∀ {g}, Inner n (x g).1 → OnCol n (x g).1 := fun {g} hg => ⟨e g, (e g).isLt, inner_at hn hc hg⟩
  refine unsound_above ho (ρ := ρ - v) hK hcl hl.2 (fun l' hl' hw' => ?_) a (by show (x l).2 - v ≤ ρ - v; linarith) ?_ hcf hcf'
    (foll hf) (foll hf') (col hf) (col hf') (fun h => hne ?_) (by show _ ≤ (x f).2 - v; linarith)
    (by show _ ≤ (x f').2 - v; linarith)
  · obtain ⟨j, hj⟩ := hS l' hl'
    rw [hj] at hw' ⊢
    rw [lead_one hn hc (show Leads x 0 j from ⟨hl.1, hw'⟩) hl]
  · show 1 / 9 < (x l).1 ^ 2 + ((x l).2 - v - (ρ - v)) ^ 2
    rw [sub_sub_sub_cancel_right]; exact a2
  · have h : (x f).1 = (x f').1 := h
    rw [inner_at hn hc hf, inner_at hn hc hf'] at h
    have : ((e f : ℕ) : ℝ) = (e f' : ℕ) := by linarith
    exact e.injective (Fin.ext (by exact_mod_cast this))

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

/-- **A follower stays** when the leader is out of reach, if the break is not complete. -/
theorem beyond_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Beyond x ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home ho hn hc)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨⟨c, hcK, f, hf, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      refine h.not_sound ho hn hc (v := (x i).2) (fun q hq => ?_) (fun q hq => ?_) (fun j => ?_) hS
      · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
        show (if Inner n q.1.1 then q.2 else f q.1) ∈ _
        split_ifs
        · rcases Finset.mem_insert.1 hp with rfl | hp
          · exact hcK
          · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · exact hf _
      · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨i, by rw [sub_self]⟩
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
          exact ⟨j, rfl⟩
      · by_cases hj : j = i
        · subst hj
          rw [sub_self]
          exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩⟩
        · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩⟩
    · exact hs
  · exact absurd hi hi'

/-- **The leader breaks** when it is out of reach, if the break is not complete. -/
theorem beyond_leader (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Beyond x ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Leads x 0 i) :
    BreakMove σ n (palette col).card Q 0 (x i).1 s := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨hi', -⟩ | ⟨-, b, hb, -, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home ho hn hc)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · exact absurd hi.2 (hi' 0 hi.1)
  · obtain rfl := (base_odd ho).1 hb
    rcases hs with ⟨⟨c, hcK, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      refine h.not_sound ho hn hc (v := (x i).2) (fun q hq => ?_) (fun q hq => ?_) (fun j => ?_) hS
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hcK
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨i, by rw [sub_self]⟩
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
          exact ⟨j, rfl⟩
      · by_cases hj : j = i
        · subst hj
          exact ⟨c, by rw [sub_self]; exact Finset.mem_insert_self _ _⟩
        · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem hj)⟩
    · exact hs

end views

/-! ## The pending move of a leader in a break -/

/-- A *Look* in a break gives a pending move of the kinds of `SevenRow.Mode`.  The last clause is the progress: outwards,
or deep, or down. -/
theorem mode_look {q W : ℝ} (hq : 0 ≤ q) {a z s : ℝ × ℝ} (hf : ∃ f, Inner n (x f).1 ∧ (x f).2 = W) (hR : W ≤ R)
    (hT : SevenOver.Toward q a z s)
    (hd : (|a.1| ≤ 2 / 5 ∧ W + 1 / 10 < a.2 ∧ ∃ T, 0 ≤ a.1 * T ∧ |T| = 1 / 2 ∧ s = (T, 0)) ∨
       (a.2 + 2 * (κ : ℝ) + 2 ≤ W ∧ ∃ T, 0 ≤ a.1 * T ∧ |T| = 2 / 5 ∧ s = (T, 0)) ∨
       (|a.1| ≠ 2 / 5 ∧ W < a.2 + 2 * (κ : ℝ) + 2 ∧ s = (a.1, W - 2 * (κ : ℝ) - 2 - a.2))) :
    Mode κ x R a z ∧ (∀ L, L ≤ a.2 → L ≤ W - 2 * κ - 2 → L ≤ z.2) ∧
      ((|a.1| + min q (1 / 10) ≤ |z.1| ∧ z.2 = a.2) ∨ a.2 ≤ R - 2 * κ - 2 ∨
        (z.1 = a.1 ∧ (z.2 ≤ R - 2 * κ - 2 ∨ z.2 ≤ a.2 - q))) := by
  obtain ⟨f, hf, e1⟩ := hf
  rcases hd with ⟨d, d1, T, t1, t2, rfl⟩ | ⟨d, T, t1, t2, rfl⟩ | ⟨d, d1, rfl⟩
  · obtain ⟨g1, g2, g3, -⟩ := toward_side hq hT t1 t2
    obtain ⟨g3, -, g4⟩ := g3 (by linarith)
    refine ⟨.inr (.inl ⟨g1, g2, g3, f, hf, by linarith⟩), fun L h _ => by rw [g1]; exact h, .inl ⟨?_, g1⟩⟩
    rcases le_max_iff.1 g4 with g4 | g4
    · linarith [min_le_right q (1 / 10)]
    · linarith [min_le_left q (1 / 10)]
  · obtain ⟨g1, g2, g3, g4⟩ := toward_side hq hT t1 t2
    refine ⟨.inr (.inr ⟨g1, by linarith, g2, ?_⟩), fun L h _ => by rw [g1]; exact h, .inr (.inl (by linarith))⟩
    rcases le_total |a.1| (2 / 5) with k | k
    · exact .inl ⟨(g3 k).1, (g3 k).2.1⟩
    · exact .inr ⟨(g4 k).1, (g4 k).2.1⟩
  · obtain ⟨g1, g2, g3, g4⟩ := hT.vert hq (by linarith)
    refine ⟨.inl ⟨g1, d, g3⟩, fun L _ h => h.trans g2, .inr (.inr ⟨g1, ?_⟩)⟩
    rcases le_max_iff.1 g4 with g4 | g4
    · left; linarith
    · right; linarith

/-- The kind of a pending move of the leader stays when followers move, if none that is low rises. -/
theorem mode_mono {a z : ℝ × ℝ} (hM : Mode κ x R a z) (hx : ∀ f, Inner n (x f).1 → (x f).2 + 1 / 10 < a.2 →
    Inner n (x' f).1 ∧ (x' f).2 ≤ (x f).2) : Mode κ x' R a z := by
  refine hM.imp id (Or.imp ?_ id)
  rintro ⟨c, c1, c2, f, hf, c3⟩
  obtain ⟨h1, h2⟩ := hx f hf c3
  exact ⟨c, c1, c2, f, h1, by linarith⟩

/-- **The leader moves on in a break**: the same kind of move, on the same side, not up; farther out, or deep. -/
theorem mode_step {a z p : ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hp : p = partWay a z β) (ha : a.1 ≠ 0)
    (hM : Mode κ x R a z) : Mode κ x R p z ∧ 0 < a.1 * p.1 ∧ (p.2 ≤ a.2 ∧ z.2 ≤ p.2) ∧
      (|a.1| ≤ |p.1| ∨ p.2 = a.2 ∧ a.2 ≤ R - 2 * κ - 2) := by
  have e1 : p.1 = a.1 + β * (z.1 - a.1) := by rw [hp]; rfl
  have e2 : p.2 = a.2 + β * (z.2 - a.2) := by rw [hp]; rfl
  have hpos : 0 < |a.1| := abs_pos.2 ha
  have pos : 0 ≤ a.1 * p.1 → 0 < |p.1| → 0 < a.1 * p.1 := fun h h' =>
    lt_of_le_of_ne h (mul_ne_zero ha (abs_pos.1 h')).symm
  rcases hM with ⟨c, c1, c2⟩ | ⟨c, c1, c2, f, hf, c3⟩ | ⟨c, c1, c2, c3⟩
  · have p1 := mul_nonneg b0 (sub_nonneg.2 c2)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c2)
    rw [c, sub_self, mul_zero, add_zero] at e1
    have k1 : p.2 ≤ a.2 := by linarith
    have k2 : z.2 ≤ p.2 := by linarith
    exact ⟨.inl ⟨by rw [e1]; exact c, by rw [e1]; exact c1, k2⟩, by rw [e1]; exact mul_self_pos.2 ha, ⟨k1, k2⟩,
      .inl (by rw [e1])⟩
  · rw [c, sub_self, mul_zero, add_zero] at e2
    have e3 : |p.1| = |a.1| + β * (|z.1| - |a.1|) := by rw [e1]; exact abs_mix c1 b0 b1
    have p1 := mul_nonneg b0 (sub_nonneg.2 c2)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c2)
    obtain ⟨s1, s2⟩ := side_mix c1 b0 b1
    rw [← e1] at s1 s2
    have k1 : |a.1| ≤ |p.1| := by linarith
    exact ⟨.inr (.inl ⟨by rw [e2]; exact c, s1, by linarith, f, hf, by rw [e2]; exact c3⟩),
      pos s2 (hpos.trans_le k1), ⟨e2.le, by rw [e2, c]⟩, .inl k1⟩
  · rw [c, sub_self, mul_zero, add_zero] at e2
    have e3 : |p.1| = |a.1| + β * (|z.1| - |a.1|) := by rw [e1]; exact abs_mix c2 b0 b1
    obtain ⟨s1, s2⟩ := side_mix c2 b0 b1
    rw [← e1] at s1 s2
    refine ⟨.inr (.inr ⟨by rw [e2]; exact c, by rw [e2]; exact c1, s1, ?_⟩), pos s2 ?_, ⟨e2.le, by rw [e2, c]⟩,
      .inr ⟨e2, c1⟩⟩
    · rw [e3]
      rcases c3 with ⟨c3, c4⟩ | ⟨c3, c4⟩
      · exact .inl ⟨by linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c3)], c4⟩
      · exact .inr ⟨c3, by linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c4)]⟩
    · rw [e3]
      rcases c3 with ⟨c3, -⟩ | ⟨c3, c4⟩
      · linarith [mul_nonneg b0 (sub_nonneg.2 c3)]
      · linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c4)]

/-- **In a break a complete break is a settled one**, if all followers are high enough. -/
theorem mode_settled (ho : Odd n) (hM : ∀ l, Leads x 0 l → Mode κ x R (x l) (y l))
    (hf : ∀ f, Inner n (x f).1 → R - 2 * κ - 2 - 1 / 10 ≤ (x f).2 ∧ R - 2 * κ - 2 - 1 / 10 ≤ (y f).2)
    (hW : ∃ h, WaitX x h) : Settled x y := by
  obtain ⟨k, h1, h2⟩ := hW
  intro b l hl
  obtain ⟨a, a'⟩ := h1 b l hl
  obtain rfl := (base_odd ho).1 hl.1
  unfold Waits
  rw [offs_mid] at a ⊢
  rw [offs_mid]
  rcases hM l hl with ⟨-, c, -⟩ | ⟨-, -, -, f, hf, c⟩ | ⟨-, c, -, c1⟩
  · exact absurd a c
  · linarith [h2 f hf]
  · refine ⟨⟨a, ?_⟩, fun f hf' => ?_⟩
    · rcases c1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
    · obtain ⟨d1, d2⟩ := hf f hf'
      constructor <;> linarith

/-! ## From out of reach to a settled break -/

/-- **The leader is far**: out of reach below `ρ`, in a break; two followers have places and targets not below `ρ`; every
other follower too, or it only falls, not below `ρ - κ - 1/2`; nobody is above `R`. -/
structure Far (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ R : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → ((x l).1 ≠ 0 ∧ (x l).2 ≤ ρ ∧ 1 / 9 < (x l).1 ^ 2 + ((x l).2 - ρ) ^ 2) ∧
    (ρ - 3 * κ - 5 / 2 ≤ (x l).2 ∧ ρ - 3 * κ - 5 / 2 ≤ (y l).2) ∧ Mode κ x R (x l) (y l)
  two : ∃ f f', f ≠ f' ∧ (Inner n (x f).1 ∧ ρ ≤ (x f).2 ∧ ρ ≤ (y f).2) ∧ Inner n (x f').1 ∧ ρ ≤ (x f').2 ∧ ρ ≤ (y f').2
  foll : ∀ f, Inner n (x f).1 → ((x f).2 ≤ R ∧ (y f).2 ≤ R) ∧
    ((ρ ≤ (x f).2 ∧ ρ ≤ (y f).2) ∨ (y f).2 ≤ (x f).2 ∧ ρ - κ - 1 / 2 ≤ (y f).2)

theorem Far.beyond (h : Far κ x y ρ R) : Beyond x ρ :=
  ⟨fun l hl => (h.lead l hl).1, by
    obtain ⟨f, f', hne, ⟨a, a1, -⟩, b, b1, -⟩ := h.two
    exact ⟨f, f', hne, ⟨a, a1⟩, b, b1⟩⟩

theorem Far.floor (h : Far κ x y ρ R) {f : Fin n} (hf : Inner n (x f).1) : ρ - κ - 1 / 2 ≤ (x f).2 ∧ ρ - κ - 1 / 2 ≤ (y f).2 := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rcases (h.foll f hf).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith

theorem Far.settled (ho : Odd n) (hR : R ≤ ρ + 1) (h : Far κ x y ρ R) (hW : ∃ h, WaitX x h) : Settled x y := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  refine mode_settled ho (fun l hl => (h.lead l hl).2.2) (fun f hf => ?_) hW
  obtain ⟨a, b⟩ := h.floor hf
  constructor <;> linarith

/-- A move keeps the leader far. -/
theorem far_move (hR : R ≤ ρ + 1) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Far κ x y ρ R) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Far κ x' y ρ R := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have up : ∀ f (c : ℝ), c ≤ (x f).2 → c ≤ (y f).2 → c ≤ (x' f).2 := fun f c h1 h2 => by
    by_cases hj : f = i
    · subst hj; rw [hi, SevenOver.part_snd]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [hne f hj]; exact h1
  have dn : ∀ f (c : ℝ), (x f).2 ≤ c → (y f).2 ≤ c → (x' f).2 ≤ c := fun f c h1 h2 => by
    by_cases hj : f = i
    · subst hj; rw [hi, SevenOver.part_snd]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [hne f hj]; exact h1
  refine ⟨fun l hl => ?_, ?_, fun f hf => ?_⟩
  · have hl := same_lead hn hc' hc hl
    obtain ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    have mono : ∀ f, Inner n (x f).1 → (x f).2 + 1 / 10 < (x l).2 → Inner n (x' f).1 ∧ (x' f).2 ≤ (x f).2 := fun f hf hlt => by
      refine ⟨same_inner hn hc hc' hf, dn f _ le_rfl ?_⟩
      rcases (h.foll f hf).2 with ⟨d, -⟩ | ⟨d, -⟩
      · linarith
      · exact d
    by_cases hj : l = i
    · subst hj
      obtain ⟨m1, m2, ⟨m3, m4⟩, m5⟩ := mode_step b0 b1 hi a hM
      refine ⟨⟨right_ne_zero_of_mul m2.ne', m3.trans a1, ?_⟩, ⟨a4.trans m4, a4⟩,
        mode_mono m1 fun f hf hlt => mono f hf (hlt.trans_le m3)⟩
      rcases m5 with m5 | ⟨m5, m6⟩
      · have := sq_le_sq.2 m5
        nlinarith
      · rw [m5]; nlinarith [sq_nonneg (x' l).1]
    · rw [hne l hj]
      exact ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, mode_mono hM mono⟩
  · obtain ⟨f, f', hff, ⟨a, a1, a2⟩, b, b2, b3⟩ := h.two
    exact ⟨f, f', hff, ⟨same_inner hn hc hc' a, up f _ a1 a2, a2⟩, same_inner hn hc hc' b, up f' _ b2 b3, b3⟩
  · have hf := same_inner hn hc' hc hf
    obtain ⟨⟨a, a'⟩, d⟩ := h.foll f hf
    refine ⟨⟨dn f _ a a', a'⟩, d.imp (fun d => ⟨up f _ d.1 d.2, d.2⟩) fun d => ⟨up f _ d.1 le_rfl, d.2⟩⟩

/-- A *Look* keeps the leader far, if the break is not complete. -/
theorem far_look {q : ℝ} (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {col : Fin n → Fin m}
    (h : Far (palette col).card x y ρ R) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : SevenOver.Toward q (x i) (y' i) s) (hne : ∀ j, j ≠ i → y' j = y j) : Far (palette col).card x y' ρ R := by
  have stay : Inner n (x i).1 → (y' i).2 = (x i).2 := fun hi => by
    rw [beyond_follower ho hn hc h.beyond hW hQ hs hi] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact le_antisymm c3 c2
  refine ⟨fun l hl => ?_, ?_, fun f hf => ?_⟩
  · obtain ⟨a, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    by_cases hj : l = i
    · subst hj
      obtain ⟨W, ⟨f, hf, e1⟩, -, hd⟩ := break_dest ho hn hc a.1 hW hQ (beyond_leader ho hn hc h.beyond hW hQ hs hl) hl
      have hR : W ≤ R := e1 ▸ (h.foll f hf).1.1
      have hW' := (h.floor hf).1
      rw [e1] at hW'
      obtain ⟨m1, m2, -⟩ := mode_look hq ⟨f, hf, e1⟩ hR hT hd
      exact ⟨a, ⟨a3, m2 _ a3 (by linarith)⟩, m1⟩
    · rw [hne l hj]; exact ⟨a, ⟨a3, a4⟩, hM⟩
  · obtain ⟨f, f', hff, ⟨a, a1, a2⟩, b, b2, b3⟩ := h.two
    have key : ∀ g, Inner n (x g).1 → ρ ≤ (x g).2 → ρ ≤ (y g).2 → ρ ≤ (y' g).2 := fun g h1 h2 h3 => by
      by_cases hj : g = i
      · subst hj; rw [stay h1]; exact h2
      · rw [hne g hj]; exact h3
    exact ⟨f, f', hff, ⟨a, a1, key f a a1 a2⟩, b, b2, key f' b b2 b3⟩
  · by_cases hj : f = i
    · subst hj
      have := (h.floor hf).1
      rw [stay hf]
      exact ⟨⟨(h.foll f hf).1.1, (h.foll f hf).1.1⟩, .inr ⟨le_rfl, this⟩⟩
    · rw [hne f hj]; exact h.foll f hf
/-! ## Runs: a far leader settles -/

section runs

open SevenOver (Looking unit_event robot_event completes_aims Sinks Falls epochs_falls part_le_max part_fst part_snd)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Every event keeps the leader far as long as the break is not complete. -/
theorem far_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {ρ R : ℝ} (hR : R ≤ ρ + 1)
    (h : Far (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ R) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    Far (palette w.1.col).card (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ R := by
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact h
  · rw [h3]; exact far_move hR hn hc hc' h b0 b1 hj hne
  · rw [h1]; exact far_look (div_pos hδ hFr.1).le ho hn hc h hW hQ hs hT hne

/-- **From out of reach to a settled break**, for odd `n`, in `2 N + 1` epochs if `3 κ + 3` is at most `N` times the lesser of
`1/10` and the least move in grid units.  Any number of followers may have pending moves, within the bounds of `Far`:
places and targets at most `R ≤ ρ + 1`; a follower not above `ρ` only falls, not below `ρ - κ - 1/2`. -/
theorem far_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ R : ℝ} (hR : R ≤ ρ + 1)
    (h : Far (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ R)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Settled (placesAt r α c t) (aimsAt r α c t) ∧
      Far (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ R := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  have key : ∀ t, s ≤ t → t ≤ T → Far κ (placesAt r α c t) (aimsAt r α c t) ρ R ∧ ¬ ∃ h, WaitX (placesAt r α c t) h := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => ⟨h, fun hW => hno s le_rfl hT (h.settled ho hR hW) h⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨a, a'⟩ := ih (by omega)
      have b := far_step hδ hr ho hn h2 (fr t ht) hR a a'
      exact ⟨b, fun hW => hno (t + 1) (by omega) hT (b.settled ho hR hW) b⟩
  have cells : ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
    obtain ⟨hα, e, he⟩ := id hFr
    refine ⟨e, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact fun j => (he j).1
    | succ t ht ih =>
      obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
      have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
      exact this ▸ h3
  obtain ⟨e, hc⟩ := cells
  obtain ⟨B, hA, hB⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have sA := epochs_le h1A
  have AB := epochs_le hAB
  have BT := epochs_le hB
  -- the leader
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have wide : ∀ t ≥ s, |(placesAt r α c t l).1| ≤ 1 / 2 ∧ |(aimsAt r α c t l).1| ≤ 1 / 2 := fun t ht => by
    obtain ⟨-, e', he⟩ := fr t ht
    have a := (hl₀ t ht).2
    have a' := (same_lead (x' := aimsAt r α c t) hn (fun j => (he j).1) (fun j => (he j).2) (hl₀ t ht)).2
    unfold Wide at a a'
    rw [ite_eq_left rfl] at a a'
    exact ⟨a, a'⟩
  -- after one epoch the followers rest
  have rest : ∀ t, s ≤ t → t < T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (Looking r α c t f ∨ (aimsAt r α c t f).2 = (placesAt r α c t f).2) →
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 → (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
    intro t ht htT f hf hh
    obtain ⟨a, a'⟩ := key t ht htT.le
    have look : Looking r α c t f → (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 →
          (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
      rintro ⟨h1, -, -, Q, σ, z, hQ, hs, hTo⟩
      rw [beyond_follower ho hn (hc t ht) a.beyond a' hQ hs hf] at hTo
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t f).2) hq.le (by rwa [sub_self]) le_rfl
      rw [h1]
      exact ⟨le_antisymm c3 c2, fun _ => rfl⟩
    rcases robot_event hδ hr hn h2 (fr t ht) f with ⟨β, b0, b1, h1, h3⟩ | hk
    · rcases hh with hk | hh
      · exact look hk
      · have : (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := by rw [h1, part_snd, hh]; ring
        exact ⟨by rw [h3, hh, this], fun _ => this⟩
    · exact look hk
  have inn : ∀ t t', s ≤ t → s ≤ t' → ∀ f, Inner w.1.n (placesAt r α c t f).1 → Inner w.1.n (placesAt r α c t' f).1 :=
    fun t t' h1 h3 f hf => same_inner hn (hc t h1) (hc t' h3) hf
  have still : ∀ t, A ≤ t → t ≤ T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 = (placesAt r α c A f).2 := by
    have base : ∀ f, Inner w.1.n (placesAt r α c A f).1 → (aimsAt r α c A f).2 = (placesAt r α c A f).2 := by
      intro f hf
      obtain ⟨u, hu, huA⟩ := h1A
      have huA : u ≤ A := huA
      obtain ⟨a, b, a1, a2, a3, a4, -⟩ := hu.2 f
      have : ∀ t, a + 1 ≤ t → t ≤ A → (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _
          exact (rest a a1 (by omega) f (inn A a sA a1 f hf)
            (.inl ((unit_event hδ hr hn h2 (fr a a1)).2.2 f a4))).1
        | succ t ht ih =>
          intro h3
          exact (rest t (by omega) (by omega) f (inn A t sA (by omega) f hf) (.inr (ih (by omega)))).1
      exact this A (by omega) le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ f hf => ⟨base f hf, rfl⟩
    | succ t ht ih =>
      intro h3 f hf
      have hf := inn (t + 1) t (by omega) (by omega) f hf
      obtain ⟨a, a'⟩ := ih (by omega) f hf
      obtain ⟨b, b'⟩ := rest t (by omega) (by omega) f hf (.inr a)
      exact ⟨b, (b' a).trans a'⟩
  -- the least height of a follower
  obtain ⟨g, hg, hmin⟩ : ∃ g, Inner w.1.n (placesAt r α c A g).1 ∧ ∀ f, Inner w.1.n (placesAt r α c A f).1 →
      (placesAt r α c A g).2 ≤ (placesAt r α c A f).2 := by
    obtain ⟨f₀, hf₀⟩ := inner_ex hn (hc A sA)
    obtain ⟨g, hg, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c A f).1)
      (fun f => (placesAt r α c A f).2) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₀⟩⟩
    exact ⟨g, (Finset.mem_filter.1 hg).2, fun f hf => hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)⟩
  set W := (placesAt r α c A g).2 with hWd
  have hWρ : ρ - κ - 1 / 2 ≤ W := by
    exact ((key A sA (by omega)).1.floor hg).1
  -- a Look of the leader
  have look : ∀ t, A ≤ t → t < T → Looking r α c t l →
      (|(placesAt r α c t l).1| ≤ 2 / 5 ∧ W + 1 / 10 < (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(placesAt r α c t l).1| ≤ |(aimsAt r α c (t + 1) l).1| ∧
        1 / 2 - |(aimsAt r α c (t + 1) l).1| ≤ max 0 (1 / 2 - |(placesAt r α c t l).1| - δ / α)) ∨
      ((placesAt r α c t l).2 ≤ W - 2 * κ - 2 ∧ (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α)) ∨
      (W - 2 * κ - 2 < (placesAt r α c t l).2 ∧ (aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧
        (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) ≤ max 0 ((placesAt r α c t l).2 - (W - 2 * κ - 2) - δ / α)) := by
    rintro t ht htT ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    have hst := sA.trans ht
    obtain ⟨a, a'⟩ := key t hst htT.le
    obtain ⟨V, ⟨f, hf, e1⟩, hV, hd⟩ := break_dest ho hn (hc t hst) (a.lead l (hl₀ t hst)).1.1 a' hQ
        (beyond_leader ho hn (hc t hst) a.beyond a' hQ hs (hl₀ t hst)) (hl₀ t hst)
    have eV : V = W := by
      refine le_antisymm ?_ ?_
      · have h1 := inn A t sA hst g hg
        exact (hV g h1).trans (still t ht htT.le g h1).2.le
      · rw [← e1, (still t ht htT.le f hf).2]
        exact hmin f (inn t A hst sA f hf)
    subst eV
    rcases hd with ⟨d, d1, S, t1, t3, rfl⟩ | ⟨d, S, t1, t3, rfl⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, -, g3, -⟩ := toward_side hq.le hTo t1 t3
      obtain ⟨g3, -, g5⟩ := g3 (by linarith)
      exact .inl ⟨d, d1, g1, g3, g5⟩
    · obtain ⟨g1, -, g3, g4⟩ := toward_side hq.le hTo t1 t3
      refine .inr (.inl ⟨by linarith, g1, ?_⟩)
      rcases le_total |(placesAt r α c t l).1| (2 / 5) with k | k
      · obtain ⟨k1, k2, k3⟩ := g3 k
        rw [abs_of_nonpos (show |(aimsAt r α c (t + 1) l).1| - 2 / 5 ≤ 0 by linarith),
          abs_of_nonpos (show |(placesAt r α c t l).1| - 2 / 5 ≤ 0 by linarith), neg_sub, neg_sub]
        exact ⟨by linarith, k3⟩
      · obtain ⟨k1, k2, k3⟩ := g4 k
        rw [abs_of_nonneg (show 0 ≤ |(aimsAt r α c (t + 1) l).1| - 2 / 5 by linarith),
          abs_of_nonneg (show 0 ≤ |(placesAt r α c t l).1| - 2 / 5 by linarith)]
        exact ⟨by linarith, k3⟩
    · obtain ⟨g1, -, g3, g4⟩ := hTo.vert hq.le (by linarith)
      exact .inr (.inr ⟨by linarith, g1, g3, g4⟩)
  have aim_at : ∀ t, Looking r α c t l → aimsAt r α c t l = placesAt r α c t l := fun t hk => hk.2.1
  -- places and targets of the leader: no move up, one side
  have mode : ∀ t, s ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
    intro t ht htT
    obtain ⟨-, -, hM⟩ := (key t ht htT).1.lead l (hl₀ t ht)
    rcases hM with ⟨a, -, a1⟩ | ⟨a, a1, -⟩ | ⟨a, -, a1, -⟩
    · exact ⟨a1, by rw [a]; exact mul_self_nonneg _⟩
    · exact ⟨a.le, a1⟩
    · exact ⟨a.le, a1⟩
  -- the leader comes down
  obtain ⟨u, Au, uB, hu⟩ : ∃ u, A ≤ u ∧ u ≤ B ∧ (aimsAt r α c u l).2 ≤ W - 2 * κ - 2 := by
    by_contra hcon
    push Not at hcon
    have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
    have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
      (X := fun t => (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|))
      (Y := fun t => (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAB
      (fun t h1 h3 => by
        rcases robot_event hδ hr hn h2 (fr t (sA.trans h1)) l with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          have m := (mode t (sA.trans h1) (by omega)).2
          show (placesAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
          rw [k1, part_fst, part_snd, abs_mix m b0 b1]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
            (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)
          have c1 := hcon t h1 h3.le
          rw [aim_at t hk] at c1 ⊢
          rcases look t h1 (by omega) hk with ⟨-, -, a1, a3, -⟩ | ⟨a1, -⟩ | ⟨-, a1, a3, -⟩
          · linarith
          · linarith
          · rw [a1]; linarith)
      (fun t h1 h3 => ⟨fun hk => by
        have hk := (unit_event hδ hr hn h2 (fr t (sA.trans h1))).2.2 l hk
        have c1 := hcon t h1 h3.le
        have c3 := hcon (t + 1) (by omega) (by omega)
        rw [aim_at t hk] at c1
        have m1 := min_le_left (δ / α) (1 / 10)
        have m3 := min_le_right (δ / α) (1 / 10)
        refine le_max_of_le_right ?_
        show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|) - _
        rcases look t h1 (by omega) hk with ⟨a, -, a1, -, a3⟩ | ⟨a1, -⟩ | ⟨-, a1, -, a3⟩
        · rcases le_max_iff.1 a3 with a3 | a3 <;> linarith
        · linarith
        · rw [a1]
          rcases le_max_iff.1 a3 with a3 | a3 <;> linarith,
        fun hk => by simp only [completes_aims hk]⟩)
    have b1 : max ((placesAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c A l).1|))
        ((aimsAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
      have a := ((key A sA (by omega)).1.lead l (hl₀ A sA)).1.2.1
      have a1 := (mode A sA (by omega)).1
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith [abs_nonneg (placesAt r α c A l).1]
      · linarith [abs_nonneg (aimsAt r α c A l).1]
    rw [max_eq_left b1] at f
    have f := (le_max_right _ _).trans f
    have := hcon B AB le_rfl
    linarith [(wide B (sA.trans AB)).2]
  have low : ∀ t, u ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ W - 2 * κ - 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hu
    | succ t ht ih =>
      intro h3
      have i1 := ih (by omega)
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · rw [k3]; exact i1
      · rw [aim_at t hk] at i1
        rcases look t (by omega) (by omega) hk with ⟨-, -, a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, a1, -⟩ <;> linarith
  -- then it goes to `2/5`
  have side : ∀ t, B ≤ t → t < T → Looking r α c t l →
      |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α) := by
    intro t h1 h3 hk
    have i1 := low t (by omega) h3.le
    rw [aim_at t hk] at i1
    rcases look t (by omega) h3 hk with ⟨-, a1, -⟩ | ⟨-, -, a1⟩ | ⟨a1, -⟩
    · linarith
    · exact a1
    · linarith
  have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => |(|(placesAt r α c t l).1| - 2 / 5)|)
    (Y := fun t => |(|(aimsAt r α c t l).1| - 2 / 5)|) N hB
    (fun t h1 h3 => by
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        have m := (mode t (by omega) h3.le).2
        show |(|(placesAt r α c (t + 1) l).1| - 2 / 5)| ≤ max |(|(placesAt r α c t l).1| - 2 / 5)| |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [k1, part_fst, abs_mix m b0 b1]
        refine le_trans ?_ (part_le_max b0 b1)
        have e1 : |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) - 2 / 5 =
            (1 - β) * (|(placesAt r α c t l).1| - 2 / 5) + β * (|(aimsAt r α c t l).1| - 2 / 5) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [aim_at t hk]
        exact (side t h1 h3 hk).1)
    (fun t h1 h3 => ⟨fun hk => (side t h1 h3 ((unit_event hδ hr hn h2 (fr t (by omega))).2.2 l hk)).2,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |(|(placesAt r α c B l).1| - 2 / 5)| |(|(aimsAt r α c B l).1| - 2 / 5)| - N * (δ / α) ≤ 0 := by
    obtain ⟨a, a'⟩ := wide B (by omega)
    have m1 := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sub_nonpos]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [abs_nonneg (placesAt r α c B l).1, abs_nonneg (aimsAt r α c B l).1]
  rw [max_eq_left b1] at f
  have f := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))
  have sT : s ≤ T := by omega
  obtain ⟨a, a'⟩ := key T sT le_rfl
  have hWT : ∀ f, Inner w.1.n (placesAt r α c T f).1 → W ≤ (placesAt r α c T f).2 := fun f hf => by
    rw [(still T (by omega) le_rfl f hf).2]; exact hmin f (inn T A sT sA f hf)
  have hlow := low T (by omega) le_rfl
  have hh : (placesAt r α c T l).2 ≤ W - 2 * κ - 2 := by
    obtain ⟨-, -, hM⟩ := a.lead l (hl₀ T sT)
    rcases hM with ⟨-, d, -⟩ | ⟨d, -, -, f, hf, d1⟩ | ⟨d, -⟩
    · exact absurd (by linarith) d
    · linarith [hWT f hf]
    · linarith
  refine a' ⟨(placesAt r α c T l).2, fun b l' hl' => ?_, fun f hf => by linarith [hWT f hf]⟩
  obtain rfl := (base_odd ho).1 hl'.1
  rw [lead_one hn (hc T sT) hl' (hl₀ T sT), offs_mid]
  exact ⟨by linarith, rfl⟩


end runs

/-! ## One *Look* while the leader is off the middle column -/

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

/-- **Destinations of a follower while the leader is off its base column**, for odd `n`, whatever the other places are: it
stays, or the leader is exactly on a signal point for it under some `Ξ`, all other followers are on `Ξ` or on their rows,
and it goes down to the row of the signal. -/
theorem off_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h0 : ∀ l, Leads x 0 l → (x l).1 ≠ 0)
    (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hi : Inner n (x i).1) :
    s = ((x i).1, 0) ∨ ∃ (Ξ : ℝ) (k : ℕ), 1 ≤ k ∧ k ≤ (palette col).card ∧ s = ((x i).1, row Ξ k - (x i).2) ∧
      row Ξ k ≤ (x i).2 ∧ (∀ l, Leads x 0 l → x l = sig n (palette col).card 0 Ξ (x i).1 k) ∧
      ∀ g, g ≠ i → Inner n (x g).1 → (x g).2 = Ξ ∨ (x g).2 = row Ξ (rk (palette col) (col g)) := by
  have hv := view_pts hQ
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  have l0 := h0 l hl
  have hli : l ≠ i := fun e => hi 0 hb (e ▸ hl.2)
  rcases hs with ⟨-, H, -, ⟨-, hs⟩ | ⟨hi', -⟩⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact .inl hs
  · exact absurd hi hi'
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨ha, -⟩⟩⟩ | ⟨-, ht⟩
    · obtain ⟨b, hb', q, hq, hN, Ξ, k, ⟨e1, k1, k2, -, -, hgood⟩, r1, r2, rfl⟩ := ht
      obtain rfl := (base_odd ho).1 hb'
      have onc : OnCol n (x i).1 := ⟨e i, (e i).isLt, inner_at hn hc hi⟩
      have fi : Foll n (x i).1 := fun b hb hN => hi b hb (wide_of_near hN)
      obtain ⟨c1, c2, c3⟩ := SevenRow.sig_circle ho onc fi k1 k2 Ξ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
      have e1 : snap n ((x j).1, (x j).2 - (x i).2) = sig n (palette col).card 0 Ξ (x i).1 k := e1
      have hN : Near (snap n ((x j).1, (x j).2 - (x i).2)).1 0 := hN
      have ex : ((x j).1, (x j).2 - (x i).2) = sig n (palette col).card 0 Ξ (x i).1 k ∧ Near (x j).1 0 := by
        unfold snap at e1 hN
        split_ifs at e1 hN with hh
        · exfalso
          apply c3
          rw [← e1]
          show home n (x j).1 = 0
          unfold home
          rw [ite_eq_left ho]
        · exact ⟨e1, hN⟩
      obtain rfl := lead_one hn hc (show Leads x 0 j from ⟨hb, wide_of_near ex.2⟩) hl
      have ex := ex.1
      refine .inr ⟨Ξ + (x i).2, k, k1, k2, Prod.ext rfl ?_, ?_, fun l' hl' => ?_, fun g hgi hg => ?_⟩
      · show Ξ - _ = Ξ + (x i).2 - _ - _; ring
      · have r1 : Ξ - ((k : ℝ) + 1 / 2) ≤ 0 := r1
        show Ξ + (x i).2 - ((k : ℝ) + 1 / 2) ≤ _; linarith
      · rw [lead_one hn hc hl' hl]
        refine Prod.ext ((congrArg Prod.fst ex).trans rfl) ?_
        have ex2 : (x j).2 - (x i).2 = (sig n (palette col).card 0 Ξ (x i).1 k).2 := congrArg Prod.snd ex
        have : (sig n (palette col).card 0 Ξ (x i).1 k).2 - Ξ =
            (sig n (palette col).card 0 (Ξ + (x i).2) (x i).1 k).2 - (Ξ + (x i).2) := by unfold sig; ring
        linarith
      · have hm : (((x g).1, (x g).2 - (x i).2), col g) ∈ tidy n Q := by
          refine Finset.mem_image.2 ⟨_, hQ.mem hgi, Prod.ext ?_ rfl⟩
          show snap n ((x g).1, (x g).2 - (x i).2) = _
          unfold snap
          refine ite_eq_right fun hh => ?_
          have := hh.1
          unfold home at this
          rw [ite_eq_left ho] at this
          exact hg 0 hb this
        have hne : ((x g).1, (x g).2 - (x i).2) ≠ ((x i).1, (0 : ℝ)) := fun h => by
          have h : (x g).1 = (x i).1 := (Prod.mk.injEq _ _ _ _ ▸ h).1
          rw [inner_at hn hc hg, inner_at hn hc hi] at h
          have : ((e g : ℕ) : ℝ) = (e i : ℕ) := by linarith
          exact hgi (e.injective (Fin.ext (by exact_mod_cast this)))
        rcases hgood _ hm (fun b hb hN => hg b hb (wide_of_near hN)) (by show 0 ≤ _ * (0 : ℝ); rw [mul_zero]) hne with h | h
        · have h : (x g).2 - (x i).2 = Ξ := h
          left; linarith
        · have h : (x g).2 - (x i).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
          right
          show _ = Ξ + (x i).2 - ((rk (palette col) (col g) : ℕ) + 1 / 2)
          linarith
    · exact .inl ht
    · exact .inl ht
    · exact absurd ⟨0, hb, _, hQ.mem hli, hl.2, l0⟩ ha
    · exact .inl ht
  · exact absurd hi hi'

/-- **A signal goes to the side of the leader.** -/
theorem sig_side (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ κ) (Ξ : ℝ) :
    0 < u * (sig n κ 0 Ξ u k).1 := by
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset ((base_odd ho).2 rfl) hu (by show 0 ≤ u * 0; rw [mul_zero]) hf
  obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], q⟩
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  rw [sig_eval n κ 0 Ξ k hi hs]
  show 0 < (0 + s * i) * (0 + s * (Real.cos (theta n κ i k) / 3))
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e : (0 + s * i) * (0 + s * (Real.cos (theta n κ i k) / 3)) = s * s * (i * (Real.cos (theta n κ i k) / 3)) := by ring
  rw [e, hs2, one_mul]
  exact mul_pos (by linarith) (by linarith)

theorem image_places (x : Fin n → ℝ × ℝ) (p : ℝ × ℝ) : p ∈ Finset.univ.image x ↔ ∃ j, p = ((x j).1, (x j).2 - 0) := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, by rw [sub_zero]; exact h.symm⟩, fun ⟨j, h⟩ => ⟨j, Finset.mem_univ _, by rw [h, sub_zero]⟩⟩

/-- **What the leader does without a good view**: it breaks. -/
theorem leader_breaks (ho : Odd n) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Leads x 0 i)
    (hH : ¬ ∃ H, HomeAt n (Finset.univ.image x) H)
    (hno : ¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))) :
    BreakMove σ n (palette col).card Q 0 (x i).1 s := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨hi', -⟩ | ⟨-, b, hb, -, hs⟩⟩⟩
  · exact absurd ⟨H + (x i).2, (homeAt_iff (image_places x)).2 (by rw [add_zero]; exact (homeAt_iff hv).1 h)⟩ hH
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · exact absurd hi.2 (hi' 0 hi.1)
  · obtain rfl := (base_odd ho).1 hb
    rcases hs with ⟨⟨a, ha, hS⟩, -⟩ | ⟨-, hs⟩
    · refine absurd ⟨a, ha, ?_⟩ hno
      rw [Length.sight_insert _ hQ rfl] at hS
      have h := Length.sound_down (-(x i).2) hS
      have e : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
        unfold Length.down
        rw [Finset.image_image]
        refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
        show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
        rw [sub_neg_eq_add, sub_add_cancel]
      rwa [e] at h
    · exact hs

end views

/-! ## The old move of the leader along the row -/

/-- **An old target of rule C is between the place of the middle leader and the middle.** -/
theorem old_aim {p g : Fin n → P} {α c : ℝ} (ho : Odd n) (hn : 5 ≤ n) (hF : Framed α c p g) (hR : RowPhase p g) {l : Fin n}
    (hl : Leads (shape n α c p) 0 l) : 0 ≤ (shape n α c p l).1 * (shape n α c g l).1 ∧
      |(shape n α c g l).1| ≤ |(shape n α c p l).1| := by
  obtain ⟨hα, e, he⟩ := hF
  obtain ⟨L, R, k, h⟩ := hR
  have hc : Cells (shape n α c p) e := fun j => (he j).1
  obtain ⟨-, hb⟩ := (lead_iff hn hc).1 hl
  have hm := Settle.row_middle hn hα ho (fun j => (he j).1) h (i := l) (by rw [← hb]; exact hl.1)
  have hm : Two.place n L R (k l) = c := by
    rcases div_eq_zero_iff.1 hm with h | h
    · linarith
    · exact absurd h hα.ne'
  show 0 ≤ fold n ((p l 0 - c) / α) * fold n ((g l 0 - c) / α) ∧ |fold n ((g l 0 - c) / α)| ≤ |fold n ((p l 0 - c) / α)|
  rw [fold_odd ho, fold_odd ho, div_mul_div_comm, abs_div, abs_div]
  have key : 0 ≤ (p l 0 - c) * (g l 0 - c) ∧ |g l 0 - c| ≤ |p l 0 - c| := by
    rcases h.way l with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [hm] at *
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
        by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith⟩
    · exact ⟨mul_nonneg (by linarith) (by linarith),
        by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith⟩
  exact ⟨div_nonneg key.1 (mul_self_nonneg α), div_le_div_of_nonneg_right key.2 (abs_nonneg α)⟩

/-- **The row after rule W**: the leader is on `ρ` and has a target on `ρ`; every follower is at most `1/10` below `ρ`, and
its target is not higher than its place and at most `1/10` below `ρ`. -/
structure Drop (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → (x l).2 = ρ ∧ (y l).2 = ρ
  foll : ∀ f, Inner n (x f).1 → ρ - 1 / 10 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ ρ

/-- A follower looks while the leader is on the row, off the middle column: it stays, or the leader is at `2/5` and it goes
at most to `1/10` below the row. -/
theorem drop_look {q : ℝ} (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Drop x y ρ)
    (h0 : ∀ l, Leads x 0 l → (x l).1 ≠ 0) {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : SevenOver.Toward q (x i) (y' i) s) (hi : Inner n (x i).1) :
    (ρ - 1 / 10 ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2) ∧ ((y' i).2 = (x i).2 ∨ ∀ l, Leads x 0 l → |(x l).1| = 2 / 5) := by
  obtain ⟨a, a1, a2⟩ := h.foll i hi
  have stay : s = ((x i).1, 0) → (ρ - 1 / 10 ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2) ∧
      ((y' i).2 = (x i).2 ∨ ∀ l, Leads x 0 l → |(x l).1| = 2 / 5) := fun e1 => by
    rw [e1] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact ⟨⟨by linarith, c3⟩, .inl (le_antisymm c3 c2)⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  by_cases hW : ∃ h, WaitX x h
  · obtain ⟨k, k1, k2⟩ := id hW
    have at25 : ∀ l, Leads x 0 l → |(x l).1| = 2 / 5 := fun l hl => by rw [← offs_mid]; exact (k1 0 l hl).1
    rcases hs with ⟨-, H, -, ⟨-, hs⟩ | ⟨hi', -⟩⟩ | ⟨-, ⟨-, h', hh, ⟨-, hs⟩ | ⟨hi', -⟩⟩ | ⟨hW', -⟩⟩
    · exact stay hs
    · exact absurd hi hi'
    · have hh := (waitAt_iff (view_pts hQ)).1 hh
      have e1 := (hh.1 0 l hl).2
      rw [(h.lead l hl).1] at e1
      have e2 : s = ((x i).1, (ρ - 1 / 10) - (x i).2) := by rw [hs]; exact Prod.ext rfl (by show h' - 1 / 10 = _; linarith)
      rw [e2] at hT
      obtain ⟨-, c2, c3, -⟩ := hT.vert hq (by linarith)
      exact ⟨⟨c2, c3⟩, .inr at25⟩
    · exact absurd hi hi'
    · exact absurd ⟨k - (x i).2, (waitAt_iff (view_pts hQ)).2 (by rw [sub_add_cancel]; exact ⟨k1, k2⟩)⟩ hW'
  · rcases off_follower ho hn hc h0 hW hQ hs hi with hs | ⟨Ξ, k, k1, k2, -, -, k3, k4⟩
    · exact stay hs
    · exfalso
      have onc : OnCol n (x i).1 := ⟨e i, (e i).isLt, inner_at hn hc hi⟩
      have fi : Foll n (x i).1 := fun b hb hN => hi b hb (wide_of_near hN)
      obtain ⟨c1, c2, -⟩ := SevenRow.sig_circle ho onc fi k1 k2 Ξ
      rw [← k3 l hl, (h.lead l hl).1] at c1 c2
      obtain ⟨g, -, -, hgi, -, hg, -⟩ := SevenRow.two_other ho hn hc i
      obtain ⟨d, d1, d2⟩ := h.foll g hg
      have hΞ : Ξ ≤ ρ + 1 / 3 := by nlinarith [sq_nonneg (x l).1]
      rcases k4 g hgi hg with h | h
      · linarith
      · have h : (x g).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
        have : (1 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := by exact_mod_cast rk_pos (mem_palette col g)
        linarith

section runs

open SevenOver (Looking unit_event robot_event completes_aims Sinks Falls epochs_falls part_le_max part_fst part_snd)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

theorem cells_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) :
    ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨hα, e, he⟩ := id hFr
  refine ⟨e, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun j => (he j).1
  | succ t ht ih =>
    obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
    have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
    exact this ▸ h3

/-- **A rule W look on the old move**: the leader `l` has not rested since time `s`, it is at `2/5`, and a follower gets a
new target. -/
def OldWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s : ℕ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  s ≤ t ∧ (∀ t', s ≤ t' → t' ≤ t → aimsAt r α c t' l ≠ placesAt r α c t' l) ∧ |(placesAt r α c t l).1| = 2 / 5 ∧
    ∃ f, f ≠ l ∧ aimsAt r α c (t + 1) f ≠ aimsAt r α c t f

/-- **The old move ends within one epoch**, for odd `n`: then the leader rests on the row; all robots rest on the row, or the
leader is at most `2/5` from the middle, a follower got a target by rule W, and all followers are within `1/10` of the row. -/
theorem old_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s A : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ}
    (hrow : ∀ j, (placesAt r α c s j).2 = ρ ∧ (aimsAt r α c s j).2 = ρ) {l : Fin w.1.n}
    (hl : Leads (placesAt r α c s) 0 l) (hside : 0 ≤ (placesAt r α c s l).1 * (aimsAt r α c s l).1 ∧
      |(aimsAt r α c s l).1| ≤ |(placesAt r α c s l).1|) (hT : r.EpochsBetween 1 s A) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ A ∧ aimsAt r α c t₀ l = placesAt r α c t₀ l ∧ Drop (placesAt r α c t₀) (aimsAt r α c t₀) ρ ∧
      ((∀ j, (placesAt r α c t₀ j).2 = ρ ∧ (aimsAt r α c t₀ j).2 = ρ) ∨
        |(placesAt r α c t₀ l).1| ≤ 2 / 5 ∧ ∃ t, OldWait r α c s l t) := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have one : ∀ t ≥ s, ∀ {l'}, Leads (placesAt r α c t) 0 l' → l' = l := fun t ht {l'} h =>
    lead_one hn (hc t ht) h (hl₀ t ht)
  have hl0 : ∀ t ≥ s, ∀ f, Inner w.1.n (placesAt r α c t f).1 → f ≠ l := fun t ht f hf h =>
    hf 0 (hl₀ t ht).1 (h ▸ (hl₀ t ht).2)
  obtain ⟨u, hu, huA⟩ := hT
  have huA : u ≤ A := huA
  obtain ⟨a, a', a1, a2, a3, a4, -⟩ := hu.2 l
  -- the state during the old move
  have old : ∀ t, s ≤ t → t ≤ a →
      (Drop (placesAt r α c t) (aimsAt r α c t) ρ ∧ (0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 ∧
          |(aimsAt r α c t l).1| ≤ |(placesAt r α c t l).1|) ∧
        (∀ t', s ≤ t' → t' < t → aimsAt r α c t' l ≠ placesAt r α c t' l) ∧
        ((∀ j, (placesAt r α c t j).2 = ρ ∧ (aimsAt r α c t j).2 = ρ) ∨
          |(aimsAt r α c t l).1| ≤ 2 / 5 ∧ ∃ t, OldWait r α c s l t)) ∨
      ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t ∧ aimsAt r α c t₀ l = placesAt r α c t₀ l ∧ Drop (placesAt r α c t₀) (aimsAt r α c t₀) ρ ∧
        ((∀ j, (placesAt r α c t₀ j).2 = ρ ∧ (aimsAt r α c t₀ j).2 = ρ) ∨
          |(placesAt r α c t₀ l).1| ≤ 2 / 5 ∧ ∃ t, OldWait r α c s l t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      refine .inl ⟨⟨fun l _ => hrow l, fun f _ => ?_⟩, hside, fun t' h h' => by omega, .inl hrow⟩
      rw [(hrow f).1, (hrow f).2]; exact ⟨by linarith, le_rfl, le_rfl⟩
    | succ t ht ih =>
      intro hta
      rcases ih (by omega) with ⟨hD, ⟨sd, sd'⟩, hne0, hlev⟩ | ⟨t₀, h1, h3, h4⟩
      swap
      · exact .inr ⟨t₀, h1, by omega, h4⟩
      by_cases heq : aimsAt r α c t l = placesAt r α c t l
      · exact .inr ⟨t, ht, by omega, heq, hD, hlev.imp id fun h => ⟨by rw [← heq]; exact h.1, h.2⟩⟩
      left
      have hne : ∀ t', s ≤ t' → t' < t + 1 → aimsAt r α c t' l ≠ placesAt r α c t' l := fun t' h h' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | rfl
        · exact hne0 t' h h'
        · exact heq
      have x0 : (placesAt r α c t l).1 ≠ 0 := fun h0 => heq (by
        rw [h0, abs_zero] at sd'
        exact Prod.ext ((abs_nonpos_iff.1 sd').trans h0.symm) ((hD.lead l (hl₀ t ht)).2.trans (hD.lead l (hl₀ t ht)).1.symm))
      rcases (unit_event hδ hr hn h2 (fr t ht)).2.1 with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hn1, h3⟩ | ⟨j, hk⟩
      · rw [h1, h3]; exact ⟨hD, ⟨sd, sd'⟩, hne, hlev⟩
      · have lvl : ∀ g, (placesAt r α c t g).2 = ρ → (aimsAt r α c t g).2 = ρ → (placesAt r α c (t + 1) g).2 = ρ := fun g d d' => by
          by_cases hg : g = j
          · rw [hg, hj, part_snd, ← hg, d, d']; ring
          · rw [hn1 g hg]; exact d
        rw [h3]
        refine ⟨⟨fun l' hl' => ?_, fun f hf => ?_⟩, ?_, hne, hlev.imp (fun h g => ⟨lvl g (h g).1 (h g).2, (h g).2⟩) id⟩
        · obtain rfl := one (t + 1) (by omega) hl'
          obtain ⟨d, d'⟩ := hD.lead l' (hl₀ t ht)
          exact ⟨lvl l' d d', d'⟩
        · have hf := same_inner hn (hc (t + 1) (by omega)) (hc t ht) hf
          obtain ⟨d, d1, d2⟩ := hD.foll f hf
          by_cases hg : f = j
          · subst hg
            rw [hj, part_snd]
            have p1 := mul_nonneg b0 (sub_nonneg.2 d1)
            have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 d1)
            exact ⟨d, by linarith, by linarith⟩
          · rw [hn1 f hg]; exact ⟨d, d1, d2⟩
        · by_cases hg : l = j
          · subst hg
            rw [hj, part_fst]
            refine ⟨(side_mix sd b0 b1).1, ?_⟩
            rw [abs_mix sd b0 b1]
            linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 sd')]
          · rw [hn1 l hg]; exact ⟨sd, sd'⟩
      · obtain ⟨h1, h3, hn1, Q, σ, z, hQ, hs, hTo⟩ := hk
        have hjl : j ≠ l := fun hj => heq (hj ▸ h3)
        have hj : Inner w.1.n (placesAt r α c t j).1 := by
          rcases inner_or hn (hc t ht) j with hf | ⟨b, hf⟩
          · exact hf
          · obtain rfl := (base_odd ho).1 hf.1
            exact absurd (one t ht hf) hjl
        obtain ⟨⟨k1, k3⟩, k4⟩ := drop_look (div_pos hδ hFr.1).le ho hn (hc t ht) hD
          (fun l' hl' => by rw [one t ht hl']; exact x0) hQ hs hTo hj
        rw [h1, hn1 l hjl.symm]
        refine ⟨⟨fun l' hl' => ?_, fun f hf => ?_⟩, ⟨sd, sd'⟩, hne, ?_⟩
        · obtain rfl := one t ht hl'
          rw [hn1 l' hjl.symm]; exact hD.lead l' hl'
        · by_cases hg : f = j
          · subst hg; exact ⟨k1, k3, (hD.foll f hf).2.2⟩
          · rw [hn1 f hg]; exact hD.foll f hf
        · rcases hlev with h | h
          · by_cases hy : (aimsAt r α c (t + 1) j).2 = ρ
            · left
              intro g
              refine ⟨(h g).1, ?_⟩
              by_cases hg : g = j
              · rw [hg]; exact hy
              · rw [hn1 g hg]; exact (h g).2
            · have k5 := k4.resolve_left (fun h' => hy (h'.trans (h j).1)) l (hl₀ t ht)
              exact .inr ⟨sd'.trans k5.le, t, ht, fun t' a b => hne t' a (by omega), k5, j, hjl,
                fun h' => hy (by rw [h']; exact (h j).2)⟩
          · exact .inr h
  rcases old a a1 le_rfl with ⟨hD, -, -, h⟩ | ⟨t₀, h1, h3, h4⟩
  · have heq := ((unit_event hδ hr hn h2 (fr a a1)).2.2 l a4).2.1
    exact ⟨a, a1, by omega, heq, hD, h.imp id fun h => ⟨by rw [← heq]; exact h.1, h.2⟩⟩
  · exact ⟨t₀, h1, by omega, h4⟩

end runs

/-! ## A break beside the middle column, with moves of rule W still pending -/

/-- Two followers are on the other side of the middle than the leader. -/
theorem two_side (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {u : ℝ} (hu : u ≠ 0) :
    ∃ f f', f ≠ f' ∧ (Inner n (x f).1 ∧ (x f).1 * u < 0) ∧ Inner n (x f').1 ∧ (x f').1 * u < 0 := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have inn : ∀ k : Fin n, ((k : ℕ) : ℝ) ≠ half n → Inner n (x (e.symm k)).1 ∧ (x (e.symm k)).1 = (k : ℕ) - half n := fun k hk => by
    have h : Inner n (x (e.symm k)).1 := by
      refine (inner_iff hn hc).2 fun hb => hk ?_
      rw [Equiv.apply_symm_apply] at hb
      have h1 := (base_odd ho).1 hb
      linarith
    exact ⟨h, by rw [inner_at hn hc h, Equiv.apply_symm_apply]⟩
  have ne : ∀ {k k' : Fin n}, (k : ℕ) ≠ k' → e.symm k ≠ e.symm k' := fun h h' => h (congrArg _ (e.symm.injective h'))
  rcases lt_or_gt_of_ne hu with h | h
  · have c1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have c2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    obtain ⟨a, a'⟩ := inn ⟨n - 1, by omega⟩ (by show ((n - 1 : ℕ) : ℝ) ≠ _; rw [c1, hh]; intro h; linarith)
    obtain ⟨b, b'⟩ := inn ⟨n - 2, by omega⟩ (by show ((n - 2 : ℕ) : ℝ) ≠ _; rw [c2, hh]; intro h; linarith)
    refine ⟨_, _, ne (k := ⟨n - 1, by omega⟩) (k' := ⟨n - 2, by omega⟩) (by simp only; omega), ⟨a, ?_⟩, b, ?_⟩
    · rw [a']; exact mul_neg_of_pos_of_neg (by show 0 < ((n - 1 : ℕ) : ℝ) - half n; rw [c1, hh]; linarith) h
    · rw [b']; exact mul_neg_of_pos_of_neg (by show 0 < ((n - 2 : ℕ) : ℝ) - half n; rw [c2, hh]; linarith) h
  · obtain ⟨a, a'⟩ := inn ⟨0, by omega⟩ (by show ((0 : ℕ) : ℝ) ≠ _; rw [hh]; push_cast; intro h; linarith)
    obtain ⟨b, b'⟩ := inn ⟨1, by omega⟩ (by show ((1 : ℕ) : ℝ) ≠ _; rw [hh]; push_cast; intro h; linarith)
    refine ⟨_, _, ne (k := ⟨0, by omega⟩) (k' := ⟨1, by omega⟩) (by simp only; omega), ⟨a, ?_⟩, b, ?_⟩
    · rw [a']; exact mul_neg_of_neg_of_pos (by show ((0 : ℕ) : ℝ) - half n < 0; rw [hh]; push_cast; linarith) h
    · rw [b']; exact mul_neg_of_neg_of_pos (by show ((1 : ℕ) : ℝ) - half n < 0; rw [hh]; push_cast; linarith) h

/-- **The leader breaks beside the middle column** below the row `ρ`; all followers only fall, not below `ρ - κ - 3/5`, and
those on the other side of the middle have targets at most `1/10` below the row. -/
structure Beside (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → ((x l).1 ≠ 0 ∧ (x l).2 ≤ ρ) ∧
    (ρ - 3 * κ - 13 / 5 ≤ (x l).2 ∧ ρ - 3 * κ - 13 / 5 ≤ (y l).2) ∧ Mode κ x ρ (x l) (y l)
  foll : ∀ f, Inner n (x f).1 → (ρ - κ - 3 / 5 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ ρ) ∧
    ∀ l, Leads x 0 l → (x f).1 * (x l).1 < 0 → ρ - 1 / 10 ≤ (y f).2

theorem Drop.beside (h : Drop x y ρ) (hy : ∀ l, Leads x 0 l → y l = x l ∧ (x l).1 ≠ 0 ∧ |(x l).1| ≠ 2 / 5) :
    Beside κ x y ρ := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  refine ⟨fun l hl => ?_, fun f hf => ?_⟩
  · obtain ⟨a, a1, a2⟩ := hy l hl
    have a3 := (h.lead l hl).1
    rw [a]
    exact ⟨⟨a1, a3.le⟩, ⟨by linarith, by linarith⟩, .inl ⟨rfl, a2, le_rfl⟩⟩
  · obtain ⟨a, a1, a2⟩ := h.foll f hf
    exact ⟨⟨by linarith, a1, a2⟩, fun _ _ _ => a⟩

theorem Beside.settled (ho : Odd n) (h : Beside κ x y ρ) (hW : ∃ h, WaitX x h) : Settled x y := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  refine mode_settled ho (fun l hl => (h.lead l hl).2.2) (fun f hf => ?_) hW
  obtain ⟨⟨a, a1, -⟩, -⟩ := h.foll f hf
  constructor <;> linarith

/-- Once it is out of reach of the height `1/10` below the row, it is far. -/
theorem Beside.far (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Beside κ x y ρ)
    (hd : ∀ l, Leads x 0 l → (x l).2 ≤ ρ - 1 / 10 ∧ 1 / 9 < (x l).1 ^ 2 + ((x l).2 - (ρ - 1 / 10)) ^ 2) :
    Far κ x y (ρ - 1 / 10) ρ := by
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  refine ⟨fun l hl => ?_, ?_, fun f hf => ?_⟩
  · obtain ⟨⟨a, -⟩, ⟨a1, a2⟩, hM⟩ := h.lead l hl
    exact ⟨⟨a, hd l hl⟩, ⟨by linarith, by linarith⟩, hM⟩
  · obtain ⟨f, f', hne, ⟨a, a'⟩, b, b'⟩ := two_side ho hn hc (h.lead l hl).1.1
    have k := (h.foll f a).2 l hl a'
    have k' := (h.foll f' b).2 l hl b'
    exact ⟨f, f', hne, ⟨a, k.trans (h.foll f a).1.2.1, k⟩, b, k'.trans (h.foll f' b).1.2.1, k'⟩
  · obtain ⟨⟨a, a1, a2⟩, -⟩ := h.foll f hf
    exact ⟨⟨a2, a1.trans a2⟩, .inr ⟨a1, by linarith⟩⟩

theorem beside_move (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Beside κ x y ρ) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Beside κ x' y ρ := by
  have fol : ∀ f, Inner n (x f).1 → (x' f).2 ≤ (x f).2 ∧ (y f).2 ≤ (x' f).2 := fun f hf => by
    obtain ⟨⟨-, a1, -⟩, -⟩ := h.foll f hf
    by_cases hj : f = i
    · subst hj
      rw [hi, SevenOver.part_snd]
      constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
    · rw [hne f hj]; exact ⟨le_rfl, a1⟩
  have mono : ∀ (c : ℝ) f, Inner n (x f).1 → (x f).2 + 1 / 10 < c → Inner n (x' f).1 ∧ (x' f).2 ≤ (x f).2 := fun c f hf _ =>
    ⟨same_inner hn hc hc' hf, (fol f hf).1⟩
  -- the leader keeps its side
  have side : ∀ l, Leads x 0 l → 0 < (x l).1 * (x' l).1 := fun l hl => by
    obtain ⟨⟨a, -⟩, -, hM⟩ := h.lead l hl
    by_cases hj : l = i
    · subst hj; exact (mode_step b0 b1 hi a hM).2.1
    · rw [hne l hj]; exact mul_self_pos.2 a
  refine ⟨fun l hl => ?_, fun f hf => ?_⟩
  · have hl := same_lead hn hc' hc hl
    obtain ⟨⟨a, a1⟩, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    by_cases hj : l = i
    · subst hj
      obtain ⟨m1, m2, ⟨m3, m4⟩, -⟩ := mode_step b0 b1 hi a hM
      exact ⟨⟨right_ne_zero_of_mul m2.ne', m3.trans a1⟩, ⟨a4.trans m4, a4⟩, mode_mono m1 (mono _)⟩
    · rw [hne l hj]
      exact ⟨⟨a, a1⟩, ⟨a3, a4⟩, mode_mono hM (mono _)⟩
  · have hf0 := same_inner hn hc' hc hf
    obtain ⟨⟨a, a1, a2⟩, d⟩ := h.foll f hf0
    obtain ⟨k, k'⟩ := fol f hf0
    refine ⟨⟨a, k', k.trans a2⟩, fun l hl hs => ?_⟩
    have hl := same_lead hn hc' hc hl
    refine d l hl ?_
    rw [inner_at hn hc' hf, ← inner_at hn hc hf0] at hs
    have := side l hl
    by_contra hge
    have h1 : 0 ≤ ((x f).1 * (x l).1) * ((x l).1 * (x' l).1) := mul_nonneg (not_lt.1 hge) this.le
    have h3 : ((x f).1 * (x' l).1) * ((x l).1 * (x l).1) < 0 :=
      mul_neg_of_neg_of_pos hs (mul_self_pos.2 (h.lead l hl).1.1)
    nlinarith

/-- **A *Look* keeps the leader beside the middle column**, if the break is not complete and a view of the leader is not
good; the last clause is the progress of the leader. -/
theorem beside_look {q : ℝ} (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {col : Fin n → Fin m}
    (h : Beside (palette col).card x y ρ) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : SevenOver.Toward q (x i) (y' i) s) (hne : ∀ j, j ≠ i → y' j = y j)
    (hno : Leads x 0 i → ¬ ((∃ H, HomeAt n (Finset.univ.image x) H) ∨
      ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j)))) :
    Beside (palette col).card x y' ρ ∧ (Leads x 0 i →
      (|(x i).1| + min q (1 / 10) ≤ |(y' i).1| ∧ (y' i).2 = (x i).2) ∨ (x i).2 ≤ ρ - 2 * (palette col).card - 2 ∨
        ((y' i).1 = (x i).1 ∧ ((y' i).2 ≤ ρ - 2 * (palette col).card - 2 ∨ (y' i).2 ≤ (x i).2 - q))) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  rcases inner_or hn hc i with hin | ⟨b, hl⟩
  · refine ⟨⟨fun l hl => ?_, fun f hf => ?_⟩, fun hl => absurd hl.2 (hin 0 hb)⟩
    · rw [hne l fun e => hin 0 hb (e ▸ hl.2)]; exact h.lead l hl
    by_cases hj : f = i
    swap
    · rw [hne f hj]; exact h.foll f hf
    subst hj
    obtain ⟨⟨a, a1, a2⟩, d⟩ := h.foll f hf
    rcases off_follower ho hn hc (fun l hl => (h.lead l hl).1.1) hW hQ hs hf with rfl | ⟨Ξ, k, k1, k2, rfl, k3, k4, k5⟩
    · obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x f).2) hq (by rwa [sub_self]) le_rfl
      exact ⟨⟨by linarith, c3, a2⟩, fun l hl hs => (d l hl hs).trans (a1.trans c2)⟩
    · obtain ⟨-, c2, c3, -⟩ := hT.vert hq k3
      obtain ⟨b, l, hl⟩ := lead_ex hn hc
      obtain rfl := (base_odd ho).1 hl.1
      obtain ⟨g, hgf, hg, hgs⟩ : ∃ g, g ≠ f ∧ Inner n (x g).1 ∧ (x g).1 * (x l).1 < 0 := by
        obtain ⟨g, g', hgg, ⟨a, a'⟩, b, b'⟩ := two_side ho hn hc (h.lead l hl).1.1
        by_cases hgf : g = f
        · exact ⟨g', fun h => hgg (hgf.trans h.symm), b, b'⟩
        · exact ⟨g, hgf, a, a'⟩
      have g1 := ((h.foll g hg).2 l hl hgs).trans (h.foll g hg).1.2.1
      have hΞ : ρ - 1 / 10 ≤ Ξ := by
        rcases k5 g hgf hg with h | h
        · linarith
        · have h : (x g).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
          have : (0 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := Nat.cast_nonneg _
          linarith
      have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
      have c2 : Ξ - ((k : ℝ) + 1 / 2) ≤ (y' f).2 := c2
      refine ⟨⟨by linarith, c3, a2⟩, fun l hl hs => ?_⟩
      have onc : OnCol n (x f).1 := ⟨e f, (e f).isLt, inner_at hn hc hf⟩
      have := sig_side ho onc (fun b hb hN => hf b hb (wide_of_near hN)) k1 k2 Ξ
      rw [← k4 l hl] at this
      exact absurd hs (not_lt.2 this.le)
  · obtain rfl := (base_odd ho).1 hl.1
    obtain ⟨⟨u0, u1⟩, ⟨a3, a4⟩, -⟩ := h.lead i hl
    have hB := leader_breaks ho hW hQ hs hl (fun h => hno hl (.inl h)) fun h => hno hl (.inr h)
    obtain ⟨W, ⟨f, hf, e1⟩, -, hd⟩ := break_dest ho hn hc u0 hW hQ hB hl
    obtain ⟨⟨f1, f2, f3⟩, -⟩ := h.foll f hf
    obtain ⟨m1, m2, m3⟩ := mode_look hq ⟨f, hf, e1⟩ (e1 ▸ f3) hT hd
    refine ⟨⟨fun l hl' => ?_, fun f hf => ?_⟩, fun _ => m3⟩
    · rw [lead_one hn hc hl' hl]; exact ⟨⟨u0, u1⟩, ⟨a3, m2 _ a3 (by linarith)⟩, m1⟩
    · rw [hne f fun e => hf 0 hb (e ▸ hl.2)]; exact h.foll f hf

section runs

open SevenOver (Looking unit_event robot_event completes_aims Sinks Falls epochs_falls part_le_max part_fst part_snd)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **A good *Look***: robot `l` looks, or gets a new target, at time `t`, and its view is a homecoming or sound for some own
colour (`Sees`). -/
def Good (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  (r.Looks t l ∨ aimAt r (t + 1) l ≠ aimAt r t l) ∧ Sees r α c t l

/-- **Beside the middle column the leader comes out of reach**, for odd `n`, in `N + 1` epochs, if it has no good *Look*;
or the break is settled before. -/
theorem beside_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ}
    (h : Beside (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ)
    (hno : ∀ t, s ≤ t → t < T → ∀ l, Leads (placesAt r α c t) 0 l → ¬ Good r α c t l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Beside (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ ∧
      (Settled (placesAt r α c t) (aimsAt r α c t) ∨
        Far (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) (ρ - 1 / 10) ρ) := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hcon
  push Not at hcon
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have one : ∀ t ≥ s, ∀ {l'}, Leads (placesAt r α c t) 0 l' → l' = l := fun t ht {l'} h =>
    lead_one hn (hc t ht) h (hl₀ t ht)
  have noW : ∀ t, s ≤ t → t ≤ T → Beside κ (placesAt r α c t) (aimsAt r α c t) ρ → ¬ ∃ h, WaitX (placesAt r α c t) h :=
    fun t h1 h3 hB hW => (hcon t h1 h3 hB).1 (hB.settled ho hW)
  have look : ∀ t, s ≤ t → t < T → Beside κ (placesAt r α c t) (aimsAt r α c t) ρ → ∀ i, Looking r α c t i →
      (i = l → r.Looks t l ∨ aimsAt r α c (t + 1) l ≠ aimsAt r α c t l) →
      Beside κ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ ∧ (i = l →
        (|(placesAt r α c t l).1| + min (δ / α) (1 / 10) ≤ |(aimsAt r α c (t + 1) l).1| ∧
          (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2) ∨ (placesAt r α c t l).2 ≤ ρ - 2 * κ - 2 ∨
        ((aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧ ((aimsAt r α c (t + 1) l).2 ≤ ρ - 2 * κ - 2 ∨
          (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 - δ / α))) := by
    rintro t ht htT h i ⟨h1, h3, hne, Q, σ, z, hQ, hs, hTo⟩ hnew
    have := beside_look hq.le ho hn (hc t ht) h (noW t ht htT.le h) hQ hs hTo hne fun hi hS => by
      obtain rfl := one t ht hi
      refine hno t ht htT i hi ⟨(hnew rfl).imp id fun h h' => h ?_, hS⟩
      unfold aimsAt shape; rw [h']
    rw [h1]
    exact ⟨this.1, fun hi => by subst hi; exact this.2 (hl₀ t ht)⟩
  have key : ∀ t, s ≤ t → t ≤ T → Beside κ (placesAt r α c t) (aimsAt r α c t) ρ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro htT
      have h := ih (by omega)
      rcases (unit_event hδ hr hn h2 (fr t ht)).2.1 with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, hk⟩
      · rw [h1, h3]; exact h
      · rw [h3]; exact beside_move hn (hc t ht) (hc (t + 1) (by omega)) h b0 b1 hj hne
      · by_cases hnew : j = l ∧ aimsAt r α c (t + 1) l = aimsAt r α c t l
        · have : aimsAt r α c (t + 1) = aimsAt r α c t := funext fun g => by
            by_cases hg : g = j
            · rw [hg, hnew.1]; exact hnew.2
            · exact hk.2.2.1 g hg
          rw [hk.1, this]; exact h
        · exact (look t ht (by omega) h j hk fun hj => .inr fun h' => hnew ⟨hj, h'⟩).1
  have size : ∀ t, s ≤ t → t ≤ T → ρ - 13 / 30 ≤ (placesAt r α c t l).2 ∧
      ¬ ((placesAt r α c t l).2 ≤ ρ - 1 / 10 ∧ 1 / 9 < (placesAt r α c t l).1 ^ 2 +
        ((placesAt r α c t l).2 - (ρ - 1 / 10)) ^ 2) := fun t ht htT => by
    have hB := key t ht htT
    have hnot : ¬ ((placesAt r α c t l).2 ≤ ρ - 1 / 10 ∧ 1 / 9 < (placesAt r α c t l).1 ^ 2 +
        ((placesAt r α c t l).2 - (ρ - 1 / 10)) ^ 2) := fun hd =>
      (hcon t ht htT hB).2 (hB.far ho hn (hc t ht) fun l' hl' => by rw [one t ht hl']; exact hd)
    refine ⟨?_, hnot⟩
    by_contra hlt
    exact hnot ⟨by linarith, by nlinarith [sq_nonneg (placesAt r α c t l).1]⟩
  have wide : ∀ t ≥ s, |(placesAt r α c t l).1| ≤ 1 / 2 := fun t ht => by
    have a := (hl₀ t ht).2
    unfold Wide at a
    rwa [ite_eq_left rfl] at a
  obtain ⟨A, h1A, hAT⟩ := epochs_add 1 hT
  have sA := epochs_le h1A
  have AT := epochs_le hAT
  have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
  have m1 := min_le_left (δ / α) (1 / 10)
  have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
    (X := fun t => (placesAt r α c t l).2 - (ρ - 13 / 30) + (1 / 2 - |(placesAt r α c t l).1|))
    (Y := fun t => (aimsAt r α c t l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAT
    (fun t h1 h3 => by
      have ht : s ≤ t := by omega
      rcases robot_event hδ hr hn h2 (fr t ht) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        have m : 0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
          rcases ((key t ht h3.le).lead l (hl₀ t ht)).2.2 with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, a, -⟩
          · rw [a]; exact mul_self_nonneg _
          · exact a
          · exact a
        show (placesAt r α c (t + 1) l).2 - (ρ - 13 / 30) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
        rw [k1, part_fst, part_snd, abs_mix m b0 b1]
        refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        by_cases hnew : aimsAt r α c (t + 1) l = aimsAt r α c t l
        · simp only [hnew]; exact le_rfl
        show (aimsAt r α c (t + 1) l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (aimsAt r α c t l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c t l).1|)
        rw [hk.2.1]
        have z1 := (size t ht h3.le).1
        rcases (look t ht h3 (key t ht h3.le) l hk fun _ => .inr hnew).2 rfl with ⟨a, a'⟩ | a | ⟨a, a' | a'⟩
        · linarith
        · linarith
        · rw [a]; linarith
        · rw [a]; linarith)
    (fun t h1 h3 => ⟨fun hk => by
      have ht : s ≤ t := by omega
      have hk' := (unit_event hδ hr hn h2 (fr t ht)).2.2 l hk
      have z1 := (size t ht h3.le).1
      show (aimsAt r α c (t + 1) l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
        max 0 ((placesAt r α c t l).2 - (ρ - 13 / 30) + (1 / 2 - |(placesAt r α c t l).1|) - _)
      rcases (look t ht h3 (key t ht h3.le) l hk' fun _ => .inl hk).2 rfl with ⟨a, a'⟩ | a | ⟨a, a' | a'⟩
      · exact le_max_of_le_right (by linarith)
      · linarith
      · exact le_max_of_le_left (by linarith [abs_nonneg (aimsAt r α c (t + 1) l).1])
      · rw [a]; exact le_max_of_le_right (by linarith),
      fun hk => by simp only [completes_aims hk]⟩)
  obtain ⟨⟨-, z3⟩, -, zM⟩ := (key A sA AT).lead l (hl₀ A sA)
  have z4 := SevenRow.mode_le zM
  have b1 : max ((placesAt r α c A l).2 - (ρ - 13 / 30) + (1 / 2 - |(placesAt r α c A l).1|))
      ((aimsAt r α c A l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
    rw [sub_nonpos]
    refine (max_le ?_ ?_).trans hN
    · linarith [abs_nonneg (placesAt r α c A l).1]
    · linarith [abs_nonneg (aimsAt r α c A l).1]
  rw [max_eq_left b1] at f
  have f := (le_max_left _ _).trans f
  have sT : s ≤ T := sA.trans AT
  obtain ⟨y1, y2⟩ := size T sT le_rfl
  have y3 := wide T sT
  have y4 : |(placesAt r α c T l).1| = 1 / 2 := by linarith
  have y5 : (placesAt r α c T l).2 = ρ - 13 / 30 := by linarith
  refine y2 ⟨by rw [y5]; linarith, ?_⟩
  rw [← sq_abs (placesAt r α c T l).1, y4]
  nlinarith [sq_nonneg ((placesAt r α c T l).2 - (ρ - 1 / 10))]

theorem Beside.close {κ n : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ : ℝ} (ho : Odd n) (hn : 5 ≤ n)
    (hc : Cells x e) (h : Beside κ x y ρ) : Close κ x y ρ := fun i => by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have key : ρ - 3 * κ - 3 ≤ (y i).2 ∧ (y i).2 ≤ (x i).2 ∧ (x i).2 ≤ ρ := by
    rcases inner_or hn hc i with hf | ⟨b, hl⟩
    · obtain ⟨⟨a, b, d⟩, -⟩ := h.foll i hf
      exact ⟨by linarith, b, d⟩
    · obtain rfl := (base_odd ho).1 hl.1
      obtain ⟨⟨-, a⟩, ⟨-, b⟩, hM⟩ := h.lead i hl
      exact ⟨by linarith, SevenRow.mode_le hM, a⟩
  obtain ⟨a, b, d⟩ := key
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Far.close {κ n : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ : ℝ} (ho : Odd n) (hn : 5 ≤ n)
    (hc : Cells x e) (h : Far κ x y (ρ - 1 / 10) ρ) : Close κ x y ρ := fun i => by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have key : (ρ - 3 * κ - 3 ≤ (y i).2 ∧ (y i).2 ≤ ρ) ∧ ρ - 3 * κ - 3 ≤ (x i).2 ∧ (x i).2 ≤ ρ := by
    rcases inner_or hn hc i with hf | ⟨b, hl⟩
    · obtain ⟨a, b⟩ := h.floor hf
      obtain ⟨⟨d, d'⟩, -⟩ := h.foll i hf
      exact ⟨⟨by linarith, d'⟩, by linarith, d⟩
    · obtain rfl := (base_odd ho).1 hl.1
      obtain ⟨⟨-, a, -⟩, ⟨a', b⟩, hM⟩ := h.lead i hl
      have := SevenRow.mode_le hM
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨⟨a, b⟩, d, d'⟩ := key
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **From the end of the old move to the end of the start**, for odd `n`: the leader rests on the row, off the middle column
and not at `2/5`, and has no good *Look*.  Moves of rule W may be pending. -/
theorem drop_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ}
    (h : Drop (placesAt r α c s) (aimsAt r α c s) ρ)
    (hy : ∀ l, Leads (placesAt r α c s) 0 l → aimsAt r α c s l = placesAt r α c s l ∧ (placesAt r α c s l).1 ≠ 0 ∧
      |(placesAt r α c s l).1| ≠ 2 / 5)
    (hno : ∀ t, s ≤ t → t < T → ∀ l, Leads (placesAt r α c t) 0 l → ¬ Good r α c t l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10))
    (hT : r.EpochsBetween (1 + N + (1 + N + N)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ := by
  obtain ⟨B, hB, hBT⟩ := epochs_add (1 + N) hT
  have BT := epochs_le hBT
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  obtain ⟨t, st, tB, h1, h3 | h3⟩ := beside_ends hδ hr ho hn h2 hFr (h.beside hy) (fun t a b => hno t a (by omega)) hN hB
  · exact ⟨t, st, by omega, .inr (.inl h3), h1.close ho hn (hc t st)⟩
  · obtain ⟨u, tu, uT, h4, h5⟩ := far_ends hδ hr ho hn h2 (N := N) (p2_frame δ hδ w r hr hn h2 α c s hFr t st)
      (by linarith) h3 hN (epochs_earlier tB hBT)
    exact ⟨u, by omega, uT, .inr (.inl h4), h5.close ho hn (hc u (by omega))⟩

end runs

/-! ## `RowOver` for odd `n` -/

section final

open SevenOver (part_fst)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The state in which rule W has acted on the old move**: the leader rests on the row `ρ`, less than `2/5` from the middle,
and all followers have places and targets at most `1/10` below the row, no target above its place. -/
def Dropped (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (s : ℕ) : Prop :=
  Drop (placesAt r α c s) (aimsAt r α c s) ρ ∧
    ∀ l, Leads (placesAt r α c s) 0 l → aimsAt r α c s l = placesAt r α c s l ∧ |(placesAt r α c s l).1| < 2 / 5

/-- **The leader is called** between `s` and `T`: at time `s` it is on the middle column, or it has a good *Look*. -/
def Called (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ l, Leads (placesAt r α c s) 0 l ∧ ((placesAt r α c s l).1 = 0 ∨ ∃ t, s ≤ t ∧ t < T ∧ Good r α c t l)

/-- The conclusion of `RowOver` between `s` and `T`. -/
def OverNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧
    ∀ i, |r.posAt u i 1 - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α ∧
      |aimAt r u i 1 - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α

/-- A level row in folded units. -/
theorem row_units {s : ℕ} (hR : RowPhase (r.posAt s) (aimAt r s)) : ∃ ρ : ℝ, (∀ i, r.posAt s i 1 / α = ρ) ∧
    ∀ j, (placesAt r α c s j).2 = ρ ∧ (aimsAt r α c s j).2 = ρ := by
  obtain ⟨L, R, k, hR⟩ := hR
  refine ⟨r.posAt s ⟨0, w.2.1⟩ 1 / α, fun i => by rw [hR.row i], fun j => ⟨?_, ?_⟩⟩
  · show (r.posAt s j 1 - 0) / α = _; rw [sub_zero, hR.row j]
  · show (aimAt r s j 1 - 0) / α = _; rw [sub_zero, hR.flat j, hR.row j]

/-- Closeness to the row, in the plane. -/
theorem near_plane (hα : 0 < α) {ρ : ℝ} {s T : ℕ} (hρ : ∀ i, r.posAt s i 1 / α = ρ)
    (h : ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ) :
    OverNear r α c s T := by
  obtain ⟨u, su, uT, hO, hC⟩ := h
  refine ⟨u, su, uT, hO, fun i => ?_⟩
  have key : ∀ z : ℝ, |(z - 0) / α - ρ| ≤ 3 * (palette w.1.col).card + 3 →
      |z - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α := fun z hz => by
    rwa [← hρ i, sub_zero, ← sub_div, abs_div, abs_of_pos hα, div_le_iff₀ hα] at hz
  exact ⟨key _ (hC i).1, key _ (hC i).2⟩

/-- The number of least moves on the way of a leader is at most `30` times `epochs`. -/
theorem budget (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    1 ≤ epochs δ w.1 ∧ 3 * ((palette w.1.col).card : ℝ) + 3 ≤ ((30 * epochs δ w.1 : ℕ) : ℝ) * min (δ / α) (1 / 10) := by
  have hn' : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  set D : ℕ := ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ with hD
  have hE : epochs δ w.1 = w.1.n * D := rfl
  have d1 : height w.1 ≤ ⌈height w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have d2 : width w.1 ≤ ⌈width w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have d3 : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ * δ := by positivity
  have hDδ : α * ((w.1.n : ℝ) - 1) ≤ 2 * (D * δ) := by
    have : 2 * (α * half w.1.n) = α * ((w.1.n : ℝ) - 1) := by unfold half; ring
    rw [this] at hsp
    rw [hD]; push_cast; linarith
  have hD2 : 2 * α ≤ D * δ := by nlinarith
  have hD1 : 1 ≤ D := by
    by_contra h
    have : D = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hD2
    linarith
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hκ : 2 * ((palette w.1.col).card : ℝ) ≤ w.1.n := by exact_mod_cast two_colours_le w
  rw [hE]
  refine ⟨Nat.mul_pos (by omega) hD1, ?_⟩
  push_cast
  rcases min_choice (δ / α) (1 / 10) with h | h <;> rw [h]
  · have h1 : 2 ≤ D * (δ / α) := by rw [← mul_div_assoc, le_div_iff₀ hα]; exact hD2
    have : 30 * ((w.1.n : ℝ) * D) * (δ / α) = 30 * w.1.n * (D * (δ / α)) := by ring
    rw [this]; nlinarith
  · nlinarith

/-- **From a level row, odd `n`, every case**: in `1 + M` epochs, `M ≥ 92 epochs`, the start is over near the row; or within
one epoch the state is `Dropped`, after a *Look* in which rule W acted on the old move, and the leader is called. -/
theorem row_cases (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) {s T M : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hR : RowPhase (r.posAt s) (aimAt r s)) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hM : 92 * epochs δ w.1 ≤ M) (hT : r.EpochsBetween (1 + M) s T) :
    OverNear r α c s T ∨ ∃ (ρ : ℝ) (t₀ : ℕ), (∀ i, r.posAt s i 1 / α = ρ) ∧ s ≤ t₀ ∧ r.EpochsBetween M t₀ T ∧
      Dropped r α c ρ t₀ ∧ Called r α c t₀ T ∧ ∃ l t, Leads (placesAt r α c s) 0 l ∧ OldWait r α c s l t := by
  have hα := hFr.1
  obtain ⟨ρ, hρ, hrow⟩ := row_units (α := α) (c := c) hR
  obtain ⟨hE, hN⟩ := budget hδ hα hn hsp
  set N := 30 * epochs δ w.1 with hNd
  obtain ⟨A, hA, hAT⟩ := epochs_add 1 hT
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨t₀, s0, t0A, heq, hD, h⟩ := old_ends hδ hr ho hn h2 hFr hrow hl (old_aim ho hn hFr hR hl) hA
  have hT0 := epochs_earlier t0A hAT
  have hl0 : Leads (placesAt r α c t₀) 0 l := same_lead hn (hc s le_rfl) (hc t₀ s0) hl
  have one : ∀ {l'}, Leads (placesAt r α c t₀) 0 l' → l' = l := fun h => lead_one hn (hc t₀ s0) h hl0
  have fr := p2_frame δ hδ w r hr hn h2 α c s hFr t₀ s0
  have tT := epochs_le hT0
  rcases h with h | ⟨h25, t, hW⟩
  · -- all robots rest on the row
    left
    obtain ⟨u, tu, uT, hO, hC⟩ := SevenRow.row_ends hδ hr ho hn h2 fr h
      (fun l' hl' => .inl (by rw [one hl']; exact heq)) hN (epochs_fewer hT0 (by omega))
    exact near_plane hα hρ ⟨u, by omega, uT, hO, hC⟩
  rcases h25.eq_or_lt with h25 | h25
  · -- the leader waits at `2/5`
    left
    have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    refine near_plane hα hρ ⟨t₀, s0, tT, .inr (.inl fun b l' hl' => ?_), fun i => ?_⟩
    · obtain rfl := (base_odd ho).1 hl'.1
      obtain rfl := one hl'
      show (offs 0 (placesAt r α c t₀ l').1 = _ ∧ offs 0 (aimsAt r α c t₀ l').1 = _) ∧ ∀ f, Inner _ (placesAt r α c t₀ f).1 →
        (placesAt r α c t₀ l').2 - 1 / 10 ≤ (placesAt r α c t₀ f).2 ∧ (placesAt r α c t₀ l').2 - 1 / 10 ≤ (aimsAt r α c t₀ f).2
      rw [heq, offs_mid]
      refine ⟨⟨h25, h25⟩, fun f hf => ?_⟩
      obtain ⟨a, a1, -⟩ := hD.foll f hf
      rw [(hD.lead l' hl').1]
      exact ⟨by linarith, a⟩
    · rcases inner_or hn (hc t₀ s0) i with hf | ⟨b, hf⟩
      · obtain ⟨a, a1, a2⟩ := hD.foll i hf
        constructor <;> rw [abs_le] <;> constructor <;> linarith
      · obtain rfl := (base_odd ho).1 hf.1
        obtain ⟨a, a1⟩ := hD.lead i hf
        rw [a, a1, sub_self, abs_zero]
        constructor <;> linarith
  by_cases hC : Called r α c t₀ T
  · exact .inr ⟨ρ, t₀, hρ, s0, hT0, ⟨hD, fun l' hl' => by rw [one hl']; exact ⟨heq, h25⟩⟩, hC, l, t, hl, hW⟩
  · left
    have hno : ∀ t, t₀ ≤ t → t < T → ∀ l', Leads (placesAt r α c t) 0 l' → ¬ Good r α c t l' := fun t a a' l' hl' hG =>
      hC ⟨l', same_lead hn (hc t (by omega)) (hc t₀ s0) hl', .inr ⟨t, a, a', hG⟩⟩
    obtain ⟨u, tu, uT, hO, hCl⟩ := drop_ends hδ hr ho hn h2 fr hD
      (fun l' hl' => by rw [one hl']; exact ⟨heq, fun h0 => hC ⟨l, hl0, .inl h0⟩, h25.ne⟩) hno hN
      (epochs_fewer hT0 (by omega))
    exact near_plane hα hρ ⟨u, by omega, uT, hO, hCl⟩

/-- **`RowOver` for odd `n`, if rule W never acts on the old move** (the last hypothesis), with `C = 93`: no follower gets a
new target while the leader is at `2/5` on its first way along the row. -/
theorem rowOver_odd_quiet : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
    Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
    (∀ l t, Leads (placesAt r α c s) 0 l → ¬ OldWait r α c s l t) →
    2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → OverNear r α c s T := by
  refine ⟨93, fun δ hδ w hn ho h2 r hr α c s hFr hR hW hsp T hT => ?_⟩
  have hE := (budget hδ hFr.1 hn hsp).1
  rcases row_cases hδ hn ho h2 hr hFr hR hsp le_rfl (epochs_fewer hT (by omega)) with h | ⟨-, -, -, -, -, -, -, l, t, hl, h⟩
  · exact h
  · exact absurd h (hW l t hl)

/-- **`RowOver` for odd `n`, except for an old move of the leader from `2/5` or farther out to a point nearer than `2/5`**
(the last hypothesis on the state), with `C = 93`.  The old move may end at `2/5`. -/
theorem rowOver_odd_end : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
    Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
    (∀ l, Leads (placesAt r α c s) 0 l → aimsAt r α c s l = placesAt r α c s l ∨ |(placesAt r α c s l).1| < 2 / 5 ∨
      2 / 5 ≤ |(aimsAt r α c s l).1|) →
    2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → OverNear r α c s T := by
  obtain ⟨C, h⟩ := rowOver_odd_quiet
  refine ⟨C, fun δ hδ w hn ho h2 r hr α c s hFr hR hW hsp T hT => h δ hδ w hn ho h2 r hr α c s hFr hR ?_ hsp T hT⟩
  rintro l t hl ⟨st, hne, h25, -⟩
  obtain ⟨sd, sd'⟩ := old_aim ho hn hFr hR hl
  change 0 ≤ (placesAt r α c s l).1 * (aimsAt r α c s l).1 at sd
  change |(aimsAt r α c s l).1| ≤ |(placesAt r α c s l).1| at sd'
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  -- the leader stays on the way of its old move
  have way : ∀ t', s ≤ t' → t' ≤ t → aimsAt r α c t' l = aimsAt r α c s l ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ placesAt r α c t' l = partWay (placesAt r α c s l) (aimsAt r α c s l) β := by
    intro t' ht'
    induction t', ht' using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, 0, le_rfl, zero_le_one, by unfold partWay; simp⟩
    | succ t' ht' ih =>
      intro h3
      obtain ⟨a, β, b0, b1, a'⟩ := ih (by omega)
      rcases SevenOver.robot_event hδ hr hn h2 (fr t' ht') l with ⟨γ, g0, g1, k1, k3⟩ | hk
      · refine ⟨k3.trans a, β + γ * (1 - β), add_nonneg b0 (mul_nonneg g0 (sub_nonneg.2 b1)),
          by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 b1)], ?_⟩
        rw [k1, a, a']
        unfold partWay
        refine Prod.ext ?_ ?_ <;> simp only <;> ring
      · exact absurd hk.2.1 (hne t' ht' (by omega))
  obtain ⟨a, β, b0, b1, a'⟩ := way t st le_rfl
  rw [a', part_fst, abs_mix sd b0 b1] at h25
  rcases hW l hl with h | h | h
  · exact hne s le_rfl st h
  · linarith [mul_nonneg b0 (sub_nonneg.2 sd')]
  · -- the leader is at its target
    have p := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 sd')
    have e1 : |(aimsAt r α c s l).1| = 2 / 5 := by linarith
    have e2 : (1 - β) * (|(placesAt r α c s l).1| - |(aimsAt r α c s l).1|) = 0 := by linarith
    refine hne t st le_rfl ?_
    rw [a, a']
    rcases mul_eq_zero.1 e2 with e2 | e2
    · rw [show β = 1 by linarith]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
    · obtain ⟨ρ, -, hrow⟩ := row_units (α := α) (c := c) hR
      have e3 : aimsAt r α c s l = placesAt r α c s l := by
        refine Prod.ext ?_ ((hrow l).2.trans (hrow l).1.symm)
        rcases abs_eq_abs.1 (show |(placesAt r α c s l).1| = |(aimsAt r α c s l).1| by linarith) with h | h
        · exact h.symm
        · rw [h] at sd ⊢
          have : (aimsAt r α c s l).1 = 0 := by nlinarith
          rw [this, neg_zero]
      rw [e3]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- **What is left for odd `n`**, STATED ONLY: rule W has acted on the old move, the leader rests on the row, and it is called
(it is on the middle column, or it has a good *Look*); then the start is over in time, near the row `ρ`. -/
def CalledEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → Dropped r α c ρ s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → Called r α c s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ

/-- `RowOver` for the teams with the property `S` of `n`. -/
def RowOverFor (S : ℕ → Prop) : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → S w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
  Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
  2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → OverNear r α c s T

/-- **`RowOver` for all odd `n` from `CalledEnds`.** -/
theorem rowOver_odd_of (h : CalledEnds) : RowOverFor Odd := by
  obtain ⟨C, h⟩ := h
  refine ⟨93 + C, fun δ hδ w hn ho h2 r hr α c s hFr hR hsp T hT => ?_⟩
  have hE := (budget hδ hFr.1 hn hsp).1
  have e1 : (93 + C) * epochs δ w.1 = 93 * epochs δ w.1 + C * epochs δ w.1 := by ring
  rw [e1] at hT
  rcases row_cases (M := 92 * epochs δ w.1 + C * epochs δ w.1) hδ hn ho h2 hr hFr hR hsp (by omega)
    (epochs_fewer hT (by omega)) with h' | ⟨ρ, t₀, hρ, s0, hT0, hD, hC, -⟩
  · exact h'
  · obtain ⟨u, tu, uT, hO, hCl⟩ := h δ hδ w hn ho h2 r hr α c ρ t₀ (p2_frame δ hδ w r hr hn h2 α c s hFr t₀ s0) hD hsp T
      (epochs_fewer hT0 (by omega)) hC
    exact near_plane hFr.1 hρ ⟨u, by omega, uT, hO, hCl⟩

/-- **`RowOver` from `CalledEnds` and the even case.** -/
theorem rowOver_of (h : CalledEnds) (h' : RowOverFor fun n => ¬ Odd n) : RowOver := by
  obtain ⟨C, h⟩ := rowOver_odd_of h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', fun δ hδ w hn h2 r hr α c s hFr hR hsp T hT => ?_⟩
  by_cases ho : Odd w.1.n
  · exact h δ hδ w hn ho h2 r hr α c s hFr hR hsp T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · exact h' δ hδ w hn ho h2 r hr α c s hFr hR hsp T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end final

end SevenRowRest

end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
