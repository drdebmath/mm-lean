module

public import MobilityMatters.Survey.Separation.Async.SevenColumnEnds

@[expose] public section

/-!
# Seventh revision for `separation/async`: once the common height is fixed, or a follower is lost, the start ends (odd `n`)

Hub task 7208.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

**`SevenColumnEnds.ColumnEnds` is neither proved nor refuted here.**  It is shown equivalent to `ColumnFixed` (open), which has
the same hypotheses and one more outcome, `Fixed`: the leader breaks beside the middle column below the row `ρ`, and

* `Lost`: one follower has place and target at most `1/10` below `ρ`, another one is below its row for the height `ρ - 1/10`; or
* `Calm`: all followers rest, two of them at most `1/10` below `ρ`; or
* `Sent`: one follower was called, the leader is still at the signal point, all others rest, one of them on the height of the call.

What comes after `Fixed` is proved here.  Everything is for odd `n`; `κ` is the number of colours.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188: what a sound view says while the leader is off the middle column | `SevenColumnFixed.sound_facts`, `sound_high` | PROVED |
| ours: with one follower not below `Z`, and the leader below `Z` and more than `1/3` from `(0, Z)`, no view is sound | `SevenColumnFixed.unsound_out` | PROVED |
| ours: with one high follower, and one below its row, no view is sound, but perhaps that of the low one | `SevenColumnFixed.unsound_lost` | PROVED |
| ours: one event keeps the leader out of reach | `SevenColumnFixed.out_next` | PROVED |
| ours: one event keeps a lost follower lost | `SevenColumnFixed.lost_next` | PROVED |
| ours: one event while the height is fixed: it stays fixed, or the leader is out of reach | `SevenColumnFixed.calm_next`, `sent_next` | PROVED |
| ours: a good *Look* while the height is fixed ends the start | `SevenColumnFixed.fixed_good`, `done_of_look` | PROVED |
| ours: out of reach, a settled break in `2 N + 1` epochs, `3 κ + 3 ≤ N min (δ/α) (1/10)` | `SevenColumnFixed.out_ends` | PROVED |
| ours: from `Fixed`, over near the row or out of reach in `N + 1` epochs | `SevenColumnFixed.fixed_out` | PROVED |
| ours: from `Fixed` the start is over near the row in `92` times `epochs` epochs | `SevenColumnFixed.done_of_fixed` | PROVED |
| ours: from a dropped row and a state `Rest`, over near the row, or `Gone`, or `Fixed` | `SevenColumnFixed.ColumnFixed` | STATED ONLY, **OPEN** |
| ours, task 7201 | `ColumnEnds ↔ ColumnFixed` by `SevenColumnFixed.columnEnds_iff` | PROVED (the equivalence, neither side) |
| ours, task 7172 | `CalledEnds` by `SevenColumnFixed.calledEnds_of_fixed` | PROVED (CONDITIONAL: `ColumnFixed`) |
| ours, S5 for all odd `n` | `RowOverFor Odd` by `SevenColumnFixed.rowOver_odd_of_fixed` | PROVED (CONDITIONAL: `ColumnFixed`) |

The counts of epochs are those of `SevenRowRest.beside_ends` and `SevenColumnEnds.gone_ends`.  Their states do not fit: `Beside`
needs a high follower on each side, and `Gone` needs the leader `1/3` off the middle column.

## Why `ColumnFixed` should be true (by hand, not proved)

* A leader without a sound view breaks downwards only while no follower is more than `3/4` below it.  After a wrong call it comes
  back to a ray by an outward break, for which a follower must be low, or by a homecoming.  So only the first wrong deep call can
  come from a downward break; the second comes from the ray to a follower `±2`, on the other side of the middle.
* A wrong deep call of `±2` needs the ray to `±3`, so both `±2` on their rows; both then rest there and fix the height.
* For `n = 5` with two colours a wrong deep call with its return costs more than `9/100` of height, and the old targets allow `1/10`.

An aimed random search (doubles, our own transcription, the final phase not modelled; `n = 5, 7, 9, 13`, about 43 million runs) met no
second deep target.  **Its control failed** (14 million runs more): it also misses the run of task 7201 with two deep targets and the drift of task 7191.
So the search is no evidence.

## What is left (a flat list)

1. `ColumnFixed`, the first epoch after `Rest`: at most two wrong deep targets, both of followers next to the middle column, while old
   targets are pending.  Not started in Lean.
2. `ColumnFixed`, the states after the first epoch that `Fixed` does not cover: fewer than two followers at most `1/10` below `ρ`
   (the others were called before), or the leader on the middle column.
3. Even `n`: nothing is proved here.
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

namespace SevenColumnFixed

open Settle (Cells same_lead same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd)
open SevenRow (Mode Close break_dest abs_mix)
open SevenRowRest (mode_look mode_mono mode_step mode_settled off_follower leader_breaks image_places)
open SevenSideEnds (foll_of onCol_of same_col own_zero sig_same sig_up ray_sq one_of_sq same_x team_near)
open Six.Service (InOrder)

/-! ## Views while the leader is off the middle column -/

section units

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ Z q : ℝ} {κ : ℕ} {l i f g : Fin n}
  {col : Fin n → Fin m}

/-- `S` shows all robots, at heights from `v`; the followers other than `i` have their true colours. -/
structure View (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) (S : GridView m) : Prop where
  pal : ∀ q ∈ S, q.2 ∈ palette col
  back : ∀ q ∈ S, ∃ j, q.1 = ((x j).1, (x j).2 - v) ∧ (Inner n (x j).1 → j ≠ i → q.2 = col j)
  all : ∀ j, ∃ c, (((x j).1, (x j).2 - v), c) ∈ S ∧ (Inner n (x j).1 → j ≠ i → c = col j)

/-- The view of the leader `l` with the own colour `c`. -/
theorem view_lead (x : Fin n → ℝ × ℝ) (l : Fin n) {c : Fin m} (hc : c ∈ palette col) :
    View col x l 0 (Finset.univ.image fun j => (x j, if j = l then c else col j)) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [sub_zero]⟩,
    fun _ hj => ite_eq_right hj⟩⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    show (if j = l then c else col j) ∈ _
    split_ifs
    · exact hc
    · exact mem_palette col j
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, by rw [sub_zero], fun _ hj => ite_eq_right hj⟩

/-- An open gate of the follower `i` is a sound view. -/
theorem view_gate {Q : GridView m} (hQ : Sight (lower (x i).2 x) col i Q) (h : Gate n (palette col) Q (x i).1) :
    ∃ S, View col x i (x i).2 S ∧ Sound n (palette col) S := by
  obtain ⟨c, hcK, f, hf, hS⟩ := h
  refine ⟨_, ⟨fun q hq => ?_, fun q hq => ?_, fun j => ?_⟩, hS⟩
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
    · exact ⟨i, by rw [sub_self], fun _ h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
      exact ⟨j, rfl, fun hin _ => ite_eq_left (show Inner n (lower (x i).2 x j).1 from hin)⟩
  · by_cases hj : j = i
    · subst hj
      rw [sub_self]
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩, fun _ h => absurd rfl h⟩
    · refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩, fun hin _ => ?_⟩
      exact ite_eq_left (show Inner n (lower (x i).2 x j).1 from hin)

/-- The colour `c` that a view shows for the follower `f`. -/
def Shown (col : Fin n → Fin m) (i f : Fin n) (c : Fin m) : Prop := c ∈ palette col ∧ (f ≠ i → c = col f)

/-- **What a sound view says while the leader is off the middle column**, for odd `n`: the leader is within `1/3` of `(0, Ξ)`;
all followers are on their rows, or it is a service. -/
theorem sound_facts (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {v : ℝ} {S : GridView m}
    (hV : View col x i v S) (hS : Sound n (palette col) S) : Near (x l).1 0 ∧ ∃ Ξ, (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ 1 / 9 ∧
      ((∀ f, Inner n (x f).1 → ∃ c, Shown col i f c ∧ (x f).2 = row Ξ (rk (palette col) c)) ∨
       ((∀ f, Inner n (x f).1 → ∃ c, Shown col i f c ∧ ((x f).2 = Ξ ∨ (x f).2 = row Ξ (rk (palette col) c) ∨
          (row Ξ (rk (palette col) c) < (x f).2 ∧ (x f).2 < Ξ ∧
            x l = sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c)))) ∧
        ∃ f, Inner n (x f).1 ∧ ∃ c, Shown col i f c ∧ ∃ s, 0 < s ∧ s ≤ 1 ∧
          x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c)) s ∧
          ∀ g, Inner n (x g).1 → |(x g).1| < |(x f).1| → g ≠ i → (x g).2 = row Ξ (rk (palette col) (col g)))) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hnear, Ξ, hs⟩ := hS
  obtain ⟨cl, hcl, -⟩ := hV.all l
  have near : Near (x l).1 0 := (hnear 0 hb _ hcl hl.2).1
  have one : ∀ j, Wide (x j).1 0 → j = l := fun j hj => lead_one hn hc ⟨hb, hj⟩ hl
  have back : ∀ q ∈ S, Foll n q.1.1 → ∃ j, Inner n (x j).1 ∧ q.1 = ((x j).1, (x j).2 - v) ∧ Shown col i j q.2 := fun q hq hf => by
    obtain ⟨j, hj, hcj⟩ := hV.back q hq
    have hin : Inner n (x j).1 := (inner_or hn hc j).resolve_right (by
      rintro ⟨b, h⟩
      obtain rfl := (base_odd ho).1 h.1
      refine hf 0 hb ?_
      rw [hj, one j h.2]; exact near)
    exact ⟨j, hin, hj, hV.pal q hq, hcj hin⟩
  -- the ray of the leader
  have ray : Reach n (palette col) S 0 Ξ ((x l).1, (x l).2 - v) → ∃ f, Inner n (x f).1 ∧ ∃ c, Shown col i f c ∧ ∃ s, 0 < s ∧ s ≤ 1 ∧
      x l = onWay 0 (Ξ + v) (sig n (palette col).card 0 (Ξ + v) (x f).1 (rk (palette col) c)) s ∧
      ∀ g, Inner n (x g).1 → |(x g).1| < |(x f).1| → g ≠ i → (x g).2 = row (Ξ + v) (rk (palette col) (col g)) := by
    rintro (h0 | ⟨p, hp, hf, -, ⟨s, s0, s1, e1, e2⟩, hclear⟩)
    · exact absurd (congrArg Prod.fst h0) l0
    obtain ⟨j, hj, hpj, hsh⟩ := back p hp hf
    have hsig : sigOf n (palette col) 0 Ξ p = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) p.2) := by unfold sigOf; rw [hpj]
    rw [hsig] at e1 e2
    refine ⟨j, hj, p.2, hsh, s, lt_of_le_of_ne s0 fun h0 => l0 ?_, s1, ?_, fun g hg hlt hgi => ?_⟩
    · have e1 : (x l).1 - 0 = _ := e1
      rw [← h0, zero_mul, sub_zero] at e1; exact e1
    · have e1 : (x l).1 - 0 = _ := e1
      have e2 : (x l).2 - v - Ξ = _ := e2
      rw [sig_up]
      refine Prod.ext ?_ ?_
      · show (x l).1 = 0 + s * _; linarith
      · show (x l).2 = Ξ + v + s * (_ + v - (Ξ + v)); linarith
    · obtain ⟨c, hcS, hcc⟩ := hV.all g
      have h := hclear _ hcS (foll_of hg) (own_zero _) (by rw [hpj, sub_zero, sub_zero]; exact hlt)
      have h : (x g).2 - v = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
      rw [← hcc hg hgi]
      show _ = Ξ + v - _; linarith
  have disc : Reach n (palette col) S 0 Ξ ((x l).1, (x l).2 - v) → (x l).1 ^ 2 + ((x l).2 - (Ξ + v)) ^ 2 ≤ 1 / 9 := fun h => by
    have h : ((x l).1 - 0) ^ 2 + ((x l).2 - v - Ξ) ^ 2 ≤ 1 / 9 := SevenRow.reach_disc h
    rw [sub_zero] at h
    calc _ = (x l).1 ^ 2 + ((x l).2 - v - Ξ) ^ 2 := by ring
      _ ≤ _ := h
  refine ⟨near, Ξ + v, ?_⟩
  rcases hs with ⟨-, hgood, hr⟩ | ⟨-, hr⟩
  · have hR := hr 0 hb _ hcl hl.2
    refine ⟨disc hR, .inr ⟨fun f hf => ?_, ray hR⟩⟩
    obtain ⟨c, hcS, hcc⟩ := hV.all f
    refine ⟨c, ⟨hV.pal _ hcS, hcc hf⟩, ?_⟩
    rcases hgood _ hcS (foll_of hf) with (h | h) | ⟨b, hb', -, ⟨d1, d2⟩, l', hl', hw', h⟩
    · have h : (x f).2 - v = Ξ := h
      exact .inl (by linarith)
    · have h : (x f).2 - v = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
      exact .inr (.inl (by show _ = Ξ + v - _; linarith))
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      rw [hj] at hw' h
      obtain rfl := one j hw'
      have d1 : Ξ - ((rk (palette col) c : ℕ) + 1 / 2) < (x f).2 - v := d1
      have d2 : (x f).2 - v < Ξ := d2
      refine .inr (.inr ⟨by show Ξ + v - _ < _; linarith, by linarith, ?_⟩)
      have h : ((x j).1, (x j).2 - v) = sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c) := h
      rw [sig_up, ← h]
      exact Prod.ext rfl (by simp)
  · rcases hr 0 hb _ hcl hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact absurd h l0
    · exact absurd (congrArg Prod.fst h) l0
    · exact absurd h l0
    · refine ⟨disc h, .inl fun f hf => ?_⟩
      obtain ⟨c, hcS, hcc⟩ := hV.all f
      have h : (x f).2 - v = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := hall _ hcS (foll_of hf)
      exact ⟨c, ⟨hV.pal _ hcS, hcc hf⟩, by show _ = Ξ + v - _; linarith⟩
    · exact absurd h l0

/-- With a follower not below `Z` and the leader not above `Z + 1`, a sound view has `Ξ ≥ Z`, and it is a service. -/
theorem sound_high (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {v : ℝ} {S : GridView m}
    (hV : View col x i v S) (hS : Sound n (palette col) S) (hg : Inner n (x g).1) (hgZ : Z ≤ (x g).2) (hlZ : (x l).2 ≤ Z + 1) :
    Near (x l).1 0 ∧ ∃ Ξ, Z ≤ Ξ ∧ (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ 1 / 9 ∧
      ((x g).2 = Ξ ∨ (x g).2 < Ξ ∧ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x g).1 k) ∧
      (∀ f, Inner n (x f).1 → ∃ c, Shown col i f c ∧ ((x f).2 = Ξ ∨ (x f).2 = row Ξ (rk (palette col) c) ∨
          (row Ξ (rk (palette col) c) < (x f).2 ∧ (x f).2 < Ξ ∧
            x l = sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c)))) ∧
      ∃ f, Inner n (x f).1 ∧ ∃ c, Shown col i f c ∧ ∃ s, 0 < s ∧ s ≤ 1 ∧
          x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c)) s ∧
          ∀ g, Inner n (x g).1 → |(x g).1| < |(x f).1| → g ≠ i → (x g).2 = row Ξ (rk (palette col) (col g)) := by
  obtain ⟨hN, Ξ, hd, h⟩ := sound_facts ho hn hc hl l0 hV hS
  have hΞ : Ξ ≤ Z + 4 / 3 := by
    by_contra hlt
    nlinarith [sq_nonneg (x l).1]
  have bad : ∀ c, Shown col i g c → (x g).2 ≠ row Ξ (rk (palette col) c) := fun c hs h => by
    have h : (x g).2 = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := h
    have : (1 : ℝ) ≤ (rk (palette col) c : ℕ) := by exact_mod_cast rk_pos hs.1
    linarith
  rcases h with h | ⟨h1, h3⟩
  · obtain ⟨c, hs, h⟩ := h g hg
    exact absurd h (bad c hs)
  · obtain ⟨c, hs, h⟩ := h1 g hg
    rcases h with h | h | ⟨-, h, h'⟩
    · exact ⟨hN, Ξ, by linarith, hd, .inl h, h1, h3⟩
    · exact absurd h (bad c hs)
    · exact ⟨hN, Ξ, by linarith, hd, .inr ⟨h, _, rk_pos hs.1, rk_le _ _, h'⟩, h1, h3⟩

/-- **One follower not below `Z` is enough**: if the leader is not above `Z` and more than `1/3` from `(0, Z)`, nothing is sound. -/
theorem unsound_out (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {v : ℝ} {S : GridView m}
    (hV : View col x i v S) (hg : Inner n (x g).1) (hgZ : Z ≤ (x g).2) (hlZ : (x l).2 ≤ Z)
    (hd : 1 / 9 < (x l).1 ^ 2 + ((x l).2 - Z) ^ 2) : ¬ Sound n (palette col) S := fun hS => by
  obtain ⟨-, Ξ, h1, h3, -⟩ := sound_high ho hn hc hl l0 hV hS hg hgZ (by linarith)
  nlinarith

/-- **A lost follower**: `w` is below its row under every height from `Z` on, and `g` is not below `Z`.  Then nothing is sound. -/
theorem unsound_lost (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) {v : ℝ} {S : GridView m}
    (hV : View col x i v S) (hg : Inner n (x g).1) (hgZ : Z ≤ (x g).2) (hlZ : (x l).2 ≤ Z + 1)
    (hf : Inner n (x f).1) (hfi : f ≠ i) (hlow : (x f).2 < rowOf col Z f) : ¬ Sound n (palette col) S := fun hS => by
  obtain ⟨-, Ξ, h1, -, -, h3, -⟩ := sound_high ho hn hc hl l0 hV hS hg hgZ hlZ
  obtain ⟨c, hs, h⟩ := h3 f hf
  rw [hs.2 hfi] at h
  have hlow : (x f).2 < Z - ((rk (palette col) (col f) : ℕ) + 1 / 2) := hlow
  have k0 : (0 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := Nat.cast_nonneg _
  rcases h with h | h | ⟨h, -⟩
  · linarith
  · have h : (x f).2 = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := h
    linarith
  · have h : Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) < (x f).2 := h
    linarith

/-- A robot that looks at a follower's place stays, or its gate is open. -/
theorem gate_or_stay (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) ∨ Gate n (palette col) Q (x i).1 := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hh⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hh⟩ hH
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨h, -⟩ | ⟨-, hs⟩
    · exact .inr h
    · exact .inl hs
  · exact absurd hi hi'

/-! ## One event in a break -/

/-- **A call**: `i` gets a target on the way to the row of rank `k` under `Ξ`; the leader is exactly at the signal point for it,
all other followers are on `Ξ` or on their rows under `Ξ`. -/
def Call (col : Fin n → Fin m) (x y' : Fin n → ℝ × ℝ) (l i : Fin n) (Ξ : ℝ) (k : ℕ) : Prop :=
  (1 ≤ k ∧ k ≤ (palette col).card) ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k ∧
    (row Ξ k ≤ (x i).2 ∧ row Ξ k ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2) ∧
    ∀ g, g ≠ i → Inner n (x g).1 → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g

/-- The progress of the leader by a *Look* in a break: outwards, or down, or it is low. -/
def Prog (κ : ℕ) (q ρ : ℝ) (a z : ℝ × ℝ) : Prop :=
  (|a.1| + min q (1 / 10) ≤ |z.1| ∧ z.2 = a.2) ∨ a.2 ≤ ρ - 2 * κ - 2 ∨ (z.1 = a.1 ∧ (z.2 ≤ ρ - 2 * κ - 2 ∨ z.2 ≤ a.2 - q))

/-- **The view of the follower `i` lets rule C act**: a homecoming, or a sound view. -/
def Lit (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  (∃ H, HomeX x H) ∨ ∃ S, View col x i (x i).2 S ∧ Sound n (palette col) S

/-- One event in a break: a move (or nothing), a *Look* of the leader without a good view, or a *Look* of a follower. -/
def Next (col : Fin n → Fin m) (q ρ : ℝ) (l : Fin n) (x y x' y' : Fin n → ℝ × ℝ) : Prop :=
  (y' = y ∧ ∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ x' i = partWay (x i) (y i) β ∧ ∀ j, j ≠ i → x' j = x j) ∨
  (x' = x ∧ ∃ i, y i = x i ∧ (∀ j, j ≠ i → y' j = y j) ∧
    ((i = l ∧ Mode (palette col).card x ρ (x l) (y' l) ∧ ρ - 3 * (palette col).card - 13 / 5 ≤ (y' l).2 ∧
        Prog (palette col).card q ρ (x l) (y' l)) ∨
     (Inner n (x i).1 ∧ ((y' i).2 = (x i).2 ∨
        (∃ Ξ k, Call col x y' l i Ξ k) ∧ Lit col x i))))

/-- **The leader breaks beside the middle column** below `ρ`; all followers only fall, not below `ρ - κ - 3/5`. -/
structure Down (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (l : Fin n) : Prop where
  lead : Leads x 0 l
  off : (x l).1 ≠ 0
  low : (x l).2 ≤ ρ
  deep : ρ - 3 * κ - 13 / 5 ≤ (x l).2 ∧ ρ - 3 * κ - 13 / 5 ≤ (y l).2
  mode : Mode κ x ρ (x l) (y l)
  foll : ∀ f, Inner n (x f).1 → ρ - κ - 3 / 5 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ ρ

theorem Down.settled (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Down κ x y ρ l) (hW : ∃ h, WaitX x h) : Settled x y := by
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  refine mode_settled ho (fun l' hl' => by rw [lead_one hn hc hl' h.lead]; exact h.mode) (fun f hf => ?_) hW
  obtain ⟨a, a1, -⟩ := h.foll f hf
  constructor <;> linarith

theorem Down.close (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Down κ x y ρ l) : Close κ x y ρ := fun i => by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have key : ρ - 3 * κ - 3 ≤ (y i).2 ∧ (y i).2 ≤ (x i).2 ∧ (x i).2 ≤ ρ := by
    rcases inner_or hn hc i with hf | ⟨b, hl⟩
    · obtain ⟨a, b, d⟩ := h.foll i hf
      exact ⟨by linarith, b, d⟩
    · obtain rfl := (base_odd ho).1 hl.1
      obtain rfl := lead_one hn hc hl h.lead
      exact ⟨by linarith [h.deep.2], SevenRow.mode_le h.mode, h.low⟩
  obtain ⟨a, b, d⟩ := key
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A follower falls by a move. -/
theorem move_foll (ha : (y f).2 ≤ (x f).2) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β)
    (hne : ∀ j, j ≠ i → x' j = x j) : (x' f).2 ≤ (x f).2 ∧ (y f).2 ≤ (x' f).2 := by
  by_cases hj : f = i
  · subst hj
    rw [hi, part_snd]
    constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 ha)]
  · rw [hne f hj]; exact ⟨le_rfl, ha⟩

/-- A resting follower stays by a move. -/
theorem move_rest (ha : (y f).2 = (x f).2) {β : ℝ} (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    (x' f).2 = (x f).2 := by
  by_cases hj : f = i
  · subst hj; rw [hi, part_snd, ha]; ring
  · rw [hne f hj]

theorem Down.ne (h : Down κ x y ρ l) (hf : Inner n (x f).1) : f ≠ l := fun e' => hf 0 h.lead.1 (e' ▸ h.lead.2)

/-- One event keeps the break, if a call comes from a height `Ξ` not below `ρ - 1/10`. -/
theorem down_next (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Down (palette col).card x y ρ l)
    (hx : Next col q ρ l x y x' y') (hΞ : ∀ i Ξ k, Call col x y' l i Ξ k → Lit col x i → ρ - 1 / 10 ≤ Ξ) :
    Down (palette col).card x' y' ρ l := by
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, ⟨rfl, hM, hd, -⟩ | ⟨hin, hk⟩⟩
  · have fol : ∀ f, Inner n (x f).1 → (x' f).2 ≤ (x f).2 ∧ (y' f).2 ≤ (x' f).2 := fun f hf => move_foll (h.foll f hf).2.1 b0 b1 hi hne
    have mono : ∀ (c : ℝ) f, Inner n (x f).1 → (x f).2 + 1 / 10 < c → Inner n (x' f).1 ∧ (x' f).2 ≤ (x f).2 := fun c f hf _ =>
      ⟨same_inner hn hc hc' hf, (fol f hf).1⟩
    have hF : ∀ f, Inner n (x' f).1 → ρ - (palette col).card - 3 / 5 ≤ (y' f).2 ∧ (y' f).2 ≤ (x' f).2 ∧ (x' f).2 ≤ ρ := fun f hf => by
      have hf0 := same_inner hn hc' hc hf
      obtain ⟨a, a1, a2⟩ := h.foll f hf0
      exact ⟨a, (fol f hf0).2, (fol f hf0).1.trans a2⟩
    by_cases hj : l = i
    · subst hj
      obtain ⟨m1, m2, ⟨m3, m4⟩, -⟩ := mode_step b0 b1 hi h.off h.mode
      exact ⟨same_lead hn hc hc' h.lead, right_ne_zero_of_mul m2.ne', m3.trans h.low, ⟨h.deep.2.trans m4, h.deep.2⟩,
        mode_mono m1 (mono _), hF⟩
    · have e1 := hne l hj
      exact ⟨same_lead hn hc hc' h.lead, by rw [e1]; exact h.off, by rw [e1]; exact h.low, by rw [e1]; exact h.deep,
        by rw [e1]; exact mode_mono h.mode (mono _), hF⟩
  · exact ⟨h.lead, h.off, h.low, ⟨h.deep.1, hd⟩, hM, fun f hf => by rw [hne f (h.ne hf)]; exact h.foll f hf⟩
  · have hil := h.ne hin
    refine ⟨h.lead, h.off, h.low, by rw [hne l hil.symm]; exact h.deep, by rw [hne l hil.symm]; exact h.mode, fun f hf => ?_⟩
    by_cases hj : f = i
    swap
    · rw [hne f hj]; exact h.foll f hf
    subst hj
    obtain ⟨a, a1, a2⟩ := h.foll f hf
    rcases hk with hk | ⟨⟨Ξ, k, hk⟩, hS⟩
    · rw [hk]; exact ⟨a.trans a1, le_rfl, a2⟩
    · have h1 := hΞ f Ξ k hk hS
      obtain ⟨⟨-, k2⟩, -, ⟨-, c2, c3⟩, -⟩ := hk
      have k2 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
      have c2 : Ξ - ((k : ℝ) + 1 / 2) ≤ (y' f).2 := c2
      exact ⟨by linarith, c3, a2⟩

/-- What an event is for the leader. -/
theorem next_lead (hx : Next col q ρ l x y x' y') (hl : Leads x 0 l) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ x' l = partWay (x l) (y l) β ∧ y' l = y l) ∨
      (x' l = x l ∧ y l = x l ∧ Prog (palette col).card q ρ (x l) (y' l)) := by
  have same : x' l = x l → y' l = y l → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ x' l = partWay (x l) (y l) β ∧ y' l = y l := fun h1 h2 =>
    ⟨0, le_rfl, zero_le_one, by rw [h1]; unfold partWay; simp, h2⟩
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, ⟨rfl, -, -, hP⟩ | ⟨hin, -⟩⟩
  · by_cases hj : l = i
    · subst hj; exact .inl ⟨β, b0, b1, hi, rfl⟩
    · exact .inl (same (hne l hj) rfl)
  · exact .inr ⟨rfl, hy, hP⟩
  · exact .inl (same rfl (hne l fun e' => hin 0 hl.1 (e' ▸ hl.2)))

/-! ## Out of reach with one high follower -/

/-- **The leader is out of reach** of the height `Z`, in a break, and one follower has place and target not below `Z`. -/
structure Out (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ Z : ℝ) (l : Fin n) : Prop where
  down : Down κ x y ρ l
  band : Z ≤ ρ
  under : (x l).2 ≤ Z
  far : 1 / 9 < (x l).1 ^ 2 + ((x l).2 - Z) ^ 2
  high : ∃ g, Inner n (x g).1 ∧ Z ≤ (y g).2

theorem Out.not_home (hl : Leads x 0 l) (h : Out κ x y ρ Z l) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨g, hg, a⟩ := h.high
  obtain ⟨⟨c1, -⟩, c2⟩ := h2 0 l hl
  have h0 : 0 < offs 0 (x l).1 := lt_of_le_of_ne c1 fun e => h.down.off (SevenOver.offs_zero e.symm)
  linarith [h1 g hg, h.under, (h.down.foll g hg).2.1]

theorem Out.not_sound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out κ x y ρ Z l) {v : ℝ} {S : GridView m}
    (hV : View col x i v S) : ¬ Sound n (palette col) S := by
  obtain ⟨g, hg, a⟩ := h.high
  exact unsound_out ho hn hc h.down.lead h.down.off hV hg (a.trans (h.down.foll g hg).2.1) h.under h.far

theorem Out.not_lit (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out κ x y ρ Z l) : ¬ Lit col x i := by
  rintro (hH | ⟨S, hV, hS⟩)
  · exact h.not_home h.down.lead hH
  · exact h.not_sound ho hn hc hV hS

/-- Out of reach a *Look* of the leader has no good view. -/
theorem Out.not_views (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out κ x y ρ Z l) : ¬ SevenSideEnds.Views col x l := by
  rintro (⟨H, hH⟩ | ⟨c, hcK, hS⟩)
  · exact h.not_home h.down.lead ⟨_, (homeAt_iff (image_places x)).1 hH⟩
  · exact h.not_sound ho hn hc (view_lead x l hcK) hS

/-- Out of reach a follower stays. -/
theorem Out.stays (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out κ x y ρ Z l) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ}
    {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hi : Inner n (x i).1) : s = ((x i).1, 0) :=
  (gate_or_stay (h.not_home h.down.lead) hW hQ hs hi).resolve_right fun hG => by
    obtain ⟨S, hV, hS⟩ := view_gate hQ hG
    exact h.not_sound ho hn hc hV hS

/-- What an event is for a follower. -/
theorem next_foll (hx : Next col q ρ l x y x' y') (hl : Leads x 0 l) (hf : Inner n (x f).1) (ha : (y f).2 ≤ (x f).2) :
    ((x' f).2 ≤ (x f).2 ∧ ((y f).2 = (x f).2 → (x' f).2 = (x f).2)) ∧ ((y' f).2 = (y f).2 ∨ (y' f).2 = (x f).2 ∨
      y f = x f ∧ (∀ j, j ≠ f → y' j = y j) ∧ x' = x ∧ (∃ Ξ k, Call col x y' l f Ξ k) ∧ Lit col x f) := by
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, ⟨rfl, -⟩ | ⟨hin, hk⟩⟩
  · exact ⟨⟨(move_foll ha b0 b1 hi hne).1, fun h => move_rest h hi hne⟩, .inl rfl⟩
  · exact ⟨⟨le_rfl, fun _ => rfl⟩, .inl (by rw [hne f fun e' => hf 0 hl.1 (e' ▸ hl.2)])⟩
  · refine ⟨⟨le_rfl, fun _ => rfl⟩, ?_⟩
    by_cases hj : f = i
    · subst hj
      rcases hk with hk | hk
      · exact .inr (.inl hk)
      · exact .inr (.inr ⟨hy, hne, rfl, hk⟩)
    · exact .inl (by rw [hne f hj])

/-- What an event is for the place of the leader. -/
theorem next_place (h : Down (palette col).card x y ρ l) (hx : Next col q ρ l x y x' y') :
    0 < (x l).1 * (x' l).1 ∧ (x' l).2 ≤ (x l).2 ∧
      (|(x l).1| ≤ |(x' l).1| ∨ (x' l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 2 * (palette col).card - 2) := by
  rcases next_lead hx h.lead with ⟨β, b0, b1, hi, -⟩ | ⟨e1, -⟩
  · obtain ⟨-, m2, ⟨m3, -⟩, m5⟩ := mode_step b0 b1 hi h.off h.mode
    exact ⟨m2, m3, m5⟩
  · rw [e1]; exact ⟨mul_self_pos.2 h.off, le_rfl, .inl le_rfl⟩

/-- One event keeps the leader out of reach. -/
theorem out_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hZ : ρ - 1 / 10 ≤ Z)
    (h : Out (palette col).card x y ρ Z l) (hx : Next col q ρ l x y x' y') : Out (palette col).card x' y' ρ Z l := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨-, m3, m5⟩ := next_place h.down hx
  refine ⟨down_next hn hc hc' h.down hx fun i Ξ k _ hS => absurd hS (h.not_lit ho hn hc), h.band, m3.trans h.under, ?_, ?_⟩
  · have a := h.far
    have a1 := h.under
    rcases m5 with m5 | ⟨m5, m6⟩
    · have := sq_le_sq.2 m5
      nlinarith
    · rw [m5]; nlinarith [sq_nonneg (x' l).1]
  · obtain ⟨g, hg, a⟩ := h.high
    have a1 := (h.down.foll g hg).2.1
    refine ⟨g, same_inner hn hc hc' hg, ?_⟩
    rcases (next_foll hx h.down.lead hg a1).2 with h1 | h1 | ⟨-, -, -, -, hS⟩
    · rw [h1]; exact a
    · rw [h1]; exact a.trans a1
    · exact absurd hS (h.not_lit ho hn hc)

/-! ## A lost follower -/

/-- **One follower is lost, one is high**: `w` is below its row under every height from `ρ - 1/10` on; the place and the target of
`g` are at most `1/10` below `ρ`. -/
def Lost (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop :=
  ∃ g w, g ≠ w ∧ (Inner n (x g).1 ∧ ρ - 1 / 10 ≤ (y g).2) ∧ Inner n (x w).1 ∧ (x w).2 < rowOf col (ρ - 1 / 10) w

theorem lost_views (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Down (palette col).card x y ρ l) (hL : Lost col x y ρ) :
    ¬ SevenSideEnds.Views col x l := by
  obtain ⟨g, w, -, ⟨hg, a⟩, hw, b⟩ := hL
  have a := a.trans (h.foll g hg).2.1
  rintro (⟨H, hH⟩ | ⟨c, hcK, hS⟩)
  · have hH := ((homeAt_iff (image_places x)).1 hH).1
    have := (SevenLevelEnds.row_low col (ρ - 1 / 10) w).2
    linarith [hH g hg, hH w hw]
  · exact unsound_lost ho hn hc h.lead h.off (view_lead x l hcK) hg a (by linarith [h.low]) hw (h.ne hw) b hS

/-- One event keeps a lost follower lost. -/
theorem lost_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Down (palette col).card x y ρ l)
    (hL : Lost col x y ρ) (hx : Next col q ρ l x y x' y') : Down (palette col).card x' y' ρ l ∧ Lost col x' y' ρ := by
  obtain ⟨g, w, hgw, ⟨hg, a⟩, hw, b⟩ := hL
  have a1 := (h.foll g hg).2.1
  have only : ∀ {i}, Lit col x i → w = i := by
    rintro i (⟨H, hH⟩ | ⟨S, hV, hS⟩)
    · exact absurd (.inl ⟨H, (homeAt_iff (image_places x)).2 (by rwa [add_zero])⟩) (lost_views ho hn hc h ⟨g, w, hgw, ⟨hg, a⟩, hw, b⟩)
    · exact by_contra fun hne => unsound_lost ho hn hc h.lead h.off hV hg (a.trans a1) (by linarith [h.low]) hw hne b hS
  refine ⟨down_next hn hc hc' h hx fun i Ξ k hC hS => ?_, g, w, hgw, ⟨same_inner hn hc hc' hg, ?_⟩, same_inner hn hc hc' hw,
    ((next_foll hx h.lead hw (h.foll w hw).2.1).1.1).trans_lt b⟩
  · obtain rfl := only hS
    rcases hC.2.2.2 g hgw hg with h1 | h1
    · linarith
    · linarith [(SevenLevelEnds.row_low col Ξ g).2]
  · rcases (next_foll hx h.lead hg a1).2 with h1 | h1 | ⟨-, -, -, -, hS⟩
    · rw [h1]; exact a
    · rw [h1]; exact a.trans a1
    · exact absurd (only hS).symm hgw

/-! ## The common height is fixed -/

/-- **All followers rest, two of them at most `1/10` below `ρ`.** -/
def Calm (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop :=
  (∀ f, Inner n (x f).1 → (y f).2 = (x f).2) ∧
    ∃ g g', g ≠ g' ∧ (Inner n (x g).1 ∧ ρ - 1 / 10 ≤ (x g).2) ∧ Inner n (x g').1 ∧ ρ - 1 / 10 ≤ (x g').2

/-- **One follower `a` was called, and the leader is still at the signal point**: all others rest, one of them, `g`, on `Ξ`. -/
def Sent (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (l : Fin n) : Prop :=
  ∃ a g Ξ k, g ≠ a ∧ Inner n (x a).1 ∧ (Inner n (x g).1 ∧ (x g).2 = Ξ) ∧ (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ (1 ≤ k ∧ k ≤ κ) ∧
    x l = sig n κ 0 Ξ (x a).1 k ∧ row Ξ k ≤ (y a).2 ∧ ∀ f, Inner n (x f).1 → f ≠ a → (y f).2 = (x f).2

theorem call_circle (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {a : Fin n} (ha : Inner n (x a).1) {Ξ : ℝ} {k : ℕ} (hk : 1 ≤ k ∧ k ≤ κ)
    (hl : x l = sig n κ 0 Ξ (x a).1 k) : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 = 1 / 9 ∧ (x l).2 < Ξ ∧ Ξ - 1 / 3 ≤ (x l).2 := by
  have := SevenRow.sig_circle ho (onCol_of hn hc ha) (foll_of ha) hk.1 hk.2 Ξ
  rw [← hl] at this
  exact ⟨this.1, this.2.1, by nlinarith [sq_nonneg (x l).1]⟩

/-- The other high follower tells the height of a call. -/
theorem call_height (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Down (palette col).card x y ρ l) {Ξ : ℝ} {k : ℕ}
    (hi : Inner n (x i).1) (hC : Call col x y' l i Ξ k) (hg : Inner n (x g).1) (hgi : g ≠ i) (a : ρ - 1 / 10 ≤ (x g).2) :
    (x g).2 = Ξ := by
  obtain ⟨hk, h1, -, h3⟩ := hC
  have h4 := (call_circle ho hn hc hi hk h1).2.2
  refine (h3 g hgi hg).resolve_right fun h5 => ?_
  have : (1 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := by exact_mod_cast rk_pos (mem_palette col g)
  have h5 : (x g).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h5
  linarith [h.low]

/-- **One event while the common height is fixed**: it stays so, or the leader is out of reach. -/
theorem calm_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Down (palette col).card x y ρ l)
    (hL : Calm x y ρ) (hx : Next col q ρ l x y x' y') :
    Down (palette col).card x' y' ρ l ∧ (Calm x' y' ρ ∨ Sent (palette col).card x' y' ρ l) := by
  obtain ⟨hr, g, g', hgg, ⟨hg, a⟩, hg', a'⟩ := hL
  have other : ∀ i, ∃ j, j ≠ i ∧ Inner n (x j).1 ∧ ρ - 1 / 10 ≤ (x j).2 := fun i => by
    by_cases hj : g = i
    · exact ⟨g', fun h => hgg (hj.trans h.symm), hg', a'⟩
    · exact ⟨g, hj, hg, a⟩
  have hi : ∀ {i Ξ k}, Call col x y' l i Ξ k → ρ - 1 / 10 ≤ Ξ := by
    intro i Ξ k hC
    obtain ⟨j, hj, hin, b⟩ := other i
    rcases hC.2.2.2 j hj hin with h1 | h1
    · linarith
    · linarith [(SevenLevelEnds.row_low col Ξ j).2]
  refine ⟨down_next hn hc hc' h hx fun _ _ _ hC _ => hi hC, ?_⟩
  have px : ∀ f, Inner n (x f).1 → (x' f).2 = (x f).2 := fun f hf => (next_foll hx h.lead hf (hr f hf).le).1.2 (hr f hf)
  by_cases hall : ∀ f, Inner n (x f).1 → (y' f).2 = (x f).2
  · refine .inl ⟨fun f hf => ?_, g, g', hgg, ⟨same_inner hn hc hc' hg, by rw [px g hg]; exact a⟩,
      same_inner hn hc hc' hg', by rw [px g' hg']; exact a'⟩
    have hf := same_inner hn hc' hc hf
    rw [hall f hf, px f hf]
  · right
    push Not at hall
    obtain ⟨f, hf, hne⟩ := hall
    rcases (next_foll hx h.lead hf (hr f hf).le).2 with h1 | h1 | ⟨-, hne', rfl, ⟨Ξ, k, hC⟩, -⟩
    · exact absurd (h1.trans (hr f hf)) hne
    · exact absurd h1 hne
    · obtain ⟨j, hj, hin, b⟩ := other f
      have e1 := call_height ho hn hc h hf hC hin hj b
      exact ⟨f, j, Ξ, k, hj, hf, ⟨hin, e1⟩, ⟨by linarith, e1 ▸ (h.foll j hin).2.2⟩, hC.1, hC.2.1, hC.2.2.1.2.1,
        fun g hg hgf => by rw [hne' g hgf]; exact hr g hg⟩

theorem sent_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Down (palette col).card x y ρ l)
    (hL : Sent (palette col).card x y ρ l) (hx : Next col q ρ l x y x' y') :
    Down (palette col).card x' y' ρ l ∧
      (Sent (palette col).card x' y' ρ l ∨ ∃ Z, ρ - 1 / 10 ≤ Z ∧ Out (palette col).card x' y' ρ Z l) := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨a, g, Ξ, k, hga, ha, ⟨hg, eg⟩, ⟨z1, z2⟩, hk, hs, hy, hr⟩ := hL
  obtain ⟨c1, c2, c3⟩ := call_circle ho hn hc ha hk hs
  -- a new call is the old one
  have same : ∀ {i Ξ' k'}, Inner n (x i).1 → Call col x y' l i Ξ' k' → Ξ = Ξ' ∧ a = i ∧ k = k' := fun {i Ξ' k'} hi hC => by
    obtain ⟨b1, b2, b3⟩ := sig_same ho (onCol_of hn hc ha) (foll_of ha) (onCol_of hn hc hi) (foll_of hi) hk.1 hk.2 hC.1.1 hC.1.2
      (hs.symm.trans hC.2.1)
    exact ⟨b1, same_col hn hc ha hi b2, b3⟩
  have dn : Down (palette col).card x' y' ρ l := by
    refine down_next hn hc hc' h hx fun i Ξ' k' hC _ => ?_
    by_cases hi : g = i
    · -- the resting follower on `Ξ` cannot be called from another height
      subst hi
      rw [← (same hg hC).1]; exact z1
    · rcases hC.2.2.2 g hi hg with h1 | h1
      · linarith
      · linarith [(SevenLevelEnds.row_low col Ξ' g).2]
  refine ⟨dn, ?_⟩
  have fl := fun f hf => next_foll hx h.lead (f := f) hf (h.foll f hf).2.1
  have rest : ∀ f, Inner n (x f).1 → f ≠ a → (x' f).2 = (x f).2 ∧ (y' f).2 = (x f).2 := fun f hf hfa => by
    refine ⟨(fl f hf).1.2 (hr f hf hfa), ?_⟩
    rcases (fl f hf).2 with h1 | h1 | ⟨-, -, -, ⟨Ξ', k', hC⟩, -⟩
    · exact h1.trans (hr f hf hfa)
    · exact h1
    · exact absurd (same hf hC).2.1.symm hfa
  have p1 : (x' g).2 = Ξ := (rest g hg hga).1.trans eg
  have p2 : (y' g).2 = Ξ := (rest g hg hga).2.trans eg
  obtain ⟨m2, m3, m5⟩ := next_place h hx
  have m5 : |(x l).1| ≤ |(x' l).1| := m5.resolve_right fun m => by linarith [m.2]
  by_cases hst : x' l = x l
  · left
    refine ⟨a, g, Ξ, k, hga, same_inner hn hc hc' ha, ⟨same_inner hn hc hc' hg, p1⟩, ⟨z1, z2⟩, hk, ?_, ?_, fun f hf hfa => ?_⟩
    · rw [hst, same_x hn hc hc' ha]; exact hs
    · rcases (fl a ha).2 with h1 | h1 | ⟨-, -, -, ⟨Ξ', k', hC⟩, -⟩
      · rw [h1]; exact hy
      · rw [h1]; exact hy.trans (h.foll a ha).2.1
      · obtain ⟨rfl, -, rfl⟩ := same ha hC
        exact hC.2.2.1.2.1
    · have hf := same_inner hn hc' hc hf
      rw [(rest f hf hfa).1, (rest f hf hfa).2]
  · refine .inr ⟨Ξ, z1, dn, z2, by linarith, ?_, g, same_inner hn hc hc' hg, p2.ge⟩
    by_contra hle
    have s1 := sq_le_sq.2 m5
    have s2 : ((x l).2 - Ξ) ^ 2 ≤ ((x' l).2 - Ξ) ^ 2 := by nlinarith
    have s3 : (x' l).1 ^ 2 = (x l).1 ^ 2 := by linarith
    have s4 : ((x' l).2 - Ξ) ^ 2 = ((x l).2 - Ξ) ^ 2 := by linarith
    refine hst (Prod.ext ?_ ?_)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 s3 with e1 | e1
      · exact e1
      · rw [e1] at m2; nlinarith [mul_self_nonneg (x l).1]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 s4 with e1 | e1 <;> linarith

/-- **A sound view of the leader without a wrong target is a service in order.**  A follower rests, or it was called by the signal
at which the leader is. -/
theorem order_sound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hcy : Cells y e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0) (hN : Near (x l).1 0) {Ξ : ℝ}
    (hgood : ∀ f, Inner n (x f).1 → ∃ c, Shown col l f c ∧ ((x f).2 = Ξ ∨ (x f).2 = row Ξ (rk (palette col) c) ∨
      (row Ξ (rk (palette col) c) < (x f).2 ∧ (x f).2 < Ξ ∧ x l = sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c))))
    (hray : ∃ f, Inner n (x f).1 ∧ ∃ c, Shown col l f c ∧ ∃ s, 0 < s ∧ s ≤ 1 ∧
      x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) c)) s ∧
      ∀ g, Inner n (x g).1 → |(x g).1| < |(x f).1| → g ≠ l → (x g).2 = row Ξ (rk (palette col) (col g)))
    (hyl : y l = x l) (hy : ∀ f, Inner n (x f).1 → (y f).2 = (x f).2 ∨ ∃ k, (1 ≤ k ∧ k ≤ (palette col).card) ∧
      x l = sig n (palette col).card 0 Ξ (x f).1 k ∧ row Ξ k ≤ (y f).2 ∧ (y f).2 ≤ (x f).2) : InOrder col x y Ξ := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hT := team_near hn ho hc h2 htw hl hN
  have nl : ∀ {f}, Inner n (x f).1 → f ≠ l := fun hf e' => hf 0 hb (e' ▸ hl.2)
  have inn : ∀ f, Foll n (x f).1 → Inner n (x f).1 := fun f hf => (inner_or hn hc f).resolve_right (by
    rintro ⟨b, hl'⟩
    obtain rfl := (base_odd ho).1 hl'.1
    exact hf 0 hb (by rw [lead_one hn hc hl' hl]; exact hN))
  have one : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one hn hc hl' hl⟩
  obtain ⟨a, ha, c, ⟨-, hca⟩, s, s0, s1, hray, hclear⟩ := hray
  rw [hca (nl ha)] at hray
  have hray : x l = onWay 0 Ξ (signalFor col x 0 Ξ a) s := hray
  have rkm : ∀ f, 1 ≤ rk (palette col) (col f) ∧ rk (palette col) (col f) ≤ (palette col).card := fun f =>
    ⟨rk_pos (mem_palette col f), rk_le _ _⟩
  refine ⟨.inl ⟨⟨?_, fun f hf => ?_, fun b l' hl' => ?_⟩, fun b l' hl' => ?_⟩, fun b l' hl' _ h0 => ?_⟩
  · obtain ⟨f, f', hf, hf', hcc⟩ := SevenCalledEnds.two_foll h2 htw l
    exact ⟨f, f', foll_of ((SevenCalledEnds.inner_ne ho hn hc hl).2 hf), foll_of ((SevenCalledEnds.inner_ne ho hn hc hl).2 hf'), hcc⟩
  · have hfi := inn f hf
    have y1 : (y f).1 = (x f).1 := same_x hn hc hcy hfi
    obtain ⟨c, ⟨-, hcc⟩, hg⟩ := hgood f hfi
    rw [hcc (nl hfi)] at hg
    refine ⟨y1, ?_⟩
    rcases hy f hfi with e1 | ⟨k, hk, e1, e2, e3⟩
    · rcases hg with h1 | h1 | ⟨h1, h3, h4⟩
      · exact .inl ⟨Prod.ext y1 e1, .inl h1⟩
      · exact .inl ⟨Prod.ext y1 e1, .inr h1⟩
      · exact .inr ⟨by rw [e1]; exact h1.le, e1.le, h3.le, 0, l, hl, own_zero _, h4, hyl⟩
    · -- the leader is at a signal point for `f`, so it is on the ray to `f`, with the right rank
      have c1 := (call_circle ho hn hc hfi hk e1).1
      have c3 := ray_sq ho (onCol_of hn hc ha) (foll_of ha) (rkm a).1 (rkm a).2 Ξ s
      rw [show onWay 0 Ξ (sig n (palette col).card 0 Ξ (x a).1 (rk (palette col) (col a))) s = x l from hray.symm, c1] at c3
      have hs := one_of_sq s0 c3.symm
      rw [hs, onWay_one] at hray
      obtain ⟨-, b2, b3⟩ := sig_same ho (onCol_of hn hc hfi) hf (onCol_of hn hc ha) (foll_of ha) hk.1 hk.2 (rkm a).1 (rkm a).2
        (e1.symm.trans hray)
      obtain rfl := same_col hn hc hfi ha b2
      refine .inr ⟨by rw [b3] at e2; exact e2, e3, ?_, 0, l, hl, own_zero _, hray, hyl⟩
      rcases hg with h1 | h1 | ⟨-, h3, -⟩
      · exact h1.le
      · rw [h1]; exact Six.Service.row_card_le _ _
      · exact h3.le
  · obtain ⟨rfl, rfl⟩ := one hl'
    exact ⟨a, foll_of ha, own_zero _, s, s, s0.le, s1, s0.le, s1, hray, by rw [hyl]; exact hray,
      fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have key : OrdAt col x 0 Ξ (x l') := by
      rw [hray]
      refine ordAt_ray hT hb (foll_of ha) (own_zero _) s0.le s1 fun _ f hf _ hlt => ?_
      rw [sub_zero, sub_zero] at hlt
      exact hclear f (inn f hf) hlt (nl (inn f hf))
    exact ⟨key, by rw [hyl]; exact key⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    exact absurd h0 l0

/-- **A good *Look* while the common height is fixed ends the start**: a service in order, or a homecoming that nothing spoils. -/
theorem fixed_good (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hcy : Cells y e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : Down (palette col).card x y ρ l)
    (hL : Calm x y ρ ∨ Sent (palette col).card x y ρ l) (hyl : y l = x l) (hV : SevenSideEnds.Views col x l) :
    (Near (x l).1 0 ∧ ∃ Ξ, InOrder col x y Ξ) ∨ Homing x y := by
  rcases hV with ⟨H, hH⟩ | ⟨c, hcK, hS⟩
  · right
    have hH' := (homeAt_iff (image_places x)).1 hH
    rw [add_zero] at hH'
    refine ⟨H, hH, fun f hf => ?_, fun b l' hl' => ?_⟩
    · rcases hL with ⟨hr, -⟩ | ⟨a, g, Ξ, k, -, ha, ⟨hg, eg⟩, -, hk, hs, -⟩
      · rw [hr f hf]; exact hH'.1 f hf
      · exfalso
        obtain ⟨⟨a1, -⟩, a3⟩ := hH'.2.1 0 l h.lead
        linarith [(call_circle ho hn hc ha hk hs).2.1, hH'.1 g hg]
    · obtain rfl := (base_odd ho).1 hl'.1
      obtain rfl := lead_one hn hc hl' h.lead
      obtain ⟨⟨a1, -⟩, a3⟩ := hH'.2.1 0 l' hl'
      rw [hyl]; exact ⟨⟨a1, le_rfl⟩, a3⟩
  · left
    have hVw := view_lead (col := col) x l hcK
    rcases hL with ⟨hr, g, -, -, ⟨hg, a⟩, -⟩ | ⟨a, g, Ξ, k, hga, ha, ⟨hg, eg⟩, ⟨z1, -⟩, hk, hs, hy, hr⟩
    · obtain ⟨hN, Ξ, -, -, -, h3, h4⟩ := sound_high ho hn hc h.lead h.off hVw hS hg a (by linarith [h.low])
      exact ⟨hN, Ξ, order_sound ho hn hc hcy h2 htw h.lead h.off hN h3 h4 hyl fun f hf => .inl (hr f hf)⟩
    · obtain ⟨hN, Ξ', -, -, h5, h3, h4⟩ := sound_high ho hn hc h.lead h.off hVw hS hg (z1.trans eg.ge) (by linarith [h.low])
      have hΞ : Ξ = Ξ' := by
        rcases h5 with h5 | ⟨h5, k', k1, k2, h6⟩
        · exact eg.symm.trans h5
        · exact (sig_same ho (onCol_of hn hc ha) (foll_of ha) (onCol_of hn hc hg) (foll_of hg) hk.1 hk.2 k1 k2 (hs.symm.trans h6)).1
      subst hΞ
      refine ⟨hN, Ξ, order_sound ho hn hc hcy h2 htw h.lead h.off hN h3 h4 hyl fun f hf => ?_⟩
      by_cases hfa : f = a
      · subst hfa; exact .inr ⟨k, hk, hs, hy, (h.foll f hf).2.1⟩
      · exact .inl (hr f hf hfa)

/-- **The new target of the leader without a good view.** -/
theorem lead_look (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Down (palette col).card x y ρ l)
    (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 s) (hT : SevenOver.Toward q (x l) (y' l) s) (hno : ¬ SevenSideEnds.Views col x l) :
    Mode (palette col).card x ρ (x l) (y' l) ∧ ρ - 3 * (palette col).card - 13 / 5 ≤ (y' l).2 ∧
      Prog (palette col).card q ρ (x l) (y' l) := by
  have hB := leader_breaks ho hW hQ hs h.lead (fun h => hno (.inl h)) fun h => hno (.inr h)
  obtain ⟨W, ⟨f, hf, e1⟩, -, hd⟩ := break_dest ho hn hc h.off hW hQ hB h.lead
  obtain ⟨f1, f2, f3⟩ := h.foll f hf
  obtain ⟨m1, m2, m3⟩ := mode_look hq ⟨f, hf, e1⟩ (e1 ▸ f3) hT hd
  exact ⟨m1, m2 _ h.deep.1 (by linarith), m3⟩

/-- **The new target of a follower**: it stays, or it was called. -/
theorem foll_look (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (l0 : (x l).1 ≠ 0)
    (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {Q : GridView m} {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : SevenOver.Toward q (x i) (y' i) s) (hi : Inner n (x i).1) :
    (y' i).2 = (x i).2 ∨ (∃ Ξ k, Call col x y' l i Ξ k) ∧ Lit col x i := by
  have stay : s = ((x i).1, 0) → (y' i).2 = (x i).2 := fun e' => by
    rw [e'] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact le_antisymm c3 c2
  have lit : s = ((x i).1, 0) ∨ Lit col x i := by
    by_cases hH : ∃ H, HomeX x H
    · exact .inr (.inl hH)
    · exact (gate_or_stay hH hW hQ hs hi).imp id fun hG => .inr (view_gate hQ hG)
  rcases lit with h | hG
  · exact .inl (stay h)
  rcases off_follower ho hn hc (fun l' hl' => by rw [lead_one hn hc hl' hl]; exact l0) hW hQ hs hi with h | ⟨Ξ, k, k1, k2, rfl, k3, k4, k5⟩
  · exact .inl (stay h)
  · obtain ⟨-, c2, c3, -⟩ := hT.vert hq k3
    exact .inr ⟨⟨Ξ, k, ⟨k1, k2⟩, k4 l hl, ⟨k3, c2, c3⟩, k5⟩, hG⟩

end units

/-- Out of reach the leader and its target are below `ρ` by `1/3`, less the distance from the middle. -/
theorem Out.room {n κ : ℕ} {x y : Fin n → ℝ × ℝ} {ρ Z : ℝ} {l : Fin n} (h : Out κ x y ρ Z l) :
    (x l).2 - |(x l).1| ≤ ρ - 1 / 3 ∧ (y l).2 - |(y l).1| ≤ ρ - 1 / 3 := by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have a0 := abs_nonneg (x l).1
  have a := h.far
  rw [← sq_abs (x l).1] at a
  have a1 := h.under
  have a2 := h.band
  have key : (x l).2 - |(x l).1| ≤ ρ - 1 / 3 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_nonneg a0 (sub_nonneg.2 a1)]
  refine ⟨key, ?_⟩
  rcases h.down.mode with ⟨b, -, b1⟩ | ⟨b, -, b1, -⟩ | ⟨b, b1, -⟩
  · rw [b]; linarith
  · linarith
  · linarith [abs_nonneg (y l).1]

/-! ## Runs -/

section runs

open SevenOver (Looking unit_event robot_event completes_aims epochs_falls part_le_max)
open SevenRow (toward_side)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z : ℝ}

/-- **One event of a run in a break**, if the break is not complete and the leader has no good *Look*; and the progress of the
leader when it looks, or gets a new target. -/
theorem run_next (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {l : Fin w.1.n}
    (h : Down (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ l) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (hno : ¬ SevenRowRest.Good r α c t l) :
    Next w.1.col (δ / α) ρ l (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ∧
      ((r.Looks t l ∨ Looking r α c t l ∧ aimsAt r α c (t + 1) l ≠ aimsAt r α c t l) →
        Prog (palette w.1.col).card (δ / α) ρ (placesAt r α c t l) (aimsAt r α c (t + 1) l)) := by
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨⟨e, hc, -⟩, hev, hlk⟩ := unit_event hδ hr hn h2 hFr
  have lead : Looking r α c t l → (r.Looks t l ∨ aimsAt r α c (t + 1) l ≠ aimsAt r α c t l) →
      Mode (palette w.1.col).card (placesAt r α c t) ρ (placesAt r α c t l) (aimsAt r α c (t + 1) l) ∧
        ρ - 3 * (palette w.1.col).card - 13 / 5 ≤ (aimsAt r α c (t + 1) l).2 ∧
        Prog (palette w.1.col).card (δ / α) ρ (placesAt r α c t l) (aimsAt r α c (t + 1) l) := by
    rintro ⟨-, -, -, Q, σ, s, hQ, hs, hT⟩ hnew
    refine lead_look hq ho hn hc h hW hQ hs hT fun hV => hno ⟨hnew.imp id fun h h' => h (by unfold aimsAt shape; rw [h']), hV⟩
  refine ⟨?_, fun hk => ?_⟩
  · rcases hev with ⟨h1, h3⟩ | ⟨i, β, b0, b1, hi, hne, h3⟩ | ⟨i, hk⟩
    · exact .inl ⟨h3, l, 0, le_rfl, zero_le_one, by rw [h1]; unfold partWay; simp, fun j _ => by rw [h1]⟩
    · exact .inl ⟨h3, i, β, b0, b1, hi, hne⟩
    · rcases inner_or hn hc i with hin | ⟨b, hl⟩
      · obtain ⟨h1, h3, hne, Q, σ, s, hQ, hs, hT⟩ := id hk
        exact .inr ⟨h1, i, h3, hne, .inr ⟨hin, foll_look hq ho hn hc h.lead h.off hW hQ hs hT hin⟩⟩
      · obtain rfl := (base_odd ho).1 hl.1
        obtain rfl := lead_one hn hc hl h.lead
        by_cases hnew : aimsAt r α c (t + 1) i = aimsAt r α c t i
        · refine .inl ⟨funext fun g => ?_, i, 0, le_rfl, zero_le_one, by rw [hk.1]; unfold partWay; simp, fun j _ => by rw [hk.1]⟩
          by_cases hg : g = i
          · rw [hg]; exact hnew
          · exact hk.2.2.1 g hg
        · obtain ⟨a, b, d⟩ := lead hk (.inr hnew)
          exact .inr ⟨hk.1, i, hk.2.1, hk.2.2.1, .inl ⟨rfl, a, b, d⟩⟩
  · rcases hk with hk | ⟨hk, hnew⟩
    · exact (lead (hlk l hk) (.inl hk)).2.2
    · exact (lead hk (.inr hnew)).2.2

/-- **From a leader out of reach to a settled break**, for odd `n`, in `2 N + 1` epochs.  The count is that of
`SevenColumnEnds.gone_ends`; there the leader is `1/3` off the middle column, here `1/3` from `(0, Z)`. -/
theorem out_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {l : Fin w.1.n} {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) (hZ : ρ - 1 / 10 ≤ Z)
    (h : Out (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ Z l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Settled (placesAt r α c t) (aimsAt r α c t) ∧
      Out (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ Z l := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  have key : ∀ t, s ≤ t → t ≤ T → Out κ (placesAt r α c t) (aimsAt r α c t) ρ Z l ∧ ¬ ∃ h, WaitX (placesAt r α c t) h := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => ⟨h, fun hW => hno s le_rfl hT (h.down.settled ho hn (hc s le_rfl) hW) h⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨a, a'⟩ := ih (by omega)
      have b := out_next ho hn (hc t ht) (hc (t + 1) (by omega)) hZ a (run_next hδ hr ho hn h2 (fr t ht) a.down a'
        fun hG => a.not_views ho hn (hc t ht) hG.2).1
      exact ⟨b, fun hW => hno (t + 1) (by omega) hT (b.down.settled ho hn (hc (t + 1) (by omega)) hW) b⟩
  obtain ⟨B, hA, hB⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have sA := epochs_le h1A
  have AB := epochs_le hAB
  have BT := epochs_le hB
  -- the leader
  have hl := h.down.lead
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
      rw [a.stays ho hn (hc t ht) a' hQ hs hf] at hTo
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
  have hWρ : ρ - κ - 3 / 5 ≤ W := by
    have a := (key A sA (by omega)).1.down.foll g hg
    exact a.1.trans a.2.1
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
    obtain ⟨V, ⟨f, hf, e1⟩, hV, hd⟩ := break_dest ho hn (hc t hst) a.down.off a' hQ
        (leader_breaks ho a' hQ hs (hl₀ t hst) (fun h => a.not_views (col := w.1.col) ho hn (hc t hst) (.inl h))
          fun h => a.not_views ho hn (hc t hst) (.inr h)) (hl₀ t hst)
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
    have hM := (key t ht htT).1.down.mode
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
      obtain ⟨a, a4⟩ := (key A sA (by omega)).1.room
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith
      · linarith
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
    have hM := a.down.mode
    rcases hM with ⟨-, d, -⟩ | ⟨d, -, -, f, hf, d1⟩ | ⟨d, -⟩
    · exact absurd (by linarith) d
    · linarith [hWT f hf]
    · linarith
  refine a' ⟨(placesAt r α c T l).2, fun b l' hl' => ?_, fun f hf => by linarith [hWT f hf]⟩
  obtain rfl := (base_odd ho).1 hl'.1
  rw [lead_one hn (hc T sT) hl' (hl₀ T sT), SevenRow.offs_mid]
  exact ⟨by linarith, rfl⟩

/-- **The height is fixed, or a follower is lost**: the leader breaks beside the middle column, and (`Lost`) one follower is below
its row, one is high, or (`Calm`) all followers rest, two of them high, or (`Sent`) one was called and the leader has not moved. -/
def Fixed (κ : ℕ) (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (l : Fin n) : Prop :=
  Down κ x y ρ l ∧ (Lost col x y ρ ∨ Calm x y ρ ∨ Sent κ x y ρ l)

theorem Fixed.out {κ : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {l : Fin n} (h : Fixed κ col x y ρ l)
    (h1 : (x l).2 ≤ ρ - 1 / 10) (h2 : 1 / 9 < (x l).1 ^ 2 + ((x l).2 - (ρ - 1 / 10)) ^ 2) : Out κ x y ρ (ρ - 1 / 10) l := by
  refine ⟨h.1, by linarith, h1, h2, ?_⟩
  rcases h.2 with ⟨g, -, -, hg, -⟩ | ⟨hr, g, -, -, ⟨hg, a⟩, -⟩ | ⟨a, g, Ξ, k, hga, -, ⟨hg, eg⟩, ⟨z1, -⟩, -, -, -, hr⟩
  · exact ⟨g, hg⟩
  · exact ⟨g, hg, by rw [hr g hg]; exact a⟩
  · exact ⟨g, hg, by rw [hr g hg hga, eg]; exact z1⟩

/-- A good *Look* of the leader while the height is fixed: the start is over. -/
theorem done_of_look (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {l : Fin w.1.n}
    (h : Fixed (palette w.1.col).card w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l) (hG : SevenRowRest.Good r α c t l) :
    SevenSideEnds.Done r α c ρ t := by
  have hy : aimsAt r α c t l = placesAt r α c t l := by
    rcases hG.1 with hk | hk
    · exact ((unit_event hδ hr hn h2 hFr).2.2 l hk).2.1
    · have hx : Function.Injective (r.posAt t) := fun a b e => hFr.inj hn (congrArg (fun q : P => q 0) e)
      rcases (run_event hr hx).1 with ⟨-, hg⟩ | ⟨i, z, -, -, hg⟩ | ⟨i, hk'⟩
      · exact absurd (by rw [hg]) hk
      · exact absurd (by rw [hg]) hk
      · by_cases hi : l = i
        · subst hi; exact (SevenCalledEnds.eye_of hδ hn h2 hFr hk').2.1
        · obtain ⟨z, σ, D, β, O, -, -, hg, -⟩ := hk'
          exact absurd (by rw [hg, Function.update_of_ne hi]) hk
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have hcy : Cells (aimsAt r α c t) e := fun j => (he j).2
  refine ⟨?_, h.1.close ho hn hc⟩
  rcases h.2 with hL | hL
  · exact absurd hG.2 (lost_views ho hn hc h.1 hL)
  rcases fixed_good ho hn hc hcy h2 w.2.2.2 h.1 hL hy hG.2 with ⟨hN, Ξ, hI⟩ | hH
  · refine .inl ((Six.Service.clean_iff hn h2 w.2.2.2).2 ⟨hFr, fun b l' hl' => ?_, Ξ, hI⟩)
    have hl' : Leads (placesAt r α c t) b l' := hl'
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := lead_one hn hc hl' h.1.lead
    exact hN
  · exact .inr (.inr hH)

/-- **While the height is fixed the leader comes out of reach**, for odd `n`, in `N + 1` epochs, or the start is over before.
The count is that of `SevenRowRest.beside_ends`. -/
theorem fixed_out (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {l : Fin w.1.n} {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (h : Fixed (palette w.1.col).card w.1.col (placesAt r α c s) (aimsAt r α c s) ρ l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ (SevenSideEnds.Done r α c ρ t ∨
      ∃ Z, ρ - 1 / 10 ≤ Z ∧ Out (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ Z l) := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hcon
  have hdone : ∀ t, s ≤ t → t ≤ T → ¬ SevenSideEnds.Done r α c ρ t := fun t a b h => hcon ⟨t, a, b, .inl h⟩
  have hout : ∀ t, s ≤ t → t ≤ T → ∀ Z, ρ - 1 / 10 ≤ Z → ¬ Out κ (placesAt r α c t) (aimsAt r α c t) ρ Z l :=
    fun t a b Z hZ h => hcon ⟨t, a, b, .inr ⟨Z, hZ, h⟩⟩
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) h.1.lead
  have nxt := fun t (ht : s ≤ t) (htT : t < T)
      (hF : Fixed κ w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l) =>
    run_next hδ hr ho hn h2 (fr t ht) hF.1
      (fun hW => hdone t ht htT.le ⟨.inr (.inl (hF.1.settled ho hn (hc t ht) hW)), hF.1.close ho hn (hc t ht)⟩)
      fun hG => hdone t ht htT.le (done_of_look hδ hr ho hn h2 (fr t ht) hF hG)
  have key : ∀ t, s ≤ t → t ≤ T → Fixed κ w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro htT
      have hF := ih (by omega)
      have hx := (nxt t ht (by omega) hF).1
      have c1 := hc t ht
      have c2 := hc (t + 1) (by omega)
      rcases hF with ⟨hD, hL | hL | hL⟩
      · obtain ⟨a, b⟩ := lost_next ho hn c1 c2 hD hL hx
        exact ⟨a, .inl b⟩
      · obtain ⟨a, b⟩ := calm_next ho hn c1 c2 hD hL hx
        exact ⟨a, .inr b⟩
      · obtain ⟨a, b | ⟨Z, hZ, b⟩⟩ := sent_next ho hn c1 c2 hD hL hx
        · exact ⟨a, .inr (.inr b)⟩
        · exact absurd b (hout (t + 1) (by omega) htT Z hZ)
  have nx := fun t (ht : s ≤ t) (htT : t < T) => nxt t ht htT (key t ht htT.le)
  have size : ∀ t, s ≤ t → t ≤ T → ρ - 13 / 30 ≤ (placesAt r α c t l).2 ∧
      ¬ ((placesAt r α c t l).2 ≤ ρ - 1 / 10 ∧ 1 / 9 < (placesAt r α c t l).1 ^ 2 +
        ((placesAt r α c t l).2 - (ρ - 1 / 10)) ^ 2) := fun t ht htT => by
    have hnot : ¬ ((placesAt r α c t l).2 ≤ ρ - 1 / 10 ∧ 1 / 9 < (placesAt r α c t l).1 ^ 2 +
        ((placesAt r α c t l).2 - (ρ - 1 / 10)) ^ 2) := fun hd =>
      hout t ht htT _ le_rfl ((key t ht htT).out hd.1 hd.2)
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
          rcases (key t ht h3.le).1.mode with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, a, -⟩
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
        have hP := (nx t ht h3).2 (.inr ⟨hk, hnew⟩)
        show (aimsAt r α c (t + 1) l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (aimsAt r α c t l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c t l).1|)
        rw [hk.2.1]
        have z1 := (size t ht h3.le).1
        rcases hP with ⟨a, a'⟩ | a | ⟨a, a' | a'⟩
        · linarith
        · linarith
        · rw [a]; linarith
        · rw [a]; linarith)
    (fun t h1 h3 => ⟨fun hk => by
      have ht : s ≤ t := by omega
      have z1 := (size t ht h3.le).1
      show (aimsAt r α c (t + 1) l).2 - (ρ - 13 / 30) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
        max 0 ((placesAt r α c t l).2 - (ρ - 13 / 30) + (1 / 2 - |(placesAt r α c t l).1|) - _)
      rcases (nx t ht h3).2 (.inl hk) with ⟨a, a'⟩ | a | ⟨a, a' | a'⟩
      · exact le_max_of_le_right (by linarith)
      · linarith
      · exact le_max_of_le_left (by linarith [abs_nonneg (aimsAt r α c (t + 1) l).1])
      · rw [a]; exact le_max_of_le_right (by linarith),
      fun hk => by simp only [completes_aims hk]⟩)
  have z3 := (key A sA AT).1.low
  have z4 := SevenRow.mode_le (key A sA AT).1.mode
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


/-- **Once the height is fixed, or a follower is lost, the start ends** near the row `ρ`, in `92` times `epochs` epochs. -/
theorem done_of_fixed (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {l : Fin w.1.n} {s T : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (h : Fixed (palette w.1.col).card w.1.col (placesAt r α c s) (aimsAt r α c s) ρ l)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (92 * epochs δ w.1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u := by
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 hn hsp
  obtain ⟨B, hB, hBT⟩ := epochs_add (1 + 30 * epochs δ w.1) (epochs_fewer hT
    (a' := (1 + 30 * epochs δ w.1) + (1 + 30 * epochs δ w.1 + 30 * epochs δ w.1)) (by omega))
  have BT := epochs_le hBT
  obtain ⟨t, st, tB, h3 | ⟨Z, hZ, h3⟩⟩ := fixed_out hδ hr ho hn h2 hFr h hN hB
  · exact ⟨t, st, by omega, h3⟩
  · obtain ⟨u, tu, uT, a, b⟩ := out_ends hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hZ h3 hN
      (epochs_earlier tB hBT)
    obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
    exact ⟨u, by omega, uT, .inr (.inl a), b.down.close ho hn (hc u (by omega))⟩

end runs

/-! ## What is left for odd `n` -/

/-- **What is left for odd `n`**, STATED ONLY: `SevenColumnEnds.ColumnEnds` with one more outcome, `Fixed`. -/
def ColumnFixed : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → SevenRowRest.Dropped r α c ρ s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ t, s ≤ t → SevenColumnEnds.Rest r α c ρ t → ∀ T, r.EpochsBetween (C * epochs δ w.1) t T →
    ∃ u, t ≤ u ∧ u ≤ T ∧ (SevenSideEnds.Done r α c ρ u ∨
      SevenColumnEnds.Gone (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ ∨
      ∃ l, Fixed (palette w.1.col).card w.1.col (placesAt r α c u) (aimsAt r α c u) ρ l)

/-- **`ColumnEnds` asks for the start only until the height is fixed or a follower is lost.** -/
theorem columnEnds_iff : SevenColumnEnds.ColumnEnds ↔ ColumnFixed := by
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C, fun δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp t st hR T hT => ?_⟩
    obtain ⟨u, tu, uT, hu⟩ := h δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp t st hR T hT
    exact ⟨u, tu, uT, hu.imp id .inl⟩
  · rintro ⟨C, h⟩
    refine ⟨C + 92, fun δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp t st hR T hT => ?_⟩
    rw [Nat.add_mul] at hT
    obtain ⟨B, hB, hBT⟩ := epochs_add _ hT
    have BT := epochs_le hBT
    obtain ⟨u, tu, uB, hu | hu | ⟨l, hu⟩⟩ := h δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp t st hR B hB
    · exact ⟨u, tu, by omega, .inl hu⟩
    · exact ⟨u, tu, by omega, .inr hu⟩
    · obtain ⟨v, uv, vT, hv⟩ := done_of_fixed hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr u (by omega)) hu hsp
        (epochs_earlier uB hBT)
      exact ⟨v, by omega, vT, .inl hv⟩

/-- **`CalledEnds` from the one statement `ColumnFixed`.** -/
theorem calledEnds_of_fixed (h : ColumnFixed) : SevenRowRest.CalledEnds :=
  SevenColumnEnds.calledEnds_of_column (columnEnds_iff.2 h)

/-- **`RowOver` for all odd `n` from the one statement `ColumnFixed`.** -/
theorem rowOver_odd_of_fixed (h : ColumnFixed) : SevenRowRest.RowOverFor Odd :=
  SevenColumnEnds.rowOver_odd_of_column (columnEnds_iff.2 h)

end SevenColumnFixed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
