module

public import MobilityMatters.Survey.Separation.Async.SevenRowRest

@[expose] public section

/-!
# Seventh revision for `separation/async`: `CalledEnds` for a leader on the middle column, odd `n`

Hub task 7182.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenRowRest.CalledEnds` is neither proved nor refuted here.**  It is reduced to two narrower statements, `LevelEnds` and
`SideEnds`.  Everything is for odd `n`.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188: leader on the middle column, followers within `1/10` of each other: a good view has all robots on one height | `SevenCalledEnds.sees_level` | PROVED |
| ours: in such a state a *Look* of a follower leaves it in place, or it is alone in its colour among the followers and goes to the height of another follower | `SevenCalledEnds.column_follower` | PROVED |
| ours: the break of the leader on the middle column | `SevenCalledEnds.column_leader` | PROVED |
| ours: after two epochs the followers rest, or have a target between the places of two followers | `SevenCalledEnds.settles` | PROVED, while the leader leads the middle column and `Next` holds at every step (both discharged in `column_ends`) |
| ours: from the middle column in `N + 4` epochs: a far leader, or the start is over, or `Halted` before two epochs are over | `SevenCalledEnds.column_ends` | PROVED |
| ours: from `Dropped` with the leader on the middle column, `C = 95`: the start is over near the row, or `Halted` before two epochs are over | `SevenCalledEnds.middle_ends` | PROVED |
| ours: from a level row with old targets of followers the start is over | `SevenCalledEnds.LevelEnds` | STATED ONLY, **OPEN** |
| ours: `CalledEnds` for a leader that rests off the middle column and has a good *Look* | `SevenCalledEnds.SideEnds` | STATED ONLY, **OPEN** |
| ours, task 7172 | `CalledEnds` by `SevenCalledEnds.calledEnds_of` | PROVED (CONDITIONAL: `LevelEnds`, `SideEnds`) |
| ours, S5 for all odd `n` | `RowOverFor Odd` by `SevenCalledEnds.rowOver_odd_of` | PROVED (CONDITIONAL: `LevelEnds`, `SideEnds`) |

`N` is a number of least moves with `3 κ + 3 ≤ N min (δ/α) (1/10)`, `κ` the number of colours.

## Why

While the leader is on the middle column, a homecoming is impossible and a good view forces a level row.  So a leader that sees
no level row breaks: it goes down by at least a least move in each epoch, until it is `2 κ + 2` below all followers, and
then goes sideways.  Then it is far, and `SevenRowRest.far_ends` ends the start.  Old targets of followers are over after one
epoch; one follower that is alone in its colour can still go towards another one, and this is over after one more epoch or
keeps its target between two followers.  If all robots are on one height then, all targets are on this height too, and the
state is clean.

## What is left (a flat list)

1. `LevelEnds`: before two epochs are over, all robots can be on one height while an old target of a follower is lower (or, for
   the follower alone in its colour, also higher).  The leader can then have a good *Look* and serve a follower before the old
   move makes the places unsound.
2. `SideEnds`: the leader rests between the middle column and `2/5` and has a good *Look*.
3. Even `n`, every case.  Nothing is proved here.

Both statements speak about all states of their kind, also those that no run may reach, so a refutation of one of them would not
by itself refute `RowOver`.

## Search: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 17 CPU-minutes, from states
`Dropped` with random pending moves: `n = 5` with two colours (210 runs, 49 stopped at the depth limit), `n = 7` with two (96
runs, 16 stopped, 24 comparisons within the tolerance) and three colours (44 runs, 12 stopped), `n = 9` with three (22 runs, 7
stopped).  No loop; the lowest target is `8.6` below the row for two and `11.5` for three colours, the statement allows
`3 κ + 3`.  Control: from the start of `SevenPhi.bad_run` the same program finds the rise of `phi` by `2`.  Not searched:
`n > 9`, more than three colours, and the two rests on their own.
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

namespace SevenCalledEnds

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd)
open SevenRow (Mode Close offs_mid two_other)
open SevenRowRest (Far Dropped Called CalledEnds)

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ q : ℝ} {κ : ℕ} {l i f : Fin n}
  {col : Fin n → Fin m}

/-! ## Views while the leader is on the middle column -/

/-- For odd `n` the followers are the robots other than the leader. -/
theorem inner_ne (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) : Inner n (x f).1 ↔ f ≠ l := by
  constructor
  · intro h hf
    exact h 0 hl.1 (hf ▸ hl.2)
  · intro h
    rcases inner_or hn hc f with a | ⟨b, a⟩
    · exact a
    · obtain rfl := (base_odd ho).1 a.1
      exact absurd (lead_one hn hc a hl) h

theorem rank_gap {K : Finset (Fin m)} {a b : Fin m} (ha : a ∈ K) (hb : b ∈ K) (h : a ≠ b) :
    ((rk K a : ℕ) : ℝ) + 1 ≤ (rk K b : ℕ) ∨ ((rk K b : ℕ) : ℝ) + 1 ≤ (rk K a : ℕ) := by
  rcases lt_or_gt_of_ne fun e => h (rk_inj ha hb e) with c | c
  · left; exact_mod_cast c
  · right; exact_mod_cast c

/-- Every colour is there twice, so two followers have different colours. -/
theorem two_foll (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (l : Fin n) :
    ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f' := by
  have key : ∀ i, ∃ j, j ≠ l ∧ col j = col i := fun i => by
    by_cases h : i = l
    · obtain ⟨j, a, b⟩ := htw i
      exact ⟨j, h ▸ a, b⟩
    · exact ⟨i, h, rfl⟩
  obtain ⟨a, b, h⟩ := h2
  obtain ⟨a', h1, e1⟩ := key a
  obtain ⟨b', h3, e3⟩ := key b
  exact ⟨a', b', h1, h3, by rw [e1, e3]; exact h⟩

/-- **A good view on the middle column is a level row**: if the followers are within `1/10` of each other and the leader is
on the middle column, a homecoming is impossible, and places that are sound for some own colour of the leader have all
robots on one height. -/
theorem sees_level (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (h2 : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f') (hb : ∀ f, f ≠ l → ∀ f', f' ≠ l → (x f).2 ≤ (x f').2 + 1 / 10)
    (hs : (∃ H, HomeAt n (Finset.univ.image x) H) ∨ ∃ a ∈ palette col, Sound n (palette col)
      (Finset.univ.image fun j => (x j, if j = l then a else col j))) : ∀ f, f ≠ l → (x f).2 = (x l).2 := by
  have foll : ∀ {f}, f ≠ l → Foll n (x f).1 := fun hf b hb hN => (inner_ne ho hn hc hl).2 hf b hb (wide_of_near hN)
  have hb0 : Base n 0 := (base_odd ho).2 rfl
  rcases hs with ⟨H, -, -, p, hp, b, hb', hw, hne⟩ | ⟨a, ha, -, Ξ, h⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    obtain rfl := (base_odd ho).1 hb'
    rw [lead_one hn hc (show Leads x 0 j from ⟨hb', hw⟩) hl] at hne
    exact absurd h0 hne
  have mem : ∀ {f}, f ≠ l → (x f, col f) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) := fun {f} hf =>
    Finset.mem_image.2 ⟨f, Finset.mem_univ _, Prod.ext rfl (ite_eq_right hf)⟩
  have back : ∀ q ∈ (Finset.univ.image fun j => (x j, if j = l then a else col j)), Foll n q.1.1 →
      ∃ g, g ≠ l ∧ q = (x g, col g) := fun q hq hf => by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq
    have hg : g ≠ l := fun hg => hf 0 hb0 (by
      show |(x g).1 - 0| < 1 / 3
      rw [hg, h0, sub_zero, abs_zero]; norm_num)
    exact ⟨g, hg, Prod.ext rfl (ite_eq_right hg)⟩
  have sig0 : ∀ {g} (Ξ : ℝ), g ≠ l → (sigOf n (palette col) 0 Ξ (x g, col g)).1 ≠ 0 := fun {g} Ξ hg =>
    (SevenRow.sig_circle ho ⟨e g, (e g).isLt, inner_at hn hc ((inner_ne ho hn hc hl).2 hg)⟩ (foll hg) (rk_pos (mem_palette col g))
      (rk_le _ _) Ξ).2.2
  obtain ⟨f, f', hf, hf', hcc⟩ := h2
  have gap := rank_gap (mem_palette col f) (mem_palette col f') hcc
  have b1 := hb f hf f' hf'
  have b2 := hb f' hf' f hf
  rcases h with ⟨-, hs, hr⟩ | ⟨hs, -⟩
  · have hΞ : (x l).2 = Ξ := by
      rcases hr 0 hb0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2 with h | ⟨q, hq, hqf, -, ⟨s, -, -, e1, e2⟩, -⟩
      · exact congrArg Prod.snd h
      · obtain ⟨g, hg, rfl⟩ := back q hq hqf
        have e1 : (x l).1 - 0 = s * ((sigOf n (palette col) 0 Ξ (x g, col g)).1 - 0) := e1
        have e2 : (x l).2 - Ξ = s * ((sigOf n (palette col) 0 Ξ (x g, col g)).2 - Ξ) := e2
        rw [h0, sub_zero, sub_zero] at e1
        have : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sig0 Ξ hg)
        rw [this, zero_mul] at e2
        linarith
    have good : ∀ g, g ≠ l → (x g).2 = Ξ ∨ (x g).2 = Ξ - (((rk (palette col) (col g) : ℕ) : ℝ) + 1 / 2) := by
      intro g hg
      rcases hs _ (mem hg) (foll hg) with (h | h) | ⟨b, hb', -, -, l', hl', hw, h⟩
      · exact .inl h
      · exact .inr h
      · exfalso
        obtain rfl := (base_odd ho).1 hb'
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl'
        have hw : Wide (x j).1 0 := hw
        have h : x j = sigOf n (palette col) 0 Ξ (x g, col g) := h
        rw [lead_one hn hc (show Leads x 0 j from ⟨hb', hw⟩) hl] at h
        exact sig0 Ξ hg (by rw [← h]; exact h0)
    have k1 : ∀ g, (0 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := fun g => Nat.cast_nonneg _
    have top : ∃ g, g ≠ l ∧ (x g).2 = Ξ := by
      rcases good f hf with h | h
      · exact ⟨f, hf, h⟩
      rcases good f' hf' with h' | h'
      · exact ⟨f', hf', h'⟩
      exfalso
      rcases gap with g | g <;> linarith
    obtain ⟨g, hg, hgΞ⟩ := top
    intro u hu
    rcases good u hu with h | h
    · rw [h, hΞ]
    · exfalso
      linarith [hb g hg u hu, k1 u]
  · exfalso
    have a1 : |(x f).2 - (Ξ - (((rk (palette col) (col f) : ℕ) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hs _ (mem hf) (foll hf)).1
    have a2 : |(x f').2 - (Ξ - (((rk (palette col) (col f') : ℕ) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hs _ (mem hf') (foll hf')).1
    obtain ⟨c1, c2⟩ := abs_le.1 a1
    obtain ⟨c3, c4⟩ := abs_le.1 a2
    rcases gap with g | g <;> linarith

/-- The follower `i` is **alone in its colour among the followers**, and all others have one colour. -/
def Lonely (col : Fin n → Fin m) (l i : Fin n) : Prop := ∃ c, c ≠ col i ∧ ∀ g, g ≠ i → g ≠ l → col g = c

/-- At most one follower is alone in its colour. -/
theorem lonely_one (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) {g : Fin n} (hf : Lonely col l f)
    (hg : g ≠ f) (hgl : g ≠ l) : ¬ Lonely col l g := by
  rintro ⟨c', h1', h2'⟩
  obtain ⟨c, h1, h2⟩ := hf
  obtain ⟨a, b, hab, ha, hb, ia, ib⟩ := two_other ho hn hc g
  have ia := (inner_ne ho hn hc hl).1 ia
  have ib := (inner_ne ho hn hc hl).1 ib
  obtain ⟨u, u1, u2, u3⟩ : ∃ u, u ≠ g ∧ u ≠ f ∧ u ≠ l := by
    by_cases h : a = f
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm), ib⟩
    · exact ⟨a, ha, h, ia⟩
  exact h1' (((h2' u u1 u3).symm.trans (h2 u u2 u3)).trans (h2 g hg hgl).symm)

/-- **One *Look* of a follower while the leader is on the middle column**, all followers within `1/10` of each other: it
stays, or it is alone in its colour among the followers and goes to the height of another follower. -/
theorem column_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (h2 : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f') (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hb : ∀ f, f ≠ l → ∀ f', f' ≠ l → (x f).2 ≤ (x f').2 + 1 / 10) {σ : ℝ} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : i ≠ l) :
    s = ((x i).1, 0) ∨ Lonely col l i ∧ ∃ g, g ≠ i ∧ g ≠ l ∧ s = ((x i).1, (x g).2 - (x i).2) := by
  have hv := view_pts hQ
  have hb0 : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ {f}, f ≠ l → Inner n (x f).1 := fun hf => (inner_ne ho hn hc hl).2 hf
  have foll : ∀ {f}, f ≠ l → Foll n (x f).1 := fun hf b hb hN => inn hf b hb (wide_of_near hN)
  have onc : OnCol n (x i).1 := ⟨e i, (e i).isLt, inner_at hn hc (inn hi)⟩
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · obtain ⟨-, -, b, l', hl', hne⟩ := (homeAt_iff hv).1 hH
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl] at hne
    exact absurd h0 hne
  · have := (((waitAt_iff hv).1 hh).1 0 l hl).1
    rw [offs_mid, h0, abs_zero] at this
    norm_num at this
  swap
  · exact absurd (inn hi) hi'
  have near0 : ∀ q ∈ tidy n Q, Near q.1.1 0 → q.1.1 = 0 ∧ q.2 = col l := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
    show Near (snap n ((x j).1, (x j).2 - (x i).2)).1 0 → (snap n ((x j).1, (x j).2 - (x i).2)).1 = 0 ∧ col j = col l
    have hom : home n (x j).1 = 0 := by unfold home; rw [ite_eq_left ho]
    unfold snap
    split_ifs with hh
    · refine fun _ => ⟨hom, ?_⟩
      have hw : Wide (x j).1 (home n (x j).1) := hh.1
      rw [hom] at hw
      rw [lead_one hn hc (show Leads x 0 j from ⟨hb0, hw⟩) hl]
    · intro hN
      have hj := lead_one hn hc (show Leads x 0 j from ⟨hb0, wide_of_near hN⟩) hl
      exact ⟨by show (x j).1 = 0; rw [hj]; exact h0, by rw [hj]⟩
  have back : ∀ q ∈ tidy n Q, Foll n q.1.1 → ∃ g, g ≠ i ∧ g ≠ l ∧ q = (((x g).1, (x g).2 - (x i).2), col g) := by
    intro q hq hf
    obtain ⟨h1, h3⟩ := tidy_inner hn hq hf
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 h1
    exact ⟨j, hj, (inner_ne ho hn hc hl).1 h3, rfl⟩
  have mem : ∀ {g}, g ≠ i → g ≠ l → (((x g).1, (x g).2 - (x i).2), col g) ∈ tidy n Q := by
    intro g hgi hg
    refine Finset.mem_image.2 ⟨_, hQ.mem hgi, Prod.ext ?_ rfl⟩
    show snap n ((x g).1, (x g).2 - (x i).2) = _
    unfold snap
    refine ite_eq_right fun hh => ?_
    have := hh.1
    unfold home at this
    rw [ite_eq_left ho] at this
    exact inn hg 0 hb0 this
  rcases hs with ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c, hcK, Ξ, hR, hS⟩ | ⟨-, ht⟩⟩⟩⟩ | ⟨-, ht⟩
  · exfalso
    obtain ⟨b, hb', q, hq, hN, Ξ, k, ⟨e1, k1, k2, -⟩, -⟩ := ht
    obtain rfl := (base_odd ho).1 hb'
    apply (SevenRow.sig_circle ho onc (foll hi) k1 k2 Ξ).2.2
    rw [← e1]
    exact (near0 q hq hN).1
  · exact .inl ht
  · exact .inl ht
  · obtain ⟨⟨⟨⟨q, hq, hqf, hqr⟩, hoff, -⟩, -⟩, -⟩ := hR
    have h1 : |0 - (Ξ - (((rk (palette col) c : ℕ) : ℝ) + 1 / 2))| ≤ 1 / 4 :=
      (hoff _ (Finset.mem_insert_self _ _) (foll hi)).1
    -- all other followers have the colour `c` in this view
    have one : ∀ g, g ≠ i → g ≠ l → col g = c := by
      intro g hgi hg
      by_contra hne
      have h3 : |(x g).2 - (x i).2 - (Ξ - (((rk (palette col) (col g) : ℕ) : ℝ) + 1 / 2))| ≤ 1 / 4 :=
        (hoff _ (Finset.mem_insert_of_mem (mem hgi hg)) (foll hg)).1
      obtain ⟨c1, c2⟩ := abs_le.1 h1
      obtain ⟨c3, c4⟩ := abs_le.1 h3
      have b1 := hb g hg i hi
      have b2 := hb i hi g hg
      rcases rank_gap (mem_palette col g) hcK hne with g | g <;> linarith
    have hci : c ≠ col i := by
      intro hci
      obtain ⟨f, f', hf, hf', hcc⟩ := h2
      have all : ∀ g, g ≠ l → col g = c := fun g hg => by
        by_cases h : g = i
        · rw [h, hci]
        · exact one g h hg
      exact hcc ((all f hf).trans (all f' hf').symm)
    have hL : Lonely col l i := ⟨c, hci, one⟩
    -- the row of `c` is the own height or the height of another follower
    have hrow : row Ξ (rk (palette col) c) = 0 ∨ ∃ g, g ≠ i ∧ g ≠ l ∧ row Ξ (rk (palette col) c) = (x g).2 - (x i).2 := by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact .inl hqr.symm
      · obtain ⟨g, hgi, hg, rfl⟩ := back q hq hqf
        have hqr : (x g).2 - (x i).2 = row Ξ (rk (palette col) (col g)) := hqr
        rw [one g hgi hg] at hqr
        exact .inr ⟨g, hgi, hg, hqr.symm⟩
    rcases hS with ⟨-, ht⟩ | ⟨-, ⟨⟨⟨b, hb', -, l', hl', hlb, hlc, -⟩, -⟩, -⟩ | ⟨-, ht⟩⟩
    · exact .inl ht
    · exfalso
      obtain rfl := (base_odd ho).1 hb'
      have hcl : col l = c := by
        rcases Finset.mem_insert.1 hl' with rfl | hl'
        · refine absurd (show Near (x i).1 0 from ?_) (foll hi 0 hb0)
          have hlb : (x i).1 = 0 := hlb
          unfold Near; rw [hlb, sub_zero, abs_zero]; norm_num
        · rw [← hlc]
          refine ((near0 l' hl' ?_).2).symm
          unfold Near; rw [hlb, sub_zero, abs_zero]; norm_num
      obtain ⟨j, hj, hjc⟩ := htw i
      have hjl : j ≠ l := fun h => hci (by rw [← hcl, ← h, hjc])
      exact hci ((one j hj hjl).symm.trans hjc)
    · rcases hrow with h | ⟨g, hgi, hg, h⟩
      · left; rw [ht, h]
      · exact .inr ⟨hL, g, hgi, hg, by rw [ht, h]⟩
  · exact .inl ht
  · exact .inl ht

/-- **The break of a leader on the middle column**, not more than `1/10` above the followers; `W` is the least height of a
follower: sideways to `2/5` if all followers are `2 κ + 2` higher, else straight down to `W - 2 κ - 2`. -/
theorem column_leader (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (hlow : ∀ f, f ≠ l → (x l).2 ≤ (x f).2 + 1 / 10) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s)
    (hno : ¬ ((∃ H, HomeAt n (Finset.univ.image x) H) ∨ ∃ a ∈ palette col, Sound n (palette col)
      (Finset.univ.image fun j => (x j, if j = l then a else col j)))) :
    ∃ W, (∃ f, f ≠ l ∧ (x f).2 = W) ∧ (∀ f, f ≠ l → W ≤ (x f).2) ∧
      (((x l).2 + 2 * ((palette col).card : ℝ) + 2 ≤ W ∧ ∃ T, |T| = 2 / 5 ∧ s = (T, 0)) ∨
       (W < (x l).2 + 2 * ((palette col).card : ℝ) + 2 ∧
         s = ((x l).1, W - 2 * ((palette col).card : ℝ) - 2 - (x l).2))) := by
  have hW : ¬ ∃ h, WaitX x h := by
    rintro ⟨h, h1, -⟩
    have := (h1 0 l hl).1
    rw [offs_mid, h0, abs_zero] at this
    norm_num at this
  obtain ⟨w, ⟨⟨q, hq, hf, hw⟩, hmin⟩, hB⟩ :=
    SevenRowRest.leader_breaks ho hW hQ hs hl (fun h => hno (.inl h)) fun h => hno (.inr h)
  obtain ⟨h1, h2⟩ := tidy_inner hn hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
  have hw : (x j).2 - (x l).2 = w := hw
  have hj : j ≠ l := (inner_ne ho hn hc hl).1 h2
  have low : ∀ f, f ≠ l → w + (x l).2 ≤ (x f).2 := fun f hf => by
    have hfi := (inner_ne ho hn hc hl).2 hf
    have hm : (((x f).1, (x f).2 - (x l).2), col f) ∈ tidy n Q := by
      refine Finset.mem_image.2 ⟨_, hQ.mem hf, Prod.ext ?_ rfl⟩
      show snap n ((x f).1, (x f).2 - (x l).2) = _
      unfold snap
      refine ite_eq_right fun hh => ?_
      have := hh.1
      unfold home at this
      rw [ite_eq_left ho] at this
      exact hfi 0 hl.1 this
    have : w ≤ (x f).2 - (x l).2 := hmin _ hm fun b hb hN => hfi b hb (wide_of_near hN)
    linarith
  refine ⟨w + (x l).2, ⟨j, hj, by linarith⟩, low, ?_⟩
  unfold BreakAt at hB
  rw [offs_mid, h0, abs_zero] at hB
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h3, rfl⟩ | ⟨h3, ⟨h4, -⟩ | ⟨-, rfl⟩⟩⟩
  · norm_num at h
  · refine .inl ⟨by linarith, _, ?_, rfl⟩
    have e : outward σ 0 0 = σ := by unfold outward; rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [e, zero_add]
    rcases hσ with rfl | rfl <;> rw [abs_mul] <;> norm_num
  · exfalso
    linarith [h4.2, hlow j hj]
  · exact .inr ⟨by linarith, Prod.ext h0.symm (by show w - _ - _ = _; ring)⟩

/-! ## The state, and what one event does to it -/

/-- `b` is between `a` and `c`. -/
def Btw (a b c : ℝ) : Prop := (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

/-- **The leader breaks on the middle column** under the row `ρ`: places and targets of followers are at most `1/10` below the
row, and only a follower that is alone in its colour can have a target above its place; the target of the leader is on the
column, or it is beside it and deep. -/
structure Column (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (l : Fin n) : Prop where
  mid : (x l).1 = 0
  low : ρ - 2 * ((palette col).card : ℝ) - 21 / 10 ≤ (x l).2 ∧ (x l).2 ≤ ρ
  foll : ∀ f, f ≠ l → (ρ - 1 / 10 ≤ (x f).2 ∧ (x f).2 ≤ ρ) ∧ ρ - 1 / 10 ≤ (y f).2 ∧ (y f).2 ≤ ρ
  down : ∀ f, f ≠ l → Lonely col l f ∨ (y f).2 ≤ (x f).2
  way : ((y l).1 = 0 ∧ ρ - 2 * ((palette col).card : ℝ) - 21 / 10 ≤ (y l).2 ∧ (y l).2 ≤ (x l).2) ∨
    ((y l).1 ≠ 0 ∧ |(y l).1| ≤ 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 2 * ((palette col).card : ℝ) - 2)

/-- What a *Look* of the follower `i` gives. -/
def FollLook (col : Fin n → Fin m) (x y' : Fin n → ℝ × ℝ) (l i : Fin n) : Prop :=
  (y' i).2 = (x i).2 ∨ Lonely col l i ∧ ∃ g, g ≠ i ∧ g ≠ l ∧ Btw (x i).2 (y' i).2 (x g).2

/-- What a *Look* of the leader without a good view gives; `q` is the least move. -/
def LeadLook (κ : ℕ) (q : ℝ) (x y' : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  ∃ W, (∃ f, f ≠ l ∧ (x f).2 = W) ∧ (∀ f, f ≠ l → W ≤ (x f).2) ∧
    (((x l).2 + 2 * (κ : ℝ) + 2 ≤ W ∧ (y' l).1 ≠ 0 ∧ |(y' l).1| ≤ 2 / 5 ∧ (y' l).2 = (x l).2) ∨
     ((W < (x l).2 + 2 * (κ : ℝ) + 2 ∧ (y' l).1 = 0) ∧ W - 2 * (κ : ℝ) - 2 ≤ (y' l).2 ∧ (y' l).2 ≤ (x l).2 ∧
       ((y' l).2 = W - 2 * (κ : ℝ) - 2 ∨ (y' l).2 ≤ (x l).2 - q)))

/-- One event: one robot moves (or nothing changes), or one robot looks. -/
def Next (col : Fin n → Fin m) (q : ℝ) (l : Fin n) (x y x' y' : Fin n → ℝ × ℝ) : Prop :=
  (y' = y ∧ ∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ x' i = partWay (x i) (y i) β ∧ ∀ j, j ≠ i → x' j = x j) ∨
  (x' = x ∧ ∃ i, y i = x i ∧ (∀ j, j ≠ i → y' j = y j) ∧
    ((i ≠ l ∧ FollLook col x y' l i) ∨ (i = l ∧ LeadLook (palette col).card q x y' l)))

theorem Column.band (h : Column col x y ρ l) : ∀ f, f ≠ l → ∀ f', f' ≠ l → (x f).2 ≤ (x f').2 + 1 / 10 := fun f hf f' hf' => by
  linarith [(h.foll f hf).1.2, (h.foll f' hf').1.1]

/-- The new target after a *Look* of a follower. -/
theorem follLook_of (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h : Column col x y ρ l)
    (h2 : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f') (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {σ : ℝ} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : i ≠ l)
    (hT : SevenOver.Toward q (x i) (y' i) s) : FollLook col x y' l i := by
  obtain ⟨β, b0, b1, hz, -⟩ := hT
  have e2 : (y' i).2 = (x i).2 + β * (s.2 + (x i).2 - (x i).2) := by rw [hz, part_snd]
  rcases column_follower ho hn hc hl h.mid h2 htw h.band hQ hs hi with rfl | ⟨hL, g, hgi, hg, rfl⟩
  · left; rw [e2]; ring
  · refine .inr ⟨hL, g, hgi, hg, ?_⟩
    have e2 : (y' i).2 = (x i).2 + β * ((x g).2 - (x i).2) := by rw [e2]; ring
    rcases le_total (x i).2 (x g).2 with k | k
    · left
      have p1 := mul_nonneg b0 (sub_nonneg.2 k)
      have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k)
      constructor <;> linarith
    · right
      have p1 := mul_nonneg b0 (sub_nonneg.2 k)
      have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k)
      constructor <;> linarith

/-- The new target after a *Look* of the leader without a good view. -/
theorem leadLook_of (hq : 0 < q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h : Column col x y ρ l)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s)
    (hno : ¬ ((∃ H, HomeAt n (Finset.univ.image x) H) ∨ ∃ a ∈ palette col, Sound n (palette col)
      (Finset.univ.image fun j => (x j, if j = l then a else col j))))
    (hT : SevenOver.Toward q (x l) (y' l) s) : LeadLook (palette col).card q x y' l := by
  obtain ⟨W, h1, h3, h4⟩ := column_leader ho hn hc hl h.mid
    (fun f hf => by linarith [h.low.2, (h.foll f hf).1.1]) hσ hQ hs hno
  refine ⟨W, h1, h3, ?_⟩
  rcases h4 with ⟨a, T, hT1, rfl⟩ | ⟨a, rfl⟩
  · left
    obtain ⟨β, b0, b1, hz, hd⟩ := hT
    have e1 : (y' l).1 = β * T := by rw [hz, part_fst, h.mid]; ring
    have e2 : (y' l).2 = (x l).2 := by rw [hz, part_snd]; ring
    refine ⟨a, ?_, ?_, e2⟩
    · intro h0
      rcases hd with rfl | hd
      · rw [one_mul] at e1
        rw [← e1, h0, abs_zero] at hT1
        norm_num at hT1
      · unfold Six.Service.sqDist at hd
        rw [h0, e2, h.mid] at hd
        nlinarith [mul_pos hq hq]
    · rw [e1, abs_mul, hT1, abs_of_nonneg b0]
      linarith
  · right
    obtain ⟨c1, c2, c3, c4⟩ := hT.vert hq.le (by linarith)
    refine ⟨⟨a, c1.trans h.mid⟩, c2, c3, ?_⟩
    rcases le_max_iff.1 c4 with c4 | c4
    · left; linarith
    · right; linarith

/-- **One event keeps the leader on the middle column, or it is far.** -/
theorem next_column (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hl : Leads x 0 l) (h : Column col x y ρ l)
    (hx : Next col q l x y x' y') :
    Column col x' y' ρ l ∨ Far (palette col).card x' y' (ρ - 1 / 10) ρ := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hyi, hne, ⟨hi, hL⟩ | ⟨rfl, W, ⟨f, hf, hfW⟩, hmin, hL⟩⟩
  · by_cases hil : i = l
    swap
    · left
      have xl := hne l (Ne.symm hil)
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h.foll i hil
      have e2 : (x' i).2 = (x i).2 + β * ((y' i).2 - (x i).2) := by rw [hi, part_snd]
      refine ⟨by rw [xl]; exact h.mid, by rw [xl]; exact h.low, fun f hf => ?_, fun f hf => ?_, by rw [xl]; exact h.way⟩
      · by_cases hfi : f = i
        · subst hfi
          refine ⟨?_, a3, a4⟩
          rw [e2]
          constructor <;> nlinarith
        · rw [hne f hfi]; exact h.foll f hf
      · by_cases hfi : f = i
        · subst hfi
          refine (h.down f hf).imp id fun k => ?_
          rw [e2]; nlinarith
        · rw [hne f hfi]; exact h.down f hf
    subst hil
    have fo : ∀ f, f ≠ i → x' f = x f := hne
    have e1 : (x' i).1 = β * (y' i).1 := by rw [hi, part_fst, h.mid]; ring
    have e2 : (x' i).2 = (x i).2 + β * ((y' i).2 - (x i).2) := by rw [hi, part_snd]
    obtain ⟨g1, g2⟩ := h.low
    rcases h.way with ⟨a, a1, a2⟩ | ⟨a, a1, a2, a3⟩
    · left
      have p1 := mul_nonneg b0 (sub_nonneg.2 a2)
      have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2)
      refine ⟨by rw [e1, a, mul_zero], ⟨by linarith, by linarith⟩, fun f hf => by rw [fo f hf]; exact h.foll f hf,
        fun f hf => by rw [fo f hf]; exact h.down f hf, .inl ⟨a, a1, by linarith⟩⟩
    · have e2 : (x' i).2 = (x i).2 := by rw [e2, a2, sub_self, mul_zero, add_zero]
      rcases b0.eq_or_lt with hβ | hβ
      · left
        have e1 : (x' i).1 = 0 := by rw [e1, ← hβ, zero_mul]
        exact ⟨e1, by rw [e2]; exact h.low, fun f hf => by rw [fo f hf]; exact h.foll f hf,
          fun f hf => by rw [fo f hf]; exact h.down f hf, .inr ⟨a, a1, by rw [e2]; exact a2, by rw [e2]; exact a3⟩⟩
      · right
        have hl' := same_lead hn hc hc' hl
        obtain ⟨u, v, huv, hu, hv, iu, iv⟩ := two_other ho hn hc' i
        have hs : 0 ≤ (x' i).1 * (y' i).1 := by
          rw [e1, mul_assoc]; exact mul_nonneg b0 (mul_self_nonneg _)
        have hle : |(x' i).1| ≤ |(y' i).1| := by
          rw [e1, abs_mul, abs_of_nonneg b0]
          nlinarith [abs_nonneg (y' i).1]
        refine ⟨fun l hl => ?_, ?_, fun f hf => ?_⟩
        · obtain rfl := lead_one hn hc' hl hl'
          refine ⟨⟨by rw [e1]; exact mul_ne_zero hβ.ne' a, by rw [e2]; linarith, ?_⟩, ⟨by rw [e2]; linarith, by rw [a2]; linarith⟩,
            .inr (.inr ⟨by rw [e2, a2], by rw [e2]; exact a3, hs, .inl ⟨hle, a1⟩⟩)⟩
          rw [e2]
          nlinarith [sq_nonneg (x' l).1]
        · obtain ⟨⟨c1, -⟩, c3, -⟩ := h.foll u hu
          obtain ⟨⟨d1, -⟩, d3, -⟩ := h.foll v hv
          exact ⟨u, v, huv, ⟨iu, by rw [fo u hu]; exact c1, c3⟩, iv, by rw [fo v hv]; exact d1, d3⟩
        · have hf := (inner_ne ho hn hc' hl').1 hf
          obtain ⟨⟨c1, c2⟩, c3, c4⟩ := h.foll f hf
          rw [fo f hf]
          exact ⟨⟨c2, c4⟩, .inl ⟨c1, c3⟩⟩
  · left
    have hyl := hne l (Ne.symm hi)
    refine ⟨h.mid, h.low, fun f hf => ?_, fun f hf => ?_, by rw [hyl]; exact h.way⟩
    · by_cases hfi : f = i
      · subst hfi
        have a := (h.foll f hf).1
        refine ⟨a, ?_⟩
        rcases hL with hL | ⟨-, g, -, hg, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
        · rw [hL]; exact a
        · exact ⟨a.1.trans k1, k2.trans (h.foll g hg).1.2⟩
        · exact ⟨(h.foll g hg).1.1.trans k1, k2.trans a.2⟩
      · rw [hne f hfi]; exact h.foll f hf
    · by_cases hfi : f = i
      · subst hfi
        rcases hL with hL | ⟨hL, -⟩
        · exact .inr hL.le
        · exact .inl hL
      · rw [hne f hfi]; exact h.down f hf
  · left
    have hW : ρ - 1 / 10 ≤ W ∧ W ≤ ρ := hfW ▸ (h.foll f hf).1
    refine ⟨h.mid, h.low, fun f hf => by rw [hne f hf]; exact h.foll f hf, fun f hf => by rw [hne f hf]; exact h.down f hf, ?_⟩
    rcases hL with ⟨a, a1, a2, a3⟩ | ⟨⟨-, a⟩, a1, a2, -⟩
    · exact .inr ⟨a1, a2, a3, by linarith [hW.2]⟩
    · exact .inl ⟨a, by linarith [hW.1], a2⟩

/-- A follower that is not alone in its colour and is at its target stays for ever. -/
theorem next_quiet (hx : Next col q l x y x' y') (hf : f ≠ l) (hL : ¬ Lonely col l f) (h : (y f).2 = (x f).2) :
    (y' f).2 = (x' f).2 ∧ (x' f).2 = (x f).2 := by
  rcases hx with ⟨rfl, i, β, -, -, hi, hne⟩ | ⟨rfl, i, -, hne, hk⟩
  · by_cases hfi : f = i
    · subst hfi
      have : (x' f).2 = (x f).2 := by rw [hi, part_snd, h, sub_self, mul_zero, add_zero]
      exact ⟨by rw [this, h], this⟩
    · rw [hne f hfi]; exact ⟨h, rfl⟩
  · refine ⟨?_, rfl⟩
    by_cases hfi : f = i
    · subst hfi
      rcases hk with ⟨-, hk | ⟨hk, -⟩⟩ | ⟨hk, -⟩
      · exact hk
      · exact absurd hk hL
      · exact absurd hk hf
    · rw [hne f hfi]; exact h

/-- The target of `f` is between its place and the place of another follower. -/
def Held (x y : Fin n → ℝ × ℝ) (l f : Fin n) : Prop := ∃ g, g ≠ f ∧ g ≠ l ∧ Btw (x f).2 (y f).2 (x g).2

theorem btw_self (a c : ℝ) : Btw a a c := by
  rcases le_total a c with h | h
  · exact .inl ⟨le_rfl, h⟩
  · exact .inr ⟨h, le_rfl⟩

theorem held_self (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h : (y f).2 = (x f).2) : Held x y l f := by
  obtain ⟨g, -, -, hg, -, ig, -⟩ := two_other ho hn hc f
  exact ⟨g, hg, (inner_ne ho hn hc hl).1 ig, by rw [h]; exact btw_self _ _⟩

/-- A held target stays held, if all followers that are not alone in their colour rest. -/
theorem next_held (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : Next col q l x y x' y') (hf : f ≠ l)
    (hL : Lonely col l f) (hr : ∀ g, g ≠ l → ¬ Lonely col l g → (y g).2 = (x g).2) (h : Held x y l f) : Held x' y' l f := by
  obtain ⟨g, hgf, hg, hB⟩ := h
  have hLg := lonely_one ho hn hc hl hL hgf hg
  have xg := (next_quiet hx hg hLg (hr g hg hLg)).2
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hyi, hne, hk⟩
  · refine ⟨g, hgf, hg, ?_⟩
    rw [xg]
    by_cases hfi : f = i
    · subst hfi
      rw [hi, part_snd]
      rcases hB with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨by nlinarith, b⟩
      · exact .inr ⟨a, by nlinarith⟩
    · rw [hne f hfi]; exact hB
  · by_cases hfi : f = i
    · subst hfi
      rcases hk with ⟨-, hk | ⟨-, hk⟩⟩ | ⟨hk, -⟩
      · exact ⟨g, hgf, hg, by rw [hk]; exact btw_self _ _⟩
      · exact hk
      · exact absurd hk hf
    · exact ⟨g, hgf, hg, by rw [hne f hfi]; exact hB⟩

/-- The leader is **deep or leaves the column**: its target is beside the column, or `2 κ + 2` below all places and targets of
followers. -/
def Deep (κ : ℕ) (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  (y l).1 ≠ 0 ∨ ∃ M, (∀ f, f ≠ l → M ≤ (x f).2 ∧ M ≤ (y f).2) ∧ (y l).2 + 2 * (κ : ℝ) + 2 ≤ M

/-- A deep leader that looks leaves the column. -/
theorem deep_look (h : Column col x y ρ l) (hd : Deep κ x y l) (hy : y l = x l) (hL : LeadLook κ q x y' l) : (y' l).1 ≠ 0 := by
  rcases hd with hd | ⟨M, hM, hd⟩
  · exact absurd (by rw [hy]; exact h.mid) hd
  · obtain ⟨W, ⟨f, hf, hfW⟩, -, ⟨-, a, -⟩ | ⟨⟨a, -⟩, -⟩⟩ := hL
    · exact a
    · have := (hM f hf).1
      rw [hy] at hd
      linarith

theorem next_deep (h : Column col x y ρ l) (hx : Next col q l x y x' y') (hd : Deep (palette col).card x y l) :
    Deep (palette col).card x' y' l := by
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hyi, hne, ⟨hi, hL⟩ | ⟨rfl, hL⟩⟩
  · refine hd.imp id ?_
    rintro ⟨M, hM, hd⟩
    refine ⟨M, fun f hf => ⟨?_, (hM f hf).2⟩, hd⟩
    by_cases hfi : f = i
    · subst hfi
      obtain ⟨a, b⟩ := hM f hf
      rw [hi, part_snd]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a)]
    · rw [hne f hfi]; exact (hM f hf).1
  · have hyl := hne l (Ne.symm hi)
    unfold Deep
    rw [hyl]
    refine hd.imp id ?_
    rintro ⟨M, hM, hd⟩
    refine ⟨M, fun f hf => ⟨(hM f hf).1, ?_⟩, hd⟩
    by_cases hfi : f = i
    · subst hfi
      rcases hL with hL | ⟨-, g, -, hg, ⟨a, -⟩ | ⟨a, -⟩⟩
      · rw [hL]; exact (hM f hf).1
      · exact (hM f hf).1.trans a
      · exact (hM g hg).1.trans a
    · rw [hne f hfi]; exact (hM f hf).2
  · exact .inl (deep_look h hd hyi hL)

/-- A target beside the column stays while the leader is on the column: the leader does not look. -/
theorem next_turn (h : Column col x y ρ l) (hx : Next col q l x y x' y') (hd : (y l).1 ≠ 0) : (y' l).1 ≠ 0 := by
  rcases hx with ⟨rfl, -⟩ | ⟨-, i, hyi, hne, ⟨hi, -⟩ | ⟨rfl, -⟩⟩
  · exact hd
  · rw [hne l (Ne.symm hi)]; exact hd
  · exact absurd (by rw [hyi]; exact h.mid) hd

/-! ## Runs -/

section runs

open SevenOver (completes_aims Sinks Falls epochs_falls part_le_max Looking Toward Coming coming_clean offs_self)
open Six.Service (sqDist sqDist_spot LookAt run_event)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Robot `i` looks at time `t`: `SevenOver.Looking` with the sign `σ` of the coordinate system. -/
def Eye (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop :=
  placesAt r α c (t + 1) = placesAt r α c t ∧ aimsAt r α c t i = placesAt r α c t i ∧
  (∀ j, j ≠ i → aimsAt r α c (t + 1) j = aimsAt r α c t j) ∧
  ∃ Q σ s, (σ = 1 ∨ σ = -1) ∧ Sight (lower (placesAt r α c t i).2 (placesAt r α c t)) w.1.col i Q ∧
    GridStep σ w.1.n (palette w.1.col) Q (placesAt r α c t i).1 s ∧
    Toward (δ / α) (placesAt r α c t i) (aimsAt r α c (t + 1) i) s

/-- `SevenOver.unit_event` with the sign: a *Look* of robot `i`. -/
theorem eye_of (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {i : Fin w.1.n} (h : ∃ z, LookAt r t i z) : Eye r α c t i := by
  obtain ⟨hα, e, he⟩ := id hFr
  obtain ⟨z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hd, hD⟩ := h
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hD
  have hz' : aimAt r (t + 1) i = z := by rw [hg, Function.update_self]
  refine ⟨?_, ?_, fun j hj => ?_, Q, σ, s, hσ, hQ, hs, β, b0, b1, ?_, hd.imp id fun hd => ?_⟩
  · unfold placesAt; rw [hp]
  · unfold placesAt aimsAt shape; rw [hi]
  · unfold aimsAt shape; rw [hg, Function.update_of_ne hj]
  · have h1 : spot w.1.n α c 0 z = partWay (spot w.1.n α c 0 (r.posAt t i)) (spot w.1.n α c 0 D) β :=
      shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
    have h3 : spot w.1.n α c 0 D = (s.1, s.2 + (placesAt r α c t i).2) := by
      rw [← eD]
      refine Prod.ext rfl ?_
      show (D 1 - 0) / α = (D 1 - r.posAt t i 1) / α + (r.posAt t i 1 - 0) / α
      ring
    rw [h3] at h1
    show shape w.1.n α c (aimAt r (t + 1)) i = _
    unfold shape
    rw [hz']
    exact h1
  · have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
      rw [hz 0]; exact plane_between hn hα (he i).1 hcD (on_way b0 b1)
    have := sqDist_spot (h := 0) hn (e i).isLt hδ.le (he i).1 cz hd
    show _ ≤ sqDist _ (shape w.1.n α c (aimAt r (t + 1)) i)
    unfold shape; rw [hz']; exact this

/-- **One event of a run while the leader is on the middle column**, if the view of a leader that can look is not good. -/
theorem column_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {ρ : ℝ} {l : Fin w.1.n}
    (hl : Leads (placesAt r α c t) 0 l) (h : Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l)
    (hno : aimsAt r α c t l = placesAt r α c t l → ¬ Sees r α c t l) :
    Next w.1.col (δ / α) l (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ∧
    (r.Looks t l → aimsAt r α c t l = placesAt r α c t l ∧
      LeadLook (palette w.1.col).card (δ / α) (placesAt r α c t) (aimsAt r α c (t + 1)) l) := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have h2' := two_foll h2 w.2.2.2 l
  have lead : Eye r α c t l → LeadLook (palette w.1.col).card (δ / α) (placesAt r α c t) (aimsAt r α c (t + 1)) l := by
    rintro ⟨-, h1, -, Q, σ, s, hσ, hQ, hs, hT⟩
    exact leadLook_of hq ho hn hc hl h hσ hQ hs (hno h1) hT
  have hev := run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))
  refine ⟨?_, fun hk => ?_⟩
  · rcases hev.1 with ⟨hp, hg⟩ | ⟨i, z, hz, hp, hg⟩ | ⟨i, hk⟩
    · refine .inl ⟨by unfold aimsAt; rw [hg], l, 0, le_rfl, zero_le_one, ?_, fun j _ => by unfold placesAt; rw [hp]⟩
      unfold placesAt; rw [hp]; unfold partWay; simp
    · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hz
      refine .inl ⟨by unfold aimsAt; rw [hg], i, β, b0, b1, ?_, fun j hj => ?_⟩
      · unfold placesAt aimsAt shape
        rw [hp, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
      · unfold placesAt shape; rw [hp, Function.update_of_ne hj]
    · have hE := eye_of hδ hn h2 hFr hk
      refine .inr ⟨hE.1, i, hE.2.1, hE.2.2.1, ?_⟩
      by_cases hi : i = l
      · right; exact ⟨hi, lead (hi ▸ hE)⟩
      · left
        obtain ⟨-, -, -, Q, σ, s, -, hQ, hs, hT⟩ := hE
        exact ⟨hi, follLook_of ho hn hc hl h h2' w.2.2.2 hQ hs hi hT⟩
  · have hE := eye_of hδ hn h2 hFr (hev.2 l hk)
    exact ⟨hE.2.1, lead hE⟩

/-- What holds at time `a` and is kept by the events up to `t` holds at `t`. -/
theorem carry {S : ℕ → Prop} {a t : ℕ} (hat : a ≤ t) (h : S a) (hs : ∀ u, a ≤ u → u < t → S u → S (u + 1)) : S t := by
  have key : ∀ u, a ≤ u → u ≤ t → S u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => h
    | succ u hu ih => exact fun hut => hs u hu (by omega) (ih (by omega))
  exact key t hat le_rfl

/-- **After two epochs the followers are quiet**: all targets are places, except that a follower that is alone in its colour
may have a target between its place and the place of another follower. -/
theorem settles (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) {s u t : ℕ} {l : Fin w.1.n} {q : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
    (hc : ∀ v ≥ s, Cells (placesAt r α c v) e) (hl : ∀ v ≥ s, Leads (placesAt r α c v) 0 l)
    (hu : r.EpochsBetween 2 s u) (hut : u ≤ t)
    (hlook : ∀ v, s ≤ v → ∀ i, r.Looks v i → aimsAt r α c v i = placesAt r α c v i)
    (hnx : ∀ v, s ≤ v → v < t → Next w.1.col q l (placesAt r α c v) (aimsAt r α c v) (placesAt r α c (v + 1)) (aimsAt r α c (v + 1))) :
    (∀ f, f ≠ l → ¬ Lonely w.1.col l f → (aimsAt r α c t f).2 = (placesAt r α c t f).2) ∧
      ∀ f, f ≠ l → Held (placesAt r α c t) (aimsAt r α c t) l f := by
  obtain ⟨v, hv, v', hv', hvu⟩ := hu
  have hvu : v' ≤ u := hvu
  have sv := hv.1
  have vv := hv'.1
  have quiet : ∀ f, f ≠ l → ¬ Lonely w.1.col l f → ∀ t', v ≤ t' → t' ≤ t →
      (aimsAt r α c t' f).2 = (placesAt r α c t' f).2 := by
    intro f hf hL t' h1 h3
    obtain ⟨a, b, sa, ab, bv, hk, -⟩ := hv.2 f
    refine carry (S := fun t' => (aimsAt r α c t' f).2 = (placesAt r α c t' f).2) (a := a) (by omega)
      (by rw [hlook a sa f hk]) fun z hz hzt hS => (next_quiet (hnx z (by omega) (by omega)) hf hL hS).1
  refine ⟨fun f hf hL => quiet f hf hL t (by omega) le_rfl, fun f hf => ?_⟩
  by_cases hL : Lonely w.1.col l f
  · obtain ⟨a, b, sa, ab, bv, hk, -⟩ := hv'.2 f
    refine carry (S := fun t' => Held (placesAt r α c t') (aimsAt r α c t') l f) (a := a) (by omega)
      (held_self ho hn (hc a (by omega)) (hl a (by omega)) (by rw [hlook a (by omega) f hk])) fun z hz hzt hS =>
      next_held ho hn (hc z (by omega)) (hl z (by omega)) (hnx z (by omega) (by omega)) hf hL
        (fun g hg hLg => quiet g hg hLg z (by omega) (by omega)) hS
  · exact held_self ho hn (hc t (by omega)) (hl t (by omega)) (quiet f hf hL t (by omega) le_rfl)

/-- **A level row with old targets of followers**: all robots are on one height, the leader rests on its base, and at least one
follower still has a target on another height; all heights are at most `1/10` below `ρ`, and only a follower that is alone in
its colour can have a target above the row. -/
def Halted (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (t : ℕ) : Prop :=
  ∃ l, Leads (placesAt r α c t) 0 l ∧ (placesAt r α c t l).1 = 0 ∧ aimsAt r α c t l = placesAt r α c t l ∧
    (∀ f, (placesAt r α c t f).2 = (placesAt r α c t l).2) ∧
    (∀ f, f ≠ l → (ρ - 1 / 10 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ ρ) ∧
      (ρ - 1 / 10 ≤ (aimsAt r α c t f).2 ∧ (aimsAt r α c t f).2 ≤ ρ) ∧
      (Lonely w.1.col l f ∨ (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2)) ∧
    ∃ f, (aimsAt r α c t f).2 ≠ (placesAt r α c t f).2

theorem Column.close {ρ : ℝ} {col : Fin n → Fin m} {l : Fin n} (h : Column col x y ρ l) : Close (palette col).card x y ρ := fun i => by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  by_cases hi : i = l
  · subst hi
    obtain ⟨a, b⟩ := h.low
    have : ρ - 2 * ((palette col).card : ℝ) - 21 / 10 ≤ (y i).2 ∧ (y i).2 ≤ ρ := by
      rcases h.way with ⟨-, c, d⟩ | ⟨-, -, c, d⟩
      · exact ⟨c, d.trans b⟩
      · rw [c]; exact ⟨a, b⟩
    constructor <;> rw [abs_le] <;> constructor <;> linarith [this.1, this.2]
  · obtain ⟨⟨a, b⟩, d, d'⟩ := h.foll i hi
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **From the middle column**, for odd `n`, in `N + 4` epochs: the leader is far (then `SevenRowRest.far_ends` applies), or the
start is over, or, before two epochs are over, all robots are on one height while an old target of a follower is pending. -/
theorem column_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ} {l : Fin w.1.n}
    (hl : Leads (placesAt r α c s) 0 l) (h : Column w.1.col (placesAt r α c s) (aimsAt r α c s) ρ l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (2 + (N + 2)) s T) :
    (∃ t, s ≤ t ∧ t ≤ T ∧ Far (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) (ρ - 1 / 10) ρ) ∨
    (∃ t, s ≤ t ∧ t ≤ T ∧ Over r α c t ∧ Close (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ) ∨
    ∃ t, s ≤ t ∧ t ≤ T ∧ (∀ u, r.EpochsBetween 2 s u → t < u) ∧ Halted r α c ρ t := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hcon
  push Not at hcon
  obtain ⟨noFar, noOver, noHalt⟩ := hcon
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have h2' := two_foll h2 w.2.2.2 l
  have hlook : ∀ v, s ≤ v → ∀ i, r.Looks v i → aimsAt r α c v i = placesAt r α c v i := fun v hv i hk =>
    ((SevenOver.unit_event hδ hr hn h2 (fr v hv)).2.2 i hk).2.1
  -- as long as the leader is on the column, its view is not good
  have blind : ∀ t, s ≤ t → t ≤ T → Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l →
      (∀ v, s ≤ v → v < t → Next w.1.col (δ / α) l (placesAt r α c v) (aimsAt r α c v) (placesAt r α c (v + 1)) (aimsAt r α c (v + 1))) →
      aimsAt r α c t l = placesAt r α c t l → ¬ Sees r α c t l := by
    intro t ht htT hC hnx hy hS
    have lev := sees_level ho hn (hc t ht) (hl₀ t ht) hC.mid h2' hC.band hS
    have lev' : ∀ f, (placesAt r α c t f).2 = (placesAt r α c t l).2 := fun f => by
      by_cases hf : f = l
      · rw [hf]
      · exact lev f hf
    by_cases hall : ∀ f, (aimsAt r α c t f).2 = (placesAt r α c t f).2
    · refine noOver t ht htT (.inl (coming_clean hn h2 (fr t ht) (H := (placesAt r α c t l).2) ⟨fun f _ => ?_, fun b l' hl' => ?_⟩
        fun b l' hl' => ?_)) hC.close
      · exact ⟨lev' f, (hall f).trans (lev' f)⟩
      · obtain rfl := (base_odd ho).1 hl'.1
        obtain rfl := lead_one hn (hc t ht) hl' (hl₀ t ht)
        rw [hy, hC.mid, offs_self]
        refine ⟨⟨le_rfl, le_rfl, by norm_num⟩, ⟨by ring, by ring⟩, fun _ => by rw [mul_zero]⟩
      · obtain rfl := (base_odd ho).1 hl'.1
        obtain rfl := lead_one hn (hc t ht) hl' (hl₀ t ht)
        exact hC.mid
    · push Not at hall
      refine noHalt t ht htT (fun u hu => ?_) ⟨l, hl₀ t ht, hC.mid, hy, lev', fun f hf =>
        ⟨(hC.foll f hf).1, (hC.foll f hf).2, hC.down f hf⟩, hall⟩
      by_contra hut
      obtain ⟨-, held⟩ := settles ho hn hc hl₀ hu (not_lt.1 hut) hlook hnx
      obtain ⟨f, hf⟩ := hall
      have hfl : f ≠ l := fun h' => hf (by rw [h', hy])
      obtain ⟨g, -, -, hB⟩ := held f hfl
      rw [lev' g, lev' f] at hB
      refine hf ?_
      rw [lev' f]
      rcases hB with ⟨a, b⟩ | ⟨a, b⟩ <;> exact le_antisymm (by assumption) (by assumption)
  have key : ∀ t, s ≤ t → t ≤ T → Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l ∧
      ∀ v, s ≤ v → v < t → Next w.1.col (δ / α) l (placesAt r α c v) (aimsAt r α c v) (placesAt r α c (v + 1)) (aimsAt r α c (v + 1)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, fun v a b => by omega⟩
    | succ t ht ih =>
      intro htT
      obtain ⟨hC, hnx⟩ := ih (by omega)
      have hx := (column_event hδ hr ho hn h2 (fr t ht) (hl₀ t ht) hC (blind t ht (by omega) hC hnx)).1
      refine ⟨(next_column ho hn (hc t ht) (hc (t + 1) (by omega)) (hl₀ t ht) hC hx).resolve_right
        (noFar (t + 1) (by omega) htT), fun v a b => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
      · exact hnx v a b
      · exact hx
  have nx : ∀ v, s ≤ v → v < T → Next w.1.col (δ / α) l (placesAt r α c v) (aimsAt r α c v) (placesAt r α c (v + 1)) (aimsAt r α c (v + 1)) :=
    fun v a b => (key (v + 1) (by omega) b).2 v a (by omega)
  have col' : ∀ t, s ≤ t → t ≤ T → Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l := fun t a b => (key t a b).1
  have look : ∀ t, s ≤ t → t ≤ T → r.Looks t l → aimsAt r α c t l = placesAt r α c t l ∧
      LeadLook κ (δ / α) (placesAt r α c t) (aimsAt r α c (t + 1)) l := fun t ht htT hk =>
    (column_event hδ hr ho hn h2 (fr t ht) (hl₀ t ht) (col' t ht htT) (blind t ht htT (col' t ht htT) (key t ht htT).2)).2 hk
  obtain ⟨A, hA, hAT⟩ := epochs_add 2 hT
  obtain ⟨B, hB, hBT⟩ := epochs_add N hAT
  have sA := epochs_le hA
  have AB := epochs_le hB
  have BT := epochs_le hBT
  -- a leader that is deep before the last two epochs leaves the column
  have shallow : ∀ t, s ≤ t → t ≤ B → ¬ Deep κ (placesAt r α c t) (aimsAt r α c t) l := by
    intro t ht htB hd
    obtain ⟨v, hv, v', hv', hvT⟩ := hBT
    have hvT : v' ≤ T := hvT
    have := hv.1
    have := hv'.1
    obtain ⟨a, b, sa, ab, bv, hk, -⟩ := hv.2 l
    obtain ⟨a', b', sa', ab', bv', hk', -⟩ := hv'.2 l
    have da : Deep κ (placesAt r α c a) (aimsAt r α c a) l :=
      carry (S := fun t => Deep κ (placesAt r α c t) (aimsAt r α c t) l) (by omega) hd fun z hz hza hS =>
        next_deep (col' z (by omega) (by omega)) (nx z (by omega) (by omega)) hS
    obtain ⟨y1, y2⟩ := look a (by omega) (by omega) hk
    have t1 := deep_look (col' a (by omega) (by omega)) da y1 y2
    have t2 : (aimsAt r α c a' l).1 ≠ 0 :=
      carry (S := fun t => (aimsAt r α c t l).1 ≠ 0) (a := a + 1) (by omega) t1 fun z hz hza hS =>
        next_turn (col' z (by omega) (by omega)) (nx z (by omega) (by omega)) hS
    exact t2 (by rw [(look a' (by omega) (by omega) hk').1]; exact (col' a' (by omega) (by omega)).mid)
  have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
  have m1 := min_le_left (δ / α) (1 / 10)
  -- the new target of the leader is lower by a least move
  have fall : ∀ t, A ≤ t → t < B → LeadLook κ (δ / α) (placesAt r α c t) (aimsAt r α c (t + 1)) l →
      (∀ j, j ≠ l → aimsAt r α c (t + 1) j = aimsAt r α c t j) → placesAt r α c (t + 1) = placesAt r α c t →
      (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 - δ / α := by
    intro t hAt htB hL hne hp
    obtain ⟨W, -, hmin, ⟨-, a, -⟩ | ⟨-, -, -, a | a⟩⟩ := hL
    · exact absurd (.inl a) (shallow (t + 1) (by omega) (by omega))
    · refine absurd (.inr ⟨W, fun f hf => ?_, by linarith⟩) (shallow (t + 1) (by omega) (by omega))
      rw [hp, hne f hf]
      refine ⟨hmin f hf, ?_⟩
      obtain ⟨-, held⟩ := settles ho hn hc hl₀ hA hAt hlook fun v a b => nx v a (by omega)
      obtain ⟨g, -, hg, ⟨b1, -⟩ | ⟨b1, -⟩⟩ := held f hf
      · exact (hmin f hf).trans b1
      · exact (hmin g hg).trans b1
    · exact a
  have flat : ∀ t, s ≤ t → t ≤ B → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 := fun t ht htB => by
    rcases (col' t ht (by omega)).way with ⟨-, -, a⟩ | ⟨a, -⟩
    · exact a
    · exact absurd (.inl a) (shallow t ht htB)
  have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
    (X := fun t => (placesAt r α c t l).2 - (ρ - 2 * κ - 3)) (Y := fun t => (aimsAt r α c t l).2 - (ρ - 2 * κ - 3)) N hB
    (fun t h1 h3 => by
      have ht : s ≤ t := by omega
      show (aimsAt r α c (t + 1) l).2 - (ρ - 2 * κ - 3) ≤ (aimsAt r α c t l).2 - (ρ - 2 * κ - 3) ∧
        (placesAt r α c (t + 1) l).2 - (ρ - 2 * κ - 3) ≤ max ((placesAt r α c t l).2 - (ρ - 2 * κ - 3)) ((aimsAt r α c t l).2 - (ρ - 2 * κ - 3))
      rcases nx t ht (by omega) with ⟨e1, i, β, b0, b1, hi, hne⟩ | ⟨e1, i, hyi, hne, ⟨hi, -⟩ | ⟨rfl, hL⟩⟩
      · rw [e1]
        refine ⟨le_rfl, ?_⟩
        by_cases hli : l = i
        · subst hli
          rw [hi, part_snd]
          exact le_trans (le_of_eq (by ring)) (part_le_max b0 b1)
        · rw [hne l hli]; exact le_max_left _ _
      · rw [hne l (Ne.symm hi), e1]
        exact ⟨le_rfl, le_max_left _ _⟩
      · have := fall t h1 h3 hL hne e1
        rw [hyi, e1]
        exact ⟨by linarith, le_max_left _ _⟩)
    (fun t h1 h3 => ⟨fun hk => by
      have ht : s ≤ t := by omega
      have hE := (SevenOver.unit_event hδ hr hn h2 (fr t ht)).2.2 l hk
      have := fall t h1 h3 (look t ht (by omega) hk).2 hE.2.2.1 hE.1
      exact le_max_of_le_right (by show (aimsAt r α c (t + 1) l).2 - _ ≤ (placesAt r α c t l).2 - _ - _; linarith),
      fun hk => by simp only [completes_aims hk]⟩)
  have cA := col' A sA (by omega)
  have cB := (col' B (by omega) BT).low.1
  have fA := flat A sA AB
  have b1 : max ((placesAt r α c A l).2 - (ρ - 2 * κ - 3)) ((aimsAt r α c A l).2 - (ρ - 2 * κ - 3)) - N * min (δ / α) (1 / 10) ≤ 0 := by
    rw [sub_nonpos]
    have := cA.low.2
    exact (max_le (by linarith) (by linarith)).trans hN
  rw [max_eq_left b1] at f
  have f := (le_max_left _ _).trans f
  have cB : ρ - 2 * (κ : ℝ) - 21 / 10 ≤ (placesAt r α c B l).2 := cB
  linarith

end runs

/-! ## What is left of `CalledEnds` -/

section final

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **First rest**, STATED ONLY: for odd `n`, from a level row with old targets of followers and the leader at rest on its base
(`Halted`) the start is over in time, near the row `ρ`. -/
def LevelEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → Halted r α c ρ s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ

/-- **Second rest**, STATED ONLY: `CalledEnds` for a leader that rests **off** the middle column and has a good *Look*. -/
def SideEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → Dropped r α c ρ s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    (∃ l, Leads (placesAt r α c s) 0 l ∧ (placesAt r α c s l).1 ≠ 0 ∧ ∃ t, s ≤ t ∧ t < T ∧ SevenRowRest.Good r α c t l) →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ

/-- A dropped row with the leader on its base is a break on the middle column. -/
theorem column_of_dropped (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {ρ : ℝ} {s : ℕ} {l : Fin w.1.n}
    (hc : Cells (placesAt r α c s) e) (hl : Leads (placesAt r α c s) 0 l) (h0 : (placesAt r α c s l).1 = 0)
    (h : Dropped r α c ρ s) : Column w.1.col (placesAt r α c s) (aimsAt r α c s) ρ l := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have e1 := (h.2 l hl).1
  have e2 := (h.1.lead l hl).1
  refine ⟨h0, by rw [e2]; constructor <;> linarith, fun f hf => ?_, fun f hf => .inr ?_, .inl ?_⟩
  · obtain ⟨a, a1, a2⟩ := h.1.foll f ((inner_ne ho hn hc hl).2 hf)
    exact ⟨⟨a.trans a1, a2⟩, a, a1.trans a2⟩
  · exact (h.1.foll f ((inner_ne ho hn hc hl).2 hf)).2.1
  · rw [e1]
    exact ⟨h0, by rw [e2]; linarith, le_rfl⟩

/-- **The common case, the old target is the middle itself**, for odd `n`, in `C = 95` times `epochs` epochs: the start is over
near the row, or, before two epochs are over, all robots are on one height while an old target of a follower is pending. -/
theorem middle_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ} {l : Fin w.1.n}
    (hl : Leads (placesAt r α c s) 0 l) (h0 : (placesAt r α c s l).1 = 0) (h : Dropped r α c ρ s)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (95 * epochs δ w.1) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ) ∨
    ∃ t, s ≤ t ∧ t ≤ T ∧ (∀ u, r.EpochsBetween 2 s u → t < u) ∧ Halted r α c ρ t := by
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 hn hsp
  set N := 30 * epochs δ w.1 with hNd
  obtain ⟨A, hA, hAT⟩ := epochs_add (2 + (N + 2)) (epochs_fewer hT (a' := 2 + (N + 2) + (1 + N + N)) (by omega))
  have AT := epochs_le hAT
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  rcases column_ends hδ hr ho hn h2 hFr hl (column_of_dropped ho hn (hc s le_rfl) hl h0 h) hN hA with
    ⟨t, st, tA, hF⟩ | ⟨t, st, tA, hO, hC⟩ | ⟨t, st, tA, hu, hH⟩
  · left
    obtain ⟨u, tu, uT, h4, h5⟩ := SevenRowRest.far_ends hδ hr ho hn h2 (N := N) (p2_frame δ hδ w r hr hn h2 α c s hFr t st)
      (by linarith) hF hN (epochs_earlier tA hAT)
    exact ⟨u, by omega, uT, .inr (.inl h4), h5.close ho hn (hc u (by omega))⟩
  · exact .inl ⟨t, st, by omega, hO, hC⟩
  · exact .inr ⟨t, st, by omega, hu, hH⟩

/-- **`CalledEnds` from the two rests.** -/
theorem calledEnds_of (h : LevelEnds) (h' : SideEnds) : CalledEnds := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨95 + C + C', fun δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp T hT hCa => ?_⟩
  obtain ⟨l, hl, hCa⟩ := hCa
  by_cases h0 : (placesAt r α c s l).1 = 0
  · have e1 : 95 * epochs δ w.1 + C * epochs δ w.1 ≤ (95 + C + C') * epochs δ w.1 := by nlinarith
    obtain ⟨A, hA, hAT⟩ := epochs_add (95 * epochs δ w.1) (epochs_fewer hT e1)
    have AT := epochs_le hAT
    rcases middle_ends hδ hr ho hn h2 hFr hl h0 hD hsp hA with ⟨u, su, uA, hO, hC⟩ | ⟨t, st, tA, -, hH⟩
    · exact ⟨u, su, by omega, hO, hC⟩
    · obtain ⟨u, tu, uT, hO, hC⟩ := h δ hδ w hn ho h2 r hr α c ρ t (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hH hsp T
        (epochs_earlier tA hAT)
      exact ⟨u, by omega, uT, hO, hC⟩
  · exact h' δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
      ⟨l, hl, h0, hCa.resolve_left h0⟩

/-- **`RowOver` for all odd `n` from the two rests.** -/
theorem rowOver_odd_of (h : LevelEnds) (h' : SideEnds) : SevenRowRest.RowOverFor Odd :=
  SevenRowRest.rowOver_odd_of (calledEnds_of h h')

end final

end SevenCalledEnds

end
