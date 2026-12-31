module

public import MobilityMatters.Survey.Separation.Async.SevenLastInside
public import MobilityMatters.Survey.Separation.Async.SevenLateSignals

@[expose] public section

/-!
# Even teams, after a bad look from strictly inside: no hypothesis on the stretch until each half has at most one follower at rest on the level

Hub task 7635, after 7577 (`SevenLastInside.lean`) and 7624 (`SevenLastCaseOne.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong,
and no survey row is booked.  **This does not close the task**: it settles its items (1) and (2) in full and item (3) only in part.

Changed by hub task 7657: the invariant `Inv` no longer asks that `g` is below `R`; `g` may be on `R`, and may go up while place and target are at most `1/4` below `R` (`TopNear`), as after a
lift (`SevenLastCaseOne.Climbing`).  So the main result also starts from the invariants at one time (`pair_lost_of`).  The statements from `Sent` are the same as before.

`SevenLastInside.below_of_sent_ends` starts from the state `SevenLastLeft.Sent` and assumes four things of the whole stretch after it: `k₀` and `k₁` stay on `R`; `g` stays below `R`; `g`
stays within `1/4` of `R` or of its row; and the band.  Here the last three are **proved or not needed** (`g` below `R`: `gl_next`), for both orders of the two ranks, from `Sent`, `Base8`, `Nest` and `l'` strictly inside its base.
The first one is weakened to: *some* two followers of *one* half rest on `R`, not always the same two.

## Results

1. **`Spot.lead`, `Spot.foll`, `Spot.final`**: what one look reads while two followers of one half are on `R`.  A good view of a leader is a service under `R`, never another level and
   never a final phase.  A follower that moves is called under `R`, by a leader at a signal point for it, and the nearer followers of its half are on their rows.  One exception is left
   (`Spot.late`): the rank of `a` is `1`, all leaders are on their base columns, and a follower of the half of `l'` about `1` below `R` takes the colour of `g` for its own.  It then stays
   about `1` below `R`.  The gate of a follower allows every colour of the leaders and of the follower itself; `Shown` is such a view.
2. **`Stage`, `Apart`**: why no final phase is read, also when `g` is about `1` below `R` and has the greater rank (item (2), the case with its own argument).  It would need `l'` on its base
   column at a certain height.  But as long as no follower is on its row, `l'` is strictly inside and below `R`, or more than `3/4` above some follower, or `2` below `R`, or a follower of its
   half is `3/4` below `R`.  `Stage` has one more alternative, `l` strictly inside and below `R`; `Apart` does not use it, `SevenLastStart` does.
3. **`Inv`, `inv_next`**: the invariant, places and targets, and that every event keeps it.  Its first field is the band (item (1)): followers from `R - 5/2` to `R`; the leaders are from
   `R - 17/2` to `R`.  Wrong old targets are allowed (`fall`, `mid`).  `mid`: a follower of the other half between its row and `R` holds its leader out, so that it cannot take a last signal.
4. **`inv_of_sent`**: `Sent` with `l'` strictly inside gives `Inv`.
5. **`Stretch.returns`, `Stretch.bad_in`, `Stretch.good_in`, `Stretch.ends`**: the count of `SevenLastInside`, with `Inv` in place of its hypotheses `Held`, `Steady` and `Band`.
6. **`win_next`**: a leader that goes outside ends the start in `N + 2` epochs (`out_rest_ends`: a leader outside, not above `R`, and one follower at rest on `R`).
7. **`pair_lost`**, the main result: from `Sent` with `l'` strictly inside, within `n (2 N' + 29)` epochs there is an event, just after which **no two followers of one half rest on `R`**, or the
   start is over.  Up to this event `Inv` holds and no leader is outside.  Nothing is assumed of the stretch.
8. **`rest_ends`**: `below_of_sent_ends` with only `k₀` and `k₁` at rest on `R` left as a hypothesis on the stretch.

## Status

`Cast` names the robots: an admitted run of an even team with its two leaders (`Duo`), `n ≥ 8`, `g` the nearest follower of the half of `b` and the only one that has not the colour `a`, two
colours.  `Opn`: the start is not over up to `T`.  `Within`: no leader is outside.  `Pair`: two followers of one half rest on `R`, place and target.

| Statement | Hypotheses | Status |
|---|---|---|
| `svc_foll`, `reach_ge` | a view `Shown` that is a service; the colour of the follower shown right (`svc_foll`) | PROVED here |
| `svc_level` | `Team`; `Two` (two followers of one half on `R`), their colours shown right; a leader not above `R`; a service | PROVED here |
| `fin_level` | `Team`, `n` even; `Two`, both of colour `a`, shown right; a final phase | PROVED here |
| `gate` | `Team`; no `WaitX`, no `HomeX`; one look of a follower | PROVED here |
| `Spot.two_col` | `Spot`; `Two`; `g` below `R` | PROVED here |
| `Spot.final` | `Spot`; `Two`, both of colour `a`, both not `i`; all followers but `i` shown right; `hm`: every place `c j` is in the palette of `col`; a final phase | PROVED here |
| `Spot.late` | `Spot`; `Two`, both of colour `a`, both not `i`; `i` at most `R - 3/4`; `SevenLastFalls.Views` of `i`; `0 ≤ γ ≤ 1`; `z` at height `(x i).2 + γ * (row X (rk (palette col) a') + s - (x i).2)` with `\|s\| ≤ 1/4` | PROVED here |
| `Spot.called` | `Spot`; `Two`, both not `i`; all followers but `i` shown right; a service; `1 ≤ q ≤ (palette col).card`; a leader at a signal point for `i` under some level `Ξ`; `hr`: every other follower of the half of `i` is at level `Ξ` or on its row | PROVED here |
| `Spot.foll` | `Spot`; `Two`, both of colour `a`, both not `i`; no `WaitX`, no `HomeX`; one look of the follower `i` | PROVED here |
| `Spot.lead` | `Spot`; `Two`, both of colour `a`; `p` leads; a good view of `p` for the second part | PROVED here |
| `Inv.spot` | `Inv`, `Cast`, `Within` at `t` | PROVED here |
| `Cast.pair_col`, `Pair.two` | `Cast`; two followers of one colour, or `Pair` at `t` | PROVED here |
| `Inv.foll` | `Inv`, `Cast`, `Within` at `t ≤ T`; `Opn`; `Pair` at `t + 1`; a look of a follower | PROVED here |
| `Inv.good` | `Inv`, `Cast`, `Within`, `Pair` at `t`; a good look of a leader | PROVED here |
| `low_bad`, `Inv.bad_low`, `Inv.bad` | `Inv` (or the band), `Cast`, `Within` at `t ≤ T`; `Opn`; a bad look of a leader | PROVED here |
| `inv_next` and the lemmas of its section | `Inv`, `Cast`, `Within` at `t ≤ T`; `Opn`; `Pair` at `t` and `t + 1` (some need only one of the two); `gl_next` also `g` below `R` at `t`, place and target | PROVED here, one event |
| `Stretch.*` | `Stretch` on `[s, T]`: `Cast`, `Opn`, and `Inv`, `Within`, `Pair` at every time | PROVED here, over time |
| `Stretch.ends` | `Stretch`; `20 + 2 δ/α ≤ N δ/α`; `n (2 N + 29)` epochs | PROVED here, over time |
| `cast_of` | `Base8`, `Nest`, `Team` at `s` | PROVED here |
| `inv_of_sent` | `Sent`, `Base8`, `Nest` at `s`; `Z` is the signal point for `g`; `l'` strictly inside at `s` | PROVED here |
| `out_rest_ends` | `Opn`, `Low`, the size of `N`; `l'` outside and not above `R`, place and target; a follower at rest on `R`; `N + 2` epochs | PROVED here, over time |
| `win_next` | `Cast`, `Opn`, `Low`, the size of `N`; `Within` at `t`; `Inv` and `Pair` at `t + 1`; `N + 2` epochs after `t + 1` | PROVED here, over time |
| `pair_lost_of` | `Base8`; `Within`, `Cast`, `Inv`, `Pair` at `s`; the sizes and epochs of `pair_lost` | PROVED here, over time; **no hypothesis on the stretch** |
| `pair_lost` | the hypotheses of `inv_of_sent`; `20 + 2 δ/α ≤ N' δ/α`; `n (2 N' + 29)` epochs from `s` to `T'`, and `N + 2` more up to `T` | PROVED here, over time; **no hypothesis on the stretch** |
| `rest_ends` | the same, and `k₀`, `k₁` at rest on `R` up to `T'` | PROVED here, over time |
| What follows once each half has at most one follower at rest on `R` (the rest of item (3)) | | not here; PROVED in `SevenLastPairLost` |
| All followers on their rows or lower, with wrong old targets, up to the final phase | | not here; PROVED in `SevenLastDown` |
| `Sent` with `l'` strictly inside: the start is over in a number of epochs that depends only on the parameters (item (4)) | | not here; PROVED in `SevenLastDown` |
| (B) and `Climbing` of `SevenLastCaseOne` | | not here; PROVED in `SevenLastStart` |

No simulation was run for this file.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastBadInside

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenOver (HomeX WaitX)
open SevenLooseHalt (inner_of)
open SevenLastFalls (look_read)
open SevenLooseBreak (Opn)
open SevenLastMono (team_in no_home_in)
open SevenRowGroups (Fol sg fol_iff at_col)
open SevenSeenService (serve_of foll_look halfOf)
open SevenGoodViews (Half away cross cross_self cross_base cross_mix cross_ray cross_far cross_down cross_down_lt far_of_cross polar)
open SevenLastInside (sg_eq half_of of_half good_ray nearest mix_le GoodAt BadAt Chain Band)

/-! ## Places: which views are sound -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R X v ρ : ℝ} {p k k' i j f g l l' : Fin n} {a : Fin m} {z : ℝ × ℝ}
  {c : Fin n → Fin m}

/-- The view with the heights lowered by `v` and the colours `c`. -/
def Shown (x : Fin n → ℝ × ℝ) (c : Fin n → Fin m) (v : ℝ) : GridView m := Finset.univ.image fun j => (((x j).1, (x j).2 - v), c j)

theorem Shown.mem (j : Fin n) : (((x j).1, (x j).2 - v), c j) ∈ Shown x c v := Finset.mem_image_of_mem _ (Finset.mem_univ j)

theorem Shown.ex {q : (ℝ × ℝ) × Fin m} (h : q ∈ Shown x c v) : ∃ j, q = (((x j).1, (x j).2 - v), c j) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨j, rfl⟩

/-- `k` and `k'` are two followers of one half, both on `R`. -/
structure Two (x : Fin n → ℝ × ℝ) (R : ℝ) (k k' : Fin n) : Prop where
  ne : k ≠ k'
  fk : Foll n (x k).1
  fk' : Foll n (x k').1
  half : ∃ β, Base n β ∧ Own β (x k).1 ∧ Own β (x k').1
  rk : (x k).2 = R
  rk' : (x k').2 = R

theorem rank_ge (col : Fin n → Fin m) (f : Fin n) : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)

theorem sigOf_eq (h : (x p).1 = (sigOf n (palette col) β X (((x f).1, (x f).2 - v), col f)).1)
    (h' : (x p).2 - v = (sigOf n (palette col) β X (((x f).1, (x f).2 - v), col f)).2) : x p = signalFor col x β (X + v) f := by
  refine Prod.ext h ?_
  have h6 : (x p).2 - v = X - Real.sin (ang n (palette col).card β (x f).1 (rk (palette col) (col f))) / 3 := h'
  show (x p).2 = X + v - Real.sin (ang n (palette col).card β (x f).1 (rk (palette col) (col f))) / 3
  linarith

/-- In a service under `X` a leader is at most `1/3` below the level. -/
theorem reach_ge {q : ℝ × ℝ} (h : Reach n (palette col) (Shown x c v) β X q) : X - 1 / 3 ≤ q.2 := by
  rcases h with rfl | ⟨q', -, -, -, ⟨s, s0, s1, -, h2⟩, -⟩
  · simp only; linarith
  · have h3 : (sigOf n (palette col) β X q').2 - X = - (Real.sin (ang n (palette col).card β q'.1.1 (rk (palette col) q'.2)) / 3) := by
      show X - Real.sin (ang n (palette col).card β q'.1.1 (rk (palette col) q'.2)) / 3 - X = _
      ring
    rw [h3] at h2
    have := Real.sin_le_one (ang n (palette col).card β q'.1.1 (rk (palette col) q'.2))
    nlinarith

/-- **What a service view says of a follower `f`** whose colour is shown right. -/
theorem svc_foll (hc : c f = col f) (hf : Foll n (x f).1) (hI : InService n (palette col) (Shown x c v) X) :
    (x f).2 = X + v ∨ (x f).2 = rowOf col (X + v) f ∨ ∃ β p, Leads x β p ∧ Own β (x f).1 ∧ x p = signalFor col x β (X + v) f ∧ rowOf col (X + v) f < (x f).2 ∧ (x f).2 < X + v := by
  rcases hI.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨β, hβ, ho, ⟨h3, h4⟩, q, hq, hw, h5⟩
  · have h1 : (x f).2 - v = X := h1
    exact .inl (by linarith)
  · have h1 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h1
    refine .inr (.inl ?_)
    show (x f).2 = X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)
    rw [← hc]; linarith
  · obtain ⟨p, rfl⟩ := Shown.ex hq
    have h3 : X - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 - v := h3
    have h4 : (x f).2 - v < X := h4
    rw [hc] at h3 h5
    refine .inr (.inr ⟨β, p, ⟨hβ, hw⟩, ho, sigOf_eq (by have := congrArg Prod.fst h5; exact this) (by have := congrArg Prod.snd h5; exact this), ?_, by linarith⟩)
    show X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2) < (x f).2
    linarith

/-- **Two followers of one half on `R` fix the level of a service.** -/
theorem svc_level (h : Team x col e) (W : Two x R k k') (hk : c k = col k) (hk' : c k' = col k') (hp : Leads x β p) (low : (x p).2 ≤ R)
    (hI : InService n (palette col) (Shown x c v) X) : X + v = R := by
  have h1 := reach_ge (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
  have h1 : X - 1 / 3 ≤ (x p).2 - v := h1
  obtain ⟨b₀, hb₀, o, o'⟩ := W.half
  have key : ∀ {f}, c f = col f → Foll n (x f).1 → Own b₀ (x f).1 → (x f).2 = R → X + v = R ∨ ∃ q, Leads x b₀ q ∧ x q = signalFor col x b₀ (X + v) f := fun {f} hc hf ho hr => by
    have := rank_ge col f
    rcases svc_foll hc hf hI with h2 | h2 | ⟨β', q, hq, oq, h3, -⟩
    · exact .inl (by rw [← h2, hr])
    · exfalso
      rw [hr] at h2; unfold rowOf row at h2; linarith
    · obtain rfl := own_unique hq.1 hb₀ (h.onCol hf) oq ho
      exact .inr ⟨q, hq, h3⟩
  rcases key hk W.fk o W.rk with h2 | ⟨q, hq, e1⟩
  · exact h2
  rcases key hk' W.fk' o' W.rk' with h2 | ⟨q', hq', e2⟩
  · exact h2
  obtain rfl := h.lead_one hq hq'
  exact absurd (h.signal_inj (Ξ := X + v) hb₀ W.fk o W.fk' o' zero_le_one le_rfl (by rw [onWay_one, ← e1, e2])).2 W.ne

/-- **Two followers of one half and one colour on `R` fix the level of a final phase.** -/
theorem fin_level (h : Team x col e) (ho : ¬ Odd n) (W : Two x R k k') (hk : c k = col k) (hk' : c k' = col k') (ck : col k = a) (ck' : col k' = a)
    (hF : InFinal n (palette col) (Shown x c v) X) : X + v = R + rk (palette col) a + 1 / 2 := by
  have o0 : off (palette col) X (((x k).1, (x k).2 - v), c k) = R + rk (palette col) a + 1 / 2 - (X + v) := by
    unfold off row; rw [hk, ck]; simp only; rw [W.rk]; ring
  have o1 : off (palette col) X (((x k').1, (x k').2 - v), c k') = R + rk (palette col) a + 1 / 2 - (X + v) := by
    unfold off row; rw [hk', ck']; simp only; rw [W.rk']; ring
  by_contra hne
  have G : R + rk (palette col) a + 1 / 2 - (X + v) ≠ 0 := fun h' => hne (by linarith)
  obtain ⟨β₁, -, -, -, -, B1, c1, t1⟩ := ((hF.1 _ (Shown.mem k) W.fk).2 (by rw [o0]; exact G)).2.1
  obtain ⟨β₂, -, -, -, -, B2, c2, t2⟩ := ((hF.1 _ (Shown.mem k') W.fk').2 (by rw [o1]; exact G)).2.1
  rw [o0] at t1
  rw [o1] at t2
  obtain ⟨b₀, hb₀, o, o'⟩ := W.half
  have eb : β₁ = β₂ := by
    rcases t1 with ⟨s0, t0⟩ | ⟨s0, t0⟩ <;> rcases t2 with ⟨s1, t1⟩ | ⟨s1, t1⟩
    · exact (own_unique B1 hb₀ (h.onCol W.fk) t0 o).trans (own_unique hb₀ B2 (h.onCol W.fk') o' t1)
    · linarith
    · linarith
    · by_contra hbb
      have o2 : Own β₂ (x k).1 := by
        by_contra o2
        exact hbb (not_own_one B1 B2 t0 o2)
      have := own_unique B2 hb₀ (h.onCol W.fk) o2 o
      exact t1 (this ▸ o')
  subst eb
  have d1 : |(x k).1 - β₁| ≤ |(x k').1 - β₁| := c1 _ (Shown.mem k') W.fk' (by show c k' = c k; rw [hk, hk', ck, ck'])
  have d2 : |(x k').1 - β₁| ≤ |(x k).1 - β₁| := c2 _ (Shown.mem k) W.fk (by show c k = c k'; rw [hk, hk', ck, ck'])
  exact W.ne (h.foll_inj W.fk W.fk' (dist_one ho B1 (h.onCol W.fk) (h.onCol W.fk') (le_antisymm d1 d2)))

/-- **What is kept while the start goes on**, places only: some follower is on its row or lower; or all followers of the half of `b` but `g` are on `R`, and the leader `l'` is strictly
inside and below `R`, or below `R` and more than `3/4` above some follower, or a follower of its half is `3/4` below `R`, or it is `2` below `R`; or the leader `l` is strictly inside and
below `R`. -/
def Stage (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' R : ℝ) (l l' g : Fin n) : Prop :=
  (∃ f, Foll n (x f).1 ∧ (x f).2 ≤ rowOf col R f) ∨ ((∀ f, Foll n (x f).1 → Own b (x f).1 → f ≠ g → (x f).2 = R) ∧
    ((offs b' (x l').1 < 0 ∧ (x l').2 < R) ∨ ((x l').2 < R ∧ ∃ f, Foll n (x f).1 ∧ (x f).2 < (x l').2 - 3 / 4) ∨
      (∃ f, Foll n (x f).1 ∧ Own b' (x f).1 ∧ (x f).2 ≤ R - 3 / 4) ∨ (x l').2 ≤ R - 2 ∨ (offs b (x l).1 < 0 ∧ (x l).2 < R)))

/-- **The places of the start** after the signal to `g` was sent: two colours, `g` the only follower that has not the colour `a`; all robots at or below `R`.
`g` may be on `R`. -/
structure Spot (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g : Fin n) (a : Fin m) (R : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  n8 : 8 ≤ n
  ld : Leads x b l
  ld' : Leads x b' l'
  ne : b ≠ b'
  cg : col g ≠ a
  fg : Foll n (x g).1
  og : Own b (x g).1
  one : ∀ f, Foll n (x f).1 → f ≠ g → col f = a
  two : ∀ j, col j = a ∨ col j = col g
  mem : a ∈ palette col
  up : ∀ f, Foll n (x f).1 → (x f).2 ≤ R
  yl : (x l).2 ≤ R
  yl' : (x l').2 ≤ R
  st : Stage x col b b' R l l' g

/-- There are two ranks. -/
theorem ranks (hc : col g ≠ a) (two : ∀ j, col j = a ∨ col j = col g) (ha : a ∈ palette col) :
    (palette col).card = 2 ∧ ((rk (palette col) a = 1 ∧ rk (palette col) (col g) = 2) ∨ (rk (palette col) a = 2 ∧ rk (palette col) (col g) = 1)) := by
  have hP : palette col = {a, col g} := by
    ext d
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
      exact two j
    · rintro (rfl | rfl)
      · exact ha
      · exact mem_palette col g
  have hK : (palette col).card = 2 := by rw [hP]; exact Finset.card_pair (Ne.symm hc)
  have h1 := rk_pos ha
  have h2 := rk_pos (mem_palette col g)
  have h3 := rk_le (palette col) a
  have h4 := rk_le (palette col) (col g)
  have h5 : rk (palette col) a ≠ rk (palette col) (col g) := fun h => hc (rk_eq_of_mem ha (mem_palette col g) h).symm
  exact ⟨hK, by omega⟩

/-- **A follower that moves has an open gate**: a sound view with some own colour and some colours of the leaders. -/
theorem gate (h : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H)
    (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z = x i ∨ ∃ c : Fin n → Fin m, (∀ j, c j ∈ palette col) ∧ (∀ f, f ≠ i → Foll n (x f).1 → c f = col f) ∧
      ∃ X, InService n (palette col) (Shown x c (x i).2) X ∨ InFinal n (palette col) (Shown x c (x i).2) X := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨hG, -⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  right
  obtain ⟨d, hd, F, hF, -, X, hX⟩ := hG
  have eP : Paint n F (insert (((x i).1, (0 : ℝ)), d) Q) = Shown x (fun j => if Inner n (x j).1 then (if j = i then d else col j) else F ((x j).1, (x j).2 - (x i).2)) (x i).2 := by
    ext q
    unfold Paint Shown
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨q₀, h1, rfl⟩
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        simp only [ite_eq_left hu, ite_true, sub_self]
      · obtain ⟨j, ji, rfl⟩ := (hQ q₀).1 h1
        refine ⟨j, Finset.mem_univ _, ?_⟩
        simp only [ite_eq_right ji]; rfl
    · rintro ⟨j, -, rfl⟩
      by_cases ji : j = i
      · subst ji
        refine ⟨(((x j).1, (0 : ℝ)), d), Finset.mem_insert_self _ _, ?_⟩
        simp only [ite_eq_left hu, ite_true, sub_self]
      · refine ⟨(lower (x i).2 x j, col j), Finset.mem_insert_of_mem (hQ.mem ji), ?_⟩
        simp only [ite_eq_right ji]; rfl
  rw [eP] at hX
  refine ⟨_, fun j => ?_, fun f fi hf => ?_, X, hX⟩
  · split_ifs
    · exact hd
    · exact mem_palette col j
    · exact hF _
  · simp only [ite_eq_left (inner_of h hf), ite_eq_right fi]

/-- Two followers of a half besides `i`, from a team of even size `n ≥ 8`. -/
theorem others_of (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n) (hb : Base n β) (i : Fin n) : ∃ f f', f ≠ f' ∧ f ≠ i ∧ f' ≠ i ∧ (Foll n (x f).1 ∧ Own β (x f).1) ∧ Foll n (x f').1 ∧ Own β (x f').1 := by
  have h3 := SevenLateSignals.half_three h ho hn hb
  have h2 : 1 < ((halfOf x β).erase i).card := by
    have := Finset.pred_card_le_card_erase (s := halfOf x β) (a := i); omega
  obtain ⟨f, hf, f', hf', ne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hf
  obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hf'
  exact ⟨f, f', ne, h4, h6, (Finset.mem_filter.1 h5).2, (Finset.mem_filter.1 h7).2⟩

namespace Spot

variable (S : Spot x col e b b' l l' g a R)

include S

theorem rk2 : (palette col).card = 2 ∧ ((rk (palette col) a = 1 ∧ rk (palette col) (col g) = 2) ∨ (rk (palette col) a = 2 ∧ rk (palette col) (col g) = 1)) :=
  ranks S.cg S.two S.mem

theorem mem_two {d : Fin m} (h : d ∈ palette col) : d = a ∨ d = col g := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact S.two j

theorem not_own' : ¬ Own b' (x g).1 := fun h => S.ne (own_unique S.ld.1 S.ld'.1 (S.tm.onCol S.fg) S.og h)

/-- Two followers on `R` have the colour `a`, if `g` is below `R`. -/
theorem two_col (gl : (x g).2 < R) (W : Two x R k k') : col k = a ∧ col k' = a :=
  ⟨S.one k W.fk fun h => by rw [← h, W.rk] at gl; exact lt_irrefl _ gl, S.one k' W.fk' fun h => by rw [← h, W.rk'] at gl; exact lt_irrefl _ gl⟩

/-- **A final phase is seen by one follower only**: `i` has the colour `a`, belongs to the other half, takes the colour of `g` for its own and is about `1` below `R`; and then the leader
`l'` is on its base column. -/
theorem final (W : Two x R k k') (cc : col k = a ∧ col k' = a) (ki : k ≠ i) (ki' : k' ≠ i) (hc : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (hm : ∀ j, c j ∈ palette col)
    (hF : InFinal n (palette col) (Shown x c v) X) : i ≠ g ∧ Foll n (x i).1 ∧ Own b' (x i).1 ∧ (x i).2 ≤ R - 3 / 4 ∧ (x l').1 = b' := by
  obtain ⟨ck, ck'⟩ := cc
  have eX := fin_level S.tm S.even W (hc k ki W.fk) (hc k' ki' W.fk') ck ck' hF
  obtain ⟨hK, hr⟩ := S.rk2
  have hr : ((rk (palette col) a : ℝ) = 1 ∧ (rk (palette col) (col g) : ℝ) = 2) ∨ ((rk (palette col) a : ℝ) = 2 ∧ (rk (palette col) (col g) : ℝ) = 1) := by exact_mod_cast hr
  have ht : ∀ f, Foll n (x f).1 → |(x f).2 - R - rk (palette col) a + rk (palette col) (c f)| ≤ 1 / 4 := fun f hf => by
    have h1 : |(x f).2 - v - row X (rk (palette col) (c f))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) hf).1
    have e1 : (x f).2 - R - rk (palette col) a + rk (palette col) (c f) = (x f).2 - v - row X (rk (palette col) (c f)) := by unfold row; linarith
    rw [e1]; exact h1
  have hh : ∀ f, Foll n (x f).1 → R - 5 / 4 ≤ (x f).2 := fun f hf => by
    have h1 := (abs_le.1 (ht f hf)).1
    rcases S.mem_two (hm f) with h2 | h2 <;> rw [h2] at h1 <;> rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at h1 <;> linarith
  have ha : ∀ f, Foll n (x f).1 → c f = a → R - 1 / 4 ≤ (x f).2 := fun f hf h2 => by
    have h1 := (abs_le.1 (ht f hf)).1
    rw [h2] at h1; linarith
  -- the leader `l'` is on its base column
  have P := hF.2 b' S.ld'.1 _ (Shown.mem l') S.ld'.2
  have hA : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos S.mem
  have yl := S.yl'
  have base : (x l').1 = b' := by
    rcases P with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨-, h1 | ⟨-, h1, -⟩⟩
    · exact h1
    · exact congrArg Prod.fst h1
    · exact h1
    · have h2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge h1
      exfalso; linarith
    · exact h1
  have dn : ¬ ∃ f, Foll n (x f).1 ∧ (x f).2 ≤ rowOf col R f := by
    rintro ⟨f, hf, h1⟩
    have := hh f hf
    have := rank_ge col f
    unfold rowOf row at h1; linarith
  obtain ⟨rest, T⟩ := S.st.resolve_left dn
  by_cases hi : Foll n (x i).1 ∧ i ≠ g ∧ c i = col g
  · obtain ⟨fi, ig, ci⟩ := hi
    have h1 := abs_le.1 (ht i fi)
    rw [ci] at h1
    have h2 := S.up i fi
    have h3 : (x i).2 ≤ R - 3 / 4 := by rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] at h1 <;> linarith [h1.1, h1.2]
    refine ⟨ig, fi, ?_, h3, base⟩
    by_contra ho
    have ob : Own b (x i).1 := by
      by_contra ho'; exact S.ne (not_own_one S.ld.1 S.ld'.1 ho' ho)
    linarith [rest i fi ob ig]
  exfalso
  have ca : ∀ f, Foll n (x f).1 → f ≠ g → c f = a := fun f hf hg => by
    by_cases h : f = i
    · subst h
      exact (S.mem_two (hm f)).resolve_right fun h' => hi ⟨hf, hg, h'⟩
    · rw [hc f h hf]; exact S.one f hf hg
  have low : (x l').2 < R ∧ ((∃ f, Foll n (x f).1 ∧ (x f).2 < (x l').2 - 3 / 4) ∨ (x l').2 ≤ R - 2) := by
    rcases T with ⟨h1, -⟩ | h1 | ⟨f, hf, ho, h1⟩ | h1 | ⟨h1, h2⟩
    · rw [base, SevenRowGroups.offs_base (SevenRowGroups.ne_zero S.tm.n5 S.even S.ld'.1)] at h1; exact absurd h1 (lt_irrefl _)
    · exact ⟨h1.1, .inl h1.2⟩
    · exfalso
      have fg : f ≠ g := fun h => S.not_own' (h ▸ ho)
      linarith [ha f hf (ca f hf fg)]
    · exact ⟨by linarith, .inr h1⟩
    · exfalso
      have bl : (x l).1 = b := by
        rcases hF.2 b S.ld.1 _ (Shown.mem l) S.ld.2 with ⟨-, h3, -⟩ | h3 | ⟨h3, -⟩ | ⟨-, h3 | ⟨-, h3, -⟩⟩
        · exact h3
        · exact congrArg Prod.fst h3
        · exact h3
        · have h4 : X - 1 / 3 ≤ (x l).2 - v := reach_ge h3
          exfalso; linarith
        · exact h3
      rw [bl, SevenRowGroups.offs_base (SevenRowGroups.ne_zero S.tm.n5 S.even S.ld.1)] at h1; exact absurd h1 (lt_irrefl _)
  obtain ⟨yR, T⟩ := low
  -- a height at or above the row of the shown colour of `l'` leaves one case
  have hgt : R + rk (palette col) a - rk (palette col) (c l') ≤ (x l').2 → c l' = col g ∧ (rk (palette col) a : ℝ) = 1 ∧ R - 1 ≤ (x l').2 ∧
      ∃ f, Foll n (x f).1 ∧ (x f).2 < (x l').2 - 3 / 4 := fun h1 => by
    rcases S.mem_two (hm l') with h2 | h2
    · rw [h2] at h1; exfalso; linarith
    rw [h2] at h1
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] at h1
    · refine ⟨h2, r1, by linarith, T.resolve_right fun h3 => by linarith⟩
    · exfalso; linarith
  rcases P with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -, q, hq, fq, cq, ⟨-, -, tq⟩, oq⟩ | ⟨al, h1 | ⟨h1, -, h2, -⟩⟩
  · have h1 : (x l').2 - v = X - ((rk (palette col) (c l') : ℝ) + 1 / 2) := h1
    obtain ⟨h2, r1, h3, f, hf, h4⟩ := hgt (by linarith)
    have h5 := hh f hf
    rw [h2, ] at h1
    rcases hr with ⟨-, r2⟩ | ⟨r1', -⟩
    · linarith
    · linarith
  · have h1 : (x l').2 - v = X := congrArg Prod.snd h1
    linarith
  · have h1 : X - ((rk (palette col) (c l') : ℝ) + 1 / 2) ≤ (x l').2 - v := h1
    obtain ⟨h2, r1, h3, f, hf, h4⟩ := hgt (by linarith)
    obtain ⟨j, rfl⟩ := Shown.ex hq
    have cj : c j = col g := cq.trans h2
    have jg : j = g := by
      by_contra h; exact S.cg (cj.symm.trans (ca j fq h))
    subst jg
    have oj : off (palette col) X (((x j).1, (x j).2 - v), c j) = (x j).2 - R - rk (palette col) a + rk (palette col) (c j) := by unfold off row; simp only; linarith
    rw [oj] at tq oq
    rcases tq with ⟨-, h5⟩ | ⟨h5, -⟩
    · exact S.not_own' h5
    rw [abs_of_pos h5, cj] at oq
    have r2 : (rk (palette col) (col j) : ℝ) = 2 := by rcases hr with ⟨-, r2⟩ | ⟨r1', -⟩ <;> linarith
    rw [r1, r2] at oq
    by_cases fj : f = j
    · subst fj; linarith
    · linarith [ha f hf (ca f hf fj)]
  · have h2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge h1
    linarith
  · have h2 : X - (((palette col).card : ℝ) + 1 / 2) ≤ (x l').2 - v := h2
    have kc : c k = a := (hc k ki W.fk).trans ck
    have h3 : c l' = col g := (S.mem_two (hm l')).resolve_left fun h => h1 _ (Shown.mem k) W.fk (by show c k = c l'; rw [kc, h])
    have h4 : c g = a := (S.mem_two (hm g)).resolve_right fun h => h1 _ (Shown.mem g) S.fg (by show c g = c l'; rw [h, h3])
    have hK2 : ((palette col).card : ℝ) = 2 := by exact_mod_cast hK
    rcases T with ⟨f, hf, h6⟩ | h6
    · have h5 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := al _ (Shown.mem f) hf
      have h7 : c f = a := by
        by_cases fg : f = g
        · rw [fg]; exact h4
        · exact ca f hf fg
      rw [h7] at h5
      linarith
    · linarith


/-- A home view that a follower `i` of the other half reads, which is `3/4` or more below `R`: it goes to a height about `1` below `R`. -/
theorem late {a' : Fin m} {γ s : ℝ} (W : Two x R k k') (ca : col k = a ∧ col k' = a) (ki : k ≠ i) (ki' : k' ≠ i) (lo : (x i).2 ≤ R - 3 / 4) (V : SevenLastFalls.Views col x i a' X)
    (b0 : 0 ≤ γ) (b1 : γ ≤ 1) (hz : z.2 = (x i).2 + γ * (row X (rk (palette col) a') + s - (x i).2)) (hs : |s| ≤ 1 / 4) :
    rk (palette col) a = 1 ∧ R - 5 / 4 ≤ (x i).2 ∧ R - 5 / 4 ≤ z.2 ∧ z.2 ≤ R - 3 / 4 := by
  obtain ⟨ck, ck'⟩ := ca
  obtain ⟨β, hβ, o, o'⟩ := W.half
  have eX := SevenLastInside.read_level S.tm S.even hβ W.fk W.fk' o o' ki ki' W.ne W.rk W.rk' (ck'.trans ck.symm) V
  rw [ck] at eX
  obtain ⟨-, hr⟩ := S.rk2
  have own := abs_le.1 V.own.1
  have hs := abs_le.1 hs
  have key : rk (palette col) a = 1 ∧ row X (rk (palette col) a') = R - 1 := by
    rcases S.mem_two V.mem with h | h <;> rw [h] at own ⊢ <;> unfold row at own ⊢ <;> rw [eX] at own ⊢
    · exfalso; linarith [own.1]
    · rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] at own <;> push_cast at own
      · refine ⟨r1, ?_⟩; rw [r1, r2]; push_cast; ring
      · exfalso; linarith [own.1]
  rw [key.2] at own hz
  have e1 : z.2 - (R - 1) = (1 - γ) * ((x i).2 - (R - 1)) + γ * s := by rw [hz]; ring
  refine ⟨key.1, by linarith [own.1], ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith [own.1] : 0 ≤ (x i).2 - (R - 1) + 1 / 4), mul_nonneg b0 (by linarith : 0 ≤ s + 1 / 4)]
  · nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith [own.2] : 0 ≤ 1 / 4 - ((x i).2 - (R - 1))), mul_nonneg b0 (by linarith : 0 ≤ 1 / 4 - s)]

/-- Two followers of a half besides `i`. -/
theorem others (hb : Base n β) (i : Fin n) : ∃ f f', f ≠ f' ∧ f ≠ i ∧ f' ≠ i ∧ (Foll n (x f).1 ∧ Own β (x f).1) ∧ Foll n (x f').1 ∧ Own β (x f').1 :=
  others_of S.tm S.even S.n8 hb i

theorem lead_low (hp : Leads x β p) : (x p).2 ≤ R := by
  have : β = b ∨ β = b' := by
    have h1 := (base_even S.even).1 hp.1
    have h2 := (base_even S.even).1 S.ld.1
    have h3 := (base_even S.even).1 S.ld'.1
    have h4 := S.ne
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (h1.trans h3.symm)
      | exact absurd (h2.trans h3.symm) h4
  rcases this with rfl | rfl
  · rw [S.tm.lead_one hp S.ld]; exact S.yl
  · rw [S.tm.lead_one hp S.ld']; exact S.yl'

/-- **What an obeying follower knows**: the level is `R`, and all nearer followers of its half are on their rows. -/
theorem called {Ξ : ℝ} {q : ℕ} (W : Two x R k k') (ki : k ≠ i) (ki' : k' ≠ i) (hc : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hI : InService n (palette col) (Shown x c v) X) (hi : Foll n (x i).1) (hp : Leads x β p) (o : Own β (x i).1) (q1 : 1 ≤ q) (q2 : q ≤ (palette col).card)
    (e1 : x p = sig n (palette col).card β Ξ (x i).1 q) (hr : ∀ f, Foll n (x f).1 → Own β (x f).1 → f ≠ i → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) :
    Ξ = R ∧ ∀ f, Foll n (x f).1 → Own β (x f).1 → |(x f).1 - β| < |(x i).1 - β| → (x f).2 = rowOf col R f := by
  have eX := svc_level S.tm W (hc k ki W.fk) (hc k' ki' W.fk') hp (S.lead_low hp) hI
  have reach := hI.2.2 β hp.1 _ (Shown.mem p) hp.2
  have h1 : X - 1 / 3 ≤ (x p).2 - v := reach_ge reach
  have h2 := S.lead_low hp
  obtain ⟨-, h3, h4, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) S.tm.n5 S.even hp.1 (S.tm.onCol hi) o hi q1 q2
  rw [← e1] at h3 h4
  have eR : Ξ = R := by
    obtain ⟨f, f', ne, fi, fi', ⟨hf, of⟩, hf', of'⟩ := S.others hp.1 i
    have key : ∀ {f}, f ≠ i → Foll n (x f).1 → Own β (x f).1 → Ξ = R ∨ x p = signalFor col x β R f := fun {f} fi hf ho => by
      have r1 := rank_ge col f
      have r2 := hr f hf ho fi
      have r3 := svc_foll (hc f fi hf) hf hI
      rw [eX] at r3
      unfold rowOf row at r2 r3
      rcases r3 with r3 | r3 | ⟨β', q, hq, oq, h3, -⟩
      · rcases r2 with r2 | r2
        · exact .inl (by linarith)
        · exfalso; linarith
      · rcases r2 with r2 | r2
        · exfalso; linarith
        · exact .inl (by linarith)
      · obtain rfl := own_unique hq.1 hp.1 (S.tm.onCol hf) oq ho
        rw [S.tm.lead_one hp hq]; exact .inr h3
    rcases key fi hf of with h | h
    · exact h
    rcases key fi' hf' of' with h' | h'
    · exact h'
    exact absurd (S.tm.signal_inj (Ξ := R) hp.1 hf of hf' of' zero_le_one le_rfl (by rw [onWay_one, ← h, ← h'])).2 ne
  subst eR
  refine ⟨rfl, ?_⟩
  rcases reach with h | ⟨q', hq, fq, oq, ⟨s, s0, s1, e2, e3⟩, cl⟩
  · have h : (x p).1 = β := by have := congrArg Prod.fst h; exact this
    exact absurd ((congrArg Prod.fst e1).symm.trans h) (SevenMixed.sig_off hp.1 (S.tm.onCol hi) o hi q1 q2)
  obtain ⟨j, rfl⟩ := Shown.ex hq
  have ji : j = i := by
    by_contra ji
    have e4 : x p = onWay β Ξ (signalFor col x β Ξ j) s := by
      have cj := hc j ji fq
      refine Prod.ext ?_ ?_
      · have e2 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := e2
        rw [cj] at e2
        show (x p).1 = β + s * ((sig n (palette col).card β Ξ (x j).1 (rk (palette col) (col j))).1 - β)
        have e5 : (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (col j))).1 = (sig n (palette col).card β X (x j).1 (rk (palette col) (col j))).1 := rfl
        rw [e5]; linarith
      · have e3 : (x p).2 - v - X = s * (X - Real.sin (ang n (palette col).card β (x j).1 (rk (palette col) (c j))) / 3 - X) := e3
        rw [cj] at e3
        show (x p).2 = Ξ + s * (Ξ - Real.sin (ang n (palette col).card β (x j).1 (rk (palette col) (col j))) / 3 - Ξ)
        linear_combination e3 + eX
    exact ji (S.tm.way_decode (Ξ := Ξ) hp.1 fq oq hi o s0 s1 q1 q2 (e4.symm.trans e1)).2.1
  subst ji
  intro f hf of lt
  have fi : f ≠ j := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have h5 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := cl _ (Shown.mem f) hf of lt
  rw [hc f fi hf] at h5
  show (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2)
  linarith

/-- **One look of a follower `i`** while two other followers of one half are on `R`: it stays; or its leader is at a signal point for it under `R`, the nearer followers of its half are on their
rows and it goes down, not below that row; or all leaders are on their base columns, it belongs to the other half, it is about `1` below `R` and stays so. -/
theorem foll (W : Two x R k k') (ca : col k = a ∧ col k' = a) (ki : k ≠ i) (ki' : k' ≠ i) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z = x i ∨
    (∃ β p, Leads x β p ∧ Own β (x i).1 ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette col).card ∧ x p = sig n (palette col).card β R (x i).1 q ∧
      (∀ f, Foll n (x f).1 → Own β (x f).1 → |(x f).1 - β| < |(x i).1 - β| → (x f).2 = rowOf col R f) ∧ row R q ≤ z.2 ∧ z.2 ≤ (x i).2) ∨
    ((∀ b l, Leads x b l → (x l).1 = b) ∧ i ≠ g ∧ Own b' (x i).1 ∧ rk (palette col) a = 1 ∧ (R - 5 / 4 ≤ (x i).2 ∧ (x i).2 ≤ R - 3 / 4) ∧ R - 5 / 4 ≤ z.2 ∧ z.2 ≤ R - 3 / 4) := by
  rcases gate S.tm hW hH hi hT with h | ⟨c, hm, hc, X, hX⟩
  · exact .inl h
  rcases foll_look S.tm hW hH hi hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, e1, hr, h1, h2, h3⟩
  · exact .inl h
  · rcases look_read S.tm S.even hi hT home with h | ⟨a', X₂, V, γ, s, b0, b1, hz, hs, -⟩
    · exact .inl h
    right; right
    have low : i ≠ g ∧ Own b' (x i).1 ∧ (x i).2 ≤ R - 3 / 4 := by
      rcases hX with hI | hF
      swap
      · obtain ⟨h1, -, h2, h3, -⟩ := S.final W ca ki ki' hc hm hF
        exact ⟨h1, h2, h3⟩
      -- a service under `R`, with the leaders at home
      have eX := svc_level S.tm W (hc k ki W.fk) (hc k' ki' W.fk') S.ld' S.yl' hI
      have b0' := SevenRowGroups.ne_zero S.tm.n5 S.even S.ld'.1
      have hl' : R ≤ (x l').2 := by
        rcases hI.2.2 b' S.ld'.1 _ (Shown.mem l') S.ld'.2 with h | ⟨q', hq, fq, oq, ⟨s, s0, s1, e2, e3⟩, -⟩
        · have h : (x l').2 - (x i).2 = X := congrArg Prod.snd h
          linarith
        · obtain ⟨j, rfl⟩ := Shown.ex hq
          have ne := SevenMixed.sig_off (Ξ := X) S.ld'.1 (S.tm.onCol fq) oq fq (rk_pos (hm j)) (rk_le (palette col) (c j))
          have e2 : (x l').1 - b' = s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 - b') := e2
          rw [home b' l' S.ld', sub_self] at e2
          have sz : s = 0 := (mul_eq_zero.1 e2.symm).resolve_right (sub_ne_zero.2 ne)
          rw [sz, zero_mul] at e3
          have e3 : (x l').2 - (x i).2 - X = 0 := e3
          linarith
      obtain ⟨ck, ck'⟩ := ca
      obtain ⟨β, hβ, o, o'⟩ := W.half
      have eX2 := SevenLastInside.read_level S.tm S.even hβ W.fk W.fk' o o' ki ki' W.ne W.rk W.rk' (ck'.trans ck.symm) V
      rw [ck] at eX2
      obtain ⟨-, hr⟩ := S.rk2
      have hr : ((rk (palette col) a : ℝ) = 1 ∧ (rk (palette col) (col g) : ℝ) = 2) ∨ ((rk (palette col) a : ℝ) = 2 ∧ (rk (palette col) (col g) : ℝ) = 1) := by exact_mod_cast hr
      have hh : ∀ f, Foll n (x f).1 → R - 5 / 4 ≤ (x f).2 := fun f hf => by
        by_cases fi : f = i
        · subst fi
          have h1 := (abs_le.1 V.own.1).1
          unfold row at h1
          rcases S.mem_two V.mem with h | h <;> rw [h] at h1 <;> rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> linarith
        · have h1 := (abs_le.1 (V.others f fi hf).1).1
          rw [SevenLastFalls.gap_eq] at h1
          rcases S.two f with h | h <;> rw [h] at h1 <;> rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> linarith
      have dn : ¬ ∃ f, Foll n (x f).1 ∧ (x f).2 ≤ rowOf col R f := by
        rintro ⟨f, hf, h1⟩
        have := hh f hf
        have := rank_ge col f
        unfold rowOf row at h1; linarith
      rcases (S.st.resolve_left dn).2 with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨f, hf, ho, h1⟩ | h1 | ⟨h1, -⟩
      · linarith
      · linarith
      · have fg : f ≠ g := fun h => S.not_own' (h ▸ ho)
        by_cases fi : f = i
        · subst fi; exact ⟨fg, ho, h1⟩
        · exfalso
          have h2 := (abs_le.1 (V.others f fi hf).1).1
          rw [SevenLastFalls.gap_eq, S.one f hf fg] at h2
          linarith
      · linarith
      · rw [home b l S.ld, SevenRowGroups.offs_base (SevenRowGroups.ne_zero S.tm.n5 S.even S.ld.1)] at h1; exact absurd h1 (lt_irrefl _)
    obtain ⟨r1, h1, h2, h3⟩ := S.late W ca ki ki' low.2.2 V b0 b1 hz hs
    exact ⟨home, low.1, low.2.1, r1, ⟨h1, low.2.2⟩, h2, h3⟩
  · rcases hX with hI | hF
    · obtain ⟨rfl, cl⟩ := S.called W ki ki' hc hI hi hp o q1 q2 e1 hr
      exact .inr (.inl ⟨β, p, hp, o, q, q1, q2, e1, cl, h2, h3⟩)
    · exfalso
      obtain ⟨-, -, o', -, h4⟩ := S.final W ca ki ki' hc hm hF
      obtain rfl := own_unique hp.1 S.ld'.1 (S.tm.onCol hi) o o'
      rw [S.tm.lead_one S.ld' hp, e1] at h4
      exact SevenMixed.sig_off hp.1 (S.tm.onCol hi) o hi q1 q2 h4

/-- **One look of a leader** with a good view: a service under `R`, and no final phase. -/
theorem lead (W : Two x R k k') (ca : col k = a ∧ col k' = a) (hp : Leads x β p) : (¬ ∃ d ∈ palette col, ∃ X, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X) ∧
    (Snd col x p → (∃ d, InService n (palette col) (SevenSeenInside.seenBy col x p d) R) ∧ Serve col x x R ∧ Service.InOrder col x x R) := by
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  have eS : ∀ d, SevenSeenInside.seenBy col x p d = Shown x (fun j => if j = p then d else col j) 0 := fun d => by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have hc : ∀ d f, f ≠ p → Foll n (x f).1 → (if f = p then d else col f) = col f := fun d f hf _ => ite_eq_right hf
  have nf : ¬ ∃ d ∈ palette col, ∃ X, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X := by
    rintro ⟨d, hd, X, hF⟩
    rw [eS] at hF
    exact S.tm.not_foll hp (S.final W ca (ne W.fk) (ne W.fk') (hc d) (fun j => by split_ifs <;> first | exact hd | exact mem_palette col j) hF).2.1
  refine ⟨nf, fun ⟨d, hd, _, X, hX⟩ => ?_⟩
  rcases hX with hI | hF
  swap
  · exact absurd ⟨d, hd, X, hF⟩ nf
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := hI
  have eX : X = R := by
    have h1 := hI
    rw [eS] at h1
    have := svc_level S.tm W (hc d k (ne W.fk) W.fk) (hc d k' (ne W.fk') W.fk') hp (S.lead_low hp) h1
    linarith
  subst eX
  obtain ⟨h1, h2⟩ := serve_of S.tm hp hI
  exact ⟨⟨d, hI⟩, h1, .inl ⟨h1, h2⟩, SevenSeenService.serve_notLow S.tm h1⟩

end Spot

end places

/-! ## The run: what every event keeps -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β R : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k k' f g i p : Fin w.1.n} {s t t' T : ℕ}
  {a : Fin w.1.m}

/-- **The robots of the start**, without a time: the two leaders, `g` the nearest follower of the half of `b`, and the colours. -/
structure Cast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) : Prop where
  D : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  hg : Half e b g
  cg : w.1.col g ≠ a
  one : ∀ f, Fol e f → f ≠ g → w.1.col f = a
  two : ∀ j, w.1.col j = a ∨ w.1.col j = w.1.col g
  mem : a ∈ palette w.1.col
  first : ∀ f, Half e b f → f ≠ g → away e b g < away e b f

/-- The leader `p` with base `β` goes along the ray of a follower `f` under `R`, inwards only if `f` is on its row or lower. -/
def Rays (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u ∧
    tgt r α c t p = partWay (β, R) (sg e w.1.col β R f) u' ∧ (u' < u → (plc r α c t f).2 ≤ rowOf w.1.col R f)

/-- The leader `p` goes down or outwards, or along a ray. -/
def Aims (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ((tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1) ∨ Rays r α c e β p R t

/-- Place and target of `f` are about `1` below `R`. -/
def Wrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  (R - 5 / 4 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R - 3 / 4) ∧ R - 5 / 4 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ R - 3 / 4

/-- **Why `l'` is not on its base column at a height of a final phase**, places and targets (`Stage`). -/
def Apart (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b' : ℝ) (l' : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ((offs b' (plc r α c t l').1 < 0 ∧ offs b' (tgt r α c t l').1 < 0) ∧ (plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R) ∨
    ((tgt r α c t l').2 = (plc r α c t l').2 ∧ (plc r α c t l').2 < R ∧
      ∃ f, Fol e f ∧ (plc r α c t f).2 < (plc r α c t l').2 - 3 / 4 ∧ (tgt r α c t f).2 < (plc r α c t l').2 - 3 / 4) ∨
    (∃ f, Half e b' f ∧ (plc r α c t f).2 ≤ R - 3 / 4 ∧ (tgt r α c t f).2 ≤ R - 3 / 4) ∨ ((plc r α c t l').2 ≤ R - 2 ∧ (tgt r α c t l').2 ≤ R - 2)

/-- Place and target of `f` are at most `1/4` below `R`. -/
def TopNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := R - 1 / 4 ≤ (plc r α c t f).2 ∧ R - 1 / 4 ≤ (tgt r α c t f).2

/-- **The invariant** from `Sent` on, places and targets.  `g` may be on `R`, and it may go up as long as place and target are at most `1/4` below `R` (after a lift, `SevenLastCaseOne`). -/
structure Inv (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (t : ℕ) : Prop where
  lo : ∀ f, Fol e f → (R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R) ∧ R - 5 / 2 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ R
  fall : ∀ f, Fol e f → (tgt r α c t f).2 ≤ (plc r α c t f).2 ∨ Half e b' f ∧ Wrong r α c R f t ∨ (f = g ∧ TopNear r α c R f t)
  yl : (R - 17 / 2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ R) ∧ R - 17 / 2 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ R
  yl' : (R - 17 / 2 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ R) ∧ R - 17 / 2 ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ R
  way : Aims r α c e b l R t
  way' : Aims r α c e b' l' R t
  st : (∃ f, Fol e f ∧ (plc r α c t f).2 ≤ rowOf w.1.col R f) ∨
    ((∀ f, Half e b f → f ≠ g → (plc r α c t f).2 = R ∧ (tgt r α c t f).2 = R) ∧ Apart r α c e b' l' R t)
  mid : rk (palette w.1.col) a = 1 → ∀ i, Half e b' i → rowOf w.1.col R i < (plc r α c t i).2 → ((plc r α c t i).2 < R ∨ (tgt r α c t i).2 < R) →
    SevenLastInside.Behind r α c b' e l' R i t ∧ (plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R

/-- **Two followers of one half rest on `R`.** -/
def Pair (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ∃ β k k', Base w.1.n β ∧ (k ≠ k' ∧ w.1.col k = w.1.col k') ∧ Half e β k ∧ Half e β k' ∧ ((plc r α c t k).2 = R ∧ (tgt r α c t k).2 = R) ∧ (plc r α c t k').2 = R ∧ (tgt r α c t k').2 = R

/-- No leader is outside. -/
def Within (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0

theorem ray_offs (hb : β ≠ 0) (S : ℝ × ℝ) (u : ℝ) : offs β (partWay (β, R) S u).1 = u * offs β S.1 := by
  rw [SevenOver.part_fst, SevenReturns.offs_mix hb, SevenRowGroups.offs_base hb]; ring

theorem ray_snd (S : ℝ × ℝ) (u : ℝ) : (partWay (β, R) S u).2 = R + u * (S.2 - R) := rfl

theorem foll_of (C : Cast r α c e b b' l l' g a) (hf : Fol e f) (t : ℕ) : Inner w.1.n (plc r α c t f).1 := (fol_iff C.D.n5 (C.D.cells t)).1 hf

/-- The places satisfy `Spot`. -/
theorem Inv.spot (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (W : Within r α c b b' l l' t) : Spot (plc r α c t) w.1.col e b b' l l' g a R := by
  have D := C.D
  have tm := team_in D W.1 W.2
  have ff : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)
  have hh : ∀ {f β}, Foll w.1.n (plc r α c t f).1 → Own β (plc r α c t f).1 → Half e β f := fun hf ho => half_of D.n5 (D.cells t) tm hf ho
  obtain ⟨g1, g2, -⟩ := of_half D.n5 (D.cells t) C.hg
  refine ⟨tm, D.even, C.n8, D.lead t, D.lead' t, D.ne, C.cg, g1.foll, g2, fun f hf => C.one f (ff hf), C.two, C.mem, fun f hf => (I.lo f (ff hf)).1.2, I.yl.1.2, I.yl'.1.2, ?_⟩
  rcases I.st with ⟨f, hf, h1⟩ | ⟨h1, h2⟩
  · exact .inl ⟨f, (foll_of C hf t).foll, h1⟩
  · refine .inr ⟨fun f hf ho hg => (h1 f (hh hf ho) hg).1, ?_⟩
    rcases h2 with ⟨⟨h2, -⟩, h3, -⟩ | ⟨-, h2, f, hf, h3, -⟩ | ⟨f, hf, h3, -⟩ | ⟨h3, -⟩
    · exact .inl ⟨h2, h3⟩
    · exact .inr (.inl ⟨h2, f, (foll_of C hf t).foll, h3⟩)
    · obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hf
      exact .inr (.inr (.inl ⟨f, f1.foll, f2, h3⟩))
    · exact .inr (.inr (.inr (.inl h3)))

/-- Two followers of one colour have the colour `a`. -/
theorem Cast.pair_col (C : Cast r α c e b b' l l' g a) (hk : Fol e k) (hk' : Fol e k') (ne : k ≠ k') (hc : w.1.col k = w.1.col k') : w.1.col k = a ∧ w.1.col k' = a := by
  by_cases h : k = g
  · have h1 := C.one k' hk' fun h' => ne (h.trans h'.symm)
    exact ⟨hc.trans h1, h1⟩
  · have h1 := C.one k hk h
    exact ⟨h1, hc.symm.trans h1⟩

theorem Pair.two (P : Pair r α c e R t) (C : Cast r α c e b b' l l' g a) : ∃ k k', Two (plc r α c t) R k k' ∧ w.1.col k = a ∧ w.1.col k' = a := by
  obtain ⟨β, k, k', hb, ⟨ne, hc⟩, hk, hk', r0, r1⟩ := P
  obtain ⟨f1, f2, -⟩ := of_half C.D.n5 (C.D.cells t) hk
  obtain ⟨f1', f2', -⟩ := of_half C.D.n5 (C.D.cells t) hk'
  exact ⟨k, k', ⟨ne, f1.foll, f1'.foll, ⟨β, hb, f2, f2'⟩, r0.1, r1.1⟩, C.pair_col hk.1 hk'.1 ne hc⟩

/-- **One look of a follower**, heights only. -/
theorem Inv.foll (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (P : Pair r α c e R (t + 1)) (hi : Fol e i) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
    (∃ β p, Leads (plc r α c t) β p ∧ Half e β i ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ plc r α c t p = sig w.1.n (palette w.1.col).card β R (plc r α c t i).1 q ∧
      (∀ f, Half e β f → away e β f < away e β i → (plc r α c t f).2 = rowOf w.1.col R f) ∧ row R q ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∨
    ((∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) ∧ i ≠ g ∧ Half e b' i ∧ rk (palette w.1.col) a = 1 ∧ (R - 5 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ R - 3 / 4) ∧
      R - 5 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ R - 3 / 4) := by
  have D := C.D
  have S := I.spot C W
  obtain ⟨-, ep, hT⟩ := D.look hl
  have ii := foll_of C hi t
  obtain ⟨β, k, k', hb, ⟨ne, hc⟩, hk, hk', r0, r1⟩ := P
  rw [ep] at r0 r1
  by_cases ki : k = i
  · subst ki; exact .inl (r0.2.trans r0.1.symm)
  by_cases ki' : k' = i
  · subst ki'; exact .inl (r1.2.trans r1.1.symm)
  obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hk
  obtain ⟨f1', f2', -⟩ := of_half D.n5 (D.cells t) hk'
  have W2 : Two (plc r α c t) R k k' := ⟨ne, f1.foll, f1'.foll, ⟨β, hb, f2, f2'⟩, r0.1, r1.1⟩
  rcases S.foll W2 (C.pair_col hk.1 hk'.1 ne hc) ki ki' (O.no_wait tT) (no_home_in D W.1 W.2) ii.foll hT with h | ⟨β, p, hp, o, q, q1, q2, e1, h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl (by rw [h])
  · refine .inr (.inl ⟨β, p, hp, half_of D.n5 (D.cells t) S.tm ii.foll o, q, q1, q2, e1, fun f hf lt => ?_, h2, h3⟩)
    obtain ⟨j1, j2, j3⟩ := of_half D.n5 (D.cells t) hf
    refine h1 f j1.foll j2 ?_
    rw [j3, (of_half D.n5 (D.cells t) (half_of D.n5 (D.cells t) S.tm ii.foll o)).2.2]; exact lt
  · exact .inr (.inr ⟨h1, h2, half_of D.n5 (D.cells t) S.tm ii.foll h3, h4⟩)

/-- **One good look of a leader.** -/
theorem Inv.good (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (W : Within r α c b b' l l' t) (P : Pair r α c e R t) (hp : Leads (plc r α c t) β p)
    (hG : GoodAt r α c p t) : (∀ f, Fol e f → rowOf w.1.col R f ≤ (plc r α c t f).2) ∧ ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧
      plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u ∧ tgt r α c (t + 1) p = partWay (β, R) (sg e w.1.col β R f) u' ∧
      (0 < u ∨ 0 < u' → ∀ g, Half e β g → away e β g < away e β f → (plc r α c t g).2 = rowOf w.1.col R g) ∧ (u' < u → (plc r α c t f).2 = rowOf w.1.col R f) := by
  have D := C.D
  have S := I.spot C W
  obtain ⟨k, k', W2, ca⟩ := P.two C
  obtain ⟨-, S1, S2⟩ := (S.lead W2 ca hp).2 hG.2
  refine ⟨fun f hf => ?_, ?_⟩
  · rcases (S1.foll f (foll_of C hf t).foll).2 with ⟨-, h3 | h3⟩ | ⟨h3, -⟩
    · rw [h3]; linarith [rowOf_le w.1.col R f]
    · exact h3.ge
    · exact h3
  obtain ⟨f, hf, u, u', u0, u0', e1, e2, -, u1, u1', -, n, q⟩ := good_ray D.n5 (D.cells t) S.tm hp S2 W2.fk W2.rk (D.look hG.1).2.2
  exact ⟨f, hf, u, u', u0, u1, u0', u1', e1, e2, n, q⟩

/-- **A bad look of a leader** sends it down or outwards, to another place, and not too deep. -/
theorem low_bad (O : Opn r α c e b b' l l' T) (hκ : ((palette w.1.col).card : ℝ) = 2) (lo : ∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R)
    (z1 : offs b (plc r α c t l).1 ≤ 0) (z2 : offs b' (plc r α c t l').1 ≤ 0) (tT : t ≤ T) (hB : BadAt r α c l' t) (ylo : R - 17 / 2 ≤ (plc r α c t l').2) :
    (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ tgt r α c (t + 1) l' ≠ plc r α c t l' ∧
      R - 17 / 2 ≤ (tgt r α c (t + 1) l').2 := by
  have D := O.duo
  have hH := no_home_in D z1 z2
  obtain ⟨m1, m2⟩ := D.bad_mono hB.1 ⟨hH, hB.2⟩
  rw [min_eq_right (by linarith)] at m1
  obtain ⟨L, ⟨g₀, i0, e0⟩, -, o₁, h₁, γ, b0, b1, hA, e1, e2, hd⟩ := O.bad_look tT hB.1 hH hB.2
  have hL := lo g₀ ((fol_iff D.n5 (D.cells t)).2 i0)
  rw [e0] at hL
  rw [hκ] at hA
  refine ⟨m2, m1, fun hz => ?_, ?_⟩
  · have hγ : γ = 1 := by
      rcases hd with h | h
      · exact h
      · rw [hz, sub_self, sub_self] at h
        have := pow_pos D.step_pos 2
        linarith
    rw [hz, hγ] at e1 e2
    rcases hA with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -, h'⟩ <;> linarith
  · have h1 : R - 17 / 2 ≤ h₁ := by
      rcases hA with ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩ <;> linarith [hL.1]
    rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 ylo)]

theorem Inv.bad_low (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hB : BadAt r α c p t) :
    (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c (t + 1) p).1 ∧ tgt r α c (t + 1) p ≠ plc r α c t p ∧
      R - 17 / 2 ≤ (tgt r α c (t + 1) p).2 := by
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks C.cg C.two C.mem).1
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact low_bad O.symm hκ (fun f hf => (I.lo f hf).1) W.2 W.1 tT hB I.yl.1.1
  · exact low_bad O hκ (fun f hf => (I.lo f hf).1) W.1 W.2 tT hB I.yl'.1.1

/-- **Where a bad look sends `l'`**: it is far below; or it goes level above a follower that is more than `3/4` lower; or straight down, and no follower is more than `3/4` lower. -/
theorem Inv.bad (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (hB : BadAt r α c l' t) :
    (plc r α c t l').2 ≤ R - 6 ∨ ((tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ ∃ f, Fol e f ∧ (plc r α c t f).2 < (plc r α c t l').2 - 3 / 4) ∨
      ((tgt r α c (t + 1) l').1 = (plc r α c t l').1 ∧ ∀ f, Fol e f → (plc r α c t l').2 - 3 / 4 ≤ (plc r α c t f).2) := by
  have D := C.D
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks C.cg C.two C.mem).1
  have ff : ∀ {f}, Inner w.1.n (plc r α c t f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells t)).2 hf
  obtain ⟨L, ⟨⟨g₀, i0, e0⟩, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hB.1).2.2 (by linarith [W.2]) (no_home_in D W.1 W.2) (O.no_wait tT) hB.2
  rcases h with h | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
  · left; rw [hκ] at h
    have := (I.lo g₀ (ff i0)).1.2
    linarith
  · exact .inr (.inl ⟨h1, g₀, ff i0, by linarith⟩)
  · exact .inr (.inr ⟨h1, fun f hf => h2.trans (hm f (foll_of C hf t))⟩)

/-! ## One event keeps the invariant -/

section step

variable (I : Inv r α c e b b' l l' g a R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
  (P : Pair r α c e R t) (P' : Pair r α c e R (t + 1))

/-- A convex combination of heights below a bound. -/
theorem mix_lt {x y q γ : ℝ} (b0 : 0 ≤ γ) (b1 : γ ≤ 1) (hx : x < q) (hy : y < q) : x + γ * (y - x) < q := by
  rcases b1.eq_or_lt with rfl | b1
  · linarith
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 hy.le), mul_pos (sub_pos.2 b1) (sub_pos.2 hx)]

theorem mix_ge {x y q γ : ℝ} (b0 : 0 ≤ γ) (b1 : γ ≤ 1) (hx : q ≤ x) (hy : q ≤ y) : q ≤ x + γ * (y - x) := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hx)]

include I C O W tT P'

/-- **Heights of a follower after one event**: they stay below a bound of place and target, or the follower is `Wrong` now. -/
theorem low_next {q : ℝ} (hf : Fol e f) (h : (plc r α c t f).2 ≤ q ∧ (tgt r α c t f).2 ≤ q) :
    ((plc r α c (t + 1) f).2 ≤ q ∧ (tgt r α c (t + 1) f).2 ≤ q) ∨ (Half e b' f ∧ Wrong r α c R f (t + 1)) := by
  rcases C.D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact .inl ⟨mix_le b0 b1 h.1 h.2, h.2⟩
  · unfold Wrong
    rw [e2]
    rcases I.foll C O W tT P' hf hl with h1 | ⟨-, -, -, -, -, -, -, -, -, -, h1⟩ | ⟨-, -, h1, -, h2, h3⟩
    · exact .inl ⟨h.1, h1.le.trans h.1⟩
    · exact .inl ⟨h.1, h1.trans h.1⟩
    · exact .inr ⟨h1, h2, h3⟩

/-- **A follower on its row or lower stays so**, place and target. -/
theorem down_next (hf : Fol e f) (h : (plc r α c t f).2 ≤ rowOf w.1.col R f) :
    (plc r α c (t + 1) f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col R f := by
  have hr := rowOf_le w.1.col R f
  have h1 : (tgt r α c t f).2 ≤ rowOf w.1.col R f := by
    rcases I.fall f hf with h1 | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact h1.trans h
    · linarith [h1.1]
    · linarith
  rcases C.D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact ⟨mix_le b0 b1 h h1, h1⟩
  · rw [e2]; refine ⟨h, ?_⟩
    rcases I.foll C O W tT P' hf hl with h1 | ⟨-, -, -, -, -, -, -, -, -, -, h1⟩ | ⟨-, -, -, -, h2, -⟩
    · exact h1.le.trans h
    · exact h1.trans h
    · linarith [h2.1]

theorem fol_next (f : Fin w.1.n) (hf : Fol e f) :
    ((R - 5 / 2 ≤ (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) f).2 ≤ R) ∧ R - 5 / 2 ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ R) ∧
    ((tgt r α c (t + 1) f).2 ≤ (plc r α c (t + 1) f).2 ∨ Half e b' f ∧ Wrong r α c R f (t + 1) ∨ (f = g ∧ TopNear r α c R f (t + 1))) := by
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := I.lo f hf
  rcases C.D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · unfold Wrong TopNear
    rw [e1, e2, SevenOver.part_snd]
    refine ⟨⟨⟨mix_ge b0 b1 l1 l3, mix_le b0 b1 l2 l4⟩, l3, l4⟩, ?_⟩
    rcases I.fall f hf with h1 | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact .inl (mix_ge b0 b1 h1 le_rfl)
    · exact .inr (.inl ⟨h0, ⟨mix_ge b0 b1 h1.1 h2.1, mix_le b0 b1 h1.2 h2.2⟩, h2⟩)
    · exact .inr (.inr ⟨h0, mix_ge b0 b1 h1 h2, h2⟩)
  · unfold Wrong
    rw [e2]
    have hK := (ranks C.cg C.two C.mem).1
    rcases I.foll C O W tT P' hf hl with h1 | ⟨-, -, -, -, q, -, q2, -, -, h0, h1⟩ | ⟨-, -, h1, -, h2, h3⟩
    · exact ⟨⟨⟨l1, l2⟩, by rw [h1]; exact ⟨l1, l2⟩⟩, .inl h1.le⟩
    · refine ⟨⟨⟨l1, l2⟩, ?_, h1.trans l2⟩, .inl h1⟩
      have : (q : ℝ) ≤ 2 := by rw [hK] at q2; exact_mod_cast q2
      unfold row at h0; linarith
    · exact ⟨⟨⟨l1, l2⟩, by linarith [h3.1], by linarith [h3.2]⟩, .inr (.inl ⟨h1, h2, h3⟩)⟩

/-- `g` stays below `R`, if it is there, place and target. -/
theorem gl_next (gl : (plc r α c t g).2 < R ∧ (tgt r α c t g).2 < R) : (plc r α c (t + 1) g).2 < R ∧ (tgt r α c (t + 1) g).2 < R := by
  rcases C.D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact ⟨mix_lt b0 b1 gl.1 gl.2, gl.2⟩
  · rw [e2]; refine ⟨gl.1, ?_⟩
    rcases I.foll C O W tT P' C.hg.1 hl with h1 | ⟨-, -, -, -, -, -, -, -, -, -, h1⟩ | ⟨-, h1, -⟩
    · rw [h1]; exact gl.1
    · exact h1.trans_lt gl.1
    · exact absurd rfl h1

omit P' in
include P in
/-- **One look of a leader**: the new target is not above `R` and not too deep, and it goes along a ray, or down or outwards. -/
theorem lead_look (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hl : r.Looks t p) (yR : (plc r α c t p).2 ≤ R) :
    (R - 17 / 2 ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ R) ∧ (((tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 ∧
      offs β (plc r α c t p).1 ≤ offs β (tgt r α c (t + 1) p).1) ∨ ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧
        plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u ∧ tgt r α c (t + 1) p = partWay (β, R) (sg e w.1.col β R f) u' ∧
        (u' < u → (plc r α c t f).2 = rowOf w.1.col R f)) := by
  have D := C.D
  by_cases hS : Snd w.1.col (plc r α c t) p
  · have hL : Leads (plc r α c t) β p := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact D.lead t
      · exact D.lead' t
    obtain ⟨-, f, hf, u, u', u0, u1, u0', u1', e1, e2, -, q⟩ := I.good C W P hL ⟨hl, hS⟩
    obtain ⟨-, a2, a3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hf.1 hf.2
    refine ⟨?_, .inr ⟨f, hf, u, u', u0, u1, u0', u1', e1, e2, q⟩⟩
    rw [e2, ray_snd]
    constructor <;> nlinarith
  · obtain ⟨h1, h2, -, h3⟩ := I.bad_low C O W tT hp ⟨hl, hS⟩
    exact ⟨⟨h3, h1.trans yR⟩, .inl ⟨h1, h2⟩⟩

include P in
theorem lead_next (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (Y : (R - 17 / 2 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 17 / 2 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R)
    (A : Aims r α c e β p R t) : ((R - 17 / 2 ≤ (plc r α c (t + 1) p).2 ∧ (plc r α c (t + 1) p).2 ≤ R) ∧ R - 17 / 2 ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ R) ∧
      Aims r α c e β p R (t + 1) := by
  have D := C.D
  have hb0 : β ≠ 0 := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [D.b0, D.b0']
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · refine ⟨by rw [e1, e2, SevenOver.part_snd]; exact ⟨⟨mix_ge b0 b1 Y.1.1 Y.2.1, mix_le b0 b1 Y.1.2 Y.2.2⟩, Y.2⟩, ?_⟩
    rcases A with ⟨h1, h2⟩ | ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, q⟩
    · left
      rw [e1, e2, SevenOver.part_snd, SevenOver.part_fst, SevenReturns.offs_mix hb0]
      exact ⟨mix_ge b0 b1 h1 le_rfl, mix_le b0 b1 h2 le_rfl⟩
    · refine .inr ⟨f, hf, u + γ * (u' - u), u', mix_ge b0 b1 u0 u0', mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [e2, p2], fun h => (down_next I C O W tT P' hf.1 (q ?_)).1⟩
      · rw [e1, p1, p2]; unfold partWay
        exact Prod.ext (by simp only; ring) (by simp only; ring)
      · by_contra h'
        have := mix_le b0 b1 (not_lt.1 h') le_rfl
        linarith
  · obtain ⟨h1, h2⟩ := lead_look I C O W tT P hp hl Y.1.2
    refine ⟨by rw [e2]; exact ⟨Y.1, h1⟩, ?_⟩
    unfold Aims Rays
    rw [e2]
    exact h2.imp id fun ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, q⟩ => ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, fun h => (q h).le⟩

include P in
/-- **One event keeps a leader behind the ray of `f`.** -/
theorem behind_next (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (B : SevenLastInside.Behind r α c β e p R f t) : SevenLastInside.Behind r α c β e p R f (t + 1) := by
  have D := C.D
  have hb0 : β ≠ 0 := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [D.b0, D.b0']
  have hL : Leads (plc r α c t) β p := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D.lead t
    · exact D.lead' t
  refine ⟨B.half, ?_, ?_, fun g hg lt => down_next I C O W tT P' hg.1 (B.near g hg lt).1⟩
  · rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]; exact ⟨mix_le b0 b1 B.low.1 B.low.2, B.low.2⟩
    · rw [e2]; exact ⟨B.low.1, (lead_look I C O W tT P hp hl B.low.1).1.2⟩
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, cross_mix hb0]
    exact ⟨by nlinarith [mul_nonneg b0 B.ray.2, mul_nonneg (sub_nonneg.2 b1) B.ray.1], B.ray.2⟩
  rw [e2]; refine ⟨B.ray.1, ?_⟩
  by_cases hG : Snd w.1.col (plc r α c t) p
  swap
  · obtain ⟨h1, h2, -⟩ := I.bad_low C O W tT hp ⟨hl, hG⟩
    exact cross_down D.n5 D.even hL.1 B.half B.low.1 B.ray.1 ((min_le_right _ _).trans h2) h1
  obtain ⟨rl, h, hh, u, u', u0, -, u0', -, p1, p2, -, m2⟩ := I.good C W P hL ⟨hl, hG⟩
  rw [p2, cross_ray hb0]
  rcases u0'.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  refine mul_nonneg u0' (SevenGoodViews.cross_notNear D.n5 D.even hL.1 B.half hh fun lt => ?_)
  -- `h` is nearer than `f`, so it is on its row; the place is not above the ray of `f`, so it is `(β, R)`, and nobody nearer than `f` is off its row
  have q0 := B.ray.1
  rw [p1, cross_ray hb0] at q0
  have q1 := cross_far (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hh B.half lt
  rw [SevenGoodViews.cross_swap] at q1
  have uz : u = 0 := by
    rcases u0.eq_or_lt with h | h
    · exact h.symm
    · nlinarith [mul_pos h (neg_pos.2 (neg_pos.1 q1))]
  have S := I.spot C W
  obtain ⟨k, k', W2, ca⟩ := P.two C
  obtain ⟨-, -, S2⟩ := (S.lead W2 ca hL).2 hG
  obtain ⟨f₂, hf₂, v, v', v0, v0', w1, w2, -, v1, v1', m1, -⟩ := good_ray D.n5 (D.cells t) S.tm hL S2 W2.fk W2.rk (D.look hl).2.2
  have e3 := SevenLastInside.ray_one D.n5 D.even hL.1 hf₂ hh h0 v0' (w2.symm.trans p2)
  obtain ⟨rfl, rfl⟩ := e3
  have vz : v = 0 := by
    have a2 := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hf₂.1 hf₂.2).2.1
    have e4 := congrArg Prod.snd (w1.symm.trans p1)
    rw [ray_snd, ray_snd, uz] at e4
    have : v * ((sg e w.1.col β R f₂).2 - R) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  exact m1 (by rw [vz]; exact h0) (le_antisymm (B.near f₂ hh lt).1 (rl f₂ hh.1))

omit P' in
include P in
/-- **A leader that goes out for a follower between its row and `R` does not come home.** -/
theorem strict_next (B : SevenLastInside.Behind r α c b' e l' R i t) (up : rowOf w.1.col R i < (plc r α c t i).2) (y : (plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R) :
    (plc r α c (t + 1) l').2 < R ∧ (tgt r α c (t + 1) l').2 < R := by
  have D := C.D
  have hL := D.lead' t
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact ⟨mix_lt b0 b1 y.1 y.2, y.2⟩
  rw [e2]; refine ⟨y.1, ?_⟩
  by_cases hG : Snd w.1.col (plc r α c t) l'
  swap
  · exact (I.bad_low C O W tT (.inr ⟨rfl, rfl⟩) ⟨hl, hG⟩).1.trans_lt y.1
  obtain ⟨-, f, hf, u, u', u0, -, u0', -, p1, p2, m1, m2⟩ := I.good C W P hL ⟨hl, hG⟩
  have a2 := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hf.1 hf.2).2.1
  have up0 : 0 < u := by
    rcases u0.eq_or_lt with h | h
    · have := y.1
      rw [p1, ray_snd, ← h] at this; linarith
    · exact h
  rcases u0'.eq_or_lt with h0 | h0
  · exfalso
    have hr := m2 (by rw [← h0]; exact up0)
    rcases lt_trichotomy (away e b' f) (away e b' i) with h | h | h
    · have q0 := B.ray.1
      rw [p1, cross_ray D.b0'] at q0
      have q1 := cross_far (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hf B.half h
      rw [SevenGoodViews.cross_swap] at q1
      nlinarith [mul_pos up0 q1]
    · have : f = i := SevenRowGroups.dist_inj D.n5 D.even hL.1 h
      subst this; exact up.ne' hr
    · exact up.ne' (m1 (.inl up0) i B.half h)
  · rw [p2, ray_snd]; nlinarith

omit I O W tT P' in
/-- **The signal of rank `q` for `i` is not above the ray of `i`**, if the colour of `i` has rank `1`. -/
theorem sig_below {q : ℕ} (hb : Base w.1.n β) (hi : Half e β i) (ri : rk (palette w.1.col) (w.1.col i) = 1) (q1 : 1 ≤ q) (q2 : q ≤ (palette w.1.col).card) :
    0 ≤ cross e w.1.col β R i (sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) q) := by
  have D := C.D
  have hb0 := SevenRowGroups.ne_zero D.n5 D.even hb
  have fi := SevenRowGroups.foll_far hi.1 hb
  obtain ⟨a1, a2, -, a4⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hb hi.1 hi.2
  obtain ⟨c1, c2, -, c4⟩ := SevenRowGroups.sig_point (Ξ := R) D.n5 D.even hb (SevenRowGroups.on_col i) hi.2 fi q1 q2
  have hy : (sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) q).2 ≤ (sg e w.1.col β R i).2 := by
    unfold sg
    rw [ri]
    obtain ⟨j, s, hj, hj2, hs, hv⟩ := col_offset hb (SevenRowGroups.on_col i) hi.2 fi
    rw [hv, sig_eval _ _ β R q hj hs, sig_eval _ _ β R 1 hj hs]
    simp only
    obtain ⟨t0, t1⟩ := theta_mem hj hj2 q1 q2
    obtain ⟨s0, s1⟩ := theta_mem (k := 1) hj hj2 le_rfl (q1.trans q2)
    have h1 : theta w.1.n (palette w.1.col).card j 1 ≤ theta w.1.n (palette w.1.col).card j q := by
      unfold theta
      have : (1 : ℝ) ≤ q := by exact_mod_cast q1
      push_cast
      gcongr
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) t1.le h1
    linarith
  refine cross_down D.n5 D.even hb hi a2.le (by rw [cross_self]) ((min_le_right _ _).trans ?_) hy
  nlinarith

include P in
/-- **A follower of the other half that is between its row and `R` holds its leader out**, if the rank of its colour is `1`. -/
theorem mid_next (r1 : rk (palette w.1.col) a = 1) (hi : Half e b' i) (up : rowOf w.1.col R i < (plc r α c (t + 1) i).2)
    (hd : (plc r α c (t + 1) i).2 < R ∨ (tgt r α c (t + 1) i).2 < R) :
    SevenLastInside.Behind r α c b' e l' R i (t + 1) ∧ (plc r α c (t + 1) l').2 < R ∧ (tgt r α c (t + 1) l').2 < R := by
  have D := C.D
  have hL := D.lead' t
  have up0 : rowOf w.1.col R i < (plc r α c t i).2 := by
    by_contra h
    exact absurd (down_next I C O W tT P' hi.1 (not_lt.1 h)).1 (not_le.2 up)
  suffices h : SevenLastInside.Behind r α c b' e l' R i t ∧ (plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R from
    ⟨behind_next I C O W tT P P' (.inr ⟨rfl, rfl⟩) h.1, strict_next I C O W tT P h.1 up0 h.2⟩
  by_cases h0 : (plc r α c t i).2 < R ∨ (tgt r α c t i).2 < R
  · exact I.mid r1 i hi up0 h0
  rw [not_or, not_lt, not_lt] at h0
  have eR := le_antisymm (I.lo i hi.1).1.2 h0.1
  rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · exfalso
    have eR' := le_antisymm (I.lo i hi.1).2.2 h0.2
    rw [e1, e2, SevenOver.part_snd, eR, eR'] at hd
    rcases hd with hd | hd <;> linarith
  rw [e2, eR] at hd
  have hd := hd.resolve_left (lt_irrefl _)
  rcases I.foll C O W tT P' hi.1 hl with h1 | ⟨β, p, hp, oi, q, q1, q2, e3, cl, -, -⟩ | ⟨-, -, -, -, h1, -⟩
  · rw [h1, eR] at hd; exact absurd hd (lt_irrefl _)
  swap
  · linarith [h1.2]
  obtain rfl := own_unique hp.1 hL.1 (SevenRowGroups.on_col i) oi.2 hi.2
  have S := I.spot C W
  obtain rfl := S.tm.lead_one hp hL
  have ig : i ≠ g := fun h => D.ne (own_unique (D.lead t).1 hL.1 (SevenRowGroups.on_col i) (h ▸ C.hg.2) hi.2)
  have fi := SevenRowGroups.foll_far hi.1 hL.1
  rw [at_col D.n5 (D.cells t) hi.1] at e3
  obtain ⟨a1, a2, -⟩ := SevenRowGroups.sig_point (Ξ := R) D.n5 D.even hL.1 (SevenRowGroups.on_col i) hi.2 fi q1 q2
  rw [← e3] at a1 a2
  have c0 : 0 ≤ cross e w.1.col β R i (plc r α c t p) := by rw [e3]; exact sig_below C hL.1 hi (by rw [C.one i hi.1 ig]; exact r1) q1 q2
  have near : ∀ f, Half e β f → away e β f < away e β i → (plc r α c t f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f := fun f hf lt => by
    have h1 := cl f hf lt
    refine ⟨h1.le, ?_⟩
    rcases I.fall f hf.1 with h2 | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · exact h2.trans h1.le
    · linarith [h2.1, rowOf_le w.1.col R f]
    · linarith [rowOf_le w.1.col R f]
  have T : (tgt r α c t p).2 < R ∧ 0 ≤ cross e w.1.col β R i (tgt r α c t p) := by
    rcases I.way' with ⟨h1, h2⟩ | ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, hq⟩
    · exact ⟨h1.trans_lt a2, cross_down D.n5 D.even hL.1 hi a2.le c0 ((min_le_right _ _).trans h2) h1⟩
    · obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hf
      obtain ⟨i1, i2, -⟩ := of_half D.n5 (D.cells t) hi
      have dec := S.tm.way_decode (Ξ := R) (s := u) hL.1 f1.foll f2 i1.foll i2 u0 u1 q1 q2 (by
        rw [sg_eq D.n5 (D.cells t) hf.1, at_col D.n5 (D.cells t) hi.1, ← e3, p1]; rfl)
      obtain ⟨rfl, rfl, -⟩ := dec
      have : u' = 1 := le_antisymm u1' (by
        by_contra h
        exact absurd (hq (not_le.1 h)) (not_le.2 up0))
      subst this
      rw [p2, ← p1]; exact ⟨a2, c0⟩
  exact ⟨⟨hi, ⟨a2.le, T.1.le⟩, ⟨c0, T.2⟩, near⟩, a2, T.1⟩

include P in
/-- **The stage goes on**, or a follower is on its row. -/
theorem st_next (nd : ¬ ∃ f, Fol e f ∧ (plc r α c t f).2 ≤ rowOf w.1.col R f) (A : Apart r α c e b' l' R t) : Apart r α c e b' l' R (t + 1) := by
  have D := C.D
  have hL := D.lead' t
  have four : (∃ f, Half e b' f ∧ (plc r α c t f).2 ≤ R - 3 / 4 ∧ (tgt r α c t f).2 ≤ R - 3 / 4) → Apart r α c e b' l' R (t + 1) := by
    rintro ⟨f, hf, h⟩
    rcases low_next I C O W tT P' hf.1 h with h1 | ⟨-, h1, h2⟩
    · exact .inr (.inr (.inl ⟨f, hf, h1⟩))
    · exact .inr (.inr (.inl ⟨f, hf, h1.2, h2.2⟩))
  -- a follower far below stays so
  have hang : ∀ {y : ℝ} {f}, Fol e f → (plc r α c t f).2 < y - 3 / 4 → (tgt r α c t f).2 < y - 3 / 4 → Apart r α c e b' l' R (t + 1) ∨
      ((plc r α c (t + 1) f).2 < y - 3 / 4 ∧ (tgt r α c (t + 1) f).2 < y - 3 / 4) := fun {y f} hf h1 h2 => by
    rcases low_next I C O W tT P' (q := max (plc r α c t f).2 (tgt r α c t f).2) hf ⟨le_max_left _ _, le_max_right _ _⟩ with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · exact .inr ⟨h3.trans_lt (max_lt h1 h2), h4.trans_lt (max_lt h1 h2)⟩
    · exact .inl (.inr (.inr (.inl ⟨f, h3, h4.2, h5.2⟩)))
  have hang' : ∀ {y : ℝ} {f}, y ≤ R → Fol e f → (plc r α c t f).2 < y - 3 / 4 → (tgt r α c t f).2 < y - 3 / 4 ∨ Apart r α c e b' l' R (t + 1) := fun {y f} yR hf h1 => by
    rcases I.fall f hf with h2 | ⟨h2, h3, h4⟩ | ⟨-, h2, -⟩
    · exact .inl (h2.trans_lt h1)
    · exact .inr (four ⟨f, h2, h3.2, h4.2⟩)
    · linarith
  -- a good look from a height below `R`
  have good : (plc r α c t l').2 < R → GoodAt r α c l' t → plc r α c (t + 1) l' = plc r α c t l' → Apart r α c e b' l' R (t + 1) := fun y hG e2 => by
    obtain ⟨-, f, hf, u, u', u0, -, u0', -, p1, p2, -, m2⟩ := I.good C W P hL hG
    obtain ⟨a1, a2, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hf.1 hf.2
    have up0 : 0 < u := by
      rcases u0.eq_or_lt with h | h
      · rw [p1, ray_snd, ← h] at y; linarith
      · exact h
    rcases u0'.eq_or_lt with h0 | h0
    · exact absurd ⟨f, hf.1, (m2 (by rw [← h0]; exact up0)).le⟩ nd
    · left
      rw [e2, p1, p2, ray_offs D.b0', ray_offs D.b0', ray_snd, ray_snd]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  rcases A with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2, f, hf, h3, h4⟩ | h1 | ⟨h1, h2⟩
  · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · left
      rw [e1, e2, SevenOver.part_fst, SevenOver.part_snd, SevenReturns.offs_mix D.b0']
      exact ⟨⟨mix_lt b0 b1 h1 h2, h2⟩, mix_lt b0 b1 h3 h4, h4⟩
    by_cases hG : Snd w.1.col (plc r α c t) l'
    · exact good h3 ⟨hl, hG⟩ (by rw [e2])
    have y := (I.bad_low C O W tT (.inr ⟨rfl, rfl⟩) ⟨hl, hG⟩).1
    rcases I.bad C O W tT ⟨hl, hG⟩ with h5 | ⟨h5, f, hf, h6⟩ | ⟨h5, -⟩
    · refine .inr (.inr (.inr ?_)); rw [e2]; constructor <;> linarith
    · rcases hang' h3.le hf h6 with h7 | h7
      swap
      · exact h7
      rcases hang hf h6 h7 with h8 | h8
      · exact h8
      · refine .inr (.inl ?_); rw [e2] at h8 ⊢; exact ⟨h5, h3, f, hf, h8⟩
    · left; rw [e2, h5]; exact ⟨⟨h1, h1⟩, h3, y.trans_lt h3⟩
  · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have ey : (plc r α c (t + 1) l').2 = (plc r α c t l').2 := by rw [e1, SevenOver.part_snd, h1]; ring
      rcases hang hf h3 h4 with h8 | h8
      · exact h8
      · refine .inr (.inl ?_); rw [ey, e2]; exact ⟨h1, h2, f, hf, h8⟩
    by_cases hG : Snd w.1.col (plc r α c t) l'
    · exact good h2 ⟨hl, hG⟩ (by rw [e2])
    have y := (I.bad_low C O W tT (.inr ⟨rfl, rfl⟩) ⟨hl, hG⟩).1
    rcases I.bad C O W tT ⟨hl, hG⟩ with h5 | ⟨h5, -⟩ | ⟨-, h5⟩
    · refine .inr (.inr (.inr ?_)); rw [e2]; constructor <;> linarith
    · rcases hang hf h3 h4 with h8 | h8
      · exact h8
      · refine .inr (.inl ?_); rw [e2] at h8 ⊢; exact ⟨h5, h2, f, hf, h8⟩
    · linarith [h5 f hf]
  · exact four h1
  · refine .inr (.inr (.inr ?_))
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]; exact ⟨mix_le b0 b1 h1 h2, h2⟩
    rw [e2]; refine ⟨h1, ?_⟩
    by_cases hG : Snd w.1.col (plc r α c t) l'
    · exfalso
      obtain ⟨-, f, hf, u, u', u0, u1, -, -, p1, -⟩ := I.good C W P hL ⟨hl, hG⟩
      obtain ⟨-, a2, a3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hL.1 hf.1 hf.2
      rw [p1, ray_snd] at h1; nlinarith
    · exact (I.bad_low C O W tT (.inr ⟨rfl, rfl⟩) ⟨hl, hG⟩).1.trans h1

include P in
/-- **One event keeps the invariant**, as long as no leader is outside and two followers of one half rest on `R`. -/
theorem inv_next : Inv r α c e b b' l l' g a R (t + 1) := by
  have D := C.D
  obtain ⟨y1, w1⟩ := lead_next I C O W tT P P' (.inl ⟨rfl, rfl⟩) I.yl I.way
  obtain ⟨y2, w2⟩ := lead_next I C O W tT P P' (.inr ⟨rfl, rfl⟩) I.yl' I.way'
  refine ⟨fun f hf => (fol_next I C O W tT P' f hf).1, fun f hf => (fol_next I C O W tT P' f hf).2, y1, y2, w1, w2, ?_,
    fun r1 i hi => mid_next I C O W tT P P' r1 hi⟩
  by_cases nd : ∃ f, Fol e f ∧ (plc r α c t f).2 ≤ rowOf w.1.col R f
  · obtain ⟨f, hf, h⟩ := nd
    exact .inl ⟨f, hf, (down_next I C O W tT P' hf h).1⟩
  obtain ⟨h1, h2⟩ := I.st.resolve_left nd
  refine .inr ⟨fun f hf fg => ?_, st_next I C O W tT P P' nd h2⟩
  obtain ⟨p1, p2⟩ := h1 f hf fg
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, SevenOver.part_snd, p1, p2]; exact ⟨by ring, rfl⟩
  rw [e2]; refine ⟨p1, ?_⟩
  rcases I.foll C O W tT P' hf.1 hl with h3 | ⟨β, p, hp, oi, q, q1, q2, -, cl, -, -⟩ | ⟨-, -, h3, -⟩
  · exact h3.trans p1
  · obtain rfl := own_unique hp.1 (D.lead t).1 (SevenRowGroups.on_col f) oi.2 hf.2
    exact absurd ⟨g, C.hg.1, (cl g C.hg (C.first f hf fg)).le⟩ nd
  · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (SevenRowGroups.on_col f) hf.2 h3.2) D.ne

end step

/-! ## Few returns, and no long stretch of good views -/

/-- **A stretch from `s` to `T`** in which the invariant holds, no leader is outside, and two followers of one half rest on `R`. -/
structure Stretch (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (s T : ℕ) : Prop where
  C : Cast r α c e b b' l l' g a
  O : Opn r α c e b b' l l' T
  inv : ∀ t, s ≤ t → t ≤ T → Inv r α c e b b' l l' g a R t
  win : ∀ t, s ≤ t → t ≤ T → Within r α c b b' l l' t
  pair : ∀ t, s ≤ t → t ≤ T → Pair r α c e R t

/-- **The count of a stretch**, from its pieces: if every stretch of `Q` has a bad look in 26 epochs, a good look of each leader in `2 N + 3` epochs, and `Chain`s of `2 m < n`, it is not `Q` for `n (2 N + 29)` epochs.  `Stretch.ends` and `SevenLastPairLost.Tail.ends` apply it. -/
theorem ends_of {N : ℕ} {Q : ℕ → ℕ → Prop} (hQ : Q s T) (hmono : ∀ s₀ T₀ s₁ T₁, s₀ ≤ s₁ → T₁ ≤ T₀ → Q s₀ T₀ → Q s₁ T₁)
    (hbad : ∀ s₀ T₀, Q s₀ T₀ → r.EpochsBetween (25 + 1) s₀ T₀ → ∃ q p, s₀ ≤ q ∧ q ≤ T₀ ∧ (p = l ∨ p = l') ∧ BadAt r α c p q)
    (hgood : ∀ s₀ T₀, Q s₀ T₀ → r.EpochsBetween (N + (N + 2) + 1) s₀ T₀ → ∀ p, (p = l ∨ p = l') → ∃ t, s₀ ≤ t ∧ t < T₀ ∧ GoodAt r α c p t)
    (hchain : ∀ p, (p = l ∨ p = l') → ∀ m, Chain r α c p s m T → 2 * m < w.1.n)
    (hE : r.EpochsBetween (w.1.n * ((N + (N + 2) + 1) + (25 + 1))) s T) : False := by
  have key : ∀ k t, r.EpochsBetween (k * ((N + (N + 2) + 1) + (25 + 1))) s t → t ≤ T → ∃ m m', m + m' = k ∧ Chain r α c l s m t ∧ Chain r α c l' s m' t := by
    intro k
    induction k with
    | zero =>
      intro t _ _
      exact ⟨0, 0, rfl, ⟨fun _ => s, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩, ⟨fun _ => s, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩⟩
    | succ k ih =>
      intro t hE ht
      rw [Nat.succ_mul] at hE
      obtain ⟨u, E₁, hE⟩ := epochs_add _ hE
      obtain ⟨u', E₂, E₃⟩ := epochs_add _ hE
      have l1 := epochs_le E₁
      have l2 := epochs_le E₂
      have l3 := epochs_le E₃
      obtain ⟨m, m', hm, H1, H2⟩ := ih u E₁ (by omega)
      obtain ⟨q, p, q1, q2, hp, hB⟩ := hbad u' t (hmono s T u' t (by omega) ht hQ) E₃
      have H₂ := hmono s T u u' l1 (by omega) hQ
      obtain ⟨v, v1, v2, hG⟩ := hgood u u' H₂ E₂ p hp
      rcases hp with rfl | rfl
      · exact ⟨m + 1, m', by omega, H1.snoc l1 v1 hG (by omega) q2 hB, H2.mono (by omega)⟩
      · exact ⟨m, m' + 1, by omega, H1.mono (by omega), H2.snoc l1 v1 hG (by omega) q2 hB⟩
  obtain ⟨m, m', hm, H1, H2⟩ := key _ T hE le_rfl
  have a1 := hchain l (.inl rfl) m H1
  have a2 := hchain l' (.inr rfl) m' H2
  omega

namespace Stretch

variable (H : Stretch r α c e b b' l l' g a R s T)

include H

theorem mono {s' T' : ℕ} (h : s ≤ s') (h' : T' ≤ T) : Stretch r α c e b b' l l' g a R s' T' :=
  ⟨H.C, SevenLastInside.opn_mono H.O h', fun t h1 h2 => H.inv t (h.trans h1) (h2.trans h'), fun t h1 h2 => H.win t (h.trans h1) (h2.trans h'),
    fun t h1 h2 => H.pair t (h.trans h1) (h2.trans h')⟩

theorem leads (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (t : ℕ) : Leads (plc r α c t) β p := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.C.D.lead t
  · exact H.C.D.lead' t

theorem b0 (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) : β ≠ 0 := by
  rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact H.C.D.b0
  · exact H.C.D.b0'

theorem low (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (h1 : s ≤ t) (h2 : t ≤ T) : (plc r α c t p).2 ≤ R ∧ (tgt r α c t p).2 ≤ R := by
  have I := H.inv t h1 h2
  rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨I.yl.1.2, I.yl.2.2⟩
  · exact ⟨I.yl'.1.2, I.yl'.2.2⟩

theorem keeps (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (B : SevenLastInside.Behind r α c β e p R f t) (h1 : s ≤ t) (h : t ≤ t') (h2 : t' ≤ T) :
    SevenLastInside.Behind r α c β e p R f t' := by
  induction t', h using Nat.le_induction with
  | base => exact B
  | succ q hq ih =>
    exact behind_next (H.inv q (by omega) (by omega)) H.C H.O (H.win q (by omega) (by omega)) (by omega) (H.pair q (by omega) (by omega)) (H.pair (q + 1) (by omega) h2) hp
      (ih (by omega))

/-- **A bad look sends a leader strictly beyond the ray.** -/
theorem bad (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (B : SevenLastInside.Behind r α c β e p R f t) (h1 : s ≤ t) (h2 : t ≤ T) (hb : BadAt r α c p t) :
    0 < cross e w.1.col β R f (tgt r α c (t + 1) p) := by
  obtain ⟨m1, m2, m3, -⟩ := (H.inv t h1 h2).bad_low H.C H.O (H.win t h1 h2) h2 hp hb
  exact cross_down_lt H.C.D.n5 H.C.D.even (H.leads hp t).1 B.half B.low.1 B.ray.1 ((min_le_right _ _).trans m2) m1 fun _ => m3

/-- At a good look a leader is behind the ray on which it is. -/
theorem on_ray {u : ℝ} (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (h1 : s ≤ t) (h2 : t ≤ T) (hG : GoodAt r α c p t) (hf : Half e β f)
    (e1 : plc r α c t p = partWay (β, R) (sg e w.1.col β R f) u) (hr : ∀ g, Half e β g → away e β g < away e β f → (plc r α c t g).2 = rowOf w.1.col R g) :
    SevenLastInside.Behind r α c β e p R f t := by
  refine ⟨hf, H.low hp h1 h2, ?_, fun g hg lt => ⟨(hr g hg lt).le, ?_⟩⟩
  · rw [(H.C.D.look hG.1).1, e1, cross_ray (H.b0 hp), cross_self, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · rcases (H.inv t h1 h2).fall g hg.1 with h | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h.trans (hr g hg lt).le
    · linarith [h.1, rowOf_le w.1.col R g, hr g hg lt]
    · linarith [rowOf_le w.1.col R g, hr g hg lt]

/-- **From every good look on** a leader is not above the ray of some follower. -/
theorem behind (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (h1 : s ≤ t) (h2 : t ≤ T) (hG : GoodAt r α c p t) : ∃ f, SevenLastInside.Behind r α c β e p R f t := by
  have D := H.C.D
  have hL := H.leads hp t
  obtain ⟨-, f, hf, u, _, u0, -, _, -, p1, _, m2, -⟩ := (H.inv t h1 h2).good H.C (H.win t h1 h2) (H.pair t h1 h2) hL hG
  rcases u0.eq_or_lt with h0 | h0
  · obtain ⟨f₀, h3, h4⟩ := nearest (by have := H.C.n8; omega) D.even (D.cells t) ((H.inv t h1 h2).spot H.C (H.win t h1 h2)).tm hL.1
    refine ⟨f₀, h3, H.low hp h1 h2, ?_, fun g hg lt => absurd lt (h4 g hg)⟩
    rw [(D.look hG.1).1, p1, ← h0, cross_ray (H.b0 hp), zero_mul]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨f, H.on_ray hp h1 h2 hG hf p1 (m2 (.inl h0))⟩

/-- **The return is strictly farther.** -/
theorem farther (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (B : SevenLastInside.Behind r α c β e p R f t) (h1 : s ≤ t) (hb : BadAt r α c p t) (lt : t < t') (h2 : t' ≤ T)
    (hG : GoodAt r α c p t') : ∃ f' v, away e β f < away e β f' ∧ v ≤ t' ∧ t < v ∧ SevenLastInside.Behind r α c β e p R f' v := by
  have D := H.C.D
  have hex : ∃ v, t < v ∧ v ≤ t' ∧ GoodAt r α c p v := ⟨t', lt, le_rfl, hG⟩
  obtain ⟨⟨v1, v2, v3⟩, hmin⟩ := And.intro (Nat.find_spec hex) (fun q (hq : q < Nat.find hex) => Nat.find_min hex hq)
  generalize Nat.find hex = v at v1 v2 v3 hmin
  have all : ∀ q, t + 1 ≤ q → q ≤ v → 0 < cross e w.1.col β R f (tgt r α c q p) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ => H.bad hp B h1 (by omega) hb
    | succ q hq ih =>
      intro h
      rcases D.one q p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]; exact ih (by omega)
      · exact H.bad hp (H.keeps hp B h1 (by omega) (by omega)) (by omega) (by omega) ⟨hl, fun h' => hmin q (by omega) ⟨by omega, by omega, hl, h'⟩⟩
  have hv := all v v1 le_rfl
  have sv : s ≤ v := by omega
  have vT : v ≤ T := by omega
  have hL := H.leads hp v
  obtain ⟨-, f', hf', u, _, u0, -, _, -, p1, _, m2, -⟩ := (H.inv v sv vT).good H.C (H.win v sv vT) (H.pair v sv vT) hL v3
  rw [(D.look v3.1).1, p1, cross_ray (H.b0 hp)] at hv
  have up : 0 < u := lt_of_le_of_ne u0 fun h => by rw [← h, zero_mul] at hv; exact lt_irrefl _ hv
  exact ⟨f', v, far_of_cross D.n5 D.even hL.1 B.half hf' (pos_of_mul_pos_right hv u0), v2, v1, H.on_ray hp sv vT v3 hf' p1 (m2 (.inl up))⟩

/-- **The number of returns is bounded**: good looks, with a bad look between any two that follow each other, are fewer than `n / 2`. -/
theorem returns (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) {u : ℕ → ℕ} {m : ℕ} (hu : ∀ i ≤ m, s ≤ u i ∧ u i ≤ T ∧ GoodAt r α c p (u i))
    (hb : ∀ i < m, ∃ q, u i ≤ q ∧ q < u (i + 1) ∧ BadAt r α c p q) : 2 * (m + 1) < w.1.n := by
  have D := H.C.D
  have hB := (H.leads hp 0).1
  have key : ∀ i ≤ m, ∃ f, SevenLastInside.Behind r α c β e p R f (u i) ∧ (i : ℝ) + 1 ≤ away e β f := by
    intro i
    induction i with
    | zero =>
      intro h
      obtain ⟨a1, a2, a3⟩ := hu 0 h
      obtain ⟨f, B⟩ := H.behind hp a1 a2 a3
      obtain ⟨k, k1, -, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B.half
      exact ⟨f, B, by rw [k2]; have : (1 : ℝ) ≤ k := by exact_mod_cast k1
                      push_cast; linarith⟩
    | succ i ih =>
      intro h
      obtain ⟨f, B, hf⟩ := ih (by omega)
      obtain ⟨q, q1, q2, q3⟩ := hb i (by omega)
      obtain ⟨a1, -, -⟩ := hu i (by omega)
      obtain ⟨c1, c2, c3⟩ := hu (i + 1) h
      obtain ⟨f', v, lt, v2, v1, B'⟩ := H.farther hp (H.keeps hp B a1 q1 (by omega)) (by omega) q3 q2 c2 c3
      obtain ⟨k, -, -, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B.half
      obtain ⟨k', -, -, k2', -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B'.half
      refine ⟨f', H.keeps hp B' (by omega) v2 c2, ?_⟩
      rw [k2, k2'] at lt
      rw [k2] at hf
      rw [k2']
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast lt
      push_cast; linarith
  obtain ⟨f, B, hf⟩ := key m le_rfl
  obtain ⟨k, -, k1, k2, -⟩ := polar (col := w.1.col) (Ξ := R) D.n5 D.even hB B.half
  rw [k2] at hf
  have : m + 1 ≤ k := by exact_mod_cast hf
  omega

theorem chain (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) {m : ℕ} (h : Chain r α c p s m T) : 2 * m < w.1.n := by
  obtain ⟨u, h1, h2, -⟩ := h
  cases m with
  | zero => have := H.C.n8; omega
  | succ m => exact H.returns hp (fun i hi => h1 i (by omega)) fun i hi => h2 i (by omega)

/-- After a look of a leader, all of whose looks are good, it goes along a ray. -/
theorem rays (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hS : ∀ t, s ≤ t → t ≤ T → r.Looks t p → Snd w.1.col (plc r α c t) p) {v : ℕ} (sv : s ≤ v) (hl : r.Looks v p) :
    ∀ t, v + 1 ≤ t → t ≤ T → Rays r α c e β p R t := by
  have D := H.C.D
  have go : ∀ q, s ≤ q → q + 1 ≤ T → r.Looks q p → Rays r α c e β p R (q + 1) := fun q h1 h2 hq => by
    obtain ⟨-, f, hf, u, u', u0, u1, u0', u1', p1, p2, -, m⟩ :=
      (H.inv q h1 (by omega)).good H.C (H.win q h1 (by omega)) (H.pair q h1 (by omega)) (H.leads hp q) ⟨hq, hS q h1 (by omega) hq⟩
    have e2 := (D.look hq).2.1
    refine ⟨f, hf, u, u', u0, u1, u0', u1', by rw [e2]; exact p1, p2, fun h => by rw [e2]; exact (m h).le⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => go v sv h hl
  | succ q hq ih =>
    intro h
    rcases D.one q p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl', -⟩
    swap
    · exact go q (by omega) h hl'
    obtain ⟨f, hf, u, u', u0, u1, u0', u1', p1, p2, m⟩ := ih (by omega)
    refine ⟨f, hf, u + γ * (u' - u), u', mix_ge b0 b1 u0 u0', mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [e2, p2], fun h' =>
      (down_next (H.inv q (by omega) (by omega)) H.C H.O (H.win q (by omega) (by omega)) (by omega) (H.pair (q + 1) (by omega) h) hf.1 (m ?_)).1⟩
    · rw [e1, p1, p2]; unfold partWay
      exact Prod.ext (by simp only; ring) (by simp only; ring)
    · by_contra h''
      have := mix_le b0 b1 (not_lt.1 h'') le_rfl
      linarith

/-- **In 26 epochs a leader has a bad look**: else all is a service, and 25 epochs of a service end in a clean state. -/
theorem bad_in (hE : r.EpochsBetween (25 + 1) s T) : ∃ q p, s ≤ q ∧ q ≤ T ∧ (p = l ∨ p = l') ∧ BadAt r α c p q := by
  by_contra hno
  have hS : ∀ p, p = l ∨ p = l' → ∀ t, s ≤ t → t ≤ T → r.Looks t p → Snd w.1.col (plc r α c t) p := fun p hp t h1 h2 hl =>
    by_contra fun hb => hno ⟨t, p, h1, h2, hp, hl, hb⟩
  have D := H.C.D
  obtain ⟨u, E, hE⟩ := hE
  have uT := epochs_le hE
  have ray : ∀ {β p}, (β = b ∧ p = l) ∨ (β = b' ∧ p = l') → ∀ t, u ≤ t → t ≤ T → Rays r α c e β p R t := fun {β p} hp t h1 h2 => by
    obtain ⟨v, v1, v2, hl⟩ := SevenSeenService.Sys.look_in E p
    exact H.rays hp (hS p (hp.imp And.right And.right)) v1 hl t (by omega) h2
  have su := E.1
  have B : SevenSeenService.Busy r α c e b b' l l' u T := by
    refine ⟨D, by have := H.C.n8; omega, fun t h1 h2 β p hp => ?_, fun t h1 h2 => ?_, fun t h1 h2 β p hp hl => ?_, fun t h1 h2 i => ?_⟩
    · have hq := D.third hp
      obtain ⟨f, hf, v, v', v0, v1, v0', v1', p1, p2, -⟩ := ray hq t h1 h2
      have S := (H.inv t (by omega) h2).spot H.C (H.win t (by omega) h2)
      obtain ⟨f1, f2, -⟩ := of_half D.n5 (D.cells t) hf
      have k1 := S.tm.way_facts (col := w.1.col) (Ξ := R) hp.1 f1.foll f2 v0 v1
      have k2 := S.tm.way_facts (col := w.1.col) (Ξ := R) hp.1 f1.foll f2 v0' v1'
      rw [sg_eq D.n5 (D.cells t) hf.1] at k1 k2
      rw [p1, p2]
      exact ⟨⟨k1.1, k2.1⟩, k1.2.1⟩
    · exact ⟨H.O.no_wait h2, no_home_in D (H.win t (by omega) h2).1 (H.win t (by omega) h2).2⟩
    · have S := (H.inv t (by omega) h2.le).spot H.C (H.win t (by omega) h2.le)
      obtain ⟨k, k', W2, ca⟩ := (H.pair t (by omega) h2.le).two H.C
      obtain ⟨h3, h4⟩ := S.lead W2 ca hp
      obtain ⟨⟨d, hd⟩, -⟩ := h4 (hS p ((D.third hp).imp And.right And.right) t (by omega) h2.le hl)
      exact ⟨⟨d, R, hd⟩, h3⟩
    · rintro ⟨hi, ⟨hl, hne⟩, home⟩
      have I := H.inv t (by omega) h2.le
      have W := H.win t (by omega) h2.le
      have ii := inner_of (I.spot H.C W).tm hi
      have fi := (fol_iff D.n5 (D.cells t)).2 ii
      rcases I.foll H.C H.O W h2.le (H.pair (t + 1) (by omega) h2) fi hl with h | ⟨β, p, hp, oi, q, q1, q2, e1, -⟩ | ⟨-, -, hi', r1, h3, -⟩
      · refine hne (Prod.ext ?_ h)
        have hc : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
        exact (at_col D.n5 hc fi).trans (at_col D.n5 (D.cells t) fi).symm
      · have h3 := home β p hp
        rw [e1, at_col D.n5 (D.cells t) fi] at h3
        exact SevenMixed.sig_off hp.1 (SevenRowGroups.on_col i) oi.2 (SevenRowGroups.foll_far fi hp.1) q1 q2 h3
      · have hr := rowOf_le w.1.col R i
        obtain ⟨-, y, -⟩ := I.mid r1 i hi' (by linarith [h3.1]) (.inl (by linarith [h3.2]))
        obtain ⟨f, hf, v, v', v0, v1, -, -, p1, -, -⟩ := ray (.inr ⟨rfl, rfl⟩) t h1 h2.le
        have h4 := home b' l' (D.lead' t)
        have h5 : offs b' (plc r α c t l').1 = 0 := by rw [h4]; exact SevenRowGroups.offs_base D.b0'
        rw [p1, ray_offs D.b0'] at h5
        have a1 := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead' t).1 hf.1 hf.2).1
        rw [p1, ray_snd, (mul_eq_zero.1 h5).resolve_right a1.ne] at y
        linarith
  obtain ⟨t, h1, h2⟩ := B.clean le_rfl hE
  exact H.O.opn t h1 (.inl h2)

/-- **In `2 N + 3` epochs each leader has a good look.**  The band is a part of the invariant. -/
theorem good_in {N : ℕ} (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hp : (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) :
    ∃ t, s ≤ t ∧ t < T ∧ GoodAt r α c p t := by
  have D := H.C.D
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks H.C.cg H.C.two H.C.mem).1
  have Dv : SevenCalls.Even r α c e := ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩
  have h5 : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R - 5 / 2 + (palette w.1.col).card + 1 := fun t h1 h2 f hf => by
    obtain ⟨⟨h3, h4⟩, -⟩ := (H.inv t h1 h2).lo f hf
    rw [hκ]
    exact ⟨h3, h4.trans (by linarith)⟩
  have h6 : ∀ t, s ≤ t → t ≤ T → ∀ i, |(plc r α c t i).2 - (R - 5 / 2)| ≤ 6 := fun t h1 h2 i => by
    have I := H.inv t h1 h2
    have key : R - 17 / 2 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ R := by
      by_cases hi : Inner w.1.n (plc r α c t i).1
      · obtain ⟨⟨h3, h4⟩, -⟩ := I.lo i ((fol_iff D.n5 (D.cells t)).2 hi)
        exact ⟨by linarith, h4⟩
      · unfold Inner at hi
        push Not at hi
        obtain ⟨β', hb, hw⟩ := hi
        rcases D.third (t := t) ⟨hb, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact I.yl.1
        · exact I.yl'.1
    exact abs_le.2 ⟨by linarith [key.1], by linarith [key.2]⟩
  rcases SevenRowsReach.look_or_over (V := R - 5 / 2) (R := 6) Dv H.O.frame ⟨g, H.C.hg.1⟩ h5 h6 (by rw [hκ]; linarith) hE (H.leads hp s) with
    ⟨t, h1, h⟩ | ⟨t, h1, h2, h⟩ | ⟨t, h1, h2, h3, h4⟩
  · exact (H.O.opn t h1 h).elim
  · exact (no_home_in D (H.win t h1 h2).1 (H.win t h1 h2).2 h).elim
  · exact ⟨t, h1, h2, h3, h4⟩

/-- **A stretch ends in time.** -/
theorem ends {N : ℕ} (hN : 20 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N + (N + 2) + 1) + (25 + 1))) s T) : False :=
  ends_of (Q := fun s₀ T₀ => Stretch r α c e b b' l l' g a R s₀ T₀) H (fun _ _ _ _ h1 h2 H' => H'.mono h1 h2) (fun _ _ H' E => H'.bad_in E)
    (fun _ _ H' E p hp => by rcases hp with rfl | rfl; exacts [H'.good_in (β := b) hN E (.inl ⟨rfl, rfl⟩), H'.good_in (β := b') hN E (.inr ⟨rfl, rfl⟩)])
    (fun p hp m h => by rcases hp with rfl | rfl; exacts [H.chain (β := b) (.inl ⟨rfl, rfl⟩) h, H.chain (β := b') (.inr ⟨rfl, rfl⟩) h]) hE

end Stretch

/-! ## From `Sent` on -/

theorem sg_inj (D : Duo r α c e b b' l l') (hb : Base w.1.n β) (hf : Half e β f) (hg : Half e β g) (h : sg e w.1.col β R f = sg e w.1.col β R g) : f = g :=
  (SevenLastInside.ray_one (R := R) (s := 1) (u := 1) D.n5 D.even hb hf hg one_pos zero_le_one (by rw [h])).1

/-- The robots of the start, from `Base8` and `Nest`. -/
theorem cast_of {H : ℝ} {N J : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {k₀ k₁ u : Fin w.1.n} (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T)
    (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (tm : Team (plc r α c s) w.1.col e) : Cast r α c e b b' l l' g a := by
  have D := K.O.duo
  have hg := half_of D.n5 (D.cells s) tm (M.fg s).foll (M.og s)
  refine ⟨D, K.n8, hg, fun h => K.ne h.symm, fun f hf fg => K.one f fg ((fol_iff D.n5 (D.cells 0)).1 hf), SevenLastLeft.only_two K, K.mem, fun f hf fg => ?_⟩
  obtain ⟨f1, f2, f3⟩ := of_half D.n5 (D.cells s) hf
  rw [← f3, ← (of_half D.n5 (D.cells s) hg).2.2]
  exact M.close s f fg f1 f2

/-- **`Sent` with `l'` strictly inside gives the invariant**, whatever the old targets of the followers in service are. -/
theorem inv_of_sent {H : ℝ} {N J : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {k₀ k₁ u : Fin w.1.n} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) : Within r α c b b' l l' s ∧ Cast r α c e b b' l l' g a ∧ Inv r α c e b b' l l' g a R s ∧ Pair r α c e R s := by
  have D := K.O.duo
  have ll := SevenLastSent.leaders_ne D
  have hB := (D.lead s).1
  have hB' := (D.lead' s).1
  have cg : ∀ {f : Fin w.1.n}, Inner w.1.n (plc r α c s f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells s)).2 hf
  have Hg : Half e b g := ⟨cg (M.fg s), by rw [← at_col D.n5 (D.cells s) (cg (M.fg s))]; exact M.og s⟩
  have eZ : Z = sg e w.1.col b R g := by rw [hZ, sg_eq D.n5 (D.cells s) Hg.1]
  obtain ⟨z1, z2, z3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hB Hg.1 Hg.2
  obtain ⟨v, v0, v1, ev⟩ := I.ray
  have ev : plc r α c s l = partWay (b, R) (sg e w.1.col b R g) v := by rw [ev, eZ]; rfl
  have W : Within r α c b b' l l' s := ⟨by rw [ev, ray_offs D.b0]; nlinarith, h0.le⟩
  have tm := team_in D W.1 W.2
  have C := cast_of K M tm
  have Hk : ∀ {k}, Inner w.1.n (plc r α c s k).1 → Own b (plc r α c s k).1 → Half e b k := fun hk ho => half_of D.n5 (D.cells s) tm hk.foll ho
  obtain ⟨tm2, h2⟩ := I.ord
  obtain ⟨S, Od⟩ : Serve w.1.col (Function.update (plc r α c s) l Z) (Function.update (tgt r α c s) l Z) R ∧ Ord w.1.col (Function.update (plc r α c s) l Z) (Function.update (tgt r α c s) l Z) R := by
    rcases h2.1 with h | F
    · exact h
    exfalso
    have k0 := (SevenLastSent.foll_ne_lead D (M.f0 s)).1
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne k0]; exact (M.f0 s).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne k0, I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have nl : ∀ {f}, Fol e f → f ≠ l := fun hf => (SevenLastSent.foll_ne_lead D ((fol_iff D.n5 (D.cells s)).1 hf)).1
  have hl' : Leads (Function.update (plc r α c s) l Z) b' l' := ⟨hB', by rw [Function.update_of_ne ll]; exact (D.lead' s).2⟩
  have sf : ∀ {β f}, Fol e f → signalFor w.1.col (Function.update (plc r α c s) l Z) β R f = sg e w.1.col β R f := fun {β f} hf => by
    unfold signalFor; rw [Function.update_of_ne (nl hf), at_col D.n5 (D.cells s) hf]; rfl
  -- the followers
  have foll : ∀ f, Fol e f → ((tgt r α c s f).2 = (plc r α c s f).2 ∧ ((plc r α c s f).2 = R ∨ (plc r α c s f).2 = rowOf w.1.col R f)) ∨
      ((rowOf w.1.col R f ≤ (tgt r α c s f).2 ∧ (tgt r α c s f).2 ≤ (plc r α c s f).2 ∧ (plc r α c s f).2 ≤ R) ∧
        ((Half e b f ∧ f = g) ∨ (Half e b' f ∧ plc r α c s l' = sg e w.1.col b' R f ∧ tgt r α c s l' = plc r α c s l'))) := fun f hf => by
    have hi := ((fol_iff D.n5 (D.cells s)).1 hf).foll
    have h3 := (S.foll f (by rw [Function.update_of_ne (nl hf)]; exact hi)).2
    rw [Function.update_of_ne (nl hf), Function.update_of_ne (nl hf)] at h3
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4, h5, β, p, hp, o, h6, h7⟩
    · exact .inl ⟨by rw [h3], h4⟩
    right
    refine ⟨⟨h3, h4, h5⟩, ?_⟩
    rw [at_col D.n5 (D.cells s) hf] at o
    rw [sf hf] at h6
    by_cases pl : p = l
    · subst pl
      left
      have hβ : β = b := by
        have hc : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
        have h8 := (Settle.same_lead D.n5 (D.cells s) hc (D.lead s)).2
        rw [I.aim] at h8
        have h9 := hp.2
        rw [Function.update_self] at h9
        exact wide_unique D.n5 hp.1 hB h9 h8
      subst hβ
      rw [Function.update_self, eZ] at h6
      exact ⟨⟨hf, o⟩, (sg_inj D hB Hg ⟨hf, o⟩ h6).symm⟩
    · right
      have h9 := hp.2
      rw [Function.update_of_ne pl] at h9 h6 h7
      rw [Function.update_of_ne pl] at h7
      obtain ⟨rfl, rfl⟩ := (D.third (t := s) ⟨hp.1, h9⟩).resolve_left fun h => pl h.2
      exact ⟨⟨hf, o⟩, h6, h7⟩
  have fall : ∀ f, Fol e f → (tgt r α c s f).2 ≤ (plc r α c s f).2 := fun f hf => by
    rcases foll f hf with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.2.1
  have rowlo : ∀ f, R - 5 / 2 ≤ rowOf w.1.col R f := fun f => by
    have h1 := (ranks C.cg C.two C.mem).1
    have h2 : rk (palette w.1.col) (w.1.col f) ≤ 2 := h1 ▸ rk_le _ _
    have h2 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ 2 := by exact_mod_cast h2
    unfold rowOf row; linarith
  -- the leader `l'`
  obtain ⟨f, hf, ho, q, q', q0, q1, q0', q1', e1, e2, -, hq⟩ := S.lead b' l' hl'
  have fF : Fol e f := by
    by_cases fl : f = l
    · subst fl
      rw [Function.update_self] at hf
      have hc : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
      have h8 := (Settle.same_lead D.n5 (D.cells s) hc (D.lead s)).2
      rw [I.aim] at h8
      exact absurd hf (fun h => tm2.not_foll (j := f) (b := b) ⟨hB, by rw [Function.update_self]; exact h8⟩ (by rw [Function.update_self]; exact h))
    · rw [Function.update_of_ne fl] at hf
      exact cg (inner_of tm hf)
  rw [Function.update_of_ne (nl fF), at_col D.n5 (D.cells s) fF] at ho
  have hf' : Half e b' f := ⟨fF, ho⟩
  rw [sf fF, Function.update_of_ne ll] at e1 e2
  rw [Function.update_of_ne (nl fF)] at hq
  have e1 : plc r α c s l' = partWay (b', R) (sg e w.1.col b' R f) q := e1
  have e2 : tgt r α c s l' = partWay (b', R) (sg e w.1.col b' R f) q' := e2
  obtain ⟨a1, a2, a3, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hB' hf'.1 hf'.2
  have qp : 0 < q := by
    rw [e1, ray_offs D.b0'] at h0
    rcases q0.eq_or_lt with h | h
    · rw [← h, zero_mul] at h0; exact absurd h0 (lt_irrefl _)
    · exact h
  refine ⟨W, C, ⟨fun f hf => ?_, fun f hf => .inl (fall f hf), ?_, ?_, ?_, ?_, ?_, fun _ i hi up hd => ?_⟩, ?_⟩
  · have h1 := rowlo f
    have h2 := rowOf_le w.1.col R f
    rcases foll f hf with ⟨h, h3 | h3⟩ | ⟨h, -⟩
    · rw [h, h3]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩
    · rw [h, h3]; exact ⟨⟨h1, by linarith⟩, h1, by linarith⟩
    · exact ⟨⟨h1.trans (h.1.trans h.2.1), h.2.2⟩, h1.trans h.1, h.2.1.trans h.2.2⟩
  · rw [I.aim, eZ, ev, ray_snd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, z2.le⟩
  · rw [e1, e2, ray_snd, ray_snd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · refine .inr ⟨g, Hg, v, 1, v0.le, v1, zero_le_one, le_rfl, ev, ?_, fun h => absurd v1 (not_le.2 h)⟩
    rw [I.aim, eZ]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
  · exact .inr ⟨f, hf', q, q', q0, q1, q0', q1', e1, e2, fun h => (hq h).le⟩
  · by_cases nd : ∃ f, Fol e f ∧ (plc r α c s f).2 ≤ rowOf w.1.col R f
    · exact .inl nd
    refine .inr ⟨fun f hf fg => ?_, .inl ?_⟩
    · rcases foll f hf.1 with ⟨h, h3 | h3⟩ | ⟨-, ⟨-, h3⟩ | ⟨h3, -⟩⟩
      · exact ⟨h3, h.trans h3⟩
      · exact absurd ⟨f, hf.1, h3.le⟩ nd
      · exact absurd h3 fg
      · exact absurd (own_unique hB hB' (SevenRowGroups.on_col f) hf.2 h3.2) D.ne
    · have qp' : 0 < q' := by
        rcases q0'.eq_or_lt with h | h
        · exact absurd ⟨f, hf'.1, (hq (by rw [← h]; exact qp)).le⟩ nd
        · exact h
      rw [e1, e2, ray_offs D.b0', ray_offs D.b0', ray_snd, ray_snd]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · have ig : i ≠ g := fun h => D.ne (own_unique hB hB' (SevenRowGroups.on_col i) (h ▸ Hg.2) hi.2)
    rcases foll i hi.1 with ⟨h, h3 | h3⟩ | ⟨-, ⟨-, h3⟩ | ⟨-, h3, h4⟩⟩
    · rw [h, h3] at hd; rcases hd with hd | hd <;> exact absurd hd (lt_irrefl _)
    · exact absurd h3 up.ne'
    · exact absurd h3 ig
    obtain ⟨-, d2, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even hB' hi.1 hi.2
    rw [h4, h3]
    refine ⟨⟨hi, by rw [h4, h3]; exact ⟨d2.le, d2.le⟩, by rw [h4, h3, cross_self]; exact ⟨le_rfl, le_rfl⟩, fun j hj lt => ?_⟩, d2, d2⟩
    have cl := (Od b' l' hl').1 i (by rw [Function.update_of_ne (nl hi.1)]; exact ((fol_iff D.n5 (D.cells s)).1 hi.1).foll)
      (by rw [Function.update_of_ne (nl hi.1), at_col D.n5 (D.cells s) hi.1]; exact hi.2) 1 one_pos le_rfl (by rw [onWay_one, sf hi.1, Function.update_of_ne ll]; exact h3)
      j (by rw [Function.update_of_ne (nl hj.1)]; exact ((fol_iff D.n5 (D.cells s)).1 hj.1).foll) (by rw [Function.update_of_ne (nl hj.1), at_col D.n5 (D.cells s) hj.1]; exact hj.2)
      (by rw [Function.update_of_ne (nl hj.1), Function.update_of_ne (nl hi.1), at_col D.n5 (D.cells s) hj.1, at_col D.n5 (D.cells s) hi.1]; exact lt)
    rw [Function.update_of_ne (nl hj.1)] at cl
    exact ⟨cl.le, (fall j hj.1).trans cl.le⟩
  · exact ⟨b, k₀, k₁, hB, ⟨fun h => by have := M.lt 0; rw [h] at this; exact lt_irrefl _ this, (K.one k₀ M.n0 (M.f0 0)).trans (K.one k₁ M.n1 (M.f1 0)).symm⟩, Hk (M.f0 s) (M.o0 s), Hk (M.f1 s) (M.o1 s),
      ⟨I.r0.1, by rw [I.r0.2]; exact I.r0.1⟩, I.r1.1, by rw [I.r1.2]; exact I.r1.1⟩

/-- **A leader outside that is not above `R`, while a follower rests on `R`, ends the start**: a follower that looks stays, so the height `R` is kept, and a homecoming to `R` would need the
leader above `R`. -/
theorem out_rest_ends {H : ℝ} {N : ℕ} (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (y : (plc r α c s l').2 ≤ R ∧ (tgt r α c s l').2 ≤ R) (hk : Fol e k)
    (rk : (plc r α c s k).2 = R ∧ (tgt r α c s k).2 = R) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  let Kp : ℕ → Prop := fun t => (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧ ((plc r α c t l').2 ≤ R ∧ (tgt r α c t l').2 ≤ R) ∧
    (plc r α c t k).2 = R ∧ (tgt r α c t k).2 = R
  have nohome : ∀ t, Kp t → ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro t ⟨⟨h1, -⟩, ⟨h2, -⟩, h3, -⟩ ⟨H', hH'⟩
    have h4 := hH'.1 k ((fol_iff D.n5 (D.cells t)).1 hk)
    have h5 := (hH'.2.1 b' l' (D.lead' t)).2
    linarith
  have key : ∀ t, s ≤ t → t ≤ T → Kp t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, y, rk⟩
    | succ t ht ih =>
      intro hT
      have hK := ih (by omega)
      obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩, i3, i4⟩ := id hK
      refine ⟨?_, ?_, ?_⟩
      · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
        · rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
          have := mix_lt b0 b1 (neg_neg_of_pos i1) (neg_neg_of_pos i2)
          exact ⟨by linarith, i2⟩
        · rw [e2]
          exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨nohome t hK, SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩
      · rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
        · rw [e1, e2]; exact ⟨mix_le b0 b1 j1 j2, j2⟩
        · rw [e2]
          exact ⟨j1, (D.bad_mono hl ⟨nohome t hK, SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).2.trans j1⟩
      · rcases D.one t k with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT'⟩
        · rw [e1, e2, SevenOver.part_snd, i3, i4]; exact ⟨by ring, rfl⟩
        · rw [e2, SevenLastMono.out_stay O (by omega) ((fol_iff D.n5 (D.cells t)).1 hk) hT' (D.lead' t) i1]; exact ⟨i3, i3⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact O.outside_end hB hR (N := N) h (fun t h1 h2 => nohome t (key t h1 h2)) (by linarith) hE

/-- **A leader that goes outside while two followers rest on `R` ends the start** (`out_rest_ends`). -/
theorem win_next {H : ℝ} {N : ℕ} (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (W : Within r α c b b' l l' t) (I : Inv r α c e b b' l l' g a R (t + 1)) (P : Pair r α c e R (t + 1))
    (hE : r.EpochsBetween (N + 2) (t + 1) T) : Within r α c b b' l l' (t + 1) := by
  have D := C.D
  obtain ⟨β, k, -, -, -, hk, -, rk, -⟩ := P
  constructor
  · by_contra hn
    obtain ⟨v, v1, v2, v3⟩ := SevenLastInside.first_outside (s := t) D D.b0 W.1 (Nat.le_succ t) (not_le.1 hn)
    have : v = t + 1 := by
      rcases Nat.lt_or_ge v (t + 1) with h | h
      · obtain rfl : v = t := by omega
        exact absurd v3.1 (not_lt.2 W.1)
      · omega
    subst this
    exact out_rest_ends O.symm hH.symm hN v3 ⟨I.yl.1.2, I.yl.2.2⟩ hk.1 rk hE
  · by_contra hn
    obtain ⟨v, v1, v2, v3⟩ := SevenLastInside.first_outside (s := t) D D.b0' W.2 (Nat.le_succ t) (not_le.1 hn)
    have : v = t + 1 := by
      rcases Nat.lt_or_ge v (t + 1) with h | h
      · obtain rfl : v = t := by omega
        exact absurd v3.1 (not_lt.2 W.2)
      · omega
    subst this
    exact out_rest_ends O hH hN v3 ⟨I.yl'.1.2, I.yl'.2.2⟩ hk.1 rk hE

/-- **From the invariants at one time, each half soon has at most one follower at rest on `R`**: `pair_lost` without `Sent`. -/
theorem pair_lost_of {H : ℝ} {N N' J T' : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (W : Within r α c b b' l l' s)
    (C : Cast r α c e b b' l l' g a) (J0 : Inv r α c e b b' l l' g a R s) (P : Pair r α c e R s) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T) :
    ∃ t, s ≤ t ∧ t < T' ∧ Within r α c b b' l l' t ∧ Inv r α c e b b' l l' g a R t ∧ Pair r α c e R t ∧ ¬ Pair r α c e R (t + 1) := by
  by_contra hno
  have TT := epochs_le hE'
  have key : ∀ t, s ≤ t → t ≤ T' → Within r α c b b' l l' t ∧ Inv r α c e b b' l l' g a R t ∧ Pair r α c e R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨W, J0, P⟩
    | succ q hq ih =>
      intro h
      obtain ⟨W, I, P⟩ := ih (by omega)
      have P' : Pair r α c e R (q + 1) := by
        by_contra hP; exact hno ⟨q, hq, by omega, W, I, P, hP⟩
      have I' := inv_next I C K.O W (by omega) P P'
      exact ⟨win_next C K.O K.low K.hN W I' P' (epochs_earlier h hE'), I', P'⟩
  exact Stretch.ends ⟨C, SevenLastInside.opn_mono K.O TT, fun t h1 h2 => (key t h1 h2).2.1, fun t h1 h2 => (key t h1 h2).1, fun t h1 h2 => (key t h1 h2).2.2⟩ hN hE

/-- **From `Sent` with `l'` strictly inside, each half soon has at most one follower at rest on `R`.**  `n (2 N' + 29)` epochs after `s`, and `N + 2` epochs before the end of the open part
of the run, there was an event after which no two followers of one half rest on `R`; up to this event the invariant holds, and no leader is outside.  Nothing is assumed of the stretch. -/
theorem pair_lost {H : ℝ} {N N' J T' : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {k₀ k₁ u : Fin w.1.n} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T')
    (hE' : r.EpochsBetween (N + 2) T' T) : ∃ t, s ≤ t ∧ t < T' ∧ Within r α c b b' l l' t ∧ Inv r α c e b b' l l' g a R t ∧ Pair r α c e R t ∧ ¬ Pair r α c e R (t + 1) := by
  obtain ⟨W, C, J0, P⟩ := inv_of_sent I K M hZ h0
  exact pair_lost_of K W C J0 P hN hE hE'

/-- **`below_of_sent_ends` without the band and without a window for `g`**: from `Sent` with `l'` strictly inside, only `k₀` and `k₁` at rest on `R` is assumed of the stretch. -/
theorem rest_ends {H : ℝ} {N N' J T' : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ} {Z : ℝ × ℝ} {k₀ k₁ u : Fin w.1.n} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α)) (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T')
    (hE' : r.EpochsBetween (N + 2) T' T) (r0 : ∀ t, s ≤ t → t ≤ T' → (plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R)
    (r1 : ∀ t, s ≤ t → t ≤ T' → (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R) : False := by
  obtain ⟨t, t1, t2, W, -, -, h⟩ := pair_lost I K M hZ h0 hN hE hE'
  have D := K.O.duo
  have tm := team_in D W.1 W.2
  exact h ⟨b, k₀, k₁, (D.lead 0).1, ⟨fun h => by have := M.lt 0; rw [h] at this; exact lt_irrefl _ this, (K.one k₀ M.n0 (M.f0 0)).trans (K.one k₁ M.n1 (M.f1 0)).symm⟩, half_of D.n5 (D.cells t) tm (M.f0 t).foll (M.o0 t),
    half_of D.n5 (D.cells t) tm (M.f1 t).foll (M.o1 t), r0 (t + 1) (by omega) (by omega), r1 (t + 1) (by omega) (by omega)⟩

end SevenLastBadInside
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
