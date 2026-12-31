module

public import MobilityMatters.Survey.Separation.Async.SevenLastPlain

@[expose] public section


/-!
# Even teams: a last step at rest, up to two states of the one-row start

Hub task 7506, after 7503 (`SevenLastPlain.lean`) and 7497 (`SevenLastFalls.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is
booked.  **This is work in progress: none of the items 1 to 4 of the task is proved in full.**  Item 2 is proved up to two states, named `Held` below.

A follower `f` is at least `3/4` off its row under `Ξ` and below `Ξ - 1/4`; the others are `SevenLastFalls.Calm` and have one colour `a`.  `R` is the row of `a` under `Ξ`.

## Results

1. **The reduction, for one view** (`service_of_good`).  If all leaders are on their base columns and one of them has a good view, then it is a view of a service with the level `R`:
   the others are exactly at `R`, both leaders are exactly at home at `R`, `f` is at `R` or on its row under `R`, and `f` does not have the colour `a`.
2. **At rest the start is over at once** (`over_of_restGood`), for all colourings.  So a good view with `f` far off keeps a start open only while some move is pending.
3. **A leader below `R` is blind** (`blind_below`) while a follower of its own half is at `R`, if some follower is more than `1/2` off its row under `Ξ`, or the other leader
   is inside and not above `R`.
4. **A blind leader ends the start** (`blind_end`): from some time on there is no homecoming and one leader, on its base column or outside, has no good view.  The followers may do
   what they like above a floor.  This needs no reading of a level, so it also serves other starts.
5. **Item 2, all but the one-row start** (`over_of_foreign_open`, `over_of_restStep_open`).  `SevenLastFalls.over_of_restStep` asks that the followers beside the one that moves
   have two colours.  Here it is enough that they differ in colour or in height, or that some leader is lower than one of them (`Uneven`).

The **one-row start** is what is left of item 2: all robots rest, a follower `g` takes a foreign colour `a` for its own, all other followers have the colour `a` and one height `R`,
and no leader is lower than `R`.  There a service, or a homecoming, can occur while the move of `g` or of a leader is pending.

6. **The reduction, over time** (`over_or_held`, `over_or_held_of_restStep`).  At the first time at which the views are not quiet, the followers other than `g` have not moved,
   `g` is exactly at `R`, and the leaders are on the home line to `R`: at `(b, R)` in a service, up to `2/5` outside in a homecoming.  Each leader rests or has its target under
   this line (`rest_or_under`).  *Under* is meant as in `Under`: strictly below the line, or more than `2/5` outside and at most as high as its level end, `R + 1/10`.
7. **A leader with its target under the home line ends the start** (`over_of_sunk`), if two followers `k₀`, `k₁` of one colour in its half hold the height `R` and one follower of
   this colour is in the other half.  From then on `k₀` never moves, the leader never comes back over the line, and there is no service and no homecoming.  A good view is final, its
   level is the one of the row of `k₀`, and it raises no leader.  If the leader has no good view for long, `blind_beside` ends the start.  Otherwise there are two final views with
   a *Look* of every follower between them, and at the second one `SevenHaltSix.over_of_fit` or `SevenLastPlain.over_of_oldNear` applies (`over_of_second`).  The other followers and
   the other leader may do what the program allows, also inside.

**What is open in item 2** (`Held`): all followers are at `R`, those other than `g` rest, the leaders are on the home line to `R`, and
* **case B**: both leaders rest and `g` has a pending target; or
* **case C, six robots only** (`held_big`): the leader of the half of `g` has a pending target and the other leader rests; nothing is said of the target of `g`, which may be
  pending too.  This half has one follower besides `g`, so `over_of_sunk` does not apply.

An earlier plan said that a leader under `R` is blind for ever.  The proof does not use this: by hand, `g` can stop on its own row and make a final view possible.

## The search

Evidence, no proof: programs outside the library, exact arithmetic modulo a prime, about 8 CPU-minutes.  "Ended" means that the program found no more proof that the start is open;
it is not a proof of `Over`.  The walks of task 7503 (`far.cpp`), followed for up to 40000 events after the first good view: 3419 walks with a good view, `(n, colours)` =
`(6, 2)`: 1944, `(8, 2)`: 866, `(10, 2)`: 279, `(6, 3)`: 207, `(8, 3)`: 123 (with three colours a colour may have one robot only, which the model does not admit).  **All ended**,
none was cut, at most 10 epochs after the first good view, and the last good *Look* of a leader was always in the same epoch as the first.

## Status

| Statement (with its hypotheses) | Status |
|---|---|
| `service_of_good` (`h : Team`, `6 ≤ n`, even, `home` leaders on their base columns, `hK` the others `Calm`, `hf` a follower, `hfar`, `hlow`, `one` one colour, `hp`, `hS` a good view) | PROVED here, one view |
| `over_of_restGood` (`D : Duo`, `6 ≤ n`, `h0` all robots rest, `hb` leaders home, `hK`, `hf`, `hfar`, `hp`, `hS`) | PROVED here, one time |
| `blind_below` (`h`, `hq`, `h0` the leader is on its base column, `hk`, `own`, `k0` the follower `k` is on its row, `low`, `bar`) | PROVED here, one view |
| Item 1, `over_of_oldLow` without `TwoBeside`: the time after such a service | OPEN |
| `blind_end` (`O : Opn`, `hB0`, `hR` the bounds of `Rel`, `hN`, `hg`; for each `J`, `s`: `Rim`, no homecoming and no good view of `l'` up to `T`, the floor `F`, one follower near one height, the target of `l'` at most `J` steps over the floor, enough epochs) | PROVED here, over time |
| `over_of_apart` (hypotheses of `SevenLastFalls.over_of_lost`, `f` at rest, and `Apart` as long as no leader has had a good view, in place of `TwoBeside`) | PROVED here, over time |
| Item 2, `over_of_foreign_open` (hypotheses of `over_of_foreign`; in place of `TwoBeside`: `cases`, another follower not of the colour `a`, or a leader, place and target, below the row of `a`, or the others at rest at two heights) | PROVED here, over time |
| Item 2, `over_of_restStep_open` (hypotheses of `over_of_restStep`; in place of `TwoBeside`: `Uneven` for each follower that moves) | PROVED here, over time |
| `over_of_sunk` (`D`, `6 ≤ n`, frame, low, sizes, `hP` followers have the colours of both leaders, `I : Idle` the three followers of one colour, `i0`, `i1`, `iu`, `S : Sunk` the state, epochs) | PROVED here, over time |
| `blind_beside` (as `blind_end`; no floor, good views excluded at the *Looks* of `l'` only, the follower `g` exactly at one height) | PROVED here, over time |
| Item 2, the one-row start, `over_or_held` (`D`, `6 ≤ n`, frame, low, sizes, `h0` rest, `hb` home, `hg`, `hl`, `V` the reading, `ha` a foreign colour, `one` one colour, `lev` one height, epochs): over in time, or `Held` at some time | PROVED here, over time |
| Item 2, `over_or_held_of_restStep` (hypotheses of `over_of_restStep` without `TwoBeside`; more epochs): over in time, or `Held` at some time | PROVED here, over time |
| `held_big` (`D`, `8 ≤ n`, `tm`, `hc₀`, `h : Held`): both leaders and all followers but `g` rest | PROVED here, one time |
| Item 2, case B: `Held` with a pending target of `g` | OPEN |
| Item 2, case C: `Held` with a pending target of the leader of the half of `g`, whether `g` rests or not, `n = 6` | OPEN |
| So `over_of_foreign` and `over_of_restStep` with neither `Uneven` nor `Held` | OPEN |
| Item 3, the place of `f` at least `3/4` off its row while its target is near it | OPEN |
| Item 4, a quantity that falls from one last step to the next | OPEN |
| Odd teams | NOT TREATED here |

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

namespace SevenLastMono

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy mem_seenBy final_near)
open SevenSeenOver (lev_gap)
open SevenLooseHalt (inner_of ne_of)
open SevenLastFalls (gap_eq Calm free_beside)

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β Ξ X R : ℝ} {p q f g k : Fin n} {a c : Fin m}

/-- A final view shows every follower within `1/4` of its row, so a follower exactly on its row under `Ξ` gives `Ξ` up to `1/4`. -/
theorem final_level (h : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p c) X) (hk : Foll n (x k).1)
    (k0 : gap col x Ξ k = 0) (hg : Foll n (x g).1) : |gap col x Ξ g| ≤ 1 / 2 := by
  have k1 := final_near hI (inner_of h hk) (ne_of h hk hp)
  have g1 := final_near hI (inner_of h hg) (ne_of h hg hp)
  rw [lev_gap, SevenHaltSix.gap_shift (Ξ := Ξ)] at k1 g1
  rw [k0] at k1
  obtain ⟨k1, k2⟩ := abs_le.1 k1
  obtain ⟨g1, g2⟩ := abs_le.1 g1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A follower whose leader is on its base column is on the level or on its row in a view of a service. -/
theorem service_good (h : Team x col e) (hp : Leads x β p) (hI : InService n (palette col) (seenBy col x p c) X) (hk : Foll n (x k).1)
    (hq : ∀ b q, Leads x b q → Own b (x k).1 → (x q).1 = b) : (x k).2 = X ∨ gap col x X k = 0 := by
  rcases hI.2.1 _ (mem_seenBy (ne_of h hk hp)) hk with (h1 | h1) | ⟨β', hβ, hog, -, q₁, hq₁, hw, h1⟩
  · exact .inl h1
  · exact .inr (sub_eq_zero.2 h1)
  · exfalso
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
    exact SevenMixed.sig_off hβ (h.onCol hk) hog hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans (hq β' j ⟨hβ, hw⟩ hog))

/-- A leader on its base column is exactly at the level in a view of a service. -/
theorem service_home {b : ℝ} (h : Team x col e) (hp : Leads x b p) (hI : InService n (palette col) (seenBy col x p c) X) (hq : Leads x β q) (h0 : (x q).1 = β) : x q = (β, X) := by
  have hm : (x q, if q = p then c else col q) ∈ seenBy col x p c := Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩
  rcases hI.2.2 β hq.1 _ hm hq.2 with h1 | ⟨z, hz, hzf, ho, ⟨s, -, -, e1, e2⟩, -⟩
  · exact h1
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  have h1 := SevenMixed.sig_off (Ξ := X) hq.1 (h.onCol hzf) ho hzf (rk_pos (K := palette col) (c := if j = p then c else col j) ?_) (rk_le _ _)
  · have e1 : (x q).1 - β = s * ((sigOf n (palette col) β X (x j, if j = p then c else col j)).1 - β) := e1
    have e2 : (x q).2 - X = s * ((sigOf n (palette col) β X (x j, if j = p then c else col j)).2 - X) := e2
    rw [h0, sub_self] at e1
    have s0 : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 h1)
    rw [s0, zero_mul] at e2
    exact Prod.ext h0 (sub_eq_zero.1 e2)
  · rw [ite_eq_right (ne_of h hzf hp)]; exact mem_palette col j

/-- **The reduction, for one view.**  All leaders are on their base columns; the followers other than `f` are `Calm` under `Ξ` and have the one colour `a`; `f` is at least `3/4`
off its row and more than `1/4` below `Ξ`.  If some leader has a good view, then it is a view of a service whose level is the row of `a` under `Ξ`: the others are exactly on this
height, **both leaders are exactly at home on it**, and `f` is on it or on its own row under it; and `f` has another colour. -/
theorem service_of_good (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j)) (hf : Foll n (x f).1) (hfar : 3 / 4 ≤ |gap col x Ξ f|)
    (hlow : (x f).2 < Ξ - 1 / 4) (one : ∀ j, j ≠ f → Foll n (x j).1 → col j = a) (hp : Leads x β p) (hS : Snd col x p) :
    (∃ c ∈ palette col, InService n (palette col) (seenBy col x p c) (row Ξ (rk (palette col) a))) ∧ col f ≠ a ∧
      (∀ j, j ≠ f → Foll n (x j).1 → (x j).2 = row Ξ (rk (palette col) a)) ∧
      ((x f).2 = row Ξ (rk (palette col) a) ∨ gap col x (row Ξ (rk (palette col) a)) f = 0) ∧
      ∀ b l, Leads x b l → x l = (b, row Ξ (rk (palette col) a)) := by
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside h hn ho f
  have k0 := (hK k hkf hk).free hkN
  obtain ⟨c, hc, -, X, hX | hX⟩ := id hS
  swap
  · exact absurd (final_level h hp hX hk k0 hf) (by linarith)
  have good : ∀ j, Foll n (x j).1 → (x j).2 = X ∨ gap col x X j = 0 := fun j hj => service_good h hp hX hj fun b q hq _ => home b q hq
  have kX : (x k).2 = X := by
    refine (good k hk).resolve_right fun k1 => ?_
    obtain rfl : X = Ξ := by rw [SevenHaltSix.gap_shift (Ξ := Ξ), k0] at k1; linarith
    rcases good f hf with h1 | h1
    · linarith
    · rw [h1, abs_zero] at hfar; norm_num at hfar
  have hR : row Ξ (rk (palette col) a) = X := by
    rw [← kX, ← one k hkf hk]
    exact (sub_eq_zero.1 k0).symm
  rw [hR]
  have all : ∀ j, j ≠ f → Foll n (x j).1 → (x j).2 = X := fun j hjf hj => by
    refine (good j hj).resolve_right fun h1 => ?_
    have h2 := (abs_le.1 (hK j hjf hj).1).1
    have h3 : (1 : ℝ) ≤ rk (palette col) (col j) := by exact_mod_cast rk_pos (mem_palette col j)
    have h4 : (rk (palette col) (col j) : ℝ) = rk (palette col) a := by rw [one j hjf hj]
    have h5 : row Ξ (rk (palette col) a) = Ξ - (rk (palette col) a + 1 / 2) := rfl
    rw [gap_eq] at h1 h2
    linarith
  refine ⟨⟨c, hc, hX⟩, fun hfa => ?_, all, good f hf, fun b l hl => service_home h hp hX hl (home b l hl)⟩
  obtain ⟨z, hz, z', hz', hzF, hzF', hne⟩ := hX.1
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hz'
  have ca : ∀ i, Foll n (x i).1 → (if i = p then c else col i) = a := fun i hi => by
    rw [ite_eq_right (ne_of h hi hp)]
    by_cases hif : i = f
    · rw [hif]; exact hfa
    · exact one i hif hi
  exact hne ((ca j hzF).trans (ca j' hzF').symm)

/-- In a view of a service a leader is at most `1/3` below the level. -/
theorem service_high {S : GridView m} {K : Finset (Fin m)} {z : ℝ × ℝ} (h : Reach n K S β X z) : X - 1 / 3 ≤ z.2 := by
  rcases h with e | ⟨q', -, -, -, ⟨s, s0, s1, -, e⟩, -⟩
  · rw [e]; simp only; linarith
  · have e' : (sigOf n K β X q').2 - X = -(Real.sin (ang n K.card β q'.1.1 (rk K q'.2)) / 3) := by
      unfold sigOf sig; ring
    rw [e'] at e
    have h1 := mul_le_mul_of_nonneg_left (Real.sin_le_one (ang n K.card β q'.1.1 (rk K q'.2))) s0
    linarith

/-- **A leader below the height `R` of a follower of its own half is blind.**  The leader `q` is on its base column, lower than `k`, which is exactly on its row under `Ξ`.  It has
no good view if some follower is more than `1/2` off its row under `Ξ`, or if some leader is off its base column and not above `k`. -/
theorem blind_below (h : Team x col e) (hq : Leads x β q) (h0 : (x q).1 = β) (hk : Foll n (x k).1) (own : Own β (x k).1) (k0 : gap col x Ξ k = 0)
    (low : (x q).2 < (x k).2)
    (bar : (∃ g, Foll n (x g).1 ∧ 1 / 2 < |gap col x Ξ g|) ∨ ∃ b l, Leads x b l ∧ (x l).1 ≠ b ∧ (x l).2 ≤ (x k).2) : ¬ Snd col x q := by
  rintro ⟨c, -, -, X, hX | hX⟩
  · have e1 : (x q).2 = X := congrArg Prod.snd (service_home h hq hX hq h0)
    have h1 := service_good h hq hX hk fun b l hl ho => by
      obtain rfl := own_unique hl.1 hq.1 (h.onCol hk) ho own
      rw [h.lead_one hl hq]; exact h0
    have h2 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
    rcases h1 with h1 | h1
    · linarith
    · rw [gap_eq] at h1; linarith
  · rcases bar with ⟨g, hg, hg'⟩ | ⟨b, l, hl, l0, l1⟩
    · exact absurd (final_level h hq hX hk k0 hg) (not_le.2 hg')
    have hm : (x l, if l = q then c else col l) ∈ seenBy col x q c := Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩
    have k1 := final_near hX (inner_of h hk) (ne_of h hk hq)
    rw [lev_gap, SevenHaltSix.gap_shift (Ξ := Ξ), k0] at k1
    have k2 := (abs_le.1 k1).2
    rw [gap_eq] at k0
    have h2 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
    rcases hX.2 b hl.1 _ hm hl.2 with h1 | h1 | h1 | ⟨-, h1 | h1⟩
    · exact l0 h1.2.1
    · exact l0 (congrArg Prod.fst h1)
    · exact l0 h1.1
    · have h3 : X - 1 / 3 ≤ (x l).2 := service_high h1
      have k3 := (abs_le.1 k1).1
      linarith
    · exact l0 h1.2.1

end static

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p f : Fin w.1.n} {t : ℕ} {Ξ β : ℝ}

/-- **Without pending moves the start is over at once**: all robots rest, the others are `Calm`, `f` is far off its row, and a leader has a good view.  No condition on the colours. -/
theorem over_of_restGood (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c t = plc r α c t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hK : ∀ j, j ≠ f → Foll w.1.n (plc r α c t j).1 → Calm w.1.col (plc r α c t) f j (gap w.1.col (plc r α c t) Ξ j)) (hf : Foll w.1.n (plc r α c t f).1)
    (hfar : 3 / 4 ≤ |gap w.1.col (plc r α c t) Ξ f|) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : Over r α c t := by
  refine (SevenLooseHalt.final_or_over D h0 hp hS).resolve_right ?_
  rintro ⟨a, -, X, hX⟩
  have tm := SevenLoosePending.team_le D fun β p hp =>
    (by rw [hb β p hp, SevenRowGroups.offs_base (SevenRowGroups.ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside tm hn D.even f
  exact absurd (final_level tm hp hX hk ((hK k hkf hk).free hkN) hf) (by linarith)

end runs

/-! ## A blind leader ends the start -/

section engine

open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn Rel)
open SevenRowGroups (ne_zero offs_base)
open SevenHaltSix (Rim rim_base at_home)
open SevenOver (HomeX)
open SevenLoosePending (team_le)
open SevenLastFalls (Lost Stray Views lost_look calm_look no_good look_read rk_close)
open SevenMixed (Turn)
open SevenHaltSix (foll_ne Fit over_of_fit over_of_leadStep absent_both haltEpochs)
open SevenLooseInner (LastStep)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t T N J : ℕ} {Ξ B D₀ H F y d : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- No homecoming, and the leader has no good view: then it stays on its base column or outside, with its target. -/
theorem rim_quiet (D : Duo r α c e b b' l l') (R : Rim r α c b' l' t) (h : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') :
    Rim r α c b' l' (t + 1) := by
  obtain ⟨R1, R2, R3⟩ := R
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [h5, h6] at h3
    simp at h3
  · unfold Rim
    rw [e2]
    have h3 := (D.bad_mono hl h).1
    exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- **A blind leader ends the start**, whatever the followers do.  From `s` on there is no homecoming and the leader `l'`, on its base column or outside, has no good view; no
follower is below `F`, and one follower `g` stays within `1/4` of one height with its target.  The quantity that falls is the target height of `l'`. -/
theorem blind_end (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hg : Inner w.1.n (plc r α c 0 g).1) : ∀ (J s : ℕ), Rim r α c b' l' s →
    (∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l') →
    (∀ τ, s ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → F ≤ (plc r α c τ i).2) →
    (∀ τ, s ≤ τ → τ ≤ T → |(plc r α c τ g).2 - y| ≤ 1 / 4 ∧ |(tgt r α c τ g).2 - y| ≤ 1 / 4) →
    (tgt r α c s l').2 ≤ F - 2 * (palette w.1.col).card - 2 + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := O.duo
  have hρ := D.step_pos
  have rims : ∀ s, Rim r α c b' l' s → (∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l') →
      ∀ τ, s ≤ τ → τ ≤ T → Rim r α c b' l' τ := by
    intro s R Q τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => R
    | succ τ hτ ih => exact fun h => rim_quiet D (ih (by omega)) (Q τ hτ (by omega))
  have column : ∀ s, Rim r α c b' l' s → (∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l') →
      r.EpochsBetween (N + 2 + 1) s T → offs b' (plc r α c s l').1 = 0 ∧ offs b' (tgt r α c s l').1 = 0 := by
    rintro s ⟨R1, R2, R3⟩ Q ⟨u, E, hE⟩
    have z : offs b' (tgt r α c s l').1 = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) R2
      obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
      exact O.outside_end hB0 hR (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => (Q τ (by omega) m2).1) hN (epochs_earlier v2.le hE)
    exact ⟨le_antisymm (not_lt.1 fun h => (R3 h).ne' z) R1, z⟩
  -- one look
  have falls : ∀ s v, Rim r α c b' l' s → (∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l') →
      (∀ τ, s ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → F ≤ (plc r α c τ i).2) →
      (∀ τ, s ≤ τ → τ ≤ T → |(plc r α c τ g).2 - y| ≤ 1 / 4 ∧ |(tgt r α c τ g).2 - y| ≤ 1 / 4) → s ≤ v → r.Looks v l' →
      r.EpochsBetween (N + 2 + 1) (v + 1) T →
      (tgt r α c (v + 1) l').2 ≤ (plc r α c v l').2 - δ / α ∧ F - 2 * (palette w.1.col).card - 2 < (tgt r α c (v + 1) l').2 := by
    intro s v R Q hF hy hsv hl hE
    have hT : v + 1 ≤ T := epochs_le hE
    obtain ⟨hno, hS⟩ := Q v hsv (by omega)
    have z := (column v (rims s R Q v hsv (by omega)) (fun τ h => Q τ (by omega)) (epochs_earlier (Nat.le_succ v) hE)).1
    rcases O.break_leg (by omega) ⟨hl, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, h2, W, hW, h3⟩ | ⟨h2, h3, W, hW, h4⟩ | ⟨-, h2, -⟩
    · exact (O.finished_end hB0 hR hl hno hS hf hN hE).elim
    · exfalso
      obtain ⟨u, E, hE⟩ := hE
      have := epochs_le hE
      obtain ⟨v', v1, v2, -, v3, v4, -⟩ := SevenLooseBreak.leg D hl E
      refine O.lost_end hB0 hR hg (s := v') (.inr (SevenLooseBreak.deep_iff.2 ?_)) hN (epochs_earlier v2.le hE)
      rw [v3, v4, h3]
      have k0 := hW.2 g (D.inner v hg)
      have k1 := abs_le.1 (hy v hsv (by omega)).1
      have k2 := abs_le.1 (hy v' (by omega) (by omega)).1
      have k3 := abs_le.1 (hy v' (by omega) (by omega)).2
      exact ⟨⟨by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩, by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩
    · refine ⟨h3, ?_⟩
      obtain ⟨⟨g', hg', hgW⟩, -⟩ := hW
      have := hF v hsv (by omega) g' hg'
      linarith
    · have z' := (column (v + 1) (rims s R Q _ (by omega) hT) (fun τ h => Q τ (by omega)) hE).2
      linarith
  intro J
  induction J with
  | zero =>
    rintro s R Q hF hy h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    obtain ⟨k1, k2⟩ := falls s v R Q hF hy v1 v3 (epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _)))
    rw [v4] at k1
    push_cast at h2
    linarith
  | succ J ih =>
    rintro s R Q hF hy h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    obtain ⟨k1, k2⟩ := falls s v R Q hF hy v1 v3 E'
    rw [v4] at k1
    push_cast at h2
    refine ih (v + 1) (rims s R Q _ (by omega) hv) (fun τ h => Q τ (by omega)) (fun τ h => hF τ (by omega)) (fun τ h => hy τ (by omega)) (by linarith)
      (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

/-! ## No service while the row is not whole -/

/-- **The places are not those of a service**: if the followers other than `f` have one colour `a` and are all on its row under `Ξ`, and `f` is on this height or on its own row
under it, then some leader is lower. -/
def Apart {n m : ℕ} (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (f : Fin n) (Ξ : ℝ) : Prop :=
  ∀ a, (∀ j, j ≠ f → Inner n (x j).1 → col j = a) → (∀ j, j ≠ f → Inner n (x j).1 → (x j).2 = row Ξ (rk (palette col) a)) →
    ((x f).2 = row Ξ (rk (palette col) a) ∨ gap col x (row Ξ (rk (palette col) a)) f = 0) → ∃ β p, Leads x β p ∧ (x p).2 < row Ξ (rk (palette col) a)

/-- No homecoming, and no leader has a good view. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l ∧ ¬ Snd w.1.col (plc r α c t) l'

/-- `SevenLastFalls.Stray`, and `f` has landed. -/
def Drift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Ξ d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop :=
  Stray r α c b b' l l' f Ξ d x₀ t ∧ Lost w.1.col f d (gap w.1.col (plc r α c t) Ξ f)

/-- What the places look like while both leaders are on their base columns. -/
theorem drift_home (D : Duo r α c e b b' l l') (tm₀ : Team x₀ w.1.col e) (hf : Inner w.1.n (plc r α c 0 f).1) (S : Stray r α c b b' l l' f Ξ d x₀ t)
    (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Foll w.1.n (plc r α c t f).1 ∧
      ∀ j, j ≠ f → Foll w.1.n (plc r α c t j).1 → Calm w.1.col (plc r α c t) f j (gap w.1.col (plc r α c t) Ξ j) := by
  have K := at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, (D.inner t hf).foll,
    fun j hjf hj => (S.calm j hjf (inner_of K.team hj)).1.same tm₀ K.team ((tm₀.same_foll K.team).1 hj)⟩

/-- **While the places are `Apart` nobody is called home and no leader has a good view.** -/
theorem quiet_of (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (tm₀ : Team x₀ w.1.col e) (hc₀ : Settle.Cells x₀ e) (hf : Inner w.1.n (plc r α c 0 f).1) (hd : 3 / 4 ≤ |d|)
    (S : Drift r α c b b' l l' f Ξ d x₀ t) (A : Apart w.1.col (plc r α c t) f Ξ) : Quiet r α c l l' t := by
  obtain ⟨S, L⟩ := S
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside tm₀ hn D.even f
  have hk' : Inner w.1.n (plc r α c t k).1 := Settle.same_inner D.n5 hc₀ (D.cells t) (inner_of tm₀ hk)
  have k0 := (S.calm k hkf hk').1.free hkN
  have good : ∀ i, (∃ β, Leads (plc r α c t) β i) → ¬ Snd w.1.col (plc r α c t) i := by
    rintro i ⟨β, hi⟩ hS
    have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS) S.rim.1
    have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim'.1
    obtain ⟨tm, home, hff, hK⟩ := drift_home D tm₀ hf S z1 z2
    by_cases one : ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col k
    · obtain ⟨-, -, h1, h2, h3⟩ := service_of_good tm hn D.even home hK hff (L.far hd) S.low.1 (fun j h1 h2 => one j h1 (inner_of tm h2)) hi hS
      obtain ⟨β', p, hp, hlt⟩ := A _ one (fun j h4 h5 => h1 j h4 h5.foll) h2
      rw [h3 β' p hp] at hlt
      exact lt_irrefl _ hlt
    · push Not at one
      obtain ⟨j, hjf, hj, hne⟩ := one
      exact no_good tm hn D.even home (fun j h1 h2 => (hK j h1 h2).1) hff (L.far hd) S.low.1 ⟨j, k, hjf, hkf, hj.foll, hk'.foll, hne⟩ hi hS
  refine ⟨?_, good l ⟨b, D.lead t⟩, good l' ⟨b', D.lead' t⟩⟩
  rintro ⟨H, h1, h2, -⟩
  have hH : H = row Ξ (rk (palette w.1.col) (w.1.col k)) := (h1 k hk').symm.trans (sub_eq_zero.1 k0)
  have one : ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col k := fun j hjf hj =>
    SevenHaltSix.level_colour (S.calm j hjf hj).1.1 (S.calm k hkf hk').1.1 ((h1 j hj).trans (h1 k hk').symm)
  obtain ⟨β, p, hp, hlt⟩ := A _ one (fun j _ hj => (h1 j hj).trans hH) (.inl ((h1 f (D.inner t hf)).trans hH))
  obtain ⟨⟨h3, -⟩, h4⟩ := h2 β p hp
  rw [h4, hH] at hlt
  linarith

/-- **A follower that looks stays, or both leaders are on their base columns**, if no leader is inside. -/
theorem stay_or_home {i : Fin w.1.n} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (R : Rim r α c b l t) (R' : Rim r α c b' l' t) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := O.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i := by
    intro β p hp h3
    have hb := ne_zero D.n5 D.even hp.1
    rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact h
    · exact absurd ⟨h, h'⟩ (O.no_wait ht)
    · exact h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3
  rcases R.1.eq_or_lt with z1 | z1
  · rcases R'.1.eq_or_lt with z2 | z2
    · exact .inr ⟨z1.symm, z2.symm⟩
    · exact .inl (out (D.lead' t) z2)
  · exact .inl (out (D.lead t) z1)

/-- **One event keeps the state** while the views are `Quiet`; no condition on the colours. -/
theorem drift_next (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (tm₀ : Team x₀ w.1.col e) (hf : Inner w.1.n (plc r α c 0 f).1) (ht : t ≤ T)
    (S : Drift r α c b b' l l' f Ξ d x₀ t) (Q : Quiet r α c l l' t) : Drift r α c b b' l l' f Ξ d x₀ (t + 1) := by
  have D := O.duo
  obtain ⟨S, L⟩ := S
  have stay : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := stay_or_home O ht S.rim S.rim'
  have lostf : Lost w.1.col f d ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) ∧ (plc r α c (t + 1) f).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) f).2 < Ξ - 1 / 4 ∧
      Lost w.1.col f d (gap w.1.col (plc r α c (t + 1)) Ξ f) := by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ f =
          gap w.1.col (plc r α c t) Ξ f + β * ((tgt r α c t f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c t) Ξ f) := by
        unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      rw [e2, e3]
      refine ⟨S.lost, ?_, S.low.2, L.mix S.lost b0 b1⟩
      rw [e1]
      show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) < _
      rcases b1.eq_or_lt with rfl | b1
      · linarith [S.low.2]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 S.low.2.le), mul_pos (sub_pos.2 b1) (sub_pos.2 S.low.1)]
    · rw [e2]
      rcases stay (D.inner t hf) hT with h | ⟨z1, z2⟩
      · rw [h]; exact ⟨L, S.low.1, S.low.1, L⟩
      · obtain ⟨tm, home, hff, hK⟩ := drift_home D tm₀ hf S z1 z2
        have := lost_look tm hn D.even hff hT home hK (d := d) L S.low.1
        exact ⟨this.1, S.low.1, this.2, L⟩
  refine ⟨⟨fun i hif hi' => ?_, lostf.1, ⟨lostf.2.1, lostf.2.2.1⟩, rim_quiet D.symm S.rim ⟨Q.1, Q.2.1⟩, rim_quiet D S.rim' ⟨Q.1, Q.2.2⟩⟩, lostf.2.2.2⟩
  have hi := D.inner t hi'
  obtain ⟨k1, k2⟩ := S.calm i hif hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ i =
        gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i) := by
      unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
    rw [e2, e3]
    exact ⟨k1.mix k2 b0 b1, k2⟩
  · rw [e2]
    refine ⟨k1, ?_⟩
    rcases stay hi hT with h | ⟨z1, z2⟩
    · rw [h]; exact k1
    · obtain ⟨tm, home, -, hK⟩ := drift_home D tm₀ hf S z1 z2
      exact (calm_look tm hn D.even hi.foll hif hT home hK).same tm tm₀ hi.foll

/-- **One follower at rest far off its row, and quiet views: the start is over in time**, all colourings.  Each time the views before it are `Quiet`, so are the views at it. -/
theorem over_of_quiet (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) f i (gap w.1.col (plc r α c t) Ξ i) ∧
      Calm w.1.col (plc r α c t) f i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)) (rest : tgt r α c t f = plc r α c t f)
    (far : 3 / 4 ≤ |gap w.1.col (plc r α c t) Ξ f|) (hD : |gap w.1.col (plc r α c t) Ξ f| ≤ D₀) (low : (plc r α c t f).2 < Ξ - 1 / 4)
    (quiet : Opn r α c e b b' l l' T → ∀ τ, t ≤ τ → τ ≤ T →
      (∀ σ, t ≤ σ → σ ≤ τ → Drift r α c b b' l l' f Ξ (gap w.1.col (plc r α c t) Ξ f) (plc r α c t) σ) →
      (∀ σ, t ≤ σ → σ < τ → Quiet r α c l l' σ) → Quiet r α c l l' τ)
    (hE : r.EpochsBetween (J + N + 4) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hR⟩ := O.rels hH
  have hf0 := D.inner 0 hf
  have S : Drift r α c b b' l l' f Ξ (gap w.1.col (plc r α c t) Ξ f) (plc r α c t) t :=
    ⟨⟨hK, .inl (by rw [rest]; rfl), ⟨low, by rw [rest]; exact low⟩, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2,
      rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩, .inl rfl⟩
  have key : ∀ τ, t ≤ τ → τ ≤ T → (∀ σ, t ≤ σ → σ ≤ τ → Drift r α c b b' l l' f Ξ (gap w.1.col (plc r α c t) Ξ f) (plc r α c t) σ) ∧
      ∀ σ, t ≤ σ → σ ≤ τ → Quiet r α c l l' σ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro hT
      have h1 : ∀ σ, t ≤ σ → σ ≤ t → Drift r α c b b' l l' f Ξ (gap w.1.col (plc r α c t) Ξ f) (plc r α c t) σ := fun σ h1 h2 => by
        obtain rfl : σ = t := by omega
        exact S
      refine ⟨h1, fun σ h2 h3 => ?_⟩
      obtain rfl : σ = t := by omega
      exact quiet O _ le_rfl hT h1 fun σ h4 h5 => by omega
    | succ τ hτ ih =>
      intro hT
      obtain ⟨i1, i2⟩ := ih (by omega)
      have S' := drift_next O hn tm hf0 (by omega) (i1 τ hτ le_rfl) (i2 τ hτ le_rfl)
      have h1 : ∀ σ, t ≤ σ → σ ≤ τ + 1 → Drift r α c b b' l l' f Ξ (gap w.1.col (plc r α c t) Ξ f) (plc r α c t) σ := fun σ h1 h2 => by
        rcases Nat.lt_or_ge τ σ with h | h
        · obtain rfl : σ = τ + 1 := by omega
          exact S'
        · exact i1 σ h1 h
      refine ⟨h1, fun σ h2 h3 => ?_⟩
      rcases Nat.lt_or_ge τ σ with h | h
      · obtain rfl : σ = τ + 1 := by omega
        exact quiet O _ (by omega) hT h1 fun σ h4 h5 => i2 σ h4 (by omega)
      · exact i2 σ h2 h
  have hT := epochs_le hE
  obtain ⟨g, -, hgf, -, hg⟩ := SevenHaltSix.foll_ne tm hn D.even f f f
  have hg0 := D.inner 0 (inner_of tm hg)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have rkle : ∀ i, (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i => by exact_mod_cast rk_le _ _
  refine blind_end O hB hR (N := N) (by linarith) hg0 (F := Ξ - (palette w.1.col).card - 1 - D₀) (y := rowOf w.1.col Ξ g) J t S.1.rim'
    (fun τ h1 h2 => ⟨((key τ h1 h2).2 τ h1 le_rfl).1, ((key τ h1 h2).2 τ h1 le_rfl).2.2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_
    (epochs_fewer hE (by omega))
  · have S := (key τ h1 h2).1 τ h1 le_rfl
    have k2 := rkle i
    by_cases hif : i = f
    · subst hif
      have k1 := S.2.close
      have k3 := (abs_le.1 hD).1
      rw [gap_eq (x := plc r α c τ)] at k1
      linarith
    · have k1 := (abs_le.1 (S.1.calm i hif hi).1.1).1
      rw [gap_eq] at k1
      linarith [(abs_nonneg _).trans hD]
  · have S := ((key τ h1 h2).1 τ h1 le_rfl).1.calm g hgf (D.inner τ hg0)
    exact ⟨S.1.1, S.2.1⟩
  · have h1 := ((hR t hT).2 g (D.inner t hg0)).2.1
    have h2 := (abs_le.1 (S.1.calm g hgf (D.inner t hg0)).1.1).2
    have h3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    rw [gap_eq] at h2
    linarith

/-- **One follower at rest far off its row, and never a service: the start is over in time**, all colourings.  `SevenLastFalls.over_of_lost` with `Apart` in place of two colours. -/
theorem over_of_apart (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) f i (gap w.1.col (plc r α c t) Ξ i) ∧
      Calm w.1.col (plc r α c t) f i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)) (rest : tgt r α c t f = plc r α c t f)
    (far : 3 / 4 ≤ |gap w.1.col (plc r α c t) Ξ f|) (hD : |gap w.1.col (plc r α c t) Ξ f| ≤ D₀) (low : (plc r α c t f).2 < Ξ - 1 / 4)
    (apart : Opn r α c e b b' l l' T → ∀ τ, t ≤ τ → τ ≤ T →
      (∀ σ, t ≤ σ → σ ≤ τ → Drift r α c b b' l l' f Ξ (gap w.1.col (plc r α c t) Ξ f) (plc r α c t) σ) →
      (∀ σ, t ≤ σ → σ < τ → Quiet r α c l l' σ) → Apart w.1.col (plc r α c τ) f Ξ)
    (hE : r.EpochsBetween (J + N + 4) t T) : ∃ u ≤ T, Over r α c u := by
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  exact over_of_quiet D hn hF hH hN hJ hb hf hK rest far hD low
    (fun O τ h1 h2 S Q => quiet_of D hn tm (D.cells _) (D.inner 0 hf) far (S τ h1 le_rfl) (apart O τ h1 h2 S Q)) hE

/-- **A low leader stays low** while the views are `Quiet`. -/
theorem low_keeps (D : Duo r α c e b b' l l') (h : (plc r α c t l').2 < y ∧ (tgt r α c t l').2 < y) :
    ∀ τ, t ≤ τ → (∀ σ, t ≤ σ → σ < τ → Quiet r α c l l' σ) → (plc r α c τ l').2 < y ∧ (tgt r α c τ l').2 < y := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => h
  | succ τ hτ ih =>
    intro Q
    obtain ⟨i1, i2⟩ := ih fun σ h1 h2 => Q σ h1 (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e2]
      refine ⟨?_, i2⟩
      rw [e1]
      show (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) < _
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 i2.le), mul_pos (sub_pos.2 b1) (sub_pos.2 i1)]
    · rw [e2]
      have q := Q τ hτ (Nat.lt_succ_self τ)
      exact ⟨i1, (D.bad_mono hl ⟨q.1, q.2.2⟩).2.trans_lt i1⟩

/-! ## A follower that takes a foreign colour for its own -/

/-- **Beside a follower `f` near a foreign row the others stay.**  The followers other than `f` have the colour `a` of this row, and each one that is off its row calls a leader,
being the closest one if `f` is left out.  Then none of them gets a new target on a *Look*. -/
theorem frozen_beside {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ ρ : ℝ} {i f : Fin n} {a : Fin m} {z : ℝ × ℝ}
    (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hif : i ≠ f) (hf : Foll n (x f).1) (hT : Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (ha : a ∈ palette col) (ne : col f ≠ a) (near : |(x f).2 - row Ξ (rk (palette col) a)| ≤ 1 / 4)
    (one : ∀ j, j ≠ f → Foll n (x j).1 → col j = a) (small : ∀ j, j ≠ f → Foll n (x j).1 → |gap col x Ξ j| ≤ 1 / 4)
    (tow : ∀ j, j ≠ f → Foll n (x j).1 → gap col x Ξ j ≠ 0 → ∃ β p, Leads x β p ∧ Towards x β j (gap col x Ξ j) ∧
      ∀ k, k ≠ f → Foll n (x k).1 → |(x j).1 - β| ≤ |(x k).1 - β|) : z = x i := by
  rcases look_read h ho hi hT home with hz | ⟨a', X, V, -⟩
  · exact hz
  exfalso
  have sh : ∀ j, gap col x X j = gap col x Ξ j - (X - Ξ) := fun j => SevenHaltSix.gap_shift
  have f1 := abs_le.1 (V.others f (Ne.symm hif) hf).1
  rw [sh, gap_eq] at f1
  obtain ⟨n1, n2⟩ := abs_le.1 near
  unfold row at n1 n2
  -- every third follower is exactly `1/4` off, and for `i` it is off on the other side
  have opp : ∀ j, j ≠ i → j ≠ f → Foll n (x j).1 → gap col x Ξ j * gap col x X j < 0 := by
    intro j hji hjf hj
    have j1 := abs_le.1 (small j hjf hj)
    have j2 := abs_le.1 (V.others j hji hj).1
    rw [sh] at j2 ⊢
    rcases Nat.lt_trichotomy (rk (palette col) (col f)) (rk (palette col) a) with hlt | h' | hlt
    · have : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
      exact mul_neg_of_neg_of_pos (by linarith [j1.1, j2.1, f1.1]) (by linarith [j1.1, j2.1, f1.1])
    · exact absurd (rk_eq_of_mem (mem_palette col f) ha h') ne
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast hlt
      exact mul_neg_of_pos_of_neg (by linarith [j1.2, j2.2, f1.2]) (by linarith [j1.2, j2.2, f1.2])
  have call : ∀ j, j ≠ i → j ≠ f → Foll n (x j).1 → ∃ β β', Base n β ∧ Base n β' ∧ β ≠ β' ∧
      (∀ k, k ≠ f → Foll n (x k).1 → |(x j).1 - β| ≤ |(x k).1 - β|) ∧
      ∀ k, k ≠ i → k ≠ f → Foll n (x k).1 → |(x j).1 - β'| ≤ |(x k).1 - β'| := by
    intro j hji hjf hj
    have h0 := opp j hji hjf hj
    obtain ⟨β, p, hp, h1, h2⟩ := tow j hjf hj fun h' => by rw [h', zero_mul] at h0; exact lt_irrefl _ h0
    obtain ⟨β', p', hp', -, h3, h4, -⟩ := (V.others j hji hj).2 fun h' => by rw [h', mul_zero] at h0; exact lt_irrefl _ h0
    refine ⟨β, β', hp.1, hp'.1, ?_, h2, fun k hki hkf hk => h4 k hki hk ((one k hkf hk).trans (one j hjf hj).symm)⟩
    rintro rfl
    rcases h1 with ⟨s1, o1⟩ | ⟨s1, o1⟩ <;> rcases h3 with ⟨s2, o2⟩ | ⟨s2, o2⟩
    · nlinarith
    · exact o2 o1
    · exact o1 o2
    · nlinarith
  obtain ⟨j, hji, hjf, -, hj⟩ := foll_ne h hn ho i f f
  obtain ⟨k, hki, hkf, hkj, hk⟩ := foll_ne h hn ho i f j
  obtain ⟨β₁, β₁', b1, b1', n1, c1, d1⟩ := call j hji hjf hj
  obtain ⟨β₂, β₂', b2, b2', n2, c2, d2⟩ := call k hki hkf hk
  by_cases h12 : β₁ = β₂
  · subst h12
    exact hkj (SevenHaltSix.only_one h ho b1 hk hj (c2 j hjf hj) (c1 k hkf hk))
  · have : β₁' = β₂ := by
      rcases (base_even ho).1 b1 with h1 | h1 <;> rcases (base_even ho).1 b1' with h2 | h2 <;> rcases (base_even ho).1 b2 with h3 | h3 <;> first
        | exact h2.trans h3.symm
        | exact absurd (h1.trans h2.symm) n1
        | exact absurd (h1.trans h3.symm) h12
    subst this
    exact hkj (SevenHaltSix.only_one h ho b2 hk hj (c2 j hjf hj) (d1 k hki hkf hk))

/-- What `g` can reach under the reading of the foreign colour `a` is within `1/4` of the row of `a`. -/
theorem lost_close {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {X v : ℝ} {g : Fin n} {a : Fin m} (V : Views col x g a X) (hv : Lost col g (gap col x X g) v) :
    |v - (rk (palette col) (col g) - rk (palette col) a)| ≤ 1 / 4 := by
  have h0 : |gap col x X g - (rk (palette col) (col g) - rk (palette col) a)| ≤ 1 / 4 := by
    have e1 : gap col x X g = (x g).2 - row X (rk (palette col) a) + (rk (palette col) (col g) - rk (palette col) a) := by unfold gap rowOf row; ring
    rw [e1, add_sub_cancel_right]; exact V.own.1
  rcases hv with rfl | ⟨c', hc', h1, h2⟩
  · exact h0
  · obtain ⟨p1, p2⟩ := abs_le.1 h0
    obtain ⟨p3, p4⟩ := abs_le.1 h2
    obtain rfl : c' = a := rk_close hc' V.mem (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact h1

/-- A foreign colour is at least `3/4` off. -/
theorem foreign_far {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {X : ℝ} {g : Fin n} {a : Fin m} (V : Views col x g a X) (ha : a ≠ col g) :
    3 / 4 ≤ |gap col x X g| := by
  obtain ⟨o1, o2⟩ := abs_le.1 (lost_close V (.inl rfl))
  rcases Nat.lt_trichotomy (rk (palette col) (col g)) (rk (palette col) a) with hlt | h | hlt
  · have : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · exact absurd (rk_eq_of_mem V.mem (mem_palette col g) h.symm) ha
  · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]; linarith

/-- **The others stay for ever** beside a follower `g` that has taken their colour `a` for its own, as long as the state is `Drift`; the views need not be `Quiet`. -/
theorem others_frozen {a : Fin w.1.m} {X : ℝ} {τ : ℕ} (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e)
    (hg : Inner w.1.n (plc r α c t g).1) (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g)
    (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (rest : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i)
    (h2 : τ ≤ T) (S : ∀ σ, t ≤ σ → σ ≤ τ → Drift r α c b b' l l' g X (gap w.1.col (plc r α c t) X g) (plc r α c t) σ) :
    ∀ σ, t ≤ σ → σ ≤ τ → ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → plc r α c σ i = plc r α c t i ∧ tgt r α c σ i = plc r α c t i := by
  have D := O.duo
  have close : ∀ {v}, Lost w.1.col g (gap w.1.col (plc r α c t) X g) v → |v - (rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) a)| ≤ 1 / 4 := lost_close V
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ i hi hi' => ⟨rfl, rest i hi hi'⟩
  | succ σ hσ ih =>
    intro hστ i hi hi'
    have ih := ih (by omega)
    obtain ⟨i1, i2⟩ := ih i hi hi'
    rcases D.one σ i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e1, e2, i1, i2]
      refine ⟨Prod.ext ?_ ?_, rfl⟩
      · show _ + β * (_ - _) = _; ring
      · show _ + β * (_ - _) = _; ring
    · rw [e2]
      refine ⟨i1, ?_⟩
      have S' := S σ hσ (by omega)
      rcases stay_or_home O (by omega) S'.1.rim S'.1.rim' (D.inner σ hi') hT with h | ⟨z1, z2⟩
      · rw [h, i1]
      obtain ⟨tm', home, hgf, hK⟩ := drift_home D tm (D.inner 0 hg) S'.1 z1 z2
      rw [← i1]
      have back : ∀ {k}, Foll w.1.n (plc r α c σ k).1 → Inner w.1.n (plc r α c t k).1 := fun hk => D.inner t (inner_of tm' hk)
      obtain ⟨q1, q2⟩ := abs_le.1 (close S'.2)
      rw [gap_eq] at q1 q2
      refine frozen_beside (Ξ := X) tm' hn D.even (D.inner σ hi').foll hi hgf hT home V.mem ha.symm ?_ (fun j hj hj' => one j hj (back hj'))
        (fun j hj hj' => (hK j hj hj').1) fun j hj hj' h0 => ?_
      · unfold row; exact abs_le.2 ⟨by linarith, by linarith⟩
      · have ej := (ih j hj (back hj')).1
        have eg : gap w.1.col (plc r α c σ) X j = gap w.1.col (plc r α c t) X j := by unfold gap; rw [ej]
        rw [eg] at h0 ⊢
        obtain ⟨β, p, hp, -, h3, h4, -⟩ := (V.others j hj (back hj').foll).2 h0
        refine ⟨β, p, (tm.same_lead tm').2 hp, by unfold Towards at h3 ⊢; rw [ej]; exact h3, fun k hk hk' => ?_⟩
        rw [ej, (ih k hk (back hk')).1]
        exact h4 k hk (back hk').foll ((one k hk (back hk')).trans (one j hj (back hj')).symm)

/-- **Item 2, all but the whole row.**  The follower `g` looks at `t` while all leaders are on their base columns, and takes the colour `a` for its own, which is not its colour.
The start is over in time in each of these cases: some other follower does not have the colour `a`; or some leader, place and target, is lower than the row of `a`; or the other
followers rest, and two of them have different heights.  `SevenLastFalls.over_of_foreign` asks for two colours beside `g`, which is a part of the first case. -/
theorem over_of_foreign_open {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g)
    (old : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) g i ((tgt r α c t i).2 - rowOf w.1.col X i))
    (cases : (∃ i, i ≠ g ∧ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∨
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).2 < row X (rk (palette w.1.col) a) ∧ (tgt r α c t p).2 < row X (rk (palette w.1.col) a)) ∨
      ((∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧
        ∃ i j, i ≠ g ∧ j ≠ g ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t i).2 ≠ (plc r α c t j).2))
    (hE : r.EpochsBetween (J + N + 4) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have r2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have r3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have r4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have e1 : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - row X (rk (palette w.1.col) a) + (rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) a) := by
    unfold gap rowOf row; ring
  have hlow : (plc r α c t g).2 < X - 1 / 4 := by unfold row at o2; linarith
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have calm : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) g i (gap w.1.col (plc r α c t) X i) := fun i hi hi' => V.calm hi hi'.foll
  have close : ∀ {v}, Lost w.1.col g (gap w.1.col (plc r α c t) X g) v → |v - (rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) a)| ≤ 1 / 4 := lost_close V
  refine over_of_apart (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) hb hg (fun i hi hi' => ⟨calm i hi hi', old i hi hi'⟩) (D.look hl).1
    (foreign_far V ha) (by rw [e1]; exact abs_le.2 ⟨by linarith, by linarith⟩) hlow ?_ hE
  intro O τ h1 h2 S Q o one lev hgo
  obtain ⟨p1, p2⟩ := abs_le.1 (close (S τ h1 le_rfl).2)
  rw [gap_eq] at p1 p2
  -- the common colour is `a`
  obtain rfl : o = a := by
    obtain ⟨j, -, hjg, -, hj⟩ := foll_ne tm hn D.even g g g
    have ho : o ∈ palette w.1.col := by rw [← one j hjg (D.inner τ (inner_of tm hj))]; exact mem_palette _ _
    rcases hgo with h | h
    · unfold row at h
      exact rk_close ho V.mem (abs_lt.2 ⟨by linarith, by linarith⟩)
    · exfalso
      rw [gap_eq] at h
      unfold row at h
      rcases Nat.lt_or_ge (rk (palette w.1.col) o + rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with h' | h'
      · have : (rk (palette w.1.col) o : ℝ) + rk (palette w.1.col) (w.1.col g) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h'
        linarith
      · have : (rk (palette w.1.col) a : ℝ) ≤ rk (palette w.1.col) o + rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h'
        linarith
  rcases cases with ⟨i, hig, hi, hne⟩ | ⟨β, p, hp, hlt⟩ | ⟨rest, i, j, hig, hjg, hi, hj, hne⟩
  · exact absurd (one i hig (D.inner τ hi)) hne
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, D.lead τ, (low_keeps D.symm hlt τ h1 fun σ h3 h4 => ⟨(Q σ h3 h4).1, (Q σ h3 h4).2.2, (Q σ h3 h4).2.1⟩).1⟩
    · exact ⟨_, _, D.lead' τ, (low_keeps D hlt τ h1 Q).1⟩
  · exfalso
    have same := others_frozen O hn tm hg V ha (fun i hi hi' => one i hi (D.inner τ hi')) rest h2 S
    have k1 := lev i hig (D.inner τ hi)
    have k2 := lev j hjg (D.inner τ hj)
    rw [(same τ h1 le_rfl i hig hi).1] at k1
    rw [(same τ h1 le_rfl j hjg hj).1] at k2
    exact hne (k1.trans k2.symm)

/-- **One common row beside a foreign reading is the row of the colour that was read.** -/
theorem views_row {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {X : ℝ} {g i : Fin n} {a : Fin m} (V : Views col x g a X)
    (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (one : ∀ j, j ≠ g → Foll n (x j).1 → col j = a)
    (lev : ∀ j k, j ≠ g → k ≠ g → Foll n (x j).1 → Foll n (x k).1 → (x j).2 = (x k).2) (hig : i ≠ g) (hi : Foll n (x i).1) :
    (x i).2 = row X (rk (palette col) a) := by
  by_contra hne
  have call : ∀ j, j ≠ g → Foll n (x j).1 → ∃ β, Base n β ∧ ∀ k, k ≠ g → Foll n (x k).1 → |(x j).1 - β| ≤ |(x k).1 - β| := by
    intro j hj hj'
    have h0 : gap col x X j ≠ 0 := by
      rw [gap_eq, one j hj hj', lev j i hj hig hj' hi]
      intro h1; exact hne (by unfold row; linarith)
    obtain ⟨β, p, hp, -, -, h4, -⟩ := (V.others j hj hj').2 h0
    exact ⟨β, hp.1, fun k hk hk' => h4 k hk hk' ((one k hk hk').trans (one j hj hj').symm)⟩
  -- three callers have only two bases
  obtain ⟨j, hji, hjg, -, hj⟩ := foll_ne h hn ho i g g
  obtain ⟨k, hki, hkg, hkj, hk⟩ := foll_ne h hn ho i g j
  obtain ⟨β₁, b1, c1⟩ := call i hig hi
  obtain ⟨β₂, b2, c2⟩ := call j hjg hj
  obtain ⟨β₃, b3, c3⟩ := call k hkg hk
  by_cases h12 : β₁ = β₂
  · subst h12; exact hji (SevenHaltSix.only_one h ho b1 hj hi (c2 i hig hi) (c1 j hjg hj))
  by_cases h13 : β₁ = β₃
  · subst h13; exact hki (SevenHaltSix.only_one h ho b1 hk hi (c3 i hig hi) (c1 k hkg hk))
  have h23 : β₂ = β₃ := by
    rcases (base_even ho).1 b1 with q1 | q1 <;> rcases (base_even ho).1 b2 with q2 | q2 <;> rcases (base_even ho).1 b3 with q3 | q3 <;> first
      | exact q2.trans q3.symm
      | exact absurd (q1.trans q2.symm) h12
      | exact absurd (q1.trans q3.symm) h13
  subst h23
  exact hkj (SevenHaltSix.only_one h ho b2 hk hj (c3 j hjg hj) (c2 k hkg hk))

/-- **The start beside `g` is not one row**: two other followers differ in colour or in height, or some leader is lower than another follower. -/
def Uneven (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  (∃ i j, i ≠ g ∧ j ≠ g ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ (w.1.col i ≠ w.1.col j ∨ (plc r α c t i).2 ≠ (plc r α c t j).2)) ∨
    ∃ β p i, Leads (plc r α c t) β p ∧ i ≠ g ∧ Inner w.1.n (plc r α c t i).1 ∧ (plc r α c t p).2 < (plc r α c t i).2

/-- An `Uneven` start beside a follower that reads a foreign colour is over in time. -/
theorem over_of_uneven {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (hU : Uneven r α c t g) (hE : r.EpochsBetween (J + N + 4) t T) : ∃ u ≤ T, Over r α c u := by
  have hb' : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine over_of_foreign_open D hn hF hH hN hJ hb' hc.1 hc.2.1 V ha (fun i hi hi' => by rw [h0]; exact V.calm hi hi'.foll) ?_ hE
  by_cases one : ∀ i, i ≠ g → Foll w.1.n (plc r α c t i).1 → w.1.col i = a
  swap
  · push Not at one
    obtain ⟨i, h1, h2, h3⟩ := one
    exact .inl ⟨i, h1, inner_of tm h2, h3⟩
  by_cases lev : ∀ i j, i ≠ g → j ≠ g → Foll w.1.n (plc r α c t i).1 → Foll w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2
  swap
  · push Not at lev
    obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := lev
    exact .inr (.inr ⟨fun k _ _ => by rw [h0], i, j, h1, h2, inner_of tm h3, inner_of tm h4, h5⟩)
  rcases hU with ⟨i, j, h1, h2, h3, h4, h5 | h5⟩ | ⟨β, p, i, hp, h1, h2, h3⟩
  · exact absurd ((one i h1 h3.foll).trans (one j h2 h4.foll).symm) h5
  · exact absurd (lev i j h1 h2 h3.foll h4.foll) h5
  · have h4 := views_row V tm hn D.even one lev h1 h2.foll
    exact .inr (.inl ⟨β, p, hp, by rw [← h4]; exact h3, by rw [h0, ← h4]; exact h3⟩)

/-- **A last step at rest**, if a follower that reads a foreign colour ends the start (`foreign`). -/
theorem over_of_restStep_of (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (foreign : ∀ g a X, SevenLooseCut.Called r α c t g → Views w.1.col (plc r α c t) g a X →
      a ≠ w.1.col g → ∃ u ≤ T, Over r α c u)
    (h : LastStep r α c t) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + 1) t T) : ∃ u ≤ T, Over r α c u := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hb' : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩
  have hE₁ := epochs_fewer hE (Nat.le_succ _)
  rcases h with ⟨g, hc, -⟩ | ⟨β, p, hp, -, hl, hS, -⟩
  swap
  · exact over_of_leadStep D hn hF hH hN (by linarith [hH.1]) h0 hb hp hl hS hE₁
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hgf := hc.1.foll
  rcases look_read tm D.even hgf (D.look hc.2.1).2.2 hb with h | ⟨a, X, V, β, s, -, -, hz, -, hs⟩
  · exact absurd h hc.2.2
  by_cases ha : a = w.1.col g
  swap
  · exact foreign g a X hc V ha
  subst ha
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  -- under the reading of `g` every follower is on its row or a true caller
  have fit : ∀ i, Foll w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := by
    intro i hi
    by_cases hig : i = g
    · subst hig
      refine ⟨V.own.1, fun h1 => ?_⟩
      obtain ⟨β, p, hp, hpc, ht, H⟩ := V.own.2 h1
      refine ⟨β, p, hp, ⟨hi, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
      by_cases hki : k = i
      · rw [hki]
      · exact H k hki hk (hkc.trans hpc)
    · obtain ⟨h1, h2⟩ := V.others i hig hi
      refine ⟨h1, fun h3 => ?_⟩
      obtain ⟨β, p, hp, hpc, ht, H, H'⟩ := h2 h3
      refine ⟨β, p, hp, ⟨hi, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
      by_cases hkg : k = g
      · rw [hkg]; exact H' (by rw [← hkg]; exact hkc.trans hpc)
      · exact H k hkg hk (hkc.trans hpc)
  by_cases hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
  · obtain ⟨hB, hR⟩ := O.rels hH
    have hg1 := (abs_le.1 (fit g hgf).1).2
    have hg2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    rw [gap_eq] at hg1
    refine hO (over_of_fit D hn hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb' β p hp).1, (hb' β p hp).2, ?_⟩)
      (fun i hi => ⟨fit i hi.foll, by rw [h0]; exact fit i hi.foll⟩) hE₁)
    have := hR t (epochs_le hE)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(this.1 g hc.1).2.1]
    · linarith [(this.2 g hc.1).2.1]
  · -- no leader has the colour of a follower, so `g` would stay
    have ab := absent_both D tm hP
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := (fit g hgf).2 h1
      exact ab β p hp g hgf hq.2.1
    have s0 : s = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := hs h1
      exact ab β p hp g hgf hq.symm
    have g1 : (plc r α c t g).2 = row X (rk (palette w.1.col) (w.1.col g)) := sub_eq_zero.1 g0
    have hc' : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    refine hc.2.2 (Prod.ext ?_ (by rw [hz, s0, ← g1]; ring))
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hc.1), Settle.inner_at D.n5 (D.cells t) hc.1]

/-- **A last step at rest ends the start in time, all but the one-row start.**  This is `SevenLastFalls.over_of_restStep` with `TwoBeside` replaced by the weaker `Uneven`:
open is only the start in which the others are one colour on one row, and no leader is lower. -/
theorem over_of_restStep_open (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (open_ : ∀ g, SevenLooseCut.Called r α c t g → Uneven r α c t g)
    (h : LastStep r α c t) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + 1) t T) : ∃ u ≤ T, Over r α c u := by
  exact over_of_restStep_of D hn hF hH hN hJ h0 hb
    (fun g _ _ hc V ha => over_of_uneven D hn hF hH hN hJ h0 hb hc V ha (open_ g hc) (epochs_fewer hE (by unfold haltEpochs; omega))) h hE

end engine

/-! ## A leader with its target under the home line -/

section under

open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn Rel)
open SevenRowGroups (ne_zero offs_base)
open SevenHaltSix (Rim rim_base Fit base_of_offs over_of_fit haltEpochs)
open SevenOver (HomeX)
open SevenLoosePending (team_le)
open SevenLastFalls (Views look_read rk_close)
open SevenMixed (Turn)
open SevenSeenInside (final_off)

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β X Ξ : ℝ} {p i k₀ k₁ u : Fin n} {a : Fin m}

/-- **The follower `k₀` calls nobody**: `k₁` and `u` have its colour, `k₁` is closer to the base `b'`, and `u` is closer to the base `b`. -/
structure Idle (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' : ℝ) (k₀ k₁ u : Fin n) : Prop where
  f0 : Foll n (x k₀).1
  f1 : Foll n (x k₁).1
  fu : Foll n (x u).1
  c1 : col k₁ = col k₀
  cu : col u = col k₀
  n1 : |(x k₁).1 - b'| < |(x k₀).1 - b'|
  nu : |(x u).1 - b| < |(x k₀).1 - b|
  own : Own b' (x k₀).1
  own1 : Own b' (x k₁).1

theorem Idle.ne1 (I : Idle x col b b' k₀ k₁ u) : k₁ ≠ k₀ := fun h => lt_irrefl _ (h ▸ I.n1)
theorem Idle.neu (I : Idle x col b b' k₀ k₁ u) : u ≠ k₀ := fun h => lt_irrefl _ (h ▸ I.nu)

/-- What a look reads under a level at which `k₀` is not on its row makes `k₀` a caller; so `k₀` is on its row. -/
theorem Idle.exact (I : Idle x col b b' k₀ k₁ u) (hB : ∀ β, Base n β → β = b ∨ β = b') (V : Views col x i a X) (h0 : k₀ ≠ i)
    (h1 : k₁ = i → a = col k₀) (hu : u = i → a = col k₀) : gap col x X k₀ = 0 := by
  by_contra h
  obtain ⟨β, p, hp, -, -, H, H'⟩ := (V.others k₀ h0 I.f0).2 h
  rcases hB β hp.1 with rfl | rfl
  · by_cases e' : u = i
    · have := H' (hu e'); rw [← e'] at this
      exact absurd this (not_le.2 I.nu)
    · exact absurd (H u e' I.fu I.cu) (not_le.2 I.nu)
  · by_cases e' : k₁ = i
    · have := H' (h1 e'); rw [← e'] at this
      exact absurd this (not_le.2 I.n1)
    · exact absurd (H k₁ e' I.f1 I.c1) (not_le.2 I.n1)

/-- The follower `k₀` is not the closest one of its colour. -/
theorem Idle.free (I : Idle x col b b' k₀ k₁ u) (hB : ∀ β, Base n β → β = b ∨ β = b')
    (h : ∃ β p, Leads x β p ∧ ∀ k, k ≠ k₀ → Foll n (x k).1 → col k = col k₀ → |(x k₀).1 - β| ≤ |(x k).1 - β|) : False := by
  obtain ⟨β, p, hp, H⟩ := h
  rcases hB β hp.1 with rfl | rfl
  · exact absurd (H u I.neu I.fu I.cu) (not_le.2 I.nu)
  · exact absurd (H k₁ I.ne1 I.f1 I.c1) (not_le.2 I.n1)

/-- In a final view `k₀` is on its row. -/
theorem Idle.final (I : Idle x col b b' k₀ k₁ u) (h : Team x col e) (hB : ∀ β, Base n β → β = b ∨ β = b') (hp : Leads x β p)
    (hI : InFinal n (palette col) (seenBy col x p a) X) : gap col x X k₀ = 0 := by
  by_contra h0
  obtain ⟨β₁, q, hq, -, H, -⟩ := final_off hI (inner_of h I.f0) (ne_of h I.f0 hp) (SevenHaltSix.lev_ne h0)
  exact I.free hB ⟨β₁, q, hq, fun k _ hf hc => H k (ne_of h hf hp) (inner_of h hf) hc⟩

/-- In a final view all followers but one have heights that `Fit` allows: the exception calls the leader that looks. -/
theorem one_bad (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) X) {g : Fin n} (hg : Foll n (x g).1) :
    ∃ f, Foll n (x f).1 ∧ ∀ i, i ≠ f → Foll n (x i).1 → Fit col x i (gap col x X i) := by
  have fits : ∀ i, Foll n (x i).1 → Fit col x i (gap col x X i) ∨ (col i = a ∧ ∀ k, Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) := by
    intro i hi
    have h1 := final_near hI (inner_of h hi) (ne_of h hi hp)
    rw [lev_gap] at h1
    by_cases h0 : gap col x X i = 0
    · rw [h0]; exact .inl Fit.zero
    obtain ⟨β₁, q, hq, hc, H, hs⟩ := final_off hI (inner_of h hi) (ne_of h hi hp) (SevenHaltSix.lev_ne h0)
    by_cases hqp : q = p
    · subst hqp
      obtain rfl := h.lead_base hq hp
      rw [ite_eq_left rfl] at hc
      exact .inr ⟨hc.symm, fun k hk hkc => H k (ne_of h hk hp) (inner_of h hk) (hkc.trans hc)⟩
    · rw [ite_eq_right hqp] at hc
      exact .inl ⟨h1, fun _ => ⟨β₁, q, hq, ⟨hi, hc.symm, fun k hk hkc => H k (ne_of h hk hp) (inner_of h hk) (hkc.trans hc)⟩, SevenHaltSix.towards_lev hs⟩⟩
  by_cases hall : ∀ i, Foll n (x i).1 → Fit col x i (gap col x X i)
  · exact ⟨g, hg, fun i _ hi => hall i hi⟩
  · push Not at hall
    obtain ⟨f, hf, hbad⟩ := hall
    obtain ⟨c1, H1⟩ := (fits f hf).resolve_left hbad
    refine ⟨f, hf, fun i hif hi => (fits i hi).resolve_right fun ⟨c2, H2⟩ => hif ?_⟩
    exact SevenHaltSix.only_one h ho hp.1 hi hf (H2 f hf c1) (H1 i hi c2)

/-- A leader inside is at most `1/3` below the level of a good view, or nothing is there to decide. -/
theorem inside_high (hI : InFinal n (palette col) (seenBy col x p a) X) (hb : Leads x β i) (hin : (x i).1 ≠ β) : X - 1 / 3 ≤ (x i).2 := by
  have hm : (x i, if i = p then a else col i) ∈ seenBy col x p a := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rcases hI.2 β hb.1 _ hm hb.2 with h1 | h1 | h1 | ⟨-, h1 | h1⟩
  · exact absurd h1.2.1 hin
  · exact absurd (congrArg Prod.fst h1) hin
  · exact absurd h1.1 hin
  · exact service_high h1
  · exact absurd h1.2.1 hin

/-- After a look in a view of a service that is not final, place and target of the leader are not above the level. -/
theorem service_target {z : ℝ × ℝ} {ρ : ℝ} (h : Team x col e) (hodd : ¬ Odd n) (hp : Leads x β p) (hT : Turn col x p ρ z) (hI : InService n (palette col) (seenBy col x p a) X)
    (hno : ¬ ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X) : (x p).2 ≤ X ∧ z.2 ≤ X := by
  obtain ⟨S, -⟩ := SevenSeenService.lead_look h hp hT hI hno
  obtain ⟨f, hf, hown, s, s', s0, -, s0', -, e1, e2, -⟩ := S.lead β p hp
  have k := (SevenRowGroups.sig_point (Ξ := X) h.n5 (fun ho => ?_) hp.1 (h.onCol hf) hown hf (rk_pos (mem_palette col f)) (rk_le _ _)).2.1
  · rw [Function.update_self] at e2
    have e1 := congrArg Prod.snd e1
    have e2 := congrArg Prod.snd e2
    have k : (signalFor col x β X f).2 < X := k
    unfold onWay at e1 e2
    simp only at e1 e2
    constructor <;> nlinarith
  · exact hodd ho

/-- **The follower `k₀` holds its height** in a look with all leaders at home. -/
theorem Idle.hold₀ (I : Idle x col b b' k₀ k₁ u) (h : Team x col e) (ho : ¬ Odd n) (hB : ∀ β, Base n β → β = b ∨ β = b') {ρ : ℝ} {z : ℝ × ℝ}
    (hT : Turn col x k₀ ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (near : |(x k₁).2 - (x k₀).2| ≤ 1 / 4) : z.2 = (x k₀).2 := by
  rcases look_read h ho I.f0 hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, hs'⟩
  · rfl
  have v1 := abs_le.1 (V.others k₁ I.ne1 I.f1).1
  have v0 := abs_le.1 V.own.1
  have n1 := abs_le.1 near
  rw [gap_eq, I.c1] at v1
  obtain rfl : a = col k₀ := by
    refine rk_close V.mem (mem_palette col k₀) (abs_lt.2 ?_)
    unfold row at v0
    constructor <;> linarith [v1.1, v1.2, v0.1, v0.2, n1.1, n1.2]
  have h0 : (x k₀).2 - row X (rk (palette col) (col k₀)) = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, -, -, H⟩ := V.own.2 h0
    exact I.free hB ⟨β, p, hp, H⟩
  have s0 : s = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, -, H⟩ := hs' h0
    exact I.free hB ⟨β, p, hp, H⟩
  rw [hz, s0]; linear_combination (-β) * h0

/-- **The follower `k₁` stays within `1/4` of the height of `k₀`** in a look with all leaders at home. -/
theorem Idle.hold₁ (I : Idle x col b b' k₀ k₁ u) (h : Team x col e) (ho : ¬ Odd n) (hB : ∀ β, Base n β → β = b ∨ β = b') {ρ : ℝ} {z : ℝ × ℝ}
    (hT : Turn col x k₁ ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (near : |(x k₁).2 - (x k₀).2| ≤ 1 / 4) : |z.2 - (x k₀).2| ≤ 1 / 4 := by
  rcases look_read h ho I.f1 hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact near
  have v1 := abs_le.1 (V.others k₀ I.ne1.symm I.f0).1
  have v0 := abs_le.1 V.own.1
  have n1 := abs_le.1 near
  obtain rfl : a = col k₀ := by
    rw [gap_eq] at v1
    refine rk_close V.mem (mem_palette col k₀) (abs_lt.2 ?_)
    unfold row at v0
    constructor <;> linarith [v1.1, v1.2, v0.1, v0.2, n1.1, n1.2]
  have h0 := I.exact hB V I.ne1.symm (fun _ => rfl) fun _ => rfl
  rw [gap_eq] at h0
  have s1 := abs_le.1 hs
  have e1 : z.2 - (x k₀).2 = ((x k₁).2 - (x k₀).2) + β * (s - ((x k₁).2 - (x k₀).2)) := by
    rw [hz]; unfold row; linear_combination (-β) * h0
  rw [e1]
  exact abs_le.2 ⟨by nlinarith [n1.1, s1.1], by nlinarith [n1.2, s1.2]⟩

/-- **A leader that looks at a homecoming** goes towards the home place on its base column. -/
theorem home_look {H ρ : ℝ} {z : ℝ × ℝ} (hn : 5 ≤ n) (hl : Leads x β i) (hH : HomeX x H) (hT : Turn col x i ρ z) :
    ∃ H', HomeX x H' ∧ ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ z = partWay (x i) (β, H') s := by
  obtain ⟨Q, σ, s, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  rcases hs with ⟨-, H', hH', ⟨hu, -⟩ | ⟨-, b'', hb'', hw'', rfl⟩⟩ | ⟨hno, -⟩
  · exact absurd hl.2 (hu β hl.1)
  · obtain rfl := wide_unique hn hb'' hl.1 hw'' hl.2
    exact ⟨_, (SevenOver.homeAt_iff (SevenSpan.pts_iff hQ)).1 hH', s, b0, b1, hz⟩
  · exact absurd ⟨H - (x i).2, (SevenOver.homeAt_iff (SevenSpan.pts_iff hQ)).2 (by rwa [sub_add_cancel])⟩ hno

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t T N J : ℕ} {Ξ B D₀ H F y d : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-! ### The state -/

/-- A place outside or on the base line, not above the home line to the height `R`. -/
def Below (b R : ℝ) (z : ℝ × ℝ) : Prop := z.2 ≤ R + min (offs b z.1) (2 / 5) / 4

/-- Strictly below the home line to `R`, or on its level end and too far outside for a homecoming. -/
def Under (b R : ℝ) (z : ℝ × ℝ) : Prop := z.2 < R + min (offs b z.1) (2 / 5) / 4 ∨ 2 / 5 < offs b z.1 ∧ z.2 ≤ R + 1 / 10

theorem Under.below {b R : ℝ} {z : ℝ × ℝ} (h : Under b R z) : Below b R z := by
  rcases h with h | ⟨h1, h2⟩
  · exact h.le
  · unfold Below; rw [min_eq_right h1.le]; linarith

theorem Below.mix {b R β : ℝ} {y z : ℝ × ℝ} (hb : b ≠ 0) (hy : Below b R y) (hz : Below b R z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Below b R (partWay y z β) := by
  unfold Below at *
  show y.2 + β * (z.2 - y.2) ≤ R + min (offs b (y.1 + β * (z.1 - y.1))) (2 / 5) / 4
  rw [offs_mix hb]
  have m1 := min_le_left (offs b y.1) (2 / 5)
  have m2 := min_le_right (offs b y.1) (2 / 5)
  have m3 := min_le_left (offs b z.1) (2 / 5)
  have m4 := min_le_right (offs b z.1) (2 / 5)
  have : min (offs b y.1) (2 / 5) + β * (min (offs b z.1) (2 / 5) - min (offs b y.1) (2 / 5)) ≤ min (offs b y.1 + β * (offs b z.1 - offs b y.1)) (2 / 5) :=
    le_min (by nlinarith) (by nlinarith)
  nlinarith

theorem Under.mix {b R β : ℝ} {y z : ℝ × ℝ} (hb : b ≠ 0) (hy : Under b R y) (hz : Under b R z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Under b R (partWay y z β) := by
  have hB := hy.below.mix hb hz.below b0 b1
  rcases hB.lt_or_eq with h | h
  · exact .inl h
  refine .inr ?_
  have e1 : (partWay y z β).2 = y.2 + β * (z.2 - y.2) := rfl
  have e2 : offs b (partWay y z β).1 = offs b y.1 + β * (offs b z.1 - offs b y.1) := offs_mix hb _ _ _
  rw [e1, e2] at h
  rw [e1, e2]
  have m1 := min_le_left (offs b y.1) (2 / 5)
  have m2 := min_le_right (offs b y.1) (2 / 5)
  have m3 := min_le_left (offs b z.1) (2 / 5)
  have m4 := min_le_right (offs b z.1) (2 / 5)
  have key : min (offs b y.1) (2 / 5) + β * (min (offs b z.1) (2 / 5) - min (offs b y.1) (2 / 5)) ≤ min (offs b y.1 + β * (offs b z.1 - offs b y.1)) (2 / 5) :=
    le_min (by nlinarith) (by nlinarith)
  have m5 := min_le_right (offs b y.1 + β * (offs b z.1 - offs b y.1)) (2 / 5)
  have hy' := hy.below
  have hz' := hz.below
  unfold Below at hy' hz'
  -- equality needs both ends outside
  rcases b0.eq_or_lt with rfl | b0
  · rcases hy with h1 | h1
    · simp only [zero_mul, add_zero] at h; linarith
    · simpa using h1
  rcases b1.eq_or_lt with rfl | b1
  · rcases hz with h1 | h1
    · have : offs b y.1 + 1 * (offs b z.1 - offs b y.1) = offs b z.1 := by ring
      rw [this] at h; linarith
    · constructor <;> linarith [h1.1, h1.2]
  rcases hy with h1 | ⟨h1, h1'⟩
  · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 h1), mul_nonneg b0.le (sub_nonneg.2 hz')]
  rcases hz with h2 | ⟨h2, h2'⟩
  · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_pos.2 b1).le (sub_nonneg.2 hy')]
  · constructor <;> nlinarith

/-- **A leader with its target under the home line, beside two followers that hold the height `R`.** -/
structure Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k₀ k₁ : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  p0 : (plc r α c t k₀).2 = R
  t0 : (tgt r α c t k₀).2 = R
  p1 : |(plc r α c t k₁).2 - R| ≤ 1 / 4
  t1 : |(tgt r α c t k₁).2 - R| ≤ 1 / 4
  rim : Rim r α c b' l' t
  low : Below b' R (plc r α c t l')
  und : Under b' R (tgt r α c t l')
  pin : (offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0) → (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R

variable {R : ℝ} {k₀ k₁ u : Fin w.1.n}

theorem two_bases (D : Duo r α c e b b' l l') {β : ℝ} (h : Base w.1.n β) : β = b ∨ β = b' := by
  have h1 := (base_even D.even).1 h
  have h2 := (base_even D.even).1 (D.lead 0).1
  have h3 := (base_even D.even).1 (D.lead' 0).1
  have h4 := D.ne
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
    | exact .inl (h1.trans h2.symm)
    | exact .inr (h1.trans h3.symm)
    | exact absurd (h2.trans h3.symm) h4

/-- A move keeps a leader on its base column or outside. -/
theorem rim_move (D : Duo r α c e b b' l l') (R : Rim r α c b' l' t) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (e1 : plc r α c (t + 1) l' = partWay (plc r α c t l') (tgt r α c t l') β) (e2 : tgt r α c (t + 1) l' = tgt r α c t l') : Rim r α c b' l' (t + 1) := by
  obtain ⟨R1, R2, R3⟩ := R
  have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
    rw [e1]; exact offs_mix D.b0' _ _ _
  unfold Rim
  rw [e2, e3]
  refine ⟨by nlinarith, R2, fun h3 => ?_⟩
  by_contra h4
  have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
  have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
  rw [h5, h6] at h3
  simp at h3

/-- `Idle` speaks about columns only. -/
theorem Idle.at (D : Duo r α c e b b' l l') (I : Idle (plc r α c s) w.1.col b b' k₀ k₁ u) (i0 : Inner w.1.n (plc r α c s k₀).1)
    (i1 : Inner w.1.n (plc r α c s k₁).1) (iu : Inner w.1.n (plc r α c s u).1) (t : ℕ) : Idle (plc r α c t) w.1.col b b' k₀ k₁ u := by
  exact ⟨(D.inner t i0).foll, (D.inner t i1).foll, (D.inner t iu).foll, I.c1, I.cu, by rw [D.column t i0, D.column t i1]; exact I.n1,
    by rw [D.column t i0, D.column t iu]; exact I.nu, by rw [D.column t i0]; exact I.own, by rw [D.column t i1]; exact I.own1⟩

/-- A leader outside stops every follower. -/
theorem out_stay {i p : Fin w.1.n} {β : ℝ} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) (hp : Leads (plc r α c t) β p) (h3 : 0 < offs β (plc r α c t p).1) :
    tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have hb := ne_zero D.n5 D.even hp.1
  rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · exact h
  · exact absurd ⟨h, h'⟩ (O.no_wait ht)
  · exact h
  · refine absurd ?_ (h.1 β p hp).1
    unfold Outside
    rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3

theorem no_home_in (D : Duo r α c e b b' l l') (z1 : offs b (plc r α c t l).1 ≤ 0) (z2 : offs b' (plc r α c t l').1 ≤ 0) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, -, h2, β, p, hp, hne⟩
  have h3 := (h2 β p hp).1.1
  have hb := ne_zero D.n5 D.even hp.1
  refine hne (base_of_offs hb (le_antisymm ?_ h3))
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact z1
  · exact z2

theorem team_in (D : Duo r α c e b b' l l') (z1 : offs b (plc r α c t l).1 ≤ 0) (z2 : offs b' (plc r α c t l').1 ≤ 0) : Team (plc r α c t) w.1.col e :=
  team_le D fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact z1
    · exact z2

theorem home_in (D : Duo r α c e b b' l l') (z1 : offs b (plc r α c t l).1 = 0) (z2 : offs b' (plc r α c t l').1 = 0) :
    ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact base_of_offs D.b0 z1
  · exact base_of_offs D.b0' z2

/-- **A follower of the half of a leader that is not inside** stays on a *Look*, or both leaders are on their base columns. -/
theorem half_stay {i : Fin w.1.n} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hq : 0 ≤ offs b' (plc r α c t l').1) (hi : Inner w.1.n (plc r α c t i).1)
    (own : Own b' (plc r α c t i).1) (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := O.duo
  by_cases z1 : 0 < offs b (plc r α c t l).1
  · exact .inl (out_stay O ht hi hT (D.lead t) z1)
  by_cases z2 : 0 < offs b' (plc r α c t l').1
  · exact .inl (out_stay O ht hi hT (D.lead' t) z2)
  rw [not_lt] at z1 z2
  have tm := team_in D z1 z2
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (no_home_in D z1 z2) hi.foll hT with h | h | ⟨b₁, l₁, h1, h2, Ξ', k, k1, k2, h3, -⟩
  · exact .inl h
  · exact .inr ⟨by rw [h b l (D.lead t), offs_base D.b0], by rw [h b' l' (D.lead' t), offs_base D.b0']⟩
  · exfalso
    obtain rfl := own_unique h1.1 (D.lead' t).1 (tm.onCol hi.foll) h2 own
    obtain rfl := tm.lead_one h1 (D.lead' t)
    have := (SevenRowGroups.sig_point (Ξ := Ξ') D.n5 D.even h1.1 (tm.onCol hi.foll) h2 hi.foll k1 k2).1
    rw [← h3] at this
    exact absurd hq (not_le.2 this)

/-- **A good view of any leader is final**, once `l'` is under the home line itself: both leaders are on their base columns, and the level is the one of the row of `k₀`. -/
theorem final_only {i : Fin w.1.n} {β : ℝ} (D : Duo r α c e b b' l l') (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u) (S : Sunk r α c b b' l l' k₀ k₁ R t)
    (hU : Under b' R (plc r α c t l')) (hi : Leads (plc r α c t) β i) (hS : Snd w.1.col (plc r α c t) i) :
    (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧
      ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) i a) (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) := by
  have z1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS
  have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim.1
  have tm := team_in D z1 z2.le
  have q0 := base_of_offs D.b0' z2
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k₀) := by exact_mod_cast rk_pos (mem_palette w.1.col k₀)
  obtain ⟨a, ha, -, X, hX | hX⟩ := hS
  · exfalso
    have e1 : (plc r α c t l').2 = X := congrArg Prod.snd (service_home tm hi hX (D.lead' t) q0)
    have e2 : X < R := by
      rcases hU with h | ⟨h, -⟩
      · rw [z2, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5), e1] at h; linarith
      · rw [z2] at h; norm_num at h
    rcases service_good tm hi hX I.f0 fun b₁ q hq ho => by
        obtain rfl := own_unique hq.1 (D.lead' t).1 (tm.onCol I.f0) ho I.own
        rw [tm.lead_one hq (D.lead' t)]; exact q0 with h | h
    · rw [S.p0] at h; linarith
    · rw [gap_eq, S.p0] at h; linarith
  · have h0 := I.final tm (fun β => two_bases D) hi hX
    rw [gap_eq, S.p0] at h0
    obtain rfl : X = R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2 := by linarith
    refine ⟨⟨le_antisymm z1 (not_lt.1 fun h => ?_), z2⟩, a, ha, hX⟩
    have h1 := (S.pin (.inl h)).1
    have h2 := inside_high hX (D.lead t) fun h' => by rw [h', offs_base D.b0] at h; exact lt_irrefl _ h
    linarith

/-- The new target of a leader with a final view: on the base column, and not higher. -/
theorem final_target {i : Fin w.1.n} {β Z : ℝ} {a : Fin w.1.m} (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (hi : Leads (plc r α c t) β i) (hl : r.Looks t i) (z1 : offs b (plc r α c t l).1 = 0) (z2 : offs b' (plc r α c t l').1 = 0)
    (ha : a ∈ palette w.1.col) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) i a) Z) :
    (tgt r α c (t + 1) i).1 = β ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 := by
  have D := O.duo
  have tm := team_in D z1.le z2.le
  obtain ⟨h1, h2⟩ := SevenHaltSix.final_look tm D.even hi (home_in D z1 z2) (D.look hl).2.2 (O.no_wait ht) ha hI
    ⟨k₀, I.f0, I.final tm (fun β => two_bases D) hi hI⟩
  refine ⟨h1, h2 fun β p hp => ?_⟩
  obtain ⟨f, h3, h4⟩ := hP p ((D.third hp).imp And.right And.right)
  exact ⟨f, (D.inner t h3).foll, h4⟩

/-- **The state is kept by every event of an open run.** -/
theorem sunk_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (hi : Inner w.1.n (plc r α c 0 k₀).1 ∧ Inner w.1.n (plc r α c 0 k₁).1) (S : Sunk r α c b b' l l' k₀ k₁ R t) : Sunk r α c b b' l l' k₀ k₁ R (t + 1) := by
  have D := O.duo
  have hB : ∀ β, Base w.1.n β → β = b ∨ β = b' := fun β => two_bases D
  have near : |(plc r α c t k₁).2 - (plc r α c t k₀).2| ≤ 1 / 4 := by rw [S.p0]; exact S.p1
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k₀) := by exact_mod_cast rk_pos (mem_palette w.1.col k₀)
  have h0 : (plc r α c (t + 1) k₀).2 = R ∧ (tgt r α c (t + 1) k₀).2 = R := by
    rcases D.one t k₀ with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e1, e2]
      refine ⟨?_, S.t0⟩
      show (plc r α c t k₀).2 + β * ((tgt r α c t k₀).2 - (plc r α c t k₀).2) = R
      rw [S.p0, S.t0]; ring
    · rw [e2]
      refine ⟨S.p0, ?_⟩
      rcases half_stay O ht S.rim.1 (D.inner t hi.1) I.own hT with h | ⟨z1, z2⟩
      · rw [h]; exact S.p0
      · rw [I.hold₀ (team_in D z1.le z2.le) D.even hB hT (home_in D z1 z2) near]; exact S.p0
  have h1 : |(plc r α c (t + 1) k₁).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) k₁).2 - R| ≤ 1 / 4 := by
    rcases D.one t k₁ with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e1, e2]
      refine ⟨?_, S.t1⟩
      show |(plc r α c t k₁).2 + β * ((tgt r α c t k₁).2 - (plc r α c t k₁).2) - R| ≤ 1 / 4
      have p := abs_le.1 S.p1
      have q := abs_le.1 S.t1
      exact abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩
    · rw [e2]
      refine ⟨S.p1, ?_⟩
      rcases half_stay O ht S.rim.1 (D.inner t hi.2) I.own1 hT with h | ⟨z1, z2⟩
      · rw [h]; exact S.p1
      · have := I.hold₁ (team_in D z1.le z2.le) D.even hB hT (home_in D z1 z2) near
        rwa [S.p0] at this
  have h2 : Rim r α c b' l' (t + 1) ∧ Below b' R (plc r α c (t + 1) l') ∧ Under b' R (tgt r α c (t + 1) l') := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
    · exact ⟨rim_move D S.rim b0 b1 e1 e2, by rw [e1]; exact S.low.mix D.b0' S.und.below b0 b1, by rw [e2]; exact S.und⟩
    · have hU : Under b' R (plc r α c t l') := by rw [← e0]; exact S.und
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨⟨z1, z2⟩, a, ha, hI⟩ := final_only D I S hU (D.lead' t) hS
        obtain ⟨k1, k2⟩ := final_target O ht hP I (D.lead' t) hl z1 z2 ha hI
        have k3 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [k1]; exact offs_base D.b0'
        unfold Rim
        rw [e2]
        refine ⟨⟨S.rim.1, k3.ge, fun h => absurd z2 h.ne'⟩, S.low, .inl ?_⟩
        rw [k3, min_eq_left (by norm_num)]
        rcases hU with h | ⟨h, -⟩
        · rw [z2, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5)] at h; linarith
        · rw [z2] at h; norm_num at h
      · have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
          rintro ⟨H, hH⟩
          have e1 := hH.1 k₀ (D.inner t hi.1)
          obtain ⟨⟨-, k1⟩, k2⟩ := hH.2.1 b' l' (D.lead' t)
          rw [S.p0] at e1
          rcases hU with h | ⟨h, -⟩
          · rw [min_eq_left k1, k2, ← e1] at h; exact lt_irrefl _ h
          · linarith
        obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, hS⟩
        refine ⟨rim_quiet D S.rim ⟨hH, hS⟩, by rw [e2]; exact S.low, ?_⟩
        rcases hU with h | ⟨h, h'⟩
        · refine .inl (k2.trans_lt (h.trans_le ?_))
          have : min (offs b' (plc r α c t l').1) (2 / 5) ≤ min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) := le_min (by rw [min_comm]; exact k1) (min_le_right _ _)
          linarith
        · obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look ht hl hH hS
          have w1 := hW k₀ (D.inner t hi.1)
          rw [S.p0] at w1
          have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
          rcases hA with ⟨k, -⟩ | ⟨k, -⟩ | ⟨g1, g2, g3⟩ | ⟨-, g1, g2, g3⟩
          · exact absurd k h.ne'
          · linarith
          · have : 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by rw [min_eq_left h.le] at k1; exact k1
            refine .inl ?_
            rw [min_eq_right this]; linarith
          · rw [g2, sub_self, mul_zero, add_zero] at e3
            exact .inr ⟨by rw [e3]; exact h, k2.trans h'⟩
  have h3 : (offs b (plc r α c (t + 1) l).1 < 0 ∨ offs b (tgt r α c (t + 1) l).1 < 0) → (plc r α c (t + 1) l).2 ≤ R ∧ (tgt r α c (t + 1) l).2 ≤ R := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, hT⟩
    · have e3 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
        rw [e1]; exact offs_mix D.b0 _ _ _
      have e4 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
      rw [e2, e3, e4]
      intro h
      obtain ⟨k1, k2⟩ := S.pin (by
        by_contra hno
        push Not at hno
        rcases h with h | h
        · nlinarith [hno.1, hno.2]
        · linarith [hno.2])
      exact ⟨by nlinarith, k2⟩
    · rw [e2]
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · obtain ⟨H, hH⟩ := hH
        obtain ⟨H', hH', β, b0, b1, hz⟩ := home_look D.n5 (D.lead t) hH hT
        have k1 := (hH'.2.1 b l (D.lead t)).1.1
        have k2 : 0 ≤ offs b (tgt r α c (t + 1) l).1 := by
          rw [hz]
          show 0 ≤ offs b (_ + β * (b - _))
          rw [offs_mix D.b0, offs_base D.b0]; nlinarith
        intro h; rcases h with h | h <;> linarith
      by_cases hS : Snd w.1.col (plc r α c t) l
      swap
      · obtain ⟨k1, k2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
        intro h
        have : offs b (plc r α c t l).1 < 0 := by
          rcases h with h | h
          · exact h
          · rcases min_lt_iff.1 (k1.trans_lt h) with h | h
            · norm_num at h
            · exact h
        have := (S.pin (.inl this)).1
        exact ⟨this, k2.trans this⟩
      have z1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l hS
      have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l hS) S.rim.1
      have tm := team_in D z1 z2.le
      by_cases hF : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X
      · obtain ⟨a, ha, X, hI⟩ := hF
        have g0 := I.final tm hB (D.lead t) hI
        rw [gap_eq, S.p0] at g0
        have z1 : offs b (plc r α c t l).1 = 0 := by
          refine le_antisymm z1 (not_lt.1 fun h => ?_)
          have h1 := (S.pin (.inl h)).1
          have h2 := inside_high hI (D.lead t) fun h' => by rw [h', offs_base D.b0] at h; exact lt_irrefl _ h
          linarith
        have k1 := (final_target O ht hP I (D.lead t) hl z1 z2 ha hI).1
        intro h
        rw [z1, k1, offs_base D.b0] at h
        simp at h
      · have hS' := hS
        obtain ⟨a, ha, -, X, hX | hX⟩ := hS'
        · obtain ⟨k1, k2⟩ := service_target tm D.even (D.lead t) hT hX hF
          have e1 : (plc r α c t l').2 = X := congrArg Prod.snd (service_home tm (D.lead t) hX (D.lead' t) (base_of_offs D.b0' z2))
          have e2 : X ≤ R := by
            have := S.low
            unfold Below at this
            rw [z2, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5), e1] at this; linarith
          exact fun _ => ⟨k1.trans e2, k2.trans e2⟩
        · exact absurd ⟨a, ha, X, hX⟩ hF
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2.1, h2.2.2, h3⟩

/-- Once the place of `l'` is under the home line, it stays there. -/
theorem under_next (D : Duo r α c e b b' l l') (S : Sunk r α c b b' l l' k₀ k₁ R t) (hU : Under b' R (plc r α c t l')) : Under b' R (plc r α c (t + 1) l') := by
  rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
  · rw [e1]; exact hU.mix D.b0' S.und b0 b1
  · rw [e2]; exact hU

/-- No homecoming then. -/
theorem Sunk.no_home (S : Sunk r α c b b' l l' k₀ k₁ R t) (D : Duo r α c e b b' l l') (hi : Inner w.1.n (plc r α c 0 k₀).1)
    (hU : Under b' R (plc r α c t l')) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  have e1 := hH.1 k₀ (D.inner t hi)
  obtain ⟨⟨-, k1⟩, k2⟩ := hH.2.1 b' l' (D.lead' t)
  rw [S.p0] at e1
  rcases hU with h | ⟨h, -⟩
  · rw [min_eq_left k1, k2, ← e1] at h; exact lt_irrefl _ h
  · linarith

/-! ### A blind leader beside a follower that holds its height -/

/-- **A blind leader beside a follower that holds the height `y` ends the start.**  As `blind_end`, with no floor for the other followers, and with a condition on the views at the
*Looks* of the leader only. -/
theorem blind_beside (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hg : Inner w.1.n (plc r α c 0 g).1) : ∀ (J s : ℕ), Rim r α c b' l' s →
    (∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) → (∀ τ, s ≤ τ → τ ≤ T → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') →
    (∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ g).2 = y ∧ (tgt r α c τ g).2 = y) →
    (tgt r α c s l').2 ≤ y - (palette w.1.col).card - 1 + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := O.duo
  have hρ := D.step_pos
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have rims : ∀ s, Rim r α c b' l' s → (∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) →
      (∀ τ, s ≤ τ → τ ≤ T → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') → ∀ τ, s ≤ τ → τ ≤ T → Rim r α c b' l' τ := by
    intro s R Q Q' τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => R
    | succ τ hτ ih =>
      intro h
      have R := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
      · exact rim_move D R b0 b1 e1 e2
      · exact rim_quiet D R ⟨Q τ hτ (by omega), Q' τ hτ (by omega) hl⟩
  have column : ∀ s, Rim r α c b' l' s → (∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) →
      r.EpochsBetween (N + 2 + 1) s T → offs b' (plc r α c s l').1 = 0 ∧ offs b' (tgt r α c s l').1 = 0 := by
    rintro s ⟨R1, R2, R3⟩ Q ⟨u, E, hE⟩
    have z : offs b' (tgt r α c s l').1 = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) R2
      obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
      exact O.outside_end hB0 hR (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => Q τ (by omega) m2) hN (epochs_earlier v2.le hE)
    exact ⟨le_antisymm (not_lt.1 fun h => (R3 h).ne' z) R1, z⟩
  intro J
  induction J with
  | zero =>
    rintro s R Q Q' hy h2 ⟨u, E, hE⟩
    have hu := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
    obtain ⟨y1, y2⟩ := hy v v1 (by omega)
    push_cast at h2
    refine O.lost_end hB0 hR hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) hN (epochs_earlier v2.le (epochs_fewer hE (by omega)))
    rw [v3, v4, y1, y2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | succ J ih =>
    rintro s R Q Q' hy h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    have hno := Q v v1 (by omega)
    have hS := Q' v v1 (by omega) v3
    have R' := rims s R Q Q' _ (by omega) hv
    have z := (column v (rims s R Q Q' v v1 (by omega)) (fun τ h => Q τ (by omega)) (epochs_earlier (Nat.le_succ v) E')).1
    have fall : (tgt r α c (v + 1) l').2 ≤ y - (palette w.1.col).card - 1 + J * (δ / α) := by
      push_cast at h2
      rcases O.break_leg (by omega) ⟨v3, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, -, W, hW, h3⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
      · exact (O.finished_end hB0 hR v3 hno hS hf hN E').elim
      · have := hW.2 g (D.inner v hg)
        rw [(hy v v1 (by omega)).1] at this
        have : 0 ≤ (J : ℝ) * (δ / α) := mul_nonneg (Nat.cast_nonneg _) hρ.le
        linarith
      · rw [v4] at h3; linarith
      · have := (column (v + 1) R' (fun τ h => Q τ (by omega)) E').2
        linarith
    refine ih (v + 1) R' (fun τ h => Q τ (by omega)) (fun τ h => Q' τ (by omega)) (fun τ h => hy τ (by omega)) fall (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

/-! ### After the first final view -/

/-- The target of the leader is outside if its place is, and not inside if its place is not. -/
def Heel (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b (tgt r α c t l).1) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1)

/-- One *Look* of `l` is enough for `Heel`. -/
theorem heel_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (hi : Inner w.1.n (plc r α c 0 k₀).1) (S : Sunk r α c b b' l l' k₀ k₁ R t) (hU : Under b' R (plc r α c t l')) (hl : r.Looks t l) :
    Heel r α c b l (t + 1) := by
  have D := O.duo
  have e2 := (D.look hl).2.1
  unfold Heel
  rw [e2]
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨⟨z1, z2⟩, a, ha, hI⟩ := final_only D I S hU (D.lead t) hS
    have k1 := (final_target O ht hP I (D.lead t) hl z1 z2 ha hI).1
    rw [k1, offs_base D.b0]
    exact ⟨fun _ => le_rfl, fun h => absurd z1 h.ne'⟩
  · have k1 := (D.symm.bad_mono hl ⟨S.no_home D hi hU, hS⟩).1
    exact ⟨fun h => (le_min (by norm_num) h).trans k1, fun h => (lt_min (by norm_num) h).trans_le k1⟩

theorem heel_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T)
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (hi : Inner w.1.n (plc r α c 0 k₀).1) (S : Sunk r α c b b' l l' k₀ k₁ R t) (hU : Under b' R (plc r α c t l')) (K : Heel r α c b l t) :
    Heel r α c b l (t + 1) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
  swap
  · exact heel_look O ht hP I hi S hU hl
  have e3 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
    rw [e1]; exact offs_mix D.b0 _ _ _
  obtain ⟨K1, K2⟩ := K
  unfold Heel
  rw [e2, e3]
  constructor
  · intro h
    by_contra h'
    have h1 : offs b (plc r α c t l).1 < 0 := not_le.1 fun h => h' (K1 h)
    rcases b0.eq_or_lt with rfl | b0
    · rw [zero_mul, add_zero] at h; exact absurd h (not_le.2 h1)
    · nlinarith [mul_pos b0 (neg_pos.2 (not_le.1 h')), mul_nonneg (sub_nonneg.2 b1) (neg_pos.2 h1).le]
  · intro h
    by_contra h'
    have h1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => h' (K2 h)
    nlinarith

/-- What a follower is after a *Look* at a time at which both leaders are not inside: with place and target as `Fit` allows, or with both at least `1/2` off its row on one side,
or at rest. -/
def Aft (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  (Fit w.1.col x₀ i (gap w.1.col (plc r α c t) Ξ i) ∧ Fit w.1.col x₀ i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)) ∨
    ((1 / 2 ≤ gap w.1.col (plc r α c t) Ξ i ∧ 1 / 2 ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i) ∨
      (gap w.1.col (plc r α c t) Ξ i ≤ -(1 / 2) ∧ (tgt r α c t i).2 - rowOf w.1.col Ξ i ≤ -(1 / 2))) ∨ (tgt r α c t i).2 = (plc r α c t i).2

theorem aft_look {i : Fin w.1.n} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (S : Sunk r α c b b' l l' k₀ k₁ R t) (S' : Sunk r α c b b' l l' k₀ k₁ R (t + 1)) (R₁ : Rim r α c b l t) (hi : Inner w.1.n (plc r α c t i).1)
    (tm₀ : Team x₀ w.1.col e) (hl : r.Looks t i) : Aft r α c (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) x₀ i (t + 1) := by
  have D := O.duo
  obtain ⟨-, e2, hT⟩ := D.look hl
  have hB : ∀ β, Base w.1.n β → β = b ∨ β = b' := fun β => two_bases D
  by_cases hik : i = k₀
  · subst hik; exact .inr (.inr (S'.t0.trans S'.p0.symm))
  unfold Aft
  rw [e2]
  rcases stay_or_home O ht R₁ S.rim hi hT with h | ⟨z1, z2⟩
  · exact .inr (.inr (by rw [h]))
  have tm := team_in D z1.le z2.le
  have home := home_in D z1 z2
  rcases look_read tm D.even hi.foll hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact .inr (.inr (by rw [h]))
  by_cases ha : a = w.1.col i
  · subst ha
    have h0 : gap w.1.col (plc r α c t) X k₀ = 0 := I.exact hB V (Ne.symm hik) (fun h => by rw [← h]; exact I.c1) fun h => by rw [← h]; exact I.cu
    have h1 := h0
    rw [gap_eq, S.p0] at h1
    obtain rfl : X = R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2 := by linarith
    have hF : Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) i) := by
      refine ⟨V.own.1, fun h1 => ?_⟩
      obtain ⟨β, p, hp, hpc, ht, H⟩ := V.own.2 h1
      refine ⟨β, p, hp, ⟨hi.foll, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
      by_cases hki : k = i
      · rw [hki]
      · exact H k hki hk (hkc.trans hpc)
    refine .inl ⟨hF.same tm tm₀, (SevenHaltSix.fit_look tm D.even hi.foll hT home hF ⟨k₀, Ne.symm hik, I.f0, h0, fun β p hp hc => ?_⟩).same tm tm₀⟩
    exact I.free hB ⟨β, p, hp, fun k _ hk hkc => hc.2.2 k hk (hkc.trans hc.2.1)⟩
  · refine .inr (.inl ?_)
    have v0 := abs_le.1 (V.others k₀ (Ne.symm hik) I.f0).1
    have v1 := abs_le.1 V.own.1
    have s1 := abs_le.1 hs
    rw [gap_eq, S.p0] at v0
    have v2 : -(1 / 4) ≤ (tgt r α c (t + 1) i).2 - row X (rk (palette w.1.col) a) ∧ (tgt r α c (t + 1) i).2 - row X (rk (palette w.1.col) a) ≤ 1 / 4 := by
      rw [hz]; constructor <;> nlinarith [v1.1, v1.2, s1.1, s1.2]
    have e3 : rowOf w.1.col (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) i = R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2 - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := rfl
    rw [gap_eq, e3]
    unfold row at v1 v2
    rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col i)) (rk (palette w.1.col) a) with hlt | h | hlt
    · have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast hlt
      right; constructor <;> linarith [v0.1, v0.2, v1.1, v1.2, v2.1, v2.2]
    · exact absurd (rk_eq_of_mem V.mem (mem_palette w.1.col i) h.symm) ha
    · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast hlt
      left; constructor <;> linarith [v0.1, v0.2, v1.1, v1.2, v2.1, v2.2]

theorem aft_next {i : Fin w.1.n} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (S : Sunk r α c b b' l l' k₀ k₁ R t) (S' : Sunk r α c b b' l l' k₀ k₁ R (t + 1)) (R₁ : Rim r α c b l t) (hi : Inner w.1.n (plc r α c t i).1)
    (tm₀ : Team x₀ w.1.col e) (A : Aft r α c (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) x₀ i t) :
    Aft r α c (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) x₀ i (t + 1) := by
  rcases O.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
  swap
  · exact aft_look O ht I S S' R₁ hi tm₀ hl
  generalize R + (rk (palette w.1.col) (w.1.col k₀) : ℝ) + 1 / 2 = Ξ at A ⊢
  have e4 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
  have e3 : gap w.1.col (plc r α c (t + 1)) Ξ i =
      gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i) := by
    unfold gap; rw [e4]; ring
  unfold Aft
  rw [e2, e3]
  rcases A with ⟨h1, h2⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
  · exact .inl ⟨h1.mix h2 b0 b1, h2⟩
  · exact .inr (.inl (.inl ⟨by nlinarith, h2⟩))
  · exact .inr (.inl (.inr ⟨by nlinarith, h2⟩))
  · exact .inr (.inr (by rw [e4, h]; ring))

/-- **The second final view of `l'` ends the start.**  Every follower has looked since the first one. -/
theorem over_of_second (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (I : Idle (plc r α c t) w.1.col b b' k₀ k₁ u)
    (hi : Inner w.1.n (plc r α c 0 k₀).1) (S : Sunk r α c b b' l l' k₀ k₁ R t) (hU : Under b' R (plc r α c t l')) (R₁ : Rim r α c b l t)
    (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') (hno : ∀ τ, t ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) (tm₀ : Team x₀ w.1.col e)
    (A : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Aft r α c (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) x₀ i t)
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + (J + N + 6)) t T) : False := by
  have D := O.duo
  have hκ : (1 : ℝ) ≤ (palette w.1.col).card := by
    have h1 := rk_pos (mem_palette w.1.col k₀)
    have h2 := rk_le (palette w.1.col) (w.1.col k₀)
    exact_mod_cast h1.trans h2
  obtain ⟨hB, hR⟩ := O.rels hH
  obtain ⟨⟨z1, z2⟩, a, ha, hI⟩ := final_only D I S hU (D.lead' t) hS
  have tm := team_in D z1.le z2.le
  have home := home_in D z1 z2
  have r0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col k₀) := Nat.cast_nonneg _
  have hT := epochs_le hE
  generalize hΞ : R + (rk (palette w.1.col) (w.1.col k₀) : ℝ) + 1 / 2 = Ξ at A hI
  -- the targets of the leaders are on the base columns too
  have t1 : offs b (tgt r α c t l).1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) R₁.2.1
    obtain ⟨u, E, hE'⟩ := epochs_fewer hE (by omega : (N + 2) + 1 ≤ _)
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l
    exact O.symm.outside_end hB (fun t h => (hR t h).symm) (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => hno τ (by omega) m2)
      (by linarith) (epochs_earlier v2.le hE')
  have hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β ∧ (tgt r α c t p).2 ≤ Ξ + (H + 4 * (palette w.1.col).card + 5) := by
    intro β p hp
    refine ⟨home β p hp, ?_, ?_⟩
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact base_of_offs D.b0 t1
      · rw [(D.look hl).1]; exact home _ _ hp
    · have := hR t hT
      have hk := S.p0
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [(this.1 k₀ (D.inner t hi)).2.1]
      · linarith [(this.2 k₀ (D.inner t hi)).2.1]
  have close : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 := fun i hi' => by
    have := final_near hI hi' (ne_of tm hi'.foll (D.lead' t))
    rwa [lev_gap] at this
  have cases : ∀ i, Inner w.1.n (plc r α c t i).1 → (Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧
      Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)) ∨ (tgt r α c t i).2 - rowOf w.1.col Ξ i = gap w.1.col (plc r α c t) Ξ i := by
    intro i hi'
    have c1 := abs_le.1 (close i hi')
    rcases A i (D.inner 0 hi') with ⟨h1, h2⟩ | (⟨h1, -⟩ | ⟨h1, -⟩) | h
    · exact .inl ⟨h1.same tm₀ tm, h2.same tm₀ tm⟩
    · linarith [c1.2]
    · linarith [c1.1]
    · exact .inr (by rw [h]; rfl)
  obtain ⟨f, hf, hbad⟩ := one_bad tm D.even (D.lead' t) hI I.f0
  have good : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧
      Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i) := fun i hif hi' => by
    rcases cases i hi' with h | h
    · exact h
    · have := hbad i hif hi'.foll
      exact ⟨this, by rw [h]; exact this⟩
  have hf' := inner_of tm hf
  have key : ∃ u ≤ T, Over r α c u := by
    by_cases hF : Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Ξ f) ∧ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f)
    · refine over_of_fit D hn O.frame hH hN (Ξ := Ξ) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP hb (fun i hi' => ?_) (epochs_fewer hE (Nat.le_add_right _ _))
      by_cases hif : i = f
      · rw [hif]; exact hF
      · exact good i hif hi'
    · have h := (cases f hf').resolve_left hF
      have c1 := (close f hf').trans_lt (by norm_num : (1 / 4 : ℝ) < 3 / 4)
      exact SevenLastPlain.over_of_oldNear D hn O.frame hH hN (by linarith) (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2.1⟩) hf' good c1 (by rw [h]; exact c1)
        (fun h' => hF ⟨by rw [← h]; exact h', h'⟩) (epochs_fewer hE (Nat.le_add_left _ _))
  obtain ⟨u, h1, h2⟩ := key
  exact O.opn u h1 h2

/-- The number of epochs of `over_of_sunk`. -/
def sunkEpochs (J N S : ℕ) : ℕ := 1 + (1 + ((J + (N + 2 + 1) + 1) + (1 + ((J + (N + 2 + 1) + 1) + (haltEpochs J N S + (J + N + 6))))))

/-- **A leader with a target under the home line ends the start.**  The leader `l'` is not inside, not above the home line to the height `R`, and has a target under it (`Under`).
In its half the followers `k₀` and `k₁` have one colour; `k₀` holds the height `R`, `k₁` is within `1/4` of it, and neither `k₀` is the closest follower of its colour on either
side (`Idle`).  The other leader, if inside, is not above `R`.  Nothing is asked of the other followers, or of the colours of the team, but that the followers have the colours of
both leaders. -/
theorem over_of_sunk (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (I : Idle (plc r α c s) w.1.col b b' k₀ k₁ u)
    (i0 : Inner w.1.n (plc r α c s k₀).1) (i1 : Inner w.1.n (plc r α c s k₁).1) (iu : Inner w.1.n (plc r α c s u).1) (S : Sunk r α c b b' l l' k₀ k₁ R s)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have I' := I.at D i0 i1 iu
  have j0 := D.inner 0 i0
  have j1 := D.inner 0 i1
  obtain ⟨u₁, ⟨u₁', E₁, h₁⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h₂⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₃, E₃, hE⟩ := epochs_add _ hE
  obtain ⟨u₄, ⟨u₄', E₄, h₄⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₅, E₅, hE⟩ := epochs_add _ hE
  have h₁ : u₁' ≤ u₁ := h₁
  have h₂ : u₂' ≤ u₂ := h₂
  have h₄ : u₄' ≤ u₄ := h₄
  have m₃ := epochs_le E₃
  have m₅ := epochs_le E₅
  have m₆ := epochs_le hE
  obtain ⟨v₁, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l'
  obtain ⟨v₂, v4, v5, v6, -⟩ := SevenLooseCut.next_look D E₂ l
  have m₄ : u₃ ≤ u₄' := E₄.1
  have sunk : ∀ t, s ≤ t → t ≤ T → Sunk r α c b b' l l' k₀ k₁ R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => sunk_next O (by omega) hP (I' t) ⟨j0, j1⟩ (ih (by omega))
  have und : ∀ t, v₁ ≤ t → t ≤ T → Under b' R (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by rw [v3]; exact S.und
    | succ t ht ih => exact fun h => under_next D (sunk t (by omega) (by omega)) (ih (by omega))
  have nohome : ∀ t, v₁ ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t h1 h2 => (sunk t (by omega) h2).no_home D j0 (und t h1 h2)
  have heel : ∀ t, v₂ + 1 ≤ t → t ≤ T → Heel r α c b l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => heel_look O (by omega) hP (I' _) j0 (sunk _ (by omega) (by omega)) (und _ (by omega) (by omega)) v6
    | succ t ht ih => exact fun h => heel_next O (by omega) hP (I' _) j0 (sunk _ (by omega) (by omega)) (und _ (by omega) (by omega)) (ih (by omega))
  -- a final view of `l'` comes again and again
  have again : ∀ a a', v₁ ≤ a → s ≤ a → a' ≤ T → r.EpochsBetween (J + (N + 2 + 1) + 1) a a' →
      ∃ τ, a ≤ τ ∧ τ ≤ a' ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := by
    intro a a' h1 h2 h3 hE
    by_contra hno
    push Not at hno
    have h4 := epochs_le hE
    refine blind_beside (g := k₀) (y := R) (O.mono h3) hB (fun t ht => hR t (ht.trans h3)) (N := N) (by linarith) j0 J a (sunk a h2 (by omega)).rim
      (fun τ m1 m2 => nohome τ (by omega) (by omega)) (fun τ m1 m2 => hno τ m1 m2) (fun τ m1 m2 => ⟨(sunk τ (by omega) (by omega)).p0, (sunk τ (by omega) (by omega)).t0⟩) ?_ hE
    have h5 := (sunk a h2 (by omega)).und.below
    unfold Below at h5
    have h6 := min_le_right (offs b' (tgt r α c a l').1) (2 / 5)
    linarith [hH.1]
  obtain ⟨w₁, w1, w2, -, w4⟩ := again u₂ u₃ (by omega) (by omega) (by omega) E₃
  have z := (final_only D (I' w₁) (sunk w₁ (by omega) (by omega)) (und w₁ (by omega) (by omega)) (D.lead' w₁) w4).1
  have tm₀ := team_in D z.1.le z.2.le
  have rim : ∀ t, w₁ ≤ t → t ≤ T → Rim r α c b l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro h
      have K := heel w₁ (by omega) h
      exact ⟨z.1.ge, K.1 z.1.ge, K.2⟩
    | succ t ht ih =>
      intro h
      have R₁ := ih (by omega)
      have K := heel (t + 1) (by omega) h
      have h1 : 0 ≤ offs b (plc r α c (t + 1) l).1 := by
        rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, -⟩
        · exact (rim_move D.symm R₁ b0 b1 e1 e2).1
        · rw [e2]; exact R₁.1
      exact ⟨h1, K.1 h1, K.2⟩
  obtain ⟨w₂, w5, w6, w7, w8⟩ := again u₄ u₅ (by omega) (by omega) (by omega) E₅
  refine over_of_second (T := T) (x₀ := plc r α c w₁) O hn hH hN hJ hP (I' w₂) j0 (sunk w₂ (by omega) (by omega)) (und w₂ (by omega) (by omega)) (rim w₂ (by omega) (by omega))
    w7 w8 (fun τ m1 m2 => nohome τ (by omega) m2) tm₀ (fun i hi => ?_) (epochs_earlier w6 hE)
  obtain ⟨v, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₄ i
  have key : ∀ t, v + 1 ≤ t → t ≤ T → Aft r α c (R + rk (palette w.1.col) (w.1.col k₀) + 1 / 2) (plc r α c w₁) i t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      exact fun h => aft_look O (by omega) (I' v) (sunk v (by omega) (by omega)) (sunk (v + 1) (by omega) h) (rim v (by omega) (by omega)) (D.inner v hi) tm₀ x3
    | succ t ht ih =>
      exact fun h => aft_next O (by omega) (I' t) (sunk t (by omega) (by omega)) (sunk (t + 1) (by omega) h) (rim t (by omega) (by omega)) (D.inner t hi) tm₀ (ih (by omega))
  exact key w₂ (by omega) (by omega)

/-! ### The one-row start: the first service or homecoming -/

/-- **In the half of a base there is a follower at each distance** `1 ≤ i < n / 2`. -/
theorem half_at {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β : ℝ} {i : ℕ} (h : Team x col e) (hc : Settle.Cells x e) (ho : ¬ Odd n)
    (hb : Base n β) (h1 : 1 ≤ i) (h2 : 2 * i < n) : ∃ f, Inner n (x f).1 ∧ Own β (x f).1 ∧ |(x f).1 - β| = i := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have i2 : 2 * (i : ℝ) + 1 ≤ n := by exact_mod_cast h2
  have key : ∀ k : ℕ, ∀ hk : k < n, ¬ Base n (k - half n) → Own β (k - half n) → |(k : ℝ) - half n - β| = i →
      ∃ f, Inner n (x f).1 ∧ Own β (x f).1 ∧ |(x f).1 - β| = i := by
    intro k hk hnb ho' hd
    have hc := hc (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at hc
    refine ⟨_, inner_of_fcol h.n5 hnb hc, ?_⟩
    rcases hc with ⟨hb', -⟩ | ⟨-, e'⟩
    · exact absurd hb' hnb
    · rw [e']; exact ⟨ho', hd⟩
  rcases (base_even ho).1 hb with rfl | rfl
  · have e1 : ((n - 1 - i : ℕ) : ℝ) = n - 1 - i := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    refine key (n - 1 - i) (by omega) ?_ ?_ ?_
    · rw [e1, base_even ho]; rintro (h | h) <;> linarith
    · rw [e1]; unfold Own; exact mul_nonneg (by linarith) (by linarith)
    · rw [e1, show (n : ℝ) - 1 - i - half n - half n = -i by rw [hh]; ring, abs_neg, abs_of_nonneg (by linarith)]
  · refine key i (by omega) ?_ ?_ ?_
    · rw [base_even ho]; rintro (h | h) <;> linarith
    · unfold Own; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [show (i : ℝ) - half n - -half n = i by ring, abs_of_nonneg (by linarith)]

/-- Two followers other than `g` in the half of the base `β`, the first one closer to `β`. -/
def Pair {n : ℕ} (x : Fin n → ℝ × ℝ) (g : Fin n) (β : ℝ) : Prop :=
  ∃ i j, i ≠ g ∧ j ≠ g ∧ Inner n (x i).1 ∧ Inner n (x j).1 ∧ Own β (x i).1 ∧ Own β (x j).1 ∧ |(x i).1 - β| < |(x j).1 - β|

/-- A half without `g` has such a pair, and for at least eight robots both halves have. -/
theorem pair_ex {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β : ℝ} {g : Fin n} (h : Team x col e) (hc : Settle.Cells x e) (ho : ¬ Odd n)
    (hn : 6 ≤ n) (hb : Base n β) (hg : ¬ Own β (x g).1 ∨ 8 ≤ n) : Pair x g β := by
  obtain ⟨i, i1, i2, i3⟩ := half_at (i := 1) h hc ho hb le_rfl (by omega)
  obtain ⟨j, j1, j2, j3⟩ := half_at (i := 2) h hc ho hb (by omega) (by omega)
  push_cast at i3 j3
  rcases hg with hg | hg
  · exact ⟨i, j, fun h => hg (h ▸ i2), fun h => hg (h ▸ j2), i1, j1, i2, j2, by rw [i3, j3]; norm_num⟩
  obtain ⟨k, k1, k2, k3⟩ := half_at (i := 3) h hc ho hb (by omega) (by omega)
  push_cast at k3
  by_cases hi : i = g
  · refine ⟨j, k, ?_, ?_, j1, k1, j2, k2, by rw [j3, k3]; norm_num⟩
    · rintro rfl; rw [hi, j3] at i3; norm_num at i3
    · rintro rfl; rw [hi, k3] at i3; norm_num at i3
  by_cases hj : j = g
  · refine ⟨i, k, hi, ?_, i1, k1, i2, k2, by rw [i3, k3]; norm_num⟩
    rintro rfl; rw [hj, k3] at j3; norm_num at j3
  exact ⟨i, j, hi, hj, i1, j1, i2, j2, by rw [i3, j3]; norm_num⟩

/-- **A leader that has had no good view since it rested** has its target not higher than its place, and not further in. -/
theorem falls_on (D : Duo r α c e b b' l l') (h : tgt r α c t l' = plc r α c t l') :
    ∀ τ, t ≤ τ → (∀ σ, t ≤ σ → σ < τ → Quiet r α c l l' σ) →
      (tgt r α c τ l').2 ≤ (plc r α c τ l').2 ∧ min (2 / 5) (offs b' (plc r α c τ l').1) ≤ offs b' (tgt r α c τ l').1 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => by rw [h]; exact ⟨le_rfl, min_le_right _ _⟩
  | succ τ hτ ih =>
    intro Q
    obtain ⟨i1, i2⟩ := ih fun σ h1 h2 => Q σ h1 (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + β * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      have e4 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
      rw [e2, e3, e4]
      refine ⟨by nlinarith, ?_⟩
      rcases min_le_iff.1 i2 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by nlinarith)
    · rw [e2]
      have q := Q τ hτ (Nat.lt_succ_self τ)
      exact ⟨(D.bad_mono hl ⟨q.1, q.2.2⟩).2, (D.bad_mono hl ⟨q.1, q.2.2⟩).1⟩

/-- **On the home line such a leader rests, or has its target under the line**, in the sense of `Under`. -/
theorem rest_or_under {b R : ℝ} {y z : ℝ × ℝ} (hb : b ≠ 0) (h1 : offs b y.1 ≤ 2 / 5) (h2 : y.2 = R + offs b y.1 / 4)
    (h : z.2 ≤ y.2 ∧ min (2 / 5) (offs b y.1) ≤ offs b z.1) : z = y ∨ Under b R z := by
  obtain ⟨h3, h4⟩ := h
  rw [min_eq_right h1] at h4
  have h5 : offs b y.1 ≤ min (offs b z.1) (2 / 5) := le_min h4 h1
  rcases h3.lt_or_eq with h6 | h6
  · exact .inr (.inl (by linarith))
  rcases h4.lt_or_eq with h7 | h7
  · refine .inr ?_
    rcases h1.lt_or_eq with h8 | h8
    · exact .inl (by linarith [lt_min h7 h8])
    · exact .inr ⟨by linarith, by linarith⟩
  · exact .inl (Prod.ext (SevenReturns.offs_inj hb h7.symm) h6)

/-- **What is left open of the one-row start**, at one time.  All followers are on one height `R`, those other than `g` rest there, and the leaders are on the home line to `R`
(on their base columns at `R`, or at most `2/5` outside).  Then either both leaders rest and `g` has a pending target; or the leader of the half of `g` has a pending
target, the other leader rests, the target of `g` is free, and this half has no two followers other than `g`, which needs `n = 6` (`held_big`). -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ R, ((∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i) ∧ (plc r α c t g).2 = R ∧
      ∀ β p, Leads (plc r α c t) β p → (0 ≤ offs β (plc r α c t p).1 ∧ offs β (plc r α c t p).1 ≤ 2 / 5) ∧ (plc r α c t p).2 = R + offs β (plc r α c t p).1 / 4) ∧
    ((tgt r α c t g ≠ plc r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → tgt r α c t p = plc r α c t p) ∨
      ∃ β p, Leads (plc r α c t) β p ∧ tgt r α c t p ≠ plc r α c t p ∧ Own β (plc r α c t g).1 ∧ ¬ Pair (plc r α c t) g β ∧
        ∀ β' p', Leads (plc r α c t) β' p' → p' ≠ p → tgt r α c t p' = plc r α c t p')

/-- **One leader of the one-row start has its target under the home line, and its half has two followers other than `g`**: the start is over in time. -/
theorem over_of_rowUnder {R : ℝ} {a : Fin w.1.m} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (tm : Team x₀ w.1.col e) (hc₀ : Settle.Cells x₀ e)
    (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (row : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i)
    (R₁ : Rim r α c b l t) (R₂ : Rim r α c b' l' t) (low : Below b' R (plc r α c t l')) (und : Under b' R (tgt r α c t l'))
    (hp : Pair (plc r α c t) g b') (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨k₁, k₀, n1, n0, i1, i0, o1, o0, lt⟩ := hp
  -- a follower of the other half that is not `g`
  obtain ⟨u, un, iu, ou⟩ : ∃ u, u ≠ g ∧ Inner w.1.n (plc r α c t u).1 ∧ Own b (plc r α c t u).1 := by
    have col : ∀ {f}, Inner w.1.n (x₀ f).1 → Inner w.1.n (plc r α c t f).1 ∧ (plc r α c t f).1 = (x₀ f).1 := fun hf =>
      have h := Settle.same_inner D.n5 hc₀ (D.cells t) hf
      ⟨h, (Settle.inner_at D.n5 (D.cells t) h).trans (Settle.inner_at D.n5 hc₀ hf).symm⟩
    obtain ⟨i, i1, i2, i3⟩ := half_at (i := 1) tm hc₀ D.even (D.lead t).1 le_rfl (by omega)
    obtain ⟨j, j1, j2, j3⟩ := half_at (i := 2) tm hc₀ D.even (D.lead t).1 (by omega) (by omega)
    by_cases hi : i = g
    · refine ⟨j, ?_, (col j1).1, by rw [(col j1).2]; exact j2⟩
      rintro rfl; rw [hi, j3] at i3; norm_num at i3
    · exact ⟨i, hi, (col i1).1, by rw [(col i1).2]; exact i2⟩
  have on : OnCol w.1.n (plc r α c t u).1 := ⟨e u, (e u).isLt, Settle.inner_at D.n5 (D.cells t) iu⟩
  have on₀ : OnCol w.1.n (plc r α c t k₀).1 := ⟨e k₀, (e k₀).isLt, Settle.inner_at D.n5 (D.cells t) i0⟩
  obtain ⟨p0, t0⟩ := row k₀ n0 i0
  obtain ⟨p1, t1⟩ := row k₁ n1 i1
  refine over_of_sunk (R := R) D hn hF hH hN hJ hP (k₀ := k₀) (k₁ := k₁) (u := u)
    ⟨i0.foll, i1.foll, iu.foll, (one k₁ n1 i1).trans (one k₀ n0 i0).symm, (one u un iu).trans (one k₀ n0 i0).symm, lt,
      own_closer (D.lead t).1 on ou fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 on₀ h o0), o0, o1⟩ i0 i1 iu
    ⟨p0, by rw [t0]; exact p0, by rw [p1, sub_self, abs_zero]; norm_num, by rw [t1, p1, sub_self, abs_zero]; norm_num, R₂, low, und, fun h => ?_⟩ hE
  rcases h with h | h
  · exact absurd R₁.1 (not_le.2 h)
  · exact absurd R₁.2.1 (not_le.2 h)

/-- **The one-row start** (item 2).  All robots rest and the leaders are at home; the follower `g` looks and takes the foreign colour `a` for its own; the other followers have the
colour `a` and one height.  Then the start is over in time, or at some time the state is `Held`. -/
theorem over_or_held {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2)
    (hE : r.EpochsBetween (J + N + 4 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ τ, t ≤ τ ∧ τ ≤ T ∧ Held r α c g τ := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  obtain ⟨T₀, E₁, E₂⟩ := epochs_add _ hE
  have hT₀ := epochs_le E₂
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have row0 : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun i hi hi' =>
    views_row V tm hn D.even (fun j hj hj' => one j hj (inner_of tm hj')) (fun j k hj hk hj' hk' => lev j k hj hk (inner_of tm hj') (inner_of tm hk')) hi hi'.foll
  generalize hRow : row X (rk (palette w.1.col) a) = R at row0
  -- the followers have the colours of both leaders
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    have two : ∀ {i j k : Fin w.1.n}, (∃ β, Leads (plc r α c t) β i) → (∃ β, Leads (plc r α c t) β j) → (∃ β, Leads (plc r α c t) β k) → j ≠ i → k = i ∨ k = j := by
      rintro i j k ⟨β₁, h1⟩ ⟨β₂, h2⟩ ⟨β₃, h3⟩ hne
      rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
    intro p hp
    have hp' : ∃ β, Leads (plc r α c t) β p := by
      rcases hp with rfl | rfl
      · exact ⟨b, D.lead t⟩
      · exact ⟨b', D.lead' t⟩
    obtain ⟨j, j1, j2⟩ := tm.twice p
    rcases tm.foll_or j with hj | hj
    · exact ⟨j, D.inner 0 (inner_of tm hj), j2⟩
    obtain ⟨k, k1, k2⟩ := tm.twice g
    have hk : ∃ β, Leads (plc r α c t) β k := (tm.foll_or k).resolve_left fun h => ha ((one k k1 (inner_of tm h)).symm.trans k2)
    refine ⟨g, D.inner 0 hg, k2.symm.trans ?_⟩
    rcases two hp' hj hk j1 with rfl | rfl
    · rfl
    · exact j2
  have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) X g| := foreign_far V ha
  have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have rk2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have rk3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have rk4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have c0 := abs_le.1 (lost_close V (.inl rfl))
  have hc0 := c0
  rw [gap_eq] at hc0
  refine hO ?_
  suffices h : ∃ u ≤ T₀, Over r α c u by
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, h1.trans hT₀, h2⟩
  refine over_of_quiet (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hg
    (fun i hi hi' => ⟨V.calm hi hi'.foll, by rw [h0]; exact V.calm hi hi'.foll⟩) (D.look hl).1 far (abs_le.2 ⟨by linarith [c0.1], by linarith [c0.2]⟩) (by linarith [hc0.2])
    ?_ E₁
  intro O τ h1 h2 S Q
  by_contra hQ
  have Sτ := S τ h1 le_rfl
  have frozen := others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S τ h1 le_rfl
  have back : ∀ {k}, Inner w.1.n (plc r α c τ k).1 → Inner w.1.n (plc r α c t k).1 := fun h => D.inner t h
  have rowτ : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → (plc r α c τ i).2 = R ∧ tgt r α c τ i = plc r α c τ i := fun i hi hi' => by
    obtain ⟨k1, k2⟩ := frozen i hi (back hi')
    rw [k2, k1]; exact ⟨row0 i hi (back hi'), rfl⟩
  have near := abs_le.1 (lost_close V Sτ.2)
  rw [gap_eq] at near
  -- the first time that is not quiet: all are on the home line
  have line : (plc r α c τ g).2 = R ∧ (∀ β p, Leads (plc r α c τ) β p →
      (0 ≤ offs β (plc r α c τ p).1 ∧ offs β (plc r α c τ p).1 ≤ 2 / 5) ∧ (plc r α c τ p).2 = R + offs β (plc r α c τ p).1 / 4) ∧
      (tgt r α c τ = plc r α c τ → Over r α c τ) := by
    by_cases hH' : ∃ H, HomeX (plc r α c τ) H
    · obtain ⟨H', hH'⟩ := hH'
      obtain ⟨k, -, kg, -, hk⟩ := SevenHaltSix.foll_ne tm hn D.even g g g
      obtain rfl : R = H' := (rowτ k kg (D.inner τ (inner_of tm hk))).1.symm.trans (hH'.1 k (D.inner τ (inner_of tm hk)))
      refine ⟨hH'.1 g (D.inner τ hg), hH'.2.1, fun h => ?_⟩
      exact D.homing_over hH' (fun i hi => by rw [h]; exact hH'.1 i hi) ⟨by rw [h]; exact hH'.2.1 b l (D.lead τ), by rw [h]⟩ (by rw [h])
    · obtain ⟨p, ⟨β, hp⟩, hS⟩ : ∃ p, (∃ β, Leads (plc r α c τ) β p) ∧ Snd w.1.col (plc r α c τ) p := by
        by_contra hno
        push Not at hno
        exact hQ ⟨hH', hno l ⟨b, D.lead τ⟩, hno l' ⟨b', D.lead' τ⟩⟩
      have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 p hS) Sτ.1.rim.1
      have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' p hS) Sτ.1.rim'.1
      obtain ⟨tm', home, hgf, hK⟩ := drift_home D tm (D.inner 0 hg) Sτ.1 z1 z2
      obtain ⟨-, -, -, k2, k3⟩ := service_of_good tm' hn D.even home hK hgf (Sτ.2.far far) Sτ.1.low.1 (fun j hj hj' => one j hj (back (inner_of tm' hj'))) hp hS
      rw [hRow] at k2 k3
      refine ⟨k2.resolve_right fun k => ?_, fun β p hp => ?_, fun h => over_of_restGood D hn h home hK hgf (Sτ.2.far far) hp hS⟩
      · rw [gap_eq, ← hRow] at k
        unfold row at k
        linarith [near.1]
      · rw [k3 β p hp]
        show (0 ≤ offs β β ∧ offs β β ≤ 2 / 5) ∧ R = R + offs β β / 4
        rw [offs_base (ne_zero D.n5 D.even hp.1)]; norm_num
  obtain ⟨gR, line, atRest⟩ := line
  have oneτ : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a := fun i hi hi' => one i hi (back hi')
  have E₃ := epochs_earlier h2 E₂
  have low : ∀ β p, Leads (plc r α c τ) β p → Below β R (plc r α c τ p) := fun β p hp => by
    unfold Below; rw [min_eq_left (line β p hp).1.2, (line β p hp).2]
  have k' := line b' l' (D.lead' τ)
  have k := line b l (D.lead τ)
  have u' := rest_or_under D.b0' k'.1.2 k'.2 (falls_on D (by rw [h0]) τ h1 Q)
  have u := rest_or_under D.b0 k.1.2 k.2 (falls_on D.symm (by rw [h0]) τ h1 fun σ h3 h4 => ⟨(Q σ h3 h4).1, (Q σ h3 h4).2.2, (Q σ h3 h4).2.1⟩)
  have end' : Under b' R (tgt r α c τ l') → ¬ Pair (plc r α c τ) g b' := fun h hp =>
    hO (over_of_rowUnder D hn hF hH hN hJ hP tm (D.cells t) oneτ rowτ Sτ.1.rim Sτ.1.rim' (low _ _ (D.lead' τ)) h hp E₃)
  have end₁ : Under b R (tgt r α c τ l) → ¬ Pair (plc r α c τ) g b := fun h hp =>
    hO (over_of_rowUnder D.symm hn hF hH.symm hN hJ (fun p hp => hP p hp.symm) tm (D.cells t) oneτ rowτ Sτ.1.rim' Sτ.1.rim (low _ _ (D.lead τ)) h hp E₃)
  -- the half without `g` has a pair
  have pair : ∀ {β}, Base w.1.n β → ¬ Own β (plc r α c τ g).1 → Pair (plc r α c τ) g β := by
    intro β hβ ho
    have hco : ∀ {f}, Inner w.1.n (plc r α c t f).1 → (plc r α c τ f).1 = (plc r α c t f).1 := fun hf => D.column τ hf
    obtain ⟨i, j, i1, j1, i2, j2, i3, j3, h⟩ := pair_ex (g := g) tm (D.cells t) D.even hn hβ (.inl (by rw [← hco hg]; exact ho))
    exact ⟨i, j, i1, j1, D.inner τ i2, D.inner τ j2, by rw [hco i2]; exact i3, by rw [hco j2]; exact j3, by rw [hco i2, hco j2]; exact h⟩
  have on : OnCol w.1.n (plc r α c τ g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells τ) (D.inner τ hg)⟩
  have own' : Under b' R (tgt r α c τ l') → Own b' (plc r α c τ g).1 := fun h => by_contra fun h' => end' h (pair (D.lead' τ).1 h')
  have own : Under b R (tgt r α c τ l) → Own b (plc r α c τ g).1 := fun h => by_contra fun h' => end₁ h (pair (D.lead τ).1 h')
  refine hB τ h1 (h2.trans hT₀) ⟨R, ⟨rowτ, gR, line⟩, ?_⟩
  have ne' : ∀ {β : ℝ} {y z : ℝ × ℝ}, (0 ≤ offs β y.1 ∧ offs β y.1 ≤ 2 / 5) ∧ y.2 = R + offs β y.1 / 4 → Under β R z → z ≠ y := by
    rintro β y z ⟨⟨m1, m2⟩, m3⟩ h rfl
    rcases h with h | ⟨h, -⟩
    · rw [min_eq_left m2, m3] at h; exact lt_irrefl _ h
    · linarith
  rcases u' with u' | u' <;> rcases u with u | u
  · have rest : ∀ β p, Leads (plc r α c τ) β p → tgt r α c τ p = plc r α c τ p := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact u
      · exact u'
    refine .inl ⟨fun hgr => hO ⟨τ, h2.trans hT₀, atRest (funext fun i => ?_)⟩, rest⟩
    by_cases hi : Inner w.1.n (plc r α c τ i).1
    · by_cases hig : i = g
      · rw [hig]; exact hgr
      · exact (rowτ i hig hi).2
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, h3, h4⟩ := hi
      exact rest β i ⟨h3, h4⟩
  · refine .inr ⟨b, l, D.lead τ, ne' k u, own u, end₁ u, fun β' p' hp hne => ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact u'
  · refine .inr ⟨b', l', D.lead' τ, ne' k' u', own' u', end' u', fun β' p' hp hne => ?_⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact u
    · exact absurd rfl hne
  · exact absurd (own_unique (D.lead τ).1 (D.lead' τ).1 on (own u) (own' u')) D.ne

/-- **With at least eight robots** `Held` means that both leaders rest (on the home line) and only `g` has a pending target. -/
theorem held_big (D : Duo r α c e b b' l l') (hn : 8 ≤ w.1.n) (tm : Team x₀ w.1.col e) (hc₀ : Settle.Cells x₀ e) (h : Held r α c g t) :
    tgt r α c t g ≠ plc r α c t g ∧ ∀ i, i ≠ g → tgt r α c t i = plc r α c t i := by
  obtain ⟨R, ⟨row, -, -⟩, ⟨h1, h2⟩ | ⟨β, p, hp, -, -, hno, -⟩⟩ := h
  · refine ⟨h1, fun i hig => ?_⟩
    by_cases hi : Inner w.1.n (plc r α c t i).1
    · exact (row i hig hi).2
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, h3, h4⟩ := hi
      exact h2 β i ⟨h3, h4⟩
  · exfalso
    have hco : ∀ {f}, Inner w.1.n (x₀ f).1 → Inner w.1.n (plc r α c t f).1 ∧ (plc r α c t f).1 = (x₀ f).1 := fun hf =>
      have h := Settle.same_inner D.n5 hc₀ (D.cells t) hf
      ⟨h, (Settle.inner_at D.n5 (D.cells t) h).trans (Settle.inner_at D.n5 hc₀ hf).symm⟩
    obtain ⟨i, j, i1, j1, i2, j2, i3, j3, h⟩ := pair_ex (g := g) tm hc₀ D.even (by omega) hp.1 (.inr hn)
    exact hno ⟨i, j, i1, j1, (hco i2).1, (hco j2).1, by rw [(hco i2).2]; exact i3, by rw [(hco j2).2]; exact j3, by rw [(hco i2).2, (hco j2).2]; exact h⟩

/-- **A last step at rest** (item 2), with no hypothesis on the colours or heights beside the follower that moves: the start is over in time, or at some time the state is
`Held`. -/
theorem over_or_held_of_restStep (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 5 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g τ, t ≤ τ ∧ τ ≤ T ∧ Held r α c g τ := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine hO (over_of_restStep_of D hn hF hH hN hJ h0 hb (fun g a X hc V ha => ?_) h (epochs_fewer hE (by unfold sunkEpochs; omega)))
  by_cases hU : Uneven r α c t g
  · exact over_of_uneven D hn hF hH hN hJ h0 hb hc V ha hU (epochs_fewer hE (by omega))
  unfold Uneven at hU
  push Not at hU
  -- one row: the others have one colour, the one that `g` reads, or `over_of_foreign_open` applies
  by_cases one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  swap
  · push Not at one
    obtain ⟨i, h1, h2, h3⟩ := one
    exact over_of_foreign_open D hn hF hH hN hJ (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hc.1 hc.2.1 V ha
      (fun i hi hi' => by rw [h0]; exact V.calm hi hi'.foll) (.inl ⟨i, h1, h2, h3⟩) (epochs_fewer hE (by omega))
  exact (over_or_held D hn hF hH hN hJ h0 hb hc.1 hc.2.1 V ha one (fun i j h1 h2 h3 h4 => (hU.1 i j h1 h2 h3 h4).2) (epochs_fewer hE (by omega))).resolve_right
    fun ⟨τ, h1, h2, h3⟩ => hB g τ h1 h2 h3

end under

end SevenLastMono

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
