module

public import MobilityMatters.Survey.Separation.Async.SevenOddLoose

/-!
# Seventh revision, five robots: with two pending followers the level can fall for ever

The task was `LooseAny` for a leader of the **last** rank (`SevenOddExact`, five robots, two colours).  This file does **not** prove it.  It proves what stands in
the way of the last step, "two pending followers": from a state with **two** old moves of followers the literal grid rules allow an endless run.

**Result** (`endless`).  Five robots, two colours; the leader and the followers in the columns `-2, 2` have rank `2`, the followers in the columns `-1, 1` have rank `1`.  At
the start the leader rests at home on `(0, v)`, every follower is on its right row under `v`, and only the two followers of rank `1` have old targets, `1/4` and `3/4`
below their rows.  Then there is an endless sequence of literal events, with early stops only after a distance of at least `1/4`, in which no state is at rest, no break is
complete, every robot looks again and again, and the level falls by `1/2` in every round of `24` events.

So a statement "a state with the leader at home, followers on their rows and old targets straight below is over or at rest within a named number of epochs" is
**false** for two pending followers (a consequence in words: no theorem of this file mentions epochs).  For one pending follower this file gives no counterexample; `SevenOddExact` proves two cases of it.

**What this does not say.**  The start is **planted**.  It is not reached here from idle robots, and nothing is claimed about a run after an `Entry`.  So
`SevenOddExact.LooseAny` and `SevenOddHeld.LooseEnds` are **not** refuted.  The sequence is one of events of the grid rules (`SevenHeightLoss.Unbroken`), not an
admitted run of the engine, which starts with idle robots.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is
our seventh revision (`RevisedSeven`), not the program of the paper.  The run, the numbers and the states are ours and are not in the paper.

## The round

Write `s = sin 18° / 3` and `S = sin 36° / 3` (`small` and `big` of `SevenOddLoose`).  The leader is on `(0, v)`.  The states have the numbers of `ph`.

* `0-5`: both followers of rank `2` are nearest ones of the leader's colour, and both give the last signal (`signals`).  They go `1/4` down.  The leader answers
  (`answers`): it goes down towards its row and will be stopped at the height `v - 1/2 - s`.
* `6-10`: the leader passes `(0, v - 1/4)`, and the followers of rank `1` pass their rows under `v - 1/4`.  Now every place is right for the level `v - 1/4`, and the
  followers of rank `2` give the last signal **again**.
* `11-12`: the leader stops.  Its view is not sound, so it breaks sideways (`breaks_side`), towards the follower `c` of rank `1` that rests; it will be stopped.
* `13-17`: it passes the signal point of `c` for the **wrong** rank `2` under the level `v - 1/2 - s + S`, while the three other followers pass their rows under this level.
  `c` looks and obeys (`look_wrong`): it gets a new old target.
* `18-24`: the leader stops at the signal point of `c` for its **right** rank under `v - 1/2`, while all four followers pass their rows under `v - 1/2`.  The view is good,
  and the leader goes home to `(0, v - 1/2)`.  Now the other follower of rank `1` has the target `1/4` below its row, and `c` has the target `3/4` below: the start, `1/2` lower.

The leader goes to the other side in the next round.  This is allowed: the robots agree on one axis only, and the frames may change with every *Look*.

## What is missing for `LooseAny`

A proof for two pending followers must use where their old targets come from.  It has to exclude a state in which the leader is at home, all followers are on their
rows and **both** followers of one colour have old targets below their rows.  By hand, not proved: after an `Entry` the only source of common old targets is rule W, which gives
`1/10` of height, and one wrong call followed by a homecoming costs the leader `(S - s)`, about `0.093`; two of them cost more than `1/10`.

For **one** pending follower `a` and a leader of the last rank, also by hand and not proved: the mate of `a` rests, and it fixes the level of every view while the
leader is on the middle column.  The level can still fall by `1/4` in a service while `a` moves, if the two followers of rank `2` are equally far out.  If they are not, the
farther one gives no signal and fixes the level.  So "not equally far out" is the easier case and should come first.

## Status

| statement | status | hypotheses |
|---|---|---|
| `unsound_mid`, `breaks_side`: on the middle column, less than `3/2` (`3/4`) below `Ξ`, the leader has no good view and breaks sideways | PROVED | odd `n ≥ 5`, a frame, `l` leads, every colour twice, all followers on their rows under `Ξ`, two followers not equally far out |
| `signals`: a nearest follower of the leader's colour goes `1/4` down | PROVED | odd `n ≥ 5`, `Team`, a frame, `l` leads and is on `(0, Ξ)`, all followers on their rows |
| `answers`: the leader goes to its row, also if several nearest followers have signalled | PROVED | the same, but nearest followers of the leader's colour may be `1/4` below their rows, and one is |
| `ph_step`, `ph_end`: one round | PROVED | `n = 5`, the colours above, `0 ≤ q ≤ 1/4` (`q` is the least distance before an early stop) |
| `endless` | PROVED | the same; the start is planted |
| (1) one pending follower exactly on its row, leader of the last rank, `n = 5` | OPEN, not attempted in Lean | |
| (2) target of `a` at most `1/4` below its right row | OPEN, not attempted | |
| (3) a run after an `Entry` reaches the hypotheses of `held` | OPEN; what is missing is named above | |
| the start of `endless` is reached, or is not reached, from idle robots | OPEN | |
| (4) `LooseAny`, `LooseEnds`, also for `n = 5` | OPEN | |

## Search

Evidence, not a proof.  The round was found by hand and first checked by a C++ port of the rules (long double, tolerance `1e-11`): 200 rounds, no violation.

The search of `SevenOddExact` for case (1) had 5 094 310 starts.  In 1 931 380 of them the two followers of the last rank were planted equally far out.  1 187 781 starts had random
colours; the sampler gives this property with probability `1/6` there, so about 198 000 more are **expected**, not counted.  All starts ended over or at rest, after at most
4 completed epochs.  They had one pending follower, so they say nothing against `endless`.

Import closure: 134 library modules.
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

namespace SevenOddLast

open Settle (Cells lead_one)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (view_insert sight_ex obeys_any)
open SevenColumnHeight (Evt row_le)
open SevenHeightLoss (mid_rules reach_mid finish_rest order_rest Unbroken)
open SevenLossRun (leads_of no_wait toward_down goes_last way_one)
open SevenOddLoose (seat tau wide small near numbers odd5 five half_five)
open SevenOddLoose renaming big → deep
open Six.Service (InOrder)

/-! ## Three looks, for every odd `n ≥ 5` -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l f : Fin n} {col : Fin n → Fin m} {Ξ h₀ σ : ℝ}
  {Q : GridView m} {s : ℝ × ℝ}

/-- **All followers are on their rows and the leader is on the middle column, below `Ξ` and less than `3/2` below it: the places are not
sound**, whatever the colour of the leader.  `SevenHeightLoss.not_sound_mid` for `n ≥ 5`; it needs only two followers that are not equally far out. -/
theorem unsound_mid (ho : Odd n) (h5 : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hfar : ∃ f g, f ≠ l ∧ g ≠ l ∧ |(x f).1| < |(x g).1|) (hx : x l = (0, h₀)) (hh : Ξ - 3 / 2 < h₀ ∧ h₀ < Ξ)
    (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f) {v : ℝ} {S : GridView m} (hV : View col x l v S) : ¬ Sound n (palette col) S := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have ne_l : ∀ {u : ℝ}, Foll n u → u ≠ 0 := fun hu e' => hu 0 hb (by rw [e']; unfold Near; norm_num)
  have back : ∀ q ∈ S, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (((x j).1, (x j).2 - v), col j) := fun q hq hf => by
    obtain ⟨j, h1, h2⟩ := hV.back q hq
    have hj : j ≠ l := by
      rintro rfl
      exact ne_l hf (by rw [h1, hx])
    exact ⟨j, hj, Prod.ext h1 (h2 (inn j hj) hj)⟩
  have mem : ∀ g, g ≠ l → (((x g).1, (x g).2 - v), col g) ∈ S := fun g hg => by
    obtain ⟨c, h1, h2⟩ := hV.all g
    rwa [h2 (inn g hg) hg] at h1
  have onc : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hf => by
    obtain ⟨j, hj, rfl⟩ := back q hq hf
    exact onCol_of h5 hc (inn j hj)
  obtain ⟨c, hcS, -⟩ := hV.all l
  have hwl : Wide (((x l).1, (x l).2 - v), c).1.1 0 := hl.2
  have rowx : ∀ g, g ≠ l → (x g).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := hr
  have rk1 : ∀ c, c ∈ palette col → (1 : ℝ) ≤ (rk (palette col) c : ℕ) := fun c hc => by exact_mod_cast rk_pos hc
  have xh : (x l).2 = h₀ := by rw [hx]
  obtain ⟨f, g, hf, hg', hfg⟩ := hfar
  rintro ⟨-, Ξ', ⟨-, hg, hR⟩ | ⟨h1, h2⟩⟩
  · -- a service
    have e1 : h₀ - v = Ξ' := by
      have := reach_mid ho hV.pal onc (hR 0 hb _ hcS hwl) (by show (x l).1 = 0; rw [hx])
      rw [← this]; show _ = (x l).2 - v; rw [hx]
    have k1 := rk1 _ (mem_palette col g)
    have hxg := rowx g hg'
    rcases hg _ (mem g hg') (foll_of (inn g hg')) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
    · have h : (x g).2 - v = Ξ' := h
      linarith [hh.1]
    · have h : (x g).2 - v = Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
      linarith [hh.2]
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      have hjl : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, by rw [hj] at hw'; exact hw'⟩) hl
      refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn g hg')) (foll_of (inn g hg')) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ').2.2 ?_
      have h : l'.1 = sig n (palette col).card 0 Ξ' (x g).1 (rk (palette col) (col g)) := h
      rw [← h, hj, hjl]; show (x l).1 = 0; rw [hx]
  · -- a final phase
    have offg : ∀ g, g ≠ l → off (palette col) Ξ' (((x g).1, (x g).2 - v), col g) = Ξ - v - Ξ' := fun g hg => by
      show (x g).2 - v - (Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2)) = _
      rw [rowx g hg]; ring
    have e0 : Ξ - v - Ξ' = 0 := by
      by_contra hne
      have o1 := offg f hf
      have o2 := offg g hg'
      obtain ⟨a1, ⟨b, l', -, -, -, hbb, hcl, -⟩, -⟩ := (h1 _ (mem g hg') (foll_of (inn g hg'))).2 (by rw [o2]; exact hne)
      obtain rfl := (base_odd ho).1 hbb
      have := hcl _ (mem f hf) (foll_of (inn f hf)) (a1 _ (mem f hf) (foll_of (inn f hf)) (by rw [o1]; exact hne))
      have : |(x g).1 - 0| ≤ |(x f).1 - 0| := this
      rw [sub_zero, sub_zero] at this
      linarith
    have hcK := rk1 c (hV.pal _ hcS)
    rcases h2 0 hb _ hcS hwl with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hf, -, ⟨-, -, h⟩, -⟩ | ⟨-, h | ⟨h, -⟩⟩
    · have h : (x l).2 - v = Ξ' - ((rk (palette col) c : ℕ) + 1 / 2) := h
      linarith [hh.1]
    · have h : (x l).2 - v = Ξ' := congrArg Prod.snd h
      linarith [hh.2]
    · obtain ⟨j, hj, rfl⟩ := back q hq hf
      rw [offg j hj, e0] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl _ h
    · have := reach_mid ho hV.pal onc h (by show (x l).1 = 0; rw [hx])
      have this : (x l).2 - v = Ξ' := this
      linarith [hh.2]
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hV.pal _ hcS)
      have hj : col j = c := hj
      by_cases hjl : j = l
      · obtain ⟨j', h3, h4⟩ := htw l
        exact h _ (mem j' h3) (foll_of (inn j' h3)) (by show col j' = c; rw [h4, ← hjl]; exact hj)
      · exact h _ (mem j hjl) (foll_of (inn j hjl)) hj

/-- **Then the leader breaks sideways** at its height, to `1/2` on the side `σ`, if it is less than `3/4` below `Ξ`. -/
theorem breaks_side (ho : Odd n) (h5 : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hfar : ∃ f g, f ≠ l ∧ g ≠ l ∧ |(x f).1| < |(x g).1|) (hx : x l = (0, h₀)) (hh : Ξ - 3 / 4 < h₀ ∧ h₀ < Ξ)
    (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f) (hQ : Sight (lower (x l).2 x) col l Q) :
    GridStep σ n (palette col) Q (x l).1 (σ / 2, 0) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hv := view_pts hQ
  have x0 : (x l).1 = 0 := by rw [hx]
  have xh : (x l).2 = h₀ := by rw [hx]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  obtain ⟨g, hgl, -⟩ := htw l
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun h => h 0 hb hl.2, 0, hb, hl.2, .inr ⟨?_, ?_⟩⟩⟩⟩
  · rintro ⟨H, h⟩; exact m1 ⟨_, (homeAt_iff hv).1 h⟩
  · rintro ⟨H, h⟩; exact m2 ⟨_, (waitAt_iff hv).1 h⟩
  · rintro ⟨c, hcK, hS⟩
    exact unsound_mid ho h5 hc hl htw hfar hx ⟨by linarith [hh.1], hh.2⟩ hr (view_insert hQ hcK) hS
  · obtain ⟨j, hj, -, hB⟩ := SevenLossRun.bottom_ex ho h5 hc hl hgl hQ
    have low : (x j).2 ≤ Ξ - 3 / 2 := by rw [hr j hj]; exact row_le (rk_pos (mem_palette col j))
    have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    refine ⟨_, hB, ?_⟩
    unfold BreakAt
    rw [offs_mid, x0, abs_zero, xh]
    refine .inr ⟨by norm_num, .inr ⟨by linarith [hh.1], .inl ⟨⟨by norm_num, by linarith [hh.1]⟩, ?_⟩⟩⟩
    unfold outward
    rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]

/-- **A last signal**: the leader is on `(0, Ξ)`, all followers are on their rows, and `f` is a nearest follower of the leader's colour.  The
literal rule sends `f` down by `1/4`.  Other followers may be equally near; the rule does not forbid that all of them give the signal. -/
theorem signals (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ))
    (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f) (hf : f ≠ l) (hcf : col f = col l) (hnear : ∀ g, g ≠ l → col g = col l → |(x f).1| ≤ |(x g).1|)
    (hQ : Sight (lower (x f).2 x) col f Q) (hs : GridStep σ n (palette col) Q (x f).1 s) : s = ((x f).1, -(1 / 4)) := by
  have hn := hT.n5
  have hb : Base n 0 := (base_odd ho).2 rfl
  have fi := (inner_ne ho hn hc hl).2 hf
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e', hx]; unfold Near; norm_num)
  have lead : ∀ b l', Leads x b l' → b = 0 ∧ l' = l := fun b l' h => by
    obtain rfl := (base_odd ho).1 h.1
    exact ⟨rfl, lead_one hn hc h hl⟩
  have hF : Finish col x x Ξ := finish_rest ho hn hc hl hx fun f hf => .inl (hr f hf)
  have hO : InOrder col x x Ξ := order_rest ho hn hc hl hx ⟨f, hf, hcf⟩ fun f hf => .inl (hr f hf)
  have hT' := Six.Service.team_shift hT (x f).2
  have hO' := Six.Service.inOrder_shift (x f).2 hO
  have h0 : (lower (x f).2 x f).2 = 0 := sub_self _
  have hF' := finish_shift (x f).2 hF
  have hs' := (Six.Service.look_same hT' hO' hQ h0).1 ((look_six (σ := σ) hT' hO' hQ h0).1 hs)
  rcases hs' with ⟨-, hs'⟩ | ⟨hu, -⟩
  swap
  · exact absurd fi hu
  have k1 : (1 : ℝ) ≤ (rk (palette col) (col l) : ℕ) := by exact_mod_cast rk_pos (mem_palette col l)
  have nd : ¬ LeadDone col (lower (x f).2 x) (lower (x f).2 x) (Ξ - (x f).2) 0 l := fun h => by
    have h1 : (x l).2 - (x f).2 = Ξ - (x f).2 - ((rk (palette col) (col l) : ℕ) + 1 / 2) := congrArg Prod.snd h.2.1
    rw [hx] at h1
    have h1 : Ξ - (x f).2 = Ξ - (x f).2 - ((rk (palette col) (col l) : ℕ) + 1 / 2) := h1
    linarith
  have rz : rowOf col (Ξ - (x f).2) f = 0 := by rw [rowOf_shift, hr f hf, sub_self]
  have wa : Six.Service.Wanted col (lower (x f).2 x) (lower (x f).2 x) (Ξ - (x f).2) 0 l f :=
    ⟨hl, ⟨foll_of fi, hcf, fun g hg hcg => by
      rw [sub_zero, sub_zero]; exact hnear g (ne_l hg) hcg⟩, nd⟩
  have ne : ¬ Six.Service.Earlier col (lower (x f).2 x) (lower (x f).2 x) (Ξ - (x f).2) f := by
    rintro ⟨b, l', hl', -, hlt, -⟩
    obtain ⟨-, rfl⟩ := lead b l' hl'
    rw [hcf] at hlt; exact lt_irrefl _ hlt
  have ec : Six.Service.call col (lower (x f).2 x) (lower (x f).2 x) (Ξ - (x f).2) f = -(1 / 4) := by
    unfold Six.Service.call
    rw [ite_eq_right ne, ite_eq_left ⟨0, l, wa, own_zero _⟩]
  rcases Six.Service.finish_foll_look hT' hF' hQ h0 (fun b l' hl' => by
      obtain ⟨rfl, rfl⟩ := lead b l' hl'
      show (x l').1 = 0; rw [hx]) (foll_of fi) hs' with h | ⟨-, -, -, h⟩
  · rw [h, ec, rz, zero_add]; rfl
  · refine absurd ⟨fun b l' hl' => .inl ?_, fun g hg _ => ?_⟩ h
    · obtain ⟨-, rfl⟩ := lead b l' hl'
      show (x l').2 - _ = _; rw [hx]
    · show (x g).2 - _ = _; rw [rowOf_shift, hr g (ne_l hg)]

/-- **The answer of the leader**: it is on `(0, Ξ)`, the follower `f` has given the last signal, others of its colour may have given it too.
The literal rule sends the leader to its own row. -/
theorem answers (ho : Odd n) (hT : Team x col e) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ))
    (hr : ∀ f, f ≠ l → (x f).2 = rowOf col Ξ f ∨ (x f).2 = rowOf col Ξ f - 1 / 4 ∧ col f = col l ∧
      ∀ g, g ≠ l → col g = col l → |(x f).1| ≤ |(x g).1|)
    (hf : f ≠ l) (hfl : (x f).2 = rowOf col Ξ f - 1 / 4) (hcf : col f = col l) (hnear : ∀ g, g ≠ l → col g = col l → |(x f).1| ≤ |(x g).1|)
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s) : s = (0, rowOf col Ξ l - Ξ) := by
  have hn := hT.n5
  have hb : Base n 0 := (base_odd ho).2 rfl
  have fi := (inner_ne ho hn hc hl).2 hf
  have x0 : (x l).1 = 0 := by rw [hx]
  have ne_l : ∀ {f}, Foll n (x f).1 → f ≠ l := fun {f} hf e' => hf 0 hb (by rw [e', hx]; unfold Near; norm_num)
  have hF : Finish col x x Ξ := finish_rest ho hn hc hl hx hr
  have hO : InOrder col x x Ξ := order_rest ho hn hc hl hx ⟨f, hf, hcf⟩ hr
  have hT' := Six.Service.team_shift hT (x l).2
  have hO' := Six.Service.inOrder_shift (x l).2 hO
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hs' := (Six.Service.look_same hT' hO' hQ h0).1 ((look_six (σ := σ) hT' hO' hQ h0).1 hs)
  have hg : gap col (lower (x l).2 x) (Ξ - (x l).2) f = -(1 / 4) := by
    unfold gap; rw [rowOf_shift]; show (x f).2 - (x l).2 - _ = _; rw [hfl]; ring
  rcases hs' with ⟨hi, -⟩ | ⟨-, b, hb', hw, hs'⟩
  · exact absurd hl.2 (hi 0 hl.1)
  obtain rfl := (base_odd ho).1 hb'
  have := Six.Service.finish_called (f := f) hT' (finish_shift (x l).2 hF) hQ h0 hl x0 ⟨foll_of fi, hcf, fun g hg hcg => by
      rw [sub_zero, sub_zero]; exact hnear g (ne_l hg) hcg⟩ (by rw [hg, abs_neg, abs_of_pos (by norm_num)])
    (.inl ⟨by rw [hg]; norm_num, own_zero _⟩) hs'
  rw [this, rowOf_shift, hx]

end grid

/-! ## Events that name the robot -/

/-- A state: the places and the targets of five robots, in the units of the frame. -/
abbrev St : Type := (Fin 5 → ℝ × ℝ) × (Fin 5 → ℝ × ℝ)

/-- The colours: ranks `2, 1, 2, 1, 2`; robot `2` is the leader. -/
def hue : Fin 5 → Fin 2 := ![1, 0, 1, 0, 1]

/-- **The robot `i` rests and looks**, and the literal rule of the seventh revision gives its new target; it may be stopped after the distance `q`. -/
def LookBy (q : ℝ) (i : Fin 5) (p p' : St) : Prop :=
  p'.1 = p.1 ∧ p.2 i = p.1 i ∧ (∀ j, j ≠ i → p'.2 j = p.2 j) ∧ ∃ Q σ s, (σ = 1 ∨ σ = -1) ∧ Sight (lower (p.1 i).2 p.1) hue i Q ∧
    GridStep σ 5 (palette hue) Q (p.1 i).1 s ∧ SevenOver.Toward q (p.1 i) (p'.2 i) s

/-- The robot `i` moves on towards its target. -/
def MoveBy (i : Fin 5) (p p' : St) : Prop :=
  p'.2 = p.2 ∧ (∀ j, j ≠ i → p'.1 j = p.1 j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p'.1 i = partWay (p.1 i) (p.2 i) β

/-- One event: a move or a *Look*. -/
def Ev (q : ℝ) (p p' : St) : Prop := (∃ i, MoveBy i p p') ∨ ∃ i, LookBy q i p p'

theorem Ev.evt {q : ℝ} {p p' : St} (h : Ev q p p') : Evt hue q p.1 p.2 p'.1 p'.2 := by
  rcases h with ⟨i, h1, h2, β, b0, b1, h3⟩ | ⟨i, h1, h2, h3, Q, σ, s, -, h4, h5, h6⟩
  · exact .inr (.inl ⟨i, β, b0, b1, h3, h2, h1⟩)
  · exact .inr (.inr ⟨i, h1, h2, h3, Q, σ, s, h4, h5, h6⟩)

/-! ## Five robots -/

theorem twice : ∀ i : Fin 5, ∃ j, j ≠ i ∧ hue j = hue i := by decide

theorem card_hue : (palette hue).card = 2 := by decide

theorem rk_hue (j : Fin 5) : rk (palette hue) (hue j) = (hue j : ℕ) + 1 := by
  have : palette hue = Finset.univ := by unfold palette; decide
  rw [this]; unfold rk; revert j; decide

/-- The robot of rank `1` that is called in this round: robot `3` if `b`, else robot `1`. -/
def who (b : Bool) : Fin 5 := bif b then 3 else 1

/-- The side of its column. -/
def side (b : Bool) : ℝ := bif b then 1 else -1

/-- Heights: `a` for the robot called, `o` for the other one of rank `1`, `f` and `g` for the robots `0` and `4`. -/
def hts (b : Bool) (a o f g : ℝ) : Fin 5 → ℝ := bif b then ![f, o, 0, a, g] else ![f, a, 0, o, g]

/-- The leader at `L`, the followers in their columns at the heights `h`. -/
def st (L : ℝ × ℝ) (h : Fin 5 → ℝ) : Fin 5 → ℝ × ℝ := fun j => if j = 2 then L else (seat j, h j)

theorem st_two {L : ℝ × ℝ} {h : Fin 5 → ℝ} : st L h 2 = L := rfl

theorem st_ne {L : ℝ × ℝ} {h : Fin 5 → ℝ} {j : Fin 5} (hj : j ≠ 2) : st L h j = (seat j, h j) := ite_eq_right hj

theorem who_ne (b : Bool) : who b ≠ 2 := by cases b <;> decide

theorem seat_who (b : Bool) : seat (who b) = side b := by
  cases b
  · show ((1 : ℕ) : ℝ) - 2 = -1; norm_num
  · show ((3 : ℕ) : ℝ) - 2 = 1; norm_num

theorem hts_swap (b : Bool) (a o f g : ℝ) : hts (!b) o a f g = hts b a o f g := by cases b <;> rfl

section states

variable {b : Bool} {L M : ℝ × ℝ} {a o f g a' o' f' g' t q Ξ : ℝ}

theorem hts_who : hts b a o f g (who b) = a := by cases b <;> rfl

theorem st_cells {h : Fin 5 → ℝ} (hL : |L.1| ≤ 1 / 2) : Cells (st L h) (Equiv.refl _) := fun j => by
  unfold FCol
  rw [half_five]
  by_cases hj : j = 2
  · subst hj
    have e0 : (((Equiv.refl (Fin 5)) 2 : ℕ) : ℝ) - 2 = 0 := by norm_num
    refine .inl ⟨(base_odd odd5).2 e0, ?_⟩
    rw [e0, st_two]; unfold Wide; rw [ite_eq_left rfl]
    exact hL
  · refine .inr ⟨fun h => hj ?_, by rw [st_ne hj]; rfl⟩
    have h := (base_odd odd5).1 h
    have h : ((j : ℕ) : ℝ) = (2 : ℕ) := by push_cast; exact sub_eq_zero.1 h
    exact Fin.ext (by exact_mod_cast h)

theorem st_leads {h : Fin 5 → ℝ} (hL : |L.1| ≤ 1 / 2) : Leads (st L h) 0 2 := leads_of odd5 hL

theorem st_team {h : Fin 5 → ℝ} (hL : |L.1| < 1 / 3) : Team (st L h) hue (Equiv.refl _) :=
  team_near five odd5 (st_cells (by linarith)) ⟨0, 1, by decide⟩ twice (st_leads (by linarith)) (by
    rw [st_two]; unfold Near; rw [sub_zero]; exact hL)

theorem row_hue (j : Fin 5) : rowOf hue Ξ j = Ξ - (((hue j : ℕ) : ℝ) + 3 / 2) := by
  show Ξ - (((rk (palette hue) (hue j) : ℕ) : ℝ) + 1 / 2) = _
  rw [rk_hue]; push_cast; ring

/-- The followers are on their rows under `Ξ`. -/
theorem on_rows (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2) (h4 : g = Ξ - 5 / 2) :
    ∀ j, j ≠ 2 → (st L (hts b a o f g) j).2 = rowOf hue Ξ j := by
  intro j hj
  rw [st_ne hj, row_hue]
  subst h1 h2 h3 h4
  have e0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have e1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  cases b <;> fin_cases j <;> first
    | exact absurd rfl hj
    | (show Ξ - 3 / 2 = Ξ - (((0 : ℕ) : ℝ) + 3 / 2); rw [e0]; ring)
    | (show Ξ - 5 / 2 = Ξ - (((1 : ℕ) : ℝ) + 3 / 2); rw [e1]; ring)

theorem seat_abs : |seat 0| = 2 ∧ |seat 1| = 1 ∧ |seat 3| = 1 ∧ |seat 4| = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |((0 : ℕ) : ℝ) - 2| = 2; norm_num
  · show |((1 : ℕ) : ℝ) - 2| = 1; norm_num
  · show |((3 : ℕ) : ℝ) - 2| = 1; norm_num
  · show |((4 : ℕ) : ℝ) - 2| = 2; norm_num

/-- Both followers of the leader's colour are nearest ones of this colour. -/
theorem nearest {h : Fin 5 → ℝ} {i : Fin 5} (hi : i = 0 ∨ i = 4) : ∀ j, j ≠ 2 → hue j = hue 2 → |(st L h i).1| ≤ |(st L h j).1| := by
  obtain ⟨h1, -, -, h4⟩ := seat_abs
  have hi2 : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  intro j hj hc
  have : j = 0 ∨ j = 4 := by revert j; decide
  rw [st_ne hi2, st_ne hj]
  show |seat i| ≤ |seat j|
  rcases hi with rfl | rfl <;> rcases this with rfl | rfl <;> simp only [h1, h4, le_refl]

theorem two_far {h : Fin 5 → ℝ} : ∃ i j : Fin 5, i ≠ 2 ∧ j ≠ 2 ∧ |(st L h i).1| < |(st L h j).1| :=
  ⟨1, 0, by decide, by decide, by
    rw [st_ne (by decide), st_ne (by decide)]
    show |seat 1| < |seat 0|
    rw [seat_abs.1, seat_abs.2.1]; norm_num⟩

/-- The signal points for the robot that is called. -/
theorem sig_who (k : ℕ) : sig 5 (palette hue).card 0 Ξ (side b) k = (side b * (Real.cos (k * tau) / 3), Ξ - Real.sin (k * tau) / 3) := by
  have e1 : |side b| = 1 := by cases b <;> simp [side]
  have e2 : Real.sign (side b) = side b := by
    cases b
    · show Real.sign (-1) = -1; exact Real.sign_of_neg (by norm_num)
    · show Real.sign 1 = 1; exact Real.sign_one
  have ea : ang 5 2 0 (side b) k = k * tau := by unfold ang tau; rw [sub_zero, e1]; push_cast; ring
  unfold sig
  rw [card_hue, ea, sub_zero, e2, zero_add]

theorem side_abs {w : ℝ} (hw : 0 < w) : |side b * w| = w := by
  cases b
  · show |(-1) * w| = w; rw [neg_one_mul, abs_neg, abs_of_pos hw]
  · show |1 * w| = w; rw [one_mul, abs_of_pos hw]

/-! ### Moves -/

/-- A follower moves down on its column. -/
theorem drop {h h' k : Fin 5 → ℝ} (i : Fin 5) (hi : i ≠ 2) (h1 : k i ≤ h' i) (h2 : h' i ≤ h i) (hj : ∀ j, j ≠ i → j ≠ 2 → h' j = h j) :
    Ev q (st L h, st M k) (st L h', st M k) := by
  refine .inl ⟨i, rfl, fun j hji => ?_, ?_⟩
  · show st L h' j = st L h j
    by_cases h2 : j = 2
    · rw [h2]; rfl
    · rw [st_ne h2, st_ne h2, hj j hji h2]
  show ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ st L h' i = partWay (st L h i) (st M k i) β
  rw [st_ne hi, st_ne hi, st_ne hi]
  rcases (h1.trans h2).eq_or_lt with e | hlt
  · exact ⟨0, le_rfl, zero_le_one, Prod.ext (by unfold partWay; simp) (by unfold partWay; simp only; linarith)⟩
  · have hD : 0 < h i - k i := sub_pos.2 hlt
    refine ⟨(h i - h' i) / (h i - k i), div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith), Prod.ext (by unfold partWay; simp) ?_⟩
    have := div_mul_cancel₀ (h i - h' i) hD.ne'
    unfold partWay; simp only
    linear_combination this

theorem drop_who (h1 : a' ≤ t) (h2 : t ≤ a) :
    Ev q (st L (hts b a o f g), st M (hts b a' o' f' g')) (st L (hts b t o f g), st M (hts b a' o' f' g')) := by
  refine drop (who b) (who_ne b) (by rw [hts_who, hts_who]; exact h1) (by rw [hts_who, hts_who]; exact h2) fun j hj h => ?_
  cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj

theorem drop_other (h1 : o' ≤ t) (h2 : t ≤ o) :
    Ev q (st L (hts b a o f g), st M (hts b a' o' f' g')) (st L (hts b a t f g), st M (hts b a' o' f' g')) := by
  rw [← hts_swap b a o, ← hts_swap b a' o', ← hts_swap b a t]
  exact drop_who h1 h2

theorem drop_left (h1 : f' ≤ t) (h2 : t ≤ f) :
    Ev q (st L (hts b a o f g), st M (hts b a' o' f' g')) (st L (hts b a o t g), st M (hts b a' o' f' g')) := by
  refine drop 0 (by decide) (by cases b <;> exact h1) (by cases b <;> exact h2) fun j hj h => ?_
  cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj

theorem drop_right (h1 : g' ≤ t) (h2 : t ≤ g) :
    Ev q (st L (hts b a o f g), st M (hts b a' o' f' g')) (st L (hts b a o f t), st M (hts b a' o' f' g')) := by
  refine drop 4 (by decide) (by cases b <;> exact h1) (by cases b <;> exact h2) fun j hj h => ?_
  cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj

/-- The leader moves on. -/
theorem lead_moves {L' : ℝ × ℝ} {h k : Fin 5 → ℝ} (β : ℝ) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e' : L' = partWay L M β) :
    Ev q (st L h, st M k) (st L' h, st M k) :=
  .inl ⟨2, rfl, fun j hj => by show st L' h j = st L h j; rw [st_ne hj, st_ne hj], β, b0, b1, e'⟩

/-! ### Looks -/

/-- A follower that looks gets a target straight below. -/
theorem look_drop {h k k' : Fin 5 → ℝ} (i : Fin 5) (hi : i ≠ 2) {D : ℝ} (hy : k i = h i) (hj : ∀ j, j ≠ i → j ≠ 2 → k' j = k j)
    (hD : D < 0) (h1 : D ≤ k' i - h i) (h2 : q ≤ h i - k' i) (hq : 0 ≤ q)
    (hs : ∀ Q, Sight (lower (st L h i).2 (st L h)) hue i Q → GridStep 1 5 (palette hue) Q (st L h i).1 ((st L h i).1, D)) :
    LookBy q i (st L h, st M k) (st L h, st M k') := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) hue i (st L h i).2
  refine ⟨rfl, by show st M k i = st L h i; rw [st_ne hi, st_ne hi, hy], fun j hji => ?_, Q, 1, _, .inl rfl, hQ, hs Q hQ, ?_⟩
  · show st M k' j = st M k j
    by_cases h2 : j = 2
    · rw [h2]; rfl
    · rw [st_ne h2, st_ne h2, hj j hji h2]
  · have := toward_down (q := q) (p := st L h i) (w := k' i - h i) hD h1 (by linarith) hq (by linarith)
    show SevenOver.Toward q (st L h i) (st M k' i) _
    have e' : st M k' i = ((st L h i).1, (st L h i).2 + (k' i - h i)) := by
      rw [st_ne hi, st_ne hi]; exact Prod.ext rfl (by simp only; ring)
    rw [e']; exact this

/-- A literal step exists, and the lemmas on the rules say which one it is. -/
theorem step_ex {h : Fin 5 → ℝ} (hL : |L.1| ≤ 1 / 2) (i : Fin 5) {Q : GridView 2} (hQ : Sight (lower (st L h i).2 (st L h)) hue i Q) :
    ∃ s, GridStep 1 5 (palette hue) Q (st L h i).1 s := by
  obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of five (st_cells hL) hQ)
  exact ⟨s, hs⟩

/-- The robots `0` and `4` give the last signal. -/
theorem signal_step (i : Fin 5) (hi : i = 0 ∨ i = 4) (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2) (h4 : g = Ξ - 5 / 2)
    (Q : GridView 2) (hQ : Sight (lower (st (0, Ξ) (hts b a o f g) i).2 (st (0, Ξ) (hts b a o f g))) hue i Q) :
    GridStep 1 5 (palette hue) Q (st (0, Ξ) (hts b a o f g) i).1 ((st (0, Ξ) (hts b a o f g) i).1, -(1 / 4)) := by
  have z : |((0, Ξ) : ℝ × ℝ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  obtain ⟨s, hs⟩ := step_ex (by linarith) i hQ
  rwa [signals odd5 (st_team z) (st_cells (by linarith)) (st_leads (by linarith)) rfl (on_rows h1 h2 h3 h4)
    (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> rfl) (nearest hi) hQ hs] at hs

theorem look_left (h0 : 0 ≤ q) (hq : q ≤ 1 / 4) (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2) (h4 : g = Ξ - 5 / 2)
    (h5 : f' = f) (ht : t = f - 1 / 4) :
    LookBy q 0 (st (0, Ξ) (hts b a o f g), st M (hts b a' o' f' g')) (st (0, Ξ) (hts b a o f g), st M (hts b a' o' t g')) := by
  have e1 : ∀ a o f g, hts b a o f g 0 = f := fun _ _ _ _ => by cases b <;> rfl
  refine look_drop 0 (by decide) (by rw [e1, e1, h5]) (fun j hj h => ?_) (D := -(1 / 4)) (by norm_num) (by rw [e1, e1]; linarith)
    (by rw [e1, e1]; linarith) h0 (signal_step 0 (.inl rfl) h1 h2 h3 h4)
  cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj

theorem look_right (h0 : 0 ≤ q) (hq : q ≤ 1 / 4) (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2) (h4 : g = Ξ - 5 / 2)
    (h5 : g' = g) (ht : t = g - 1 / 4) :
    LookBy q 4 (st (0, Ξ) (hts b a o f g), st M (hts b a' o' f' g')) (st (0, Ξ) (hts b a o f g), st M (hts b a' o' f' t)) := by
  have e1 : ∀ a o f g, hts b a o f g 4 = g := fun _ _ _ _ => by cases b <;> rfl
  refine look_drop 4 (by decide) (by rw [e1, e1, h5]) (fun j hj h => ?_) (D := -(1 / 4)) (by norm_num) (by rw [e1, e1]; linarith)
    (by rw [e1, e1]; linarith) h0 (signal_step 4 (.inr rfl) h1 h2 h3 h4)
  cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj

/-- The leader looks. -/
theorem look_lead {h k : Fin 5 → ℝ} {z d : ℝ × ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ Q, Sight (lower (st L h 2).2 (st L h)) hue 2 Q → GridStep σ 5 (palette hue) Q (st L h 2).1 d) (hT : SevenOver.Toward q L z d) :
    LookBy q 2 (st L h, st L k) (st L h, st z k) := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) hue 2 (st L h 2).2
  exact ⟨rfl, rfl, fun j hj => by show st z k j = st L k j; rw [st_ne hj, st_ne hj], Q, σ, d, hσ, hQ, hs Q hQ, hT⟩

/-- **Both have given the last signal: the leader goes down**; it is stopped at the height `t`. -/
theorem look_answer {k : Fin 5 → ℝ} (h0 : 0 ≤ q) (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 11 / 4) (h4 : g = Ξ - 11 / 4)
    (t1 : Ξ - 5 / 2 ≤ t) (t2 : t ≤ Ξ - q) :
    LookBy q 2 (st (0, Ξ) (hts b a o f g), st (0, Ξ) k) (st (0, Ξ) (hts b a o f g), st (0, t) k) := by
  have z : |((0, Ξ) : ℝ × ℝ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have r0 : rowOf hue Ξ 0 = Ξ - 5 / 2 := by rw [row_hue]; show Ξ - (((1 : ℕ) : ℝ) + 3 / 2) = _; push_cast; ring
  have r2 : rowOf hue Ξ 2 = Ξ - 5 / 2 := r0
  have r4 : rowOf hue Ξ 4 = Ξ - 5 / 2 := r0
  have s0 : (st (0, Ξ) (hts b a o f g) 0).2 = rowOf hue Ξ 0 - 1 / 4 := by
    rw [r0, st_ne (by decide)]; show hts b a o f g 0 = _
    have : hts b a o f g 0 = f := by cases b <;> rfl
    rw [this]; linarith
  have s4 : (st (0, Ξ) (hts b a o f g) 4).2 = rowOf hue Ξ 4 - 1 / 4 := by
    rw [r4, st_ne (by decide)]; show hts b a o f g 4 = _
    have : hts b a o f g 4 = g := by cases b <;> rfl
    rw [this]; linarith
  refine look_lead (d := (0, -(5 / 2))) (.inl rfl) (fun Q hQ => ?_) ?_
  · obtain ⟨s, hs⟩ := step_ex (by linarith) 2 hQ
    have := answers (f := 0) odd5 (st_team z) (st_cells (by linarith)) (st_leads (by linarith)) rfl (fun j hj => ?_) (by decide) s0 rfl
      (nearest (.inl rfl)) hQ hs
    · rw [this, r2, show Ξ - 5 / 2 - Ξ = -(5 / 2) by ring] at hs; exact hs
    · by_cases j0 : j = 0
      · subst j0; exact .inr ⟨s0, rfl, nearest (.inl rfl)⟩
      by_cases j4 : j = 4
      · subst j4; exact .inr ⟨s4, rfl, nearest (.inr rfl)⟩
      left
      have key := on_rows (b := b) (L := (0, Ξ)) (Ξ := Ξ) h1 h2 rfl rfl j hj
      rw [← key, st_ne hj, st_ne hj]
      show hts b a o f g j = hts b a o _ _ j
      cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj | exact absurd rfl j0 | exact absurd rfl j4
  · have := toward_down (q := q) (p := (0, Ξ)) (D := -(5 / 2)) (w := t - Ξ) (by norm_num) (by linarith) (by linarith) h0 (by linarith)
    rwa [show ((0, Ξ) : ℝ × ℝ).2 + (t - Ξ) = t by show Ξ + _ = _; ring] at this

/-- **The leader breaks sideways** on the middle column; it is stopped at the distance `t`. -/
theorem look_side {k : Fin 5 → ℝ} {h₀ : ℝ} (h0 : 0 ≤ q) (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2) (h4 : g = Ξ - 5 / 2)
    (hh : Ξ - 3 / 4 < h₀ ∧ h₀ < Ξ) (t0 : q ≤ t) (t1 : t ≤ 1 / 2) :
    LookBy q 2 (st (0, h₀) (hts b a o f g), st (0, h₀) k) (st (0, h₀) (hts b a o f g), st (side b * t, h₀) k) := by
  have z : |((0, h₀) : ℝ × ℝ).1| ≤ 1 / 2 := by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num
  have hσ : side b = 1 ∨ side b = -1 := by cases b; exacts [.inr rfl, .inl rfl]
  refine look_lead (σ := side b) hσ (fun Q hQ => breaks_side odd5 five (st_cells z) (st_leads z) twice two_far rfl hh (on_rows h1 h2 h3 h4) hQ)
    ⟨2 * t, by linarith, by linarith, ?_, .inr ?_⟩
  · unfold partWay; exact Prod.ext (by simp only; ring) (by simp)
  · have : side b * side b = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    unfold Six.Service.sqDist; simp only
    have e2 : (side b * t - 0) ^ 2 + (h₀ - h₀) ^ 2 = t ^ 2 := by linear_combination t ^ 2 * this
    rw [e2]; exact pow_le_pow_left₀ h0 t0 2

/-- **The wrong call**: the leader passes the signal point of rank `2`, and the robot of rank `1` obeys. -/
theorem look_wrong (h0 : 0 ≤ q) (hL : L = (side b * near, Ξ - deep)) (h1 : Ξ - 5 / 2 < a ∧ a ≤ Ξ) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2)
    (h4 : g = Ξ - 5 / 2) (h5 : a' = a) (t1 : Ξ - 5 / 2 ≤ t) (t2 : t ≤ a - q) :
    LookBy q (who b) (st L (hts b a o f g), st M (hts b a' o' f' g')) (st L (hts b a o f g), st M (hts b t o' f' g')) := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have hLa : |L.1| ≤ 1 / 2 := by rw [hL]; show |side b * near| ≤ _; rw [side_abs (by linarith)]; linarith
  have rw2 : row Ξ 2 = Ξ - 5 / 2 := by unfold row; push_cast; ring
  have xw : st L (hts b a o f g) (who b) = (side b, a) := by rw [st_ne (who_ne b), seat_who, hts_who]
  have on : ∀ j, j ≠ 2 → j ≠ who b → (st L (hts b a o f g) j).2 = rowOf hue Ξ j := fun j hj hw => by
    rw [← on_rows (b := b) (L := L) (Ξ := Ξ) (a := Ξ - 3 / 2) rfl h2 h3 h4 j hj, st_ne hj, st_ne hj]
    show hts b a o f g j = hts b _ o f g j
    cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj | exact absurd rfl hw
  refine look_drop (who b) (who_ne b) (by rw [hts_who, hts_who, h5]) (fun j hj h => ?_) (D := Ξ - 5 / 2 - a) (by linarith [h1.1])
    (by rw [hts_who, hts_who]; linarith) (by rw [hts_who, hts_who]; linarith) h0 fun Q hQ => ?_
  · cases b <;> fin_cases j <;> first | rfl | exact absurd rfl hj
  · have key := obeys_any (σ := 1) (Ξ := Ξ) (k := 2) odd5 five (st_cells hLa) (st_leads hLa) (who_ne b) ⟨by norm_num, by rw [card_hue]⟩
      (by rw [xw, sig_who, st_two, hL]; unfold near deep; push_cast; rfl) (by rw [xw, rw2]; exact h1)
      (fun j hj hw => .inl (on j hj hw)) ⟨who (!b), who_ne _, by cases b <;> decide, by rw [rk_hue]; cases b <;> decide⟩ hQ
    have e2 : row Ξ 2 - (st L (hts b a o f g) (who b)).2 = Ξ - 5 / 2 - a := by rw [xw, rw2]
    rwa [e2] at key

/-- **The leader goes home** from the signal point of the right rank: all followers are on their rows under `Ξ`. -/
theorem look_home {k : Fin 5 → ℝ} (hL : L = (side b * wide, Ξ - small)) (h1 : a = Ξ - 3 / 2) (h2 : o = Ξ - 3 / 2) (h3 : f = Ξ - 5 / 2)
    (h4 : g = Ξ - 5 / 2) : LookBy q 2 (st L (hts b a o f g), st L k) (st L (hts b a o f g), st (0, Ξ) k) := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have hLa : |L.1| < 1 / 3 := by rw [hL]; show |side b * wide| < _; rw [side_abs (by linarith)]; exact n3
  have hc : Cells (st L (hts b a o f g)) (Equiv.refl _) := st_cells (by linarith)
  have hl : Leads (st L (hts b a o f g)) 0 2 := st_leads (by linarith)
  have hT : Team (st L (hts b a o f g)) hue (Equiv.refl _) := st_team hLa
  have hN : Near (st L (hts b a o f g) 2).1 0 := by rw [st_two]; unfold Near; rw [sub_zero]; exact hLa
  have hr := on_rows (b := b) (L := L) h1 h2 h3 h4
  have rk1 : rk (palette hue) (hue (who b)) = 1 := by rw [rk_hue]; cases b <;> rfl
  have hx : st L (hts b a o f g) 2 = signalFor hue (st L (hts b a o f g)) 0 Ξ (who b) := by
    unfold signalFor
    rw [st_ne (who_ne b), seat_who, rk1, sig_who, st_two, hL]
    unfold wide small; push_cast; rw [one_mul]
  have hO := (SevenLossRun.serve_order odd5 hT hc hl hN (who_ne b) zero_le_one le_rfl (by rw [way_one]; exact hx) (fun j hj => .inr (hr j hj))
    (fun _ j hj _ => hr j hj) ⟨0, 1, by decide, by decide, by decide⟩).2
  refine look_lead (d := (0, Ξ - L.2)) (.inl rfl) (fun Q hQ => ?_) ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
  · obtain ⟨s, hs⟩ := step_ex (by linarith) 2 hQ
    have := goes_last (.inl rfl) odd5 hT hc hl hN (who_ne b) hx hr hO hQ hs
    rwa [this] at hs
  · unfold partWay; exact Prod.ext (by simp) (by simp)

end states

/-! ## One round -/

/-- **The state number `r` of a round** at the level `v`; `b` says which robot of rank `1` is called.  First the places, then the targets. -/
def ph (b : Bool) (v : ℝ) : ℕ → St
  | 0 => (st (0, v) (hts b (v - 3 / 2) (v - 3 / 2) (v - 5 / 2) (v - 5 / 2)), st (0, v) (hts b (v - 7 / 4) (v - 9 / 4) (v - 5 / 2) (v - 5 / 2)))
  | 1 => (st (0, v) (hts b (v - 3 / 2) (v - 3 / 2) (v - 5 / 2) (v - 5 / 2)), st (0, v) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 5 / 2)))
  | 2 => (st (0, v) (hts b (v - 3 / 2) (v - 3 / 2) (v - 5 / 2) (v - 5 / 2)), st (0, v) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 3 => (st (0, v) (hts b (v - 3 / 2) (v - 3 / 2) (v - 11 / 4) (v - 5 / 2)), st (0, v) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 4 => (st (0, v) (hts b (v - 3 / 2) (v - 3 / 2) (v - 11 / 4) (v - 11 / 4)), st (0, v) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 5 => (st (0, v) (hts b (v - 3 / 2) (v - 3 / 2) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 6 => (st (0, v - 1 / 4) (hts b (v - 3 / 2) (v - 3 / 2) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 7 => (st (0, v - 1 / 4) (hts b (v - 7 / 4) (v - 3 / 2) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 8 => (st (0, v - 1 / 4) (hts b (v - 7 / 4) (v - 7 / 4) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 11 / 4) (v - 11 / 4)))
  | 9 => (st (0, v - 1 / 4) (hts b (v - 7 / 4) (v - 7 / 4) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 11 / 4)))
  | 10 => (st (0, v - 1 / 4) (hts b (v - 7 / 4) (v - 7 / 4) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 11 => (st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 7 / 4) (v - 11 / 4) (v - 11 / 4)),
      st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 12 => (st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 7 / 4) (v - 11 / 4) (v - 11 / 4)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 13 => (st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 7 / 4) (v - 3 - small + deep) (v - 11 / 4)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 14 => (st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 7 / 4) (v - 3 - small + deep) (v - 3 - small + deep)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 15 => (st (0, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 2 - small + deep) (v - 3 - small + deep) (v - 3 - small + deep)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 16 => (st (side b * near, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 2 - small + deep) (v - 3 - small + deep) (v - 3 - small + deep)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 17 => (st (side b * near, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 2 - small + deep) (v - 3 - small + deep) (v - 3 - small + deep)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 18 => (st (side b * near, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 2 - small + deep) (v - 3) (v - 3 - small + deep)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 19 => (st (side b * near, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 2 - small + deep) (v - 3) (v - 3)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 20 => (st (side b * near, v - 1 / 2 - small) (hts b (v - 7 / 4) (v - 2) (v - 3) (v - 3)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 21 => (st (side b * near, v - 1 / 2 - small) (hts b (v - 2) (v - 2) (v - 3) (v - 3)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 22 => (st (side b * wide, v - 1 / 2 - small) (hts b (v - 2) (v - 2) (v - 3) (v - 3)),
      st (side b * wide, v - 1 / 2 - small) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | 23 => (st (side b * wide, v - 1 / 2 - small) (hts b (v - 2) (v - 2) (v - 3) (v - 3)),
      st (0, v - 1 / 2) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))
  | _ => (st (0, v - 1 / 2) (hts b (v - 2) (v - 2) (v - 3) (v - 3)), st (0, v - 1 / 2) (hts b (v - 11 / 4) (v - 9 / 4) (v - 3) (v - 3)))

section round

variable {q : ℝ} (b : Bool) (v : ℝ)

/-- **The end of a round is the start of the next one**, `1/2` lower, with the sides exchanged. -/
theorem ph_end : ph b v 24 = ph (!b) (v - 1 / 2) 0 := by
  show (st _ _, st _ _) = (st _ _, st _ _)
  rw [hts_swap, hts_swap]
  ring_nf

/-- Four of the looks of a round, by name: the two last signals, the answer of the leader, and the wrong call. -/
theorem ph_looks (h0 : 0 ≤ q) (hq : q ≤ 1 / 4) : LookBy q 0 (ph b v 0) (ph b v 1) ∧ LookBy q 4 (ph b v 1) (ph b v 2) ∧
    LookBy q 2 (ph b v 4) (ph b v 5) ∧ LookBy q (who b) (ph b v 16) (ph b v 17) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := numbers
  unfold SevenOddLoose.dip at n8 n9
  refine ⟨look_left (Ξ := v) h0 hq ?_ ?_ ?_ ?_ ?_ ?_, look_right (Ξ := v) h0 hq ?_ ?_ ?_ ?_ ?_ ?_,
    look_answer (Ξ := v) h0 ?_ ?_ ?_ ?_ ?_ ?_, look_wrong (Ξ := v - 1 / 2 - small + deep) h0 ?_ ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  first | linarith | exact Prod.ext rfl (by simp only; ring)

/-- **Every step of a round is a literal event.** -/
theorem ph_step (h0 : 0 ≤ q) (hq : q ≤ 1 / 4) {r : ℕ} (hr : r < 24) : Ev q (ph b v r) (ph b v (r + 1)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := numbers
  unfold SevenOddLoose.dip at n8 n9
  obtain ⟨l1, l2, l3, l4⟩ := ph_looks (q := q) b v h0 hq
  have way : ∀ c t w y : ℝ, 0 < w → (c * t, y) = partWay ((0 : ℝ), y) (c * w, y) (t / w) := fun c t w y hw => by
    unfold partWay; refine Prod.ext ?_ (by simp)
    simp only; field_simp; ring
  interval_cases r
  · exact .inr ⟨_, l1⟩
  · exact .inr ⟨_, l2⟩
  · exact drop_left (by linarith) (by linarith)
  · exact drop_right (by linarith) (by linarith)
  · exact .inr ⟨_, l3⟩
  · have hD : 0 < 1 / 2 + small := by linarith
    refine lead_moves ((1 / 4) / (1 / 2 + small)) (by positivity) ((div_le_one hD).2 (by linarith)) ?_
    unfold partWay; refine Prod.ext (by simp) ?_
    simp only; field_simp; ring
  · exact drop_who (by linarith) (by linarith)
  · exact drop_other (by linarith) (by linarith)
  · exact .inr ⟨_, look_left (Ξ := v - 1 / 4) h0 hq (by ring) (by ring) (by ring) (by ring) rfl (by ring)⟩
  · exact .inr ⟨_, look_right (Ξ := v - 1 / 4) h0 hq (by ring) (by ring) (by ring) (by ring) rfl (by ring)⟩
  · exact lead_moves 1 zero_le_one le_rfl (by unfold partWay; exact Prod.ext (by simp) (by simp))
  · exact .inr ⟨_, look_side (Ξ := v - 1 / 4) h0 (by ring) (by ring) (by ring) (by ring) ⟨by linarith, by linarith⟩ (by linarith) (by linarith)⟩
  · exact drop_left (by linarith) (by linarith)
  · exact drop_right (by linarith) (by linarith)
  · exact drop_other (by linarith) (by linarith)
  · have hw : 0 < wide := by linarith
    exact lead_moves (near / wide) (div_nonneg (by linarith) hw.le) ((div_le_one hw).2 (by linarith)) (way _ _ _ _ hw)
  · exact .inr ⟨_, l4⟩
  · exact drop_left (by linarith) (by linarith)
  · exact drop_right (by linarith) (by linarith)
  · exact drop_other (by linarith) (by linarith)
  · exact drop_who (by linarith) (by linarith)
  · exact lead_moves 1 zero_le_one le_rfl (by unfold partWay; exact Prod.ext (by simp) (by simp))
  · exact .inr ⟨_, look_home (Ξ := v - 1 / 2) rfl (by ring) (by ring) (by ring) (by ring)⟩
  · exact lead_moves 1 zero_le_one le_rfl (by unfold partWay; exact Prod.ext (by simp) (by simp))

/-- In a round the leader is nearer than `2/5` to the middle column and not above the level, and the robot of rank `1` that is not called
has not reached its target. -/
theorem ph_facts {r : ℕ} (hr : r < 24) : |((ph b v r).1 2).1| < 2 / 5 ∧ ((ph b v r).1 2).2 ≤ v ∧
    (ph b v r).2 (who (!b)) ≠ (ph b v r).1 (who (!b)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := numbers
  unfold SevenOddLoose.dip at n8 n9
  have a0 : |(0 : ℝ)| < 2 / 5 := by rw [abs_zero]; norm_num
  have a1 : |side b * near| < 2 / 5 := by rw [side_abs (by linarith)]; linarith
  have a2 : |side b * wide| < 2 / 5 := by rw [side_abs (by linarith)]; linarith
  have key : ∀ (L M : ℝ × ℝ) (a o f g a' o' f' g' : ℝ), o' < o →
      st M (hts b a' o' f' g') (who (!b)) ≠ st L (hts b a o f g) (who (!b)) := fun L M a o f g a' o' f' g' h e' => by
    rw [← hts_swap b a o, ← hts_swap b a' o', st_ne (who_ne _), st_ne (who_ne _), hts_who, hts_who] at e'
    exact h.ne (congrArg Prod.snd e')
  interval_cases r <;>
  exact ⟨by first | exact a0 | exact a1 | exact a2, by first | exact le_rfl | (show v - 1 / 4 ≤ v; linarith) | (show v - 1 / 2 - small ≤ v; linarith),
    key _ _ _ _ _ _ _ _ _ _ (by linarith)⟩

end round

/-! ## The endless descent -/

/-- The run: round after round, each `1/2` lower than the one before. -/
def desc (v : ℝ) (t : ℕ) : St := ph (t / 24).bodd (v - ((t / 24 : ℕ) : ℝ) / 2) (t % 24)

theorem desc_at (v : ℝ) (k : ℕ) {r : ℕ} (hr : r < 24) : desc v (24 * k + r) = ph k.bodd (v - (k : ℝ) / 2) r := by
  unfold desc
  rw [show (24 * k + r) / 24 = k by omega, show (24 * k + r) % 24 = r by omega]

theorem desc_succ (v : ℝ) (k : ℕ) {r : ℕ} (hr : r < 24) : desc v (24 * k + r + 1) = ph k.bodd (v - (k : ℝ) / 2) (r + 1) := by
  rcases Nat.lt_or_ge (r + 1) 24 with h | h
  · exact desc_at v k h
  · obtain rfl : r = 23 := by omega
    have := desc_at v (k + 1) (r := 0) (by norm_num)
    rw [show 24 * k + 23 + 1 = 24 * (k + 1) + 0 by ring, this, ph_end, Nat.bodd_succ]
    congr 1; push_cast; ring

/-- **With two pending followers the level falls for ever**, `n = 5`, two colours, leader of the last rank.  At the start the leader rests at home on
`(0, v)`, every follower is on its row under `v`, the two of the last rank rest, and the two of rank `1` have old targets `1/4` and `3/4` below their rows.
From there the literal rules, with early stops after `1/4` or more, allow an endless sequence of events in which

* every step is an event, and no state is a complete break;
* no state is at rest;
* every robot looks again and again;
* after `k` rounds of `24` events the state is that of the start, `k/2` lower, with the sides exchanged if `k` is odd;
* the leader is at most at `v - k/2` in the round `k` and later. -/
theorem endless {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1 / 4) (v : ℝ) : ∃ p : ℕ → St, p 0 = ph false v 0 ∧
    (∀ t, Unbroken hue q (p t) (p (t + 1))) ∧ (∀ t, ∃ j, (p t).2 j ≠ (p t).1 j) ∧ (∀ i N, ∃ t, N ≤ t ∧ LookBy q i (p t) (p (t + 1))) ∧
    (∀ k : ℕ, p (24 * k) = ph k.bodd (v - (k : ℝ) / 2) 0) ∧ ∀ k t : ℕ, 24 * k ≤ t → ((p t).1 2).2 ≤ v - (k : ℝ) / 2 := by
  have split : ∀ t : ℕ, ∃ k r, r < 24 ∧ t = 24 * k + r := fun t => ⟨t / 24, t % 24, Nat.mod_lt _ (by norm_num), by omega⟩
  have lead : ∀ t, |((desc v t).1 2).1| < 2 / 5 := fun t => by
    obtain ⟨k, r, hr, rfl⟩ := split t
    rw [desc_at v k hr]; exact (ph_facts _ _ hr).1
  have at0 : ∀ k : ℕ, desc v (24 * k) = ph k.bodd (v - (k : ℝ) / 2) 0 := fun k => desc_at v k (r := 0) (by norm_num)
  refine ⟨desc v, ?_, fun t => ⟨?_, no_wait odd5 (lead t), no_wait odd5 (lead (t + 1))⟩, fun t => ?_, fun i N => ?_, at0, fun k t hk => ?_⟩
  · have := at0 0
    rw [Nat.cast_zero, zero_div, sub_zero] at this
    exact this
  · obtain ⟨k, r, hr, rfl⟩ := split t
    rw [desc_at v k hr, desc_succ v k hr]
    exact (ph_step _ _ h0 hq hr).evt
  · obtain ⟨k, r, hr, rfl⟩ := split t
    rw [desc_at v k hr]; exact ⟨_, (ph_facts _ _ hr).2.2⟩
  · have look : ∀ (k r : ℕ), r < 24 → LookBy q i (ph k.bodd (v - (k : ℝ) / 2) r) (ph k.bodd (v - (k : ℝ) / 2) (r + 1)) → N ≤ k →
        ∃ t, N ≤ t ∧ LookBy q i (desc v t) (desc v (t + 1)) := fun k r hr h hk =>
      ⟨24 * k + r, by omega, by rw [desc_at v k hr, desc_succ v k hr]; exact h⟩
    have L := fun k : ℕ => ph_looks (q := q) k.bodd (v - (k : ℝ) / 2) h0 hq
    have b0 : (2 * N).bodd = false := by simp
    have b1 : (2 * N + 1).bodd = true := by simp
    fin_cases i
    · exact look N 0 (by norm_num) (L N).1 le_rfl
    · have := (L (2 * N)).2.2.2
      exact look (2 * N) 16 (by norm_num) (by rw [b0] at this ⊢; exact this) (by omega)
    · exact look N 4 (by norm_num) (L N).2.2.1 le_rfl
    · have := (L (2 * N + 1)).2.2.2
      exact look (2 * N + 1) 16 (by norm_num) (by rw [b1] at this ⊢; exact this) (by omega)
    · exact look N 1 (by norm_num) (L N).2.1 le_rfl
  · obtain ⟨k', r, hr, rfl⟩ := split t
    rw [desc_at v k' hr]
    have h1 := (ph_facts k'.bodd (v - (k' : ℝ) / 2) hr).2.1
    have h2 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
    linarith

end SevenOddLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
