module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareJoin

@[expose] public section

/-!
# Even teams, `n ≥ 8`: a last step of a leader with two or more old targets of followers

Hub task 7825, after 7820 (`SevenLastBareJoin.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: `StepLeft` becomes smaller, it is not closed.**

`SevenLastBareJoin.StepLeft` is a state at the first last step `t` after a rest: two or more followers have old targets, no follower is called, and

* **(W)** one leader is strictly inside while the other one makes the last step (`SevenLastJoined.Within`), or
* **(L)** a leader makes the last step, and both leaders are on their base columns with their targets (`SevenLastJoined.LeadStep`).

## Results

1. **Followers of one colour that no leader has** (`Mono`), any number of old targets: the start is over in time in both kinds (`within_ends`, `lead_ends`).
2. **Kind (W) with two colours is closed**: with two colours the followers in (W) have one colour (`SevenLastBareJoin.within_two`).  With more colours (W) is left only if the followers have two colours or more.
3. **Kind (L), any palette** (`over_or_leadLeft`): the start is over in time, or `LeadLeft` holds.  With two colours the colours of both leaders then occur among the followers (`StepSmall.two_colours`).
4. **The reductions with the smaller residual**: `over_or_bareSmall`, `start_or_bareSmall` (two colours) and `over_or_huesSmall`, `start_or_huesSmall` (any palette).  `BareSmall` is part of `BareLeft`, `HuesSmall` of `HuesLeft`.

## Why

* **One leader is blind.**  Let all followers have the colour `a`, and no leader.  Then no leader sees a service, and in a final view at most one follower is off its row, the closest one to the base of the leader that looks (`mono_off`).
  Let `k` rest at the height `y` and not be the closest one of its half (`Second`), and let `f` have another height.  Then the leader in whose half `f` is not has no good view (`mono_blind`), wherever the leaders are.
* **This lasts** (`Lasts.next`).  With both leaders on their base columns or outside, a follower is called only if it takes a wrong colour for its own; then all others are on one height, and it is `3/4` or more from it (`mono_call`).  So `k` is not
  called while some `j` is within `1/4` of `y`, and `f` does not come back to `y`.  While `l'` is strictly inside, on quiet points under `X`, nobody is called at all: the gate fixes the level `X` by `k` (`mono_inside`).
* A leader that is blind for good ends the start (`dark_ends`, after `SevenLastAloneAfter.dark_over`).
* **`k` and `j` exist** (`half_two`): in each half some follower beside the nearest one rests, or it has a target that is not lower over its row than the nearest one is.  This is `SevenLastManyStates.wrong_one`, proved again for a leader whose
  target may be outside (`wrong_any`), because `Within` does not restrict the target of `l'`.
* **(L) with other colours**: all followers are within `1/4` of their rows.  If all places and targets are allowed, `SevenHaltSix.over_of_fit` ends the start; if a target is forbidden, `SevenLastTwoOld.over_of_forbidden` does, when its
  followers `k` and `j` exist and its condition on colours or on `3/4` holds.  What these two do not cover is `LeadLeft`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn` (*Duo*, a frame at the start, and the start is not over up to `T`).  *Bounds* are `hF : IsFrame`
(a frame at the start; part of *Open*), `hH : Low` (at the start no leader is more than `H` over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, `κ` the number of colours.  *Rested* is `K : LooseOrder` and
`still` (all rest) at `s₀`, `st : s₀ ≤ t`, and `first` (no last step from `s₀` on before `t`).  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `mono_final`, `mono_off`, `mono_blind`, `mono_call`, `mono_inside`, `reach_le` | one configuration: `Team`, followers of one colour (`hone`), and as stated: no leader of this colour (`habs`), `n` even, `8 ≤ n`, places and views | PROVED |
| `Lasts.next`, `Off.next`, `Lasts.low_next`, `Lasts.foll_look`, `Lasts.inside_look`, `rim_look` | `Plain` (*Open*, `8 ≤ n`, one colour of followers that no leader has, `k`, `j`, `f`), `hy` (`y` is the row of `a` under `X`), `Lasts` at `t`, `t ≤ T`; `rim_look` only *Open*, `8 ≤ n`, `hone`, one look | PROVED |
| `dark_ends` | *Open*, Bounds, `hk` (`k` is a follower), `Dark` (no homecoming, no good view of `l'`, a follower `k` at rest, a lower bound) from `s` to `T`, `top` (height of `l'`), Epochs: `darkEpochs` | PROVED |
| `Lasts.ends` | `Plain`, `hy`, `Lasts` at `t`, Bounds, Epochs: `1 + darkEpochs` | PROVED |
| `wrong_any` | `Flow` (a half of the run in numbers), `three` (three followers in the half), `nn` (the leader is not outside) | PROVED |
| `places_in`, `half_two` | *Open*, `hH`, `hN`, Rested (`places_in` without `still`), Epochs: `outEpochs`; `half_two` also `8 ≤ n` | PROVED |
| **`within_ends`** (W) | *Open*, `8 ≤ n`, Bounds, Rested, `h : Within`, `hone` (followers of one colour), `hf`, `old` (one old target), Epochs: `monoEpochs` | PROVED, the run cannot stay open |
| **`lead_ends`** (L) | *Open*, `8 ≤ n`, Bounds, Rested, `home`, `hI` (`l'` sees a final phase), `hone`, `absent` (no leader has this colour), `two` (two old targets), Epochs: `monoEpochs` | PROVED, the run cannot stay open |
| **`over_or_leadLeft`** (L) | *Duo*, `8 ≤ n`, Bounds, `S : Stop`, `two`, `home`, `St : LeadStep`, Epochs: `stepEpochs` | PROVED, over time; `LeadLeft` is OPEN |
| **`over_or_stepSmall`** | *Duo*, `8 ≤ n`, Bounds, `S : Stop`, `h : StepLeft`, Epochs: `stepEpochs` | PROVED, over time; `StepSmall` is OPEN |
| **`StepSmall.two_colours`** | `StepSmall`, *Duo*, `8 ≤ n`, `card` (two colours) | PROVED |
| **`over_or_bareSmall`**, **`start_or_bareSmall`** | *Duo*, `8 ≤ n`, Bounds, `card`; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); Epochs: `bareEpochs + stepEpochs` | PROVED, over time; `BareSmall` is OPEN |
| **`over_or_huesSmall`**, **`start_or_huesSmall`** | the same without `card` | PROVED, over time; `HuesSmall` is OPEN |
| `StepSmall.left`, `BareSmall.left`, `HuesSmall.left` | the smaller residual | PROVED |
| `Second`, `Plain`, `Lasts`, `Off`, `Mono`, `LeadLeft`, `StepSmall`, `BareSmall`, `HuesSmall`, `monoEpochs`, `stepEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`LeadLeft`**, kind (L) when the followers have two or more colours, or a leader has their colour.  Its three cases: (1) all targets are allowed, the colours of both leaders occur among the followers, and the *place* of a follower is not
  allowed; (2) a target is forbidden, and there are no two followers `k`, `j` outside `offRows` with `k` at rest on its row and not `First`; (3) a target is forbidden, one is `3/4` or more below its row, and all followers outside `offRows`
  have one colour.  With two colours the colours of both leaders occur among the followers in all three.
* **Kind (W) with three or more colours when the followers have two or more colours.**
* Whether these states, or `StepLeft` itself, occur at a first last step after a rest.  No run that reaches one of them, and none that is never over, is given here.
* `OutFar` and `InLess` (in `HomeSmall`), and `HueLeft` and `EightLeft` (in `CrowdLeft`), as `SevenLastBareJoin.lean` leaves them.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastStepLeft

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenOver (HomeX WaitX part_fst part_snd)
open SevenReturns (offs_mix)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of ne_of)
open SevenHaltSix (Rim base_of_offs)
open SevenLastMono (team_in home_in out_stay)
open SevenLastHomeWide (Mem)
open SevenLastFalls (Views look_read gap_eq)
open SevenSeenService (halfOf mem_half far)

/-! ## Views when all followers have one colour that no leader has -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β γ ρ X : ℝ} {p q l k j i f : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- With one colour of followers a good view of a leader is one of the final phase. -/
theorem mono_final (h : Team x col e) (hone : ∀ f, Foll n (x f).1 → col f = a) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a' ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a') X := by
  obtain ⟨a', ha, -, X, hX | hX⟩ := hS
  swap
  · exact ⟨a', ha, X, hX⟩
  exfalso
  obtain ⟨⟨q, hq, q', hq', hf, hf', hne⟩, -⟩ := hX
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hq'
  refine hne ?_
  show (if i = p then a' else col i) = if i' = p then a' else col i'
  rw [ite_eq_right (ne_of h hf hp), ite_eq_right (ne_of h hf' hp), hone i hf, hone i' hf']

/-- In a final view a follower off its row is the closest one of all to the base of the leader that looks. -/
theorem mono_off (h : Team x col e) (hone : ∀ f, Foll n (x f).1 → col f = a) (habs : ∀ β p, Leads x β p → col p ≠ a) (hp : Leads x β p) {a' : Fin m}
    (hI : InFinal n (palette col) (seenBy col x p a') X) (hf : Foll n (x f).1) (h0 : gap col x X f ≠ 0) : ∀ g, Foll n (x g).1 → |(x f).1 - β| ≤ |(x g).1 - β| := by
  obtain ⟨β', q, hq, hc, h4, -⟩ := final_off hI (inner_of h hf) (ne_of h hf hp) (SevenHaltSix.lev_ne h0)
  by_cases hqp : q = p
  · subst hqp
    obtain rfl : β' = β := wide_unique h.n5 hq.1 hp.1 hq.2 hp.2
    exact fun g hg => h4 g (ne_of h hg hp) (inner_of h hg) ((hone g hg).trans (hone f hf).symm)
  · rw [ite_eq_right hqp, hone f hf] at hc
    exact absurd hc (habs β' q hq)

/-- `k` is a follower that is not the closest one of its half: another one is closer to its base, and to each base some follower is closer. -/
def Second (n : ℕ) (x : Fin n → ℝ × ℝ) (k : Fin n) : Prop := Foll n (x k).1 ∧ ∀ β, Base n β → ∃ g, Foll n (x g).1 ∧ |(x g).1 - β| < |(x k).1 - β|

/-- **One leader is blind**: `k` is `Second`, `f` has another height, and `f` is in the half of the other base `γ`. -/
theorem mono_blind (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hone : ∀ f, Foll n (x f).1 → col f = a) (habs : ∀ β p, Leads x β p → col p ≠ a) (hk : Second n x k)
    (hf : Foll n (x f).1) (hb : Base n γ) (hO : Own γ (x f).1) (ne : γ ≠ β) (off : (x f).2 ≠ (x k).2) (hp : Leads x β p) : ¬ Snd col x p := fun hS => by
  obtain ⟨a', -, X, hI⟩ := mono_final h hone hp hS
  have k0 : gap col x X k = 0 := by
    by_contra h0
    obtain ⟨g, hg, hlt⟩ := hk.2 β hp.1
    exact absurd (mono_off h hone habs hp hI hk.1 h0 g hg) (not_le.2 hlt)
  have f0 : gap col x X f ≠ 0 := fun h0 => off (by
    unfold gap rowOf at k0 h0
    rw [hone k hk.1] at k0; rw [hone f hf] at h0; linarith)
  obtain ⟨g, hg, -, -⟩ := SevenLastCross.half_other h ho n8 hp.1 f f
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  exact SevenLastHomeInside.closer h ho hb hp.1 ne ⟨inner_of h hf, hO⟩ ⟨inner_of h g1, g2⟩ (mono_off h hone habs hp hI hf f0 g g1)

/-- **One look of a follower while the leaders are on their base columns.**  `j` is less than `1/4` from the height of `k`.  A follower stays, or it is not `k`, it is `3/4` or more from this height, and it
goes to a place within `1/4` of the row `R` that it is near to. -/
theorem mono_call (h : Team x col e) (ho : ¬ Odd n) (hone : ∀ f, Foll n (x f).1 → col f = a) (habs : ∀ β p, Leads x β p → col p ≠ a) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hk : Foll n (x k).1) (hj : Foll n (x j).1) (jk : j ≠ k) (near : |(x j).2 - (x k).2| ≤ 1 / 4) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z.2 = (x i).2 ∨ (i ≠ k ∧ ∃ R, (x k).2 + 1 - (palette col).card ≤ R ∧ 1 ≤ |R - (x k).2| ∧ |(x i).2 - R| ≤ 1 / 4 ∧ |z.2 - R| ≤ 1 / 4) := by
  rcases look_read h ho hi hT home with e1 | ⟨d, X, V, β, s, b0, b1, hz, hs, hs'⟩
  · exact .inl (by rw [e1])
  have oth : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = row X (rk (palette col) a) := fun f hfi hf => by
    have : gap col x X f = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -⟩ := (V.others f hfi hf).2 h0
      exact habs β p hp (hc.trans (hone f hf))
    unfold gap rowOf at this
    rw [hone f hf] at this; linarith
  by_cases hd : d = a
  · subst hd
    have e1 : (x i).2 - row X (rk (palette col) d) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h0
      exact habs β p hp hc
    have e2 : s = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -⟩ := hs' h0
      exact habs β p hp hc
    left; rw [hz, e2]; linear_combination (-β) * e1
  have ra : a ∈ palette col := by rw [← hone k hk]; exact mem_palette col k
  have r1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ra
  have r2 : (rk (palette col) d : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  have apart : 1 ≤ |(rk (palette col) a : ℝ) - rk (palette col) d| := by
    rcases Nat.lt_trichotomy (rk (palette col) d) (rk (palette col) a) with hlt | h | hlt
    · have : (rk (palette col) d : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
      exact le_abs.2 (.inl (by linarith))
    · exact absurd (rk_eq_of_mem V.mem ra h) hd
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) d := by exact_mod_cast hlt
      exact le_abs.2 (.inr (by linarith))
  have own := V.own.1
  have eR : row X (rk (palette col) d) - row X (rk (palette col) a) = rk (palette col) a - rk (palette col) d := by unfold row; ring
  by_cases hik : i = k
  · subst hik
    exfalso
    have e1 := oth j jk hj
    rw [← eR] at apart
    rw [e1] at near
    obtain ⟨u1, u2⟩ := abs_le.1 near
    obtain ⟨u3, u4⟩ := abs_le.1 own
    rcases le_abs.1 apart with h | h <;> linarith
  have e1 := oth k (Ne.symm hik) hk
  refine .inr ⟨hik, row X (rk (palette col) d), by linarith, by rw [e1, eR]; exact apart, own, ?_⟩
  obtain ⟨u1, u2⟩ := abs_le.1 own
  obtain ⟨u3, u4⟩ := abs_le.1 hs
  rw [hz]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A leader that is in `Reach` in a view `Shown` is not above the level. -/
theorem reach_le (h : Team x col e) (ho : ¬ Odd n) {c : Fin n → Fin m} (hc : ∀ j, c j ∈ palette col) {v : ℝ} {q : ℝ × ℝ} (hb : Base n β)
    (R : Reach n (palette col) (SevenLastBadInside.Shown x c v) β X q) : q.2 ≤ X := by
  rcases R with rfl | ⟨q', hq', hF, hO, ⟨s, s0, s1, -, h2⟩, -⟩
  · exact le_rfl
  obtain ⟨j, rfl⟩ := SevenLastBadInside.Shown.ex hq'
  have h3 := (SevenRowGroups.sig_point (κ := (palette col).card) (Ξ := X) h.n5 ho hb (h.onCol (j := j) hF) hO hF (rk_pos (hc j)) (rk_le _ _)).2.1
  have h4 : (sigOf n (palette col) β X (((x j).1, (x j).2 - v), c j)).2 < X := h3
  nlinarith

/-- **Nobody is called while the leader `q` passes**: it is strictly inside at a quiet point under `X`, not lower than `X - 1/3`; the other leader is on its base column or outside, `k` of its half is on its
row under `X`, and no follower is higher than `k`.  There may be any number of followers under way. -/
theorem mono_inside (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hone : ∀ f, Foll n (x f).1 → col f = a) (hW : ¬ ∃ H, WaitX x H) (hq : Leads x b' q)
    (hin : offs b' (x q).1 < 0) (high : X - 1 / 3 ≤ (x q).2) (quiet : SevenRowGroups.Quiet e col b' X (x q)) (hl : Leads x b l) (hl0 : 0 ≤ offs b (x l).1) (ne : b ≠ b') (hk : Foll n (x k).1)
    (kb : Own b (x k).1) (ky : gap col x X k = 0) (le : ∀ i, Foll n (x i).1 → (x i).2 ≤ (x k).2) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z.2 = (x i).2 := by
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, _, hH, _⟩ => absurd (hH b' q hq).1.1 (not_le.2 hin)
  rcases SevenSeenService.foll_look h hW hH hi hT with rfl | home | ⟨β, p, hp, hio, Y, r, k1, k2, hs, hg, -, z1, z2⟩
  · rfl
  · rw [home b' q hq, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact absurd hin (lt_irrefl _)
  obtain ⟨s1, s2, -, -⟩ := SevenRowGroups.sig_point (κ := (palette col).card) (Ξ := Y) h.n5 ho hp.1 (h.onCol hi) hio hi k1 k2
  rw [← hs] at s1 s2
  have hpq : p = q ∧ β = b' := by
    by_cases hβ : β = b'
    · subst hβ; exact ⟨h.lead_one hp hq, rfl⟩
    · have : β = b := by
        by_contra hβ'
        rcases (base_even ho).1 hp.1 with a1 | a1 <;> rcases (base_even ho).1 hl.1 with a2 | a2 <;> rcases (base_even ho).1 hq.1 with a3 | a3 <;> first
          | exact hβ' (a1.trans a2.symm)
          | exact hβ (a1.trans a3.symm)
          | exact ne (a2.trans a3.symm)
      subst this
      rw [h.lead_one hp hl] at s1
      exact absurd hl0 (not_le.2 s1)
  obtain ⟨rfl, rfl⟩ := hpq
  have ki : k ≠ i := fun h' => ne (own_unique hl.1 hp.1 (h.onCol hk) kb (h' ▸ hio))
  have hy : (x k).2 = rowOf col X k := sub_eq_zero.1 ky
  have hu := SevenLastInsideOld.row_under X col k
  have rows : ∀ f, Foll n (x f).1 → ∀ Z, rowOf col Z f = rowOf col Z k := fun f hf Z => by unfold rowOf; rw [hone f hf, hone k hk]
  rcases SevenLastBadInside.gate h hW hH hi hT with rfl | ⟨c, hc1, hc2, X', gt⟩
  · rfl
  -- by the gate all other followers are on this row
  have oth : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = (x k).2 := by
    rcases gt with hX | hX
    · have eX : X' + (x i).2 = X := by
        rcases SevenLastBadInside.svc_foll (hc2 k ki hk) hk hX with h1 | h1 | ⟨β, p', hp', ho', h1, -, -⟩
        · have h2 := reach_le h ho hc1 hq.1 (hX.2.2 β hq.1 _ (SevenLastBadInside.Shown.mem p) hq.2)
          simp only at h2
          linarith
        · have e1 : rowOf col (X' + (x i).2) k - rowOf col X k = X' + (x i).2 - X := by unfold rowOf row; ring
          linarith
        · exfalso
          obtain rfl : β = b := own_unique hp'.1 hl.1 (h.onCol hk) ho' kb
          obtain rfl := h.lead_one hp' hl
          have := (SevenRowGroups.sig_point (κ := (palette col).card) (Ξ := X' + (x i).2) h.n5 ho hl.1 (h.onCol hk) kb hk (rk_pos (mem_palette col k)) (rk_le _ _)).1
          rw [h1] at hl0
          exact absurd hl0 (not_le.2 this)
      intro f hfi hf
      have h0 := le f hf
      have h1 := rows f hf X
      rcases SevenLastBadInside.svc_foll (hc2 f hfi hf) hf hX with h2 | h2 | ⟨-, -, -, -, -, h2, -⟩ <;> rw [eX] at h2 <;> linarith
    · have right : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 - (x i).2 = rowOf col X' f := fun f hfi hf => by
        rcases hX.2 β hq.1 _ (SevenLastBadInside.Shown.mem p) hq.2 with h1 | h1 | h1 | ⟨h2, -⟩
        · exact absurd h1.2.1 (fun h2 => by have h2 : (x p).1 = β := h2; rw [h2, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact lt_irrefl _ hin)
        · exact absurd (congrArg Prod.fst h1) (fun h2 => by have h2 : (x p).1 = β := h2; rw [h2, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact lt_irrefl _ hin)
        · exact absurd h1.1 (fun h2 => by have h2 : (x p).1 = β := h2; rw [h2, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact lt_irrefl _ hin)
        · have h3 : (x f).2 - (x i).2 = row X' (rk (palette col) (c f)) := h2 _ (SevenLastBadInside.Shown.mem f) hf
          rw [h3, hc2 f hfi hf]; rfl
      intro f hfi hf
      have h1 := right f hfi hf
      have h2 := right k ki hk
      rw [rows f hf X'] at h1
      linarith
  have hj := (SevenRowGroups.fol_iff h.n5 hc).2 (inner_of h hi)
  have ec := SevenRowGroups.at_col h.n5 hc hj
  obtain ⟨g, hg', gi, -⟩ := SevenLastCross.half_other h ho n8 hq.1 i i
  obtain ⟨g1, g2⟩ := mem_half.1 hg'
  have g0 := oth g gi g1
  have eY : Y = X := by
    rcases hg g g1 g2 gi with h1 | h1
    · linarith
    · rw [rows g g1 Y] at h1
      have e1 : rowOf col Y k - rowOf col X k = Y - X := by unfold rowOf row; ring
      linarith
  subst eY
  rw [hs, ec] at quiet
  rw [ec] at hio
  have ek := quiet.right h.n5 ho hq.1 hj hio k1 k2
  subst ek
  have z1 : rowOf col Y i ≤ z.2 := z1
  rw [rows i hi Y] at z1
  linarith [le i hi]

end view

/-! ## The run -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X y L : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f i j k : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ}

/-- What does not change: an open run, `n ≥ 8`; all followers have the colour `a` and no leader has it; `k` is a follower of the half of `b`, `Second`, and `j` is another follower. -/
structure Plain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k j f : Fin w.1.n) (a : Fin w.1.m) (T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  eight : 8 ≤ w.1.n
  one : ∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a
  absent : w.1.col l ≠ a ∧ w.1.col l' ≠ a
  second : ∀ t, Team (plc r α c t) w.1.col e → Second w.1.n (plc r α c t) k
  ik : Inner w.1.n (plc r α c 0 k).1
  ij : Inner w.1.n (plc r α c 0 j).1
  if' : Inner w.1.n (plc r α c 0 f).1
  jk : j ≠ k
  own : ∀ t, Own b (plc r α c t k).1

/-- **The state that lasts**: `k` rests at the height `y`, `j` is at most `1/4` from it with its target, the target of `f` has another height; `l` is on its base column or outside, place and target; and so is `l'`,
or `l'` is strictly inside, its way meets only quiet points under `X` and is not lower than `X - 1/3`, and then no follower is higher than `y`, place and target. -/
structure Lasts (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k j f : Fin w.1.n) (X y : ℝ) (t : ℕ) : Prop where
  rest : (plc r α c t k).2 = y ∧ (tgt r α c t k).2 = y
  near : |(plc r α c t j).2 - y| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - y| ≤ 1 / 4
  aim : (tgt r α c t f).2 ≠ y
  out : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  way : (0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∨
    (offs b' (plc r α c t l').1 < 0 ∧ SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧
      ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ y ∧ (tgt r α c t i).2 ≤ y)

theorem Plain.ones (P : Plain r α c e b b' l l' k j f a T) (tm : Team (plc r α c t) w.1.col e) : ∀ i, Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i hi =>
  P.one i (P.opn.duo.inner 0 (inner_of tm hi))

theorem Plain.none (P : Plain r α c e b b' l l' k j f a T) : ∀ β p, Leads (plc r α c t) β p → w.1.col p ≠ a := fun β p hp => by
  rcases P.opn.duo.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [P.absent.1, P.absent.2]

/-- A leader on its base column or outside gets a target there. -/
theorem rim_look (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hone : ∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a) (ht : t ≤ T) (h0 : 0 ≤ offs b' (plc r α c t l').1)
    (hl : r.Looks t l') : 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  have hT := (D.look hl).2.2
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, -, h1, -⟩ := SevenGoodForever.turn_home (b := b') D.n5 hT hH
    obtain ⟨β, b0, b1, hz⟩ := h1 (D.lead' t)
    rw [hz, part_fst, offs_mix D.b0', offs_base D.b0']
    nlinarith
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have hins := SevenLooseHalt.inside_of D hS
    have z1 := le_antisymm (hins b' l' (D.lead' t)) h0
    have h0 := base_of_offs D.b0' z1
    have tm := team_le D hins
    obtain ⟨a', ha, Y, hI⟩ := mono_final tm (fun i hi => hone i (D.inner 0 (inner_of tm hi))) (D.lead' t) hS
    have hout : ∀ β q, Leads (plc r α c t) β q → ¬ Outside β (plc r α c t q).1 := fun β q hq => SevenHaltSix.not_outside (ne_zero D.n5 D.even hq.1) (hins β q hq)
    obtain ⟨zt, β, -, -, e3, -, h1⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT hH (O.no_wait ht) hout ha hI (SevenLooseInner.row_ex tm (D.cells t) (by omega) D.even (D.lead' t) hI)
    have h2 : zt.1 = b' := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1]
    rw [e3, part_fst, h2, h0, sub_self, mul_zero, add_zero, offs_base D.b0']
  · exact (le_min (by norm_num) h0).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- A way to a point of a calm way is calm. -/
theorem calm_part {n m : ℕ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b X β : ℝ} {p z : ℝ × ℝ} (h : SevenRowGroups.Calm e col b X p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    SevenRowGroups.Calm e col b X p (partWay p z β) := fun γ g0 g1 => by
  have : partWay p (partWay p z β) γ = partWay p z (γ * β) := Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
  rw [this]
  exact h _ (mul_nonneg g0 b0) (by nlinarith)

/-- **One look of `l'` while it is strictly inside**: it goes towards `(b', X)`, or level and outwards. -/
theorem Lasts.inside_look (P : Plain r α c e b b' l l' k j f a T) (hy : y = row X (rk (palette w.1.col) a)) (S : Lasts r α c e b b' l l' k j f X y t) (ht : t ≤ T)
    (hin : offs b' (plc r α c t l').1 < 0) (quiet : SevenRowGroups.Quiet e w.1.col b' X (plc r α c t l')) (high : X - 1 / 3 ≤ (plc r α c t l').2)
    (hl : r.Looks t l') : SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c (t + 1) l') ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2 := by
  have O := P.opn
  have D := O.duo
  have hT := (D.look hl).2.2
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by rw [← P.one k P.ik]; exact_mod_cast rk_pos (mem_palette w.1.col k)
  have yX : y ≤ X - 3 / 2 := by rw [hy]; unfold row; linarith
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, _, hH, _⟩ => absurd (hH b' l' (D.lead' t)).1.1 (not_le.2 hin)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have hins := SevenLooseHalt.inside_of D hS
    have tm := team_le D hins
    obtain ⟨a', ha, Y, hI⟩ := mono_final tm (P.ones tm) (D.lead' t) hS
    obtain ⟨rows, -, disc, low⟩ := SevenLastInsideOld.ray_of_final tm (D.cells t) D.even (D.lead' t) (D.lead' t) hin hI
    have eY : Y = X := by
      have h1 := rows k (D.inner t P.ik).foll
      unfold gap rowOf at h1
      rw [S.rest.1, hy, P.one k P.ik] at h1
      unfold row at h1; linarith
    subst eY
    have hout : ∀ β q, Leads (plc r α c t) β q → ¬ Outside β (plc r α c t q).1 := fun β q hq => SevenHaltSix.not_outside (ne_zero D.n5 D.even hq.1) (hins β q hq)
    obtain ⟨zt, β, b0, b1, e3, -, h1⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT hH (O.no_wait ht) hout ha hI
      (SevenLooseInner.row_ex tm (D.cells t) (by have := P.eight; omega) D.even (D.lead' t) hI)
    obtain rfl : zt = (b', Y) := by
      rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · rw [h1, offs_base D.b0'] at hin; exact absurd hin (lt_irrefl _)
    rw [e3]
    refine ⟨calm_part (SevenLastInsideOld.calm_to D.b0' quiet hin disc rfl (by simp only; linarith)) b0 b1, ?_⟩
    rw [part_snd]; exact SevenLastManyAfter.mix_up b0 b1 high (by simp only; linarith)
  · obtain ⟨W, ⟨-, W2⟩, h | ⟨h1, h2, -⟩ | ⟨-, -, h⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith) hH (O.no_wait ht) hS <;>
      have h3 := W2 k (D.inner t P.ik) <;> rw [S.rest.1] at h3
    · linarith
    · exact ⟨SevenLastOutsideOld.calm_level D.b0' D.n5 D.even (D.lead' t).1 quiet high h1 h2, by rw [h1]; exact high⟩
    · linarith

/-- **One look of a follower in this state.** -/
theorem Lasts.foll_look (P : Plain r α c e b b' l l' k j f a T) (hy : y = row X (rk (palette w.1.col) a)) (S : Lasts r α c e b b' l l' k j f X y t) (ht : t ≤ T)
    (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (0 ≤ offs b' (plc r α c t l').1 ∧ i ≠ k ∧ ∃ R, y + 1 - (palette w.1.col).card ≤ R ∧ 1 ≤ |R - y| ∧
      |(plc r α c t i).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - R| ≤ 1 / 4) := by
  have O := P.opn
  have D := O.duo
  have hT := (D.look hl).2.2
  have hk := D.inner t P.ik
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, -, -, h1⟩ := SevenGoodForever.turn_home (b := 0) D.n5 hT hH
    exact .inl (by rw [h1 hi])
  by_cases o1 : 0 < offs b (plc r α c t l).1
  · exact .inl (by rw [out_stay O ht hi hT (D.lead t) o1])
  by_cases o2 : 0 < offs b' (plc r α c t l').1
  · exact .inl (by rw [out_stay O ht hi hT (D.lead' t) o2])
  have tm := team_in D (not_lt.1 o1) (not_lt.1 o2)
  rcases S.way with ⟨w1, -⟩ | ⟨w1, w2, w3, -, w5⟩
  · rcases mono_call tm D.even (P.ones tm) P.none (home_in D (le_antisymm (not_lt.1 o1) S.out.1) (le_antisymm (not_lt.1 o2) w1)) hk.foll (D.inner t P.ij).foll P.jk
      (by rw [S.rest.1]; exact S.near.1) hi.foll hT with h | h
    · exact .inl h
    · rw [S.rest.1] at h; exact .inr ⟨w1, h⟩
  · refine .inl (mono_inside tm (D.cells t) D.even P.eight (P.ones tm) (O.no_wait ht) (D.lead' t) w1 w3 w2.start (D.lead t) S.out.1 D.ne hk.foll (P.own t) ?_ (fun i hi => ?_) hi.foll hT)
    · unfold gap rowOf; rw [S.rest.1, P.one k P.ik, hy, sub_self]
    · rw [S.rest.1]; exact (w5 i (inner_of tm hi)).1

theorem Lasts.next (P : Plain r α c e b b' l l' k j f a T) (hy : y = row X (rk (palette w.1.col) a)) (S : Lasts r α c e b b' l l' k j f X y t) (ht : t ≤ T) :
    Lasts r α c e b b' l l' k j f X y (t + 1) := by
  have O := P.opn
  have D := O.duo
  have mu := @SevenLastManyAfter.mix_up
  have md := @SevenLastManyAfter.mix_dn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, part_snd, S.rest.1, S.rest.2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      exact ⟨S.rest.1, ((S.foll_look P hy ht (D.inner t P.ik) hl).resolve_right fun h => h.2.1 rfl).trans S.rest.1⟩
  · obtain ⟨n1, n2⟩ := S.near
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, part_snd]
      refine ⟨?_, n2⟩
      rw [abs_le] at n1 n2 ⊢
      constructor
      · linarith [mu b0 b1 (c := y - 1 / 4) (by linarith : _ ≤ (plc r α c t j).2) (by linarith : _ ≤ (tgt r α c t j).2)]
      · linarith [md b0 b1 (c := y + 1 / 4) (by linarith : (plc r α c t j).2 ≤ _) (by linarith : (tgt r α c t j).2 ≤ _)]
    · rw [e1]
      refine ⟨n1, ?_⟩
      rcases S.foll_look P hy ht (D.inner t P.ij) hl with h | ⟨-, -, R, -, h1, h2, -⟩
      · rw [h]; exact n1
      · exfalso
        obtain ⟨u1, u2⟩ := abs_le.1 n1
        obtain ⟨u3, u4⟩ := abs_le.1 h2
        rcases le_abs.1 h1 with h | h <;> linarith
  · rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e2]; exact S.aim
    · rcases S.foll_look P hy ht (D.inner t P.if') hl with h | ⟨-, -, R, -, h1, -, h2⟩
      · rw [h, ← e0]; exact S.aim
      · intro h
        rw [h, abs_sub_comm] at h2
        linarith
  · obtain ⟨o1, o2⟩ := S.out
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, part_fst, offs_mix D.b0]
      exact ⟨mu b0 b1 o1 o2, o2⟩
    · rw [e1]; exact ⟨o1, rim_look O.symm P.eight P.one ht o1 hl⟩
  · rcases S.way with ⟨o1, o2⟩ | ⟨w1, w2, w3, w4, w5⟩
    · left
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2, part_fst, offs_mix D.b0']
        exact ⟨mu b0 b1 o1 o2, o2⟩
      · rw [e1]; exact ⟨o1, rim_look O P.eight P.one ht o1 hl⟩
    · have fo : ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → (plc r α c (t + 1) i).2 ≤ y ∧ (tgt r α c (t + 1) i).2 ≤ y := fun i hi => by
        have hi := D.inner t hi
        obtain ⟨u1, u2⟩ := w5 i hi
        rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2, part_snd]; exact ⟨md b0 b1 u1 u2, u2⟩
        · rw [e1, (S.foll_look P hy ht hi hl).resolve_right fun h => absurd h.1 (not_le.2 w1)]; exact ⟨u1, u1⟩
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · by_cases h0 : offs b' (plc r α c (t + 1) l').1 < 0
        · refine .inr ⟨h0, ?_, ?_, by rw [e2]; exact w4, fo⟩
          · rw [e1, e2]; exact w2.move b0 b1
          · rw [e1, part_snd]; exact mu b0 b1 w3 w4
        · have h0 := not_lt.1 h0
          refine .inl ⟨h0, ?_⟩
          rw [e2]
          rw [e1, part_fst, offs_mix D.b0'] at h0
          by_contra h2
          linarith [SevenLastManyAfter.mix_dn' b0 b1 w1 (not_le.1 h2)]
      · obtain ⟨h1, h2⟩ := S.inside_look P hy ht w1 w2.start w3 hl
        exact .inr (by rw [e1]; exact ⟨w1, h1, w3, h2, by rw [← e1]; exact fo⟩)

/-- `f` is off the height `y`, place and target on one side of it. -/
def Off (r : SepERun (axesAt δ) program w.1 w.junk) (α c y : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t f).2 < y ∧ (tgt r α c t f).2 < y) ∨ (y < (plc r α c t f).2 ∧ y < (tgt r α c t f).2)

theorem Off.ne (h : Off r α c y f t) : (plc r α c t f).2 ≠ y := by
  rcases h with h | h
  exacts [h.1.ne, h.1.ne']

theorem Off.next (P : Plain r α c e b b' l l' k j f a T) (hy : y = row X (rk (palette w.1.col) a)) (S : Lasts r α c e b b' l l' k j f X y t) (ht : t ≤ T) (F : Off r α c y f t) :
    Off r α c y f (t + 1) := by
  have D := P.opn.duo
  unfold Off at F ⊢
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2, part_snd]
    exact F.imp (fun h => ⟨SevenLastManyAfter.mix_dn' b0 b1 h.1 h.2, h.2⟩) fun h => ⟨SevenLastManyAfter.mix_up' b0 b1 h.1 h.2, h.2⟩
  · rw [e1]
    rcases S.foll_look P hy ht (D.inner t P.if') hl with h | ⟨-, -, R, -, h1, h2, h3⟩
    · rw [h]; exact F.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩
    · obtain ⟨u1, u2⟩ := abs_le.1 h2
      obtain ⟨u3, u4⟩ := abs_le.1 h3
      rcases le_abs.1 h1 with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith

/-- No follower goes under `L`, if `L` is `κ` under `y`. -/
theorem Lasts.low_next (P : Plain r α c e b b' l l' k j f a T) (hy : y = row X (rk (palette w.1.col) a)) (S : Lasts r α c e b b' l l' k j f X y t) (ht : t ≤ T)
    (hL : L ≤ y - (palette w.1.col).card) (F : ∀ i, Inner w.1.n (plc r α c t i).1 → L ≤ (plc r α c t i).2 ∧ L ≤ (tgt r α c t i).2) :
    ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → L ≤ (plc r α c (t + 1) i).2 ∧ L ≤ (tgt r α c (t + 1) i).2 := fun i hi => by
  have D := P.opn.duo
  have hi := D.inner t hi
  obtain ⟨h1, h2⟩ := F i hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2, part_snd]; exact ⟨SevenLastManyAfter.mix_up b0 b1 h1 h2, h2⟩
  · rw [e1]
    rcases S.foll_look P hy ht hi hl with h | ⟨-, -, R, h3, -, -, h4⟩
    · rw [h]; exact ⟨h1, h1⟩
    · exact ⟨h1, by linarith [(abs_le.1 h4).1]⟩

/-- `SevenLastAloneAfter.dark_over` with a bound for the leader that is `κ` higher: a leader that has no good view any more ends the start in time. -/
theorem dark_ends {F : ℝ} (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hk : Inner w.1.n (plc r α c 0 k).1) (S : SevenLastAloneAfter.Dark r α c l' F y k s T)
    (top : (plc r α c s l').2 ≤ F + (H + 5 * (palette w.1.col).card + 5) ∧ (tgt r α c s l').2 ≤ F + (H + 5 * (palette w.1.col).card + 5))
    (hE : r.EpochsBetween (SevenLastAloneAfter.darkEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hrel⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : s₁ ≤ u := h1
  obtain ⟨u', E₂, E₃⟩ := epochs_add _ E₂
  have t1 := epochs_le E₂
  have t2 := epochs_le E₃
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E l'
  have out : ∀ τ, v + 1 ≤ τ → τ ≤ T → SevenLastAloneAfter.Outward r α c b' l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro h
      have h1 := (D.look v3).2.1
      unfold SevenLastAloneAfter.Outward
      rw [h1]
      exact (D.bad_mono v3 ⟨S.home v v1 (by omega), S.snd v v1 (by omega)⟩).1
    | succ τ hτ ih => exact fun h => SevenLastAloneAfter.outward_next O (S.home τ (by omega) (by omega)) (S.snd τ (by omega) (by omega)) (ih (by omega))
  rcases SevenLooseBreak.good_or_column (N₁ := J) (K := J) D O.frame hH hN (by linarith) (by linarith [hH.1]) E₂ with ⟨q, hq, h⟩ | ⟨q, q1, q2, -, h⟩ | ⟨q, q1, q2, h⟩
  · exact O.opn q (by omega) h
  · exact S.snd q (by omega) (by omega) h
  have hr : Rim r α c b' l' q := by
    have h1 := out q (by omega) (by omega)
    unfold SevenLastAloneAfter.Outward at h1
    exact ⟨h, (le_min (by norm_num) h).trans h1, fun h2 => (lt_min (by norm_num) h2).trans_le h1⟩
  have h2 : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ l').2 ≤ F + (H + 5 * (palette w.1.col).card + 5) ∧ (tgt r α c τ l').2 ≤ F + (H + 5 * (palette w.1.col).card + 5) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => top
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e1, e2, part_snd]
        exact ⟨SevenLastInside.mix_le b0 b1 i1 i2, i2⟩
      · rw [e2]
        exact ⟨i1, (D.bad_mono hl ⟨S.home τ hτ (by omega), S.snd τ hτ (by omega)⟩).2.trans i1⟩
  have h3 := (h2 q (by omega) (by omega)).2
  refine SevenLastMono.blind_end O hB hrel (N := N) (by linarith) hk (F := F) (y := y) J q hr (fun τ h1 h2 => ⟨S.home τ (by omega) h2, S.snd τ (by omega) h2⟩)
    (fun τ h1 h2 => S.low τ (by omega) h2) (fun τ h1 h2 => ?_) (by linarith) (epochs_earlier q2 E₃)
  obtain ⟨h4, h5⟩ := S.rest τ (by omega) h2
  rw [h4, h5, sub_self, abs_zero]; norm_num

/-- **This state ends the start in time.** -/
theorem Lasts.ends (P : Plain r α c e b b' l l' k j f a T) (hy : y = row X (rk (palette w.1.col) a)) (S : Lasts r α c e b b' l l' k j f X y t) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + SevenLastAloneAfter.darkEpochs J N) t T) : False := by
  have O := P.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hB, hrel⟩ := O.rels hH
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E f
  have all : ∀ τ, t ≤ τ → τ ≤ T → Lasts r α c e b b' l l' k j f X y τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next P hy (by omega)
  have off : ∀ τ, v ≤ τ → τ ≤ T → Off r α c y f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      unfold Off
      rw [v3, v4]
      rcases lt_or_gt_of_ne S.aim with h | h
      exacts [.inl ⟨h, h⟩, .inr ⟨h, h⟩]
    | succ τ hτ ih => exact fun h => (ih (by omega)).next P hy (all τ (by omega) (by omega)) (by omega)
  -- the lowest place or target of a follower at `v`
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => Inner w.1.n (plc r α c 0 i).1) (fun i => min (plc r α c v i).2 (tgt r α c v i).2)
    ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, P.ik⟩⟩
  have hi := D.inner v (Finset.mem_filter.1 hi).2
  obtain ⟨L, hL⟩ : ∃ L, L = min (min (plc r α c v i).2 (tgt r α c v i).2) (y - (palette w.1.col).card) := ⟨_, rfl⟩
  have L1 : L ≤ y - (palette w.1.col).card := hL ▸ min_le_right _ _
  have low : ∀ τ, v ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → L ≤ (plc r α c τ i).2 ∧ L ≤ (tgt r α c τ i).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _ g hg
      have h1 : L ≤ min (plc r α c v g).2 (tgt r α c v g).2 := by
        rw [hL]; exact (min_le_left _ _).trans (hm g (Finset.mem_filter.2 ⟨Finset.mem_univ _, D.inner 0 hg⟩))
      exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
    | succ τ hτ ih => exact fun h => (all τ (by omega) (by omega)).low_next P hy (by omega) L1 (ih (by omega))
  have top : ∀ p, SevenLooseBreak.Rel r α c (H + 4 * (palette w.1.col).card + 5) p v →
      (plc r α c v p).2 ≤ L + (H + 5 * (palette w.1.col).card + 5) ∧ (tgt r α c v p).2 ≤ L + (H + 5 * (palette w.1.col).card + 5) := fun p R => by
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := R i hi
    obtain ⟨⟨k1, -⟩, k3, -⟩ := R k (D.inner v P.ik)
    rw [(all v v1 (by omega)).rest.1] at k1 k3
    rw [hL]
    rcases min_cases (min (plc r α c v i).2 (tgt r α c v i).2) (y - (palette w.1.col).card) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rcases min_cases (plc r α c v i).2 (tgt r α c v i).2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
    · constructor <;> linarith
  have dark : ∀ {β γ p}, Base w.1.n γ → γ ≠ β → Own γ (plc r α c 0 f).1 → (∀ τ, Leads (plc r α c τ) β p) → SevenLastAloneAfter.Dark r α c p L y k v T := fun {β γ p} hγ ne own hp => by
    refine ⟨fun τ h1 h2 => ?_, fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => (low τ h1 h2 i hi).1, fun τ h1 h2 => (all τ (by omega) h2).rest⟩
    · rintro ⟨h, hh, -⟩
      exact (off τ h1 h2).ne ((hh f (D.inner τ P.if')).trans ((hh k (D.inner τ P.ik)).symm.trans (all τ (by omega) h2).rest.1))
    · have tm := team_le D (SevenLooseHalt.inside_of D hS)
      exact mono_blind tm D.even P.eight (P.ones tm) P.none (P.second τ tm) (D.inner τ P.if').foll hγ (by rw [D.column τ P.if']; exact own) ne
        (by rw [(all τ (by omega) h2).rest.1]; exact (off τ h1 h2).ne) (hp τ) hS
  have hE := epochs_earlier (by omega : v ≤ u) hE
  by_cases own : Own b (plc r α c 0 f).1
  · exact dark_ends O hH hN hJ P.ik (dark (D.lead 0).1 D.ne own D.lead') (top l' (hrel v (by omega)).2) hE
  · have own' : Own b' (plc r α c 0 f).1 := by_contra fun h => D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 own h)
    exact dark_ends O.symm hH.symm hN hJ P.ik (dark (D.lead' 0).1 D.ne.symm own' D.lead) (top l (hrel v (by omega)).1) hE

/-! ## Who rests at the first last step -/

section numbers

open SevenLastHomeInside (Flow Cal)

variable {N M : ℕ} {I K : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {C S : Fin N → ℕ → ℝ} {ν : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- `SevenLastManyStates.wrong_one` when only the places of the leader are not outside; its targets may be. -/
theorem wrong_any (F : Flow K I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ K, j ≠ ν → ∃ f ∈ K, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) :
    ∃ q₀, ∀ f ∈ K, f ≠ ν → f ≠ q₀ → ∀ x, s₀ ≤ x → x < t → Cal K ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) → y x ν + ρ ν - ρ f ≤ z (x + 1) f := by
  by_cases hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ K, f ≠ ν ∧ Cal K ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f)
  swap
  · exact ⟨ν, fun f hf fν _ x h0 h1 hc => absurd ⟨x, h0, h1, f, hf, fν, hc⟩ hex⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ K, g ≠ ν → ¬ Cal K ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before
  obtain ⟨L₀, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := id hc₀
  have rest : ∀ g ∈ K, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)).1
  have yν := near ν F.mem (F.min f₀ hf₀ f0ν)
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f₀ hf₀ k₀ k1 k2
  have h₀ : 0 < P x₀ ∧ v x₀ < L₀ ∧ P x₀ ^ 2 + (L₀ - v x₀) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have hL₀ : y x₀ ν + ρ ν = L₀ := by rw [yν]; ring
  have rν := (F.sg.nums F.mem).2.2.2
  -- a target outside stays, and it is on the height of the place
  have neg : ∀ w, s₀ ≤ w → w < t → P' w < 0 → P' (w + 1) < 0 := fun w h1 h2 h3 => by
    rcases F.lead w h1 h2 with ⟨⟨a1, -⟩, -⟩ | ⟨-, ⟨a1, -⟩, -⟩
    · rw [a1]; exact h3
    · rw [a1] at h3; exact absurd (nn w h1 h2.le) (not_le.2 h3)
  have lev : ∀ w, s₀ ≤ w → w ≤ t → P' w < 0 → v' w = v w := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => intro h1 h2; rw [F.root.1.1] at h2; exact absurd (nn s₀ le_rfl h1) (not_le.2 h2)
    | succ w h ih =>
      intro h1 h2
      have p0 := nn w h (by omega)
      rcases F.lead w h h1 with ⟨⟨a1, a2⟩, β, -, -, -, a4⟩ | ⟨⟨-, a2⟩, -, ⟨m1, -⟩ | ⟨X', j, hj, s, s', -, -, a0', -, -, ⟨b3, -⟩, -⟩ | ⟨m1, -⟩ | ⟨m1, -⟩⟩
      · rw [a1] at h2
        rw [a2, a4, ih (by omega) h2]; ring
      · rw [m1] at h2; linarith
      · rw [b3] at h2
        have := mul_nonneg a0' (F.sg.nums hj).1.le
        linarith
      · rw [m1, a2]
      · rw [m1] at h2; linarith
  have spots : ∀ w, x₀ ≤ w → w ≤ t → (SevenLastManyStates.Disc (y w ν + ρ ν) (P w) (v w) ∨ SevenLastManyStates.Rim K A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P w) (v w)) ∧
      ((SevenLastManyStates.Disc (y w ν + ρ ν) (P' w) (v' w) ∨ SevenLastManyStates.Rim K A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P' w) (v' w)) ∨ (v' w = v w ∧ P' w < 0)) := by
    intro w h
    induction w, h using Nat.le_induction with
    | base =>
      intro _
      rw [hL₀]
      refine ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), ?_⟩
      by_cases hP : 0 ≤ P' x₀
      · have nn' : ∀ w, s₀ ≤ w → w ≤ x₀ → 0 ≤ P' w := fun w h1 h2 => not_lt.1 fun h => by
          have : ∀ u, w ≤ u → u ≤ x₀ → P' u < 0 := by
            intro u hu
            induction u, hu using Nat.le_induction with
            | base => exact fun _ => h
            | succ u hu ih => exact fun h3 => neg u (by omega) (by omega) (ih (by omega))
          exact absurd hP (not_le.2 (this x₀ h2 le_rfl))
        have F' : Flow K I A d ρ κ rnk M C S ν y z P v P' v' s₀ x₀ := ⟨F.fan, F.sg, F.sub, F.mem, F.min, fun w a b => F.sink w a (by omega), fun w a b => F.fall w a (by omega), F.root,
          fun w a b => F.foll w a (by omega), fun w a b => F.lead w a (by omega), fun w a b => F.half w a (by omega)⟩
        exact .inl (SevenLastManyStates.first_spot F' three nn' hf₀ f0ν x0 le_rfl rest k1 k2 e1 e2 oth yν)
      · exact .inr ⟨lev x₀ x0 x1.le (not_le.1 hP), not_le.1 hP⟩
    | succ w h ih =>
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hL : y (w + 1) ν + ρ ν ≤ y w ν + ρ ν := by linarith [(F.fall w (by omega) h1 ν F.mem).1]
      have p1 := nn (w + 1) (by omega) h1
      rcases F.lead w (by omega) h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, m⟩
      · rcases i2 with i2 | ⟨i2, i3⟩
        · rw [a1, a2, a3, a4]
          exact ⟨SevenLastManyStates.spot_drop F.fan h₀ hL (SevenLastManyStates.spot_mix F.fan h₀ b0 b1 i1 i2), .inl (SevenLastManyStates.spot_drop F.fan h₀ hL i2)⟩
        · have ev : v (w + 1) = v w := by rw [a4, i2]; ring
          have p0 := nn w (by omega) (by omega)
          refine ⟨SevenLastManyStates.spot_drop F.fan h₀ hL ?_, .inr ⟨by rw [a2, ev, i2], by rw [a1]; exact i3⟩⟩
          rw [ev]
          exact SevenLastManyStates.spot_break F.fan h₀ i1 (by rw [a3]; nlinarith) p1
      rw [a1, a2]
      refine ⟨SevenLastManyStates.spot_drop F.fan h₀ hL i1, ?_⟩
      have lw := (SevenLastManyStates.low_on F hf₀ f0ν x0 hc₀ h (by omega)).1
      rcases m with ⟨m1, m2⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨m1, m2, -⟩ | ⟨-, -, m3⟩
      · rw [m1, m2]; exact .inl (SevenLastManyStates.spot_drop F.fan h₀ hL i1)
      · have : X' = y w ν + ρ ν := by
          have := (F.ray_near hj (X := X') a0 a1).1
          rcases all ν F.mem with h5 | h5 <;> linarith
        subst this
        rw [b3, b4]; exact .inl (SevenLastManyStates.spot_drop F.fan h₀ hL (SevenLastManyStates.spot_ray F.fan hj a0' a1'))
      · rw [m1]
        by_cases h5 : 0 ≤ P' (w + 1)
        · exact .inl (SevenLastManyStates.spot_drop F.fan h₀ hL (SevenLastManyStates.spot_break F.fan h₀ i1 m2 h5))
        · exact .inr ⟨rfl, not_le.1 h5⟩
      · linarith [m3 ν (F.sub F.mem)]
  refine ⟨f₀, fun f hf fν ff x h1 h2 hc => ?_⟩
  have h3 : x₀ ≤ x := not_lt.1 fun h => before x h1 h f hf fν hc
  obtain ⟨X, k, k1', k2', e1', e2', -, near', -, land⟩ := hc
  have eX : y x ν + ρ ν = X := by rw [near' ν F.mem (F.min f hf fν)]; ring
  obtain ⟨c0', c1', c2'⟩ := F.sg.pos f hf k k1' k2'
  have hs := (spots x h3 h2.le).1
  rw [eX, e1', e2'] at hs
  rw [eX, F.sg.row f hf]
  rcases hs with ⟨h, h5, h6, -, h7⟩ | ⟨g, hg, h5, -⟩ | ⟨h5, -⟩
  · exfalso; nlinarith
  · rw [(F.sg.own g hg).1] at h5
    obtain ⟨rfl, rfl⟩ := SevenLastManyStates.same_point F.fan F.sg hf hg k1' k2' (F.sg.rk1 g hg) (F.sg.rkM g hg) h5
    exact land
  · rw [e1] at h5
    exact absurd (SevenLastManyStates.same_point F.fan F.sg hf hf₀ k1' k2' k1 k2 h5).1 ff

end numbers

open SevenLooseInner (LastStep LooseOrder)
open SevenLastPending (Present)

/-- While no leader ends the start, no leader has been outside since the root. -/
theorem places_in (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s₀)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    ∀ v, s₀ ≤ v → v ≤ t → SevenLooseReturn.Loose r α c b b' l l' v ∧ offs b (plc r α c v l).1 ≤ 0 ∧ offs b' (plc r α c v l').1 ≤ 0 := fun v h1 h2 => by
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have L := SevenLooseReturn.loose_on O hB0 hR (by linarith) hE' K.loose (fun v h1 h2 h => first v h1 h2 (SevenLooseInner.LastRise.last h)) v h1 h2
  have h5 : ¬ (0 < offs b (plc r α c v l).1 ∨ 0 < offs b' (plc r α c v l').1) := fun h => by
    obtain ⟨u, hu, h⟩ := SevenLooseReturn.over_of_place_out O.duo O.frame hH hN L h (epochs_earlier h2 hE)
    exact O.opn u hu h
  exact ⟨L, not_lt.1 fun h => h5 (.inl h), not_lt.1 fun h => h5 (.inr h)⟩

/-- **Who may be under way in the half of `b'`** at the first last step `t` after a rest at `s₀`: there are its nearest follower `ν` and another one `k` that rests, or whose target is not lower over its row than
`ν` is, and then `ν` is lower over its row than `k`.  The target of the leader may be outside. -/
theorem half_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : LooseOrder r α c b b' l l' s₀) (still : tgt r α c s₀ = plc r α c s₀) (st : s₀ ≤ t) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (X : ℝ) :
    ∃ ν ∈ halfOf (plc r α c t) b', ∃ k ∈ halfOf (plc r α c t) b', far (plc r α c t) b' ν < far (plc r α c t) b' k ∧ (tgt r α c t k = plc r α c t k ∨
      (gap w.1.col (plc r α c t) X ν < gap w.1.col (plc r α c t) X k ∧ gap w.1.col (plc r α c t) X ν ≤ (tgt r α c t k).2 - rowOf w.1.col X k)) := by
  have D := O.duo
  have tT := epochs_le hE
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have pin := places_in O hH hN K first hE
  have R := SevenLastHomeInside.raw_of (N := N) O (by omega) hB0 hR (by linarith) hE' st still (fun u h1 h2 => (pin u h1 h2).1) (fun u h1 h2 => (pin u h1 h2).2) first
  have tm₀ := team_in D (pin s₀ le_rfl st).2.1 (pin s₀ le_rfl st).2.2
  have tm := team_in D (pin t st le_rfl).2.1 (pin t st le_rfl).2.2
  have sink := (pin t st le_rfl).1.sink
  obtain ⟨ν, a₁, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) (by omega) D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have three : ∀ j ∈ halfOf (plc r α c s₀) b', j ≠ ν → ∃ f ∈ halfOf (plc r α c s₀) b', f ≠ ν ∧ f ≠ j := fun j _ _ => SevenLastCross.half_other tm₀ D.even n8 (D.lead' s₀).1 ν j
  obtain ⟨q₀, W⟩ := wrong_any F three fun w h1 h2 => by linarith [(pin w h1 h2).2.2]
  obtain ⟨k, hk, kν, kq⟩ := SevenLastCross.half_other tm₀ D.even n8 (D.lead' s₀).1 ν q₀
  have hh : ∀ {q}, q ∈ halfOf (plc r α c t) b' ↔ q ∈ halfOf (plc r α c s₀) b' := fun {q} => by rw [SevenSeenService.same_half tm₀ tm, mem_half]
  have fr : ∀ {q}, q ∈ halfOf (plc r α c s₀) b' → far (plc r α c t) b' q = far (plc r α c s₀) b' q := fun {q} hq => by
    unfold far
    rw [D.column t fun γ hγ hw => tm₀.not_foll ⟨hγ, hw⟩ (mem_half.1 hq).1]
  have hlt := F.min k hk kν
  refine ⟨ν, hh.2 V.mem, k, hh.2 hk, by rw [fr V.mem, fr hk]; exact hlt, or_iff_not_imp_left.2 fun old => ?_⟩
  have hi := inner_of tm (mem_half.1 (hh.2 hk)).1
  obtain ⟨x, h0, h1, ⟨hix, hlk, hz⟩, h4⟩ := SevenLastManyStates.pending_call D st still hi old
  obtain ⟨e0, e1, -⟩ := D.look hlk
  have nz : (tgt r α c (x + 1) k).2 ≠ (tgt r α c x k).2 := by
    have := SevenLastManyTrue.height_ne D (t := x + 1) (D.inner (x + 1) hix) (by rw [e1]; exact hz)
    rwa [e1, ← e0] at this
  have hC := (F.foll x h0 h1 k hk).resolve_left nz
  have hW := W k hk kν kq x h0 h1 hC
  have aν := F.anti V.mem h0 h1.le le_rfl
  have lo : (tgt r α c t k).2 < (plc r α c t k).2 := lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi old)
  beta_reduce at hW aν
  rw [h4] at hW
  have row : ∀ j, rowOf w.1.col X j = X - SevenSeenService.below w.1.col j := fun j => rfl
  unfold gap
  rw [row, row]
  constructor <;> linarith

/-- A follower with a nearer one in its half is `Second`. -/
theorem second_of (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) {β : ℝ} (hβ : Base w.1.n β) {ν : Fin w.1.n} (hν : ν ∈ halfOf (plc r α c t) β)
    (hk : k ∈ halfOf (plc r α c t) β) (lt : far (plc r α c t) β ν < far (plc r α c t) β k) : ∀ τ, Team (plc r α c τ) w.1.col e → Second w.1.n (plc r α c τ) k := by
  intro τ tm'
  have ik := inner_of tm (mem_half.1 hk).1
  have iν := inner_of tm (mem_half.1 hν).1
  refine ⟨(D.inner τ ik).foll, fun γ hγ => ?_⟩
  by_cases h : γ = β
  · subst h
    refine ⟨ν, (D.inner τ iν).foll, ?_⟩
    rw [D.column τ iν, D.column τ ik]; exact lt
  · obtain ⟨g, hg, -, -⟩ := SevenLastCross.half_other tm' D.even n8 hγ k k
    obtain ⟨g1, g2⟩ := mem_half.1 hg
    exact ⟨g, g1, not_le.1 fun h1 => SevenLastHomeInside.closer tm' D.even hβ hγ (Ne.symm h) ⟨D.inner τ ik, by rw [D.column τ ik]; exact (mem_half.1 hk).2⟩ ⟨inner_of tm' g1, g2⟩ h1⟩

/-! ## The two kinds when all followers have one colour that no leader has -/

/-- **The number of epochs** for one colour of followers. -/
def monoEpochs (J N : ℕ) : ℕ := (1 + SevenLastAloneAfter.darkEpochs J N) + SevenLooseReturn.outEpochs N

/-- **Kind (W), all followers of one colour**: a last step with a leader strictly inside, and an old target of a follower. -/
theorem within_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s₀) (still : tgt r α c s₀ = plc r α c s₀) (st : s₀ ≤ t)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (h : SevenLastJoined.Within r α c e b b' l l' t) (hone : ∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a)
    (hf : Inner w.1.n (plc r α c t f).1) (old : tgt r α c t f ≠ plc r α c t f) (hE : r.EpochsBetween (monoEpochs J N) t T) : False := by
  have D := O.duo
  have E₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have E₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have tT := epochs_le hE
  obtain ⟨X, M⟩ := h.midway
  have tm := M.team
  have ht : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun i hi => by
    have := M.rows i hi.foll
    unfold gap rowOf at this
    rw [hone i (D.inner 0 hi)] at this; linarith
  have sink := (places_in O hH hN K first E₂ t st le_rfl).1.sink
  obtain ⟨ν', hν', j, hj, -, rj⟩ := half_two O n8 hH hN K still st first E₂ X
  obtain ⟨ν, hν, k, hk, lt, rk'⟩ := half_two O.symm n8 hH.symm hN K.symm still st first E₂ X
  rw [M.rows ν (mem_half.1 hν).1, M.rows k (mem_half.1 hk).1] at rk'
  rw [M.rows ν' (mem_half.1 hν').1, M.rows j (mem_half.1 hj).1] at rj
  have rk' := rk'.resolve_right fun h => lt_irrefl _ h.1
  have rj := rj.resolve_right fun h => lt_irrefl _ h.1
  have ik := inner_of tm (mem_half.1 hk).1
  have ij := inner_of tm (mem_half.1 hj).1
  have fa : ∀ p, p = l ∨ p = l' → w.1.col p ≠ a := fun p hp h => M.absent k (D.inner 0 ik) p hp ((hone k (D.inner 0 ik)).trans h.symm)
  have P : Plain r α c e b b' l l' k j f a T := ⟨O, n8, hone, ⟨fa l (.inl rfl), fa l' (.inr rfl)⟩, second_of D n8 tm (D.lead t).1 hν hk lt, D.inner 0 ik, D.inner 0 ij, D.inner 0 hf,
    fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hk).1) (mem_half.1 hk).2 (h ▸ (mem_half.1 hj).2)), fun τ => by rw [D.column τ ik]; exact (mem_half.1 hk).2⟩
  obtain ⟨w1, w2, -⟩ := SevenLastOutsideOld.way_of_step O n8 hH hN K (congrFun still _) st first M h.inside E₂
  have S : Lasts r α c e b b' l l' k j f X (row X (rk (palette w.1.col) a)) t := by
    refine ⟨⟨ht k ik, by rw [rk']; exact ht k ik⟩, by rw [rj, ht j ij, sub_self, abs_zero]; norm_num, ?_, ?_, .inr ⟨h.inside, w1, M.high, w2, fun i hi => ⟨(ht i hi).le, (sink i hi).trans (ht i hi).le⟩⟩⟩
    · rw [← ht f hf]; exact SevenLastManyTrue.height_ne D hf old
    · rw [M.still, M.home, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩
  exact S.ends P rfl hH hN hJ E₁

/-- **Kind (L), all followers of one colour that no leader has**: both leaders are on their base columns with their targets, `l'` sees a final phase, and two followers have old targets. -/
theorem lead_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s₀) (still : tgt r α c s₀ = plc r α c s₀) (st : s₀ ≤ t)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    {a' : Fin w.1.m} (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a') X) (hone : ∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a)
    (absent : w.1.col l ≠ a ∧ w.1.col l' ≠ a) (two : SevenLastJoined.TwoPending r α c t) (hE : r.EpochsBetween (monoEpochs J N) t T) : False := by
  have D := O.duo
  have E₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have E₂ := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨h1, h2⟩ := home b l (D.lead t)
  obtain ⟨h1', h2'⟩ := home b' l' (D.lead' t)
  have tm := team_in D (by rw [h1, offs_base D.b0]) (by rw [h1', offs_base D.b0'])
  have ones : ∀ i, Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i hi => hone i (D.inner 0 (inner_of tm hi))
  have none : ∀ β p, Leads (plc r α c t) β p → w.1.col p ≠ a := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [absent.1, absent.2]
  have off := fun {f} (hf : Foll w.1.n (plc r α c t f).1) h0 => mono_off tm ones none (D.lead' t) hI hf h0
  have ht : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - row X (rk (palette w.1.col) a) := fun i hi => by unfold gap rowOf; rw [ones i hi]
  have near : ∀ i, Foll w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    have := SevenSeenInside.final_near hI (inner_of tm hi) (ne_of tm hi (D.lead' t))
    rwa [SevenSeenOver.lev_gap] at this
  have sink := (places_in O hH hN K first E₂ t st le_rfl).1.sink
  obtain ⟨ν', hν', j, hj, lt', rj⟩ := half_two O n8 hH hN K still st first E₂ X
  obtain ⟨ν, hν, k, hk, lt, rk'⟩ := half_two O.symm n8 hH.symm hN K.symm still st first E₂ X
  -- the half of `l` is on its row
  have zero : ∀ i ∈ halfOf (plc r α c t) b, gap w.1.col (plc r α c t) X i = 0 := fun i hi => by
    by_contra h0
    obtain ⟨i1, i2⟩ := mem_half.1 hi
    obtain ⟨g1, g2⟩ := mem_half.1 hν'
    exact SevenLastHomeInside.closer tm D.even (D.lead t).1 (D.lead' t).1 D.ne ⟨inner_of tm i1, i2⟩ ⟨inner_of tm g1, g2⟩ (off i1 h0 ν' g1)
  rw [zero ν hν, zero k hk] at rk'
  have rk' := rk'.resolve_right fun h => lt_irrefl _ h.1
  have j0 : gap w.1.col (plc r α c t) X j = 0 := by
    by_contra h0
    exact absurd (off (mem_half.1 hj).1 h0 ν' (mem_half.1 hν').1) (not_le.2 lt')
  have ik := inner_of tm (mem_half.1 hk).1
  have ij := inner_of tm (mem_half.1 hj).1
  obtain ⟨f, hf, f0, old⟩ : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 ∧ tgt r α c t f ≠ plc r α c t f := by
    obtain ⟨i, i', ne, hi, hi', oi, oi'⟩ := two
    by_cases h0 : gap w.1.col (plc r α c t) X i = 0
    · exact ⟨i, hi, h0, oi⟩
    by_cases h0' : gap w.1.col (plc r α c t) X i' = 0
    · exact ⟨i', hi', h0', oi'⟩
    exact absurd (SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 hi.foll hi'.foll (off hi.foll h0 i' hi'.foll) (off hi'.foll h0' i hi.foll)) ne
  have k0 := zero k hk
  rw [ht k ik.foll] at k0
  have j1 := j0
  rw [ht j ij.foll] at j1
  rw [ht f hf.foll] at f0
  have P : Plain r α c e b b' l l' k j f a T := ⟨O, n8, hone, absent, second_of D n8 tm (D.lead t).1 hν hk lt, D.inner 0 ik, D.inner 0 ij, D.inner 0 hf,
    fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hk).1) (mem_half.1 hk).2 (h ▸ (mem_half.1 hj).2)), fun τ => by rw [D.column τ ik]; exact (mem_half.1 hk).2⟩
  have S : Lasts r α c e b b' l l' k j f X (row X (rk (palette w.1.col) a)) t := by
    refine ⟨⟨by linarith, by rw [rk']; linarith⟩, ⟨by rw [j1, abs_zero]; norm_num, ?_⟩, ?_, ?_, .inl ?_⟩
    · rcases rj with h | ⟨-, h⟩
      · rw [h, j1, abs_zero]; norm_num
      · have e1 : rowOf w.1.col X j = row X (rk (palette w.1.col) a) := by unfold rowOf; rw [ones j ij.foll]
        rw [e1] at h
        exact abs_le.2 ⟨by linarith [(abs_le.1 (near ν' (mem_half.1 hν').1)).1], by linarith [sink j ij]⟩
    · intro h
      exact SevenLastManyTrue.height_ne D hf old (by linarith)
    · rw [h1, h2, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩
    · rw [h1', h2', offs_base D.b0']; exact ⟨le_rfl, le_rfl⟩
  exact S.ends P rfl hH hN hJ E₁

/-! ## Kind (L) with any colours -/

open SevenHaltSix (Fit)
open SevenLastTwoOld (offRows mem_off)
open SevenLastJoined (Stop TwoPending LeadStep Astray Within first_same)
open SevenLastPending (TwoHues)

/-- **The followers have one colour, and no leader has it.** -/
def Mono (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop :=
  ∃ a, (∀ i, Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a) ∧ w.1.col l ≠ a ∧ w.1.col l' ≠ a

/-- **What is left of a last step of a leader with both leaders and their targets home**: a leader reads `X` with some own colour, the followers are not `Mono`, and one of these is true.
1. All targets of followers are allowed (`Fit`), the colours of both leaders occur among the followers, and the *place* of some follower is not allowed: it is off its row, at most `1/4`, only because the leader that
   looks takes a wrong colour for its own.
2. Some target is forbidden, and there are no two followers `k`, `j` outside `offRows` such that `k` rests on its row and is not `First` beside `offRows`.
3. Some target is forbidden, some target is `3/4` or more below its row, and all followers outside `offRows` have one colour. -/
def LeadLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (((∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧ Present r α c l l' ∧
        ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f)) ∨
      ((∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
        ((¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ gap w.1.col (plc r α c t) X k = 0 ∧
            ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧ j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) ∨
          (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))))

/-- **The number of epochs after the first last step.** -/
def stepEpochs (J N S : ℕ) : ℕ := monoEpochs J N + (SevenHaltSix.haltEpochs J N S + (J + N + 6))

/-- **Kind (L), any palette**: a leader makes the last step, both leaders and their targets are home, two followers have old targets.  Then the start is over in time, or `LeadLeft` holds. -/
theorem over_or_leadLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t)
    (hE : r.EpochsBetween (stepEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadLeft r α c l l' t := by
  refine or_iff_not_imp_left.2 fun hO => ?_
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have E₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have E₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have E₃ := epochs_fewer E₂ (Nat.le_add_right _ _)
  have E₄ := epochs_fewer E₂ (Nat.le_add_left _ _)
  have tT := epochs_le hE
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hB, hR⟩ := O.rels hH
  have st := S.root.trans S.late
  have sink := S.loose.sink
  have tm := team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨β, p, a', X, hp, -, -, -, ha, hI, -⟩ := St
  have mono : ¬ Mono r α c l l' := by
    rintro ⟨a, hone, h1, h2⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lead_ends O.symm n8 hH.symm hN hJ S.begins.symm S.rest st S.first home hI hone ⟨h2, h1⟩ two E₁
    · exact lead_ends O n8 hH hN hJ S.begins S.rest st S.first home hI hone ⟨h1, h2⟩ two E₁
  refine ⟨mono, X, ⟨β, p, a', hp, ha, hI⟩, ?_⟩
  have r0 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    have := SevenSeenInside.final_near hI hi (ne_of tm hi.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
  have e0 : ∀ i, gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := fun i => rfl
  by_cases bad : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)
  · refine .inr ⟨bad, ?_⟩
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨k, j, kM, hk, kt, k0, free, jM, hj, ne⟩ := not_not.1 h1
    have out : ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → |(tgt r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := fun i hi hi' =>
      not_lt.1 fun h => hi (mem_off.2 ⟨hi', h⟩)
    have low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < X - 1 / 4 ∧ (tgt r α c t i).2 < X - 1 / 4 := fun i hi => by
      have h2 := (abs_le.1 (near i hi)).2
      rw [gap_eq] at h2
      have h1 : (plc r α c t i).2 < X - 1 / 4 := by linarith [r0 i]
      exact ⟨h1, (sink i hi).trans_lt h1⟩
    have dp : ∀ i, Inner w.1.n (plc r α c t i).1 →
        -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X i ∧ -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c t i).2 - rowOf w.1.col X i := fun i hi => by
      have h2 := (abs_le.1 (near i hi)).1
      have h3 := SevenLastPending.depth O (D.inner 0 hi) t tT
      have h4 := e0 i
      constructor <;> linarith
    have go := fun (f : Fin w.1.n) hf bad shut => hO (SevenLastTwoOld.over_of_forbidden (M := offRows r α c X t) (k := k) (j := j) (f := f) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D
      (by omega) hF hH hN (by linarith) (by linarith) home (fun i hi => (mem_off.1 hi).1) hk kM hj jM ne free k0 (by rw [kt]; exact k0) (fun i hi hi' => ⟨near i hi', out i hi hi'⟩) low dp hf bad shut E₄)
    by_cases far : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col X f|
    · obtain ⟨f, hf, hd⟩ := far
      refine go f hf (fun h => by linarith [h.1]) (.inl ⟨?_, hd⟩)
      by_contra hues
      refine h2 ⟨hues, f, hf, ?_⟩
      have h3 := (abs_le.1 (near f hf)).2
      have h4 := e0 f
      have h5 := sink f hf
      rcases le_abs.1 hd with h | h <;> linarith
    · push Not at far
      obtain ⟨f, hf, hbad⟩ := bad
      exact go f hf hbad (.inr fun i hi => ⟨(near i hi).trans_lt (by norm_num), far i hi⟩)
  push Not at bad
  have pres : Present r α c l l' := by
    by_contra hP
    have ab := SevenHaltSix.absent_both D tm hP
    -- only the closest follower of the colour that the leader takes for its own is off its row
    have off : ∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i ≠ 0 → w.1.col i = a' ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → w.1.col g = w.1.col i →
        |(plc r α c t i).1 - β| ≤ |(plc r α c t g).1 - β| := fun i hi h0 => by
      obtain ⟨β', q, hq, hc, h4, -⟩ := final_off hI hi (ne_of tm hi.foll hp) (SevenHaltSix.lev_ne h0)
      by_cases hqp : q = p
      · subst hqp
        obtain rfl : β' = β := wide_unique tm.n5 hq.1 hp.1 hq.2 hp.2
        rw [ite_eq_left rfl] at hc
        exact ⟨hc.symm, fun g hg => h4 g (ne_of tm hg.foll hp) hg⟩
      · rw [ite_eq_right hqp] at hc
        exact absurd hc.symm (ab β' q hq i hi.foll)
    have no : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → gap w.1.col (plc r α c t) X i ≠ 0 := fun i hi old h0 => by
      have h1 : (tgt r α c t i).2 - rowOf w.1.col X i ≠ 0 := fun h => SevenLastManyTrue.height_ne D hi old (by rw [e0] at h0; linarith)
      obtain ⟨β', q, hq, hc, -⟩ := (bad i hi).2 h1
      exact ab β' q hq i hi.foll hc.2.1
    obtain ⟨i, i', ne, hi, hi', oi, oi'⟩ := two
    obtain ⟨c1, d1⟩ := off i hi (no i hi oi)
    obtain ⟨c2, d2⟩ := off i' hi' (no i' hi' oi')
    exact ne (SevenLastManyLeader.closest_one tm D.even hp.1 hi.foll hi'.foll (d1 i' hi' (c2.trans c1.symm)) (d2 i hi (c1.trans c2.symm)))
  refine .inl ⟨bad, pres, ?_⟩
  by_contra all
  push Not at all
  obtain ⟨g, -, -, -, hg⟩ := SevenHaltSix.foll_ne tm (by omega) D.even l l l
  have hg := inner_of tm hg
  refine hO (SevenHaltSix.over_of_fit D (by omega) hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) pres (fun β p hp => ⟨(home β p hp).1, (home β p hp).2, ?_⟩)
    (fun k hk => ⟨all k hk, bad k hk⟩) E₃)
  have h1 := (abs_le.1 (near g hg)).2
  rw [gap_eq] at h1
  have := hR t tT
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [(this.1 g hg).2.1, r0 g]
  · linarith [(this.2 g hg).2.1, r0 g]

/-! ## The reductions without `StepLeft` -/

open SevenLastOutsideOld (RestRooted)
open SevenLastBareJoin (StepLeft StopLeft BareLeft HuesLeft HomeSmall CrowdLeft bareEpochs over_or_bareLeft over_or_huesLeft)

/-- **What is left of `StepLeft`**: two followers have old targets, no follower is called, and
1. one leader is strictly inside, the other one makes the last step (`Within`), and the followers have two colours or more; or
2. both leaders are on their base columns with their targets, a leader makes the last step, and `LeadLeft` holds. -/
structure StepSmall (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  two : TwoPending r α c t
  quiet : ∀ g, ¬ SevenLooseCut.Called r α c t g
  kind : ((Within r α c e b b' l l' t ∨ Within r α c e b' b l' l t) ∧ ∃ i j, Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col i ≠ w.1.col j) ∨
    ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧ LeadLeft r α c l l' t)

/-- It is part of `StepLeft`. -/
theorem StepSmall.left (h : StepSmall r α c e b b' l l' t) : StepLeft r α c e b b' l l' t :=
  ⟨h.two, h.quiet, h.kind.imp And.left fun k => ⟨k.1, k.2.1⟩⟩

/-- **With two colours the first kind is gone**, and in the second one the colours of both leaders occur among the followers. -/
theorem StepSmall.two_colours (h : StepSmall r α c e b b' l l' t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) :
    (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧ LeadLeft r α c l l' t ∧ Present r α c l l' := by
  rcases h.kind with ⟨h | h, i, j, hi, hj, ne⟩ | ⟨home, St, L⟩
  · obtain ⟨X, a, -, -, H⟩ := SevenLastBareJoin.within_two D (by omega) card h
    exact absurd ((H i hi).1.trans (H j hj).1.symm) ne
  · obtain ⟨X, a, -, -, H⟩ := SevenLastBareJoin.within_two D.symm (by omega) card h
    exact absurd ((H i hi).1.trans (H j hj).1.symm) ne
  refine ⟨home, St, L, by_contra fun hP => L.1 ?_⟩
  have tm := team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have ab := SevenHaltSix.absent_both D tm hP
  obtain ⟨g, -, -, -, hg⟩ := SevenHaltSix.foll_ne tm (by omega) D.even l l l
  have h1 := ab b l (D.lead t)
  refine ⟨w.1.col g, fun i hi => by_contra fun h3 => ?_, (h1 g hg).symm, (ab b' l' (D.lead' t) g hg).symm⟩
  have h4 : 2 < (palette w.1.col).card := Finset.two_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col g, _, mem_palette w.1.col l, h3, h1 i (D.inner t hi).foll, h1 g hg⟩
  omega

/-- **`StepLeft` at the first last step, any palette**: the start is over in time, or `StepSmall` holds. -/
theorem over_or_stepSmall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Stop r α c b b' l l' s₀ s t)
    (h : StepLeft r α c e b b' l l' t) (hE : r.EpochsBetween (stepEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ StepSmall r α c e b b' l l' t := by
  refine or_iff_not_imp_left.2 fun hO => ⟨h.two, h.quiet, ?_⟩
  rcases h.kind with k | ⟨home, St⟩
  swap
  · exact .inr ⟨home, St, (over_or_leadLeft D n8 hF hH hN hJ S h.two home St hE).resolve_left hO⟩
  refine .inl ⟨k, by_contra fun hues => ?_⟩
  push Not at hues hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨i, -, -, hi, -, old, -⟩ := h.two
  have hone : ∀ j, Inner w.1.n (plc r α c 0 j).1 → w.1.col j = w.1.col i := fun j hj => hues j i (D.inner t hj) hi
  have E₁ := epochs_fewer hE (Nat.le_add_right _ _)
  rcases k with k | k
  · exact within_ends O n8 hH hN hJ S.begins S.rest (S.root.trans S.late) S.first k hone hi old E₁
  · exact within_ends O.symm n8 hH.symm hN hJ S.begins.symm S.rest (S.root.trans S.late) S.first k hone hi old E₁

/-- **What is left with two colours**, from `RestRooted` at `s`, up to `T`: at the first last step `t`, `HomeSmall` for one of the leaders (a target of a leader is off its base column), or a last step of a leader with
both leaders and their targets home, with `LeadLeft`, and then the colours of both leaders occur among the followers. -/
def BareSmall (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadLeft r α c l l' t ∧ Present r α c l l'))

/-- **What is left with any palette**: as `HuesLeft`, with `StepSmall` in the place of `StepLeft`. -/
def HuesSmall (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨ StepSmall r α c e b b' l l' t ∨
    CrowdLeft r α c b b' l l' J N s T t)

/-- `BareSmall` is part of `BareLeft`. -/
theorem BareSmall.left (h : BareSmall r α c b b' l l' s T) : BareLeft r α c e b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, -⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, .inr ⟨home, St⟩⟩⟩]

/-- `HuesSmall` is part of `HuesLeft`. -/
theorem HuesSmall.left (h : HuesSmall r α c e b b' l l' J N s T) : HuesLeft r α c e b b' l l' J N s T := by
  obtain ⟨s₀, t, tT, S, h | h | h⟩ := h
  exacts [⟨s₀, t, tT, S, .inl (.inl h)⟩, ⟨s₀, t, tT, S, .inl (.inr h.left)⟩, ⟨s₀, t, tT, S, .inr h⟩]

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareSmall` at the first last step. -/
theorem over_or_bareSmall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareSmall r α c b b' l l' s T := by
  have left := fun T' => over_or_bareLeft (T := T') D n8 hF hH hN hJ card K
  have small := fun s₀ t => over_or_stepSmall (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE small
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | h⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · refine (small s₀ t S h (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨h.two, h.quiet, h.two_colours D n8 card⟩⟩

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesSmall` at the first last step, up to a time `T₁` that is `bareEpochs` after `s`. -/
theorem over_or_huesSmall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ T₁ ≤ T, r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T₁ ∧ HuesSmall r α c e b b' l l' J N s T₁ := by
  have left := fun T' => over_or_huesLeft (T := T') D n8 hF hH hN hJ K
  have small := fun s₀ t => over_or_stepSmall (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left ⊢
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE small
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, (h | h) | h⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨T₁, T1, hE₁, s₀, t, tT, S, .inl h⟩
  · exact (small s₀ t S h (epochs_earlier tT hE₂)).imp id fun h => ⟨T₁, T1, hE₁, s₀, t, tT, S, .inr (.inl h)⟩
  · exact .inr ⟨T₁, T1, hE₁, s₀, t, tT, S, .inr (.inr h)⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`, two colours. -/
theorem start_or_bareSmall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareSmall r α c b b' l l' 0 T := by
  have left := over_or_bareSmall D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- **The same from the start of a run** in a frame with no leader outside at time `0`, any palette. -/
theorem start_or_huesSmall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ T₁ ≤ T, r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T₁ ∧ HuesSmall r α c e b b' l l' J N 0 T₁ := by
  have left := over_or_huesSmall D n8 hF hH hN hJ
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left ⊢
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE left
  exact left hE

end SevenLastStepLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
