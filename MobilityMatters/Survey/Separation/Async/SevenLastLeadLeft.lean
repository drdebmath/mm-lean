module

public import MobilityMatters.Survey.Separation.Async.SevenLastStepLeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`: a last step of a leader with both leaders home, a forbidden place

Hub task 7830, after 7825 (`SevenLastStepLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: `LeadLeft` becomes smaller, it is not closed.**

`SevenLastStepLeft.StepSmall` is a state at the first last step `t` after a rest, with two or more old targets of followers and no call: **(L)** both leaders are on their base columns with their targets, a leader makes the
last step, and `LeadLeft` holds; or **(W)** one leader is strictly inside while the other one makes the last step, and the followers have two colours or more.  `LeadLeft` has three cases: (1) all targets are allowed (`Fit`)
and a *place* is not; (2) a target is forbidden and there are no two followers `k`, `j` as `SevenLastTwoOld.over_of_forbidden` needs them; (3) a target is forbidden, one is `3/4` or more below its row, and the followers
outside `offRows` (those with a target within `1/4` of its row) have one colour.

## Results

1. **Case (1) is closed, any palette** (`over_of_places`): the start is over in time.
2. **Case (2) is smaller**: `j` always exists, since in each half some follower is outside `offRows` (`half_near`); and the colours of both leaders occur among the followers, since otherwise some follower rests on its row
   (`rest_ex`).  So what is left is: both colours are `Present`, and every follower outside `offRows` that rests on its row is `First` beside `offRows`.
3. **Kind (W) is over in time if two followers outside `offRows` have different colours** (`within_hues`).  What is left (`WithinBad`): all followers outside `offRows` have one colour, as in case (3).
4. **The reductions with the smaller residual**: `over_or_bareBad`, `start_or_bareBad` (two colours) and `over_or_huesBad`, `start_or_huesBad` (any palette).

## Why

* **Case (1).**  In a final view at most one follower `f` has a forbidden place: the caller of the leader that looks, under the colour that it takes for its own (`one_forbidden`).  `SevenHaltSix.Held` is an invariant of the
  heights of the followers.  It still holds if `f` is only within `1/4` of its row and all others are `Fit` (`Nearly`, `held_nearly`): two followers beside `f` call no leader (`free_two`, `n ≥ 8`), so they stay exactly on
  their rows and fix the level that every robot reads.  Then `SevenHaltSix.Hold.pair_end` ends the start (`over_of_nearly`).  It does not matter whether `f` looks on its way.
* **Kind (W).**  No follower has the colour of a leader (`Midway`).  In each half a follower rests on its row, `k` and `j`; `h`, outside `offRows`, has another colour than `k`; `f` has an old target.  Then `k` and `j` rest for
  ever and `h` stays within `1/4` of its row (`Stands.next`): a follower moves only if it takes a foreign colour for its own, and it is then near the row of that colour (`hues_call`); while `l'` is strictly inside nobody is
  called (`hues_inside`).  All good views are final and have the level `X` (`hues_final`), and the followers are never on one height, because of `h` and `k`.  When `f` has landed it is below its row, or `3/4` or more from it, for
  ever (`Away`).  A follower below its row calls only the leader of its own half, so the leader of the other half is blind (`hues_blind`), and `SevenLastStepLeft.dark_ends` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn` (*Duo*, a frame at the start, and the start is not over up to `T`).  *Bounds* are `hF : IsFrame`
(a frame at the start; part of *Open*), `hH : Low` (at the start no leader is more than `H` over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, `κ` the number of colours.  *Rested* is `K : LooseOrder` and
`still` (all rest) at `s₀`, `st : s₀ ≤ t`, and `first` (no last step from `s₀` on before `t`).  *Home* is `home`: both leaders are on their base columns with their targets at `t`.  *Read* is `hp`, `hI`: the leader `p` has a final view of the
level `X` at `t`.  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `free_two` | one configuration: `Team`, `8 ≤ n`, `n` even | PROVED |
| `quarter_mix`, `row_shift`, `row_apart`, `not_near` | numbers and rows; `row_apart`: `d` is a colour of the palette and not that of `i` | PROVED |
| `held_nearly` | `Team`, `Cells`, `n` even, `g ≠ g'` two followers outside `M` that call no leader, `hcol` (followers of two colours) | PROVED |
| `one_forbidden` | `Team`, `n` even, *Read* (one view), two followers with forbidden places | PROVED: they are equal |
| `over_of_nearly` | *Duo*, `6 ≤ n`, `hF`, `hH`, `hN`, `hJ : R + 3κ + 3 ≤ J(δ/α)`, `hP : Present`, `hb` (*Home*, leaders' targets at most `R` above `Ξ`), `g ≠ g'` followers outside `M` that call no leader, `near` (all places and targets of followers within `1/4` of the rows under `Ξ`), `fit` (allowed outside `M`), Epochs: `haltEpochs` | PROVED, over time |
| **`over_of_places`** (case 1) | *Duo*, `8 ≤ n`, Bounds, *Home*, *Read*, `fit` (all targets of followers allowed), `pres : Present`, Epochs: `haltEpochs` | PROVED, over time |
| `hues_call`, `no_signal`, `hues_final`, `hues_inside`, `hues_blind` | one configuration: `Team`, `n` even (not `hues_blind`), and as stated: `ab` (no follower has the colour of a leader; not `no_signal`, `hues_inside`), `k`, `j` on their rows, `h`, places of the leaders, one look or view | PROVED |
| `two_bases`, `rim_final` | *Duo*; *Open*, `6 ≤ n`, `fin` (good views of `l'` are final), `l'` not inside, one look | PROVED |
| `Coloured.ab`, `Stands.final`, `Stands.inside_look`, `Stands.foll_look`, `Stands.next`, `Stands.low_next`, `Away.next` | `Coloured` (*Open*, `8 ≤ n`, `Absent`: no follower has a leader's colour, and `k`, `j`, `h`, `f`), `Stands` at `t` (not `Coloured.ab`), `t ≤ T` (not `Coloured.ab`, `Stands.final`) | PROVED |
| `Stands.ends` | `Coloured`, `Stands` at `t`, `aim` (the target of `f` is below its row), Bounds, Epochs: `1 + darkEpochs` | PROVED |
| **`within_hues`** (W) | *Open*, `8 ≤ n`, Bounds, Rested, `inside` (`l'` strictly inside), `Mw : Midway` at the level `X`, `hues` (two followers outside `offRows` have different colours), `hf`, `old` (one old target), Epochs: `monoEpochs` | PROVED, the run cannot stay open |
| `half_near` | *Open*, `8 ≤ n`, `hH`, `hN`, Rested, `sink` (no target of a follower is above its place), `Team`, *Read*, Epochs: `outEpochs` | PROVED |
| `rest_ex` | *Open*, `8 ≤ n`, `hH`, `hN`, Rested, `Team`, `hP` (not `Present`), *Read*, Epochs: `outEpochs` | PROVED |
| **`over_or_leadBad`** (L) | *Duo*, `8 ≤ n`, Bounds, `S : Stop`, `two` (two old targets), *Home*, `St : LeadStep`, Epochs: `stepEpochs` | PROVED, over time; `LeadBad` is OPEN |
| **`over_or_stepBad`** | *Duo*, `8 ≤ n`, Bounds, `S : Stop`, `h : StepLeft`, Epochs: `stepEpochs` | PROVED, over time; `StepBad` is OPEN |
| `StepBad.two_colours` | `StepBad`, *Duo*, `8 ≤ n`, `card` (two colours) | PROVED |
| **`over_or_bareBad`**, **`start_or_bareBad`** | *Duo*, `8 ≤ n`, Bounds, `card`; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); Epochs: `bareEpochs + stepEpochs` | PROVED, over time; `BareBad` is OPEN |
| **`over_or_huesBad`**, **`start_or_huesBad`** | the same without `card` | PROVED, over time; `HuesBad` is OPEN |
| `LeadBad.left`, `StepBad.small`, `BareBad.small`, `HuesBad.small` | the smaller residual | PROVED: it is part of the old one |
| `Nearly`, `Coloured`, `Stands`, `Away`, `LeadBad`, `WithinBad`, `StepBad`, `BareBad`, `HuesBad` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`LeadBad`**, kind (L) with a forbidden target.  Its two cases: (2) the colours of both leaders occur among the followers, and every follower outside `offRows` that rests on its row is `First` beside `offRows` (by hand, not in Lean: at most two
  followers are `First`, so the others are under way, off their rows, or in `offRows`); (3) a target is `3/4` or more below its row, and all followers outside `offRows` have one colour.  Both are open with two colours as well.
* **`WithinBad`**, kind (W) with three or more colours, when the followers have two or more colours and all followers outside `offRows` have one colour.
* Whether `LeadBad`, `WithinBad`, or the closed cases, occur at a first last step after a rest.  No run that reaches one of them, and none that is never over, is given here.  That the residual is strictly smaller than the old one is
  not proved.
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

namespace SevenLastLeadLeft

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo Turn)
open SevenOver (HomeX)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of ne_of)
open SevenHaltSix (Fit Held AtHome)
open SevenLastFalls (gap_eq)
open SevenSeenService (halfOf mem_half)
open SevenLastPending (Present TwoHues)
open SevenLooseInner (LastStep LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastJoined (Stop TwoPending LeadStep Astray Within)
open SevenLastStepLeft (Mono LeadLeft StepSmall BareSmall HuesSmall stepEpochs over_or_leadLeft over_or_stepSmall half_two)

/-! ## Some followers are only near their rows -/

section static

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ} {f g g' : Fin n} {M : Finset (Fin n)}

/-- An even team of at least eight robots has a follower other than two given robots that is the caller of no leader. -/
theorem free_two (h : Team x col e) (n8 : 8 ≤ n) (ho : ¬ Odd n) (i j : Fin n) :
    ∃ f, f ≠ i ∧ f ≠ j ∧ Foll n (x f).1 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p f := by
  obtain ⟨l, hl⟩ := h.lead_ex ((base_even ho).2 (.inl rfl))
  obtain ⟨l', hl'⟩ := h.lead_ex ((base_even ho).2 (.inr rfl))
  -- the callers of one leader are one follower at most
  have one : ∀ {β p}, Leads x β p → ∃ c, ∀ f, Caller col x β p f → f = c := fun {β p} hp => by
    by_cases hc : ∃ c, Caller col x β p c
    · obtain ⟨c, hc⟩ := hc
      exact ⟨c, fun f hf => h.caller_one ho hp.1 hf hc⟩
    · exact ⟨i, fun f hf => absurd ⟨f, hf⟩ hc⟩
  obtain ⟨c, hc⟩ := one hl
  obtain ⟨c', hc'⟩ := one hl'
  obtain ⟨p, hp⟩ : ∃ p, p ∉ ({i, j, c, c', l, l'} : Finset (Fin n)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ {i, j, c, c', l, l'} := fun p _ => hcon p
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_six
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨p, p1, p2, (h.foll_or p).resolve_right ?_, fun β q hq hC => ?_⟩
  · rintro ⟨β, hb⟩
    rcases (base_even ho).1 hb.1 with rfl | rfl
    · exact p5 (h.lead_one hb hl)
    · exact p6 (h.lead_one hb hl')
  · rcases (base_even ho).1 hq.1 with rfl | rfl
    · obtain rfl := h.lead_one hq hl
      exact p3 (hc p hC)
    · obtain rfl := h.lead_one hq hl'
      exact p4 (hc' p hC)

/-- The height `v` above its row is at most `1/4`, and it is allowed (`Fit`) if the follower is not in `M`. -/
def Nearly (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (f : Fin n) (v : ℝ) : Prop := |v| ≤ 1 / 4 ∧ (f ∉ M → Fit col x f v)

theorem quarter_mix {v d s : ℝ} (hv : |v| ≤ 1 / 4) (hd : |d| ≤ 1 / 4) (s0 : 0 ≤ s) (s1 : s ≤ 1) : |v + s * (d - v)| ≤ 1 / 4 := by
  obtain ⟨p1, p2⟩ := abs_le.1 hv
  obtain ⟨p3, p4⟩ := abs_le.1 hd
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- **Followers at forbidden heights do no harm** if they are within `1/4` of their rows: two followers `g`, `g'` outside `M` that call no leader stay on their rows and fix the level that every robot reads. -/
theorem held_nearly (h₀ : Team x₀ col e) (hc₀ : Cells x₀ e) (ho : ¬ Odd n) (gM : g ∉ M) (gM' : g' ∉ M) (ne : g ≠ g') (hg : Foll n (x₀ g).1) (hg' : Foll n (x₀ g').1)
    (nc : ∀ β p, Leads x₀ β p → ¬ Caller col x₀ β p g) (nc' : ∀ β p, Leads x₀ β p → ¬ Caller col x₀ β p g')
    (hcol : ∃ f g, Foll n (x₀ f).1 ∧ Foll n (x₀ g).1 ∧ col f ≠ col g) : Held col e Ξ (Nearly M col x₀) := by
  have fr : ∀ {x}, AtHome col e Ξ (Nearly M col x₀) x → ∀ k, k ∉ M → Foll n (x₀ k).1 → (∀ β p, Leads x₀ β p → ¬ Caller col x₀ β p k) →
      Foll n (x k).1 ∧ gap col x Ξ k = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p k := fun A k kM hk nk => by
    have hk' := (h₀.same_foll A.team).2 hk
    exact ⟨hk', ((A.fits k hk').2 kM).free nk, fun β p hp hc => nk β p ((h₀.same_lead A.team).1 hp) (A.team.same_caller h₀ hc)⟩
  refine ⟨fun h => h.1, fun h h' s0 s1 => ⟨quarter_mix h.1 h'.1 s0 s1, fun hM => (h.2 hM).mix (h'.2 hM) s0 s1⟩, fun A => ⟨g, (fr A g gM hg nc).1, (fr A g gM hg nc).2.1⟩, ?_, ?_, ?_⟩
  · intro x i ρ z A hi hT
    obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ Foll n (x k).1 ∧ gap col x Ξ k = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p k := by
      by_cases hgi : g = i
      · exact ⟨g', fun h => ne (hgi.trans h.symm), fr A g' gM' hg' nc'⟩
      · exact ⟨g, hgi, fr A g gM hg nc⟩
    have near := (A.fits i hi).1
    refine ⟨?_, fun hM => (SevenHaltSix.fit_look A.team ho hi hT A.home (((A.fits i hi).2 hM).same h₀ A.team) ⟨k, hki, hk⟩).same A.team h₀⟩
    rcases SevenSeenOver.foll_go A.team ho hi hT A.home near ⟨k, hki, hk⟩ with rfl | ⟨β, d, b0, b1, hz, hd⟩
    · exact near
    have e1 : z.2 - rowOf col Ξ i = gap col x Ξ i + β * (d - gap col x Ξ i) := by rw [hz]; unfold gap; ring
    rw [e1]
    refine quarter_mix near ?_ b0 b1
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [abs_of_pos]
  · intro x β p a Ξ' A hp hI
    obtain ⟨a1, a2, a3⟩ := fr A g gM hg nc
    obtain ⟨b1, b2, b3⟩ := fr A g' gM' hg' nc'
    exact SevenHaltSix.reading_kept A.team ho hp hI ne a1 b1 a2 b2 a3 b3
  · rintro x hc hK ⟨H, hH, -⟩
    obtain ⟨i, j, hi, hj, hne⟩ := hcol
    have hi' := Settle.same_inner h₀.n5 hc₀ hc (inner_of h₀ hi)
    have hj' := Settle.same_inner h₀.n5 hc₀ hc (inner_of h₀ hj)
    exact hne (SevenHaltSix.level_colour (hK i hi').1 (hK j hj').1 ((hH i hi').trans (hH j hj').symm))

end static

/-! ## Views when no follower has the colour of a leader -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X : ℝ} {p q l k j i h : Fin n} {z : ℝ × ℝ} {d : Fin m}

theorem row_shift (X Y : ℝ) (i : Fin n) : rowOf col Y i - rowOf col X i = Y - X := by unfold rowOf row; ring

/-- The rows of two colours are at least `1` apart. -/
theorem row_apart (hd : d ∈ palette col) (ne : d ≠ col i) : 1 ≤ |row X (rk (palette col) d) - rowOf col X i| := by
  have e1 : row X (rk (palette col) d) - rowOf col X i = rk (palette col) (col i) - rk (palette col) d := by unfold rowOf row; ring
  rw [e1]
  rcases Nat.lt_trichotomy (rk (palette col) d) (rk (palette col) (col i)) with hlt | h | hlt
  · have : (rk (palette col) d : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast hlt
    exact le_abs.2 (.inl (by linarith))
  · exact absurd (rk_eq_of_mem hd (mem_palette col i) h) ne
  · have : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) d := by exact_mod_cast hlt
    exact le_abs.2 (.inr (by linarith))

/-- **One look of a follower while the leaders are on their base columns.**  `k` and `j` are on their rows under `X`.  A follower stays, or it goes from near the row of a foreign colour `d` to a place near this row. -/
theorem hues_call (tm : Team x col e) (ho : ¬ Odd n) (ab : ∀ β p, Leads x β p → ∀ g, Foll n (x g).1 → col g ≠ col p) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hk : Foll n (x k).1) (hj : Foll n (x j).1) (jk : j ≠ k) (ky : gap col x X k = 0) (jy : gap col x X j = 0) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z.2 = (x i).2 ∨ ∃ d ∈ palette col, d ≠ col i ∧ |(x i).2 - row X (rk (palette col) d)| ≤ 1 / 4 ∧ |z.2 - row X (rk (palette col) d)| ≤ 1 / 4 := by
  rcases SevenLastFalls.look_read tm ho hi hT home with e1 | ⟨d, X', V, β, s, b0, b1, hz, hs, hs'⟩
  · exact .inl (by rw [e1])
  obtain ⟨g, gi, hg, g0⟩ : ∃ g, g ≠ i ∧ Foll n (x g).1 ∧ gap col x X g = 0 := by
    by_cases hki : k = i
    · exact ⟨j, fun h => jk (h.trans hki.symm), hj, jy⟩
    · exact ⟨k, hki, hk, ky⟩
  have g1 : gap col x X' g = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -⟩ := (V.others g gi hg).2 h0
    exact ab β p hp g hg hc.symm
  obtain rfl : X' = X := by
    have := row_shift (col := col) X X' g
    unfold gap at g0 g1; linarith
  by_cases hd : d = col i
  · left
    have e1 : (x i).2 - row X' (rk (palette col) d) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h0
      exact ab β p hp i hi (hd.symm.trans hc.symm)
    have e2 : s = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -⟩ := hs' h0
      exact ab β p hp i hi (hd.symm.trans hc.symm)
    rw [hz, e2]; linear_combination (-β) * e1
  · refine .inr ⟨d, V.mem, hd, V.own.1, ?_⟩
    obtain ⟨u1, u2⟩ := abs_le.1 V.own.1
    obtain ⟨u3, u4⟩ := abs_le.1 hs
    rw [hz]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A leader on its base column or outside signals nobody. -/
theorem no_signal (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (h0 : 0 ≤ offs β (x p).1) (hi : Foll n (x i).1) (hio : Own β (x i).1) : x p ≠ signalFor col x β X i := fun h1 => by
  have := (SevenRowGroups.sig_point (κ := (palette col).card) (Ξ := X) tm.n5 ho hp.1 (tm.onCol hi) hio hi (rk_pos (mem_palette col i)) (rk_le _ _)).1
  rw [h1] at h0
  exact absurd h0 (not_le.2 this)

/-- **Every good view of a leader is final and has the level `X`.**  `k` and `j` are on their rows under `X`; `h` has another colour than `k` and is within `1/4` of its row; all followers are below the level; `l`, the
leader of the half of `k`, is on its base column or outside; and so is `q`, or `q` is not lower than `X - 1/3` and no follower is above its row. -/
theorem hues_final (tm : Team x col e) (ho : ¬ Odd n) (ab : ∀ β p, Leads x β p → ∀ g, Foll n (x g).1 → col g ≠ col p) (hk : Foll n (x k).1) (hj : Foll n (x j).1) (jk : j ≠ k)
    (ky : gap col x X k = 0) (jy : gap col x X j = 0) (hh : Foll n (x h).1) (hue : col h ≠ col k) (near : |gap col x X h| ≤ 1 / 4) (roof : ∀ i, Foll n (x i).1 → (x i).2 ≤ X - 1)
    (hl : Leads x b l) (hl0 : 0 ≤ offs b (x l).1) (kb : Own b (x k).1) (hq : Leads x b' q) (bases : ∀ β, Base n β → β = b ∨ β = b')
    (way : 0 ≤ offs b' (x q).1 ∨ (X - 1 / 3 ≤ (x q).2 ∧ ∀ i, Foll n (x i).1 → gap col x X i ≤ 0)) (hp : Leads x β p) (hS : SevenMixed.Snd col x p) :
    ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  have ncall : ∀ g, Foll n (x g).1 → ∀ β p, Leads x β p → ¬ Caller col x β p g := fun g hg β p hp hc => ab β p hp g hg hc.2.1
  obtain ⟨a, ha, -, X', hX | hX⟩ := hS
  swap
  · refine ⟨a, ha, ?_⟩
    have hX : InFinal n (palette col) (seenBy col x p a) X' := hX
    rwa [SevenHaltSix.reading_kept tm ho hp hX jk.symm hk hj ky jy (ncall k hk) (ncall j hj)] at hX
  have hX : InService n (palette col) (seenBy col x p a) X' := hX
  refine ⟨a, ha, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Fin m, c = fun j => if j = p then a else col j := ⟨_, rfl⟩
  have sh : seenBy col x p a = SevenLastBadInside.Shown x c 0 := by
    rw [hc]; unfold seenBy SevenLastBadInside.Shown; simp
  have cp : ∀ j, c j ∈ palette col := fun j => by
    rw [hc]; dsimp only; split_ifs
    exacts [ha, mem_palette col j]
  have cf : ∀ i, Foll n (x i).1 → c i = col i := fun i hi => by rw [hc]; exact ite_eq_right (ne_of tm hi hp)
  have hY := hX
  rw [sh] at hY
  have svc := fun i hi => SevenLastBadInside.svc_foll (cf i hi) hi hY
  simp only [add_zero] at svc
  have both : 0 ≤ offs b' (x q).1 → ∀ {i β p}, Foll n (x i).1 → Leads x β p → Own β (x i).1 → x p ≠ signalFor col x β X' i := fun hq0 {i β p} hi hp ho' => by
    refine no_signal tm ho hp ?_ hi ho'
    rcases bases β hp.1 with rfl | rfl
    · rw [tm.lead_one hp hl]; exact hl0
    · rw [tm.lead_one hp hq]; exact hq0
  have under := SevenLastInsideOld.row_under X col
  -- the level
  obtain rfl : X' = X := by
    have ek := row_shift (col := col) X X' k
    have eh := row_shift (col := col) X X' h
    have uk := under k
    unfold gap at ky
    rcases svc k hk with h1 | h1 | ⟨β', p', hp', ho', h1, -, -⟩
    · exfalso
      rcases way with hq0 | ⟨high, -⟩
      · rcases svc h hh with h2 | h2 | ⟨β', p', hp', ho', h2, -, -⟩
        · exact hue (SevenHaltSix.level_colour (Ξ := X) near (by unfold gap; rw [ky, abs_zero]; norm_num) (h2.trans h1.symm))
        · unfold gap at near
          linarith [(abs_le.1 near).1]
        · exact both hq0 hh hp' ho' h2
      · have h2 := SevenLastStepLeft.reach_le tm ho cp hq.1 (hY.2.2 b' hq.1 _ (SevenLastBadInside.Shown.mem q) hq.2)
        linarith
    · linarith
    · obtain rfl := own_unique hp'.1 hl.1 (tm.onCol hk) ho' kb
      rw [tm.lead_one hp' hl] at h1
      exact absurd h1 (no_signal tm ho hl hl0 hk kb)
  -- all followers are on their rows
  have all : ∀ i, Foll n (x i).1 → gap col x X' i = 0 := fun i hi => by
    unfold gap
    rcases svc i hi with h1 | h1 | ⟨β', p', hp', ho', h1, h2, -⟩
    · linarith [roof i hi]
    · linarith
    · rcases way with hq0 | ⟨-, low⟩
      · exact absurd h1 (both hq0 hi hp' ho')
      · have := low i hi
        unfold gap at this; linarith
  have right : ∀ z ∈ seenBy col x p a, Foll n z.1.1 → Right (palette col) X' z := by
    intro z hz hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have hF : Foll n (x i).1 := hF
    show (x i).2 = row X' (rk (palette col) (if i = p then a else col i))
    rw [ite_eq_right (ne_of tm hF hp)]
    exact sub_eq_zero.1 (all i hF)
  have zero : ∀ z ∈ seenBy col x p a, Foll n z.1.1 → off (palette col) X' z = 0 := fun z hz hF => sub_eq_zero.2 (right z hz hF)
  exact ⟨fun z hz hF => ⟨by rw [zero z hz hF, abs_zero]; norm_num, fun h1 => absurd (zero z hz hF) h1⟩,
    fun β hβ z hz hw => .inr (.inr (.inr ⟨right, .inl (hX.2.2 β hβ z hz hw)⟩))⟩

/-- **Nobody is called while the leader `q` passes**: it is strictly inside at a quiet point under `X`, not lower than `X - 1/3`; the other leader is on its base column or outside; `k`, of the half of the other leader, is
on its row under `X`, and no follower is above its row.  Any number of followers may be under way. -/
theorem hues_inside (tm : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0)
    (high : X - 1 / 3 ≤ (x q).2) (quiet : SevenRowGroups.Quiet e col b' X (x q)) (hl : Leads x b l) (hl0 : 0 ≤ offs b (x l).1) (ne : b ≠ b') (bases : ∀ β, Base n β → β = b ∨ β = b')
    (hk : Foll n (x k).1) (kb : Own b (x k).1) (ky : gap col x X k = 0) (low : ∀ i, Foll n (x i).1 → gap col x X i ≤ 0) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z.2 = (x i).2 := by
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, _, hH, _⟩ => absurd (hH b' q hq).1.1 (not_le.2 hin)
  have out : ∀ β p, Leads x β p → p ≠ q → 0 ≤ offs β (x p).1 := fun β p hp hpq => by
    rcases bases β hp.1 with rfl | rfl
    · rw [tm.lead_one hp hl]; exact hl0
    · exact absurd (tm.lead_one hp hq) hpq
  have hz := hT
  rcases SevenSeenService.foll_look tm hW hH hi hT with rfl | home | ⟨β, p, hp, hio, Y, r, k1, k2, hs, hg, -, z1, z2⟩
  · rfl
  · rw [home b' q hq, offs_base (ne_zero tm.n5 ho hq.1)] at hin; exact absurd hin (lt_irrefl _)
  obtain ⟨s1, -, -, -⟩ := SevenRowGroups.sig_point (κ := (palette col).card) (Ξ := Y) tm.n5 ho hp.1 (tm.onCol hi) hio hi k1 k2
  rw [← hs] at s1
  have hpq : p = q := by_contra fun h => absurd (out β p hp h) (not_le.2 s1)
  subst hpq
  obtain rfl : β = b' := wide_unique tm.n5 hp.1 hq.1 hp.2 hq.2
  have ki : k ≠ i := fun h' => ne (own_unique hl.1 hp.1 (tm.onCol hk) kb (h' ▸ hio))
  have hy : (x k).2 = rowOf col X k := sub_eq_zero.1 ky
  have under := SevenLastInsideOld.row_under X col
  rcases SevenLastBadInside.gate tm hW hH hi hT with rfl | ⟨c, hc1, hc2, X', gt⟩
  · rfl
  refine SevenLastInsideOld.stay_inside (f := i) tm hc ho n8 hW hq hin high quiet out (fun g gi hgf => ?_) (low i) hi hz
  have l0 := low g hgf
  unfold gap at l0 ⊢
  rcases gt with hX | hX
  · have eX : X' + (x i).2 = X := by
      have ek := row_shift (col := col) X (X' + (x i).2) k
      rcases SevenLastBadInside.svc_foll (hc2 k ki hk) hk hX with h1 | h1 | ⟨β', p', hp', ho', h1, -, -⟩
      · have h2 := SevenLastStepLeft.reach_le tm ho hc1 hq.1 (hX.2.2 β hq.1 _ (SevenLastBadInside.Shown.mem p) hq.2)
        simp only at h2
        linarith [under k]
      · linarith
      · obtain rfl := own_unique hp'.1 hl.1 (tm.onCol hk) ho' kb
        rw [tm.lead_one hp' hl] at h1
        exact absurd h1 (no_signal tm ho hl hl0 hk kb)
    have lg := under g
    rcases SevenLastBadInside.svc_foll (hc2 g gi hgf) hgf hX with h2 | h2 | ⟨-, -, -, -, -, h2, -⟩ <;> rw [eX] at h2 <;> linarith
  · have right : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 - (x i).2 = rowOf col X' f := fun f hfi hf => by
      rcases hX.2 β hq.1 _ (SevenLastBadInside.Shown.mem p) hq.2 with h1 | h1 | h1 | ⟨h2, -⟩
      · exact absurd h1.2.1 (fun h2 => by have h2 : (x p).1 = β := h2; rw [h2, offs_base (ne_zero tm.n5 ho hq.1)] at hin; exact lt_irrefl _ hin)
      · exact absurd (congrArg Prod.fst h1) (fun h2 => by have h2 : (x p).1 = β := h2; rw [h2, offs_base (ne_zero tm.n5 ho hq.1)] at hin; exact lt_irrefl _ hin)
      · exact absurd h1.1 (fun h2 => by have h2 : (x p).1 = β := h2; rw [h2, offs_base (ne_zero tm.n5 ho hq.1)] at hin; exact lt_irrefl _ hin)
      · have h3 : (x f).2 - (x i).2 = row X' (rk (palette col) (c f)) := h2 _ (SevenLastBadInside.Shown.mem f) hf
        rw [h3, hc2 f hfi hf]; rfl
    have h1 := right g gi hgf
    have h2 := right k ki hk
    have e1 := row_shift (col := col) X X' g
    have e2 := row_shift (col := col) X X' k
    linarith

/-- **One leader is blind**: `f` is in the half of the base `γ` and not on its row, and below it or `3/4` or more above it.  Then the leader of the other base has no final view of the level `X`. -/
theorem hues_blind {f : Fin n} {γ : ℝ} {a : Fin m} (tm : Team x col e) (ab : ∀ β p, Leads x β p → ∀ g, Foll n (x g).1 → col g ≠ col p) (hf : Foll n (x f).1) (hγ : Base n γ) (hO : Own γ (x f).1) (ne : γ ≠ β)
    (off : gap col x X f < 0 ∨ 3 / 4 ≤ gap col x X f) (hp : Leads x β p) : ¬ InFinal n (palette col) (seenBy col x p a) X := fun hI => by
  have h0 : gap col x X f ≠ 0 := by rcases off with h | h <;> [exact h.ne; (intro h1; linarith)]
  have near := SevenSeenInside.final_near hI (inner_of tm hf) (ne_of tm hf hp)
  rw [SevenSeenOver.lev_gap] at near
  obtain ⟨β', q, hq, hc, -, h5⟩ := final_off hI (inner_of tm hf) (ne_of tm hf hp) (SevenHaltSix.lev_ne h0)
  by_cases hqp : q = p
  · subst hqp
    obtain rfl : β' = β := wide_unique tm.n5 hq.1 hp.1 hq.2 hp.2
    rcases SevenHaltSix.towards_lev h5 with ⟨-, h⟩ | ⟨h, -⟩
    · exact ne (own_unique hγ hp.1 (tm.onCol hf) hO h)
    · rcases off with h1 | h1 <;> linarith [(abs_le.1 near).2]
  · rw [ite_eq_right hqp] at hc
    exact ab β' q hq f hf hc.symm

end view

/-! ## The state that lasts -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H R X Ξ L v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g g' h i j k : Fin w.1.n} {s₀ s t T N J : ℕ}
  {M : Finset (Fin w.1.n)}

/-- What does not change: an open run, `n ≥ 8`; no follower has the colour of a leader; `k` is a follower of the half of `b`, `j` another one, and `h` has another colour than `k`. -/
structure Coloured (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k j h f : Fin w.1.n) (T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  eight : 8 ≤ w.1.n
  absent : SevenLastAlone.Absent r α c l l'
  ik : Inner w.1.n (plc r α c 0 k).1
  ij : Inner w.1.n (plc r α c 0 j).1
  ih : Inner w.1.n (plc r α c 0 h).1
  if' : Inner w.1.n (plc r α c 0 f).1
  jk : j ≠ k
  hue : w.1.col h ≠ w.1.col k
  own : ∀ t, Own b (plc r α c t k).1

/-- **The state that lasts**: `k` and `j` rest on their rows under `X`, `h` is within `1/4` of its row with its target, all followers are below `X - 1`; `l` is on its base column or outside, place and target; and so is
`l'`, or `l'` is strictly inside, its way meets only quiet points under `X` and is not lower than `X - 1/3`, and then no follower is above its row, place and target. -/
structure Stands (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k j h : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  restk : (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k
  restj : (plc r α c t j).2 = rowOf w.1.col X j ∧ (tgt r α c t j).2 = rowOf w.1.col X j
  near : |(plc r α c t h).2 - rowOf w.1.col X h| ≤ 1 / 4 ∧ |(tgt r α c t h).2 - rowOf w.1.col X h| ≤ 1 / 4
  roof : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ X - 1 ∧ (tgt r α c t i).2 ≤ X - 1
  out : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  way : (0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∨
    (offs b' (plc r α c t l').1 < 0 ∧ SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c t l') ∧ X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2 ∧
      ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ rowOf w.1.col X i ∧ (tgt r α c t i).2 ≤ rowOf w.1.col X i)

theorem Coloured.ab (P : Coloured r α c e b b' l l' k j h f T) (tm : Team (plc r α c t) w.1.col e) :
    ∀ β p, Leads (plc r α c t) β p → ∀ g, Foll w.1.n (plc r α c t g).1 → w.1.col g ≠ w.1.col p := fun β p hp g hg => by
  have hg := P.opn.duo.inner 0 (inner_of tm hg)
  rcases P.opn.duo.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [P.absent g hg _ (.inl rfl), P.absent g hg _ (.inr rfl)]

theorem two_bases (D : Duo r α c e b b' l l') : ∀ β, Base w.1.n β → β = b ∨ β = b' := fun β hβ => by
  have ne := D.ne
  rcases (base_even D.even).1 hβ with h1 | h1 <;> rcases (base_even D.even).1 (D.lead 0).1 with h2 | h2 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h3 | h3 <;> first
    | exact .inl (h1.trans h2.symm)
    | exact .inr (h1.trans h3.symm)
    | exact absurd (h2.trans h3.symm) ne

/-- Every good view in this state is final under `X`. -/
theorem Stands.final (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p)
    (hS : SevenMixed.Snd w.1.col (plc r α c t) p) : ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  have D := P.opn.duo
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  refine hues_final tm D.even (P.ab tm) (D.inner t P.ik).foll (D.inner t P.ij).foll P.jk (sub_eq_zero.2 S.restk.1) (sub_eq_zero.2 S.restj.1) (D.inner t P.ih).foll P.hue S.near.1
    (fun i hi => (S.roof i (inner_of tm hi)).1) (D.lead t) S.out.1 (P.own t) (D.lead' t) (two_bases D) ?_ hp hS
  exact S.way.imp (fun h => h.1) fun h => ⟨h.2.2.1, fun i hi => sub_nonpos.2 (h.2.2.2.2 i (inner_of tm hi)).1⟩

/-- A leader on its base column or outside gets a target there, if its good views are final. -/
theorem rim_final (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (fin : SevenMixed.Snd w.1.col (plc r α c t) l' → ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X)
    (ht : t ≤ T) (h0 : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t l') : 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  have hT := (D.look hl).2.2
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, -, h1, -⟩ := SevenGoodForever.turn_home (b := b') D.n5 hT hH
    obtain ⟨β, b0, b1, hz⟩ := h1 (D.lead' t)
    rw [hz, SevenOver.part_fst, SevenReturns.offs_mix D.b0', offs_base D.b0']
    nlinarith
  by_cases hS : SevenMixed.Snd w.1.col (plc r α c t) l'
  · have hins := SevenLooseHalt.inside_of D hS
    have h0 := SevenHaltSix.base_of_offs D.b0' (le_antisymm (hins b' l' (D.lead' t)) h0)
    have tm := team_le D hins
    obtain ⟨a', ha, hI⟩ := fin hS
    have hout : ∀ β q, Leads (plc r α c t) β q → ¬ Outside β (plc r α c t q).1 := fun β q hq => SevenHaltSix.not_outside (ne_zero D.n5 D.even hq.1) (hins β q hq)
    obtain ⟨zt, β, -, -, e3, -, h1⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT hH (O.no_wait ht) hout ha hI (SevenLooseInner.row_ex tm (D.cells t) n6 D.even (D.lead' t) hI)
    have h2 : zt.1 = b' := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1]
    rw [e3, SevenOver.part_fst, h2, h0, sub_self, mul_zero, add_zero, offs_base D.b0']
  · exact (le_min (by norm_num) h0).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- One look of `l'` while it is strictly inside: it goes towards `(b', X)`, or level and outwards. -/
theorem Stands.inside_look (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) (ht : t ≤ T)
    (hin : offs b' (plc r α c t l').1 < 0) (quiet : SevenRowGroups.Quiet e w.1.col b' X (plc r α c t l')) (high : X - 1 / 3 ≤ (plc r α c t l').2)
    (hl : r.Looks t l') : SevenRowGroups.Calm e w.1.col b' X (plc r α c t l') (tgt r α c (t + 1) l') ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2 := by
  have O := P.opn
  have D := O.duo
  have hT := (D.look hl).2.2
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have yX : (plc r α c t k).2 ≤ X - 3 / 2 := by rw [S.restk.1]; exact SevenLastInsideOld.row_under X w.1.col k
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, _, hH, _⟩ => absurd (hH b' l' (D.lead' t)).1.1 (not_le.2 hin)
  by_cases hS : SevenMixed.Snd w.1.col (plc r α c t) l'
  · have hins := SevenLooseHalt.inside_of D hS
    have tm := team_le D hins
    obtain ⟨a', ha, hI⟩ := S.final P (D.lead' t) hS
    obtain ⟨-, -, disc, low⟩ := SevenLastInsideOld.ray_of_final tm (D.cells t) D.even (D.lead' t) (D.lead' t) hin hI
    have hout : ∀ β q, Leads (plc r α c t) β q → ¬ Outside β (plc r α c t q).1 := fun β q hq => SevenHaltSix.not_outside (ne_zero D.n5 D.even hq.1) (hins β q hq)
    obtain ⟨zt, β, b0, b1, e3, -, h1⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT hH (O.no_wait ht) hout ha hI
      (SevenLooseInner.row_ex tm (D.cells t) (by have := P.eight; omega) D.even (D.lead' t) hI)
    obtain rfl : zt = (b', X) := by
      rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · rw [h1, offs_base D.b0'] at hin; exact absurd hin (lt_irrefl _)
    rw [e3]
    refine ⟨SevenLastStepLeft.calm_part (SevenLastInsideOld.calm_to D.b0' quiet hin disc rfl (by simp only; linarith)) b0 b1, ?_⟩
    rw [SevenOver.part_snd]; exact SevenLastManyAfter.mix_up b0 b1 high (by simp only; linarith)
  · obtain ⟨W, ⟨-, W2⟩, h | ⟨h1, h2, -⟩ | ⟨-, -, h⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith) hH (O.no_wait ht) hS <;>
      have h3 := W2 k (D.inner t P.ik)
    · linarith
    · exact ⟨SevenLastOutsideOld.calm_level D.b0' D.n5 D.even (D.lead' t).1 quiet high h1 h2, by rw [h1]; exact high⟩
    · linarith

/-- **One look of a follower in this state.** -/
theorem Stands.foll_look (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (0 ≤ offs b' (plc r α c t l').1 ∧ ∃ d ∈ palette w.1.col, d ≠ w.1.col i ∧
      |(plc r α c t i).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - row X (rk (palette w.1.col) d)| ≤ 1 / 4) := by
  have O := P.opn
  have D := O.duo
  have hT := (D.look hl).2.2
  have hk := D.inner t P.ik
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, -, -, h1⟩ := SevenGoodForever.turn_home (b := 0) D.n5 hT hH
    exact .inl (by rw [h1 hi])
  by_cases o1 : 0 < offs b (plc r α c t l).1
  · exact .inl (by rw [SevenLastMono.out_stay O ht hi hT (D.lead t) o1])
  by_cases o2 : 0 < offs b' (plc r α c t l').1
  · exact .inl (by rw [SevenLastMono.out_stay O ht hi hT (D.lead' t) o2])
  have tm := SevenLastMono.team_in D (not_lt.1 o1) (not_lt.1 o2)
  have ky := sub_eq_zero.2 S.restk.1
  rcases S.way with ⟨w1, -⟩ | ⟨w1, w2, w3, -, w5⟩
  · exact (hues_call tm D.even (P.ab tm) (SevenLastMono.home_in D (le_antisymm (not_lt.1 o1) S.out.1) (le_antisymm (not_lt.1 o2) w1)) hk.foll (D.inner t P.ij).foll P.jk ky
      (sub_eq_zero.2 S.restj.1) hi.foll hT).imp id fun h => ⟨w1, h⟩
  · exact .inl (hues_inside tm (D.cells t) D.even P.eight (O.no_wait ht) (D.lead' t) w1 w3 w2.start (D.lead t) S.out.1 D.ne (two_bases D) hk.foll (P.own t) ky
      (fun i hi => sub_nonpos.2 (w5 i (inner_of tm hi)).1) hi.foll hT)

/-- Two numbers within `1/4` of two rows that are at least `1` apart. -/
theorem not_near {y A B : ℝ} (h1 : |y - A| ≤ 1 / 4) (h2 : |y - B| ≤ 1 / 4) (h3 : 1 ≤ |A - B|) : False := by
  obtain ⟨u1, u2⟩ := abs_le.1 h1
  obtain ⟨u3, u4⟩ := abs_le.1 h2
  rcases le_abs.1 h3 with h | h <;> linarith

theorem Stands.next (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) (ht : t ≤ T) : Stands r α c e b b' l l' k j h X (t + 1) := by
  have O := P.opn
  have D := O.duo
  have mu := @SevenLastManyAfter.mix_up
  have md := @SevenLastManyAfter.mix_dn
  have hr : ∀ d ∈ palette w.1.col, row X (rk (palette w.1.col) d) ≤ X - 3 / 2 := fun d hd => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) d := by exact_mod_cast rk_pos hd
    unfold row; linarith
  have rest : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ((plc r α c t i).2 = rowOf w.1.col X i ∧ (tgt r α c t i).2 = rowOf w.1.col X i) →
      (plc r α c (t + 1) i).2 = rowOf w.1.col X i ∧ (tgt r α c (t + 1) i).2 = rowOf w.1.col X i := fun i hi R => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_snd, R.1, R.2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      refine ⟨R.1, ?_⟩
      rcases S.foll_look P ht (D.inner t hi) hl with h | ⟨-, d, d1, d2, h1, -⟩
      · exact h.trans R.1
      · exact (not_near h1 (by rw [R.1, sub_self, abs_zero]; norm_num) (row_apart d1 d2)).elim
  refine ⟨rest k P.ik S.restk, rest j P.ij S.restj, ?_, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨n1, n2⟩ := S.near
    rcases D.one t h with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_snd]
      refine ⟨?_, n2⟩
      rw [abs_le] at n1 n2 ⊢
      constructor
      · linarith [mu b0 b1 (c := rowOf w.1.col X h - 1 / 4) (by linarith : _ ≤ (plc r α c t h).2) (by linarith : _ ≤ (tgt r α c t h).2)]
      · linarith [md b0 b1 (c := rowOf w.1.col X h + 1 / 4) (by linarith : (plc r α c t h).2 ≤ _) (by linarith : (tgt r α c t h).2 ≤ _)]
    · rw [e1]
      refine ⟨n1, ?_⟩
      rcases S.foll_look P ht (D.inner t P.ih) hl with h | ⟨-, d, d1, d2, h1, -⟩
      · rw [h]; exact n1
      · exact (not_near h1 n1 (row_apart d1 d2)).elim
  · have hi := D.inner t hi
    obtain ⟨u1, u2⟩ := S.roof i hi
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_snd]; exact ⟨md b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      rcases S.foll_look P ht hi hl with h | ⟨-, d, d1, -, -, h2⟩
      · rw [h]; exact u1
      · linarith [(abs_le.1 h2).2, hr d d1]
  · obtain ⟨o1, o2⟩ := S.out
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_fst, SevenReturns.offs_mix D.b0]
      exact ⟨mu b0 b1 o1 o2, o2⟩
    · rw [e1]; exact ⟨o1, rim_final O.symm (by have := P.eight; omega) (S.final P (D.lead t)) ht o1 hl⟩
  · rcases S.way with ⟨o1, o2⟩ | ⟨w1, w2, w3, w4, w5⟩
    · left
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
        exact ⟨mu b0 b1 o1 o2, o2⟩
      · rw [e1]; exact ⟨o1, rim_final O (by have := P.eight; omega) (S.final P (D.lead' t)) ht o1 hl⟩
    · have fo : ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → (plc r α c (t + 1) i).2 ≤ rowOf w.1.col X i ∧ (tgt r α c (t + 1) i).2 ≤ rowOf w.1.col X i := fun i hi => by
        have hi := D.inner t hi
        obtain ⟨u1, u2⟩ := w5 i hi
        rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2, SevenOver.part_snd]; exact ⟨md b0 b1 u1 u2, u2⟩
        · rw [e1, (S.foll_look P ht hi hl).resolve_right fun h => absurd h.1 (not_le.2 w1)]; exact ⟨u1, u1⟩
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · by_cases h0 : offs b' (plc r α c (t + 1) l').1 < 0
        · refine .inr ⟨h0, ?_, ?_, by rw [e2]; exact w4, fo⟩
          · rw [e1, e2]; exact w2.move b0 b1
          · rw [e1, SevenOver.part_snd]; exact mu b0 b1 w3 w4
        · have h0 := not_lt.1 h0
          refine .inl ⟨h0, ?_⟩
          rw [e2]
          rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0'] at h0
          by_contra h2
          linarith [SevenLastManyAfter.mix_dn' b0 b1 w1 (not_le.1 h2)]
      · obtain ⟨h1, h2⟩ := S.inside_look P ht w1 w2.start w3 hl
        exact .inr (by rw [e1]; exact ⟨w1, h1, w3, h2, by rw [← e1]; exact fo⟩)

/-- `f` rests at the height `v`, or it is `3/4` or more from the height `y`, place and target on one side. -/
def Away (r : SepERun (axesAt δ) program w.1 w.junk) (α c y v : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t f).2 = v ∧ (tgt r α c t f).2 = v) ∨ ((plc r α c t f).2 ≤ y - 3 / 4 ∧ (tgt r α c t f).2 ≤ y - 3 / 4) ∨ (y + 3 / 4 ≤ (plc r α c t f).2 ∧ y + 3 / 4 ≤ (tgt r α c t f).2)

theorem Away.next (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) (ht : t ≤ T) (F : Away r α c (rowOf w.1.col X f) v f t) :
    Away r α c (rowOf w.1.col X f) v f (t + 1) := by
  have D := P.opn.duo
  unfold Away at F ⊢
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2, SevenOver.part_snd]
    refine F.imp (fun h => ⟨?_, h.2⟩) (Or.imp (fun h => ⟨SevenLastManyAfter.mix_dn b0 b1 h.1 h.2, h.2⟩) fun h => ⟨SevenLastManyAfter.mix_up b0 b1 h.1 h.2, h.2⟩)
    rw [h.1, h.2]; ring
  · rw [e1]
    rcases S.foll_look P ht (D.inner t P.if') hl with h | ⟨-, d, d1, d2, h2, h3⟩
    · rw [h]; exact F.imp (fun h => ⟨h.1, h.1⟩) (Or.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩)
    · obtain ⟨u1, u2⟩ := abs_le.1 h2
      obtain ⟨u3, u4⟩ := abs_le.1 h3
      right
      rcases le_abs.1 (row_apart (X := X) d1 d2) with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith

/-- No follower goes under `L`. -/
theorem Stands.low_next (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) (ht : t ≤ T)
    (hL : L ≤ X - (palette w.1.col).card - 1) (F : ∀ i, Inner w.1.n (plc r α c t i).1 → L ≤ (plc r α c t i).2 ∧ L ≤ (tgt r α c t i).2) :
    ∀ i, Inner w.1.n (plc r α c (t + 1) i).1 → L ≤ (plc r α c (t + 1) i).2 ∧ L ≤ (tgt r α c (t + 1) i).2 := fun i hi => by
  have D := P.opn.duo
  have hi := D.inner t hi
  obtain ⟨h1, h2⟩ := F i hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2, SevenOver.part_snd]; exact ⟨SevenLastManyAfter.mix_up b0 b1 h1 h2, h2⟩
  · rw [e1]
    rcases S.foll_look P ht hi hl with h | ⟨-, d, -, -, -, h4⟩
    · rw [h]; exact ⟨h1, h1⟩
    · have : (rk (palette w.1.col) d : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      have h5 := (abs_le.1 h4).1
      unfold row at h5
      exact ⟨h1, by linarith⟩

/-- **This state ends the start in time**, if the target of some follower `f` is below its row. -/
theorem Stands.ends (P : Coloured r α c e b b' l l' k j h f T) (S : Stands r α c e b b' l l' k j h X t) (aim : (tgt r α c t f).2 < rowOf w.1.col X f) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + SevenLastAloneAfter.darkEpochs J N) t T) : False := by
  have O := P.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hB, hrel⟩ := O.rels hH
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨q, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E f
  have all : ∀ τ, t ≤ τ → τ ≤ T → Stands r α c e b b' l l' k j h X τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next P (by omega)
  have off : ∀ τ, q ≤ τ → τ ≤ T → Away r α c (rowOf w.1.col X f) (tgt r α c t f).2 f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨by rw [v3], by rw [v4]⟩
    | succ τ hτ ih => exact fun h => (ih (by omega)).next P (all τ (by omega) (by omega)) (by omega)
  -- the lowest place or target of a follower at `q`
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => Inner w.1.n (plc r α c 0 i).1) (fun i => min (plc r α c q i).2 (tgt r α c q i).2)
    ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, P.ik⟩⟩
  have hi := D.inner q (Finset.mem_filter.1 hi).2
  obtain ⟨L, hL⟩ : ∃ L, L = min (min (plc r α c q i).2 (tgt r α c q i).2) (X - (palette w.1.col).card - 1) := ⟨_, rfl⟩
  have L1 : L ≤ X - (palette w.1.col).card - 1 := hL ▸ min_le_right _ _
  have low : ∀ τ, q ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → L ≤ (plc r α c τ i).2 ∧ L ≤ (tgt r α c τ i).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _ g hg
      have h1 : L ≤ min (plc r α c q g).2 (tgt r α c q g).2 := by
        rw [hL]; exact (min_le_left _ _).trans (hm g (Finset.mem_filter.2 ⟨Finset.mem_univ _, D.inner 0 hg⟩))
      exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
    | succ τ hτ ih => exact fun h => (all τ (by omega) (by omega)).low_next P (by omega) L1 (ih (by omega))
  have top : ∀ p, SevenLooseBreak.Rel r α c (H + 4 * (palette w.1.col).card + 5) p q →
      (plc r α c q p).2 ≤ L + (H + 5 * (palette w.1.col).card + 5) ∧ (tgt r α c q p).2 ≤ L + (H + 5 * (palette w.1.col).card + 5) := fun p R => by
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := R i hi
    obtain ⟨⟨k1, -⟩, k3, -⟩ := R k (D.inner q P.ik)
    rw [(all q v1 (by omega)).restk.1] at k1 k3
    have uk := SevenLastInsideOld.row_under X w.1.col k
    rw [hL]
    rcases min_cases (min (plc r α c q i).2 (tgt r α c q i).2) (X - (palette w.1.col).card - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rcases min_cases (plc r α c q i).2 (tgt r α c q i).2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
    · constructor <;> linarith
  have dark : ∀ {β γ p}, Base w.1.n γ → γ ≠ β → Own γ (plc r α c 0 f).1 → (∀ τ, Leads (plc r α c τ) β p) → SevenLastAloneAfter.Dark r α c p L (rowOf w.1.col X k) k q T := fun {β γ p} hγ ne own hp => by
    refine ⟨fun τ h1 h2 => ?_, fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => (low τ h1 h2 i hi).1, fun τ h1 h2 => (all τ (by omega) h2).restk⟩
    · rintro ⟨y, hh, -⟩
      have Q := all τ (by omega) h2
      exact P.hue (SevenHaltSix.level_colour (x := plc r α c τ) (Ξ := X) Q.near.1 (by unfold gap; rw [Q.restk.1, sub_self, abs_zero]; norm_num)
        ((hh h (D.inner τ P.ih)).trans (hh k (D.inner τ P.ik)).symm))
    · have tm := team_le D (SevenLooseHalt.inside_of D hS)
      obtain ⟨a, -, hI⟩ := (all τ (by omega) h2).final P (hp τ) hS
      refine hues_blind tm (P.ab tm) (D.inner τ P.if').foll hγ (by rw [D.column τ P.if']; exact own) ne ?_ (hp τ) hI
      unfold gap
      rcases off τ h1 h2 with h | h | h
      · left; rw [h.1]; linarith
      · left; linarith [h.1]
      · right; linarith [h.1]
  have hE := epochs_earlier (by omega : q ≤ u) hE
  by_cases own : Own b (plc r α c 0 f).1
  · exact SevenLastStepLeft.dark_ends O hH hN hJ P.ik (dark (D.lead 0).1 D.ne own D.lead') (top l' (hrel q (by omega)).2) hE
  · have own' : Own b' (plc r α c 0 f).1 := by_contra fun h => D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 own h)
    exact SevenLastStepLeft.dark_ends O.symm hH.symm hN hJ P.ik (dark (D.lead' 0).1 D.ne.symm own' D.lead) (top l (hrel q (by omega)).1) hE

/-- **Kind (W), two colours outside `offRows`**: a leader is strictly inside at the last step, some follower has an old target, and two followers whose targets are within `1/4` of their rows have different colours. -/
theorem within_hues (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s₀) (still : tgt r α c s₀ = plc r α c s₀) (st : s₀ ≤ t)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (inside : offs b' (plc r α c t l').1 < 0) (Mw : SevenLastInsideOld.Midway r α c e b b' l l' X t)
    (hues : TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (hf : Inner w.1.n (plc r α c t f).1) (old : tgt r α c t f ≠ plc r α c t f)
    (hE : r.EpochsBetween (SevenLastStepLeft.monoEpochs J N) t T) : False := by
  have D := O.duo
  have E₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have E₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have tm := Mw.team
  have ht : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = rowOf w.1.col X i := fun i hi => sub_eq_zero.1 (Mw.rows i hi.foll)
  have sink := (SevenLastStepLeft.places_in O hH hN K first E₂ t st le_rfl).1.sink
  obtain ⟨ν', hν', j, hj, -, rj⟩ := half_two O n8 hH hN K still st first E₂ X
  obtain ⟨ν, hν, k, hk, -, rk'⟩ := half_two O.symm n8 hH.symm hN K.symm still st first E₂ X
  rw [Mw.rows ν (mem_half.1 hν).1, Mw.rows k (mem_half.1 hk).1] at rk'
  rw [Mw.rows ν' (mem_half.1 hν').1, Mw.rows j (mem_half.1 hj).1] at rj
  have rk' := rk'.resolve_right fun h => lt_irrefl _ h.1
  have rj := rj.resolve_right fun h => lt_irrefl _ h.1
  have ik := inner_of tm (mem_half.1 hk).1
  have ij := inner_of tm (mem_half.1 hj).1
  obtain ⟨h, hM, ih, hue⟩ : ∃ h, h ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t h).1 ∧ w.1.col h ≠ w.1.col k := by
    obtain ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, ne⟩ := hues
    by_cases hp : w.1.col p = w.1.col k
    · exact ⟨q, q1, q2, fun h => ne (hp.trans h.symm)⟩
    · exact ⟨p, p1, p2, hp⟩
  have P : Coloured r α c e b b' l l' k j h f T := ⟨O, n8, Mw.absent, D.inner 0 ik, D.inner 0 ij, D.inner 0 ih, D.inner 0 hf,
    fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hk).1) (mem_half.1 hk).2 (h ▸ (mem_half.1 hj).2)), hue, fun τ => by rw [D.column τ ik]; exact (mem_half.1 hk).2⟩
  obtain ⟨w1, w2, -⟩ := SevenLastOutsideOld.way_of_step O n8 hH hN K (congrFun still _) st first Mw inside E₂
  have le : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ rowOf w.1.col X i ∧ (tgt r α c t i).2 ≤ rowOf w.1.col X i := fun i hi => ⟨(ht i hi).le, (sink i hi).trans (ht i hi).le⟩
  have S : Stands r α c e b b' l l' k j h X t := by
    refine ⟨⟨ht k ik, by rw [rk']; exact ht k ik⟩, ⟨ht j ij, by rw [rj]; exact ht j ij⟩, ⟨by rw [ht h ih, sub_self, abs_zero]; norm_num, not_lt.1 fun h1 => hM (mem_off.2 ⟨ih, h1⟩)⟩,
      fun i hi => ?_, ?_, .inr ⟨inside, w1, Mw.high, w2, le⟩⟩
    · have := SevenLastInsideOld.row_under X w.1.col i
      obtain ⟨u1, u2⟩ := le i hi
      constructor <;> linarith
    · rw [Mw.still, Mw.home, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩
  refine S.ends P ?_ hH hN hJ E₁
  exact lt_of_le_of_ne (le f hf).2 (by rw [← ht f hf]; exact SevenLastManyTrue.height_ne D hf old)

/-! ## Case (1): a forbidden place -/

/-- **`SevenHaltSix.over_of_fit` with followers at forbidden heights.**  All leaders are on their base columns with their targets, at most `R` above `Ξ`; followers have the colours of both leaders; places and targets
of all followers are within `1/4` of their rows, and allowed outside `M`; two followers outside `M` call no leader.  Then the start is over in time. -/
theorem over_of_nearly (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : R + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α)) (hP : Present r α c l l')
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β ∧ (tgt r α c t p).2 ≤ Ξ + R)
    (gM : g ∉ M) (gM' : g' ∉ M) (ne : g ≠ g') (hg : Inner w.1.n (plc r α c t g).1) (hg' : Inner w.1.n (plc r α c t g').1)
    (nc : ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p g) (nc' : ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p g')
    (near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4)
    (fit : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧ Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (hE : r.EpochsBetween (SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have pres : ∀ i, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col i := fun i => by
    rcases tm.foll_or i with hi | ⟨β, hi⟩
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨f, h1, h2⟩ := hP i ((D.third hi).imp And.right And.right)
      exact ⟨f, (D.inner t h1).foll, h2⟩
  have hcol : ∃ f g, Foll w.1.n (plc r α c t f).1 ∧ Foll w.1.n (plc r α c t g).1 ∧ w.1.col f ≠ w.1.col g := by
    obtain ⟨i, j, hij⟩ := D.two
    obtain ⟨f, f1, f2⟩ := pres i
    obtain ⟨g, g1, g2⟩ := pres j
    exact ⟨f, g, f1, g1, by rw [f2, g2]; exact hij⟩
  obtain ⟨m1, m2, m3⟩ := hb b l (D.lead t)
  obtain ⟨m1', m2', m3'⟩ := hb b' l' (D.lead' t)
  have C := SevenHaltSix.hold_of O hn hH hN (held_nearly (Ξ := Ξ) (M := M) tm (D.cells t) D.even gM gM' ne hg.foll hg'.foll nc nc' hcol)
    (fun i hi => ⟨⟨(near i hi).1, fun h => (fit i h hi).1⟩, ⟨(near i hi).2, fun h => (fit i h hi).2⟩⟩) (SevenHaltSix.rim_base D.b0 m1 m2) (SevenHaltSix.rim_base D.b0' m1' m2')
  refine C.pair_end hP (J + J) J J t rfl le_rfl (by linarith) (by linarith) (epochs_fewer hE ?_)
  unfold SevenHaltSix.haltEpochs
  nlinarith

/-- **In a final view at most one follower has a forbidden place**: the one that calls the leader that looks, under the colour that this leader takes for its own. -/
theorem one_forbidden {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β X : ℝ} {p i j : Fin n} {a : Fin m} (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p)
    (hI : InFinal n (palette col) (seenBy col x p a) X) (hi : Foll n (x i).1) (hj : Foll n (x j).1) (bi : ¬ Fit col x i (gap col x X i)) (bj : ¬ Fit col x j (gap col x X j)) : i = j := by
  have key : ∀ i, Foll n (x i).1 → ¬ Fit col x i (gap col x X i) → col i = a ∧ ∀ k, Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β| := by
    intro i hi bad
    have h0 : gap col x X i ≠ 0 := fun h => bad (by rw [h]; exact .zero)
    have near := SevenSeenInside.final_near hI (inner_of tm hi) (ne_of tm hi hp)
    rw [SevenSeenOver.lev_gap] at near
    obtain ⟨β', q, hq, hc, h4, h5⟩ := final_off hI (inner_of tm hi) (ne_of tm hi hp) (SevenHaltSix.lev_ne h0)
    by_cases hqp : q = p
    · subst hqp
      obtain rfl : β' = β := wide_unique tm.n5 hq.1 hp.1 hq.2 hp.2
      rw [ite_eq_left rfl] at hc
      exact ⟨hc.symm, fun k hk => h4 k (ne_of tm hk hp) (inner_of tm hk)⟩
    · rw [ite_eq_right hqp] at hc
      exact absurd ⟨near, fun _ => ⟨β', q, hq, ⟨hi, hc.symm, fun k hk hkc => h4 k (ne_of tm hk hp) (inner_of tm hk) (hkc.trans hc)⟩, SevenHaltSix.towards_lev h5⟩⟩ bad
  obtain ⟨c1, d1⟩ := key i hi bi
  obtain ⟨c2, d2⟩ := key j hj bj
  exact SevenLastManyLeader.closest_one tm ho hp.1 hi hj (d1 j hj (c2.trans c1.symm)) (d2 i hi (c1.trans c2.symm))

/-- **Case (1) of `LeadLeft` is closed, any palette**: all leaders are on their base columns with their targets, a leader reads `X` in a final view, all targets of followers are allowed, and the colours of both
leaders occur among the followers.  The places may be forbidden.  Then the start is over in time. -/
theorem over_of_places {β : ℝ} {p : Fin w.1.n} {a : Fin w.1.m} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hp : Leads (plc r α c t) β p)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X)
    (fit : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) (pres : Present r α c l l')
    (hE : r.EpochsBetween (SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨-, hR⟩ := O.rels hH
  have tm := team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    have := SevenSeenInside.final_near hI hi (ne_of tm hi.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
  -- one follower at most has a forbidden place
  obtain ⟨f, hf⟩ : ∃ f, ∀ i, Inner w.1.n (plc r α c t i).1 → ¬ Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) → i = f := by
    by_cases h : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f)
    · obtain ⟨f, hf, bad⟩ := h
      exact ⟨f, fun i hi bi => one_forbidden tm D.even hp hI hi.foll hf.foll bi bad⟩
    · exact ⟨l, fun i hi bi => absurd ⟨i, hi, bi⟩ h⟩
  obtain ⟨g, gf, -, hg, nc⟩ := free_two tm n8 D.even f f
  obtain ⟨g', gf', gg, hg', nc'⟩ := free_two tm n8 D.even f g
  have ig := inner_of tm hg
  refine hO (over_of_nearly (M := {f}) (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) D (by omega) hF hH hN (by linarith) pres (fun β p hp => ⟨(home β p hp).1, (home β p hp).2, ?_⟩)
    (by simpa using gf) (by simpa using gf') (Ne.symm gg) ig (inner_of tm hg') nc nc' (fun i hi => ⟨near i hi, (fit i hi).1⟩)
    (fun i hi hi' => ⟨by_contra fun h => hi (Finset.mem_singleton.2 (hf i hi' h)), fit i hi'⟩) hE)
  have h1 := (abs_le.1 (near g ig)).2
  rw [gap_eq] at h1
  have r0 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have := hR t (epochs_le hE)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [(this.1 g ig).2.1]
  · linarith [(this.2 g ig).2.1]

/-! ## The smaller residual -/

/-- **What is left of `LeadLeft`**: a leader reads `X`, the followers are not `Mono`, some target of a follower is forbidden (`Fit`), in each half some follower is outside `offRows`, and one of these is true.
1. The colours of both leaders occur among the followers, and every follower outside `offRows` that rests on its row is `First` beside `offRows`.
2. Some target is `3/4` or more below its row, and all followers outside `offRows` have one colour. -/
def LeadBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
    (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧
    ((Present r α c l l' ∧ ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
        SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
      (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))

/-- It is part of `LeadLeft`. -/
theorem LeadBad.left (h : LeadBad r α c b b' l l' t) : LeadLeft r α c l l' t := by
  obtain ⟨h1, X, h2, h3, -, -, h4⟩ := h
  refine ⟨h1, X, h2, .inr ⟨h3, h4.imp (fun ⟨_, h⟩ => ?_) id⟩⟩
  rintro ⟨k, -, k1, k2, k3, k4, k5, -⟩
  exact k5 (h k k1 k2 k3 k4)

/-- **In each half some follower is outside `offRows`** at the first last step after a rest, if a leader has a final view and both leaders are home. -/
theorem half_near {β : ℝ} {p : Fin w.1.n} {a : Fin w.1.m} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s₀) (still : tgt r α c s₀ = plc r α c s₀) (st : s₀ ≤ t)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (sink : SevenLoosePending.AllSink r α c t) (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) : ∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t := by
  have near : ∀ i, Foll w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    have := SevenSeenInside.final_near hI (inner_of tm hi) (ne_of tm hi hp)
    rwa [SevenSeenOver.lev_gap] at this
  obtain ⟨ν, hν, k, hk, -, h⟩ := half_two O n8 hH hN K still st first hE X
  refine ⟨k, hk, fun hM => absurd (mem_off.1 hM).2 (not_lt.2 ?_)⟩
  have h1 := near k (mem_half.1 hk).1
  have h2 := (abs_le.1 (near ν (mem_half.1 hν).1)).1
  have h3 := (abs_le.1 h1).2
  have h4 := sink k (inner_of tm (mem_half.1 hk).1)
  rcases h with h | ⟨-, h⟩
  · rw [h]; exact h1
  · unfold gap at h h2 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **If no follower has the colour of a leader, some follower rests on its row** at the first last step after a rest: in a final view at most one follower is off its row, and in a half without it `half_two` gives one. -/
theorem rest_ex {β : ℝ} {p : Fin w.1.n} {a : Fin w.1.m} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s₀) (still : tgt r α c s₀ = plc r α c s₀) (st : s₀ ≤ t)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (tm : Team (plc r α c t) w.1.col e) (hP : ¬ Present r α c l l') (hp : Leads (plc r α c t) β p)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    ∃ k, Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ gap w.1.col (plc r α c t) X k = 0 := by
  have D := O.duo
  have ab := SevenHaltSix.absent_both D tm hP
  have bad : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i ≠ 0 → ¬ Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i hi h0 h => by
    obtain ⟨β, q, hq, hc, -⟩ := h.2 h0
    exact ab β q hq i hi hc.2.1
  -- a half with all followers on their rows
  have half : ∀ {ν k}, gap w.1.col (plc r α c t) X ν = 0 → gap w.1.col (plc r α c t) X k = 0 → Foll w.1.n (plc r α c t k).1 → (tgt r α c t k = plc r α c t k ∨
      (gap w.1.col (plc r α c t) X ν < gap w.1.col (plc r α c t) X k ∧ gap w.1.col (plc r α c t) X ν ≤ (tgt r α c t k).2 - rowOf w.1.col X k)) →
      ∃ k, Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ gap w.1.col (plc r α c t) X k = 0 := fun {ν k} h1 h2 hk h =>
    ⟨k, inner_of tm hk, h.resolve_right fun h => by rw [h1, h2] at h; exact lt_irrefl _ h.1, h2⟩
  obtain ⟨ν', hν', k', hk', -, h'⟩ := half_two O n8 hH hN K still st first hE X
  obtain ⟨ν, hν, k, hk, -, h⟩ := half_two O.symm n8 hH.symm hN K.symm still st first hE X
  have m1 := mem_half.1 hν
  have m2 := mem_half.1 hk
  have m1' := mem_half.1 hν'
  have m2' := mem_half.1 hk'
  by_cases z : gap w.1.col (plc r α c t) X ν = 0 ∧ gap w.1.col (plc r α c t) X k = 0
  · exact half z.1 z.2 m2.1 h
  obtain ⟨f, f1, f2, f0⟩ : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ Own b (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f ≠ 0 := by
    by_cases h1 : gap w.1.col (plc r α c t) X ν = 0
    · exact ⟨k, m2.1, m2.2, fun h2 => z ⟨h1, h2⟩⟩
    · exact ⟨ν, m1.1, m1.2, h1⟩
  have zero : ∀ i, Foll w.1.n (plc r α c t i).1 → Own b' (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 := fun i hi io => by
    by_contra h0
    obtain rfl := one_forbidden tm D.even hp hI hi f1 (bad i hi h0) (bad f f1 f0)
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi) f2 io)
  exact half (zero ν' m1'.1 m1'.2) (zero k' m2'.1 m2'.2) m2'.1 h'

/-- **Kind (L), any palette**, with case (1) closed: the start is over in time, or `LeadBad` holds. -/
theorem over_or_leadBad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t)
    (hE : r.EpochsBetween (stepEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadBad r α c b b' l l' t := by
  refine or_iff_not_imp_left.2 fun hO => ?_
  obtain ⟨mono, X, ⟨β, p, a, hp, ha, hI⟩, h⟩ := (over_or_leadLeft D n8 hF hH hN hJ S two home St hE).resolve_left hO
  have E₁ : r.EpochsBetween (SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer hE (by unfold stepEpochs; omega)
  have E₂ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold stepEpochs SevenLastStepLeft.monoEpochs; omega)
  rcases h with ⟨fit, pres, -⟩ | ⟨bad, h⟩
  · exact absurd (over_of_places D n8 hF hH hN hJ home hp hI fit pres E₁) hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨k', hk', kM'⟩ := half_near O n8 hH hN S.begins S.rest (S.root.trans S.late) S.first S.loose.sink tm hp hI E₂
  obtain ⟨k, hk, kM⟩ := half_near O.symm n8 hH.symm hN S.begins.symm S.rest (S.root.trans S.late) S.first S.loose.sink tm hp hI E₂
  refine ⟨mono, X, ⟨β, p, a, hp, ha, hI⟩, bad, ⟨k, hk, kM⟩, ⟨k', hk', kM'⟩, ?_⟩
  have ne : k ≠ k' := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hk).1) (mem_half.1 hk).2 (h ▸ (mem_half.1 hk').2))
  refine h.imp (fun h => ?_) id
  have free : ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i → gap w.1.col (plc r α c t) X i = 0 →
      SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) i := fun i iM hi rest i0 => by_contra fun nF => h (by
    by_cases hki : k = i
    · exact ⟨i, k', iM, hi, rest, i0, nF, kM', inner_of tm (mem_half.1 hk').1, fun h => ne (hki.trans h.symm)⟩
    · exact ⟨i, k, iM, hi, rest, i0, nF, kM, inner_of tm (mem_half.1 hk).1, hki⟩)
  refine ⟨by_contra fun hP => ?_, free⟩
  obtain ⟨i, hi, rest, i0⟩ := rest_ex O n8 hH hN S.begins S.rest (S.root.trans S.late) S.first tm hP hp hI E₂
  obtain ⟨β', q, hq, hc, -⟩ := free i (fun hM => by
    have := (mem_off.1 hM).2
    rw [rest] at this
    unfold gap at i0
    rw [i0, abs_zero] at this; linarith) hi rest i0
  exact SevenHaltSix.absent_both D tm hP β' q hq i hi.foll hc.symm

/-! ## The reductions with the smaller residual -/

open SevenLastOutsideOld (RestRooted)
open SevenLastBareJoin (StepLeft HomeSmall CrowdLeft bareEpochs over_or_bareLeft over_or_huesLeft)

/-- **What is left of kind (W)**: `Within`, the followers have two colours or more, and under the level `X` of the last step all followers outside `offRows` have one colour.  So each follower of another colour has an old
target more than `1/4` below its row. -/
def WithinBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  Within r α c e b b' l l' t ∧ (∃ i j, Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col i ≠ w.1.col j) ∧
    ∃ X, SevenLastInsideOld.Midway r α c e b b' l l' X t ∧ ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)

/-- **What is left of `StepLeft`**: `StepSmall` with `WithinBad` in the place of `Within`, and `LeadBad` in the place of `LeadLeft`. -/
structure StepBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  two : TwoPending r α c t
  quiet : ∀ g, ¬ SevenLooseCut.Called r α c t g
  kind : (WithinBad r α c e b b' l l' t ∨ WithinBad r α c e b' b l' l t) ∨
    ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧ LeadBad r α c b b' l l' t)

/-- It is part of `StepSmall`. -/
theorem StepBad.small (h : StepBad r α c e b b' l l' t) : StepSmall r α c e b b' l l' t :=
  ⟨h.two, h.quiet, h.kind.imp (fun k => k.elim (fun k => ⟨.inl k.1, k.2.1⟩) fun k => ⟨.inr k.1, k.2.1⟩) fun k => ⟨k.1, k.2.1, k.2.2.left⟩⟩

/-- **With two colours** only the second kind is left, and the colours of both leaders occur among the followers. -/
theorem StepBad.two_colours (h : StepBad r α c e b b' l l' t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) :
    (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧ LeadBad r α c b b' l l' t ∧ Present r α c l l' := by
  obtain ⟨home, St, -, pres⟩ := h.small.two_colours D n8 card
  rcases h.kind with (⟨h, ⟨i, j, hi, hj, ne⟩, -⟩ | ⟨h, ⟨i, j, hi, hj, ne⟩, -⟩) | ⟨-, -, L⟩
  · obtain ⟨X, a, -, -, H⟩ := SevenLastBareJoin.within_two D (by omega) card h
    exact absurd ((H i hi).1.trans (H j hj).1.symm) ne
  · obtain ⟨X, a, -, -, H⟩ := SevenLastBareJoin.within_two D.symm (by omega) card h
    exact absurd ((H i hi).1.trans (H j hj).1.symm) ne
  · exact ⟨home, St, L, pres⟩

/-- **`StepLeft` at the first last step, any palette**: the start is over in time, or `StepBad` holds. -/
theorem over_or_stepBad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Stop r α c b b' l l' s₀ s t)
    (h : StepLeft r α c e b b' l l' t) (hE : r.EpochsBetween (stepEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ StepBad r α c e b b' l l' t := by
  refine or_iff_not_imp_left.2 fun hO => ⟨h.two, h.quiet, ?_⟩
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨f, -, -, hf, -, old, -⟩ := h.two
  have E₁ : r.EpochsBetween (SevenLastStepLeft.monoEpochs J N) t T := epochs_fewer hE (Nat.le_add_right _ _)
  refine ((over_or_stepSmall D n8 hF hH hN hJ S h hE).resolve_left hO).kind.imp (fun ⟨k, hues⟩ => k.imp (fun k => ⟨k, hues, ?_⟩) fun k => ⟨k, hues, ?_⟩) fun k => ⟨k.1, k.2.1, (over_or_leadBad D n8 hF hH hN hJ S h.two k.1 k.2.1 hE).resolve_left hO⟩
  · obtain ⟨X, Mw⟩ := k.midway
    exact ⟨X, Mw, fun two => within_hues O n8 hH hN hJ S.begins S.rest (S.root.trans S.late) S.first k.inside Mw two hf old E₁⟩
  · obtain ⟨X, Mw⟩ := k.midway
    exact ⟨X, Mw, fun two => within_hues O.symm n8 hH.symm hN hJ S.begins.symm S.rest (S.root.trans S.late) S.first k.inside Mw two hf old E₁⟩

/-- **What is left with two colours**: `BareSmall` with `LeadBad` in the place of `LeadLeft`. -/
def BareBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadBad r α c b b' l l' t ∧ Present r α c l l'))

/-- **What is left with any palette**: `HuesSmall` with `StepBad` in the place of `StepSmall`. -/
def HuesBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨ StepBad r α c e b b' l l' t ∨
    CrowdLeft r α c b b' l l' J N s T t)

/-- `BareBad` is part of `BareSmall`. -/
theorem BareBad.small (h : BareBad r α c b b' l l' s T) : BareSmall r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.left, pres⟩⟩]

/-- `HuesBad` is part of `HuesSmall`. -/
theorem HuesBad.small (h : HuesBad r α c e b b' l l' J N s T) : HuesSmall r α c e b b' l l' J N s T := by
  obtain ⟨s₀, t, tT, S, h | h | h⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr (.inl h.small)⟩, ⟨s₀, t, tT, S, .inr (.inr h)⟩]

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareBad` at the first last step. -/
theorem over_or_bareBad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareBad r α c b b' l l' s T := by
  have left := fun T' => over_or_bareLeft (T := T') D n8 hF hH hN hJ card K
  have small := fun s₀ t => over_or_stepBad (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE small
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | h⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (small s₀ t S h (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨h.two, h.quiet, h.two_colours D n8 card⟩⟩

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesBad` at the first last step, up to a time `T₁` that is `bareEpochs` after `s`. -/
theorem over_or_huesBad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ T₁ ≤ T, r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T₁ ∧ HuesBad r α c e b b' l l' J N s T₁ := by
  have left := fun T' => over_or_huesLeft (T := T') D n8 hF hH hN hJ K
  have small := fun s₀ t => over_or_stepBad (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ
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
theorem start_or_bareBad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareBad r α c b b' l l' 0 T := by
  have left := over_or_bareBad D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- **The same from the start of a run** in a frame with no leader outside at time `0`, any palette. -/
theorem start_or_huesBad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ T₁ ≤ T, r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T₁ ∧ HuesBad r α c e b b' l l' J N 0 T₁ := by
  have left := over_or_huesBad D n8 hF hH hN hJ
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left ⊢
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE left
  exact left hE

end SevenLastLeadLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
