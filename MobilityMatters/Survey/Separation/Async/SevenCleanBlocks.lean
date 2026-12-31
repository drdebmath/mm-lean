module

public import MobilityMatters.Survey.Separation.Async.SevenMidLegs

@[expose] public section

/-!
# Seventh revision for `separation/async`: a window without turned event ends the start, odd `n ≥ 7`

Hub task 7323, which continues 7312 (`Async/SevenMidLegs.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188,
LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one.
Nothing here says anything about the printed program, and no survey row is booked.

## Setting

`Part r α c e l s T`: for odd `n ≥ 7` the leader `l` stays near the middle column from `s` to `T`, and each of its *Looks* sees a
homecoming, a service or a final phase.  A *turned event* (`Turned`) is a `SevenMidLegs.TurnedSignal` or a `SevenMidLegs.TurnedLook`: a
follower `g` moves on a signal, or the leader looks while it holds the signal of `g`, and every other follower has another height than at
the last *Look* of the leader before.  `SevenMidLegs.Clean m t`: no turned event from `m` to `t`.  A `Window` has six epochs, and is
clean in the last four.

## Status

| source | Lean | status |
| --- | --- | --- |
| ours: a turned *Look* needs an earlier turned event | `SevenCleanBlocks.no_look` | PROVED (CONDITIONAL: `Flow`, `KeepS`, `KeepL`, five epochs) |
| ours: every turned event uses up an earlier one (item 2) | `SevenCleanBlocks.uses_up_any` | PROVED (CONDITIONAL: `Part`, leg five epochs after `s`) |
| ours: after a clean window there is no turned event at all | `SevenCleanBlocks.clean_on` | PROVED (CONDITIONAL: `Part`, `Clean` for four epochs) |
| ours: each block of six epochs before a turned event holds one (item 2, repeated) | `SevenCleanBlocks.chain` | PROVED (CONDITIONAL: `Part`) |
| pp. 187-188: a clean window ends the start (item 1) | `SevenCleanBlocks.over_of_clean` | PROVED (CONDITIONAL: `Part`, `Clean` for four epochs; then `11 + 69 · size` epochs) |
| ours: the start is over, or there are `N` turned events, one in each block | `SevenCleanBlocks.over_or_many` | PROVED (CONDITIONAL: `Part`) |
| ours: `over_of_clean` for all runs | `SevenCleanBlocks.inside_of_clean` | PROVED (CONDITIONAL: `Seen`, `Inside`, a `Window`; then `80 · size` epochs) |
| ours: `over_or_many` for all runs | `SevenCleanBlocks.inside_or_many` | PROVED (CONDITIONAL: `Seen`, `Inside`) |
| ours: the start is over, or there is a clean window | `SevenCleanBlocks.LateClean` | **STATED ONLY, OPEN** |
| ours: this is the part of `SevenSeen.InsideEnds` for odd `n ≥ 7` | `SevenCleanBlocks.oddInside_iff_clean` | PROVED |
| ours: a clean window comes in a late block (item 3) | none | NOT PROVED: this is `LateClean` |

`Seen` and `Inside` are the hypotheses of `SevenSeen.InsideEnds`; with odd `n ≥ 7` they give `Part`.  None of the hypotheses is proved to
hold in a run.  No open `Prop` of another file is used as a hypothesis or as a result; `SevenOddLasts.OddInside` occurs only in the
equivalence `oddInside_iff_clean`.  By it `LateClean` is not weaker than `OddInside`: it says what is left, and **`SevenSeen.InsideEnds`
stays OPEN**, also for odd `n ≥ 7`.

## Why

*A turned Look* (`no_look`).  `SevenMidLegs.Flow.no_turned_look` asks that the held signal belongs to the reading of the leg.  Without this,
let `X₁` be the reading at the start `u` of the leg and `X'` that at its end `t`.  The leader is at a signal point for `X`, so `X₁` and
`X'` are at most `5/12` below `X`.  At least four followers go on with moves that were pending at `u`, by at most `1/4` each, from `X₁` or
their rows under it to `X'` or their rows under it.  As rows are at least `3/2` deep, each of them moves by exactly `X' - X₁`.  So they rise
together, or fall together, or none moves; `Flow.no_rise` and `Flow.no_fall` exclude the first two, and the event is not turned in the third.

*The end of the start* (`over_of_clean`).  After the window there is no turned event any more (`clean_on`).  This is what the proof of
`SevenOddLasts.over_of_kept` needs, once its hypothesis is asked only at signals and at *Looks* at a held signal
(`SevenOddLasts.KeptSome`, `SevenOddLasts.over_of_some`).

## What is left

`LateClean`.  By `inside_or_many` a start that does not end has a turned event in every block of six epochs.  Nothing here excludes such a
chain, and no chain that repeats is known.

## Search: evidence, not a proof

Done before the proof and posted on the task; about 20 CPU-minutes, sampled and not exhaustive.  Equality of numbers was decided modulo two
61-bit primes, order by floating point with a wide margin.  *Idle* starts (no pending move), `n = 7, 9`: 508,648 starts, 1.73 million
signals, no turned event.  Starts with planted old targets, `n = 7, 9, 11`: 6.9 million starts, 66 turned *Looks*, and 3 more from planted
homecomings, all in epochs 0 and 1; no turned signal.  Control: `n = 5` with planted targets has 19 turned signals and 589 turned *Looks*,
also in epochs 0 and 1 only.  The fault of task 7160 needs two leaders, so it is no control for odd `n`.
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

namespace SevenCleanBlocks

open SevenSpan (plc tgt)
open SevenNoSink (Moves looks_same)
open SevenSeenOdd (foll_ne solo_of)
open SevenSeenService (On halfOf mem_half)
open SevenSeenService.Sys (look_in split_epoch)
open SevenOddLate (Part part_of)
open SevenOddLasts (Leg KeptSome OddInside earlier over_of_some)
open SevenKeptLegs (Track)
open SevenMidLegs (Flow KeepS KeepL TurnedSignal TurnedLook flow kept_of never_again)

/-! ## A turned *Look* in numbers -/

section numbers

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H Fr : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R lam : ℝ} {s T : ℕ}

/-- **No turned *Look* without an earlier turned event**, in numbers.  Unlike `Flow.no_turned_look` it does not ask that the signal point
at which the leader stands belongs to the reading of its last *Look*. -/
theorem no_look (F : Flow r H Fr q a d ρ κ h z p v p' v' R lam s T) {s₁ s₂ s₃ s₄ s₅ u t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂)
    (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅) (hu : s₅ ≤ u) (ht : t < T) (hS : KeepS r H q h z p s₂ t)
    (hL : KeepL r H q a d ρ κ h p v p' v' s₂ t) (I : Leg r q u t) (hq : r.Looks t q) {X : ℝ} {f : Fin w.1.n} (hf : f ∈ H)
    (o : On (a f) (d f) X 1 (p t) (v t)) (hN : ∀ j ∈ H, j ≠ f → h t j ≠ h u j) : False := by
  have G := F.trk.geo
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have ut := I.2.1
  have hp := F.on_off hf o
  have o1 : p t = a f := by rw [o.1, one_mul]
  have o2 : v t = X - d f := by rw [o.2, one_mul]
  obtain ⟨X₁, V⟩ := F.trk.sees (by omega) ht.le I hp
  obtain ⟨X', V'⟩ := (F.trk.look t (by omega) ht hq).2.2.2.resolve_left fun h => hp h.1
  -- a follower whose signal point, under some reading, is the place of the leader is `f`
  have only : ∀ {j Y}, j ∈ H → On (a j) (d j) Y 1 (p t) (v t) → j = f := fun {j Y} hj o' => by
    obtain rfl := G.at_point hj o' (G.pos f hf) (G.norm f hf) o1 o2
    exact (G.ray hj hf one_pos zero_le_one o' o).2
  obtain ⟨U, hU, c1, c2, hm⟩ := F.crowd E₁ E₂ E₃ (by omega) ht.le hS hL I hp V (f := f) fun j hj o' => only hj o'
  obtain ⟨β, b0, b1, e1, e2, -⟩ := F.trk.leg (by omega) ht.le I
  have A := V.see.aim.seg b0 b1
  rw [← e1, ← e2] at A
  obtain ⟨y1, y2⟩ := A.circle G (Y := X) (G.pos f hf) (G.norm f hf) o1 o2
  obtain ⟨y3, y4⟩ := V'.see.aim.circle G (Y := X) (G.pos f hf) (G.norm f hf) o1 o2
  -- all of `U` move by the same amount
  have move : ∀ j ∈ U, h t j - h u j = X' - X₁ := fun j hj => by
    obtain ⟨m1, m2, m3, m4⟩ := hm j hj
    have rj := G.row j (hU hj)
    have ⟨a1, a2⟩ : h u j - 1 / 4 ≤ h t j ∧ h t j ≤ h u j + 1 / 4 := by
      rcases le_or_gt (h u j) (z u j) with hz | hz
      · obtain ⟨a1, a2, a3⟩ := m3 hz
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨a1, a2, -⟩ := m4 hz
        exact ⟨a1, by linarith⟩
    rcases V'.see.fit j (hU hj) with k | k | ⟨-, -, k⟩
    · rcases m2 with m2 | m2 <;> linarith
    · rcases m2 with m2 | m2 <;> linarith
    · exact absurd (only (hU hj) k) m1
  have hX := fun j hj => (hm j hj).2.1
  rcases lt_trichotomy X₁ X' with hlt | rfl | hlt
  · refine F.no_rise E₁ (by omega) E₅ hu (by omega) hU c1 hX fun j hj => ?_
    by_contra hx
    have := move j hj
    rcases (not_lt.1 hx).eq_or_lt with hz | hz
    · have := (hm j hj).2.2.1 hz.ge
      linarith [this.2.1]
    · have := (hm j hj).2.2.2 hz
      linarith [this.2.1]
  · obtain ⟨j, hj⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    exact hN j (hU hj) (hm j hj).1 (by linarith [move j hj])
  · have down : ∀ j ∈ U, z u j < h u j := fun j hj => by
      by_contra hx
      have := (hm j hj).2.2.1 (not_lt.1 hx)
      linarith [move j hj, this.1]
    exact F.no_fall E₁ E₂ E₃ E₄ E₅ hu ht.le hS hL I hp hU c1 c2 hX down fun j hj => ((hm j hj).2.2.2 (down j hj)).2.2

end numbers

/-! ## Turned events of a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **A turned event** at the time `k`: a turned signal or a turned *Look*. -/
def Turned (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (k : ℕ) : Prop :=
  ∃ u g, TurnedSignal r α c l u k g ∨ TurnedLook r α c l u k g

theorem clean_iff {m t : ℕ} : SevenMidLegs.Clean r α c l m t ↔ ∀ k, m ≤ k → k < t → ¬ Turned r α c l k := by
  constructor
  · rintro C k h1 h2 ⟨u, g, h | h⟩
    · exact (C u k g h1 h2).1 h
    · exact (C u k g h1 h2).2 h
  · exact fun C u k g h1 h2 => ⟨fun h => C k h1 h2 ⟨u, g, .inl h⟩, fun h => C k h1 h2 ⟨u, g, .inr h⟩⟩

/-- **What `SevenOddLasts.over_of_some` needs** holds as long as there is no turned event. -/
theorem some_of_clean {m t : ℕ} (C : SevenMidLegs.Clean r α c l m t) : KeptSome r α c l m t := by
  constructor
  · intro a k f h1 h2 I hp hf hm
    by_contra hx
    push Not at hx
    exact (C a k f (h1.trans I.2.1.le) h2).1 ⟨hf, I, hm, hp, hx⟩
  · intro a k f X h1 h2 I _ hf hl hfit q1 q2 hr
    by_contra hx
    push Not at hx
    exact (C a k f (h1.trans I.2.1.le) h2).2 ⟨hf, I, hl, ⟨X, hfit, q1, q2, hr⟩, hx⟩

section part

variable (P : Part r α c e l s T) {s₁ s₂ s₃ s₄ s₅ s₆ u t : ℕ}

include P

/-- **Every turned event uses up an earlier one**, odd `n ≥ 7`: if the leg starts five epochs after `s` or later, there is a turned event
before it, later than two epochs after `s`. -/
theorem uses_up_any (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (hu : s₅ ≤ u) (ht : t < T) {f : Fin w.1.n} (hf : TurnedSignal r α c l u t f ∨ TurnedLook r α c l u t f) :
    ∃ k, s₂ ≤ k ∧ k < t ∧ Turned r α c l k := by
  rcases hf with hf | hf
  · obtain ⟨u', k, g, k1, k2, k3⟩ := SevenMidLegs.uses_up P E₁ E₂ E₃ E₄ E₅ hu ht hf
    exact ⟨k, k1, k2, u', g, k3⟩
  by_contra hx
  push Not at hx
  obtain ⟨hfl, I, hl, ⟨X, -, h1, -⟩, hN⟩ := hf
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have ut := I.2.1
  obtain ⟨hS, hL⟩ := kept_of P E₁ x2 ht.le (clean_iff.2 hx)
  exact no_look (flow P (by omega)) E₁ E₂ E₃ E₄ E₅ hu ht hS hL I hl (P.mem le_rfl (by omega) hfl)
    ((P.on_at (show s ≤ t by omega) ht.le hfl).2 h1) fun j hj hjf =>
      hN j ((foll_ne (P.team le_rfl (by omega)) P.solo.odd (P.solo.lead s)).1 (mem_half.1 hj).1) hjf

/-- **Once clean, always clean**, odd `n ≥ 7`.  The window has six epochs, from `s` to `s₆`.  If there is no turned event from `s₂` to
`s₆`, then there is none from `s₂` on, for as long as the leader stays near the middle column. -/
theorem clean_on (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (E₆ : r.Epoch s₅ s₆) (C : SevenMidLegs.Clean r α c l s₂ s₆) : SevenMidLegs.Clean r α c l s₂ T := by
  intro u k g h1 h2
  refine ⟨never_again P E₁ E₂ E₃ E₄ E₅ E₆ C h1 h2 g, fun hg => ?_⟩
  by_cases h6 : k < s₆
  · exact (C u k g h1 h6).2 hg
  obtain ⟨hfl, I, hl, ⟨X, -, h3, -⟩, hN⟩ := hg
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have x6 := E₆.1
  obtain ⟨b, b1, b2, b3⟩ := look_in E₆ l
  have hu : s₅ ≤ u := by
    by_contra hx
    exact I.2.2 b (by omega) (by omega) b3
  have F := flow P (by omega)
  obtain ⟨hS, hL⟩ := kept_of P E₁ x2 (show s₆ ≤ T by omega) C
  obtain ⟨hS, hL⟩ := F.kept_on E₁ E₂ E₃ E₄ E₅ E₆ hS hL (show s₆ ≤ k by omega) h2.le
  exact no_look F E₁ E₂ E₃ E₄ E₅ hu h2 hS hL I hl (P.mem le_rfl (by omega) hfl)
    ((P.on_at (show s ≤ k by omega) h2.le hfl).2 h3) fun j hj hjf =>
      hN j ((foll_ne (P.team le_rfl (by omega)) P.solo.odd (P.solo.lead s)).1 (mem_half.1 hj).1) hjf

/-- **A window without turned event ends the start**, odd `n ≥ 7`: if there is none in the last four of six epochs, the start is over
within `11 + 69 · size` more epochs.  Nothing is asked of the legs after the window. -/
theorem over_of_clean (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (E₁ : r.Epoch s s₁)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅) (E₆ : r.Epoch s₅ s₆)
    (C : SevenMidLegs.Clean r α c l s₂ s₆) (hE : r.EpochsBetween (11 + 69 * SevenStartEnds.size δ w.1) s₆ T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨m, hE₀, hE⟩ := epochs_add 11 hE
  have x1 := E₁.1
  have x2 := E₂.1
  have mT := epochs_le hE
  have E15 : r.EpochsBetween 15 s₂ m := ⟨s₃, E₃, s₄, E₄, s₅, E₅, s₆, E₆, hE₀⟩
  have K := some_of_clean (clean_on P E₁ E₂ E₃ E₄ E₅ E₆ C)
  exact over_of_some (P.mono (x1.trans x2) le_rfl) hr hF E15 ⟨fun a t f h1 h2 => K.1 a t f h1 (h2.trans_le mT),
    fun a t f X h1 h2 => K.2 a t f X h1 (h2.trans_le mT)⟩ hE

end part

/-- **A chain of turned events**, odd `n ≥ 7`: if one happens after `6 N` epochs, then turned events happen at `N` earlier times at least,
one in each block of six epochs. -/
theorem chain {t t₀ : ℕ} (h1 : t₀ ≤ t) (h2 : t < T) (hf : Turned r α c l t) : ∀ (N s : ℕ), Part r α c e l s T →
    r.EpochsBetween (6 * N) s t₀ → ∃ Q : Finset ℕ, Q.card = N ∧ ∀ k ∈ Q, s ≤ k ∧ k < t₀ ∧ Turned r α c l k := by
  intro N
  induction N with
  | zero => exact fun s _ _ => ⟨∅, rfl, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | succ N ih =>
    intro s P hE
    obtain ⟨s₆, A, B⟩ := epochs_add 6 (b := 6 * N) (epochs_fewer hE (by omega))
    have b0 := epochs_le B
    obtain ⟨s₁, E₁, A, -⟩ := split_epoch A
    obtain ⟨s₂, E₂, A, -⟩ := split_epoch A
    obtain ⟨s₃, E₃, A, -⟩ := split_epoch A
    obtain ⟨s₄, E₄, A, -⟩ := split_epoch A
    obtain ⟨s₅, E₅, A, -⟩ := split_epoch A
    obtain ⟨s₆', E₆, A, -⟩ := split_epoch A
    have a0 : s₆' ≤ s₆ := A
    have x1 := E₁.1
    have x2 := E₂.1
    have x3 := E₃.1
    have x4 := E₄.1
    have x5 := E₅.1
    have x6 := E₆.1
    obtain ⟨k, k1, k2, hk⟩ : ∃ k, s₂ ≤ k ∧ k < s₆' ∧ Turned r α c l k := by
      by_contra hx
      push Not at hx
      exact clean_iff.1 (clean_on P E₁ E₂ E₃ E₄ E₅ E₆ (clean_iff.2 hx)) t (by omega) h2 hf
    obtain ⟨Q, q1, q2⟩ := ih s₆ (P.mono (by omega) le_rfl) B
    have hn : k ∉ Q := fun h => by have := (q2 k h).1; omega
    refine ⟨insert k Q, by rw [Finset.card_insert_of_notMem hn, q1], fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨by omega, by omega, hk⟩
    · obtain ⟨j1, j2, j3⟩ := q2 j hj
      exact ⟨by omega, j2, j3⟩

/-- **The start ends, or turned events go on**, odd `n ≥ 7`: in `6 N` epochs and `11 + 69 · size` more, the start is over, or turned
events happen at `N` times at least. -/
theorem over_or_many (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m : ℕ}
    (hE : r.EpochsBetween (11 + 69 * SevenStartEnds.size δ w.1) m T) : ∀ (N s : ℕ), Part r α c e l s T →
    r.EpochsBetween (6 * N) s m → (∃ u ≤ T, Over r α c u) ∨
      ∃ Q : Finset ℕ, Q.card = N ∧ ∀ k ∈ Q, s ≤ k ∧ k < m ∧ Turned r α c l k := by
  intro N
  induction N with
  | zero => exact fun s _ _ => .inr ⟨∅, rfl, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | succ N ih =>
    intro s P hE₀
    obtain ⟨s₆, A, B⟩ := epochs_add 6 (b := 6 * N) (epochs_fewer hE₀ (by omega))
    have b0 := epochs_le B
    obtain ⟨s₁, E₁, A, -⟩ := split_epoch A
    obtain ⟨s₂, E₂, A, -⟩ := split_epoch A
    obtain ⟨s₃, E₃, A, -⟩ := split_epoch A
    obtain ⟨s₄, E₄, A, -⟩ := split_epoch A
    obtain ⟨s₅, E₅, A, -⟩ := split_epoch A
    obtain ⟨s₆', E₆, A, -⟩ := split_epoch A
    have a0 : s₆' ≤ s₆ := A
    have x1 := E₁.1
    have x2 := E₂.1
    have x3 := E₃.1
    have x4 := E₄.1
    have x5 := E₅.1
    have x6 := E₆.1
    by_cases hx : ∃ k, s₂ ≤ k ∧ k < s₆' ∧ Turned r α c l k
    · obtain ⟨k, k1, k2, hk⟩ := hx
      refine (ih s₆ (P.mono (by omega) le_rfl) B).imp_right fun ⟨Q, q1, q2⟩ => ?_
      have hn : k ∉ Q := fun h => by have := (q2 k h).1; omega
      refine ⟨insert k Q, by rw [Finset.card_insert_of_notMem hn, q1], fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨by omega, by omega, hk⟩
      · obtain ⟨j1, j2, j3⟩ := q2 j hj
        exact ⟨by omega, j2, j3⟩
    · push Not at hx
      exact .inl (over_of_clean P hr hF E₁ E₂ E₃ E₄ E₅ E₆ (clean_iff.2 hx) (earlier hE (by omega)))

/-- **A clean window** from `a` to `b`: six epochs, without turned event in the last four. -/
def Window (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (a b : ℕ) : Prop :=
  ∃ a₁ a₂, r.Epoch a a₁ ∧ r.Epoch a₁ a₂ ∧ r.EpochsBetween 4 a₂ b ∧ SevenMidLegs.Clean r α c l a₂ b

/-- `over_of_clean` for a `Window`. -/
theorem over_of_window {a b : ℕ} (P : Part r α c e l a T) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (W : Window r α c l a b)
    (hE : r.EpochsBetween (11 + 69 * SevenStartEnds.size δ w.1) b T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨a₁, a₂, E₁, E₂, A, C⟩ := W
  obtain ⟨a₃, E₃, A, -⟩ := split_epoch A
  obtain ⟨a₄, E₄, A, -⟩ := split_epoch A
  obtain ⟨a₅, E₅, A, -⟩ := split_epoch A
  obtain ⟨a₆, E₆, A, -⟩ := split_epoch A
  have a0 : a₆ ≤ b := A
  exact over_of_clean P hr hF E₁ E₂ E₃ E₄ E₅ E₆ (fun u k g h1 h2 => C u k g h1 (h2.trans_le a0)) (earlier hE a0)

end runs

/-! ## The statements for all runs -/

/-- **A clean window ends the start**, for all runs: the conclusion of `SevenSeen.InsideEnds` for odd `n ≥ 7`, if the stretch begins with
a `Window`. -/
theorem inside_of_clean : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T,
    r.EpochsBetween (C * SevenStartEnds.size δ w.1) m T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    (∀ l, Leads (plc r α c s) 0 l → Window r α c l s m) → ∃ u ≤ T, Over r α c u := by
  refine ⟨80, fun δ hδ w hn ho h2 r hr α c hF s m T hE ⟨hS, hI⟩ hW => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  have hp := SevenSeen.size_pos hδ w
  exact over_of_window (part_of D hS hI) hr hF (hW l (D.lead s)) (epochs_fewer hE (by omega))

/-- **The start ends, or turned events go on**, for all runs with odd `n ≥ 7`: for every `N`, in `6 N` epochs and `C · size` more, the start
is over, or there are `N` times with a turned event.  The constant does not depend on `N`. -/
theorem inside_or_many : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ N s m T, r.EpochsBetween (6 * N) s m →
    r.EpochsBetween (C * SevenStartEnds.size δ w.1) m T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    (∃ u ≤ T, Over r α c u) ∨ ∃ l, Leads (plc r α c s) 0 l ∧
      ∃ Q : Finset ℕ, Q.card = N ∧ ∀ k ∈ Q, s ≤ k ∧ k < m ∧ Turned r α c l k := by
  refine ⟨80, fun δ hδ w hn ho h2 r hr α c hF N s m T hE₀ hE ⟨hS, hI⟩ => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  have hp := SevenSeen.size_pos hδ w
  exact (over_or_many hr hF (epochs_fewer hE (by omega)) N s (part_of D hS hI) hE₀).imp_right fun h => ⟨l, D.lead s, h⟩

/-- **What is left for odd `n ≥ 7`**, STATED ONLY, OPEN: the start is over in time, or there is a clean window. -/
def LateClean : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  (∃ u ≤ T, Over r α c u) ∨ ∃ a m, s ≤ a ∧ m ≤ T ∧ ∀ l, Leads (plc r α c a) 0 l → Window r α c l a m

/-- **The part of `SevenSeen.InsideEnds` for odd `n ≥ 7` is the same as `LateClean`.**  Both are open. -/
theorem oddInside_iff_clean : OddInside ↔ LateClean := by
  refine ⟨fun ⟨C, h⟩ => ⟨C, fun δ hδ w hn ho h2 r hr α c hF s T hE hS =>
    .inl (h δ hδ w hn ho h2 r hr α c hF s T hE hS)⟩, fun ⟨C, h⟩ => ⟨C + 80, fun δ hδ w hn ho h2 r hr α c hF s T hE hS => ?_⟩⟩
  rw [add_mul] at hE
  obtain ⟨v, E₁, E₂⟩ := epochs_add _ hE
  have vT := epochs_le E₂
  have hp := SevenSeen.size_pos hδ w
  rcases h δ hδ w hn ho h2 r hr α c hF s v E₁ ⟨fun l t a b => hS.1 l t a (b.trans_le vT), fun t a b => hS.2 t a (b.trans vT)⟩ with
    ⟨u, hu, hO⟩ | ⟨a, m, sa, mv, W⟩
  · exact ⟨u, hu.trans vT, hO⟩
  · obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
    exact over_of_window ((part_of D hS.1 hS.2).mono sa le_rfl) hr hF (W l (D.lead a)) (earlier (epochs_fewer E₂ (by omega)) mv)

end SevenCleanBlocks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
