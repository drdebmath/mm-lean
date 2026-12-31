module

public import MobilityMatters.Survey.Separation.Async.SevenPoorChain

/-!
# Seventh revision for `separation/async`: no late wrong signal if some follower has the third colour

Hub task 7345, which continues 7340 (`Async/SevenPoorChain.lean`), its items (1) and (2).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on
p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here
says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey row is booked.

Heights are in grid units.  A *link* is a signal that tells a no-caller a greater rank than its own (`SevenPoorHalf.Told`).  Everything is for **exactly
three colours**; a *rank* is the place of a colour in their order.

| source | Lean (`SevenSecondLink.`) | status |
|---|---|---|
| ours: a follower far below its row does not come back to it by a last signal, while a no-caller is still high | `Side.low` | PROVED (CONDITIONAL: `Side`) |
| ours: from a final view on no follower rises more than `3/4` above its row in this view | `Side.high` | PROVED (CONDITIONAL: `Side`) |
| ours, the trap: a leader that signals under a level `Y ≤ Z - 5/4` is off its base column in every later final view under `Z` | `Side.trap` | PROVED (CONDITIONAL: `Side`) |
| ours: a late link leaves two no-callers of rank 1 on top at the first service after a final view, `5/4` to `31/12` below its level | `Side.after_final` | PROVED (CONDITIONAL: `Side`) |
| ours, the way home of the other leader | `Side.wayHome` | PROVED (CONDITIONAL: `Side`) |
| ours, item (1) in numbers, with a follower of rank 3 on top, on its row or half-way | `no_link` | PROVED (CONDITIONAL: `Side` for both halves; a follower of rank 3) |
| p. 187 and p. 188, what a leader sees, for both halves | `look_both`, `side_of` | PROVED (CONDITIONAL: `Field`; `side_of` also own ranks, three no-callers in each half) |
| ours, item (1): no link at all from 8 epochs after `s` on | `not_told` | PROVED (CONDITIONAL: `Field`, own ranks, `ThirdFollows`), three colours, even `n ≥ 12` |
| ours, item (2): `held_or_sunk` without `Sunk`, and without `Clean`; 22 epochs | `held_third` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks on the stretch, `ThirdFollows`), three colours, even `n ≥ 12` |
| ours, items (1) and (2) for the teams in which only leaders have the third colour | none | OPEN, neither proved nor refuted |

**The hypotheses.**  `Field`, `Seen`, `Inside`, *own ranks* (`OwnRank` for every last signal of the stretch) and *no-caller* are those of
`SevenPoorHalf.lean`; that `Seen`, `Inside` and own ranks hold late is not proved.  `ThirdFollows` is a **restriction on the team**: some follower has
the colour of rank 3.  `Side` is no assumption on runs: `side_of` proves it from `Field` and own ranks.

## The argument

Let a link come late.  By the proof of `SevenPoorHalf.Stretch.older` two no-callers `c`, `c'` of rank 1 were on one level `X` at a *Look* of their leader,
and `c'` was on its row when `c` was called before.  A low no-caller stays low while its leader sees services only (`lowStays`), so the leader has seen a
final phase in between.  Take the last one, under `Z`; at the next *Look*, a service under `X₁`, both `c` and `c'` are on `X₁`.  A follower `g` of rank 3
is at most on `Z - 11/4` from then on, and `X₁ ≥ Z - 31/12`: it is not on top.  If it is on its row, `7/2` below `X₁`, a signal under a level at most `X₁`
sent it there; before the final view this contradicts the trap, and later the leader of `g` has read only levels above `Z - 5/4`.  The latter also shows
that `g` is not half-way with its leader at its signal point.  One case is left: the other leader was already on its base column, under a low level, at its
last *Look* before the final view, and waited there.  Then all its followers were on this level, `g` too, with an old low target; and the leader came home after it gave this
target, by a follower on its row, which could not have come back up, or through a final view, which contradicts the trap.

## Computed, not proved here

A random search in exact arithmetic, not exhaustive, 20 CPU-minutes, posted on the task before the proof, `n = 12`, three colours.  *Idle starts*: 34024,
no link.  *Planted old targets* (a run need not reach them), two families, 132344 starts, one of the families mostly with teams of the open case: 2217 first
links, all in epoch 0; no second link of a chain.  *Control*: the same program finds the homecoming of task 7160, with the other leader on its way, for
`n = 6` (444 times).

## Not proved here

* Teams in which no follower has the third colour, only a leader.  A follower of rank 2 can then be on top at `X₁`, and the bound `high` does not exclude it.
* Whether a team can sink without bound while `Seen` and `Inside` hold: neither proved nor refuted.  For teams with `ThirdFollows`
  no link comes late (`not_told`); no theorem here bounds how far a team sinks.
* Four colours or more, and `n = 8`, `n = 10`.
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

namespace SevenSecondLink

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenLastThenSignal (last_such)
open SevenLateSignals (final_view)
open SevenHeldSignals (Field field_of)
open SevenHeldService (AllHeld half_or)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight)
open SevenCallerChain (Idle circ_of level_le level_eq same_ray noCallers Rested idle_moves epoch_times three_noCallers)
open SevenCallerColours (Call)
open SevenPoorHalf (Stretch Deeper Told stretch_of told_iff)

/-! ## The two halves in numbers -/

section numbers

variable {N : ℕ} {H Q H₂ Q₂ E : Finset (Fin N)} {a d ρ κ a₂ d₂ κ₂ : Fin N → ℝ}

/-- **A leader sees a service** under `X` at a *Look*: the `Sight` of its own half, and the followers `H₂` of the other half are on `X`, on their rows,
or on their way while the other leader, at `(q, w)`, is at their signal point. -/
def Sees (H H₂ : Finset (Fin N)) (a d ρ a₂ d₂ h : Fin N → ℝ) (p v p' v' q w X : ℝ) : Prop :=
  (∃ g σ σ', SevenCallerChain.Sight H a d ρ h p v p' v' X g σ σ') ∧ ∀ c ∈ H₂, Seen1 (a₂ c) (d₂ c) (ρ c) X (h c) q w

/-- **A leader on its base column sees a final phase** under `Z` and stays on the column: all followers are within `1/4` of their rows, and the other
leader, at `(q, w)`, is on its base column or at most `1/3` below `Z`. -/
def Ends (H H₂ : Finset (Fin N)) (ρ h : Fin N → ℝ) (p p' q w Z : ℝ) : Prop :=
  p = 0 ∧ p' = 0 ∧ (∀ g ∈ H, |h g - (Z - ρ g)| ≤ 1 / 4) ∧ (∀ g ∈ H₂, |h g - (Z - ρ g)| ≤ 1 / 4) ∧ (q = 0 ∨ Z - 1 / 3 ≤ w)

/-- **One half beside the other one**, three colours, seven epochs: a `Stretch`, with what a *Look* of the leader and a last signal say about both halves.
`E` are the no-callers of both halves. -/
structure Side (H Q H₂ E : Finset (Fin N)) (a d ρ κ a₂ d₂ : Fin N → ℝ) (Lk : ℕ → Prop) (Sg Ls : ℕ → Fin N → Prop) (h z : ℕ → Fin N → ℝ)
    (p v p' v' q w : ℕ → ℝ) (μ : ℕ → ℕ) (T : ℕ) : Prop where
  S : Stretch H Q a d ρ κ (7 / 2) 7 Lk Sg Ls h z p v p' v' μ T
  mem : Q ⊆ E
  down : ∀ e ∈ E, ∀ i j, μ 0 ≤ i → i ≤ j → j ≤ T → h j e ≤ h i e
  rest : ∀ k f, μ 0 ≤ k → k < T → Ls k f → ∃ Ξ, (∀ j, k < j → j ≤ T → Idle Sg Ls f (k + 1) j → |h j f - (Ξ - ρ f)| ≤ 1 / 4) ∧
    ∀ e ∈ E, |h k e - (Ξ - ρ e)| ≤ 1 / 4
  look : ∀ k, μ 0 ≤ k → k < T → Lk k → (∃ X, Sees H H₂ a d ρ a₂ d₂ (h k) (p k) (v k) (p' (k + 1)) (v' (k + 1)) (q k) (w k) X) ∨
    ∃ Z, Ends H H₂ ρ (h k) (p k) (p' (k + 1)) (q k) (w k) Z

/-- A stay on the base column between two places of a ray, the second one on the column: the first one is on the column, or the target is. -/
theorem mix_zero {s θ β : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ θ) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e : s + β * (θ - s) = 0) : s = 0 ∨ θ = 0 := by
  rcases s0.eq_or_lt with h | h
  · exact .inl h.symm
  · right
    have h1 : (1 - β) * s = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 b1) s0, mul_nonneg b0 t0]
    have h2 : β * θ = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 b1) s0, mul_nonneg b0 t0]
    have h3 : β = 1 := by
      rcases mul_eq_zero.1 h1 with h3 | h3 <;> linarith
    rwa [h3, one_mul] at h2

namespace Side

variable {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ} {p v p' v' q w : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}
  (A : Side H Q H₂ E a d ρ κ a₂ d₂ Lk Sg Ls h z p v p' v' q w μ T)

include A

/-- The last new target of a follower whose height changes. -/
theorem event {n : ℕ} (hn : n < 7) {f : Fin N} (hf : f ∈ H) {u t : ℕ} (h1 : μ (n + 1) ≤ u) (ut : u ≤ t) (tT : t ≤ T) (hne : h t f ≠ h u f) :
    ∃ k, μ n ≤ k ∧ k < t ∧ (Sg k f ∨ Ls k f) ∧ Idle Sg Ls f (k + 1) t := by
  have m1 := A.S.mono n (n + 1) (by omega)
  by_cases hex : ∃ k, u ≤ k ∧ k < t ∧ (Sg k f ∨ Ls k f)
  · obtain ⟨k, k1, k2, k3, k4⟩ := last_such hex
    exact ⟨k, by omega, k2, k3, fun j j1 j2 => not_or.1 (k4 j j1 j2)⟩
  · have idle : Idle Sg Ls f u t := fun k k1 k2 => not_or.1 fun hx => hex ⟨k, k1, k2, hx⟩
    rcases A.S.past n hn f hf u h1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
    · exact absurd (hx t ut tT idle) hne
    · exact ⟨k, k1, by omega, k3, fun j j1 j2 => (Nat.lt_or_ge j u).elim (k4 j j1) fun hj => idle j hj j2⟩

/-- After a last signal a follower is not low beside a no-caller. -/
theorem notLow {f e : Fin N} (he : e ∈ E) {k t u : ℕ} (h0 : μ 0 ≤ k) (kt : k < t) (tT : t ≤ T) (ku : k ≤ u) (uT : u ≤ T) (hx : Ls k f)
    (hi : Idle Sg Ls f (k + 1) t) : h u e + ρ e ≤ h t f + ρ f + 1 / 2 := by
  obtain ⟨Ξ, r1, r2⟩ := A.rest k f h0 (by omega) hx
  have q1 := abs_le.1 (r1 t kt tT hi)
  have q2 := abs_le.1 (r2 e he)
  have := A.down e he k u h0 ku uT
  linarith [q1.1, q2.2]

/-- **A low follower stays low**: if `f` is more than `1/2` lower against its row than a no-caller `e` is later, then `f` does not rise until then. -/
theorem low {f e : Fin N} (hf : f ∈ H) (he : e ∈ E) {t u : ℕ} (h1 : μ 1 ≤ t) (tu : t ≤ u) (uT : u ≤ T)
    (lt : h t f + ρ f + 1 / 2 < h u e + ρ e) : h u f ≤ h t f := by
  have m1 := A.S.mono 0 1 (by omega)
  have key : ∀ j, t ≤ j → j ≤ u → h j f ≤ h t f := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro j1 j2
    by_contra hcon
    have hne : h j f ≠ h t f := fun e' => hcon e'.le
    obtain ⟨k, k1, k2, k3, k4⟩ := A.event (n := 0) (by omega) hf h1 j1 (by omega) hne
    rcases Nat.lt_or_ge k t with kt | kt
    · rcases k3 with k3 | k3
      · exact hcon (A.S.after k f k1 k3 t j kt j1 (by omega) k4).2.1
      · have := A.notLow he k1 kt (by omega) (by omega) uT k3 fun x x1 x2 => k4 x x1 (by omega)
        linarith
    · have i1 := ih k k2 kt (by omega)
      rcases k3 with k3 | k3
      · have := A.S.after k f k1 k3 j j k2 le_rfl (by omega) k4
        linarith [this.2.2]
      · have := A.notLow he k1 (Nat.lt_succ_self k) (by omega) (by omega) uT k3 fun x x1 x2 => by omega
        rw [(A.S.last k f k1 (by omega) k3).2.2.2.2.1] at this
        linarith
  exact key u tu le_rfl

/-- **From a final view under `Z` a follower does not rise more than `3/4` above its row.** -/
theorem high {f e : Fin N} (hf : f ∈ H) (he : e ∈ E) {t u : ℕ} (h1 : μ 1 ≤ u) (ut : u ≤ t) (tT : t ≤ T) {Z : ℝ}
    (e1 : |h u e - (Z - ρ e)| ≤ 1 / 4) (f1 : |h u f - (Z - ρ f)| ≤ 1 / 4) : h t f ≤ Z - ρ f + 3 / 4 := by
  have m1 := A.S.mono 0 1 (by omega)
  have e1 := abs_le.1 e1
  have f1 := abs_le.1 f1
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  by_contra hcon
  have hne : h t f ≠ h u f := fun e' => hcon (by rw [e']; linarith [f1.2])
  obtain ⟨k, k1, k2, k3, k4⟩ := A.event (n := 0) (by omega) hf h1 ut tT hne
  rcases Nat.lt_or_ge k u with ku | ku
  · rcases k3 with k3 | k3
    · have := (A.S.after k f k1 k3 u t ku ut tT k4).2.1
      linarith [f1.2]
    · have := abs_le.1 (A.S.drift k f k1 k3 u u t ku le_rfl ut tT k4).1
      linarith [f1.2, this.2]
  · rcases k3 with k3 | k3
    · have i1 := ih k k2 ku (by omega)
      have := A.S.after k f k1 k3 t t k2 le_rfl tT k4
      linarith [this.2.2]
    · obtain ⟨Ξ, r1, r2⟩ := A.rest k f k1 (by omega) k3
      have q1 := abs_le.1 (r1 t k2 tT k4)
      have q2 := abs_le.1 (r2 e he)
      have := A.down e he u k (by omega) ku (by omega)
      linarith [q1.2, q2.1, e1.2]

/-- **A follower that has come down to a low place was told so by a signal.** -/
theorem told {n : ℕ} (hn : n < 7) {f e : Fin N} (hf : f ∈ H) (he : e ∈ E) {u t : ℕ} (h1 : μ (n + 1) ≤ u) (ut : u ≤ t) (tT : t ≤ T)
    (hne : h t f ≠ h u f) (lt : h t f + ρ f + 1 / 2 < h t e + ρ e) : ∃ k, μ n ≤ k ∧ k < t ∧ Sg k f ∧ z (k + 1) f ≤ h t f := by
  have m0 := A.S.mono 0 n (by omega)
  obtain ⟨k, k1, k2, k3, k4⟩ := A.event hn hf h1 ut tT hne
  refine ⟨k, k1, k2, k3.resolve_right fun hx => ?_, ?_⟩
  · have := A.notLow he (by omega) k2 tT k2.le tT hx k4
    linarith
  · rcases k3 with k3 | hx
    · exact (A.S.after k f (by omega) k3 t t k2 le_rfl tT k4).1
    · have := A.notLow he (by omega) k2 tT k2.le tT hx k4
      linarith

/-- Until a final view under `Z` nobody of the half is on its row under a level that is `5/4` lower. -/
theorem noRow {u : ℕ} (uT : u ≤ T) {Z : ℝ} (hZ : ∀ g ∈ H, |h u g - (Z - ρ g)| ≤ 1 / 4) {t : ℕ} (h1 : μ 1 ≤ t) (tu : t ≤ u) {f : Fin N} (hf : f ∈ H)
    {X : ℝ} (hX : X ≤ Z - 5 / 4) : h t f ≠ X - ρ f := by
  intro e1
  obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < Q.card by have := A.S.three; omega)
  have q1 := abs_le.1 (hZ e (A.S.sub he))
  have q2 := abs_le.1 (hZ f hf)
  have := A.low hf (A.mem he) h1 tu uT (by linarith [q1.1])
  linarith [q2.1]

/-- **The trap**: a leader that gives a signal under `Y` is off its base column at every later time at which all followers of its half are within `1/4` of
their rows under a level `Z ≥ Y + 5/4`; it is then on a ray under a level at most `Z - 5/4`. -/
theorem trap {k u : ℕ} (h1 : μ 2 ≤ k) (ku : k ≤ u) (uT : u < T) {f : Fin N} (hx : Sg k f) {Y Z : ℝ}
    (C : Call H a d ρ κ (7 / 2) (h k) f Y (p k) (v k) (z (k + 1) f)) (hY : Y ≤ Z - 5 / 4) (hZ : ∀ g ∈ H, |h u g - (Z - ρ g)| ≤ 1 / 4) :
    p u ≠ 0 ∧ v u ≤ Z - 5 / 4 := by
  have G := A.S.geo
  have m0 := A.S.mono 0 1 (by omega)
  have m1 := A.S.mono 1 2 (by omega)
  obtain ⟨-, -, off, -⟩ := A.S.sig k f (by omega) (by omega) hx
  have inv : ∀ j, k ≤ j → j ≤ u → ∃ g ∈ H, ∃ X σ σ', 0 < σ ∧ σ ≤ σ' ∧ σ' ≤ 1 ∧ X ≤ Y ∧ On (a g) (d g) X σ (p j) (v j) ∧
      On (a g) (d g) X σ' (p' j) (v' j) := by
    intro j kj
    induction j, kj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨i, i1, i2, i3, i4⟩ := A.S.prev 1 (by omega) k h1 (by omega)
      obtain ⟨X, g, σ, σ', V⟩ := A.S.sight (by omega) i2 (by omega) i3 i4 off
      obtain ⟨o', β, b0, b1, o⟩ := A.S.leg (by omega) i2 (by omega) i3 i4 V
      have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
      have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
      have hXY := (level_le G V.mem y0 y1 o C.circ).1
      have le : σ ≤ σ' := not_lt.1 fun hlt => A.noRow uT.le hZ i1 (by omega) V.mem (hXY.trans hY) (V.back hlt)
      refine ⟨g, V.mem, X, _, σ', lt_of_le_of_ne y0 fun e => off ?_, by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 le)], V.t1, hXY, o, o'⟩
      rw [o.1, ← e, zero_mul]
    | succ j kj ih =>
      intro ju
      obtain ⟨g, hg, X, σ, σ', s0, s1, s2, hX, o, o'⟩ := ih (by omega)
      have pne : p j ≠ 0 := by rw [o.1]; exact mul_ne_zero s0.ne' (A.S.apos g hg)
      rcases A.S.step j (by omega) (by omega) with ⟨hl, x1, x2, hs⟩ | ⟨hl, x1, x2, β, b0, b1, y1, y2⟩
      · obtain ⟨X₂, g₂, τ, τ', V⟩ := hs.resolve_right fun hx => pne hx.1
        have t0 : 0 < τ := lt_of_le_of_ne V.s0 fun e => pne (by rw [V.start.1, ← e, zero_mul])
        -- the level of this view
        have d0 := G.pos g hg
        have d2 := G.pos g₂ V.mem
        have d3 : d g₂ ≤ 1 / 3 := by nlinarith [G.norm g₂ V.mem, sq_nonneg (a g₂)]
        have near : X₂ ≤ X + 1 / 3 := by
          have e1 := o.2.symm.trans V.start.2
          nlinarith [mul_nonneg s0.le d0.le, mul_nonneg (sub_nonneg.2 V.s1) d2.le]
        have top : ∀ e ∈ Q, e ≠ f → h j e = X₂ ∨ On (a e) (d e) X₂ 1 (p j) (v j) := fun e he _ => by
          rcases V.seen e (A.S.sub he) with e1 | e1 | ⟨-, -, e1⟩
          · exact .inl e1
          · exfalso
            have := A.S.fall e he j u (by omega) (by omega) uT.le
            have := abs_le.1 (hZ e (A.S.sub he))
            linarith [this.1]
          · exact .inr e1
        have hX₂ : X₂ ≤ Y := by
          have fin : ∀ e ∈ Q, e ≠ f → h j e = X₂ → X₂ ≤ Y := fun e he hef e1 => by
            have fl := A.S.fall e he k j (by omega) kj (by omega)
            have := G.row e (A.S.sub he)
            rcases C.others e (A.S.sub he) hef with e2 | e2 <;> linarith
          obtain ⟨e, he, e', he', hee⟩ := Finset.one_lt_card.1 (A.S.two f)
          rw [Finset.mem_erase] at he he'
          rcases top e he.2 he.1 with e1 | e1
          · exact fin e he.2 he.1 e1
          rcases top e' he'.2 he'.1 with e2 | e2
          · exact fin e' he'.2 he'.1 e2
          · exact absurd (same_ray G (A.S.sub he.2) (A.S.sub he'.2) e1 zero_le_one e2).2.symm hee
        have le : τ ≤ τ' := not_lt.1 fun hlt => A.noRow uT.le hZ (by omega) (by omega) V.mem (hX₂.trans hY) (V.back hlt)
        exact ⟨g₂, V.mem, X₂, τ, τ', t0, le, V.t1, hX₂, by rw [x1, x2]; exact V.start, V.goal⟩
      · refine ⟨g, hg, X, σ + β * (σ' - σ), σ', by nlinarith [mul_nonneg b0 (sub_nonneg.2 s1)],
          by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 s1)], s2, hX, ⟨?_, ?_⟩, by rw [x1, x2]; exact o'⟩
        · rw [y1, o.1, o'.1]; ring
        · rw [y2, o.2, o'.2]; ring
  obtain ⟨g, hg, X, σ, σ', s0, -, -, hX, o, -⟩ := inv u ku le_rfl
  refine ⟨by rw [o.1]; exact mul_ne_zero s0.ne' (A.S.apos g hg), ?_⟩
  have := mul_pos s0 (G.pos g hg)
  linarith [o.2]

/-- On the base column with the target on it, until the next *Look*. -/
theorem home {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i ≤ j) (jT : j ≤ T) (nl : ∀ k, i ≤ k → k < j → ¬ Lk k) (h1 : p i = 0) (h2 : p' i = 0) :
    p j = 0 ∧ p' j = 0 := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ j ij ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k k1 k2 => nl k k1 (by omega)
    obtain ⟨-, x1, -, β, -, -, y1, -⟩ := (A.S.step j (by omega) (by omega)).resolve_left fun hx => nl j ij (Nat.lt_succ_self j) hx.1
    exact ⟨by rw [y1, i1, i2]; ring, by rw [x1, i2]⟩

/-- **A no-caller that is low stays low while the leader sees services only**: `SevenPoorHalf.Stretch.between`, for views on the base column too. -/
theorem lowStays {i₀ k i : ℕ} (h0 : μ 0 ≤ i₀) (ik : i₀ ≤ k) (ki : k < i) (iT : i < T) (hl₀ : Lk i₀) (nl₀ : ∀ u, i₀ < u → u ≤ k → ¬ Lk u)
    {g₀ : Fin N} {X₀ s s' : ℝ} (V₀ : SevenCallerChain.Sight H a d ρ (h i₀) (p i₀) (v i₀) (p' (i₀ + 1)) (v' (i₀ + 1)) X₀ g₀ s s') {c : Fin N}
    (hc : c ∈ Q) (hlow : h k c ≤ X₀ - 7 / 6) (all : ∀ u, k < u → u < i → Lk u →
      ∃ X g σ σ', SevenCallerChain.Sight H a d ρ (h u) (p u) (v u) (p' (u + 1)) (v' (u + 1)) X g σ σ') (hl : Lk i) {g : Fin N} {X σ σ' : ℝ}
    (V : SevenCallerChain.Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') : h i c ≤ X - 5 / 6 := by
  have S := A.S
  have G := S.geo
  have key : ∀ u, k < u → u ≤ i → Lk u → ∀ X g σ σ', SevenCallerChain.Sight H a d ρ (h u) (p u) (v u) (p' (u + 1)) (v' (u + 1)) X g σ σ' →
      h u c ≤ X - 5 / 6 := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
    intro u1 u2 lu X₂ g₂ s₂ s₂' V₂
    obtain ⟨x, w1, w2, w3, w4⟩ := last_such (P := Lk) (u₀ := i₀) (k := u) ⟨i₀, le_rfl, by omega, hl₀⟩
    have near : ∀ {X₁ g₁ s₁ s₁'}, SevenCallerChain.Sight H a d ρ (h x) (p x) (v x) (p' (x + 1)) (v' (x + 1)) X₁ g₁ s₁ s₁' → X₁ - 1 / 3 ≤ X₂ := by
      intro X₁ g₁ s₁ s₁' V₁
      obtain ⟨-, β, b0, b1, o⟩ := S.leg (by omega) w2 (by omega) w3 w4 V₁
      have y1 : s₁ + β * (s₁' - s₁) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V₁.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V₁.s1)]
      have d0 := G.pos g₁ V₁.mem
      have d1 : d g₁ ≤ 1 / 3 := by nlinarith [G.norm g₁ V₁.mem, sq_nonneg (a g₁)]
      have q1 := mul_nonneg (sub_nonneg.2 y1) d0.le
      have q2 := mul_nonneg V₂.s0 (G.pos g₂ V₂.mem).le
      linarith [o.2, V₂.start.2]
    rcases Nat.lt_or_ge k x with hw | hw
    · obtain ⟨X₁, g₁, s₁, s₁', V₁⟩ := all x hw (by omega) w3
      have i1 := ih x w2 hw (by omega) w3 X₁ g₁ s₁ s₁' V₁
      have i2 := near V₁
      have fl := S.fall c hc x u (by omega) w2.le (by omega)
      have rc := G.row c (S.sub hc)
      rcases V₁.seen c (S.sub hc) with e | e | ⟨e1, -, e3⟩
      · linarith
      · linarith
      · obtain ⟨e4, rfl⟩ := same_ray G (S.sub hc) V₁.mem e3 V₁.s0 V₁.start
        have e5 : s₁' = 1 := le_antisymm V₁.t1 (not_lt.1 fun hx => e1.ne' (V₁.back (by rw [e4]; exact hx)))
        obtain ⟨-, β, -, -, o⟩ := S.leg (by omega) w2 (by omega) w3 w4 V₁
        rw [e4, e5, sub_self, mul_zero, add_zero] at o
        rcases V₂.seen g₁ V₁.mem with e | e | ⟨-, -, e⟩
        · linarith
        · linarith
        · have := level_eq G V₁.mem e (circ_of G V₁.mem o)
          linarith
    · obtain rfl : x = i₀ := by
        by_contra hne
        exact nl₀ x (by omega) hw w3
      have := near V₀
      have := S.fall c hc k u (by omega) u1.le (by omega)
      linarith
  exact key i ki le_rfl hl X g σ σ' V

/-- **What a link leaves**, three colours, after seven epochs: at a service under `X` two no-callers `c`, `c'` of rank 1 are on `X`; before it `c` was
called under `Y' ≤ X + 7/3` while `c'` was on its row, and the leader is not on its base column with its target on it. -/
theorem link (vals : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2 ∨ ρ g = 7 / 2) {t : ℕ} (h1 : μ 7 ≤ t) (tT : t < T) {c₀ : Fin N} {Y : ℝ}
    (B : Deeper H Q a d ρ κ (7 / 2) Sg h z p v t c₀ Y) : ∃ i k c c' X Y', μ 5 ≤ k ∧ k < i ∧ i < T ∧ Lk i ∧
      Sees H H₂ a d ρ a₂ d₂ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) (q i) (w i) X ∧ c ∈ Q ∧ c' ∈ Q ∧ c ≠ c' ∧ ρ c = 3 / 2 ∧ ρ c' = 3 / 2 ∧
      h i c = X ∧ h i c' = X ∧ ¬ Lk k ∧ p k ≠ 0 ∧ p k ^ 2 + (Y' - v k) ^ 2 = 1 / 9 ∧ v k < Y' ∧ h k c' = Y' - 3 / 2 ∧ Y' ≤ X + 7 / 3 := by
  have S := A.S
  have G := S.geo
  have m0 := S.mono 0 5 (by omega)
  have m1 := S.mono 5 6 (by omega)
  have m2 := S.mono 6 7 (by omega)
  obtain ⟨-, nk, off, -⟩ := S.sig t c₀ (by omega) tT B.2.1
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev 6 (by omega) t h1 tT.le
  obtain ⟨X, hX⟩ : ∃ X, Sees H H₂ a d ρ a₂ d₂ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) (q i) (w i) X := by
    refine (A.look i (by omega) (by omega) i3).resolve_right fun ⟨Z, e1, e2, _⟩ => off ?_
    obtain ⟨-, x1, -, -⟩ := (S.step i (by omega) (by omega)).resolve_right fun hx => hx.1 i3
    exact (A.home (by omega) (show i + 1 ≤ t from i2) tT.le (fun k k1 k2 => i4 k (by omega) k2) (by rw [x1, e1]) e2).1
  obtain ⟨g, σ, σ', V⟩ := hX.1
  obtain ⟨j, f, Y₀, j1, j2, C, hne, ns⟩ := S.start (by omega) i2 tT i3 i4 V B.2.2.1 (S.other (by omega) i2 tT i3 i4 V B)
  have jT : j ≤ T := by omega
  have ho := fun c (hc : c ∈ Q) hcf => C.others c (S.sub hc) hcf
  have nl : ∀ u, i < u → u < j → ¬ Lk u := fun u u1 u2 => i4 u u1 (by omega)
  obtain ⟨-, β, b0, b1, o⟩ := S.leg (by omega) j1 jT i3 nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  obtain ⟨c1, c2, -⟩ := level_le G V.mem y0 y1 o C.circ
  have lt : X < Y₀ := lt_of_le_of_ne c1 (Ne.symm hne)
  have W : ∀ c ∈ Q, c ≠ f → h i c = X ∧ h j c = Y₀ - ρ c := fun c hc hcf => by
    have r1 := G.row c (S.sub hc)
    have fl := S.fall c hc i j (by omega) j1.le jT
    rcases V.seen c (S.sub hc) with e | e | ⟨e1, -, e3⟩
    · refine ⟨e, (ho c hc hcf).resolve_left fun e' => ?_⟩
      rw [e, e'] at fl; linarith
    · exfalso
      rcases ho c hc hcf with e' | e' <;> rw [e, e'] at fl <;> linarith
    · exfalso
      obtain ⟨e4, rfl⟩ := same_ray G (S.sub hc) V.mem e3 V.s0 V.start
      have e5 : σ' = 1 := le_antisymm V.t1 (not_lt.1 fun hx => e1.ne' (V.back (by rw [e4]; exact hx)))
      rw [e4, e5, sub_self, mul_zero, add_zero] at o
      exact hne (level_eq G V.mem o C.circ)
  have key : ∀ c ∈ Q, c ≠ f → ∀ c' ∈ Q, c' ≠ f → c ≠ c' → κ c' < κ c → ∃ i k c c' X Y', μ 5 ≤ k ∧ k < i ∧ i < T ∧ Lk i ∧
      Sees H H₂ a d ρ a₂ d₂ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) (q i) (w i) X ∧ c ∈ Q ∧ c' ∈ Q ∧ c ≠ c' ∧ ρ c = 3 / 2 ∧ ρ c' = 3 / 2 ∧
      h i c = X ∧ h i c' = X ∧ ¬ Lk k ∧ p k ≠ 0 ∧ p k ^ 2 + (Y' - v k) ^ 2 = 1 / 9 ∧ v k < Y' ∧ h k c' = Y' - 3 / 2 ∧ Y' ≤ X + 7 / 3 := by
    intro c hc hcf c' hc' hcf' hcc hk
    obtain ⟨w1, w2⟩ := W c hc hcf
    have rc := G.row c (S.sub hc)
    have rc' := G.row c' (S.sub hc')
    obtain ⟨k, k1, k2, k3, k4, -⟩ := S.pend (n := 5) (by omega) hc i1 j1.le jT (by
      rw [w1, w2]; intro e; linarith) fun k k1 k2 hx => by
        rcases k1.eq_or_lt with rfl | k1
        · exact (S.sig _ c (by omega) (by omega) hx).2.1 i3
        · exact ns c hc k k1 k2 hx
    obtain ⟨-, nk, off, Y', C'⟩ := S.sig k c (by omega) (by omega) k3
    have e1 := C'.near c' (S.sub hc') hk
    have fl := S.fall c' hc' k i (by omega) k2.le (by omega)
    rw [(W c' hc' hcf').1, e1] at fl
    rw [w2] at k4
    have dp := C'.deep
    have deep' : Y' - 7 / 2 ≤ Y₀ - ρ c := dp.trans k4
    have r1 : ρ c = 3 / 2 := by
      rcases vals c (S.sub hc) with e | e | e
      · exact e
      all_goals exfalso; linarith
    have r2 : ρ c' = 3 / 2 := by
      rcases vals c' (S.sub hc') with e | e | e
      · exact e
      all_goals exfalso; linarith
    exact ⟨i, k, c, c', X, Y', k1, k2, by omega, i3, hX, hc, hc', hcc, r1, r2, w1, (W c' hc' hcf').1, nk, off, C'.circ.1, C'.circ.2,
      by rw [e1, r2], by linarith⟩
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (S.two f)
  rw [Finset.mem_erase] at hc hc'
  rcases lt_trichotomy (κ c) (κ c') with hk | hk | hk
  · exact key c' hc'.2 hc'.1 c hc.2 hc.1 (Ne.symm hcc) hk
  · exact absurd (G.key c (S.sub hc.2) c' (S.sub hc'.2) hk) hcc
  · exact key c hc.2 hc.1 c' hc'.2 hc'.1 hcc hk

/-- **The first service after the last final view before a link**: the leader saw a final phase under `Z` at `u`, and does not look again before `t`;
at `t` it is on its base column and sees a service under `X`, two no-callers of rank 1 are on `X`, and `Z - 31/12 ≤ X ≤ Z - 5/4`. -/
theorem after_final (vals : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2 ∨ ρ g = 7 / 2) {t₀ : ℕ} (h1 : μ 7 ≤ t₀) (tT : t₀ < T) {c₀ : Fin N} {Y : ℝ}
    (B : Deeper H Q a d ρ κ (7 / 2) Sg h z p v t₀ c₀ Y) : ∃ u t c c' X Z, μ 5 ≤ u ∧ u < t ∧ t < T ∧ (∀ j, u ≤ j → j ≤ t → p j = 0) ∧
      Ends H H₂ ρ (h u) (p u) (p' (u + 1)) (q u) (w u) Z ∧
      Sees H H₂ a d ρ a₂ d₂ (h t) (p t) (v t) (p' (t + 1)) (v' (t + 1)) (q t) (w t) X ∧ c ∈ Q ∧ c' ∈ Q ∧ c ≠ c' ∧ ρ c = 3 / 2 ∧ ρ c' = 3 / 2 ∧
      h t c = X ∧ h t c' = X ∧ Z - 31 / 12 ≤ X ∧ X ≤ Z - 5 / 4 := by
  have S := A.S
  have G := S.geo
  have m0 := S.mono 0 4 (by omega)
  have m1 := S.mono 4 5 (by omega)
  obtain ⟨i, k, c, c', X, Y', k1, ki, iT, hl, hX, hc, hc', hcc, rc, rc', e1, e2, nk, off, cY, cY', e3, hY⟩ := A.link vals h1 tT B
  obtain ⟨g, σ, σ', V⟩ := hX.1
  obtain ⟨i₀, i1, i2, i3, i4⟩ := S.prev 4 (by omega) k k1 (by omega)
  obtain ⟨X₀, g₀, s, s', V₀⟩ := S.sight (by omega) i2 (by omega) i3 i4 off
  have hX₀ : Y' ≤ X₀ + 1 / 3 := by
    obtain ⟨-, γ, g0, g1, o⟩ := S.leg (by omega) i2 (by omega) i3 i4 V₀
    exact (level_le G V₀.mem (by nlinarith [mul_nonneg g0 V₀.t0, mul_nonneg (sub_nonneg.2 g1) V₀.s0])
      (by nlinarith [mul_nonneg g0 (sub_nonneg.2 V₀.t1), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 V₀.s1)]) o ⟨cY, cY'⟩).2.1
  -- the last final view
  have hex : ∃ u, k ≤ u ∧ u < i ∧ (Lk u ∧ ¬ ∃ X, Sees H H₂ a d ρ a₂ d₂ (h u) (p u) (v u) (p' (u + 1)) (v' (u + 1)) (q u) (w u) X) := by
    by_contra hno
    have := A.lowStays (by omega) i2.le ki iT i3 (fun u u1 u2 => by
      rcases u2.eq_or_lt with rfl | u2
      · exact nk
      · exact i4 u u1 u2) V₀ hc' (by linarith) (fun u u1 u2 hu => by
        by_contra hcon
        exact hno ⟨u, u1.le, u2, hu, fun ⟨X, h9, _⟩ => hcon ⟨X, h9⟩⟩) hl V
    linarith
  obtain ⟨u, u1, u2, ⟨u3, u4⟩, u5⟩ := last_such hex
  obtain ⟨Z, hZ⟩ := (A.look u (by omega) (by omega) u3).resolve_left u4
  -- the next *Look*
  have hex : ∃ t, u < t ∧ Lk t := ⟨i, u2, hl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hex := ⟨_, rfl⟩
  have t1 : u < t ∧ Lk t := ht ▸ Nat.find_spec hex
  have ti : t ≤ i := ht ▸ Nat.find_min' hex ⟨u2, hl⟩
  have t2 : ∀ x, u < x → x < t → ¬ Lk x := fun x x1 x2 hx => Nat.find_min hex (ht ▸ x2) ⟨x1, hx⟩
  obtain ⟨t1, t3⟩ := t1
  have col : ∀ j, u ≤ j → j ≤ t → p j = 0 := fun j j1 j2 => by
    rcases j1.eq_or_lt with rfl | j1
    · exact hZ.1
    · obtain ⟨-, x1, -, -⟩ := (S.step u (by omega) (by omega)).resolve_right fun hx => hx.1 u3
      exact (A.home (by omega) (show u + 1 ≤ j from j1) (by omega) (fun x x1 x2 => t2 x (by omega) (by omega)) (by rw [x1, hZ.1]) hZ.2.1).1
  have good : ∀ x, u < x → x < i → Lk x →
      ∃ X, Sees H H₂ a d ρ a₂ d₂ (h x) (p x) (v x) (p' (x + 1)) (v' (x + 1)) (q x) (w x) X := fun x x1 x2 hx => by
    by_contra hcon
    exact u5 x x1 x2 ⟨hx, hcon⟩
  have main : ∃ X₁, Sees H H₂ a d ρ a₂ d₂ (h t) (p t) (v t) (p' (t + 1)) (v' (t + 1)) (q t) (w t) X₁ ∧ h t c = X₁ ∧ h t c' = X₁ := by
    rcases ti.eq_or_lt with rfl | ti
    · exact ⟨X, hX, e1, e2⟩
    · obtain ⟨X₁, hX₁⟩ := good t t1 ti t3
      obtain ⟨g₁, τ, τ', V₁⟩ := hX₁.1
      have top : ∀ x ∈ Q, ρ x = 3 / 2 → h i x = X → h t x = X₁ := fun x hx rx ex => by
        rcases V₁.seen x (S.sub hx) with e | e | ⟨-, -, e⟩
        · exact e
        · exfalso
          have := A.lowStays (by omega) le_rfl ti iT t3 (fun y y1 y2 => by omega) V₁ hx (by rw [e, rx]; linarith)
            (fun y y1 y2 hy => (good y (by omega) y2 hy).imp fun _ h9 => h9.1) hl V
          linarith
        · exfalso
          have := e.1
          rw [col t t1.le le_rfl, one_mul] at this
          exact S.apos x (S.sub hx) this.symm
      exact ⟨X₁, hX₁, top c hc rc e1, top c' hc' rc' e2⟩
  obtain ⟨X₁, hX₁, f1, f2⟩ := main
  have q1 := abs_le.1 (hZ.2.2.1 c (S.sub hc))
  have q2 := abs_le.1 (hZ.2.2.1 c' (S.sub hc'))
  have d1 := S.fall c hc u t (by omega) t1.le (by omega)
  have d2 := S.fall c hc t i (by omega) ti iT.le
  have d3 := S.fall c' hc' k u (by omega) u1 (by omega)
  rw [rc] at q1
  rw [rc'] at q2
  exact ⟨u, t, c, c', X₁, Z, by omega, t1, by omega, col, hZ, hX₁, hc, hc', hcc, rc, rc', f1, f2, by linarith [q2.1], by linarith [q1.2]⟩

/-- **The way home.**  At `i` the leader is on its base column and sees a service under `X`, which is `5/4` or more below the level `Z` of a final view at
`u`; a no-caller `c` of rank 1 and a follower `g` of rank 3 of its half are on `X`; and it stays on the column until `u`.  This is impossible: `g`
was told a low place before `i`, and between that signal and `i` the leader came home, by a follower on its row or through a final view. -/
theorem wayHome {i u : ℕ} (h1 : μ 4 ≤ i) (iu : i < u) (uT : u < T) {X : ℝ}
    (hX : Sees H H₂ a d ρ a₂ d₂ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) (q i) (w i) X) (col : ∀ j, i ≤ j → j ≤ u → p j = 0) {Z : ℝ}
    (hXZ : X ≤ Z - 5 / 4) (hZ : ∀ g ∈ H, |h u g - (Z - ρ g)| ≤ 1 / 4) {c : Fin N} (hc : c ∈ E) (rc : ρ c = 3 / 2) (ec : h i c = X)
    (zc : |h u c - (Z - ρ c)| ≤ 1 / 4) {g : Fin N} (hg : g ∈ H) (rg : ρ g = 7 / 2) : False := by
  have S := A.S
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 2 (by omega)
  have m2 := S.mono 2 3 (by omega)
  have m3 := S.mono 3 4 (by omega)
  obtain ⟨⟨g₃, σ, σ', V⟩, -⟩ := hX
  have pi : p i = 0 := col i le_rfl iu.le
  have vi : v i = X := by
    have := V.start.1
    rw [pi] at this
    have : σ = 0 := (mul_eq_zero.1 this.symm).resolve_right (S.apos g₃ V.mem)
    rw [V.start.2, this]; ring
  have top : ∀ f ∈ H, h i f = X := fun f hf => by
    rcases V.seen f hf with e | e | ⟨-, -, e⟩
    · exact e
    · exact absurd e (A.noRow uT.le hZ (by omega) iu.le hf hXZ)
    · exfalso
      have := e.1
      rw [pi, one_mul] at this
      exact S.apos f hf this.symm
  have zc := abs_le.1 zc
  have zg := abs_le.1 (hZ g hg)
  rw [rc] at zc
  rw [rg] at zg
  have eg := top g hg
  -- `g` comes down by `3/2` before it obeys a last signal
  have drop : ∃ j, i ≤ j ∧ j ≤ u ∧ (∀ k, i ≤ k → k < j → ¬ Ls k g) ∧ h j g ≤ X - 3 / 2 := by
    by_cases hex : ∃ k, i ≤ k ∧ k < u ∧ Ls k g
    · obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
      have k1 : i ≤ k ∧ k < u ∧ Ls k g := hk ▸ Nat.find_spec hex
      obtain ⟨k1, k2, k3⟩ := k1
      refine ⟨k, k1, k2.le, fun x x1 x2 hx => Nat.find_min hex (hk ▸ x2) ⟨x1, by omega, hx⟩, ?_⟩
      obtain ⟨Ξ, r1, r2⟩ := A.rest k g (by omega) (by omega) k3
      have q1 := abs_le.1 (r1 (k + 1) (Nat.lt_succ_self k) (by omega) fun x x1 x2 => by omega)
      have q2 := abs_le.1 (r2 c hc)
      rw [(S.last k g (by omega) (by omega) k3).2.2.2.2.1, rg] at q1
      rw [rc] at q2
      have := A.down c hc i k (by omega) k1 (by omega)
      linarith [q1.2, q2.1]
    · refine ⟨u, iu.le, le_rfl, fun k k1 k2 hx => hex ⟨k, k1, k2, hx⟩, ?_⟩
      have := A.down c hc i u (by omega) iu.le uT.le
      linarith [zc.1, zg.2]
  obtain ⟨j', j1, j2, nL, low⟩ := drop
  obtain ⟨k, k1, k2, k3, k4⟩ := A.event (n := 3) (by omega) hg h1 j1 (by omega) (by rw [eg]; intro e; linarith)
  have ki : k < i := by
    by_contra hcon
    rcases k3 with k3 | k3
    · exact (S.sig k g (by omega) (by omega) k3).2.2.1 (col k (by omega) (by omega))
    · exact nL k (by omega) k2 k3
  have k3 : Sg k g := k3.resolve_right fun hx => by
    have := abs_le.1 (S.drift k g (by omega) hx i i j' ki le_rfl j1 (by omega) k4).1
    linarith [this.1]
  obtain ⟨-, nk, off, Y₂, C⟩ := S.sig k g (by omega) (by omega) k3
  have hY : Y₂ ≤ X + 2 := by
    have := (S.after k g (by omega) k3 j' j' k2 le_rfl (by omega) k4).1
    linarith [C.deep]
  -- the last time off the base column
  obtain ⟨x, x1, x2, x3, x4⟩ := last_such (P := fun j => p j ≠ 0) (u₀ := k) (k := i) ⟨k, le_rfl, ki, off⟩
  have col2 : ∀ j, x < j → j ≤ u → p j = 0 := fun j y1 y2 => (Nat.lt_or_ge j i).elim (fun hj => not_not.1 (x4 j y1 hj)) fun hj => col j hj y2
  have px := col2 (x + 1) (Nat.lt_succ_self x) (by omega)
  obtain ⟨nx, z1, z2, γ, g0, g1, y1, y2⟩ := (S.step x (by omega) (by omega)).resolve_left fun hx => x3 (hx.2.1 ▸ px)
  obtain ⟨y, w1, w2, w3, w4⟩ := S.prev 2 (by omega) x (k1.trans x1) (by omega)
  obtain ⟨X₁, f, τ, τ', V₁⟩ := S.sight (by omega) w2 (by omega) w3 w4 x3
  obtain ⟨o', β, b0, b1, o⟩ := S.leg (by omega) w2 (by omega) w3 w4 V₁
  have af := S.apos f V₁.mem
  have s0 : 0 ≤ τ + β * (τ' - τ) := by nlinarith [mul_nonneg b0 V₁.t0, mul_nonneg (sub_nonneg.2 b1) V₁.s0]
  have sne : τ + β * (τ' - τ) ≠ 0 := fun e => x3 (by rw [o.1, e, zero_mul])
  have mix : τ + β * (τ' - τ) + γ * (τ' - (τ + β * (τ' - τ))) = 0 := by
    refine (mul_eq_zero.1 (?_ : _ * a f = 0)).resolve_right af
    rw [px, o.1, o'.1] at y1
    linear_combination -y1
  have t0 : τ' = 0 := (mix_zero s0 V₁.t0 g0 g1 mix).resolve_left sne
  have back := V₁.back (lt_of_le_of_ne (t0 ▸ V₁.s0) fun e => sne (by rw [← e, t0]; ring))
  have vx : v (x + 1) = X₁ := by
    rw [y2, o.2, o'.2]
    linear_combination (-d f) * mix
  -- a final view between the two
  by_cases hex : ∃ j, x < j ∧ j < i ∧ Lk j ∧ ¬ ∃ X, Sees H H₂ a d ρ a₂ d₂ (h j) (p j) (v j) (p' (j + 1)) (v' (j + 1)) (q j) (w j) X
  · obtain ⟨j, a1, a2, a3, a4⟩ := hex
    obtain ⟨Z₂, e1, -, e3, -⟩ := (A.look j (by omega) (by omega) a3).resolve_left a4
    have q1 := abs_le.1 (e3 g hg)
    have := (S.after k g (by omega) k3 j i (by omega) a2.le (by omega) fun x x1 x2 => k4 x x1 (by omega)).2.1
    rw [rg] at q1
    exact (A.trap (by omega) (by omega) (by omega) k3 C (Z := Z₂) (by linarith [q1.2]) e3).1 e1
  · have inv : ∀ j, x + 1 ≤ j → j ≤ i → v j = X₁ ∧ ∃ f ∈ H, ∃ θ, On (a f) (d f) X₁ θ (p' j) (v' j) := by
      intro j xj
      induction j, xj using Nat.le_induction with
      | base => exact fun _ => ⟨vx, f, V₁.mem, τ', by rw [z1, z2]; exact o'⟩
      | succ j xj ih =>
        intro ji
        obtain ⟨i1, f₂, hf₂, θ, o₂⟩ := ih (by omega)
        have pj := col2 j xj (by omega)
        have pj' := col2 (j + 1) (by omega) (by omega)
        rcases S.step j (by omega) (by omega) with ⟨hj, r1, r2, -⟩ | ⟨hj, r1, r2, β, b0, b1, t1, t2⟩
        · have : ∃ X, Sees H H₂ a d ρ a₂ d₂ (h j) (p j) (v j) (p' (j + 1)) (v' (j + 1)) (q j) (w j) X := by
            by_contra hcon
            exact hex ⟨j, xj, by omega, hj, hcon⟩
          obtain ⟨X₃, ⟨g₄, ζ, ζ', V₄⟩, -⟩ := this
          have e0 : ζ = 0 := by
            have := V₄.start.1
            rw [pj] at this
            exact (mul_eq_zero.1 this.symm).resolve_right (S.apos g₄ V₄.mem)
          have e1 : X₃ = X₁ := by
            have := V₄.start.2
            rw [e0, i1] at this
            linarith
          subst e1
          exact ⟨by rw [r2, i1], g₄, V₄.mem, ζ', V₄.goal⟩
        · have e0 : β * θ = 0 := by
            refine (mul_eq_zero.1 (?_ : _ * a f₂ = 0)).resolve_right (S.apos f₂ hf₂)
            rw [pj', pj, o₂.1] at t1
            linear_combination -t1
          refine ⟨by rw [t2, i1, o₂.2]; linear_combination (-d f₂) * e0, f₂, hf₂, θ, by rw [r1, r2]; exact o₂⟩
    have e1 : X = X₁ := vi.symm.trans (inv i (by omega) le_rfl).1
    have rf := G.row f V₁.mem
    have := A.low V₁.mem hc (t := y) (u := i) (by omega) (by omega) (by omega) (by rw [back, ec, rc]; linarith)
    rw [top f V₁.mem, back] at this
    linarith

end Side

/-- **No link with a follower of rank 3**, three colours: if some follower of one of the two halves has rank 3, no no-caller of the first half is told a
greater rank after the seventh epoch. -/
theorem no_link {a₂ d₂ : Fin N → ℝ} {Lk Lk₂ : ℕ → Prop} {Sg Ls Sg₂ Ls₂ : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ} {p v p' v' q w q' w' : ℕ → ℝ}
    {μ : ℕ → ℕ} {T : ℕ} (A : Side H Q H₂ E a d ρ κ a₂ d₂ Lk Sg Ls h z p v p' v' q w μ T)
    (B : Side H₂ Q₂ H E a₂ d₂ ρ κ₂ a d Lk₂ Sg₂ Ls₂ h z q w q' w' p v μ T)
    (vals : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2 ∨ ρ g = 7 / 2) {g : Fin N} (hg : g ∈ H ∨ g ∈ H₂) (rg : ρ g = 7 / 2) {t₀ : ℕ} (h1 : μ 7 ≤ t₀)
    (tT : t₀ < T) {c₀ : Fin N} {Y : ℝ} : ¬ Deeper H Q a d ρ κ (7 / 2) Sg h z p v t₀ c₀ Y := by
  intro hB
  have S := A.S
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 2 (by omega)
  have m2 := S.mono 2 4 (by omega)
  have m3 := S.mono 4 5 (by omega)
  obtain ⟨u, t, c, c', X, Z, u1, ut, tT, col, hZ, hX, hc, hc', hcc, rc, rc', e1, e2, low, up⟩ := A.after_final vals h1 tT hB
  obtain ⟨-, -, z1, z2, z3⟩ := hZ
  have hcH := S.sub hc
  have hcH' := S.sub hc'
  have fall : ∀ j, u ≤ j → j ≤ t → X ≤ h j c := fun j j1 j2 => e1 ▸ S.fall c hc j t (by omega) j2 (by omega)
  rcases hg with hg | hg
  · -- in the same half
    obtain ⟨⟨g₁, τ, τ', V⟩, -⟩ := hX
    have zg := abs_le.1 (z1 g hg)
    rw [rg] at zg
    rcases V.seen g hg with e | e | ⟨-, -, e⟩
    · have := A.high hg (A.mem hc) (by omega) ut.le tT.le (z1 c hcH) (z1 g hg)
      linarith
    · obtain ⟨k, k1, k2, k3, k4⟩ := A.told (n := 4) (by omega) hg (A.mem hc) u1 ut.le tT.le (by rw [e, rg]; intro e'; linarith [zg.1])
        (by rw [e, e1, rc]; linarith)
      obtain ⟨-, -, off, Y₂, C⟩ := S.sig k g (by omega) (by omega) k3
      have ku : k < u := by
        by_contra hcon
        exact off (col k (by omega) k2.le)
      rw [e, rg] at k4
      exact (A.trap (by omega) ku.le (by omega) k3 C (Z := Z) (by linarith [C.deep]) z1).1 (col u le_rfl ut.le)
    · have := e.1
      rw [col t ut.le le_rfl, one_mul] at this
      exact S.apos g hg this.symm
  -- in the other half
  have S₂ := B.S
  have G₂ := S₂.geo
  have zg := abs_le.1 (z2 g hg)
  rw [rg] at zg
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ j, P j ↔ (q j = 0 ∧ q' j = 0) ∨ ∃ f ∈ H₂, ∃ Ξ θ θ', 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ θ' ∧ θ' ≤ 1 ∧
      On (a₂ f) (d₂ f) Ξ θ (q j) (w j) ∧ On (a₂ f) (d₂ f) Ξ θ' (q' j) (w' j) ∧ Z - 5 / 4 < Ξ := ⟨_, fun _ => Iff.rfl⟩
  -- the follower of rank 3 under a level on which `c` is
  have bad : ∀ j, u ≤ j → j ≤ t → (∀ k, u ≤ k → k ≤ j → P k) → Seen1 (a₂ g) (d₂ g) (ρ g) (h j c) (h j g) (q j) (w j) →
      h j c ≤ Z - 5 / 4 → False := by
    intro j j1 j2 hj sg le
    have f1 := fall j j1 j2
    rcases sg with e | e | ⟨-, -, e⟩
    · have := B.high hg (A.mem hc) (by omega) j1 (by omega) (z1 c hcH) (z2 g hg)
      linarith
    · obtain ⟨k, k1, k2, k3, k4⟩ := B.told (n := 4) (by omega) hg (A.mem hc) u1 j1 (by omega) (by rw [e, rg]; intro e'; linarith [zg.1])
        (by rw [e, rg, rc]; linarith)
      obtain ⟨-, -, off, Y₂, C⟩ := S₂.sig k g (by omega) (by omega) k3
      rw [e, rg] at k4
      have hY : Y₂ ≤ Z - 5 / 4 := by linarith [C.deep]
      rcases Nat.lt_or_ge k u with ku | ku
      · obtain ⟨r1, r2⟩ := B.trap (by omega) ku.le (by omega) k3 C hY z2
        rcases z3 with z3 | z3
        · exact r1 z3
        · linarith
      · rcases (hP k).1 (hj k ku k2.le) with ⟨r1, -⟩ | ⟨f, hf, Ξ, θ, θ', t1, t2, -, -, o, -, r⟩
        · exact off r1
        · have := (level_le G₂ hf t1 t2 o C.circ).1
          linarith
    · rcases (hP j).1 (hj j j1 le_rfl) with ⟨r1, -⟩ | ⟨f, hf, Ξ, θ, θ', t1, t2, -, -, o, -, r⟩
      · have := e.1
        rw [r1, one_mul] at this
        exact S₂.apos g hg this.symm
      · have := (level_le G₂ hf t1 t2 o (circ_of G₂ hg e)).1
        linarith
  -- the state of the other leader at the final view
  have start : P u := by
    obtain ⟨i, i1, i2, i3, i4⟩ := S₂.prev 4 (by omega) u u1 (by omega)
    obtain ⟨-, x1, x2, -⟩ := (S₂.step i (by omega) (by omega)).resolve_right fun hx => hx.1 i3
    rcases B.look i (by omega) (by omega) i3 with ⟨X₃, hX₃⟩ | ⟨Z₃, r1, r2, -⟩
    swap
    · exact (hP u).2 (.inl (B.home (by omega) (show i + 1 ≤ u from i2) (by omega) (fun k k1 k2 => i4 k (by omega) k2) (by rw [x1, r1]) r2))
    obtain ⟨g₃, σ, σ', V⟩ := id hX₃.1
    have a3 := S₂.apos g₃ V.mem
    have legs : ∀ j, i < j → j ≤ u → ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ On (a₂ g₃) (d₂ g₃) X₃ θ (q j) (w j) ∧ On (a₂ g₃) (d₂ g₃) X₃ σ' (q' j) (w' j) := by
      intro j j1 j2
      obtain ⟨o', β, b0, b1, o⟩ := S₂.leg (by omega) j1 (by omega) i3 (fun k k1 k2 => i4 k k1 (by omega)) V
      exact ⟨_, by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0],
        by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)], o, o'⟩
    obtain ⟨θ, t0, t1, o, o'⟩ := legs u i2 le_rfl
    by_cases hx : Z - 5 / 4 < X₃
    · exact (hP u).2 (.inr ⟨g₃, V.mem, X₃, θ, σ', t0, t1, V.t0, V.t1, o, o', hx⟩)
    have hx := not_lt.1 hx
    have qu : q u = 0 := by
      refine z3.resolve_right fun r => ?_
      have := mul_nonneg t0 (G₂.pos g₃ V.mem).le
      linarith [o.2]
    rcases V.t0.eq_or_lt with s0 | s0
    · exact (hP u).2 (.inl ⟨qu, by rw [o'.1, ← s0, zero_mul]⟩)
    exfalso
    have col₂' : ∀ j, i < j → j ≤ u → q j = 0 := by
      intro j j1 j2
      obtain ⟨θ₁, a1, a2, o₁, o₁'⟩ := legs j j1 j2
      obtain ⟨-, β, b0, b1, o₂⟩ := S₂.go (by omega) j2 (by omega) (fun k k1 k2 => i4 k (by omega) k2) o₁' o₁
      have := o₂.1
      rw [qu] at this
      have := (mul_eq_zero.1 this.symm).resolve_right a3
      have := (mix_zero a1 V.t0 b0 b1 this).resolve_right s0.ne'
      rw [o₁.1, this, zero_mul]
    have col₂ : ∀ j, i ≤ j → j ≤ u → q j = 0 := fun j j1 j2 => by
      rcases j1.eq_or_lt with rfl | j1
      · rw [← x1]; exact col₂' _ (Nat.lt_succ_self _) i2
      · exact col₂' j j1 j2
    -- one of the two no-callers is on the level
    have top : ∀ x ∈ Q, ρ x = 3 / 2 → h i x = X₃ ∨ On (a x) (d x) X₃ 1 (p i) (v i) := fun x hx' rx => by
      rcases hX₃.2 x (S.sub hx') with e | e | ⟨-, -, e⟩
      · exact .inl e
      · exact absurd e (A.noRow (by omega) z1 (by omega) i2.le (S.sub hx') hx)
      · exact .inr e
    have fin : ∀ x ∈ Q, ρ x = 3 / 2 → h i x = X₃ → False := fun x hx' rx e =>
      B.wayHome i1 i2 (by omega) hX₃ col₂ hx z2 (A.mem hx') rx e (z1 x (S.sub hx')) hg rg
    rcases top c hc rc with e | e
    · exact fin c hc rc e
    rcases top c' hc' rc' with e' | e'
    · exact fin c' hc' rc' e'
    · exact hcc (same_ray G hcH hcH' e zero_le_one e').2.symm
  -- from one time to the next
  have all : ∀ j, u ≤ j → j ≤ t → ∀ k, u ≤ k → k ≤ j → P k := by
    intro j uj
    induction j, uj using Nat.le_induction with
    | base => intro _ k k1 k2; obtain rfl : k = u := by omega
              exact start
    | succ j uj ih =>
      intro jt k k1 k2
      have ih := ih (by omega)
      rcases Nat.lt_or_ge k (j + 1) with hk | hk
      · exact ih k k1 (by omega)
      obtain rfl : k = j + 1 := by omega
      have now := ih j uj le_rfl
      rcases S₂.step j (by omega) (by omega) with ⟨hl, x1, x2, -⟩ | ⟨hl, x1, x2, β, b0, b1, y1, y2⟩
      · rcases B.look j (by omega) (by omega) hl with ⟨X₃, ⟨g₃, σ, σ', V⟩, cr⟩ | ⟨Z₃, r1, r2, -⟩
        swap
        · exact (hP _).2 (.inl ⟨by rw [x1, r1], r2⟩)
        refine (hP _).2 (.inr ⟨g₃, V.mem, X₃, σ, σ', V.s0, V.s1, V.t0, V.t1, by rw [x1, x2]; exact V.start, V.goal, ?_⟩)
        by_contra hx
        have hx := not_lt.1 hx
        rcases cr c hcH with e | e | ⟨-, -, e⟩
        · exact bad j uj (by omega) ih (e ▸ V.seen g hg) (e ▸ hx)
        · have := fall j uj (by omega)
          rw [e, rc] at this
          linarith
        · have := e.1
          rw [col j uj (by omega), one_mul] at this
          exact S.apos c hcH this.symm
      · rcases (hP j).1 now with ⟨r1, r2⟩ | ⟨f, hf, Ξ, θ, θ', t1, t2, t3, t4, o, o', r⟩
        · exact (hP _).2 (.inl ⟨by rw [y1, r1, r2]; ring, by rw [x1, r2]⟩)
        · refine (hP _).2 (.inr ⟨f, hf, Ξ, θ + β * (θ' - θ), θ', by nlinarith [mul_nonneg b0 t3, mul_nonneg (sub_nonneg.2 b1) t1],
            by nlinarith [mul_nonneg b0 (sub_nonneg.2 t4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t2)], t3, t4, ⟨?_, ?_⟩,
            by rw [x1, x2]; exact o', r⟩)
          · rw [y1, o.1, o'.1]; ring
          · rw [y2, o.2, o'.2]; ring
  exact bad t ut.le le_rfl (all t ut.le le_rfl) (by rw [e1]; exact hX.2 g hg) (by rw [e1]; exact up)

end numbers

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **What a leader sees in a run**, with both halves: a service, or a final phase from its base column, on which it stays. -/
theorem look_both (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) :
    (∃ X, Sees (halfOf (plc r α c s) b) (halfOf (plc r α c s) b') (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (sigA w.1.col (plc r α c s) b') (sigD w.1.col (plc r α c s) b') (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2
      ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 ((plc r α c k l').1 - b') (plc r α c k l').2 X) ∨
    ∃ Z, Ends (halfOf (plc r α c s) b) (halfOf (plc r α c s) b') (below w.1.col) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b)
      ((tgt r α c (k + 1) l).1 - b) ((plc r α c k l').1 - b') (plc r α c k l').2 Z := by
  have D := F.duo
  have h₀ := F.team le_rfl (h1.trans h2.le)
  have h := F.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hq
  obtain ⟨q1, q2⟩ := F.quiet k h1 h2.le
  have hin : ∀ β p, Leads (plc r α c k) β p → ¬ Outside β (plc r α c k p).1 := fun β p hp => (F.near k h1 h2.le β p hp).2
  have ne : ∀ f, Foll w.1.n (plc r α c k f).1 → f ≠ l := fun f hf e' => h.not_foll (D.lead k) (e' ▸ hf)
  have rows : ∀ {Ξ g}, gap w.1.col (plc r α c k) Ξ g = 0 → (plc r α c k g).2 = Ξ - below w.1.col g := fun {Ξ g} hg => by
    unfold gap at hg
    rw [row_at] at hg; linarith
  have on : ∀ {g Ξ σ}, g ∈ halfOf (plc r α c s) b' → plc r α c k l' = onWay b' Ξ (signalFor w.1.col (plc r α c k) b' Ξ g) σ →
      On (sigA w.1.col (plc r α c s) b' g) (sigD w.1.col (plc r α c s) b' g) Ξ σ ((plc r α c k l').1 - b') (plc r α c k l').2 := fun {g Ξ σ} hg e1 => by
    rw [on_iff, ← h₀.same_signal h (mem_half.1 hg).1]
    exact e1
  have view : ∀ {Ξ}, View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (far (plc r α c s) b) (fun g => (plc r α c k g).2) Ξ ((plc r α c k l).1 - b) (plc r α c k l).2 ((tgt r α c (k + 1) l).1 - b)
      (tgt r α c (k + 1) l).2 → ∃ g σ σ', SevenCallerChain.Sight (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b)
      (sigD w.1.col (plc r α c s) b) (below w.1.col) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2
      ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 Ξ g σ σ' := by
    rintro Ξ ⟨a1, g, hg, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, -⟩
    exact ⟨g, σ, σ', hg, s0, s1, t0, t1, o1, o2, a1, c1, c2⟩
  by_cases hS : SeesFinal r α c k l
  · obtain ⟨a, ha, Ξ, hI⟩ := id hS
    by_cases hx : (plc r α c k l).1 = b
    · right
      have hex : ∃ f, Foll w.1.n (plc r α c k f).1 ∧ gap w.1.col (plc r α c k) Ξ f = 0 := by
        obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
        have h8 := F.n8
        obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
        obtain ⟨i1, k1⟩ := (hNK g).1 hg
        obtain ⟨i2, k2⟩ := (hNK g').1 hg'
        rcases SevenSeenInside.one_off D (D.lead k) hI i1 i2 k1 k2 hne with h | h
        · exact ⟨g, (D.inner k i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
        · exact ⟨g', (D.inner k i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
      obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h D.even (D.lead k) hT q2 q1 hin ha hI hex
      have base : zt.1 = b := by
        rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      have near : ∀ g, Foll w.1.n (plc r α c k g).1 → |(plc r α c k g).2 - (Ξ - below w.1.col g)| ≤ 1 / 4 := fun g hg =>
        (hI.1 _ (SevenSeenInside.mem_seenBy (ne g hg)) hg).1
      refine ⟨Ξ, by rw [hx, sub_self], ?_, fun g hg => near g ((same_half h₀ h).1 hg).1, fun g hg => near g ((same_half h₀ h).1 hg).1, ?_⟩
      · rw [hz]; unfold partWay; simp only; rw [base, hx]; ring
      · by_cases hx' : (plc r α c k l').1 = b'
        · exact .inl (by rw [hx', sub_self])
        · right
          obtain ⟨-, f, hf, hfo, σ, s0, s1, e1⟩ := SevenSeenOver.off_ray hI ne (D.lead' k) hx'
          have hm := (same_half (b := b') h₀ h).2 ⟨hf, hfo⟩
          have G := geo_of h₀ D.even (by have := F.n8; omega) (D.lead' s).1
          have o := (on hm e1).2
          have d0 := G.pos f hm
          have d1 : sigD w.1.col (plc r α c s) b' f ≤ 1 / 3 := by nlinarith [G.norm f hm, sq_nonneg (sigA w.1.col (plc r α c s) b' f)]
          nlinarith [mul_nonneg (sub_nonneg.2 s1) d0.le]
    · left
      obtain ⟨g0, -⟩ := SevenSeenOver.off_ray hI ne (D.lead k) hx
      exact ⟨Ξ, view (final_view h₀ h D.even (D.lead k) hT q2 q1 hin ha hI hx),
        fun g hg => .inr (.inl (rows (g0 g ((same_half h₀ h).1 hg).1)))⟩
  · left
    obtain ⟨a, Ξ, hI⟩ := (F.view k h1 h2 b l (D.lead k) hq).resolve_right hS
    obtain ⟨S₀, -⟩ := serve_of h (D.lead k) hI
    obtain ⟨S, O⟩ := lead_look h (D.lead k) hT hI hS
    have V := view_of h₀ h (D.lead k) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    refine ⟨Ξ, view V, fun g hg => ?_⟩
    obtain ⟨hf, ho⟩ := (same_half h₀ h).1 hg
    rcases (S₀.foll g hf).2 with ⟨-, h9 | h9⟩ | ⟨a1, -, a3, β, p, hp, hpo, hpt, -⟩
    · exact .inl h9
    · exact .inr (.inl h9)
    · rcases a3.eq_or_lt with h9 | a3
      · exact .inl h9
      rcases a1.eq_or_lt with h9 | a1
      · exact .inr (.inl h9.symm)
      obtain rfl := own_unique hp.1 (D.lead' k).1 (h.onCol hf) hpo ho
      obtain rfl := h.lead_one hp (D.lead' k)
      exact .inr (.inr ⟨a1, a3, on hg (by rw [onWay_one]; exact hpt)⟩)

/-- **From `Field` to `Side`**, exactly three colours. -/
theorem side_of (F : Field r α c e b b' l l' s T) (h3 : (palette w.1.col).card = 3)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) (hQ' : 3 ≤ (noCallers r α c b' b l' l s).card) {m : ℕ} (E : r.Epoch s m) {μ : ℕ → ℕ}
    (m0 : m ≤ μ 0) (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 7, r.Epoch (μ n) (μ (n + 1))) (h7 : μ 7 ≤ T) {E' : Finset (Fin w.1.n)}
    (hE : E' = noCallers r α c b b' l l' s ∪ noCallers r α c b' b l' l s) :
    Side (halfOf (plc r α c s) b) (noCallers r α c b b' l l' s) (halfOf (plc r α c s) b') E'
      (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col) (far (plc r α c s) b)
      (sigA w.1.col (plc r α c s) b') (sigD w.1.col (plc r α c s) b')
      (fun k => r.Looks k l) (SevenCallerChain.Called r α c b s) (Rested r α c b s) (fun k g => (plc r α c k g).2) (fun k g => (tgt r α c k g).2)
      (fun k => (plc r α c k l).1 - b) (fun k => (plc r α c k l).2) (fun k => (tgt r α c k l).1 - b) (fun k => (tgt r α c k l).2)
      (fun k => (plc r α c k l').1 - b') (fun k => (plc r α c k l').2) μ T := by
  have S := stretch_of F (fun u g a1 a2 _ => hO u g a1 a2) hQ E m0 mono Es h7
  have S' := stretch_of F.symm (fun u g a1 a2 _ => hO u g a1 a2) hQ' E m0 mono Es h7
  have hD : ((palette w.1.col).card : ℝ) + 1 / 2 = 7 / 2 := by rw [h3]; norm_num
  rw [hD] at S S'
  have sm := E.1
  have m7 := mono 0 7 (by omega)
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  subst hE
  refine ⟨S, Finset.subset_union_left, fun g hg => ?_, fun k f k1 k2 hx => ?_, fun k k1 k2 hl => look_both F (by omega) k2 hl⟩
  · rcases Finset.mem_union.1 hg with hg | hg
    · exact S.fall g hg
    · exact S'.fall g hg
  · obtain ⟨Ξ, K⟩ := hO k f (by omega) k2 hx.2
    have hk := F.team (show s ≤ k by omega) k2.le
    refine ⟨Ξ, fun j kj jT hi => ?_, fun g hg => ?_⟩
    · have nm := idle_moves F hx.1 (show s ≤ k + 1 by omega) jT hi
      obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := SevenApartTwo.drift F.duo (show k + 1 ≤ j from kj) nm
      rw [(F.duo.look hx.2.2.1.1).2.1] at i1
      have a1 := abs_le.1 K.own
      have a2 := abs_le.1 K.aim
      have b1' := sub_nonneg.2 b1
      show |(plc r α c j f).2 - row Ξ (rk (palette w.1.col) (w.1.col f))| ≤ 1 / 4
      rw [i1, abs_le]
      constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 a2.1), mul_nonneg b0 (sub_nonneg.2 a2.2),
        mul_nonneg b1' (sub_nonneg.2 a1.1), mul_nonneg b1' (sub_nonneg.2 a1.2)]
    · have fg : Foll w.1.n (plc r α c k g).1 := by
        rcases Finset.mem_union.1 hg with hg | hg
        · exact ((same_half h₀ hk).1 (S.sub hg)).1
        · exact ((same_half h₀ hk).1 (S'.sub hg)).1
      by_cases hgf : g = f
      · subst hgf; exact K.own
      · exact K.near g fg hgf

/-- **Some follower has the third colour** (the colours of a team are ordered by `rk`). -/
def ThirdFollows (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s : ℕ) : Prop :=
  ∃ g, Foll w.1.n (plc r α c s g).1 ∧ rk (palette w.1.col) (w.1.col g) = 3

/-- **No late link**: exactly three colours, even `n ≥ 12`, some follower has the third colour; eight epochs after `s` no no-caller is told a greater
rank than its own. -/
theorem not_told (F : Field r α c e b b' l l' s T) (hn : 12 ≤ w.1.n) (h3 : (palette w.1.col).card = 3) (h3' : ThirdFollows r α c s)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) {m t : ℕ} (E : r.EpochsBetween 8 s m) (h1 : m ≤ t) (h2 : t < T)
    {f : Fin w.1.n} {Y : ℝ} : ¬ Told r α c b b' l l' s t f Y := by
  intro hB
  obtain ⟨m₀, E₀, E⟩ := E
  have E : r.EpochsBetween 7 m₀ m := E
  obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E
  have sm := E₀.1
  have a1 := u3 0 7 (by omega)
  have sT : s ≤ T := by omega
  have h₀ := F.team le_rfl sT
  have hQ := three_noCallers F sT hn
  have hQ' := three_noCallers F.symm sT hn
  have A := side_of F h3 hO hQ hQ' E₀ u1.ge u3 u4 (by omega) rfl
  have B := side_of F.symm h3 hO hQ' hQ E₀ u1.ge u3 u4 (by omega) (Finset.union_comm _ _)
  obtain ⟨g, hg, rg⟩ := h3'
  have hd := (told_iff F (by omega) h2).2 hB
  rw [show ((palette w.1.col).card : ℝ) + 1 / 2 = 7 / 2 by rw [h3]; norm_num] at hd
  refine no_link A B (fun x _ => ?_) (g := g) ?_ (by unfold below; rw [rg]; norm_num) (by omega) h2 hd
  · have k1 := rk_pos (mem_palette w.1.col x)
    have k2 := (rk_le (palette w.1.col) (w.1.col x)).trans h3.le
    unfold below
    rcases (show rk (palette w.1.col) (w.1.col x) = 1 ∨ rk (palette w.1.col) (w.1.col x) = 2 ∨ rk (palette w.1.col) (w.1.col x) = 3 by omega) with
      h | h | h <;> rw [h] <;> norm_num
  · exact (half_or (t := s) F (plc r α c s g).1).imp (fun h => mem_half.2 ⟨hg, h⟩) fun h => mem_half.2 ⟨hg, h⟩

end runs

/-! ## In every run -/

/-- **Late signals are right and held, without `Clean` and without `Sunk`**: exactly three colours, even `n ≥ 12`, some follower has the third colour;
22 epochs are enough. -/
theorem held_third {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h3 : (palette w.1.col).card = 3)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (h3' : ThirdFollows r α c s) (E : r.EpochsBetween 22 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧ ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) : AllHeld r α c m T ∧ AllRight r α c m T := by
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < (palette w.1.col).card by omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨i, j, hxy⟩
  obtain ⟨s₁, E₀, E⟩ := epochs_add 8 (b := 14) E
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 4 (b := 10) E
  have e0 := epochs_le E₀
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have key : ∀ {b b' l l'}, Field r α c e b b' l l' s T → ∀ t g Y, s₁ ≤ t → t < m₁ → ¬ Told r α c b b' l l' s₁ t g Y := fun F t g Y a1 a2 hB =>
    not_told F hn h3 h3' hO E₀ a1 (by omega) (SevenPoorChain.told_from F e0 (by omega) hB)
  exact SevenPoorHalf.both F fun {b b' l l'} F t f h1 h4 hf hw hM hoff => by
    have F' := SevenPoorChain.field_later F e0
    exact SevenPoorHalf.right_clean F' (fun u g a1 a2 _ => hO u g (e0.trans a1) a2) (three_noCallers F' (by omega) hn) E₁
      (key F) E₂ h1 h4 hf hw hM hoff

end SevenSecondLink

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
