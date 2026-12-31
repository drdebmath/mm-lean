module

public import MobilityMatters.Survey.Separation.Async.SevenStillSignals

@[expose] public section

/-!
# Seventh revision for `separation/async`: a last signal while a leader has its target off its base column.  Even `n ≥ 8`

Hub task 7262, which continues 7254 (`Async/SevenApartTwo.lean`, item 1 of its list: `Early`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  The paper has no
statement of this form; all statements below are ours.  No survey row is booked.

**That no late last signal is `Early` (`LateUnmoved`) is NEITHER PROVED NOR REFUTED; it stays OPEN.**  Proved, without an open statement,
is what an `Early` signal needs (`early_needs`): since any time three epochs before, a signal that was not right or was let go
(`LetGo`), or a last signal read under a foreign rank (`Foreign`).  This covers the leader of the reader's own half, the leader of the
other half, and any number of colours.

| source | Lean (`SevenEarlySignals.`) | status |
|---|---|---|
| ours: a target off the base column comes from a view of a service, with a follower of the half on `Y` | `aim_from` | PROVED (CONDITIONAL: `Field`) |
| ours: after a last signal no leader has a target off its base column | `still_aims` | PROVED (CONDITIONAL: `Still`; three epochs after the start) |
| ours: `LetGo` is the negation of `AllHeld` | `letGo_iff` | PROVED |
| ours, items (1), (2), (3) of the task: an `Early` last signal needs `LetGo` or `Foreign` in the last three epochs | `early_needs` | PROVED (CONDITIONAL: `Field`); the disjunction is what is left open |
| ours: the same for an `Overlap`, any number of colours, four epochs | `overlap_needs` | PROVED (CONDITIONAL: `Field`) |
| ours: a reader of its own rank is not `Lone` | `own_not_lone` | PROVED (CONDITIONAL: `Still`) |
| ours: from `C` epochs on no last signal is `Early` | `LateUnmoved` | **OPEN**, STATED ONLY |
| ours: from `C` epochs on no overlap, any number of colours | `LateApart` | **OPEN**, STATED ONLY |
| ours: `LateApart` contains `SevenLiftedSignals.LateApartTwo` | `lateApartTwo_of_apart` | PROVED (an implication between open statements) |
| ours: late in a stretch it is `Still` | `still_late` | PROVED (CONDITIONAL: `LateHeld`, `LateOwn`, both open) |
| ours: `LateUnmoved` | `lateUnmoved_of` | PROVED (CONDITIONAL: `LateHeld`, `LateOwn`, both open) |
| ours: `LateApart` | `lateApart_of` | PROVED (CONDITIONAL: `LateHeld`, `LateOwn`, both open) |
| ours: `LateApart` | `lateApart_of_right` | PROVED (CONDITIONAL: `LateRight`, `LateOwn`, both open) |
| ours: `SevenApartTwo.LateSettled` | `lateSettled_of` | PROVED (CONDITIONAL: `LateHeld`, `LateOwn`, both open) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it in every stretch of the open statements.  `Still`
(`SevenStillSignals.lean`, task 7260): `Field`, every signal right and held (`AllHeld`), every last signal read under the own rank
(`OwnRank`).  `LateRight`, `LateHeld` and `LateOwn` say this from `C` epochs on; all three are open.

## Why

The hard half is not from here: `SevenStillSignals.EarlyLeg.no_early` (task 7260) excludes that a leader that looked before the first last
signal is still about to leave at that signal, and `Still.stays` keeps the *places* of the leaders on the base columns.  Added here:

1. **From places to targets** (`aim_from`, `still_aims`).  An `Early` leader need not leave before the end of the stretch, so `stays` does not
   speak of it.  But its target comes from a view of a service from `(b, Y)`, and it did not move since.  If this view is older than the last
   signal, `no_early` applies.  If it is newer, only last signals were obeyed before it, all levels are near (`Still.pair_from`), and the
   leader cannot have seen one follower on `Y` and two colours (`near_top`).
2. **No open statement** (`still_or`, `early_needs`).  A stretch that is not `Still` has a signal let go or a foreign rank.  The start `s` is
   free, so an `Early` signal has such an event in every window that reaches back three epochs.
3. **Overlap** (`overlap_needs`).  One epoch after the start a pending rise comes from a last signal (`SevenApartTwo.rise_last`); from this
   signal on 1 applies.  `SevenApartTwo.overlap_needs` had at most two colours and the three causes `Early`, `Pending`, `Lone`.

**What this is worth.**  It removes `Early` as a separate obstacle: `LateSettled` asked for no late `Early` and no late `Lone`, and both follow
from `LateHeld` and `LateOwn`, which are wanted for `LateStill` anyway.  It is a reduction between open statements, not a proof of
`LateUnmoved`.  `Foreign` is weaker than `Lone`: it is **not** shown that an `Early` signal needs a `Lone` one.

## What is left (a flat list)

1. `LateOwn` (`SevenStillSignals.lean`; `LateRank` is its part on closest followers, task 7261, open too).
2. `LateHeld`, which follows from `LateRight` and `LateRank` (`SevenLateClear.lateHeld_of_rank`).
3. `Lone` in place of `Foreign` in `early_needs`.  By hand: a follower that reads a foreign rank while another one has its colour stands about
   `1` off the level of that one.  The next view of a leader then needs moves of the others that were pending before, and these need still
   earlier ones; no end of this was found.  Not proved.

## Search: evidence, not a proof

Run before the proof: the program of task 7261 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with a count of
`Early` last signals by leader (own or other half) and by what came before, and a directed adversary that keeps a leader on its base
column while its target is off it and looks for stops that put all followers within `1/4` of their rows.  Seven runs of 60 CPU-seconds.

* **Idle starts**, which a run has at time 0: `(n, colours) = (8, 2), (10, 2), (8, 3)`, and the start of task 7160 with neighbours, `(8, 2)`.
  **Planted old targets**: three kinds, `(8, 2)`.
* 451024 last signals. `Early`: 41 from idle starts, 197 from planted ones, **all in the first epoch of a stretch**. In all 41 some
  target is older than the stretch, which the program starts anew at an unsound view of a leader and when a leader is outside. In the
  one idle trace that was read, the leader has a break to `1/2` outside the base, not a leg to a signal. So a run does reach `Early`
  signals, but no late one was found.
* Foreign ranks that move the reader: 154 idle, 592 planted, first epoch only.
* The adversary found possible stops about 46000 times in the first epoch, five times in the second, and never later.
* Control: for `n = 6` the program finds the homecoming of task 7160 (176 times).  **Limits**: random, not exhaustive; since the adversary has
  no possible stop later, the zeros there are weak evidence.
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

namespace SevenEarlySignals

open SevenSpan (plc tgt)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLateSignals (last_look LateRight)
open SevenHeldSignals (Field Gives HeldUntil LateHeld field_of sigA_ne)
open SevenHeldService (AllHeld way_on foll_at event_clear look_view point_off)
open SevenLiftedSignals (Overlap LateApartTwo)
open SevenApartTwo (Takes Early LateSettled Old rise_last)
open SevenLateClear (OwnRank lateHeld_of_rank)
open SevenStillSignals (Still EarlyLeg LateOwn near_top lateRank_of_own)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-! ## The *Look* that gave a target off the base column -/

/-- **Where a target off the base column comes from.**  The leader `l` is on its base column at the time `k₁` and its target is off it.
Then at its last *Look* before, at the time `v`, it was at `(b, Y)` and saw a service under `Y` in which a follower of its half was on `Y`,
and it did not move since.  `SevenStillSignals.leaves` says this of a leader that moves away at the time `k₁`; here it may still stand. -/
theorem aim_from (F : Field r α c e b b' l l' s T) {m₀ m₁ k₁ : ℕ} (E : r.Epoch m₀ m₁) (h0 : s ≤ m₀) (h1 : m₁ ≤ k₁) (h2 : k₁ < T)
    (a3 : (plc r α c k₁ l).1 = b) (d1 : (tgt r α c k₁ l).1 ≠ b) : ∃ v Y, m₀ ≤ v ∧ v < k₁ ∧ r.Looks v l ∧
      (∀ k, v ≤ k → k ≤ k₁ → plc r α c k l = (b, Y)) ∧
      Serve w.1.col (plc r α c v) (plc r α c v) Y ∧
      ∃ g, Foll w.1.n (plc r α c v g).1 ∧ Own b (plc r α c v g).1 ∧ (plc r α c v g).2 = Y := by
  have D := F.duo
  have e1 := E.1
  obtain ⟨v₀, v1, v2, v3⟩ := Sys.look_in E l
  obtain ⟨v, u1, u2, u3, u4⟩ := last_look (k := k₁) ⟨v₀, v1, by omega, v3⟩
  have y1 := (way_on D (i := l) (show v + 1 ≤ k₁ from u2) fun k c1 c2 => u4 k (by omega) c2).1
  have hv := F.team (show s ≤ v by omega) (by omega)
  obtain ⟨Y, hR, V1, g₁, hg₁, σ, σ', s0, -, s0', -, o1, o2, c1, -⟩ :=
    (look_view F (show s ≤ v by omega) (by omega) u3).resolve_right fun h => d1 (by rw [y1]; exact sub_eq_zero.1 h.2)
  obtain ⟨g1, g2⟩ := mem_half.1 hg₁
  have ha := sigA_ne (col := w.1.col) hv (D.lead v).1 g1 g2
  obtain ⟨A, hA⟩ : ∃ A, A = sigA w.1.col (plc r α c v) b g₁ := ⟨_, rfl⟩
  rw [← hA] at o1 o2 ha
  have p1 : (plc r α c v l).1 = b + σ * A := by linarith [o1.1]
  have p2 : (tgt r α c (v + 1) l).1 = b + σ' * A := by linarith [o2.1]
  have hσ' : 0 < σ' := lt_of_le_of_ne s0' fun h => d1 (by rw [y1, p2, ← h]; ring)
  -- at every time since `v` the leader is at the fraction `σ + β (σ' - σ)` of its ray; at the time `k₁` this is `0`
  have at' : ∀ k, v < k → k ≤ k₁ → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c k l = partWay (plc r α c v l) (tgt r α c (v + 1) l) β :=
    fun k c1 c2 => by
      have := (way_on D (i := l) (show v + 1 ≤ k from c1) fun j j1 j2 => u4 j (by omega) (by omega)).2
      rwa [(D.look u3).2.1] at this
  have p8 : σ = 0 := by
    obtain ⟨β, b0, b1, y2⟩ := at' k₁ u2 le_rfl
    have p3 : (plc r α c k₁ l).1 = (plc r α c v l).1 + β * ((tgt r α c (v + 1) l).1 - (plc r α c v l).1) := by rw [y2]; rfl
    have p4 : (σ + β * (σ' - σ)) * A = 0 := by rw [a3, p2, p1] at p3; linarith
    have p5 := (mul_eq_zero.1 p4).resolve_right ha
    have p6 : β * σ' = 0 := by nlinarith [mul_nonneg b0 s0', mul_nonneg (sub_nonneg.2 b1) s0]
    have p7 : β = 0 := (mul_eq_zero.1 p6).resolve_right hσ'.ne'
    rw [p7] at p5; linarith
  have colv : (plc r α c v l).1 = b := by rw [p1, p8]; ring
  have top : plc r α c v l = (b, Y) := Prod.ext colv (by have := o1.2; rw [p8] at this; simp only; linarith)
  have stay : ∀ k, v ≤ k → k ≤ k₁ → plc r α c k l = (b, Y) := by
    intro k c1 c2
    rcases c1.eq_or_lt with rfl | c1
    · exact top
    obtain ⟨β₂, t0, t1, z2⟩ := at' k c1 c2
    obtain ⟨z1, β₃, t0', t1', z3⟩ := way_on D (i := l) c2 fun j j1 j2 => u4 j (by omega) j2
    have z1' : (tgt r α c k l).1 = b + σ' * A := by rw [← z1, y1, p2]
    have z4 : (plc r α c k l).1 = b + β₂ * (σ' * A) := by rw [z2]; unfold partWay; simp only; rw [p2, colv]; ring
    have z5 : (plc r α c k₁ l).1 = b + β₂ * (σ' * A) + β₃ * (σ' * A - β₂ * (σ' * A)) := by
      rw [z3]; unfold partWay; simp only; rw [z1', z4]; ring
    rw [a3] at z5
    have z6 : (β₂ + β₃ * (1 - β₂)) * (σ' * A) = 0 := by linarith
    have z7 := (mul_eq_zero.1 z6).resolve_right (mul_ne_zero hσ'.ne' ha)
    have z8 : β₂ = 0 := by nlinarith [mul_nonneg t0' (sub_nonneg.2 t1)]
    rw [z2, z8, top]
    unfold partWay
    exact Prod.ext (by simp) (by simp)
  have hY : (plc r α c v g₁).2 = Y := by
    rcases V1 g₁ hg₁ with h | h | ⟨-, -, h⟩
    · exact h
    · exact absurd h (c1 (by rw [p8]; exact hσ'))
    · have := h.1
      rw [colv, sub_self, one_mul, ← hA] at this
      exact absurd this.symm ha
  refine ⟨v, Y, u1, u2, u3, stay, ?_, g₁, g1, g2, hY⟩
  rcases hR with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · exact (serve_of hv (D.lead v) hI).1
  · exfalso
    have := SevenSeenInside.final_near hI (SevenHeldService.inner_of F (by omega) (by omega) g1) fun e' => hv.not_foll (D.lead v) (e' ▸ g1)
    unfold SevenSeenInside.lev at this
    rw [hY] at this
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g₁) := by exact_mod_cast rk_pos (mem_palette w.1.col g₁)
    linarith [(abs_le.1 this).2]

/-! ## Signals held and ranks read rightly: the targets stay on the base columns too -/

/-- **After a last signal no leader has a target off its base column**, at the time of the signal and later.  `Still.stays` says this of the
places; here are the targets, so a leader that has looked and not started is excluded too. -/
theorem still_aims (S : Still r α c e b b' l l' s T) {m₀ m₁ m₂ t : ℕ} (E₁ : r.Epoch s m₀) (E₂ : r.Epoch m₀ m₁) (E₃ : r.Epoch m₁ m₂)
    (h1 : m₂ ≤ t) {i : Fin w.1.n} (ht : t < T) (L : LastSignal r α c t i) :
    ∀ k, t ≤ k → k < T → ∀ β p, Leads (plc r α c k) β p → (tgt r α c k p).1 = β := by
  have on := S.stays E₁ E₂ E₃ h1 ht L
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  intro k k1 k2 β p hp
  have main : ∀ {b b' l l'}, Still r α c e b b' l l' s T → (tgt r α c k l).1 = b := by
    intro b b' l l' S
    by_contra n1
    have F := S.field
    have D := F.duo
    obtain ⟨v, Y, v1, v2, v3, stay, Sv, g₁, g1, g2, g3⟩ := aim_from F E₃ (by omega) (show m₂ ≤ k by omega) k2
      (on k k1 k2.le b l (D.lead k)) n1
    have hv := F.team (show s ≤ v by omega) (by omega)
    rcases Nat.lt_or_ge v t with h | h
    · -- the *Look* is older than the last signal
      have hex : ∃ j, v ≤ j ∧ ∃ g, LastSignal r α c j g := ⟨t, h.le, i, L⟩
      obtain ⟨j1, g, hg⟩ := Nat.find_spec hex
      have hm : Nat.find hex ≤ t := Nat.find_min' hex ⟨h.le, i, L⟩
      have hvj : v ≠ Nat.find hex := fun e' => by
        have q := hg.2.1.1
        rw [← e'] at q hg
        exact hv.not_foll (D.lead v) (looks_same q v3 ▸ hg.1)
      exact EarlyLeg.no_early (m₀ := m₀) (m₁ := m₁) (v := v) (t := Nat.find hex) (Y := Y) (g₁ := g₁) (i := g)
        ⟨S, E₁, E₂, v1, by omega, by omega, fun j a1 a2 => stay j a1 (by omega), Sv, g1, g2, g3, hg,
          fun j a1 a2 g hL => Nat.find_min hex a2 ⟨a1, g, hL⟩⟩
    · -- the *Look* is newer: only last signals were obeyed before it
      have old : ∀ {g}, Foll w.1.n (plc r α c t g).1 → Old r α c s t g := fun hg =>
        event_clear F S.held E₁ (by omega) (by omega) (.inr ⟨i, L⟩) hg
      have two : ∀ q, Foll w.1.n (plc r α c v q).1 → w.1.col g₁ = w.1.col q := by
        intro q hq
        by_cases hx : g₁ = q
        · rw [hx]
        have back : ∀ {g}, Foll w.1.n (plc r α c v g).1 → Foll w.1.n (plc r α c t g).1 := fun hg =>
          foll_at F (by omega) (by omega) (by omega) (by omega) hg
        refine (near_top (S.pair_from hx (show s ≤ t by omega) h (by omega) L (back g1) (back hq) (old (back g1)) (old (back hq))
          fun j j1 j2 g hg hM => ⟨hg, hM, on j j1 (by omega)⟩) g3 ?_).2
        rcases (Sv.foll q hq).2 with ⟨-, h9⟩ | ⟨-, -, -, β, p, hp, hop, h9, -⟩
        · exact h9
        · exact absurd (by rw [← h9]; exact on v h (by omega) β p hp) (point_off (Ξ := Y) hv hp.1 hq hop)
      obtain ⟨q, q', h1, h2, h3⟩ := Sv.two
      exact h3 ((two q h1).symm.trans (two q' h2))
  rcases S.field.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main S
  · exact main S.symm

/-! ## What an `Early` last signal needs, no open statement used -/

/-- **A signal of the stretch that is not right, or is let go**: a *Look* moves the follower `f` at a time `j` from `s` on and before `T`
while some leader is off its base column, and no leader gives `f` a right signal that is held until `f` is on its row, or until `T`. -/
def LetGo (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ j f, s ≤ j ∧ j < T ∧ Foll w.1.n (plc r α c j f).1 ∧ Moves r α c j f ∧
    (∃ β p, Leads (plc r α c j) β p ∧ (plc r α c j p).1 ≠ β) ∧
    ∀ b l Ξ, Leads (plc r α c j) b l → Own b (plc r α c j f).1 → Gives r α c b l j f Ξ → ¬ HeldUntil r α c b l f Ξ j T

/-- **A last signal of the stretch read under a foreign rank**: its reader takes a rank that is not that of its colour. -/
def Foreign (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ u i, s ≤ u ∧ u < T ∧ LastSignal r α c u i ∧ ¬ OwnRank r α c u i

/-- `LetGo` is the negation of `AllHeld`. -/
theorem letGo_iff : LetGo r α c s T ↔ ¬ AllHeld r α c s T := by
  constructor
  · rintro ⟨j, f, h1, h2, h3, h4, h5, h6⟩ H
    obtain ⟨b, l, Ξ, q1, q2, q3, q4⟩ := H j f h1 h2 h3 h4 h5
    exact h6 b l Ξ q1 q2 q3 q4
  · intro h
    unfold AllHeld at h
    push Not at h
    obtain ⟨j, f, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨j, f, h1, h2, h3, h4, h5, h6⟩

/-- A stretch is `Still`, or a signal is let go in it, or a foreign rank is read in it. -/
theorem still_or (F : Field r α c e b b' l l' s T) : Still r α c e b b' l l' s T ∨ LetGo r α c s T ∨ Foreign r α c s T := by
  by_cases h1 : LetGo r α c s T
  · exact .inr (.inl h1)
  by_cases h2 : Foreign r α c s T
  · exact .inr (.inr h2)
  refine .inl ⟨F, not_not.1 fun h => h1 (letGo_iff.2 h), fun u i a1 a2 hL => ?_⟩
  by_contra h
  exact h2 ⟨u, i, a1, a2, hL, h⟩

/-- **What an `Early` last signal needs**, even `n ≥ 8`, any number of colours, either leader.  Three epochs or more after the time `s` let a
last signal be obeyed at the time `t` while some leader has its target off its base column.  Then since `s` a signal was not right or was let
go, or a last signal was read under a foreign rank.  The time `s` is free, so one of the two happened in the last three epochs. -/
theorem early_needs (F : Field r α c e b b' l l' s T) {m t : ℕ} (E : r.EpochsBetween 3 s m) (h1 : m ≤ t) (h2 : t < T) {i : Fin w.1.n}
    (L : LastSignal r α c t i) (hE : Early r α c t) : LetGo r α c s (t + 1) ∨ Foreign r α c s (t + 1) := by
  refine (still_or (F.mono le_rfl (show t + 1 ≤ T from h2))).resolve_left fun S => ?_
  obtain ⟨m₀, E₁, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₁, E₂, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₂, E₃, E, a4⟩ := Sys.split_epoch E
  obtain ⟨β, p, hp, hne⟩ := hE
  exact hne (still_aims S E₁ E₂ E₃ (by omega) (Nat.lt_succ_self t) L t le_rfl (Nat.lt_succ_self t) β p hp)

/-- **What an `Overlap` needs**, even `n ≥ 8`, any number of colours, four epochs after `s`: as in `early_needs`. -/
theorem overlap_needs (F : Field r α c e b b' l l' s T) {m u : ℕ} (E : r.EpochsBetween 4 s m) (h1 : m ≤ u) (h2 : u < T) {β : ℝ}
    {p : Fin w.1.n} (hO : Overlap r α c β p u) : LetGo r α c s (u + 1) ∨ Foreign r α c s (u + 1) := by
  have F' := F.mono le_rfl (show u + 1 ≤ T from h2)
  refine (still_or F').resolve_left fun S => ?_
  obtain ⟨m₀, E₁, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₁, E₂, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₂, E₃, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₃, E₄, E, a4⟩ := Sys.split_epoch E
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  obtain ⟨hp, hoff, g, hg, -, hr⟩ := hO
  obtain ⟨t, t1, t2, j, L⟩ : ∃ t, m₂ ≤ t ∧ t ≤ u ∧ ∃ j, LastSignal r α c t j := by
    rcases hr with hr | L
    · obtain ⟨t, t1, t2, L, -⟩ := rise_last (F'.mono (show s ≤ m₂ by omega) le_rfl) E₄ (by omega) (Nat.le_succ u) hg hr
      exact ⟨t, t1, t2.le, g, L⟩
    · exact ⟨u, by omega, le_rfl, g, L⟩
  rcases hoff with h | h
  · exact h (S.stays E₁ E₂ E₃ t1 (by omega) L u t2 (Nat.le_succ u) β p hp)
  · exact h (still_aims S E₁ E₂ E₃ t1 (by omega) L u t2 (Nat.lt_succ_self u) β p hp)

/-- **A reader of its own rank is not `Lone`**: all others are of another colour, so they are exactly on their rows. -/
theorem own_not_lone (S : Still r α c e b b' l l' s T) {t : ℕ} {i : Fin w.1.n} (h1 : s ≤ t) (h2 : t < T) (L : LastSignal r α c t i) :
    ¬ SevenApartTwo.Lone r α c t i := by
  rintro ⟨alone, Ξ, k, K, hne⟩
  obtain ⟨Ξ', K'⟩ := S.takes h1 h2 L
  have F := S.field
  have n8 := F.n8
  obtain ⟨x, hx, hxi⟩ := (geo_of (col := w.1.col) (F.team h1 h2.le) F.duo.even (by omega) (F.duo.lead t).1).other i
  obtain ⟨x1, -⟩ := mem_half.1 hx
  have hc : rk (palette w.1.col) (w.1.col x) ≠ rk (palette w.1.col) (w.1.col i) := fun h =>
    alone x x1 hxi (rk_inj (mem_palette w.1.col x) (mem_palette w.1.col i) h)
  have q1 := K'.exact' x x1 hxi hc
  have q2 := abs_le.1 K'.own
  have q3 := abs_le.1 K.own
  have q4 := abs_le.1 (K.near x x1 hxi)
  unfold below at q1 q4
  by_cases h : rk (palette w.1.col) (w.1.col x) = k
  · -- `x` and `i` are near one row in the reading `K`, and near two rows in the reading `K'`
    subst h
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · have : (rk (palette w.1.col) (w.1.col x) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast h
      linarith [q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
    · have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col x) := by exact_mod_cast h
      linarith [q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  · have q5 := K.exact' x x1 hxi h
    unfold below at q5
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast h
      linarith [q2.1, q2.2, q3.1, q3.2]
    · have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith [q2.1, q2.2, q3.1, q3.2]

/-! ## Late in a stretch -/

/-- **From `C` epochs on no last signal is `Early`**, even `n ≥ 8`, any number of colours: STATED, OPEN. -/
def LateUnmoved : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t i, m ≤ t → t < T → LastSignal r α c t i → ¬ Early r α c t

/-- **From `C` epochs on no overlap**, even `n ≥ 8`: the text of `SevenLiftedSignals.LateApartTwo` for any number of colours.
STATED, OPEN. -/
def LateApart : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u, m ≤ u → u < T → ∀ b l, ¬ Overlap r α c b l u

/-- `LateApart` contains `LateApartTwo`. -/
theorem lateApartTwo_of_apart (h : LateApart) : LateApartTwo := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun δ hδ w hn ho h2 _ => h δ hδ w hn ho h2⟩

/-- **Late in a stretch it is `Still`**, if late signals are held and late last signals are read under the own rank. -/
theorem still_late (hH : LateHeld) (hO : LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∃ e b b' l l', Still r α c e b b' l l' m T := by
  obtain ⟨C, hH⟩ := hH
  obtain ⟨C', hO⟩ := hO
  refine ⟨C + C', fun δ hδ w hn ho h2 r hr α c hF s m T E hmT hyp => ?_⟩
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  obtain ⟨n₁, H₁, H₁'⟩ := epochs_add C E
  obtain ⟨n₂, S₁, S₁'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s m by rwa [Nat.add_comm])
  have a1 := epochs_le H₁'
  have a2 := epochs_le S₁'
  refine ⟨e, b, b', l, l', F.mono (epochs_le E) le_rfl, fun t f q1 q2 hf hM hoff => ?_, fun u g q1 q2 hL => ?_⟩
  · exact hH δ hδ w hn ho h2 r hr α c hF s n₁ T H₁ (by omega) hyp t f (by omega) q2 hf hM hoff
  · exact hO δ hδ w hn ho h2 r hr α c hF s n₂ T S₁ (by omega) hyp u g (by omega) q2 hL

/-- **No late last signal is `Early`**, from `LateHeld` and `LateOwn`, both open. -/
theorem lateUnmoved_of (hH : LateHeld) (hO : LateOwn) : LateUnmoved := by
  obtain ⟨C, h⟩ := still_late hH hO
  refine ⟨C + 3, fun δ hδ w hn ho h2 r hr α c hF s m T E hmT hyp t i h1 h3 hL => ?_⟩
  obtain ⟨n, E₀, E₁⟩ := epochs_add C E
  have a1 := epochs_le E₁
  obtain ⟨e, b, b', l, l', S⟩ := h δ hδ w hn ho h2 r hr α c hF s n T E₀ (by omega) hyp
  intro hE
  rcases early_needs S.field E₁ h1 h3 hL hE with h | ⟨u, g, u1, u2, u3, u4⟩
  · exact letGo_iff.1 h (S.held.mono le_rfl h3)
  · exact u4 (S.rank u g u1 (by omega) u3)

/-- **No late overlap, any number of colours**, from `LateHeld` and `LateOwn`, both open. -/
theorem lateApart_of (hH : LateHeld) (hO : LateOwn) : LateApart := by
  obtain ⟨C, h⟩ := still_late hH hO
  refine ⟨C + 4, fun δ hδ w hn ho h2 r hr α c hF s m T E hmT hyp u h1 h3 β p hp => ?_⟩
  obtain ⟨n, E₀, E₁⟩ := epochs_add C E
  have a1 := epochs_le E₁
  obtain ⟨e, b, b', l, l', S⟩ := h δ hδ w hn ho h2 r hr α c hF s n T E₀ (by omega) hyp
  rcases overlap_needs S.field E₁ h1 h3 hp with h | ⟨u', g, u1, u2, u3, u4⟩
  · exact letGo_iff.1 h (S.held.mono le_rfl h3)
  · exact u4 (S.rank u' g u1 (by omega) u3)

/-- **`SevenApartTwo.LateSettled`** from `LateHeld` and `LateOwn`, both open. -/
theorem lateSettled_of (hH : LateHeld) (hO : LateOwn) : LateSettled := by
  obtain ⟨C, h⟩ := still_late hH hO
  obtain ⟨C', h'⟩ := lateUnmoved_of hH hO
  refine ⟨C + C', fun δ hδ w hn ho h2 _ r hr α c hF s m T E hmT hyp t i h1 h3 hL => ⟨?_, ?_⟩⟩
  · obtain ⟨n, E₀, E₁⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s m by rwa [Nat.add_comm])
    have a1 := epochs_le E₁
    exact h' δ hδ w hn ho h2 r hr α c hF s n T E₀ (by omega) hyp t i (by omega) h3 hL
  · obtain ⟨n, E₀, E₁⟩ := epochs_add C E
    have a1 := epochs_le E₁
    obtain ⟨e, b, b', l, l', S⟩ := h δ hδ w hn ho h2 r hr α c hF s n T E₀ (by omega) hyp
    exact own_not_lone S (by omega) h3 hL

/-- **`LateApart` from `LateRight` and `LateOwn`**, both open. -/
theorem lateApart_of_right (hR : LateRight) (hO : LateOwn) : LateApart :=
  lateApart_of (lateHeld_of_rank hR (lateRank_of_own hO)) hO

end runs

end SevenEarlySignals
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
