module

public import MobilityMatters.Survey.Separation.Async.SevenSecondLink

/-!
# Seventh revision for `separation/async`: a late wrong signal needs a call of the leader to a row

Hub task 7351, which continues 7345 (`Async/SevenSecondLink.lean`), its open teams: no follower has the colour of rank 3, only a leader.  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and
the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of this
form; all statements below are ours.  No survey row is booked.

Heights are in grid units.  A *link* is a signal that tells a no-caller a greater rank than its own (`SevenPoorHalf.Told`).  A leader is **called to a
row** (`RowCall`) if at a *Look* on its base column it sees a final phase, with some own colour, in which a follower is exactly `1/4` off its row in the
direction of a last signal for this base, and the colour of the other leader is that of some follower.  A leader does not know its own colour, so the
follower that calls need not have it.

| source | Lean (`SevenLeaderThird.`) | status |
|---|---|---|
| ours, in numbers: an uncalled leader that is `2/3` above a no-caller stays so | `stays_above` | PROVED (CONDITIONAL: `Stretch`, no call) |
| ours, in numbers: what a late link rests on | `link`, `link_called` | PROVED (CONDITIONAL: `Stretch`) |
| p. 188, LAST SIGNAL: if no follower has the colour of the other leader, a leader that sees a final phase goes to `(b, Ξ)` | `look_absent` | PROVED |
| ours: what a leader that is not called to a row sees and does | `look_uncalled` | PROVED (CONDITIONAL: `Field`) |
| ours: a link four epochs after `s` or later has an older link, and in between the leader of this half was called to a row | `told_called` | PROVED (CONDITIONAL: `Field`, own ranks in the half, three no-callers in the half), any number of colours |
| ours: 18 epochs after `s` every signal of a half is right and held if its leader is not called to a row | `right_uncalled` | PROVED (CONDITIONAL: `Field`, own ranks in the half, no `RowCall`), any number of colours, even `n ≥ 12` |
| ours: the same for the team | `held_uncalled` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks, no `RowCall`), any number of colours, even `n ≥ 12` |
| ours, item (1) for one half: no late link in a half if no follower has the colour of the leader of the **other** half | `uncalled`, `not_told` | PROVED (CONDITIONAL: `Field`, own ranks in the half, `Unfollowed`), any number of colours, even `n ≥ 12` |
| ours: this half in every run | `half_unfollowed` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks, `Unfollowed`), any number of colours, even `n ≥ 12` |
| ours, items (1) and (2) if no follower has the colour of **any** leader | `held_unfollowed` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks, `Unfollowed` for both leaders), any number of colours, even `n ≥ 12` |
| ours: three colours, no follower of the third one: some leader has it | `third_leads` | PROVED (CONDITIONAL: `Seen`, `Inside`) |
| ours, item (2) for **all** teams of three colours: signals are right and held, **or** a leader with the third colour was called to a row | `held_or_called` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks), 22 epochs, even `n ≥ 12` |
| ours, items (1) and (2) without the second alternative of `held_or_called` | none | OPEN, neither proved nor refuted |
| ours, item (3): can a team sink without bound | none | OPEN, neither proved nor refuted |

**The hypotheses.**  `Field`, `Seen`, `Inside`, *own ranks* (`OwnRank` for every last signal of the stretch) and *no-caller* are those of
`SevenPoorHalf.lean`; that `Seen`, `Inside` and own ranks hold late is not proved.  `Unfollowed` is a **restriction on the team**.  `Stretch` is no
assumption on runs: `SevenPoorHalf.stretch_of` proves it from `Field`, own ranks and three no-callers.

## The argument

Let a link come late.  By the proof of `SevenPoorHalf.Stretch.older` a no-caller `c'` was told a greater rank before, at `k`, under a level `Y'`, while a
closer no-caller `c` was on its row, at least `3/2` below `Y'`; and at a later *Look* `i` of the leader `c` is on the level `X` of a service.  At `k` place
and target of the leader are at least `2/3` above `c`.  This stays true: `c` only falls; at a service with `c` on its row the new target is at least `7/6`
above `c`; with `c` half-way the leader stays at its signal point; a service with `c` on top is impossible, since the leader is never above the level; and in
a final phase without a call the target is the level or the own place.  So at `i` the leader is above `X`, but it is on a ray under `X`: a contradiction.
Only a call to a row can bring the leader down.  If no follower has the colour of the other leader, the rule sends the leader to `(b, Ξ)`, never to a row.

## Computed, not proved here

A random search in exact arithmetic, not exhaustive, 12 CPU-minutes, posted on the task before the proof, `n = 12`, three colours, only teams in which no
follower has the third colour and a leader has it.  *Idle starts*: 35652, no link, and no leader called to a row.  *Planted old targets* (a run need not
reach them): 103797 starts, 13 first links, all in epoch 0, none later; a leader was called to a row 16 times.  After these 13 links no leader looked
again within the walks, so the search did not test the step from a link to the next *Look*.  *Control*: the same program finds the homecoming of task
7160, with the other leader on its way, for `n = 6` (340 times).

## Not proved here

* The half of a leader with the third colour, while some follower has the colour of the other leader.  A late link in this half needs a `RowCall` of this
  leader; whether that happens late is open.
* Item (3), sinking without bound: only for these halves it is still a question for this route.
* `n = 8`, `n = 10`; for four colours or more a team is settled only without `RowCall`.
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

namespace SevenLeaderThird

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenHeldSignals (Field field_of Gives HeldUntil)
open SevenHeldService (AllHeld)
open SevenLateSignals (RightSignal)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight)
open SevenCallerChain (level_le same_ray noCallers epoch_times three_noCallers)
open SevenPoorHalf (Stretch Deeper Told stretch_of told_iff)
open SevenSeenInside (seenBy)

/-! ## One half in numbers -/

section numbers

variable {N : ℕ} {H Q : Finset (Fin N)} {a d ρ κ : Fin N → ℝ} {D : ℝ} {M : ℕ}

/-- **A leader sees a final phase from its base column and is not called**: it stays on the column, and its new height is on the way from `v` to a level
`Z` under which every follower of the half is within `1/4` of its row. -/
def Rests (H : Finset (Fin N)) (ρ h : Fin N → ℝ) (p v p' v' : ℝ) : Prop :=
  p = 0 ∧ p' = 0 ∧ ∃ Z β, 0 ≤ β ∧ β ≤ 1 ∧ v' = v + β * (Z - v) ∧ ∀ g ∈ H, |h g - (Z - ρ g)| ≤ 1 / 4

variable {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ} {p v p' v' : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}

/-- **An uncalled leader stays above a no-caller**: if place and target of the leader are `2/3` above the no-caller `c`, they stay so, while every *Look*
of the leader sees a service or, uncalled, a final phase. -/
theorem stays_above (S : Stretch H Q a d ρ κ D M Lk Sg Ls h z p v p' v' μ T) {c : Fin N} (hc : c ∈ Q) {k i : ℕ} (h0 : μ 0 ≤ k) (ki : k ≤ i)
    (iT : i ≤ T) (look : ∀ j, k ≤ j → j < i → Lk j →
      (∃ X g σ σ', SevenCallerChain.Sight H a d ρ (h j) (p j) (v j) (p' (j + 1)) (v' (j + 1)) X g σ σ') ∨
        Rests H ρ (h j) (p j) (v j) (p' (j + 1)) (v' (j + 1)))
    (h1 : h k c + 2 / 3 ≤ v k) (h2 : h k c + 2 / 3 ≤ v' k) : h i c + 2 / 3 ≤ v i ∧ h i c + 2 / 3 ≤ v' i := by
  have G := S.geo
  have hcH := S.sub hc
  have rc := G.row c hcH
  induction i, ki using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ j kj ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun x x1 x2 => look x x1 (by omega)
    have fl := S.fall c hc j (j + 1) (by omega) (by omega) iT
    rcases S.step j (by omega) (by omega) with ⟨hl, -, x2, -⟩ | ⟨-, -, x2, β, b0, b1, -, y2⟩
    · refine ⟨by rw [x2]; linarith, ?_⟩
      rcases look j kj (Nat.lt_succ_self j) hl with ⟨X, g, σ, σ', V⟩ | ⟨-, -, Z, β, b0, b1, e, near⟩
      · have dg := G.pos g V.mem
        have dg' : d g ≤ 1 / 3 := by nlinarith [G.norm g V.mem, sq_nonneg (a g)]
        have st := V.start.2
        have go := V.goal.2
        have q1 := mul_nonneg V.s0 dg.le
        have q2 := mul_nonneg (sub_nonneg.2 V.t1) dg.le
        rcases V.seen c hcH with e | e | ⟨e1, -, e3⟩
        · linarith
        · linarith
        · obtain ⟨e4, rfl⟩ := same_ray G hcH V.mem e3 V.s0 V.start
          have e5 : σ' = 1 := le_antisymm V.t1 (not_lt.1 fun hx => e1.ne' (V.back (by rw [e4]; exact hx)))
          rw [e4] at st
          rw [e5] at go
          linarith
      · have := (abs_le.1 (near c hcH)).2
        rw [e]
        nlinarith [mul_nonneg b0 (show 0 ≤ Z - (h j c + 2 / 3) by linarith), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]
    · refine ⟨?_, by rw [x2]; linarith⟩
      rw [y2]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]

/-- **What a link rests on**: an older link at `k`, a no-caller `c` that is `2/3` below place and target of the leader at `k`, and a later *Look* at `i`, at
which the leader sees a service with `c` on top.  Any number of colours. -/
theorem link (S : Stretch H Q a d ρ κ D M Lk Sg Ls h z p v p' v' μ T) {n : ℕ} (hn : n + 2 < M) {t : ℕ} (h1 : μ (n + 3) ≤ t) (tT : t < T)
    {c₀ : Fin N} {Y : ℝ} (B : Deeper H Q a d ρ κ D Sg h z p v t c₀ Y) : ∃ k i c' c Y' X g σ σ', μ (n + 1) ≤ k ∧ k < i ∧ i < t ∧
      Deeper H Q a d ρ κ D Sg h z p v k c' Y' ∧ c ∈ Q ∧ h k c + 2 / 3 ≤ v k ∧ h k c + 2 / 3 ≤ v' k ∧ h i c = X ∧
      SevenCallerChain.Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ' := by
  have G := S.geo
  have m0 := S.mono 0 n (by omega)
  have m1 := S.mono n (n + 1) (by omega)
  have m2 := S.mono (n + 1) (n + 2) (by omega)
  have m3 := S.mono (n + 2) (n + 3) (by omega)
  obtain ⟨-, nk, off, -⟩ := S.sig t c₀ (by omega) tT B.2.1
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 2) hn t h1 tT.le
  obtain ⟨X, g, σ, σ', V⟩ := S.sight (by omega) i2 tT.le i3 i4 off
  obtain ⟨j, f, Y₀, j1, j2, C, hne, ns⟩ := S.start (by omega) i2 tT i3 i4 V B.2.2.1 (S.other (by omega) i2 tT i3 i4 V B)
  have jT : j ≤ T := by omega
  have nl : ∀ u, i < u → u < j → ¬ Lk u := fun u u1 u2 => i4 u u1 (by omega)
  have ho := fun c (hc : c ∈ Q) hcf => C.others c (S.sub hc) hcf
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
      exact hne (SevenCallerChain.level_eq G V.mem o C.circ)
  -- `c'` was told, `c` is closer
  have key : ∀ c' ∈ Q, c' ≠ f → ∀ c ∈ Q, c ≠ f → κ c < κ c' → ∃ k i c' c Y' X g σ σ', μ (n + 1) ≤ k ∧ k < i ∧ i < t ∧
      Deeper H Q a d ρ κ D Sg h z p v k c' Y' ∧ c ∈ Q ∧ h k c + 2 / 3 ≤ v k ∧ h k c + 2 / 3 ≤ v' k ∧ h i c = X ∧
      SevenCallerChain.Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ' := by
    intro c' hc' hcf' c hc hcf hk
    obtain ⟨w1, w2⟩ := W c' hc' hcf'
    have rc := G.row c (S.sub hc)
    have rc' := G.row c' (S.sub hc')
    obtain ⟨k, k1, k2, k3, k4, -⟩ := S.pend (n := n + 1) (by omega) hc' i1 j1.le jT (by
      rw [w1, w2]; intro e; linarith) fun k k1 k2 hx => by
        rcases k1.eq_or_lt with rfl | k1
        · exact (S.sig _ c' (by omega) (by omega) hx).2.1 i3
        · exact ns c' hc' k k1 k2 hx
    obtain ⟨-, nk, off, Y', C'⟩ := S.sig k c' (by omega) (by omega) k3
    have e1 := C'.near c (S.sub hc) hk
    have fl := S.fall c hc k i (by omega) k2.le (by omega)
    rw [(W c hc hcf).1, e1] at fl
    rw [w2] at k4
    obtain ⟨i', a1, a2, a3, a4⟩ := S.prev n (by omega) k k1 (by omega)
    obtain ⟨X', g', s, s', V'⟩ := S.sight (by omega) a2 (by omega) a3 a4 off
    obtain ⟨o₁, γ, g0, g1, o'⟩ := S.leg (by omega) a2 (by omega) a3 a4 V'
    have z0 : 0 ≤ s + γ * (s' - s) := by nlinarith [mul_nonneg g0 V'.t0, mul_nonneg (sub_nonneg.2 g1) V'.s0]
    have z1 : s + γ * (s' - s) ≤ 1 := by nlinarith [mul_nonneg g0 (sub_nonneg.2 V'.t1), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 V'.s1)]
    obtain ⟨-, l2, -⟩ := level_le G V'.mem z0 z1 o' C'.circ
    have dg := G.pos g' V'.mem
    have dg' : d g' ≤ 1 / 3 := by nlinarith [G.norm g' V'.mem, sq_nonneg (a g')]
    have q2 := mul_nonneg (sub_nonneg.2 V'.t1) dg.le
    have cr := C'.circ
    refine ⟨k, i, c', c, Y', X, g, σ, σ', k1, k2, i2, ⟨hc', k3, C', by linarith⟩, hc, ?_, ?_, (W c hc hcf).1, V⟩
    · have : Y' - v k ≤ 1 / 3 := by nlinarith [sq_nonneg (p k), cr.1, cr.2]
      linarith
    · linarith [o₁.2]
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (S.two f)
  rw [Finset.mem_erase] at hc hc'
  rcases lt_trichotomy (κ c) (κ c') with hk | hk | hk
  · exact key c' hc'.2 hc'.1 c hc.2 hc.1 hk
  · exact absurd (G.key c (S.sub hc.2) c' (S.sub hc'.2) hk) hcc
  · exact key c hc.2 hc.1 c' hc'.2 hc'.1 hk

/-- **A late link needs a call**: between a link and the older one that it rests on, the leader has a *Look* that sees neither a service nor, uncalled, a
final phase. -/
theorem link_called (S : Stretch H Q a d ρ κ D M Lk Sg Ls h z p v p' v' μ T) {n : ℕ} (hn : n + 2 < M) {t : ℕ} (h1 : μ (n + 3) ≤ t) (tT : t < T)
    {c₀ : Fin N} {Y : ℝ} (B : Deeper H Q a d ρ κ D Sg h z p v t c₀ Y) : ∃ k u c' Y', μ (n + 1) ≤ k ∧ k ≤ u ∧ u < t ∧
      Deeper H Q a d ρ κ D Sg h z p v k c' Y' ∧ Lk u ∧
      ¬ ((∃ X g σ σ', SevenCallerChain.Sight H a d ρ (h u) (p u) (v u) (p' (u + 1)) (v' (u + 1)) X g σ σ') ∨
        Rests H ρ (h u) (p u) (v u) (p' (u + 1)) (v' (u + 1))) := by
  obtain ⟨k, i, c', c, Y', X, g, σ, σ', k1, ki, it, B', hc, a1, a2, e, V⟩ := link S hn h1 tT B
  have m0 := S.mono 0 (n + 1) (by omega)
  by_contra hcon
  have := (stays_above S hc (by omega) ki.le (by omega) (fun j j1 j2 hl => by
    by_contra hx
    exact hcon ⟨k, j, c', Y', k1, j1, by omega, B', hl, hx⟩) a1 a2).1
  have q1 := mul_nonneg V.s0 (S.geo.pos g V.mem).le
  linarith [V.start.2]

end numbers

/-! ## One *Look* of a leader in a final phase -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ Ξ : ℝ} {i : Fin n} {z : ℝ × ℝ} {a : Fin m}

/-- **No follower has the colour of the other leader**: a leader that sees a final phase goes to `(b, Ξ)`, called or not. -/
theorem look_absent (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : SevenMixed.Turn col x i ρ z)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    {b' : ℝ} {l' : Fin n} (hl' : Leads x b' l') (hb : b' ≠ b) (hab : ∀ f, Foll n (x f).1 → col f ≠ col l') :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb₁ hl.1 hw₁ hl.2
  have hN : ∀ q ∈ seenBy col x i a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Ξ, .inr hI⟩
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hI' := SevenSeenOver.final_down (x i).2 hI
  rw [SevenSeenOver.seenBy_down] at hI'
  have hC := SevenSeenOver.lead_call (i := i) (b := b₁) (x := lower (x i).2 x) h' ho hQ (sub_self _) hl hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [SevenSeenOver.gap_lower]; exact hg⟩) ht
  have hli : l' ≠ i := fun e' => hb (h.lead_base (e' ▸ hl') hl)
  have hA' : Absent n Q b₁ := ⟨b', hl'.1, hb, _, hQ.mem hli, h.lead_near hl', fun q hq hf => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact hab j hf⟩
  have e1 : t = (b₁, Ξ - (x i).2) := by
    rcases hC with ⟨-, e1⟩ | ⟨hx, -⟩
    · exact e1
    · exact absurd (.inr hA') hx
  exact ⟨β, b0, b1, by rw [hz, e1]; simp only [sub_add_cancel]⟩

end look

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **The leader `l` with base `b` is called to a row** at the time `k`: at a *Look* on its base column it sees places of a final phase under some `Ξ`, with
some own colour, a follower `f` gives a complete last signal for `b` (it is exactly `1/4` off its row), and the colour of every other leader is that of
some follower.  The rule then sends the leader to the row of `f`. -/
def RowCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (k : ℕ) : Prop :=
  r.Looks k l ∧ (plc r α c k l).1 = b ∧
    (∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c k) l a) Ξ ∧
      ∃ f, Foll w.1.n (plc r α c k f).1 ∧ SevenSeenOver.Full w.1.col (plc r α c k) b Ξ f) ∧
    ∀ b' l', Leads (plc r α c k) b' l' → b' ≠ b → ∃ f, Foll w.1.n (plc r α c k f).1 ∧ w.1.col f = w.1.col l'

/-- **What a leader that is not called to a row sees**: a service, or a final phase from its base column, and then it goes towards its level. -/
theorem look_uncalled (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) (hno : ¬ RowCall r α c b l k) :
    (∃ X g σ σ', SevenCallerChain.Sight (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2 ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 X g σ σ') ∨
    Rests (halfOf (plc r α c s) b) (below w.1.col) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2
      ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 := by
  have D := F.duo
  have h₀ := F.team le_rfl (h1.trans h2.le)
  have h := F.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hq
  obtain ⟨q1, q2⟩ := F.quiet k h1 h2.le
  by_cases hS : SeesFinal r α c k l
  · by_cases hx : (plc r α c k l).1 = b
    swap
    · rcases SevenSecondLink.look_both F h1 h2 hq with ⟨X, hX, -⟩ | ⟨Z, hZ, -⟩
      · exact .inl ⟨X, hX⟩
      · exact absurd (sub_eq_zero.1 hZ) hx
    right
    obtain ⟨a, ha, Ξ, hI⟩ := id hS
    have ne : ∀ f, Foll w.1.n (plc r α c k f).1 → f ≠ l := fun f hf e' => h.not_foll (D.lead k) (e' ▸ hf)
    have hin : ∀ β p, Leads (plc r α c k) β p → ¬ Outside β (plc r α c k p).1 := fun β p hp => (F.near k h1 h2.le β p hp).2
    have hex : ∃ f, Foll w.1.n (plc r α c k f).1 ∧ gap w.1.col (plc r α c k) Ξ f = 0 := by
      obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
      have h8 := F.n8
      obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
      obtain ⟨i1, k1⟩ := (hNK g).1 hg
      obtain ⟨i2, k2⟩ := (hNK g').1 hg'
      rcases SevenSeenInside.one_off D (D.lead k) hI i1 i2 k1 k2 hne with h | h
      · exact ⟨g, (D.inner k i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
      · exact ⟨g', (D.inner k i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
    have near : ∀ g ∈ halfOf (plc r α c s) b, |(plc r α c k g).2 - (Ξ - below w.1.col g)| ≤ 1 / 4 := fun g hg =>
      (hI.1 _ (SevenSeenInside.mem_seenBy (ne g ((same_half h₀ h).1 hg).1)) ((same_half h₀ h).1 hg).1).1
    -- it is enough to know the target up to the part of the way
    have fin : ∀ zt : ℝ × ℝ, ∀ β, 0 ≤ β → β ≤ 1 → tgt r α c (k + 1) l = partWay (plc r α c k l) zt β → zt = (b, Ξ) →
        Rests (halfOf (plc r α c s) b) (below w.1.col) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2
          ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 := fun zt β b0 b1 hz e1 => by
      subst e1
      refine ⟨by rw [hx, sub_self], ?_, Ξ, β, b0, b1, by rw [hz]; rfl, near⟩
      rw [hz]; unfold partWay; simp only; rw [hx]; ring
    by_cases hab : ∀ b₁ l₁, Leads (plc r α c k) b₁ l₁ → b₁ ≠ b → ∃ f, Foll w.1.n (plc r α c k f).1 ∧ w.1.col f = w.1.col l₁
    · obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h D.even (D.lead k) hT q2 q1 hin ha hI hex
      rcases hc with ⟨-, h3⟩ | ⟨-, h3, ⟨f, hf, hF, -⟩ | ⟨-, ⟨h4, -⟩ | ⟨h4, -⟩⟩⟩
      · exact fin zt β b0 b1 hz h3
      · exact absurd ⟨hq, hx, ⟨a, ha, Ξ, hI, f, hf, hF⟩, hab⟩ hno
      · refine fin (b, Ξ) 0 le_rfl zero_le_one ?_ rfl
        rw [hz, h4]
        exact Prod.ext (by unfold partWay; simp) (by unfold partWay; simp)
      · exact fin zt β b0 b1 hz (Prod.ext h3 h4)
    · push Not at hab
      obtain ⟨b₁, l₁, hl₁, hne, hab⟩ := hab
      obtain ⟨β, b0, b1, hz⟩ := look_absent h D.even (D.lead k) hT q2 q1 hin ha hI hex hl₁ hne hab
      exact fin (b, Ξ) β b0 b1 hz rfl
  · left
    obtain ⟨a, Ξ, hI⟩ := (F.view k h1 h2 b l (D.lead k) hq).resolve_right hS
    obtain ⟨S, O⟩ := lead_look h (D.lead k) hT hI hS
    have V := view_of h₀ h (D.lead k) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    obtain ⟨a1, g, hg, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, -⟩ := V
    exact ⟨Ξ, g, σ, σ', hg, s0, s1, t0, t1, o1, o2, a1, c1, c2⟩

/-- **A late link needs a call of the leader to a row**, any number of colours: if a no-caller of the half of `b` is told a greater rank four epochs after
`s` or later, then after an older signal of this kind the leader of this half was called to a row. -/
theorem told_called (F : Field r α c e b b' l l' s T)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) {m t : ℕ} (E : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h2 : t < T) {g : Fin w.1.n} {Y : ℝ}
    (hB : Told r α c b b' l l' s t g Y) : ∃ g' t' Y' k, s ≤ t' ∧ Told r α c b b' l l' s t' g' Y' ∧ t' < k ∧ k < t ∧ RowCall r α c b l k := by
  obtain ⟨m₀, E₀, E⟩ := E
  have E : r.EpochsBetween 3 m₀ m := E
  obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E
  have S := stretch_of F hO hQ E₀ u1.ge u3 u4 (u2.trans (h1.trans h2.le))
  have a0 := E₀.1
  have a1 := u3 0 1 (by omega)
  have a2 := u3 1 3 (by omega)
  obtain ⟨t', k, g', Y', b1, b2, b3, B', hl, hx⟩ :=
    link_called S (n := 0) (by omega) (u2.trans h1) h2 ((told_iff F (by omega) h2).2 hB)
  have b1 : μ 1 ≤ t' := by simpa using b1
  refine ⟨g', t', Y', k, by omega, (told_iff F (show s ≤ t' by omega) (show t' < T by omega)).1 B', lt_of_le_of_ne b2 ?_, b3, ?_⟩
  · rintro rfl
    exact (S.sig _ _ (by omega) (by omega) B'.2.1).2.1 hl
  · by_contra hno
    exact hx (look_uncalled F (by omega) (by omega) hl hno)

/-- **A half whose leader is never called to a row**: 18 epochs after `s` every signal of this half is right and held.  Any number of colours. -/
theorem right_uncalled (F : Field r α c e b b' l l' s T)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g) (hn : 12 ≤ w.1.n) {s₁ m₁ m t : ℕ}
    (E : r.EpochsBetween 4 s s₁) (E₁ : r.EpochsBetween 4 s₁ m₁) (hno : ∀ k, s ≤ k → k < m₁ → ¬ RowCall r α c b l k)
    (E₂ : r.EpochsBetween 10 m₁ m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    RightSignal r α c b l t f ∧ ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  have e0 := epochs_le E
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  have F' := SevenPoorChain.field_later F e0
  refine SevenPoorHalf.right_clean F' (fun u g a1 a2 => hO u g (e0.trans a1) a2) (three_noCallers F' (by omega) hn) E₁
    (fun u g Y a1 a2 hB => ?_) E₂ h1 h2 hf ho hM hoff
  have hB := SevenPoorChain.told_from F e0 (by omega) hB
  obtain ⟨-, t', -, k, b1, -, b2, b3, hk⟩ := told_called F hO (three_noCallers F (by omega) hn) E a1 (by omega) hB
  exact hno k (by omega) (by omega) hk

/-- **No follower has the colour of the robot `p`.** -/
def Unfollowed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s : ℕ) (p : Fin w.1.n) : Prop :=
  ∀ f, Foll w.1.n (plc r α c s f).1 → w.1.col f ≠ w.1.col p

/-- **If no follower has the colour of the other leader, a leader is never called to a row.** -/
theorem uncalled (F : Field r α c e b b' l l' s T) (hU : Unfollowed r α c s l') {k : ℕ} (h1 : s ≤ k) (h2 : k ≤ T) : ¬ RowCall r α c b l k :=
  fun ⟨_, _, _, h⟩ => by
    obtain ⟨f, hf, e1⟩ := h b' l' (F.duo.lead' k) F.duo.ne.symm
    exact hU f (SevenHeldService.foll_at F h1 h2 le_rfl (h1.trans h2) hf) e1

/-- **No late link in the half of `b` if no follower has the colour of the leader of the other half**: from four epochs after `s` on; any number of
colours, even `n ≥ 12`. -/
theorem not_told (F : Field r α c e b b' l l' s T) (hn : 12 ≤ w.1.n) (hU : Unfollowed r α c s l')
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g) {m t : ℕ} (E : r.EpochsBetween 4 s m)
    (h1 : m ≤ t) (h2 : t < T) {g : Fin w.1.n} {Y : ℝ} : ¬ Told r α c b b' l l' s t g Y := fun hB => by
  have := epochs_le E
  obtain ⟨-, t', -, k, b1, -, b2, b3, hk⟩ := told_called F hO (three_noCallers F (by omega) hn) E h1 h2 hB
  exact uncalled F hU (by omega) (by omega) hk

end runs

/-! ## In every run -/

section all

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {s m T : ℕ}

/-- The words `Seen` and `Inside` on the stretch from `s` to `T`. -/
def SeenInside (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  (∀ l, SevenStartEnds.Seen r α c s T l) ∧ ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t

/-- **Late signals are right and held, or a leader is called to a row**, any number of colours, all teams, even `n ≥ 12`: 18 epochs. -/
theorem held_uncalled (hδ : 0 < δ) (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (E : r.EpochsBetween 18 s m) (hyp : SeenInside r α c s T)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    (hno : ∀ k b l, s ≤ k → k < m → Leads (plc r α c k) b l → ¬ RowCall r α c b l k) : AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨s₁, E₀, E⟩ := epochs_add 4 (b := 14) E
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 4 (b := 10) E
  have e2 := epochs_le E₂
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  exact SevenPoorHalf.both F fun {b b' l l'} F t f h1 h4 hf hw hM hoff =>
    right_uncalled F (fun u g a1 a2 _ => hO u g a1 a2) hn E₀ E₁ (fun k a1 a2 => hno k b l a1 (by omega) (F.duo.lead k)) E₂ h1 h4 hf hw hM hoff

/-- **Teams in which no follower has the colour of a leader**: 18 epochs after `s` every signal is right and held.  Any number of colours, even
`n ≥ 12`. -/
theorem held_unfollowed (hδ : 0 < δ) (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hU : ∀ b l, Leads (plc r α c s) b l → Unfollowed r α c s l)
    (E : r.EpochsBetween 18 s m) (mT : m ≤ T) (hyp : SeenInside r α c s T)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) : AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨s₁, E₀, E⟩ := epochs_add 4 (b := 14) E
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 4 (b := 10) E
  have e2 := epochs_le E₂
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  exact SevenPoorHalf.both F fun {b b' l l'} F t f h1 h4 hf hw hM hoff =>
    right_uncalled F (fun u g a1 a2 _ => hO u g a1 a2) hn E₀ E₁
      (fun k a1 a2 => uncalled F (hU b' l' (F.duo.lead' s)) a1 (by omega)) E₂ h1 h4 hf hw hM hoff

/-- **The half opposite to a leader whose colour no follower has**: 18 epochs after `s` every signal that a follower of this half obeys is right and held.
`q` is that leader and `b₁` its base; any number of colours, even `n ≥ 12`. -/
theorem half_unfollowed (hδ : 0 < δ) (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {b₁ : ℝ} {q : Fin w.1.n} (hq : Leads (plc r α c s) b₁ q) (hU : Unfollowed r α c s q)
    (E : r.EpochsBetween 18 s m) (hyp : SeenInside r α c s T) (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) :
    ∀ t f b l, m ≤ t → t < T → Leads (plc r α c t) b l → b ≠ b₁ → Foll w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      RightSignal r α c b l t f ∧ ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  intro t f b l h1 h4 hl hb hf hw hM hoff
  obtain ⟨s₁, E₀, E⟩ := epochs_add 4 (b := 14) E
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 4 (b := 10) E
  have e0 := epochs_le E₀
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  obtain ⟨e, d, d', p, p', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have key : ∀ {d d' p p'}, Field r α c e d d' p p' s T → d' = b₁ →
      RightSignal r α c b l t f ∧ ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
    intro d d' p p' F hd
    subst hd
    have ht := F.team (show s ≤ t by omega) h4.le
    obtain rfl := (F.team le_rfl (show s ≤ T by omega)).lead_one hq (F.duo.lead' s)
    have hbd : b = d := by
      have x1 := (base_even ho).1 hl.1
      have x2 := (base_even ho).1 (F.duo.lead t).1
      have x3 := (base_even ho).1 (F.duo.lead' t).1
      have x4 := F.duo.ne
      rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> rcases x3 with x3 | x3 <;> first
        | exact x1.trans x2.symm
        | exact absurd (x1.trans x3.symm) hb
        | exact absurd (x2.trans x3.symm) x4
    subst hbd
    obtain rfl := ht.lead_one hl (F.duo.lead t)
    exact right_uncalled F (fun u g a1 a2 _ => hO u g a1 a2) hn E₀ E₁ (fun k a1 a2 => uncalled F hU a1 (by omega)) E₂ h1 h4 hf hw hM hoff
  have x1 := (base_even ho).1 hq.1
  have x2 := (base_even ho).1 (F.duo.lead s).1
  have x3 := (base_even ho).1 (F.duo.lead' s).1
  have x4 := F.duo.ne
  by_cases hd : d' = b₁
  · exact key F hd
  · refine key F.symm ?_
    rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> rcases x3 with x3 | x3 <;> first
      | exact x2.trans x1.symm
      | exact absurd (x3.trans x1.symm) hd
      | exact absurd (x2.trans x3.symm) x4

/-- **Exactly three colours and no follower of the third one: some leader has it**, and no follower has the colour of this leader. -/
theorem third_leads (hr : EAdmitted (axesAt δ) w.1 r) (hδ : 0 < δ) (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h3 : (palette w.1.col).card = 3)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (sT : s ≤ T) (hyp : SeenInside r α c s T)
    (h3' : ¬ SevenSecondLink.ThirdFollows r α c s) :
    ∃ b l, Leads (plc r α c s) b l ∧ rk (palette w.1.col) (w.1.col l) = 3 ∧ Unfollowed r α c s l := by
  have hne : (palette w.1.col).Nonempty := Finset.card_pos.1 (by omega)
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < (palette w.1.col).card by omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨i, j, hxy⟩
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have h := F.team le_rfl sT
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  have hk : rk (palette w.1.col) (w.1.col i) = 3 := by
    rw [hi]
    unfold rk
    rw [Finset.filter_true_of_mem fun x hx => Finset.le_max' _ x hx, h3]
  have hnf : ¬ Foll w.1.n (plc r α c s i).1 := fun hf => h3' ⟨i, hf, hk⟩
  have hl : ∃ β, Leads (plc r α c s) β i := by
    unfold Foll at hnf
    push Not at hnf
    obtain ⟨β, hb, hN⟩ := hnf
    exact ⟨β, hb, wide_of_near hN⟩
  obtain ⟨β, hl⟩ := hl
  exact ⟨β, i, hl, hk, fun f hf e1 => h3' ⟨f, hf, by rw [e1, hk]⟩⟩

/-- **All teams of exactly three colours**, even `n ≥ 12`: 22 epochs after `s` every signal is right and held, or a leader with the third colour was called
to a row before, while no follower has the third colour and some follower has the colour of the other leader. -/
theorem held_or_called (hδ : 0 < δ) (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h3 : (palette w.1.col).card = 3) (hr : EAdmitted (axesAt δ) w.1 r)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (E : r.EpochsBetween 22 s m) (mT : m ≤ T) (hyp : SeenInside r α c s T)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) : (AllHeld r α c m T ∧ AllRight r α c m T) ∨
      ¬ SevenSecondLink.ThirdFollows r α c s ∧ ∃ k b l, s ≤ k ∧ k < m ∧ Leads (plc r α c k) b l ∧ rk (palette w.1.col) (w.1.col l) = 3 ∧
        RowCall r α c b l k := by
  by_cases h3' : SevenSecondLink.ThirdFollows r α c s
  · exact .inl (SevenSecondLink.held_third hδ hn ho h3 hr hF h3' E mT hyp hO)
  by_cases hex : ∃ k b l, s ≤ k ∧ k < m ∧ Leads (plc r α c k) b l ∧ rk (palette w.1.col) (w.1.col l) = 3 ∧ RowCall r α c b l k
  · exact .inr ⟨h3', hex⟩
  left
  have sT := (epochs_le E).trans mT
  obtain ⟨b₁, q, hq, hk, hU⟩ := third_leads hr hδ hn ho h3 hF sT hyp h3'
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < (palette w.1.col).card by omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨i, j, hxy⟩
  obtain ⟨s₁, E₀, E⟩ := epochs_add 4 (b := 18) E
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 4 (b := 14) E
  obtain ⟨m₂, E₃, E₄⟩ := epochs_add 10 (b := 4) E₂
  have e0 := epochs_le E₀
  have e1 := epochs_le E₁
  have e3 := epochs_le E₃
  have e4 := epochs_le E₄
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  exact SevenPoorHalf.both F fun {b b' l l'} F t f h1 h4 hf hw hM hoff => by
    refine right_uncalled F (fun u g a1 a2 _ => hO u g a1 a2) hn E₀ E₁ (fun k a1 a2 => ?_) E₃ (e4.trans h1) h4 hf hw hM hoff
    have h := F.team le_rfl sT
    by_cases hb : b' = b₁
    · subst hb
      obtain rfl := h.lead_one hq (F.duo.lead' s)
      exact uncalled F hU a1 (by omega)
    · have hb : b = b₁ := by
        have x1 := (base_even ho).1 hq.1
        have x2 := (base_even ho).1 (F.duo.lead s).1
        have x3 := (base_even ho).1 (F.duo.lead' s).1
        have x4 := F.duo.ne
        rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> rcases x3 with x3 | x3 <;> first
          | exact x2.trans x1.symm
          | exact absurd (x3.trans x1.symm) hb
          | exact absurd (x2.trans x3.symm) x4
      subst hb
      obtain rfl := h.lead_one hq (F.duo.lead s)
      exact fun hc => hex ⟨k, b, q, a1, by omega, F.duo.lead k, hk, hc⟩

end all

end SevenLeaderThird

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
